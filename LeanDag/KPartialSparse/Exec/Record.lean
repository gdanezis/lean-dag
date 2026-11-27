import Std.Data.HashMap
import Std.Data.HashSet
/-!
# Sparse K-partial DAG — an executable record

`docs/kpartial-sparse.md` §2 and §4, computably. A record of blocks held in an
array, a block named by its index (`Blk`, `Record`), the parameters of a row
and of the substrate (`Row`, `Config`), the round-robin schedule (`slotRound`,
`slotLeader`), and windows and interiors, precomputed for every block
(`windowFrom`, `Record.window`, `Record.interior`).
-/

namespace LeanDag

namespace KPartialSparse

namespace Exec

/-- A block of the record, its references and claims named by index. -/
structure Blk where
  /-- The block's round. -/
  round : Nat
  /-- The block's author. -/
  author : Nat
  /-- The block's digest, in hex. -/
  digest : String
  /-- The blocks it references. -/
  refs : Array Nat
  /-- The blocks its payload claims certified (`ClaimFormat.claims`). -/
  claims : Array Nat
deriving Inhabited

/-- The order on blocks: round, then author, then digest; on one slot's blocks it is the
digest order that breaks ties between twins, and on all blocks it is `slotKey`. -/
def keyLt (a b : Blk) : Bool :=
  a.round < b.round || (a.round == b.round &&
    (a.author < b.author || (a.author == b.author && a.digest < b.digest)))

/-- The parameters of a row, as in `Scheme.Params`. -/
structure Row where
  /-- Rounds per wave. -/
  waveLength : Nat
  /-- A vote is its own certificate. -/
  voteIsCert : Bool
  /-- Certificates a direct commit needs. -/
  commitThreshold : Nat
  /-- Blamers a direct skip needs. -/
  skipThreshold : Nat
  /-- Votes a certificate needs. -/
  certThreshold : Nat
  /-- Certificates in the sub-DAG a link needs. -/
  linkSize : Nat
deriving Repr

/-- The parameters of a run: committee size, leaders per round, depth `K`, output depth
`D`, the row, `f + c + 1`, and whether anchor points are read only above a round. -/
structure Config where
  /-- The committee size. -/
  n : Nat
  /-- Leaders per round. -/
  leaderCount : Nat
  /-- The depth of the sub-DAG. -/
  K : Nat
  /-- The output depth. -/
  D : Nat
  /-- The row. -/
  row : Row
  /-- `f + c + 1`, the authors that reach an anchor point. -/
  reach : Nat
  /-- Read anchor points only at or above the round a test asks for; `false` reads all. -/
  cut : Bool := true
deriving Repr

/-- Mysticeti's row at `n`: `q = ⌊2n/3⌋ + 1` for every threshold, a link of one claim. -/
def mysticetiConfig (n lc K D : Nat) : Config :=
  let q := 2 * n / 3 + 1
  { n, leaderCount := lc, K, D, row := ⟨3, false, q, q, q, 1⟩, reach := n - q + 1 }

/-- Blue Bottle's row at `n`: `q = ⌊4n/5⌋ + 1` for every threshold, a link of
`⌊2n/5⌋ + 1` votes. -/
def blueBottleConfig (n lc K D : Nat) : Config :=
  let q := 4 * n / 5 + 1
  { n, leaderCount := lc, K, D, row := ⟨2, true, q, q, q, 2 * n / 5 + 1⟩, reach := n - q + 1 }

/-- The round of slot `k`, `Slots.slotRound` for `lc` leaders a round. -/
def slotRound (c : Config) (k : Nat) : Nat := k / c.leaderCount

/-- The leader of slot `k`, round robin: `(r + j) mod n` for the `j`-th leader of round
`r`. -/
def slotLeader (c : Config) (k : Nat) : Nat := (k / c.leaderCount + k % c.leaderCount) % c.n

/-- The round of a round-`r` block's certificates, `certRound`. -/
def certRound (p : Row) (r : Nat) : Nat := if p.voteIsCert then r + 1 else r + 2

/-- `windowFrom blocks n lo b`: the blocks reached from `b` in at most `n` reference steps,
following only references at round `lo` or above (`windowFrom`). -/
def windowFrom (blocks : Array Blk) (n lo b : Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert b
  let mut out := #[b]
  let mut frontier := #[b]
  for _ in [0:n] do
    let mut next := #[]
    for x in frontier do
      for j in blocks[x]!.refs do
        if lo ≤ blocks[j]!.round && !seen.contains j then
          seen := seen.insert j
          out := out.push j
          next := next.push j
    frontier := next
  return out

/-- A record: its blocks, the blocks of each round, and for every block `b` and depth
`d ≤ K` the window to depth `d` below `b` and, for `d ≥ 1`, the interior of that window. -/
structure Record where
  /-- The blocks. -/
  blocks : Array Blk
  /-- The blocks of each round. -/
  byRound : Array (Array Nat)
  /-- `windows[b][d]`, the window to depth `d` below `b`. -/
  windows : Array (Array (Array Nat))
  /-- `windowSets[b][d]`, the same window as a set. -/
  windowSets : Array (Array (Std.HashSet Nat))
  /-- `interiors[b][i]`, the interior of the window to depth `i` below `b`. -/
  interiors : Array (Array (Array Nat))

/-- The record of `blocks` at depth `K`, its windows precomputed. -/
def Record.mk' (blocks : Array Blk) (K : Nat) : Record := Id.run do
  let top := blocks.foldl (fun m b => max m b.round) 0
  let mut byRound : Array (Array Nat) := Array.replicate (top + 1) #[]
  for h : i in [0:blocks.size] do
    let r := blocks[i].round
    byRound := byRound.modify r (·.push i)
  let mut windows := #[]
  let mut windowSets := #[]
  let mut interiors := #[]
  for h : b in [0:blocks.size] do
    let r := blocks[b].round
    let ws := (List.range (K + 1)).toArray.map fun d => windowFrom blocks d (r - d) b
    windows := windows.push ws
    windowSets := windowSets.push (ws.map fun w => Std.HashSet.ofArray w)
    interiors := interiors.push
      ((List.range (K + 1)).toArray.map fun i => windowFrom blocks (i - 1) (r - i) b)
  return ⟨blocks, byRound, windows, windowSets, interiors⟩

/-- The block at index `b`. -/
def Record.blk (R : Record) (b : Nat) : Blk := R.blocks[b]!

/-- The window to depth `d` below `y` (`window`). -/
def Record.window (R : Record) (y d : Nat) : Array Nat := R.windows[y]![d]!

/-- Membership in the window to depth `d` below `y`. -/
def Record.inWindow (R : Record) (y d x : Nat) : Bool := R.windowSets[y]![d]!.contains x

/-- The interior of the window to depth `i` below `m` (`interior`). -/
def Record.interior (R : Record) (m i : Nat) : Array Nat := R.interiors[m]![i]!

/-- The blocks of round `r`. -/
def Record.atRound (R : Record) (r : Nat) : Array Nat := R.byRound.getD r #[]

/-- The distinct authors of a set of blocks (`creatorsOf`), counted. -/
def Record.authorCount (R : Record) (s : Array Nat) : Nat :=
  (s.foldl (fun (acc : Std.HashSet Nat) b => acc.insert (R.blk b).author) {}).size

end Exec

end KPartialSparse

end LeanDag
