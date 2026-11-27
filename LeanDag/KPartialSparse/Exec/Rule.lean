import LeanDag.KPartialSparse.Exec.Record
/-!
# Sparse K-partial DAG — the commit rule, computed

`docs/kpartial-sparse.md` §5 and §8, computably, on the blocks `H` a node
holds. The anchor points read on `H` at or above a round (`anchoredIn`), the
sub-DAG they bring (`availIn`), the fetch test (`fetchedIn`), the link
(`linkedIn`), the node's decisions (`nodeDecided`) and a leader's output (`outIn`).
An anchor point lies below the blocks that reach it, so the anchor points at or
above round `lo` are found from those alone.
-/

namespace LeanDag

namespace KPartialSparse

namespace Exec

/-- The blocks a node holds, as a membership array over the record. -/
abbrev Held := Array Bool

/-- `H` holds every block of `s`. -/
def subsetH (H : Held) (s : Array Nat) : Bool := s.all fun b => H.getD b false

/-- For each block `x` and step count `i`, the authors of the blocks `z` of the sub-DAG
brought by `anch` that pass `keep` and reach `x` within the window to depth `i` of a
reference `m` one round below, the interior of that window lying in one window `anch`
brings: the premises `hz`, `hy'`, `hmz`, `hm` of `AnchoredIn.reached`. -/
def reachers (R : Record) (c : Config) (anch : Std.HashMap Nat Nat) (keep : Nat → Bool)
    (keepX : Nat → Bool) : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := Id.run do
  let mut avail : Std.HashSet Nat := {}
  for (y, d) in anch do
    for z in R.window y d do avail := avail.insert z
  let inAnch (s : Array Nat) : Bool :=
    anch.fold (fun ok y d => ok || s.all fun b => R.inWindow y d b) false
  let mut out : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  for z in avail do
    if keep z then
      let bz := R.blk z
      for m in bz.refs do
        if (R.blk m).round + 1 == bz.round then
          for i in [0:c.K + 1] do
            if i == 0 || inAnch (R.interior m i) then
              for x in R.window m i do
                if keepX x then
                  out := out.insert (x, i) ((out.getD (x, i) {}).insert bz.author)
            else break
  return out

/-- One round of `AnchoredIn.reached` on the anchor points `anch` at or above round `lo`:
each block `x` there that `f + c + 1` authors reach in `i` steps, with its window to depth
`K − i` held, at the greatest such depth. -/
def anchorStep (R : Record) (c : Config) (H : Held) (lo : Nat) (anch : Std.HashMap Nat Nat) :
    Std.HashMap Nat Nat := Id.run do
  let mut next := anch
  for ((x, i), s) in reachers R c anch (fun _ => true) (fun x => lo ≤ (R.blk x).round) do
    if c.reach ≤ s.size && subsetH H (R.window x (c.K - i)) then
      if !next.contains x || next.getD x 0 < c.K - i then
        next := next.insert x (c.K - i)
  return next

/-- The anchor points read on `H` below `A` at or above round `lo`, each with the
greatest depth it brings (`AnchoredIn`), as a fixpoint of `anchorStep`. -/
def anchoredIn (R : Record) (c : Config) (H : Held) (A lo : Nat) : Std.HashMap Nat Nat :=
  if subsetH H (R.window A c.K) then
    go (if c.cut then lo else 0) (R.blocks.size * (c.K + 1) + 1)
      (({} : Std.HashMap Nat Nat).insert A c.K)
  else {}
where
  /-- Iterate `anchorStep` until it adds nothing. -/
  go (lo : Nat) : Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
    | 0, anch => anch
    | fuel + 1, anch =>
      let next := anchorStep R c H lo anch
      if next.size == anch.size && anch.toList.all (fun (x, d) => next.getD x d == d) then anch
      else go lo fuel next

/-- The sub-DAG the anchor points `anch` bring (`AvailIn`). -/
def availOf (R : Record) (anch : Std.HashMap Nat Nat) : Std.HashSet Nat :=
  anch.fold (fun acc y d => (R.window y d).foldl (fun a z => a.insert z) acc) {}

/-- The sub-DAG below `A` read on `H` at rounds `lo` and above (`AvailIn`). -/
def availIn (R : Record) (c : Config) (H : Held) (A lo : Nat) : Std.HashSet Nat :=
  (availOf R (anchoredIn R c H A lo)).filter fun z => lo ≤ (R.blk z).round

/-- The sub-DAG below `A` is fetched into `H` down to round `ρ` (`FetchedIn`). -/
def fetchedIn (R : Record) (c : Config) (H : Held) (A ρ : Nat) : Bool :=
  let reached := reachers R c (anchoredIn R c H A ρ) (fun z => ρ < (R.blk z).round) fun _ => true
  subsetH H (R.window A c.K) &&
    reached.toList.all fun ((x, i), s) => !(c.reach ≤ s.size) || subsetH H (R.window x (c.K - i))

/-- `C` certifies the round-`r` block `L` (`Certifies`). -/
def certifies (R : Record) (p : Row) (C L r : Nat) : Bool :=
  let b := R.blk C
  if p.voteIsCert then b.round == r + 1 && b.refs.contains L
  else b.round == r + 2 && b.claims.contains L

/-- The sub-DAG `avail` holds certificates for the round-`r` block `L` from `linkSize`
distinct authors (`LinkedIn`). -/
def linkedIn (R : Record) (p : Row) (avail : Std.HashSet Nat) (L r : Nat) : Bool :=
  p.linkSize ≤ R.authorCount (avail.toArray.filter fun C => certifies R p C L r)

/-- The leader blocks of slot `k` in the record (`IsLeaderBlock`), least first. -/
def leaderBlocks (R : Record) (c : Config) (k : Nat) : Array Nat :=
  ((R.atRound (slotRound c k)).filter fun b => (R.blk b).author == slotLeader c k).qsort
    fun a b => keyLt (R.blk a) (R.blk b)

/-- A node's verdict on a slot: commit a block or skip, directly or not, or undecided. -/
inductive Verdict where
  /-- Commit the block. -/
  | commit (b : Nat) (direct : Bool)
  /-- Skip the slot. -/
  | skip (direct : Bool)
  /-- No decision yet. -/
  | undecided
deriving Inhabited, BEq, Repr

/-- The direct tests on slot `k` (`NodeDecided.directSkip`, `NodeDecided.directCommit`):
blamers in `H` from `skipThreshold` authors skip it, checked first; certificates in `H`
from `commitThreshold` authors commit the least such leader block. -/
def direct (R : Record) (c : Config) (H : Held) (k : Nat) : Verdict :=
  let r := slotRound c k
  let cands := leaderBlocks R c k
  let blamers := (R.atRound (r + 1)).filter fun q =>
    H.getD q false && (R.blk q).refs.all fun j => !cands.contains j
  if c.row.skipThreshold ≤ R.authorCount blamers then .skip true
  else
    let certs (L : Nat) := (R.atRound (certRound c.row r)).filter fun C =>
      H.getD C false && certifies R c.row C L r
    match cands.find? fun L => c.row.commitThreshold ≤ R.authorCount (certs L) with
    | some L => .commit L true
    | none => .undecided

/-- The indirect test on slot `k` from the anchor `A` (`NodeDecided.indirectCommit`,
`NodeDecided.indirectSkip`): undecided unless the sub-DAG below `A` is fetched down to the
round of the slot's certificates; then the least linked leader block, or a skip. -/
def indirect (R : Record) (c : Config) (H : Held) (k A : Nat) : Verdict :=
  let ρ := certRound c.row (slotRound c k)
  if !fetchedIn R c H A ρ then .undecided
  else
    let avail := availIn R c H A ρ
    match (leaderBlocks R c k).find? fun L => linkedIn R c.row avail L (slotRound c k) with
    | some L => .commit L false
    | none => .skip false

/-- The decisions of a node holding `H` (`NodeDecided`), memoised by slot. The anchor of
slot `k` is the first eligible slot above it (`EligibleAt (waveLength − 1)`) not skipped;
slots at rounds above `top`, the highest round held, are undecided. -/
def nodeDecided (R : Record) (c : Config) (H : Held) (top : Nat) :
    Nat → Nat → StateM (Std.HashMap Nat Verdict) Verdict
  | 0, _ => pure .undecided
  | fuel + 1, k => do
    if let some v := (← get)[k]? then return v
    let r := slotRound c k
    let v ← if top < r then pure .undecided else
      match direct R c H k with
      | .undecided => do
        let mut res := Verdict.undecided
        for j in [(r + c.row.waveLength) * c.leaderCount : (top + 1) * c.leaderCount] do
          match ← nodeDecided R c H top fuel j with
          | .skip _ => continue
          | .undecided => break
          | .commit A _ =>
            res := indirect R c H k A
            break
        pure res
      | v => pure v
    modify (·.insert k v)
    return v

/-- What the committed leader `L` outputs, read on `H` (`OutIn`): its sub-DAG at most `D`
rounds below it, in the order of `slotKey`. -/
def outIn (R : Record) (c : Config) (H : Held) (L : Nat) : Array Nat :=
  (availIn R c H L ((R.blk L).round - c.D)).toArray.qsort fun a b => keyLt (R.blk a) (R.blk b)

end Exec

end KPartialSparse

end LeanDag
