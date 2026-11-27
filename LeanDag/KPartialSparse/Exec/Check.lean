import LeanDag.KPartialSparse.Exec.Rule
import LeanDag.KPartialSparse.Exec.Trace
/-!
# Sparse K-partial DAG — checking a trace against the rule

Replays a trace node by node (`NodeState`, `check`). A node holds the genesis
blocks, the blocks it built and the blocks it admitted, on earlier lines; at each
decision and output it recorded, the rule computed on what it held then
(`nodeDecided`, `outIn`, `fetchedIn`) is compared with the record (`Report`).
-/

namespace LeanDag

namespace KPartialSparse

namespace Exec

/-- What a node holds, the highest round held, its memoised verdicts on what it holds,
and the blocks it has output. -/
structure NodeState where
  /-- The blocks held. -/
  held : Held
  /-- The number of blocks held. -/
  size : Nat
  /-- The highest round held. -/
  top : Nat
  /-- Verdicts on the current holding. -/
  memo : Std.HashMap Nat Verdict
  /-- The blocks output so far. -/
  output : Std.HashSet Nat
deriving Inhabited

/-- The node holds `b`. -/
def NodeState.hold (s : NodeState) (R : Record) (b : Nat) : NodeState :=
  if s.held.getD b false then s
  else { s with held := s.held.set! b true, size := s.size + 1,
                top := max s.top (R.blk b).round, memo := {} }

/-- The result of checking one trace: decisions and outputs checked and agreeing,
decisions agreeing up to the direct or indirect test, and each mismatch. -/
structure Report where
  /-- Decisions checked. -/
  decisions : Nat := 0
  /-- Decisions agreeing. -/
  decisionsAgree : Nat := 0
  /-- Agreeing decisions taken by a different test. -/
  testDiffers : Nat := 0
  /-- Outputs checked. -/
  outputs : Nat := 0
  /-- Outputs agreeing. -/
  outputsAgree : Nat := 0
  /-- The mismatches, described. -/
  mismatches : Array String := #[]

/-- A block named by author, round and the ends of its digest. -/
def showBlock (R : Record) (b : Nat) : String :=
  let x := R.blk b
  let d := x.digest.toList
  s!"({x.author},{x.round},{String.ofList (d.take 16)}..{String.ofList (d.drop (d.length - 2))})"

/-- A verdict, its block named. -/
def showVerdict (R : Record) : Verdict → String
  | .commit b d => s!"{if d then "direct" else "indirect"} commit {showBlock R b}"
  | .skip d => s!"{if d then "direct" else "indirect"} skip"
  | .undecided => "undecided"

/-- A list of blocks, named. -/
def showBlocks (R : Record) (bs : Array Nat) : String :=
  ", ".intercalate (bs.toList.map (showBlock R))

/-- Check the decisions and outputs of `T` against the rule at `c`. -/
def check (c : Config) (T : Trace) : Report := Id.run do
  let R := Record.mk' T.blocks c.K
  let genesisHeld := T.genesis.foldl (fun h b => h.set! b true)
    (Array.replicate T.blocks.size false)
  let mut nodes : Array NodeState := Array.replicate c.n
    { held := genesisHeld, size := T.genesis.size, top := 0, memo := {}, output := {} }
  let mut rep : Report := {}
  for ev in T.events do
    match ev with
    | .built v b | .admitted v b => nodes := nodes.modify v (·.hold R b)
    | .decided v r ldr kind blk =>
      let s := nodes[v]!
      let j := (ldr + c.n - r % c.n) % c.n
      let k := r * c.leaderCount + j
      let (verdict, memo) :=
        (nodeDecided R c s.held s.top ((s.top + 2) * c.leaderCount + 1) k).run s.memo
      nodes := nodes.set! v { s with memo }
      let rustDirect := kind == "fast-commit" || kind == "slow-commit" || kind == "direct-skip"
      let agree := match verdict, blk with
        | .commit L _, some L' => L == L'
        | .skip _, none => true
        | _, _ => false
      rep := { rep with decisions := rep.decisions + 1 }
      if agree && j < c.leaderCount then
        rep := { rep with decisionsAgree := rep.decisionsAgree + 1 }
        let leanDirect := match verdict with
          | .commit _ d | .skip d => d
          | .undecided => false
        if leanDirect != rustDirect then rep := { rep with testDiffers := rep.testDiffers + 1 }
      else
        let rust := match blk with
          | some b => s!"{kind} {showBlock R b}"
          | none => kind
        let msg := s!"decision: node {v}, slot (round {r}, leader {ldr}): Rust {rust}, \
          Lean {showVerdict R verdict}, |H| = {s.size}"
        rep := { rep with mismatches := rep.mismatches.push msg }
    | .output v L bs =>
      let s := nodes[v]!
      let lo := (R.blk L).round - c.D
      let lean := (outIn R c s.held L).filter fun b => !s.output.contains b
      let fetched := fetchedIn R c s.held L lo
      rep := { rep with outputs := rep.outputs + 1 }
      if lean == bs && fetched then rep := { rep with outputsAgree := rep.outputsAgree + 1 }
      else
        let extra := lean.filter fun b => !bs.contains b
        let missing := bs.filter fun b => !lean.contains b
        let detail := if extra.isEmpty && missing.isEmpty && lean != bs then "order differs"
          else s!"Lean only [{showBlocks R extra}], Rust only [{showBlocks R missing}]"
        let msg := s!"output: node {v}, leader {showBlock R L}: fetched down to {lo}: \
          {fetched}; {detail}; |H| = {s.size}"
        rep := { rep with mismatches := rep.mismatches.push msg }
      nodes := nodes.set! v { s with output := bs.foldl (fun o b => o.insert b) s.output }
    | .other => pure ()
  return rep

/-- Read the run in `dir`, its `config.json` and `events.ndjson`, with anchor points read
above the round asked for when `cut`. -/
def loadRun (dir : System.FilePath) (cut : Bool := true) : IO (Config × Trace) := do
  let cfgJ ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "config.json")))
  let c := { (← IO.ofExcept (readConfig cfgJ)) with cut }
  let T ← IO.ofExcept (readTrace (← IO.FS.lines (dir / "events.ndjson")))
  return (c, T)

/-- A one-line summary of a report on the run `name` at `c`. -/
def Report.summary (rep : Report) (name : String) (c : Config) (T : Trace) : String :=
  s!"{name}: n = {c.n}, K = {c.K}, D = {c.D}, blocks {T.blocks.size} \
    ({T.unknown} never built); decisions {rep.decisionsAgree}/{rep.decisions} agree \
    ({rep.testDiffers} by another test), outputs {rep.outputsAgree}/{rep.outputs} agree, \
    mismatches {rep.mismatches.size}"

end Exec

end KPartialSparse

end LeanDag
