import LeanDag.KPartialSparse.Exec.Check
/-!
# Sparse K-partial DAG — checking simulator traces

Two runs of the Rust simulator at `n = 4`, Mysticeti and Blue Bottle, each with an
equivocating leader, in `traces/`. Every decision and output their nodes recorded is
the rule's on what the node held (`check`). Each trace altered, by a commit recorded as
a skip or by a node's admissions of the round above a slot withheld, is caught.
-/

namespace LeanDagTest

namespace KPartialSparse

open LeanDag.KPartialSparse.Exec

/-- The fixture traces. -/
def fixtures : List String :=
  ["mysticeti-n4-equivocating-leader", "blue-bottle-n4-equivocating-leader"]

/-- The directory of a fixture trace. -/
def fixtureDir (name : String) : System.FilePath :=
  "LeanDagTest" / "KPartialSparse" / "traces" / name

/-- `T` up to its first committed decision, recorded as a skip. -/
def commitAsSkip (T : Trace) : Trace :=
  match T.events.findIdx? fun | .decided _ _ _ _ (some _) => true | _ => false with
  | some i => { T with events := (T.events.take (i + 1)).modify i fun
      | .decided v r l _ _ => .decided v r l "direct-skip" none
      | e => e }
  | none => T

/-- `T` up to its first committed decision, with the admissions by that decision's node of
blocks one and two rounds above the slot withheld. -/
def withhold (T : Trace) : Trace :=
  match T.events.findIdx? fun | .decided _ _ _ _ (some _) => true | _ => false with
  | some i =>
    match T.events[i]! with
    | .decided v r _ _ _ =>
      let keep (e : Event) : Bool := match e with
        | .admitted w b => !(w == v &&
            ((T.blocks[b]!.round == r + 1) || (T.blocks[b]!.round == r + 2)))
        | _ => true
      { T with events := (T.events.take (i + 1)).filter keep }
    | _ => T
  | none => T

/-- Check every fixture and its alterations, failing on a mismatch in a fixture or on an
alteration that goes uncaught. -/
def checkFixtures : IO Unit := do
  for name in fixtures do
    let (c, T) ← loadRun (fixtureDir name)
    let rep := check c T
    IO.println (rep.summary name c T)
    unless rep.mismatches.isEmpty && 0 < rep.decisions && 0 < rep.outputs do
      throw (IO.userError s!"{name}: {rep.mismatches.toList.take 3}")
    for (what, T') in [("commit as skip", commitAsSkip T), ("withheld", withhold T)] do
      if (check c T').mismatches.isEmpty then
        throw (IO.userError s!"{name}: {what} not caught")

#eval checkFixtures

end KPartialSparse

end LeanDagTest
