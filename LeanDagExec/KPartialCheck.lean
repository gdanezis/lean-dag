import LeanDag.KPartialSparse.Exec.Check
/-!
# `kpartial-check`

`lake exe kpartial-check <run dir>...` checks each run directory's `events.ndjson`
against the sparse K-partial commit rule at the parameters of its `config.json`,
prints a summary per run and its first mismatches, and exits non-zero on any mismatch.
`--all-anchors` reads every anchor point rather than those above the round a test asks
for; `--show k` prints the first `k` mismatches of each run.
-/

open LeanDag.KPartialSparse.Exec

/-- Check one run directory, print its summary, and return its mismatch count. -/
def checkDir (dir : System.FilePath) (shown : Nat) (cut : Bool) : IO Nat := do
  let (c, T) ← loadRun dir cut
  let rep := check c T
  IO.println (rep.summary dir.toString c T)
  for m in rep.mismatches.toList.take shown do IO.println s!"  {m}"
  return rep.mismatches.size

/-- Check every run directory named on the command line. -/
def main (args : List String) : IO UInt32 := do
  let (cut, args) := match args with
    | "--all-anchors" :: rest => (false, rest)
    | rest => (true, rest)
  let (shown, dirs) := match args with
    | "--show" :: k :: rest => (k.toNat?.getD 5, rest)
    | rest => (5, rest)
  if dirs.isEmpty then
    IO.eprintln "usage: kpartial-check [--all-anchors] [--show k] <run dir>..."
    return 2
  let mut bad := 0
  for d in dirs do bad := bad + (← checkDir d shown cut)
  return if bad == 0 then 0 else 1
