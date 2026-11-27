import Lean.Data.Json
import LeanDag.KPartialSparse.Exec.Record
/-!
# Sparse K-partial DAG — reading a simulator trace

The run's parameters from `config.json` (`readConfig`), and its events from
`events.ndjson`, one JSON object a line, with every block named in them put in
one record (`Trace`, `readTrace`). A block is keyed by author, round and digest;
genesis blocks reference nothing, and a twin a built block's equivocator sent
under another digest carries that block's references and claims.
-/

namespace LeanDag

namespace KPartialSparse

namespace Exec

open Lean (Json)

/-- An event of the trace, its blocks named by index. -/
inductive Event where
  /-- `node` built `block`. -/
  | built (node block : Nat)
  /-- `node` admitted `block`. -/
  | admitted (node block : Nat)
  /-- `node` decided the slot of `leader` at `round`: `kind`, committing `block` or none. -/
  | decided (node round leader : Nat) (kind : String) (block : Option Nat)
  /-- `node` output the committed `leader` with `blocks`, in ledger order. -/
  | output (node leader : Nat) (blocks : Array Nat)
  /-- An event the check does not read. -/
  | other
deriving Inhabited

/-- A trace: its blocks, the genesis blocks, its events, and the non-genesis blocks it
names but never builds and that are no built block's twin. -/
structure Trace where
  /-- The blocks. -/
  blocks : Array Blk
  /-- The round-0 blocks. -/
  genesis : Array Nat
  /-- The events, in order. -/
  events : Array Event
  /-- Blocks named and never built. -/
  unknown : Nat

/-- A field of a JSON object, or an error naming it. -/
def field (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing field {k}"

/-- A block's author, round and digest. -/
def blockKey (j : Json) : Except String (Nat × Nat × String) := do
  return (← (← field j "author").getNat?, ← (← field j "round").getNat?,
    ← (← field j "digest").getStr?)

/-- The parameters of a run, from `config.json`. -/
def readConfig (j : Json) : Except String Config := do
  let n ← (← field j "committee_size").getNat?
  let rp ← field j "replica_parameters"
  let cons ← field rp "consensus"
  let proto ← (← field cons "protocol").getStr?
  let lc ← (← field cons "leader_count").getNat?
  let kp ← field (← field (← field rp "dag") "design") "kpartial"
  let K ← (← field kp "depth").getNat?
  let D := match kp.getObjVal? "output" with
    | .ok v => (v.getNat?).toOption.getD K
    | .error _ => K
  if proto == "mysticeti" then return mysticetiConfig n lc K D
  else if proto == "blue-bottle-partially-synchronous" then return blueBottleConfig n lc K D
  else throw s!"unknown protocol {proto}"

/-- The digest of an equivocator's twin: the last byte's lowest bit flipped. -/
def twinDigest (d : String) : String :=
  let flip (c : Char) : Char :=
    let v := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    let w := Nat.xor v 1
    if w < 10 then Char.ofNat ('0'.toNat + w) else Char.ofNat ('a'.toNat + w - 10)
  match d.toList.reverse with
  | c :: rest => String.ofList ((flip c :: rest).reverse)
  | [] => d

/-- The state of reading a trace: the index of each key, and the keys in index order. -/
structure Reader where
  /-- The index of each block key. -/
  index : Std.HashMap (Nat × Nat × String) Nat := {}
  /-- The keys, by index. -/
  keys : Array (Nat × Nat × String) := #[]

/-- The index of a block key, assigned on first sight. -/
def Reader.intern (r : Reader) (k : Nat × Nat × String) : Reader × Nat :=
  match r.index[k]? with
  | some i => (r, i)
  | none => ({ index := r.index.insert k r.keys.size, keys := r.keys.push k }, r.keys.size)

/-- The trace of the lines of `events.ndjson`. -/
def readTrace (lines : Array String) : Except String Trace := do
  let mut rd : Reader := {}
  let mut content : Std.HashMap (Nat × Nat × String) (Array Nat × Array Nat) := {}
  let mut events := #[]
  let internAll (rd : Reader) (js : Array Json) : Except String (Reader × Array Nat) :=
    js.foldlM (init := (rd, #[])) fun (rd, out) j => do
      let (rd, i) := rd.intern (← blockKey j)
      return (rd, out.push i)
  for line in lines do
    if line.all Char.isWhitespace then continue
    let j ← Json.parse line
    let ev ← (← field j "event").getStr?
    let node := ((field j "node").toOption.bind fun v => v.getNat?.toOption).getD 0
    if ev == "built" then
      let key ← blockKey (← field j "block")
      let (rd', b) := rd.intern key
      let (rd', refs) ← internAll rd' (← (← field j "includes").getArr?)
      let claimsJ := ((j.getObjVal? "claims").toOption.bind fun v => v.getArr?.toOption).getD #[]
      let (rd', claims) ← internAll rd' claimsJ
      rd := rd'
      content := content.insert key (refs, claims)
      events := events.push (.built node b)
    else if ev == "admitted" then
      let (rd', b) := rd.intern (← blockKey (← field j "block"))
      rd := rd'
      events := events.push (.admitted node b)
    else if ev == "decided" then
      let round ← (← field j "round").getNat?
      let leader ← (← field j "leader").getNat?
      let kind ← (← field j "decision").getStr?
      let bj ← field j "block"
      let mut blk := none
      if !bj.isNull then
        let (rd', b) := rd.intern (← blockKey bj)
        rd := rd'
        blk := some b
      events := events.push (.decided node round leader kind blk)
    else if ev == "output" then
      let (rd', L) := rd.intern (← blockKey (← field j "leader"))
      let (rd', bs) ← internAll rd' (← (← field j "blocks").getArr?)
      rd := rd'
      events := events.push (.output node L bs)
    else events := events.push .other
  let mut blocks := #[]
  let mut genesis := #[]
  let mut unknown := 0
  for h : i in [0:rd.keys.size] do
    let (a, r, d) := rd.keys[i]
    let (refs, claims) := match content[(a, r, d)]? with
      | some rc => rc
      | none => (content[(a, r, twinDigest d)]?).getD (#[], #[])
    if r == 0 then genesis := genesis.push i
    else if !content.contains (a, r, d) && !content.contains (a, r, twinDigest d) then
      unknown := unknown + 1
    blocks := blocks.push { round := r, author := a, digest := d, refs, claims }
  return ⟨blocks, genesis, events, unknown⟩

end Exec

end KPartialSparse

end LeanDag
