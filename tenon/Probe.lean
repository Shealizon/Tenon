-- kernel_gate prepends imports and TenonProbe.liveProof from ProofUse.lean.inc
-- in a non-`module` file so private proof bodies are loaded.
open Lean Elab Command

namespace TenonProbe

-- Encode shared subterms once, in postorder. Expanding a proof as a tree can
-- be exponential. Use structural equality to preserve names and binder info.
private def encode (expr : Expr) : Array String :=
  let (_, (_, rows)) := (visit expr).run ({}, #[])
  rows
where
  visit (e : Expr) : StateM (Std.HashMap ExprStructEq Nat × Array String) Nat := do
    if let some i := (← get).1.get? ⟨e⟩ then return i
    let row ← match e with
      | .app f a => pure s!"app {← visit f} {← visit a}"
      | .lam n t b bi => pure s!"lam {repr n} {repr bi} {← visit t} {← visit b}"
      | .forallE n t b bi => pure s!"forall {repr n} {repr bi} {← visit t} {← visit b}"
      | .letE n t v b nd => pure s!"let {repr n} {nd} {← visit t} {← visit v} {← visit b}"
      | .proj n i b => pure s!"proj {repr n} {i} {← visit b}"
      | .mdata md b => pure s!"mdata {repr md} {← visit b}"
      | _ => pure (reprStr e)
    let i := (← get).2.size
    modify fun (seen, rows) => (seen.insert ⟨e⟩ i, rows.push row)
    return i

-- Two 64-bit change detectors over the full encoding. Expr.hash alone is
-- only 32 bits and ignores some changes such as binder annotations.
private def fingerprint (e : Expr) : String :=
  let rows := encode e
  s!"{rows.size}-{hash rows}-{hash (toJson rows).compress}"

private def header (c : ConstantInfo) : List (String × Json) :=
  let kind := match c with
    | .thmInfo _ => "theorem"
    | .defnInfo _ | .opaqueInfo _ => "definition"
    | .axiomInfo _ => "axiom"
    | _ => "other"
  [
    ("name", toJson c.name.toString),
    ("kind", toJson kind),
    ("type", toJson (toJson (c.levelParams.map toString, encode c.type)).compress)]

-- Only requested by a plan that uses proofs from other workspaces. Their
-- declarations must really be available in this import environment.
elab "#tenonImported " id:ident : command => do
  if let some c := (← getEnv).find? id.getId then
    IO.println ("TENON_IMPORTED " ++ (Json.mkObj (header c)).compress)

-- Reuse only the expensive proof encoding, and only for the local artifact
-- selected by Lean. Existence of a body and all kernel facts are always fresh.
private def builtHere (mod : Name) : IO Bool := do
  try
    let expected := modToFilePath ".lake/build/lib/lean" mod "olean"
    return (← IO.FS.realPath (← findOLean mod)) == (← IO.FS.realPath expected)
  catch _ => return false

elab "#tenon " id:ident old:(str)? : command => do
  let env ← getEnv
  let c ← getConstInfo id.getId
  let some idx := env.getModuleIdxFor? c.name | throwError "expected an imported declaration"
  let mod := env.header.moduleNames[idx.toNat]!
  let cacheable ← if old.isSome then builtHere mod else pure false
  let cached := (old.map fun x => x.getString).getD ""
  let hit := cacheable && !cached.isEmpty
  let value := (c.value? (allowOpaque := true)).map fun expr =>
    if hit then cached else fingerprint expr
  let refs := c.getUsedConstantsAsSet
  let mut discarded := #[]
  let mut library : Array Name := #[]
  if let .thmInfo info := c then
    let body ← liftCoreM (liveProof info.value)
    let proofRefs := body.getUsedConstantsAsSet
    for name in proofRefs do
      if let some i := env.getModuleIdxFor? name then
        if env.header.moduleNames[i.toNat]!.getRoot == `Mathlib then
          if let some (.thmInfo _) := env.find? name then
            library := library.push name
    if body != info.value then
      let used := c.type.getUsedConstantsAsSet ++ proofRefs
      discarded := refs.toArray.filter fun n => !used.contains n
  let result := Json.mkObj (header c ++ [
    ("mathlib", toJson (((library.qsort Name.lt).take 32).map toString)),
    ("discarded", toJson (discarded.map toString)),
    ("module", toJson mod.toString),
    ("cacheable", toJson cacheable),
    ("reused", toJson (hit && value.isSome)),
    ("value", toJson (value.getD "")),
    ("localSorry", toJson (refs.contains ``sorryAx)),
    ("axioms", toJson ((← collectAxioms c.name).map toString)),
    ("refs", toJson ((refs.toArray.qsort Name.lt).map toString))])
  IO.println ("TENON " ++ result.compress)

end TenonProbe
