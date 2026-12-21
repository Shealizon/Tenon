-- Observe direct dead arguments and pair projections. Never unfold constants or change the
-- proof checked by the kernel, the fingerprint or the axiom report.
fun value => do
  let dropBinder (b : Expr) : Option Expr :=
    if b.hasLooseBVar 0 then none else some (b.lowerLooseBVars 1 1)
  let project (name : Name) (i : Nat) (v : Expr) : Option Expr := do
    let .app (.app (.app (.app (.const ctor _) _) _) a) b := v.consumeMData | none
    guard ((name == `And && ctor == `And.intro) || (name == `Prod && ctor == `Prod.mk) ||
           (name == `PProd && ctor == `PProd.mk))
    return if i == 0 then a else b
  let reduced? (e : Expr) : Option Expr :=
    match e with
    | .letE _ _ _ b _ => dropBinder b
    | .proj name i v => project name i v
    | .app f v => match f.consumeMData with
      | .lam _ _ b _ => dropBinder b
      | .app (.app (.const name _) _) _ =>
        match name with
        | `And.left => project `And 0 v
        | `And.right => project `And 1 v
        | `Prod.fst => project `Prod 0 v
        | `Prod.snd => project `Prod 1 v
        | `PProd.fst => project `PProd 0 v
        | `PProd.snd => project `PProd 1 v
        | _ => none
      | _ => none
    | _ => none
  if (value.find? fun e => (reduced? e).isSome).isNone then
    return value
  -- Work inside out so that a discarded argument cannot keep an earlier
  -- let/have alive. Core.transform caches shared subterms.
  Core.transform value (post := fun e => do
    return .done ((reduced? e).getD e))
