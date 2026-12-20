import NlTax.Meta.Artikel

/-!
# `#audit_nltax`

Fails when, among the declarations of the imported `NlTax` modules (`eigenDeclaraties`, private
ones included),
* a definition has neither `@[artikel …]` nor `@[modelkeuze …]`,
* a definition or theorem depends on any axiom besides Lean's three standard ones (so no `sorry`,
  and no `native_decide`, which adds a compiler-trust axiom), or
* a declaration is an axiom or an opaque constant.

It sees only the modules that are imported, so `NlTax/Audit.lean` imports every module and
`scripts/check.sh` fails when a file under `NlTax/` is missing from that list.
-/

open Lean Elab Command

namespace NlTax

/-- Check citations and axioms of every imported `NlTax` declaration. -/
elab "#audit_nltax" : command => do
  let toegestaan : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut defs : Nat := 0
  let mut thms : Nat := 0
  let mut fouten : Array MessageData := #[]
  for (n, ci) in ← liftCoreM eigenDeclaraties do
    let extra := (← liftCoreM (collectAxioms n)).filter (· ∉ toegestaan)
    unless extra.isEmpty do
      fouten := fouten.push m!"{n} depends on {extra.toList}"
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ | .inductInfo _ =>
      defs := defs + 1
      if (bron? (← getEnv) n).isNone then
        fouten := fouten.push m!"{n} has no @[artikel] or @[modelkeuze]"
    | .axiomInfo _ => fouten := fouten.push m!"{n} is an axiom"
    | .opaqueInfo _ => fouten := fouten.push m!"{n} is opaque"
    | _ => pure ()
  unless fouten.isEmpty do
    throwError "audit failed:{MessageData.joinSep (fouten.toList.map (m!"\n• " ++ ·)) ""}"
  logInfo m!"audit: {defs} definitions all cited, {thms} theorems on standard axioms only"

/-- Print every cited declaration as `name | wet | plaats` (or `name | modelkeuze | reden`),
one per line, for coverage reports. -/
elab "#nltax_bronnen" : command => do
  let env ← getEnv
  let mut regels : Array String := #[]
  for (n, ci) in ← liftCoreM eigenDeclaraties do
    if ci matches .thmInfo _ then continue
    let a := artikelExt.getParam? env n
    let m := modelkeuzeExt.getParam? env n
    if let some (.artikel w p) := a then regels := regels.push s!"{n} | {w} | {p}"
    if let some (.modelkeuze r) := m then regels := regels.push s!"{n} | modelkeuze | {r}"
  logInfo (String.intercalate "\n" regels.toList)

end NlTax
