import NlTax.Basic

/-!
# Build-time audit

This module fails to compile when
* a definition has neither `@[artikel …]` nor `@[modelkeuze …]`;
* a theorem depends on any axiom besides Lean's three standard ones (so no `sorry`, and no
  `native_decide`, which would add a compiler-trust axiom).
-/

open Lean NlTax

run_cmd do
  let toegestaan : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut defs : Nat := 0
  let mut thms : Nat := 0
  let mut fouten : Array MessageData := #[]
  for (n, ci) in ← Elab.Command.liftCoreM eigenDeclaraties do
    let env ← getEnv
    match ci with
    | .thmInfo _ =>
      thms := thms + 1
      let axs ← Elab.Command.liftCoreM (collectAxioms n)
      let extra := axs.filter (· ∉ toegestaan)
      unless extra.isEmpty do
        fouten := fouten.push m!"{n} depends on {extra.toList}"
    | .defnInfo _ | .inductInfo _ =>
      defs := defs + 1
      if (bron? env n).isNone then
        fouten := fouten.push m!"{n} has no @[artikel] or @[modelkeuze]"
    | .axiomInfo _ => fouten := fouten.push m!"{n} is an axiom"
    | .opaqueInfo _ => fouten := fouten.push m!"{n} is opaque"
    | _ => pure ()
  unless fouten.isEmpty do
    throwError "audit failed:{MessageData.joinSep (fouten.toList.map (m!"\n• " ++ ·)) ""}"
  logInfo m!"audit: {defs} definitions all cited, {thms} theorems on standard axioms only"
