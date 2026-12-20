import Lean
import Batteries.Linter.Basic

/-!
# Citations as data

`@[artikel "Wet IB 2001" "2.10 lid 1"]` records which provision a definition encodes.
`NlTax/Audit.lean` fails the build when a definition has no citation, so "every definition cites
its article" is checked by Lean and not by a reviewer's eye. A definition that encodes no
provision (a helper, or a modelling choice) says so: `@[modelkeuze "why"]`.
-/

open Lean

namespace NlTax

/-- Where a definition comes from: a provision of law, or a choice made by this model. -/
inductive Bron where
  /-- `wet` is the law's short name, `plaats` the article, lid and onderdeel. -/
  | artikel (wet plaats : String)
  /-- Not a provision: a helper or a modelling choice, with the reason. -/
  | modelkeuze (reden : String)
  deriving Inhabited, Repr, BEq

/-- `@[artikel "Wet IB 2001" "2.10 lid 1"]`: this definition encodes that provision. -/
syntax (name := artikelAttr) "artikel " str str : attr

/-- `@[modelkeuze "reason"]`: this definition encodes no provision. -/
syntax (name := modelkeuzeAttr) "modelkeuze " str : attr

initialize artikelExt : ParametricAttribute Bron ←
  registerParametricAttribute {
    name := `artikelAttr
    descr := "the provision of law that a definition encodes"
    getParam := fun _ stx => match stx with
      | `(attr| artikel $w:str $p:str) =>
        if w.getString.isEmpty || p.getString.isEmpty then throwError "empty citation"
        else return .artikel w.getString p.getString
      | _ => throwError "expected `artikel \"wet\" \"plaats\"`"
  }

initialize modelkeuzeExt : ParametricAttribute Bron ←
  registerParametricAttribute {
    name := `modelkeuzeAttr
    descr := "a definition that is a modelling choice, not a provision"
    getParam := fun _ stx => match stx with
      | `(attr| modelkeuze $r:str) =>
        if r.getString.isEmpty then throwError "empty reason" else return .modelkeuze r.getString
      | _ => throwError "expected `modelkeuze \"reden\"`"
  }

/-- The recorded source of a declaration, if any. -/
def bron? (env : Environment) (n : Name) : Option Bron :=
  artikelExt.getParam? env n <|> modelkeuzeExt.getParam? env n

/-- Every declaration of the imported `NlTax` modules outside `NlTax.Meta`, private ones
included. Left out are what Lean generates itself (a generated name and no source position of its
own: equation lemmas, recursors, auxiliary definitions) and the syntax that `notation` and `macro`
declare (its type lives in the `Lean` namespace). -/
def eigenDeclaraties : CoreM (Array (Name × ConstantInfo)) := do
  let env ← getEnv
  let mut out := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NlTax).isPrefixOf m && !(`NlTax.Meta).isPrefixOf m do continue
    for n in data.constNames do
      if env.isAutoDecl n && (← findDeclarationRangesCore? n).isNone then continue
      let some ci := env.find? n | continue
      if ci.type.getAppFn.constName?.any (`Lean).isPrefixOf then continue
      out := out.push (n, ci)
  return out.qsort (fun a b => a.1.toString < b.1.toString)

end NlTax
