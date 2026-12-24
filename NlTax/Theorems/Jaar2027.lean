import NlTax.Theorems.Toeslagen
import NlTax.Theorems.Loon2027

/-!
# What changes in 2027

The figures of 2027 against those of 2026, and the new partner rule of the toeslagen.

In this file
* Who stops being a toeslagpartner on 1 January 2027 and stays a fiscal partner.

Open legal questions: none of its own. The modules answer the ones it relies on.
-/

namespace NlTax.Theorems.Jaar2027

open NlTax NlTax.Toeslagen NlTax.Toeslagen.Partnerbegrip

/-! ## The partner rule -/

/-- The facts at play are ten yes-or-no answers, so a claim about them can be checked case by
case. -/
private lemma alle_gevallen {P : Samenwoners → Prop}
    (h : ∀ a b c d e f g i j k, P ⟨a, b, c, d, e, f, g, i, j, k⟩) (s : Samenwoners) : P s := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := s
  exact h a b c d e f g i j k

/-- In 2026 the two are toeslagpartners exactly when they are partners for the income tax (Awir
art. 3 lid 1 and 2, Wet IB art. 1.2 lid 1), leaving the exceptions aside. -/
theorem in_2026_dezelfde_partners (s : Samenwoners) :
    toeslagpartners2026 s = fiscalePartners s := rfl

/-- The new law makes nobody a toeslagpartner who was not one before: whoever is a toeslagpartner
under the text of 2027 was one under that of 2026 (Awir art. 3; Stb. 2026, 326). -/
theorem geen_nieuwe_toeslagpartners_in_2027 (s : Samenwoners)
    (h : toeslagpartners2027 s = true) : toeslagpartners2026 s = true := by
  revert h
  exact alle_gevallen (P := fun s => toeslagpartners2027 s = true → toeslagpartners2026 s = true)
    (by decide +kernel) s

/-- Two adults at one address are fiscal partners but no longer toeslagpartners in 2027 exactly when
only the old letters e and f joined them: they are not married, have no notarial contract, no child
together, no recognised child, no pension and no home together, and either a child of one of them
lives there or they were partners the year before. -/
theorem alleen_nog_fiscale_partners_iff (s : Samenwoners) (hv : s.beidenMeerderjarig = true) :
    (fiscalePartners s = true ∧ toeslagpartners2027 s = false) ↔
      (s.gehuwd = false ∧ s.zelfdeAdres = true ∧ s.notarieelContract = false ∧
        gedeeldeGrond s = false ∧
        (s.kindVanEenVanBeiden = true ∨ s.partnersVorigJaar = true)) := by
  revert hv
  exact alle_gevallen (P := fun s => s.beidenMeerderjarig = true →
    ((fiscalePartners s = true ∧ toeslagpartners2027 s = false) ↔
      (s.gehuwd = false ∧ s.zelfdeAdres = true ∧ s.notarieelContract = false ∧
        gedeeldeGrond s = false ∧
        (s.kindVanEenVanBeiden = true ∨ s.partnersVorigJaar = true)))) (by decide +kernel) s

/-- A parent with a child under 18 and one other adult in the home, with nothing else that joins
them: toeslagpartners in 2026, not any more in 2027, and fiscal partners in both years. -/
theorem ouder_met_huisgenoot :
    toeslagpartners2026 ouderMetHuisgenoot = true ∧
      toeslagpartners2027 ouderMetHuisgenoot = false ∧
      fiscalePartners ouderMetHuisgenoot = true := by
  decide +kernel

end NlTax.Theorems.Jaar2027
