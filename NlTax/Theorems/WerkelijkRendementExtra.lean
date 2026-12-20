import NlTax.Theorems.WerkelijkRendement

/-!
# Theorems: partners, letting, small cash and special cases in the future box 3

Not in force: adopted by the Eerste Kamer on 15 December 2026, not found in the Staatsblad, intended
for 1 January 2029. "The new box 3" below means this law, with its adopted figures (`pAangenomen`):
heffingsvrij resultaat € 1.800 per person, loss threshold € 500, and 35,5% up to € 60.000 of taxable
income and 38,5% above.

In this file
1. Partners, in one year without carried losses. With the 50/50 split they never pay more than two
   singles. They pay more when their split puts one of them above € 60.000, and less when one
   partner leaves part of the € 1.800 unused.
2. Letting a property for 328 or 327 days of the year: a cliff.
3. Small cash holdings: no cliff.
4. Special cases: the loss of a deceased partner, the verzamelinkomen, property that leaves box 3
   without a sale, and exercised options.

Left out: the persoonsgebonden aftrek, and carried losses in the partner formulas. With carried
losses the 50/50 split can cost tax that two singles would not pay
(`met_verliezen_kan_helft_meer_kosten`).

Open legal questions behind these results
* No tax on a negative taxable income (`belasting`).
* The 90% for «nagenoeg gehele periode», which is in the explanation and not in the law
  (`nagenoegGeheelVerhuurd`).
* The cash amounts in the start year. The € 672 and € 1.344 here are those of 2026
  (`contantGeldBedragenArtVI2026`).
-/

namespace NlTax.Theorems.WerkelijkRendementExtra

open NlTax NlTax.WerkelijkRendement NlTax.Theorems.WerkelijkRendement

/-! ## Helpers -/

/-- Taking the positive part first changes nothing above a bound that is not negative. -/
lemma max_zero_max_zero_sub {u k : Euro} (hk : 0 ≤ k) : max 0 (max 0 u - k) = max 0 (u - k) := by
  simp only [max_def]
  split_ifs <;> linarith

/-- A single person without carried losses pays 35,5% of the result above € 1.800 plus 3% of the
result above € 61.800. -/
lemma jaar_alleen (r : Euro) :
    (jaar pAangenomen ⟨0⟩ r).1 = pct 35.5 * max 0 (r - 1800) + pct 3 * max 0 (r - 61800) := by
  simp only [jaar_aangenomen le_rfl, belasting_aangenomen_eq, sub_zero]
  rw [show r - 1800 - 60000 = r - 61800 by ring]

/-- The positive part of the joint income is the joint result above € 3.600. -/
lemma max_zero_gezamenlijk (rB rP : Euro) :
    max 0 (gezamenlijkInkomenVoorAftrek pAangenomen rB rP) = max 0 (rB + rP - 3600) := by
  simp only [gezamenlijkInkomenVoorAftrek, verminderdTotNihil, pAangenomen]
  split_ifs with h
  · rw [show (2 : ℚ) * 1800 = 3600 by norm_num]
    exact max_eq_right (le_max_left _ _)
  · rw [max_eq_left (not_lt.mp h), max_eq_left (by linarith [not_lt.mp h])]

/-- Each partner's tax: the table on their share of the joint income less their own carried losses.
-/
lemma jaarPartners_belasting {cB cP : Euro} (hB : 0 ≤ cB) (hP : 0 ≤ cP) (rB rP a : Euro) :
    (jaarPartners pAangenomen ⟨cB⟩ ⟨cP⟩ rB rP a).1.1 =
        belasting pAangenomen (a * gezamenlijkInkomenVoorAftrek pAangenomen rB rP - cB) ∧
      (jaarPartners pAangenomen ⟨cB⟩ ⟨cP⟩ rB rP a).2.1 =
        belasting pAangenomen ((1 - a) * gezamenlijkInkomenVoorAftrek pAangenomen rB rP - cP) := by
  simp only [jaarPartners, jaarInkomen, belasting, belastbaarInkomen, verrekendVerlies,
    inkomenPartner, sub_zero]
  constructor <;> congr 1 <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- A partner's tax on a share `s ≥ 0` of the joint income, without carried losses. -/
lemma belasting_aandeel {s : Euro} (hs : 0 ≤ s) (rB rP : Euro) :
    belasting pAangenomen (s * gezamenlijkInkomenVoorAftrek pAangenomen rB rP - 0) =
      pct 35.5 * (s * max 0 (rB + rP - 3600)) +
        pct 3 * max 0 (s * max 0 (rB + rP - 3600) - 60000) := by
  have hm : max 0 (s * gezamenlijkInkomenVoorAftrek pAangenomen rB rP) =
      s * max 0 (rB + rP - 3600) := by
    rw [← max_zero_gezamenlijk, mul_max_of_nonneg _ _ hs, mul_zero]
  rw [sub_zero, belasting_aangenomen_eq, hm,
    ← max_zero_max_zero_sub (by norm_num : (0 : Euro) ≤ 60000), hm]

/-- Pooling never uses more than the two separate allowances. -/
lemma gezamenlijk_le_som (rB rP : Euro) :
    max 0 (rB + rP - 3600) ≤ max 0 (rB - 1800) + max 0 (rP - 1800) :=
  max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (by linarith [le_max_right 0 (rB - 1800), le_max_right 0 (rP - 1800)])

/-! ## 1. Partners -/

/-- Under the new box 3 full-year partners share an allowance of € 3.600: it comes off a positive
joint result, not below nil, and not off a negative one.
Exact claim: `gezamenlijkInkomenVoorAftrek pAangenomen rB rP` is `max 0 (rB + rP − 3.600)` if
`rB + rP > 0` and `rB + rP` otherwise (art. 5.2 lid 3, 5.40). -/
theorem gezamenlijk_heffingsvrij_3600 (rB rP : Euro) :
    gezamenlijkInkomenVoorAftrek pAangenomen rB rP =
      if 0 < rB + rP then max 0 (rB + rP - 3600) else rB + rP := by
  simp only [gezamenlijkInkomenVoorAftrek, verminderdTotNihil]
  norm_num [pAangenomen]

/-- However partners split their joint income under the new box 3, the two shares add up to the
whole.
Exact claim: `inkomenPartner g a 0 + inkomenPartner g (1 − a) 0 = g` for every `g` and `a` (art. 5.2
lid 2, 2.17 lid 2). -/
theorem split_telt_op (g a : Euro) : inkomenPartner g a 0 + inkomenPartner g (1 - a) 0 = g := by
  simp only [inkomenPartner]
  ring

/-- In one year of the new box 3 without carried losses, what two singles pay minus what they pay as
partners is exactly 35,5% of the allowance and losses that pooling uses, plus 3% of the difference
between the singles' and the couple's income above € 60.000.
Exact claim: for every `rB`, `rP` and share `0 ≤ a ≤ 1`, with `x = max 0 (rB − 1.800)`,
`y = max 0 (rP − 1.800)` and `G = max 0 (rB + rP − 3.600)`, the difference is `35,5% · (x + y − G) +
3% · (max 0 (rB − 61.800) + max 0 (rP − 61.800) − max 0 (a·G − 60.000) − max 0 ((1 − a)·G −
60.000))` (art. 5.2 lid 1 to 3, 2.17 lid 2, 5.40, 2.13). -/
theorem alleenstaanden_min_partners (rB rP : Euro) {a : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 -
        ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) =
      pct 35.5 * (max 0 (rB - 1800) + max 0 (rP - 1800) - max 0 (rB + rP - 3600)) +
        pct 3 * (max 0 (rB - 61800) + max 0 (rP - 61800) -
          max 0 (a * max 0 (rB + rP - 3600) - 60000) -
          max 0 ((1 - a) * max 0 (rB + rP - 3600) - 60000)) := by
  obtain ⟨hB, hP⟩ := jaarPartners_belasting le_rfl le_rfl rB rP a
  rw [hB, hP, belasting_aandeel ha0, belasting_aandeel (by linarith), jaar_alleen, jaar_alleen]
  ring

/-- With the default 50/50 split, partners never pay more tax in a year of the new box 3 than the
same two people would as singles, when neither carries losses.
Exact claim: for every `rB` and `rP`, the couple's tax with share 1/2 is at most the sum of the two
single taxes (art. 5.2 lid 1 to 3, 2.17 lid 3, 2.13). -/
theorem helft_nooit_meer (rB rP : Euro) :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP aandeelZonderKeuze).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP aandeelZonderKeuze).2.1 ≤
      (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 := by
  have h := alleenstaanden_min_partners rB rP (a := aandeelZonderKeuze)
    (by norm_num [aandeelZonderKeuze]) (by norm_num [aandeelZonderKeuze])
  have hs := gezamenlijk_le_som rB rP
  have h12 : (1 : Euro) - aandeelZonderKeuze = aandeelZonderKeuze := by decide +kernel
  have hm : max 0 (aandeelZonderKeuze * max 0 (rB + rP - 3600) - 60000) ≤
      (max 0 (rB - 61800) + max 0 (rP - 61800)) / 2 := by
    apply max_le
    · linarith [le_max_left 0 (rB - 61800), le_max_left 0 (rP - 61800)]
    · simp only [aandeelZonderKeuze]
      rcases max_cases 0 (rB + rP - 3600) with ⟨hg, _⟩ | ⟨hg, _⟩ <;> rw [hg] <;>
        linarith [le_max_left 0 (rB - 61800), le_max_left 0 (rP - 61800),
          le_max_right 0 (rB - 61800), le_max_right 0 (rP - 61800)]
  rw [h12] at h
  simp only [pct] at h
  linarith

/-- When the couple pays less than two singles, read off from `alleenstaanden_min_partners`. -/
lemma partners_minder_iff (rB rP : Euro) {a : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1 <
        (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 ↔
      pct 3 * (max 0 (a * max 0 (rB + rP - 3600) - 60000) +
          max 0 ((1 - a) * max 0 (rB + rP - 3600) - 60000)) <
        pct 35.5 * (max 0 (rB - 1800) + max 0 (rP - 1800) - max 0 (rB + rP - 3600)) +
          pct 3 * (max 0 (rB - 61800) + max 0 (rP - 61800)) := by
  have h := alleenstaanden_min_partners rB rP ha0 ha1
  constructor <;> intro <;> linarith

/-- When the couple pays more than two singles, read off from `alleenstaanden_min_partners`. -/
lemma partners_meer_iff (rB rP : Euro) {a : Euro} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 <
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1 ↔
      pct 35.5 * (max 0 (rB - 1800) + max 0 (rP - 1800) - max 0 (rB + rP - 3600)) +
          pct 3 * (max 0 (rB - 61800) + max 0 (rP - 61800)) <
        pct 3 * (max 0 (a * max 0 (rB + rP - 3600) - 60000) +
          max 0 ((1 - a) * max 0 (rB + rP - 3600) - 60000)) := by
  have h := alleenstaanden_min_partners rB rP ha0 ha1
  constructor <;> intro <;> linarith

/-- Under the new box 3, when both partners have a result between € 1.800 and € 61.800 and no
carried losses, they pay more than two singles exactly when their split gives one of them more than
€ 60.000 of income.
Exact claim: with `g = rB + rP − 3.600` and `0 ≤ a ≤ 1`, the couple pays
`3% · (max 0 (a·g − 60.000) + max 0 ((1 − a)·g − 60.000))` more, which is positive iff
`60.000 < a·g ∨ 60.000 < (1 − a)·g` (art. 5.2 lid 1 to 3, 2.17 lid 2, 2.13). -/
theorem partners_meer_iff_aandeel_boven_schijf {rB rP a : Euro} (hB : 1800 ≤ rB) (hB' : rB ≤ 61800)
    (hP : 1800 ≤ rP) (hP' : rP ≤ 61800) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) -
        ((jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1) =
      pct 3 * (max 0 (a * (rB + rP - 3600) - 60000) +
        max 0 ((1 - a) * (rB + rP - 3600) - 60000)) ∧
    ((jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 <
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1 ↔
      60000 < a * (rB + rP - 3600) ∨ 60000 < (1 - a) * (rB + rP - 3600)) := by
  have h := alleenstaanden_min_partners rB rP ha0 ha1
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rP - 1800),
    max_eq_left (by linarith : rB - 61800 ≤ 0), max_eq_left (by linarith : rP - 61800 ≤ 0)] at h
  have he : ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) -
        ((jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1) =
      pct 3 * (max 0 (a * (rB + rP - 3600) - 60000) +
        max 0 ((1 - a) * (rB + rP - 3600) - 60000)) := by
    linarith
  refine ⟨he, ?_⟩
  have h1 := le_max_left 0 (a * (rB + rP - 3600) - 60000)
  have h2 := le_max_left 0 ((1 - a) * (rB + rP - 3600) - 60000)
  have h3 := le_max_right 0 (a * (rB + rP - 3600) - 60000)
  have h4 := le_max_right 0 ((1 - a) * (rB + rP - 3600) - 60000)
  simp only [pct] at he
  constructor
  · intro hlt
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    rw [max_eq_left (by linarith [hn.1]), max_eq_left (by linarith [hn.2])] at he
    linarith
  · rintro (h5 | h5) <;> linarith

/-- Under the new box 3, partners with the 50/50 split, both with a result above € 1.800 and without
carried losses, pay the same as two singles when their own taxable incomes are both below or both
above € 60.000.
Exact claim: for `1.800 ≤ rB, rP` with both at most 61.800 or both at least 61.800, the couple's tax
equals the two single taxes (art. 5.2 lid 1 to 3, 2.17 lid 3, 2.13). -/
theorem helft_zelfde_kant {rB rP : Euro} (hB : 1800 ≤ rB) (hP : 1800 ≤ rP)
    (hz : (rB ≤ 61800 ∧ rP ≤ 61800) ∨ (61800 ≤ rB ∧ 61800 ≤ rP)) :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP aandeelZonderKeuze).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP aandeelZonderKeuze).2.1 =
      (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 := by
  have h := alleenstaanden_min_partners rB rP (a := aandeelZonderKeuze)
    (by norm_num [aandeelZonderKeuze]) (by norm_num [aandeelZonderKeuze])
  simp only [aandeelZonderKeuze] at h ⊢
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rP - 1800)] at h
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [max_eq_left (by linarith : rB - 61800 ≤ 0), max_eq_left (by linarith : rP - 61800 ≤ 0),
      max_eq_left (by linarith : 1 / 2 * (rB + rP - 3600) - 60000 ≤ 0),
      max_eq_left (by linarith : (1 - 1 / 2) * (rB + rP - 3600) - 60000 ≤ 0)] at h
    simp only [pct] at h
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ rB - 61800), max_eq_right (by linarith : 0 ≤ rP - 61800),
      max_eq_right (by linarith : 0 ≤ 1 / 2 * (rB + rP - 3600) - 60000),
      max_eq_right (by linarith : 0 ≤ (1 - 1 / 2) * (rB + rP - 3600) - 60000)] at h
    simp only [pct] at h
    linarith

/-- Under the new box 3, partners with the 50/50 split save tax when their own taxable incomes lie
on different sides of € 60.000: exactly 3% of the smaller distance to it, when both have a result
above € 1.800 and no carried losses.
Exact claim: for `1.800 ≤ rP ≤ 61.800 ≤ rB`, the two single taxes minus the couple's tax are
`3% · min (rB − 61.800) (61.800 − rP)` (art. 5.2 lid 1 to 3, 2.17 lid 3, 2.13). -/
theorem helft_andere_kant {rB rP : Euro} (hP : 1800 ≤ rP) (hP' : rP ≤ 61800) (hB : 61800 ≤ rB) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 -
        ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP aandeelZonderKeuze).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP aandeelZonderKeuze).2.1) =
      pct 3 * min (rB - 61800) (61800 - rP) := by
  rw [alleenstaanden_min_partners rB rP (by norm_num [aandeelZonderKeuze])
    (by norm_num [aandeelZonderKeuze])]
  simp only [aandeelZonderKeuze]
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rP - 1800),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 61800),
    max_eq_left (by linarith : rP - 61800 ≤ 0)]
  simp only [pct, max_def, min_def]
  split_ifs <;> linarith

/-- Under the new box 3, a partner with a result below € 1.800 passes the unused part of the
allowance on: the couple saves 35,5% of it, whatever the split, when the joint result is at least
€ 3.600 and the other result at most € 61.800.
Exact claim: for `rP ≤ 1.800`, `3.600 ≤ rB + rP`, `rB ≤ 61.800`, `0 ≤ a ≤ 1` and no carried losses,
the two single taxes minus the couple's tax are `35,5% · (1.800 − rP)` (art. 5.2 lid 1 to 3, 2.17
lid 2, 2.13). For a negative `rP` this includes the set-off of that loss, which a single would carry
forward above € 500 (5.65). -/
theorem ongebruikte_vrijstelling_gaat_over {rB rP a : Euro} (hP : rP ≤ 1800)
    (hs : 3600 ≤ rB + rP) (hB : rB ≤ 61800) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (jaar pAangenomen ⟨0⟩ rB).1 + (jaar pAangenomen ⟨0⟩ rP).1 -
        ((jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).1.1 +
          (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ rB rP a).2.1) =
      pct 35.5 * (1800 - rP) := by
  rw [alleenstaanden_min_partners rB rP ha0 ha1]
  have hB1 : 1800 ≤ rB := by linarith
  rw [max_eq_right (by linarith : (0 : Euro) ≤ rB + rP - 3600),
    max_eq_right (by linarith : (0 : Euro) ≤ rB - 1800),
    max_eq_left (by linarith : rP - 1800 ≤ 0),
    max_eq_left (by linarith : rB - 61800 ≤ 0), max_eq_left (by linarith : rP - 61800 ≤ 0),
    max_eq_left (by nlinarith : a * (rB + rP - 3600) - 60000 ≤ 0),
    max_eq_left (by nlinarith : (1 - a) * (rB + rP - 3600) - 60000 ≤ 0)]
  ring

/-- Under the new box 3, partners with a result of € 60.000 each who put it all on one of them pay
€ 43.014, which is € 1.692 more than two singles and more than they pay with the 50/50 split.
Exact claim: 43.014 for the couple with share 1, and 41.322 for the two singles and for the couple
with share 1/2 (art. 5.2 lid 2 and 3, 2.17 lid 2 and 3, 2.13). The 43.014 is in the government's
answer on the Belastingplan 2027 (Kamerstuk 37 022, E); the division of the € 120.000 over two
people is ours. -/
theorem nota_een_partner_betaalt_meer :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 1).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 1).2.1 = 43014 ∧
      (jaar pAangenomen ⟨0⟩ 60000).1 + (jaar pAangenomen ⟨0⟩ 60000).1 = 41322 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 aandeelZonderKeuze).1.1 +
        (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ 60000 60000 aandeelZonderKeuze).2.1 = 41322 := by
  decide +kernel

/-- Under the new box 3, when one partner carries losses, the 50/50 split can cost tax that two
singles would not pay: with € 10.000 of carried losses and a result of € 11.800 on one side and
nothing on the other, the couple pays € 1.455,50 and the singles nothing.
Exact claim: the kernel computes 0 for the singles, 1.455,50 with share 1/2 and 0 with everything on
the partner who has the losses (art. 5.2 lid 2 and 3, 2.17 lid 2 and 3, 5.67 lid 1, 2.13). -/
theorem met_verliezen_kan_helft_meer_kosten :
    (jaar pAangenomen ⟨10000⟩ 11800).1 + (jaar pAangenomen ⟨0⟩ 0).1 = 0 ∧
      (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 aandeelZonderKeuze).1.1 +
        (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 aandeelZonderKeuze).2.1 = 1455.5 ∧
      (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 1).1.1 +
        (jaarPartners pAangenomen ⟨10000⟩ ⟨0⟩ 11800 0 1).2.1 = 0 := by
  decide +kernel

/-! ## 2. Letting for 328 or 327 days (art. 5.15 lid 2 a) -/

/-- Under the new box 3, in a year of 365 days a property you own all year counts as let (nearly)
all the time from 328 let days on.
Exact claim: `nagenoegGeheelVerhuurd n 365 365 = true ↔ 328 ≤ n` (art. 5.15 lid 2 a; the 90%,
rounded down, is from Kamerstuk 36 748 nr. 3, par. 3.7.1). -/
theorem verhuurd_365_iff (n : ℕ) : nagenoegGeheelVerhuurd n 365 365 = true ↔ 328 ≤ n := by
  simp [nagenoegGeheelVerhuurd]

/-- Under the new box 3, in a leap year the line is 329 let days for a property you own all year.
Exact claim: `nagenoegGeheelVerhuurd n 366 366 = true ↔ 329 ≤ n` (art. 5.15 lid 2 a; Kamerstuk
36 748 nr. 3, par. 3.7.1). -/
theorem verhuurd_366_iff (n : ℕ) : nagenoegGeheelVerhuurd n 366 366 = true ↔ 329 ≤ n := by
  simp [nagenoegGeheelVerhuurd]

/-- Under the new box 3, for a property you own for only part of the year the line is 90% of the
days you own it, without rounding.
Exact claim: for `periode ≠ dagenInJaar`, `nagenoegGeheelVerhuurd n periode dagenInJaar = true ↔ 9 ·
periode ≤ 10 · n` (art. 5.15 lid 2 a; not rounding is a model choice). Days under construction do
not count in the period. -/
theorem verhuurd_deeljaar_iff (n periode dagenInJaar : ℕ) (h : periode ≠ dagenInJaar) :
    nagenoegGeheelVerhuurd n periode dagenInJaar = true ↔ 9 * periode ≤ 10 * n := by
  simp [nagenoegGeheelVerhuurd, h]

/-- Under the new box 3, a property that no longer counts as let (nearly) all the time has a higher
result, by exactly the part of the vastgoedbijtelling above the rent.
Exact claim: for any property `o` and any parameters, the result with
`verhuurdNagenoegGeheel := false` is the result with `true` plus
`max 0 (vastgoedbijtelling p o − o.reguliereVoordelen)` (art. 5.15 lid 1 and 2, 5.19). -/
theorem verhuurklif (p : Parameters) (o : OnroerendeZaak) :
    resultaatOnroerendeZaak p { o with verhuurdNagenoegGeheel := false } =
      resultaatOnroerendeZaak p { o with verhuurdNagenoegGeheel := true } +
        max 0 (vastgoedbijtelling p o - o.reguliereVoordelen) := by
  have hv : ∀ b : Bool,
      vastgoedbijtelling p { o with verhuurdNagenoegGeheel := b } = vastgoedbijtelling p o :=
    fun _ => rfl
  simp only [resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling, hv,
    Bool.false_eq_true, false_or, true_or, ↓reduceIte]
  by_cases h : vastgoedbijtelling p o < o.reguliereVoordelen
  · simp only [h, ↓reduceIte]
    rw [max_eq_left (by linarith)]
    ring
  · simp only [h, ↓reduceIte]
    rw [max_eq_right (by linarith)]
    ring

/-- Under the new box 3, one let day less can raise the result of a property: with 327 instead of
328 let days and the same yearly rent, it goes up by the part of 3,35% of its value that is above
the rent.
Exact claim: for any parameters and any property owned for all 365 days, the result with 327 let
days is that with 328 plus `max 0 (3,35% · waarde − rent)` (art. 5.15 lid 1 and 2, 5.19 lid 1; 90%
from Kamerstuk 36 748 nr. 3). -/
theorem een_dag_minder_verhuurd (p : Parameters) (o : OnroerendeZaak) (hj : o.dagenInJaar = 365)
    (hb : o.dagenInBezitNietInAanbouw = 365) :
    resultaatOnroerendeZaak p
        { o with verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 327 365 365 } =
      resultaatOnroerendeZaak p
          { o with verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 328 365 365 } +
        max 0 (p.vastgoedbijtellingPercentage * o.waarde - o.reguliereVoordelen) := by
  have hvb : vastgoedbijtelling p o = p.vastgoedbijtellingPercentage * o.waarde := by
    simp [vastgoedbijtelling, hj, hb]
  rw [show nagenoegGeheelVerhuurd 327 365 365 = false by decide,
    show nagenoegGeheelVerhuurd 328 365 365 = true by decide, verhuurklif, hvb]

/-- Under the new box 3, one let day less (327 instead of 328) at the same yearly rent raises the
tax by 35,5% of the part of the vastgoedbijtelling above the rent, for a single person with only
this property, a rent of at least € 1.800 and a vastgoedbijtelling of at most € 61.800.
Exact claim: for `1.800 ≤ R < 3,35% · W ≤ 61.800`, owned all year, without a sale, costs or carried
losses, the tax goes up by `35,5% · (3,35% · W − R)` (art. 5.15 lid 1 and 2, 5.19 lid 1, 5.3, 5.2
lid 1, 2.13). -/
theorem een_dag_minder_belasting {W R : Euro} (hR : 1800 ≤ R) (hRW : R < pct 3.35 * W)
    (hW : pct 3.35 * W ≤ 61800) :
    (jaar pAangenomen ⟨0⟩ (resultaat 0 (resultaatOnroerendeZaak pAangenomen
        { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := R,
          verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 327 365 365 }) 0 0)).1 =
      (jaar pAangenomen ⟨0⟩ (resultaat 0 (resultaatOnroerendeZaak pAangenomen
          { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
            reguliereVoordelen := R,
            verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 328 365 365 }) 0 0)).1 +
        pct 35.5 * (pct 3.35 * W - R) := by
  have hvb : vastgoedbijtelling pAangenomen
      { waarde := W, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365, reguliereVoordelen := R,
        verhuurdNagenoegGeheel := false } = pct 3.35 * W := by
    simp [vastgoedbijtelling, pAangenomen]
  have hn : ¬ (pct 3.35 * W < R) := not_lt.mpr hRW.le
  rw [show nagenoegGeheelVerhuurd 327 365 365 = false by decide,
    show nagenoegGeheelVerhuurd 328 365 365 = true by decide]
  simp only [resultaat, resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling, hvb,
    Bool.false_eq_true, false_or, true_or, hn, ↓reduceIte, zero_add, add_zero, sub_zero]
  rw [jaar_alleen, jaar_alleen, max_eq_right (by linarith : (0 : Euro) ≤ pct 3.35 * W - 1800),
    max_eq_left (by linarith : pct 3.35 * W - 61800 ≤ 0),
    max_eq_right (by linarith : (0 : Euro) ≤ R - 1800), max_eq_left (by linarith : R - 61800 ≤ 0)]
  simp only [pct]
  ring

/-- Under the new box 3, one let day less can cost € 2.627 of tax: for a home with a WOZ value of
€ 400.000 let for € 6.000 a year, a single owner with nothing else in box 3 pays € 1.491 with 328
let days and € 4.118 with 327.
Exact claim: the result goes from 6.000 to 13.400 (3,35% × 400.000) (art. 5.15 lid 1 and 2, 5.19
lid 1, 5.2 lid 1, 2.13; own computation). -/
theorem klif_woning_400000 :
    resultaatOnroerendeZaak pAangenomen
        { waarde := 400000, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 6000,
          verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 328 365 365 } = 6000 ∧
      resultaatOnroerendeZaak pAangenomen
        { waarde := 400000, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 6000,
          verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 327 365 365 } = 13400 ∧
      (jaar pAangenomen ⟨0⟩ 6000).1 = 1491 ∧ (jaar pAangenomen ⟨0⟩ 13400).1 = 4118 ∧
      (4118 : Euro) - 1491 = 2627 := by
  decide +kernel

/-! ## 3. Small cash holdings (art. 5.56 onderdeel d) -/

/-- Cash, chip money and vouchers up to the exempt amount are no asset at all (art. 5.56 onderdeel
d). -/
lemma contantGeld_tot_drempel (v : ContantGeldBedragen) (partner : Bool) {bedrag : Euro}
    (h : bedrag ≤ contantGeldDrempel v partner) : contantGeldBezitting v partner bedrag = 0 :=
  max_eq_left (by linarith)

/-- Above the exempt amount only the excess is an asset (art. 5.56 onderdeel d). -/
lemma contantGeld_boven_drempel (v : ContantGeldBedragen) (partner : Bool) {bedrag : Euro}
    (h : contantGeldDrempel v partner ≤ bedrag) :
    contantGeldBezitting v partner bedrag = bedrag - contantGeldDrempel v partner :=
  max_eq_right (by linarith)

/-- The cash exemption of the new box 3 has no cliff: one euro more cash never adds more than one
euro of assets.
Exact claim: `|contantGeldBezitting x − contantGeldBezitting y| ≤ |x − y|`, and more cash never
means fewer assets (art. 5.56 onderdeel d). The exemption for death-cover insurance in the current
law does have a cliff (Wet IB 2001 art. 5.10 a). -/
theorem contantGeld_geen_klif (v : ContantGeldBedragen) (partner : Bool) (x y : Euro) :
    |contantGeldBezitting v partner x - contantGeldBezitting v partner y| ≤ |x - y| ∧
      (x ≤ y → contantGeldBezitting v partner x ≤ contantGeldBezitting v partner y) := by
  simp only [contantGeldBezitting, voorZoverMeerDan]
  constructor
  · rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;>
      linarith [neg_abs_le (x - y), le_abs_self (x - y)]
  · intro hxy
    exact max_le_max le_rfl (by linarith)

/-- Under the new box 3 full-year partners get exactly twice the cash exemption of one person.
Exact claim: 661 and 2 · 661 in the bill, and 672 and 2 · 672 with the 2026 amounts that stand in
for those of the start year (art. 5.56 onderdeel d, art. VI lid 2 a; Wet IB 2001 art. 5.10 d on 1
January 2026). -/
theorem contantGeld_drempels :
    contantGeldDrempel contantGeldBedragenWetsvoorstel false = 661 ∧
      contantGeldDrempel contantGeldBedragenWetsvoorstel true = 2 * 661 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 false = 672 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 true = 2 * 672 := by
  decide +kernel

/-- With the 2026 amounts, € 672 of cash is no asset in the new box 3 and € 673 adds exactly € 1;
for full-year partners the same holds at € 1.344 and € 1.345.
Exact claim: `contantGeldBezitting` is 0, 1, 0 and 1 for these four amounts (art. 5.56 onderdeel d,
art. VI lid 2 a). -/
theorem contantGeld_drempel_2026 :
    contantGeldBezitting contantGeldBedragenArtVI2026 false 672 = 0 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 false 673 = 1 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 true 1344 = 0 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 true 1345 = 1 := by
  decide +kernel

/-- In the yearly growth, cash counts only through the change in the part above the exempt amount
(art. 5.56 onderdeel d, 5.8 lid 1). -/
lemma contantGeld_aanwas (b : BezittingenEnSchulden) (v : ContantGeldBedragen) (partner : Bool)
    (cb ce : Euro) :
    vermogensaanwas (b.metContantGeld v partner cb ce) =
      vermogensaanwas b +
        (contantGeldBezitting v partner ce - contantGeldBezitting v partner cb) := by
  simp only [vermogensaanwas, BezittingenEnSchulden.metContantGeld]
  ring

/-- Under the new box 3, if your cash is above the exempt amount at the start and the end of the
year, the whole change in it counts as yearly growth, and if it is below that amount at both
moments, it does not count at all.
Exact claim: the vermogensaanwas with cash is the one without it plus `ce − cb`, or the same, where
`cb` and `ce` are the cash at the start and the end (art. 5.56 onderdeel d, 5.8 lid 1). -/
theorem contantGeld_alleen_bij_overschrijding (b : BezittingenEnSchulden) (v : ContantGeldBedragen)
    (partner : Bool) (cb ce : Euro) :
    (contantGeldDrempel v partner ≤ cb → contantGeldDrempel v partner ≤ ce →
        vermogensaanwas (b.metContantGeld v partner cb ce) = vermogensaanwas b + (ce - cb)) ∧
      (cb ≤ contantGeldDrempel v partner → ce ≤ contantGeldDrempel v partner →
        vermogensaanwas (b.metContantGeld v partner cb ce) = vermogensaanwas b) := by
  constructor
  · intro hb he
    rw [contantGeld_aanwas, contantGeld_boven_drempel v partner hb,
      contantGeld_boven_drempel v partner he]
    ring
  · intro hb he
    rw [contantGeld_aanwas, contantGeld_tot_drempel v partner hb,
      contantGeld_tot_drempel v partner he]
    ring

/-! ## 4. Special cases -/

/-- Under the new box 3, when someone with an unused loss from the partner split dies and both
partners were resident, the survivor takes over the whole loss.
Exact claim: for the survivor's state `sO`, the deceased's state `sD` after the year of death and
`sD.teVerrekenenVerliezen ≤ u` (all of it from the split), the survivor's carried losses become
`sO + sD` (art. 5.67 lid 3). -/
theorem verlies_gaat_over (sO sD : Jaarstaat) {u : Euro} (hu : sD.teVerrekenenVerliezen ≤ u) :
    (sO.naOverlijdenPartner sD u true).teVerrekenenVerliezen =
      sO.teVerrekenenVerliezen + sD.teVerrekenenVerliezen := by
  simp [Jaarstaat.naOverlijdenPartner, verliesOvergangBijOverlijden, min_eq_right hu]

/-- Under the new box 3, if one of the partners was not a resident (or qualifying non-resident)
taxpayer at the death, the deceased's loss is gone.
Exact claim: `sO.naOverlijdenPartner sD u false = sO` (art. 5.67 lid 3, «mits»). -/
theorem verlies_vervalt (sO sD : Jaarstaat) (u : Euro) :
    sO.naOverlijdenPartner sD u false = sO := by
  simp [Jaarstaat.naOverlijdenPartner, verliesOvergangBijOverlijden]

/-- Under the new box 3, partners with a joint loss of € 21.000 lose € 500 more of it with the 50/50
split than with everything on one of them, because the € 500 threshold is per person. If that one
dies in the next year, the € 20.500 passes to the survivor.
Exact claim: with everything on the partner who dies after a year with a nil result, the survivor
has 20.500 of losses. With the 50/50 split each has 10.000 (art. 5.2 lid 2 and 3, 5.65, 5.67 lid 1
and 3). -/
theorem verlies_overlijden_voorbeeld :
    let j1 := jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-10500) (-10500) 1
    let doodsjaar := jaar pAangenomen j1.1.2 0
    let half := jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-10500) (-10500) aandeelZonderKeuze
    (j1.2.2.naOverlijdenPartner doodsjaar.2 20500 true).teVerrekenenVerliezen = 20500 ∧
      half.1.2.teVerrekenenVerliezen = 10000 ∧ half.2.2.teVerrekenenVerliezen = 10000 := by
  decide +kernel

/-- Under the new box 3 a gain that your carried losses absorb costs no tax, but it still counts in
full in your verzamelinkomen.
Exact claim: for a result `r ≥ 1.800` and carried losses `c ≥ r − 1.800`, the year's tax is 0 and
the verzamelinkomen is `w + (r − 1.800)` for box 1 income `w` and nothing in box 2 (art. 2.18, 5.1,
5.2 lid 1, 5.67 lid 1, 2.13). -/
theorem verzamelinkomen_voor_verliezen {r c : Euro} (hr : 1800 ≤ r) (hc : r - 1800 ≤ c) (w : Euro) :
    (jaar pAangenomen ⟨c⟩ r).1 = 0 ∧
      verzamelinkomen w 0 (inkomen pAangenomen r 0) 0 = w + (r - 1800) := by
  constructor
  · rw [jaar_aangenomen (by linarith)]
    exact belasting_aangenomen_of_nonpos (by linarith)
  · have hr0 : (0 : Euro) < r := by linarith
    simp only [verzamelinkomen, inkomen, verminderdTotNihil, pAangenomen, hr0, ↓reduceIte,
      sub_zero, add_zero]
    rw [max_eq_right (by linarith)]

/-- Under the new box 3, a property that leaves box 3 without a sale, or whose owner dies, adds its
gain at market value to that year's result, as a sale without costs would.
Exact claim: `resultaatOnroerendeZaak p (o.metFictieveVervreemding w vp) = resultaatOnroerendeZaak p
o + (w − vp)` for every market value `w` and acquisition price `vp` (art. 5.31, 5.37 lid 1, 5.15
lid 1 b, 5.21). -/
theorem fictieve_vervreemding_resultaat (p : Parameters) (o : OnroerendeZaak) (w vp : Euro) :
    resultaatOnroerendeZaak p (o.metFictieveVervreemding w vp) =
      resultaatOnroerendeZaak p o + (w - vp) := by
  have h : reguliereVoordelenDanWelVastgoedbijtelling p (o.metFictieveVervreemding w vp) =
      reguliereVoordelenDanWelVastgoedbijtelling p o := rfl
  simp only [resultaatOnroerendeZaak, h]
  simp only [OnroerendeZaak.metFictieveVervreemding, fictiefVervreemdingsvoordeel,
    vervreemdingsvoordeel, overdrachtsprijs]
  ring

/-- Under the new box 3, a death taxes the same gain on a holding of shares or other financial
instruments as selling all of it at market value.
Exact claim: for a holding `q` with `q.aantal ≠ 0` and market value `w`, the gain of art. 5.37 lid 1
equals that of `q.vervreemd q.aantal w` (art. 5.37 lid 1, 5.21, 5.26). -/
theorem overlijden_gelijk_aan_verkoop (q : Positie) (hq : q.aantal ≠ 0) (w : Euro) :
    (vervreemdingsvoordelenBijOverlijden [] [(q, w)]).2 = (q.vervreemd q.aantal w).1 := by
  simp only [vervreemdingsvoordelenBijOverlijden, fictiefVervreemdingsvoordeel, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Positie.vervreemd,
    Positie.gemiddeldeVerkrijgingsprijs, vervreemdingsvoordeel, overdrachtsprijs, sub_zero]
  field_simp

/-- Under the new box 3, the price you paid for a call option counts as part of the cost of the
shares you buy with it.
Exact claim: buying `n ≠ 0` units by exercising an option bought for `c` at strike `K`, starting
from no holding, and later selling them all for `op` gives a gain of `op − (K + c)` (art. 5.29
lid 1, 5.21, 5.26). -/
theorem koopoptie_uitoefenen_dan_verkopen {n : ℚ} (hn : n ≠ 0) (K c op : Euro) :
    ((Positie.verkrijgDoorUitoefening ⟨0, 0⟩ n K c).vervreemd n op).1 = op - (K + c) := by
  simp only [Positie.verkrijgDoorUitoefening, Positie.verkrijg, Positie.vervreemd,
    Positie.gemiddeldeVerkrijgingsprijs, vervreemdingsvoordeel, zero_add]
  field_simp

end NlTax.Theorems.WerkelijkRendementExtra
