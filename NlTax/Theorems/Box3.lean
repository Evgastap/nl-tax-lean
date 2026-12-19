import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import NlTax.Inkomstenbelasting
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Rat

/-!
# Theorems: box 3 in 2026, the forfait and the tegenbewijsregeling

Results about `NlTax.Box3` (Wet IB 2001 art. 2.13, 2.17, 5.1 to 5.5, 5.20, 5.25 to 5.28; UB IB 2001
art. 17a) under `p2026Wettekst` (1,37% / 6% / 2,70%, the statute text that applies to 2026 today)
and `p2026Voorlopig` (1,28% / 6% / 2,70%, the Belastingdienst's provisional percentages). General
theorems take any `Parameters` with the sign conditions they need; both 2026 sets meet them.

## In this file
1. Without the tegenbewijsregeling the forfait is due on a loss, and the tax can be any multiple of
   a positive actual return.
2. With the tegenbewijsregeling the income is at most the actual return (nil after a loss) and at
   most the forfait, also in the whole 2026 assessment.
3. Partners: the joint computation of art. 5.2 lid 5 against two single computations, an exact
   formula for the difference, and instances in both directions.
4. The forfait as a function of wealth: continuous (no cliff at the heffingvrij vermogen),
   monotone in each category; moving bank money to other assets or into debt repayment changes it
   by an exact amount; the effective percentage has no upper bound.
5. The leegwaarderatio table makes the value of a let home jump at each row boundary.
6. Debts up to the threshold of art. 5.3 lid 3 f do not count.

## Left out
Every statement takes values after exemptions and valuation (afdelingen 5.2 to 5.4). The cliffs of
art. 5.10 a and UB IB 2001 art. 17a lid 6 are in `NlTax.Theorems.Box3Vrijstellingen`; section 5
covers the table without art. 17a lid 4 and 6.

## Findings (claims that are false, each proved false below)
* "Moving bank money to other assets raises the forfait by (6% − bank%) · g/G per euro": false
  when the floor of art. 5.2 lid 2 binds (`bank_to_other_assets_needs_unfloored_rendement`).
* "A full-year partnership never costs box 3 tax": false; it can cost € 878,49 (1,37%) or
  € 895,57 (1,28%) for every split (`joint_assessment_costs_more_2026`).
* "Paying off debt with savings lowers box 3 tax": false; while the debt left stays above the
  threshold of art. 5.3 lid 3 f and the rendement is positive, it never lowers the forfait and
  raises it (by (debt% − bank%) · g/G per euro) when the wealth is above the heffingvrij vermogen
  and the debt percentage is above the bank percentage, as in both 2026 sets
  (`repaying_debt_from_savings_raises_voordeel`, `repaying_debt_example_2026`).

## Open legal questions
* The 2026 bank and debt percentages are not final; the sign of the debt-repayment effect rests on
  the bank percentage being below the debt percentage.
* The 100% for a rent of nil (`zero_rent_counts_in_full`) is the model's choice, not the statute.
-/

namespace NlTax.Theorems.Box3

open NlTax NlTax.Box3 Topology Filter

/-! ## Helpers -/

/-- The single deemed benefit written out: `R / G · max 0 (G − H)` (art. 5.2 lid 1 and 2). -/
lemma voordeel_eq (p : Parameters) (v : Vermogen) :
    voordeelUitSparenEnBeleggen p v =
      rendement p .zonderPartner v / rendementsgrondslag p .zonderPartner v *
        max 0 (rendementsgrondslag p .zonderPartner v - p.heffingvrijVermogen) := rfl

/-- A partner's deemed benefit is their share `a` of the joint benefit (art. 5.2 lid 5, 2.17
lid 2). -/
lemma voordeelPartner_eq (p : Parameters) (v : Vermogen) (a : ℚ) :
    voordeelUitSparenEnBeleggenPartner p v a =
      a * (effectiefRendementspercentage p .metPartner v *
        grondslagSparenEnBeleggen p .metPartner v) := by
  simp only [voordeelUitSparenEnBeleggenPartner, toegerekendeGrondslag]
  ring

/-- `R / G · max 0 (G − H)` is never negative when `R ≥ 0` and `H ≥ 0`. -/
lemma share_nonneg {R G H : ℚ} (hH : 0 ≤ H) (hR : 0 ≤ R) : 0 ≤ R / G * max 0 (G - H) := by
  rcases le_or_gt G H with h | h
  · rw [max_eq_left (by linarith), mul_zero]
  · exact mul_nonneg (div_nonneg hR (by linarith)) (le_max_left _ _)

/-- `R / G · max 0 (G − H)` grows with `R` and with `G` when `R ≥ 0` and `H ≥ 0`. -/
lemma share_mono {R R' G G' H : ℚ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hRR : R ≤ R') (hGG : G ≤ G') :
    R / G * max 0 (G - H) ≤ R' / G' * max 0 (G' - H) := by
  rcases le_or_gt G H with h | h
  · rw [max_eq_left (by linarith), mul_zero]
    exact share_nonneg hH (hR.trans hRR)
  · have hG : 0 < G := by linarith
    have hG' : 0 < G' := by linarith
    rw [max_eq_right (by linarith), max_eq_right (by linarith), div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_le_div_iff₀ hG hG']
    have h1 : (G - H) * G' ≤ (G' - H) * G := by nlinarith
    have h2 : 0 ≤ (G' - H) * G := by nlinarith
    calc R * (G - H) * G' = R * ((G - H) * G') := by ring
      _ ≤ R * ((G' - H) * G) := mul_le_mul_of_nonneg_left h1 hR
      _ ≤ R' * ((G' - H) * G) := mul_le_mul_of_nonneg_right hRR h2
      _ = R' * (G' - H) * G := by ring

/-- The deemed benefit of one person is never negative when `H ≥ 0`. -/
lemma voordeel_nonneg (p : Parameters) (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen) :
    0 ≤ voordeelUitSparenEnBeleggen p v :=
  share_nonneg hH (le_max_left _ _)

/-- A partner's deemed benefit is never negative when `H ≥ 0` and `a ≥ 0`. -/
lemma voordeelPartner_nonneg (p : Parameters) (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen)
    {a : ℚ} (ha : 0 ≤ a) : 0 ≤ voordeelUitSparenEnBeleggenPartner p v a := by
  rw [voordeelPartner_eq]
  have hH2 : 0 ≤ heffingvrijVermogenVan p .metPartner := by
    simp only [heffingvrijVermogenVan]
    linarith
  exact mul_nonneg ha (share_nonneg hH2 (le_max_left _ _))

/-- Debts up to the threshold count as nil (art. 5.3 lid 3 f). -/
lemma schuldenInAanmerking_eq_zero (p : Parameters) (s : Situatie) (v : Vermogen)
    (h : v.schulden ≤ schuldendrempelVan p s) : schuldenInAanmerking p s v = 0 :=
  max_eq_left (by linarith)

/-- Without debts that count and with non-negative amounts and percentages, the
rendementsgrondslag is bank plus other assets and the rendement is the sum of their returns. -/
lemma zonder_schulden (p : Parameters) (s : Situatie) (v : Vermogen)
    (hrB : 0 ≤ p.rendementBanktegoeden) (hrO : 0 ≤ p.rendementOverigeBezittingen)
    (hb : 0 ≤ v.banktegoeden) (ho : 0 ≤ v.overigeBezittingen)
    (hs : v.schulden ≤ schuldendrempelVan p s) :
    rendementsgrondslag p s v = v.banktegoeden + v.overigeBezittingen ∧
      rendement p s v = p.rendementBanktegoeden * v.banktegoeden +
        p.rendementOverigeBezittingen * v.overigeBezittingen := by
  have hK := schuldenInAanmerking_eq_zero p s v hs
  constructor
  · simp only [rendementsgrondslag, hK, sub_zero]
  · simp only [rendement, hK, mul_zero, sub_zero]
    exact max_eq_right (by positivity)

/-- With only bank balances and no debts that count, the deemed benefit is
`rB · max 0 (t − H)` (art. 5.2 lid 1 and 2, 5.3 lid 3 f). -/
lemma voordeel_bank_only (p : Parameters) (hrB : 0 ≤ p.rendementBanktegoeden)
    (hH : 0 ≤ p.heffingvrijVermogen) (t s : Euro) (hs : s ≤ p.schuldendrempel) :
    voordeelUitSparenEnBeleggen p ⟨t, 0, s⟩ =
      p.rendementBanktegoeden * max 0 (t - p.heffingvrijVermogen) := by
  have hK : schuldenInAanmerking p .zonderPartner ⟨t, 0, s⟩ = 0 :=
    schuldenInAanmerking_eq_zero _ _ _ hs
  rw [voordeel_eq]
  simp only [rendement, rendementsgrondslag, hK, mul_zero, add_zero, sub_zero]
  rcases le_or_gt t p.heffingvrijVermogen with h | h
  · rw [max_eq_left (by linarith : t - p.heffingvrijVermogen ≤ 0)]
    simp
  · have ht : 0 < t := by linarith
    rw [max_eq_right (by positivity : 0 ≤ p.rendementBanktegoeden * t),
      max_eq_right (by linarith : 0 ≤ t - p.heffingvrijVermogen)]
    field_simp

/-- The rendementsgrondslag is continuous in (bank, other assets, debts). -/
lemma rendementsgrondslag_continuous (p : Parameters) (s : Situatie) :
    Continuous fun x : ℚ × ℚ × ℚ => rendementsgrondslag p s ⟨x.1, x.2.1, x.2.2⟩ := by
  unfold rendementsgrondslag schuldenInAanmerking voorZoverMeerDan
  fun_prop

/-- The rendement is continuous in (bank, other assets, debts). -/
lemma rendement_continuous (p : Parameters) (s : Situatie) :
    Continuous fun x : ℚ × ℚ × ℚ => rendement p s ⟨x.1, x.2.1, x.2.2⟩ := by
  unfold rendement schuldenInAanmerking voorZoverMeerDan
  fun_prop

/-- Effective percentage times grondslag is continuous in (bank, other assets, debts) when the
heffingvrij vermogen that applies is positive. -/
lemma deemed_benefit_continuous (p : Parameters) (s : Situatie)
    (hH : 0 < heffingvrijVermogenVan p s) :
    Continuous fun x : ℚ × ℚ × ℚ =>
      effectiefRendementspercentage p s ⟨x.1, x.2.1, x.2.2⟩ *
        grondslagSparenEnBeleggen p s ⟨x.1, x.2.1, x.2.2⟩ := by
  have hG := rendementsgrondslag_continuous p s
  have hR := rendement_continuous p s
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : rendementsgrondslag p s ⟨x.1, x.2.1, x.2.2⟩ < heffingvrijVermogenVan p s
  · refine (continuousAt_const : ContinuousAt (fun _ : ℚ × ℚ × ℚ => (0 : ℚ)) x).congr ?_
    filter_upwards [(hG.tendsto x).eventually (eventually_lt_nhds hx)] with y hy
    simp only [grondslagSparenEnBeleggen, voorZoverMeerDan]
    rw [max_eq_left (by linarith), mul_zero]
  · have hne : rendementsgrondslag p s ⟨x.1, x.2.1, x.2.2⟩ ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hH (not_lt.mp hx))
    simp only [effectiefRendementspercentage, grondslagSparenEnBeleggen, voorZoverMeerDan]
    exact (hR.continuousAt.div hG.continuousAt hne).mul
      (continuous_const.max (hG.sub continuous_const)).continuousAt

/-- Effective percentage times grondslag grows with bank balances and other assets and falls with
debts, when the percentages and the heffingvrij vermogen are not negative. -/
lemma deemed_benefit_mono (p : Parameters) (s : Situatie) (hrB : 0 ≤ p.rendementBanktegoeden)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hrS : 0 ≤ p.rendementSchulden)
    (hH : 0 ≤ heffingvrijVermogenVan p s) (v w : Vermogen) (hb : v.banktegoeden ≤ w.banktegoeden)
    (ho : v.overigeBezittingen ≤ w.overigeBezittingen) (hs : w.schulden ≤ v.schulden) :
    effectiefRendementspercentage p s v * grondslagSparenEnBeleggen p s v ≤
      effectiefRendementspercentage p s w * grondslagSparenEnBeleggen p s w := by
  have hK : schuldenInAanmerking p s w ≤ schuldenInAanmerking p s v :=
    max_le_max le_rfl (by linarith)
  have hR : rendement p s v ≤ rendement p s w := by
    have h1 := mul_le_mul_of_nonneg_left hb hrB
    have h2 := mul_le_mul_of_nonneg_left ho hrO
    have h3 := mul_le_mul_of_nonneg_left hK hrS
    exact max_le_max le_rfl (by linarith)
  have hG : rendementsgrondslag p s v ≤ rendementsgrondslag p s w := by
    unfold rendementsgrondslag
    linarith
  exact share_mono hH (le_max_left _ _) hR hG

/-- With no bank balance, other assets `100.000 + K` and debts `3.800 + K`, the
rendementsgrondslag is 100.000 and the rendement 6.000 + 3,3% · K, under the 2026 threshold,
other-asset and debt percentages. -/
lemma leveraged_wealth (p : Parameters) (hp : p.schuldendrempel = 3800)
    (hO : p.rendementOverigeBezittingen = pct 6) (hS : p.rendementSchulden = pct 2.70) (K : ℚ)
    (hK : 0 ≤ K) :
    rendementsgrondslag p .zonderPartner ⟨0, 100000 + K, 3800 + K⟩ = 100000 ∧
    rendement p .zonderPartner ⟨0, 100000 + K, 3800 + K⟩ = 6000 + 33 / 1000 * K := by
  have hK' : schuldenInAanmerking p .zonderPartner ⟨0, 100000 + K, 3800 + K⟩ = K := by
    simp only [schuldenInAanmerking, voorZoverMeerDan, schuldendrempelVan, hp]
    rw [max_eq_right (by linarith)]
    ring
  constructor
  · simp only [rendementsgrondslag, hK']
    ring
  · simp only [rendement, hK', hO, hS, mul_zero, zero_add]
    rw [max_eq_right (by norm_num [pct]; linarith)]
    norm_num [pct]
    ring

/-! ## 1. Without the tegenbewijsregeling: tax on a loss, and no bound on the effective rate -/

/-- Without debts that count, your deemed benefit is between the bank percentage and the
other-asset percentage of your wealth above the heffingvrij vermogen.
For `0 ≤ rB ≤ rO`, `H ≥ 0`, `B, O ≥ 0` and `schulden ≤ schuldendrempel` (2026: € 3.800):
`rB · max 0 (B + O − H) ≤ voordeel ≤ rO · max 0 (B + O − H)` (art. 5.2 lid 1 and 2, 5.3 lid 3 f). -/
theorem voordeel_between_rates (p : Parameters) (hrB : 0 ≤ p.rendementBanktegoeden)
    (hr : p.rendementBanktegoeden ≤ p.rendementOverigeBezittingen)
    (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen) (hb : 0 ≤ v.banktegoeden)
    (ho : 0 ≤ v.overigeBezittingen) (hs : v.schulden ≤ p.schuldendrempel) :
    p.rendementBanktegoeden * max 0 (v.banktegoeden + v.overigeBezittingen - p.heffingvrijVermogen)
        ≤ voordeelUitSparenEnBeleggen p v ∧
      voordeelUitSparenEnBeleggen p v ≤
        p.rendementOverigeBezittingen *
          max 0 (v.banktegoeden + v.overigeBezittingen - p.heffingvrijVermogen) := by
  obtain ⟨hG, hR⟩ := zonder_schulden p .zonderPartner v hrB (hrB.trans hr) hb ho hs
  rw [voordeel_eq, hG, hR]
  rcases le_or_gt (v.banktegoeden + v.overigeBezittingen) p.heffingvrijVermogen with h | h
  · rw [max_eq_left (by linarith)]
    simp
  · have hpos : 0 < v.banktegoeden + v.overigeBezittingen := by linarith
    have hx : 0 ≤ v.banktegoeden + v.overigeBezittingen - p.heffingvrijVermogen := by linarith
    have hlo : p.rendementBanktegoeden * (v.banktegoeden + v.overigeBezittingen) ≤
        p.rendementBanktegoeden * v.banktegoeden +
          p.rendementOverigeBezittingen * v.overigeBezittingen := by
      nlinarith [mul_le_mul_of_nonneg_right hr ho]
    have hhi : p.rendementBanktegoeden * v.banktegoeden +
          p.rendementOverigeBezittingen * v.overigeBezittingen ≤
        p.rendementOverigeBezittingen * (v.banktegoeden + v.overigeBezittingen) := by
      nlinarith [mul_le_mul_of_nonneg_right hr hb]
    rw [max_eq_right hx, div_mul_eq_mul_div]
    constructor
    · rw [le_div_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_right hlo hx]
    · rw [div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_right hhi hx]

/-- In 2026, without the tegenbewijsregeling, a single person's box 3 tax is at least 0,4932%
(1,37%) or 0,4608% (1,28%) and at most 2,16% of their bank balances plus other assets above
€ 59.357, whatever the actual return was (bounds on the total, not per extra euro).
For `B, O ≥ 0`, debts ≤ € 3.800 and no persoonsgebonden aftrek, with `x = max 0 (B + O − 59.357)`:
`36% · rB · x ≤ tax ≤ 36% · 6% · x` with `rB` = 1,37% (`p2026Wettekst`) or 1,28%
(`p2026Voorlopig`) (art. 2.13, 5.1, 5.2, 5.3 lid 3 f, 5.5). -/
theorem forfait_tax_bounds_2026 (v : Vermogen) (hb : 0 ≤ v.banktegoeden)
    (ho : 0 ≤ v.overigeBezittingen) (hs : v.schulden ≤ 3800) :
    (pct 36 * (pct 1.37 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357)) ≤
        belastingBox3 p2026Wettekst
          (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p2026Wettekst v) none 0) ∧
      belastingBox3 p2026Wettekst
          (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p2026Wettekst v) none 0) ≤
        pct 36 * (pct 6 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357))) ∧
    (pct 36 * (pct 1.28 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357)) ≤
        belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
          (voordeelUitSparenEnBeleggen p2026Voorlopig v) none 0) ∧
      belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
          (voordeelUitSparenEnBeleggen p2026Voorlopig v) none 0) ≤
        pct 36 * (pct 6 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357))) := by
  have e (V : Euro) (hV : 0 ≤ V) : belastbaarInkomenSparenEnBeleggen V none 0 = V := by
    simp only [belastbaarInkomenSparenEnBeleggen, inkomenVoorPersoonsgebondenAftrek,
      verminderdTotNihil, sub_zero]
    exact max_eq_right hV
  have hW := voordeel_between_rates p2026Wettekst (by norm_num [p2026Wettekst, pct])
    (by norm_num [p2026Wettekst, pct]) (by norm_num [p2026Wettekst]) v hb ho hs
  have hV := voordeel_between_rates p2026Voorlopig
    (by norm_num [p2026Voorlopig, p2026Wettekst, pct])
    (by norm_num [p2026Voorlopig, p2026Wettekst, pct])
    (by norm_num [p2026Voorlopig, p2026Wettekst]) v hb ho hs
  have h36 : (0 : ℚ) ≤ pct 36 := by norm_num [pct]
  rw [e _ (voordeel_nonneg p2026Wettekst (by norm_num [p2026Wettekst]) v),
    e _ (voordeel_nonneg p2026Voorlopig (by norm_num [p2026Voorlopig, p2026Wettekst]) v)]
  exact ⟨⟨mul_le_mul_of_nonneg_left hW.1 h36, mul_le_mul_of_nonneg_left hW.2 h36⟩,
    ⟨mul_le_mul_of_nonneg_left hV.1 h36, mul_le_mul_of_nonneg_left hV.2 h36⟩⟩

/-- Without the tegenbewijsregeling you pay box 3 tax on a year in which you lost money: a single
person whose shares of € 1.000.000 fell to € 900.000 pays € 20.317,89.
Wealth `⟨0, 1.000.000, 0⟩`; the year `⟨0, 0, 1.000.000, 900.000, 0, 0⟩` has actual return
−100.000 (art. 5.26 to 5.28). The forfait tax (art. 2.13, 5.1, 5.2) is 25.397.361 / 1.250 under
both 2026 sets (no bank balance, so the bank percentage does not matter); invoking the
tegenbewijsregeling (art. 5.25 lid 1 and 2) brings it to nil. -/
theorem forfait_taxes_a_loss :
    werkelijkRendement ⟨0, 0, 1000000, 900000, 0, 0⟩ = -100000 ∧
    belastingBox3 p2026Wettekst (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 1000000, 0⟩) none 0) = 25397361 / 1250 ∧
    belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 1000000, 0⟩) none 0) = 25397361 / 1250 ∧
    belastingBox3 p2026Wettekst (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 1000000, 0⟩)
        (some (werkelijkRendement ⟨0, 0, 1000000, 900000, 0, 0⟩)) 0) = 0 ∧
    belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 1000000, 0⟩)
        (some (werkelijkRendement ⟨0, 0, 1000000, 900000, 0, 0⟩)) 0) = 0 := by
  decide +kernel

/-- Without the tegenbewijsregeling the box 3 tax can exceed any multiple of the actual return,
so the tax rate on what you really earned has no upper bound.
For every `M` there are wealth `v` and a year `i` starting from it with actual return `W > 0` and
`M · W <` the forfait tax, under both 2026 sets (art. 2.13, 5.1, 5.2, 5.26 to 5.28). The witness:
shares of € 1.000.000 that end the year `1 / (|M| + 1)` euro higher. The tegenbewijsregeling caps
the rate at 36% (`tegenbewijs_caps_box3_tax`). -/
theorem forfait_tax_exceeds_any_multiple_of_actual_return (M : ℚ) :
    ∃ (v : Vermogen) (i : WerkelijkRendementInvoer),
      i.saldoBegin = v.banktegoeden + v.overigeBezittingen - v.schulden ∧
      0 < werkelijkRendement i ∧
      M * werkelijkRendement i <
        belastingBox3 p2026Wettekst
          (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p2026Wettekst v) none 0) ∧
      M * werkelijkRendement i <
        belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
          (voordeelUitSparenEnBeleggen p2026Voorlopig v) none 0) := by
  have hM : 0 < |M| + 1 := by positivity
  have hw : werkelijkRendement ⟨0, 0, 1000000, 1000000 + 1 / (|M| + 1), 0, 0⟩ = 1 / (|M| + 1) := by
    simp only [werkelijkRendement, vermogensaanwas]
    ring
  have hlt : M * (1 / (|M| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one hM]
    linarith [le_abs_self M]
  have hW : belastingBox3 p2026Wettekst
      (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 1000000, 0⟩)
        none 0) = 25397361 / 1250 := by decide +kernel
  have hV : belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
      (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 1000000, 0⟩) none 0) = 25397361 / 1250 := by
    decide +kernel
  refine ⟨⟨0, 1000000, 0⟩, ⟨0, 0, 1000000, 1000000 + 1 / (|M| + 1), 0, 0⟩, by norm_num, ?_, ?_, ?_⟩
  · rw [hw]; positivity
  · rw [hw, hW]; linarith
  · rw [hw, hV]; linarith

/-! ## 2. With the tegenbewijsregeling -/

/-- With the tegenbewijsregeling your box 3 income is at most your actual return (nil if that is
negative) and at most the forfait, and a loss leaves no box 3 income.
For any forfait `V ≥ 0`, actual return `w` and remaining persoonsgebonden aftrek `pga ≥ 0`:
`belastbaar V (some w) pga ≤ min V (max 0 w)`, `≤ belastbaar V none pga`, and `= 0` when
`w ≤ 0` (art. 5.1, 5.25 lid 1 and 2, 6.2 lid 2). -/
theorem tegenbewijs_income_bounds (V w pga : Euro) (hV : 0 ≤ V) (hpga : 0 ≤ pga) :
    0 ≤ belastbaarInkomenSparenEnBeleggen V (some w) pga ∧
    belastbaarInkomenSparenEnBeleggen V (some w) pga ≤ min V (max 0 w) ∧
    belastbaarInkomenSparenEnBeleggen V (some w) pga ≤
      belastbaarInkomenSparenEnBeleggen V none pga ∧
    (w ≤ 0 → belastbaarInkomenSparenEnBeleggen V (some w) pga = 0) := by
  have hnone : inkomenVoorPersoonsgebondenAftrek V none = V := rfl
  simp only [belastbaarInkomenSparenEnBeleggen, verminderdTotNihil,
    inkomenVoorPersoonsgebondenAftrek_some, hnone]
  have hm : 0 ≤ min V (max 0 w) := le_min hV (le_max_left _ _)
  have hmV : min V (max 0 w) ≤ V := min_le_left _ _
  refine ⟨le_max_left _ _, max_le hm (by linarith), max_le_max le_rfl (by linarith),
    fun hw => ?_⟩
  rw [max_eq_left hw, min_eq_right hV]
  exact max_eq_left (by linarith)

/-- With the tegenbewijsregeling your box 3 tax is at most 36% of your actual return (nil after a
loss) and never more than without it.
For parameters with `tarief ≥ 0` and `H ≥ 0`, wealth `v`, actual return `w` and `pga ≥ 0`, with
`T` the tax when the tegenbewijs is invoked: `0 ≤ T ≤ tarief · max 0 w`, `T ≤` the tax without it,
and `T = 0` when `w ≤ 0` (art. 2.13, 5.1, 5.2, 5.25 lid 1 and 2, 6.2 lid 2). -/
theorem tegenbewijs_caps_box3_tax (p : Parameters) (hT : 0 ≤ p.tarief)
    (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen) (w pga : Euro) (hpga : 0 ≤ pga) :
    0 ≤ belastingBox3 p
        (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) (some w) pga) ∧
    belastingBox3 p
        (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) (some w) pga) ≤
      p.tarief * max 0 w ∧
    belastingBox3 p
        (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) (some w) pga) ≤
      belastingBox3 p
        (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) none pga) ∧
    (w ≤ 0 → belastingBox3 p
        (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) (some w) pga) =
          0) := by
  obtain ⟨h0, h1, h2, h3⟩ := tegenbewijs_income_bounds _ w pga (voordeel_nonneg p hH v) hpga
  simp only [belastingBox3]
  refine ⟨mul_nonneg hT h0, mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) hT,
    mul_le_mul_of_nonneg_left h2 hT, fun hw => by rw [h3 hw, mul_zero]⟩

/-- The same for a full-year partner: with the tegenbewijsregeling a partner's box 3 tax is at
most 36% of their part of the joint actual return, and nil when the joint return is a loss.
For a share `a ≥ 0` of the joint grondslag (which fixes the share of the joint actual return),
joint wealth `v`, joint actual return `W` and `pga ≥ 0`: `T ≤ tarief · max 0 (a · W)` and `T = 0`
when `W ≤ 0` (art. 2.13, 2.17 lid 2, 5.2 lid 5, 5.25 lid 1, 2, 4 and 5). -/
theorem tegenbewijs_caps_box3_tax_partner (p : Parameters) (hT : 0 ≤ p.tarief)
    (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen) (W pga a : Euro) (ha : 0 ≤ a)
    (hpga : 0 ≤ pga) :
    belastingBox3 p (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggenPartner p v a)
        (some (toegerekendWerkelijkRendement a W)) pga) ≤ p.tarief * max 0 (a * W) ∧
    (W ≤ 0 →
      belastingBox3 p (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggenPartner p v a)
        (some (toegerekendWerkelijkRendement a W)) pga) = 0) := by
  obtain ⟨-, h1, -, h3⟩ := tegenbewijs_income_bounds _ (toegerekendWerkelijkRendement a W) pga
    (voordeelPartner_nonneg p hH v ha) hpga
  simp only [belastingBox3, toegerekendWerkelijkRendement] at *
  refine ⟨mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) hT, fun hW => ?_⟩
  rw [h3 (mul_nonpos_of_nonneg_of_nonpos ha hW), mul_zero]

/-- In the whole 2026 assessment, a taxpayer who invokes the tegenbewijsregeling pays at most 36%
of the actual return in box 3, and nothing after a loss, whatever their other income.
For every `Aangifte` with `werkelijkRendement = some w`, under `jaar2026` and `jaar2026Voorlopig`:
`belastingSparenEnBeleggen ≤ 36% · max 0 w`, and `= 0` when `w ≤ 0` (art. 2.13, 5.1, 5.25,
6.2 lid 2). The assessment computes box 3 without a partner; `tegenbewijs_caps_box3_tax_partner`
covers partners. -/
theorem assessment_box3_tax_with_tegenbewijs (a : Inkomstenbelasting.Aangifte) (w : Euro)
    (hw : a.werkelijkRendement = some w) :
    (Inkomstenbelasting.belastingSparenEnBeleggen Inkomstenbelasting.jaar2026 a ≤ pct 36 * max 0 w ∧
      (w ≤ 0 → Inkomstenbelasting.belastingSparenEnBeleggen Inkomstenbelasting.jaar2026 a = 0)) ∧
    (Inkomstenbelasting.belastingSparenEnBeleggen Inkomstenbelasting.jaar2026Voorlopig a ≤
        pct 36 * max 0 w ∧
      (w ≤ 0 →
        Inkomstenbelasting.belastingSparenEnBeleggen Inkomstenbelasting.jaar2026Voorlopig a =
          0)) := by
  have hpga (j : Inkomstenbelasting.Jaar) :
      0 ≤ a.persoonsgebondenAftrek - Inkomstenbelasting.persoonsgebondenAftrekBox1 j a := by
    simp only [Inkomstenbelasting.persoonsgebondenAftrekBox1]
    linarith [min_le_left a.persoonsgebondenAftrek
      (max 0 (a.overigInkomenWerkEnWoning + Inkomstenbelasting.saldoEigenWoning j a))]
  simp only [Inkomstenbelasting.belastingSparenEnBeleggen,
    Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen,
    Inkomstenbelasting.voordeelSparenEnBeleggen, hw]
  obtain ⟨-, hW1, -, hW3⟩ := tegenbewijs_caps_box3_tax p2026Wettekst
    (by norm_num [p2026Wettekst, pct]) (by norm_num [p2026Wettekst]) a.vermogen w _
    (hpga Inkomstenbelasting.jaar2026)
  obtain ⟨-, hV1, -, hV3⟩ := tegenbewijs_caps_box3_tax p2026Voorlopig
    (by norm_num [p2026Voorlopig, p2026Wettekst, pct]) (by norm_num [p2026Voorlopig, p2026Wettekst])
    a.vermogen w _ (hpga Inkomstenbelasting.jaar2026Voorlopig)
  exact ⟨⟨hW1, hW3⟩, ⟨hV1, hV3⟩⟩

/-! ## 3. Partners: the joint computation against two single computations -/

/-- For two full-year partners who each own at least the heffingvrij vermogen and have no debts
that count, the joint computation changes their total deemed benefit by an exact amount, which is
positive exactly when the partner with more wealth has the lower effective percentage.
With `G_A, G_B` the single rendementsgrondslagen, `e_A, e_B` the single effective percentages and
`H` the heffingvrij vermogen of one person, for every split `a`:
`V_partner(a) + V_partner(1 − a) − (V_A + V_B) = H · (e_A − e_B) · (G_B − G_A) / (G_A + G_B)`
(art. 2.17 lid 2, 5.2 lid 1, 2 and 5, 5.3 lid 3 f, 5.5). Conditions: `H > 0`, percentages ≥ 0,
partners' threshold at least twice the single one, and each partner with `B, O ≥ 0`, debts ≤ the
single threshold and `G ≥ H`. -/
theorem partners_joint_minus_singles (p : Parameters) (hH : 0 < p.heffingvrijVermogen)
    (hrB : 0 ≤ p.rendementBanktegoeden) (hrO : 0 ≤ p.rendementOverigeBezittingen)
    (hd : p.schuldendrempel + p.schuldendrempel ≤ p.schuldendrempelPartners) (A B : Vermogen)
    (hAb : 0 ≤ A.banktegoeden) (hAo : 0 ≤ A.overigeBezittingen)
    (hAs : A.schulden ≤ p.schuldendrempel)
    (hBb : 0 ≤ B.banktegoeden) (hBo : 0 ≤ B.overigeBezittingen)
    (hBs : B.schulden ≤ p.schuldendrempel)
    (hAG : p.heffingvrijVermogen ≤ rendementsgrondslag p .zonderPartner A)
    (hBG : p.heffingvrijVermogen ≤ rendementsgrondslag p .zonderPartner B) (a : ℚ) :
    voordeelUitSparenEnBeleggenPartner p (A.tezamen B) a +
        voordeelUitSparenEnBeleggenPartner p (A.tezamen B) (1 - a) -
        (voordeelUitSparenEnBeleggen p A + voordeelUitSparenEnBeleggen p B) =
      p.heffingvrijVermogen *
        (effectiefRendementspercentage p .zonderPartner A -
          effectiefRendementspercentage p .zonderPartner B) *
        (rendementsgrondslag p .zonderPartner B - rendementsgrondslag p .zonderPartner A) /
        (rendementsgrondslag p .zonderPartner A + rendementsgrondslag p .zonderPartner B) := by
  rw [voordeelPartner_som]
  obtain ⟨hGA, hRA⟩ := zonder_schulden p .zonderPartner A hrB hrO hAb hAo hAs
  obtain ⟨hGB, hRB⟩ := zonder_schulden p .zonderPartner B hrB hrO hBb hBo hBs
  obtain ⟨hGJ, hRJ⟩ := zonder_schulden p .metPartner (A.tezamen B) hrB hrO
    (add_nonneg hAb hBb) (add_nonneg hAo hBo)
    (by simp only [Vermogen.tezamen, schuldendrempelVan]; linarith)
  simp only [voordeel_eq, effectiefRendementspercentage, grondslagSparenEnBeleggen,
    voorZoverMeerDan, heffingvrijVermogenVan]
  rw [hGA, hGB, hGJ, hRA, hRB, hRJ]
  rw [hGA] at hAG
  rw [hGB] at hBG
  simp only [Vermogen.tezamen]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  have h1 : A.banktegoeden + A.overigeBezittingen ≠ 0 := by intro h; linarith
  have h2 : B.banktegoeden + B.overigeBezittingen ≠ 0 := by intro h; linarith
  have h3 :
      A.banktegoeden + B.banktegoeden + (A.overigeBezittingen + B.overigeBezittingen) ≠ 0 := by
    intro h; linarith
  field_simp
  ring

/-- Under the same conditions, partners' total deemed benefit (and so their box 3 tax when there
is no persoonsgebonden aftrek or tegenbewijs) is higher together than alone exactly when the
partner with more wealth has the lower effective percentage, for example most of the money in the
bank with the richer partner and shares with the other.
`V_A + V_B < V_partner(a) + V_partner(1 − a) ↔ 0 < (e_A − e_B) · (G_B − G_A)` for every split `a`
(art. 2.17 lid 2, 5.2 lid 1, 2 and 5, 5.3 lid 3 f, 5.5). -/
theorem partners_joint_costs_more_iff (p : Parameters) (hH : 0 < p.heffingvrijVermogen)
    (hrB : 0 ≤ p.rendementBanktegoeden) (hrO : 0 ≤ p.rendementOverigeBezittingen)
    (hd : p.schuldendrempel + p.schuldendrempel ≤ p.schuldendrempelPartners) (A B : Vermogen)
    (hAb : 0 ≤ A.banktegoeden) (hAo : 0 ≤ A.overigeBezittingen)
    (hAs : A.schulden ≤ p.schuldendrempel)
    (hBb : 0 ≤ B.banktegoeden) (hBo : 0 ≤ B.overigeBezittingen)
    (hBs : B.schulden ≤ p.schuldendrempel)
    (hAG : p.heffingvrijVermogen ≤ rendementsgrondslag p .zonderPartner A)
    (hBG : p.heffingvrijVermogen ≤ rendementsgrondslag p .zonderPartner B) (a : ℚ) :
    voordeelUitSparenEnBeleggen p A + voordeelUitSparenEnBeleggen p B <
        voordeelUitSparenEnBeleggenPartner p (A.tezamen B) a +
          voordeelUitSparenEnBeleggenPartner p (A.tezamen B) (1 - a) ↔
      0 < (effectiefRendementspercentage p .zonderPartner A -
          effectiefRendementspercentage p .zonderPartner B) *
        (rendementsgrondslag p .zonderPartner B - rendementsgrondslag p .zonderPartner A) := by
  rw [← sub_pos, partners_joint_minus_singles p hH hrB hrO hd A B hAb hAo hAs hBb hBo hBs hAG hBG a,
    mul_assoc, div_pos_iff_of_pos_right (by linarith), mul_pos_iff_of_pos_left hH]

/- Non-vacuity: every hypothesis of `partners_joint_costs_more_iff` holds for `p2026Wettekst` with
A = € 59.357 in shares and B = € 1.000.000 in the bank, and its right-hand side is true there. -/
example (a : ℚ) :
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 59357, 0⟩ +
        voordeelUitSparenEnBeleggen p2026Wettekst ⟨1000000, 0, 0⟩ <
      voordeelUitSparenEnBeleggenPartner p2026Wettekst
          (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) a +
        voordeelUitSparenEnBeleggenPartner p2026Wettekst
          (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) (1 - a) :=
  (partners_joint_costs_more_iff p2026Wettekst (by norm_num [p2026Wettekst])
    (by norm_num [p2026Wettekst, pct]) (by norm_num [p2026Wettekst, pct])
    (by norm_num [p2026Wettekst]) ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩ le_rfl (by norm_num)
    (by norm_num [p2026Wettekst]) (by norm_num) le_rfl (by norm_num [p2026Wettekst])
    (by decide +kernel) (by decide +kernel) a).2 (by decide +kernel)

/-- A full-year partnership can cost box 3 tax for every split of the joint grondslag: partner A
with € 59.357 in shares and partner B with € 1.000.000 in the bank pay € 878,49 (1,37%) or
€ 895,57 (1,28%) more together than they would alone.
For every `a`, with `J = A.tezamen B`: `tax(V_partner J a) + tax(V_partner J (1 − a)) = tax(V_A) +
tax(V_B) + 77.553.073.959.339 / 88.279.750.000` under `p2026Wettekst`, and `+ 9.882.573.139.527 /
11.034.968.750` under `p2026Voorlopig` (art. 2.13, 2.17 lid 2, 5.2 lid 5).
Together the heffingvrij vermogen of A is applied at the joint average percentage, which B's bank
balance pulls down. Full-year partners cannot opt out. -/
theorem joint_assessment_costs_more_2026 (a : ℚ) :
    belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggenPartner p2026Wettekst
          (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) a) +
        belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggenPartner p2026Wettekst
          (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) (1 - a)) =
      belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 59357, 0⟩) +
        belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst ⟨1000000, 0, 0⟩) +
        77553073959339 / 88279750000 ∧
    belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggenPartner p2026Voorlopig
          (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) a) +
        belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggenPartner p2026Voorlopig
          (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) (1 - a)) =
      belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 59357, 0⟩) +
        belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨1000000, 0, 0⟩) +
        9882573139527 / 11034968750 := by
  have sW := voordeelPartner_som p2026Wettekst (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) a
  have sV := voordeelPartner_som p2026Voorlopig (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) a
  have cW : p2026Wettekst.tarief *
        (effectiefRendementspercentage p2026Wettekst .metPartner
            (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) *
          grondslagSparenEnBeleggen p2026Wettekst .metPartner
            (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩)) =
      p2026Wettekst.tarief * voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 59357, 0⟩ +
        p2026Wettekst.tarief * voordeelUitSparenEnBeleggen p2026Wettekst ⟨1000000, 0, 0⟩ +
        77553073959339 / 88279750000 := by decide +kernel
  have cV : p2026Voorlopig.tarief *
        (effectiefRendementspercentage p2026Voorlopig .metPartner
            (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩) *
          grondslagSparenEnBeleggen p2026Voorlopig .metPartner
            (Vermogen.tezamen ⟨0, 59357, 0⟩ ⟨1000000, 0, 0⟩)) =
      p2026Voorlopig.tarief * voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 59357, 0⟩ +
        p2026Voorlopig.tarief * voordeelUitSparenEnBeleggen p2026Voorlopig ⟨1000000, 0, 0⟩ +
        9882573139527 / 11034968750 := by decide +kernel
  simp only [belastingBox3]
  constructor
  · linear_combination p2026Wettekst.tarief * sW + cW
  · linear_combination p2026Voorlopig.tarief * sV + cV

/-- The joint computation can also save tax: with € 118.714 in shares held by one partner and
nothing held by the other, the couple pays nothing together, against € 1.282,11 if the owner were
assessed alone.
For every `a`: `tax(V_partner J a) + tax(V_partner J (1 − a)) = 0`, while
`tax(V_A) + tax(V_B) = 1.602.639 / 1.250`, under both 2026 sets (art. 2.13, 5.2 lid 1 and 5,
5.5). -/
theorem joint_assessment_can_also_save_2026 (a : ℚ) :
    belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggenPartner p2026Wettekst
          (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) a) +
        belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggenPartner p2026Wettekst
          (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) (1 - a)) = 0 ∧
    belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 118714, 0⟩) +
        belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 0, 0⟩) =
      1602639 / 1250 ∧
    belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggenPartner p2026Voorlopig
          (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) a) +
        belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggenPartner p2026Voorlopig
          (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) (1 - a)) = 0 ∧
    belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 118714, 0⟩) +
        belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 0, 0⟩) =
      1602639 / 1250 := by
  have sW := voordeelPartner_som p2026Wettekst (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) a
  have sV := voordeelPartner_som p2026Voorlopig (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) a
  have zW : effectiefRendementspercentage p2026Wettekst .metPartner
        (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) *
      grondslagSparenEnBeleggen p2026Wettekst .metPartner
        (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) = 0 := by decide +kernel
  have zV : effectiefRendementspercentage p2026Voorlopig .metPartner
        (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) *
      grondslagSparenEnBeleggen p2026Voorlopig .metPartner
        (Vermogen.tezamen ⟨0, 118714, 0⟩ ⟨0, 0, 0⟩) = 0 := by decide +kernel
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel⟩
  · simp only [belastingBox3]
    linear_combination p2026Wettekst.tarief * sW + p2026Wettekst.tarief * zW
  · simp only [belastingBox3]
    linear_combination p2026Voorlopig.tarief * sV + p2026Voorlopig.tarief * zV

/-! ## 4. The forfait as a function of wealth -/

/-- The deemed benefit has no cliff as a function of bank balances, other assets and debts, in
particular not at the heffingvrij vermogen or the debt threshold: it is continuous, for a single
person and for each partner (the values put in come after exemptions and valuation, which can
jump: see section 5).
For parameters with `H > 0` (both 2026 sets: € 59.357), `(B, O, S) ↦ voordeel ⟨B, O, S⟩` and, for
every split `a`, `(B, O, S) ↦ voordeelPartner ⟨B, O, S⟩ a` are continuous on `ℚ³` (art. 5.2 lid 1,
2 and 5, 5.3 lid 1 and 3 f, 5.5). -/
theorem voordeel_continuous (p : Parameters) (hH : 0 < p.heffingvrijVermogen) :
    Continuous (fun x : ℚ × ℚ × ℚ => voordeelUitSparenEnBeleggen p ⟨x.1, x.2.1, x.2.2⟩) ∧
    ∀ a : ℚ,
      Continuous
        (fun x : ℚ × ℚ × ℚ => voordeelUitSparenEnBeleggenPartner p ⟨x.1, x.2.1, x.2.2⟩ a) := by
  refine ⟨deemed_benefit_continuous p .zonderPartner hH, fun a => ?_⟩
  simp only [voordeelPartner_eq]
  exact continuous_const.mul
    (deemed_benefit_continuous p .metPartner (by simp only [heffingvrijVermogenVan]; linarith))

/-- More bank balance or more other assets never lower your deemed benefit, and more debt never
raises it, alone or as a partner.
For parameters with non-negative percentages and `H ≥ 0` (both 2026 sets), if `B ≤ B'`, `O ≤ O'`
and `S' ≤ S` then `voordeel ⟨B, O, S⟩ ≤ voordeel ⟨B', O', S'⟩`, and the same for the partner
version with any split `a ≥ 0` (art. 5.2 lid 1, 2 and 5, 5.3). This does not say that net wealth
moves the benefit one way: see `repaying_debt_from_savings_raises_voordeel`. -/
theorem voordeel_monotone (p : Parameters) (hrB : 0 ≤ p.rendementBanktegoeden)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hrS : 0 ≤ p.rendementSchulden)
    (hH : 0 ≤ p.heffingvrijVermogen) (v w : Vermogen) (hb : v.banktegoeden ≤ w.banktegoeden)
    (ho : v.overigeBezittingen ≤ w.overigeBezittingen) (hs : w.schulden ≤ v.schulden) :
    voordeelUitSparenEnBeleggen p v ≤ voordeelUitSparenEnBeleggen p w ∧
    ∀ a : ℚ, 0 ≤ a →
      voordeelUitSparenEnBeleggenPartner p v a ≤ voordeelUitSparenEnBeleggenPartner p w a := by
  refine ⟨deemed_benefit_mono p .zonderPartner hrB hrO hrS hH v w hb ho hs, fun a ha => ?_⟩
  rw [voordeelPartner_eq, voordeelPartner_eq]
  exact mul_le_mul_of_nonneg_left (deemed_benefit_mono p .metPartner hrB hrO hrS
    (by simp only [heffingvrijVermogenVan]; linarith) v w hb ho hs) ha

/-- Moving money from the bank to other assets raises your deemed benefit by exactly the
difference in percentages times the moved amount times the taxed share of your wealth, as long as
your rendement is positive.
For `rB ≤ rO`, `d ≥ 0` and `rendement > 0`: `voordeel ⟨B − d, O + d, S⟩ − voordeel ⟨B, O, S⟩ =
(rO − rB) · d · g / G` with `g` the grondslag sparen en beleggen and `G` the rendementsgrondslag of
`⟨B, O, S⟩` (art. 5.2 lid 1 and 2, 5.3 lid 1). A real move has `d ≤ B`; for larger `d` the law
would treat an overdrawn account as a debt. -/
theorem bank_to_other_assets_exact (p : Parameters)
    (hr : p.rendementBanktegoeden ≤ p.rendementOverigeBezittingen) (v : Vermogen) (d : Euro)
    (hd : 0 ≤ d) (hR : 0 < rendement p .zonderPartner v) :
    voordeelUitSparenEnBeleggen p ⟨v.banktegoeden - d, v.overigeBezittingen + d, v.schulden⟩ -
        voordeelUitSparenEnBeleggen p v =
      (p.rendementOverigeBezittingen - p.rendementBanktegoeden) * d *
        grondslagSparenEnBeleggen p .zonderPartner v / rendementsgrondslag p .zonderPartner v := by
  have hK : schuldenInAanmerking p .zonderPartner
      ⟨v.banktegoeden - d, v.overigeBezittingen + d, v.schulden⟩ =
        schuldenInAanmerking p .zonderPartner v := rfl
  have hG : rendementsgrondslag p .zonderPartner
      ⟨v.banktegoeden - d, v.overigeBezittingen + d, v.schulden⟩ =
        rendementsgrondslag p .zonderPartner v := by
    simp only [rendementsgrondslag, hK]
    ring
  have hraw := (lt_max_iff.mp hR).resolve_left (lt_irrefl _)
  have hR' : rendement p .zonderPartner ⟨v.banktegoeden - d, v.overigeBezittingen + d, v.schulden⟩ =
      rendement p .zonderPartner v +
        (p.rendementOverigeBezittingen - p.rendementBanktegoeden) * d := by
    simp only [rendement, hK]
    rw [max_eq_right hraw.le, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hd])]
    ring
  simp only [voordeel_eq, grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan]
  rw [hG, hR']
  ring

/-- In 2026, moving € 1 from the bank to other assets raises the deemed benefit by 4,63 cents
(1,37%) or 4,72 cents (1,28%) times the taxed share `g / G`, while the rendement is positive.
For `d ≥ 0` and `rendement > 0`: `voordeel ⟨B − d, O + d, S⟩ − voordeel ⟨B, O, S⟩` is
`4,63% · d · g / G` under `p2026Wettekst` and `4,72% · d · g / G` under `p2026Voorlopig` (art. 5.2
lid 1 and 2). -/
theorem bank_to_other_assets_2026 (v : Vermogen) (d : Euro) (hd : 0 ≤ d) :
    (0 < rendement p2026Wettekst .zonderPartner v →
      voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨v.banktegoeden - d, v.overigeBezittingen + d, v.schulden⟩ -
        voordeelUitSparenEnBeleggen p2026Wettekst v =
        pct 4.63 * d * grondslagSparenEnBeleggen p2026Wettekst .zonderPartner v /
          rendementsgrondslag p2026Wettekst .zonderPartner v) ∧
    (0 < rendement p2026Voorlopig .zonderPartner v →
      voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨v.banktegoeden - d, v.overigeBezittingen + d, v.schulden⟩ -
        voordeelUitSparenEnBeleggen p2026Voorlopig v =
        pct 4.72 * d * grondslagSparenEnBeleggen p2026Voorlopig .zonderPartner v /
          rendementsgrondslag p2026Voorlopig .zonderPartner v) := by
  have eW : p2026Wettekst.rendementOverigeBezittingen - p2026Wettekst.rendementBanktegoeden =
      pct 4.63 := by norm_num [p2026Wettekst, pct]
  have eV : p2026Voorlopig.rendementOverigeBezittingen - p2026Voorlopig.rendementBanktegoeden =
      pct 4.72 := by norm_num [p2026Voorlopig, p2026Wettekst, pct]
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · rw [bank_to_other_assets_exact p2026Wettekst (by norm_num [p2026Wettekst, pct]) v d hd hR, eW]
  · rw [bank_to_other_assets_exact p2026Voorlopig
      (by norm_num [p2026Voorlopig, p2026Wettekst, pct]) v d hd hR, eV]

/-- FINDING: the exact formula for moving bank money to other assets fails when the rendement is
floored at nil: with € 500.000 in the bank and € 403.800 of debt, moving € 1 changes nothing,
although the formula predicts 1,88 cents.
Under `p2026Wettekst`: `rendement ⟨500.000, 0, 403.800⟩ = 0`, the voordeel is 0 before and after
moving € 1, while `(rO − rB) · 1 · g / G = 18.817.709 / 10⁹ > 0` (art. 5.2 lid 2, third sentence).
So `bank_to_other_assets_exact` needs `0 < rendement`. -/
theorem bank_to_other_assets_needs_unfloored_rendement :
    rendement p2026Wettekst .zonderPartner ⟨500000, 0, 403800⟩ = 0 ∧
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨500000 - 1, 0 + 1, 403800⟩ = 0 ∧
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨500000, 0, 403800⟩ = 0 ∧
    (p2026Wettekst.rendementOverigeBezittingen - p2026Wettekst.rendementBanktegoeden) * 1 *
        grondslagSparenEnBeleggen p2026Wettekst .zonderPartner ⟨500000, 0, 403800⟩ /
        rendementsgrondslag p2026Wettekst .zonderPartner ⟨500000, 0, 403800⟩ =
      18817709 / 1000000000 := by
  decide +kernel

/-- Paying off debt with savings never lowers your deemed benefit and raises it by exactly the
difference between the debt and the bank percentage times the amount repaid times the taxed share,
as long as the debt stays above the threshold and the rendement is positive.
For `rB ≤ rS`, `d ≥ 0`, `drempel + d ≤ S` and `rendement > 0`: `voordeel ⟨B − d, O, S − d⟩ −
voordeel ⟨B, O, S⟩ = (rS − rB) · d · g / G`, which is `≥ 0` when `H ≥ 0` (art. 5.2 lid 1 and 2,
5.3 lid 1 and 3 f). Both 2026 sets have `rB < rS = 2,70%`, so repaying debt from savings raises
box 3 tax there. -/
theorem repaying_debt_from_savings_raises_voordeel (p : Parameters)
    (hr : p.rendementBanktegoeden ≤ p.rendementSchulden) (v : Vermogen) (d : Euro) (hd : 0 ≤ d)
    (hS : p.schuldendrempel + d ≤ v.schulden) (hR : 0 < rendement p .zonderPartner v) :
    voordeelUitSparenEnBeleggen p ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ -
        voordeelUitSparenEnBeleggen p v =
      (p.rendementSchulden - p.rendementBanktegoeden) * d *
        grondslagSparenEnBeleggen p .zonderPartner v / rendementsgrondslag p .zonderPartner v ∧
    (0 ≤ p.heffingvrijVermogen →
      voordeelUitSparenEnBeleggen p v ≤
        voordeelUitSparenEnBeleggen p
          ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩) := by
  have hK : schuldenInAanmerking p .zonderPartner
      ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ =
        schuldenInAanmerking p .zonderPartner v - d := by
    simp only [schuldenInAanmerking, voorZoverMeerDan, schuldendrempelVan]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hG : rendementsgrondslag p .zonderPartner
      ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ =
        rendementsgrondslag p .zonderPartner v := by
    simp only [rendementsgrondslag, hK]
    ring
  have hraw := (lt_max_iff.mp hR).resolve_left (lt_irrefl _)
  have hR' : rendement p .zonderPartner ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ =
      rendement p .zonderPartner v + (p.rendementSchulden - p.rendementBanktegoeden) * d := by
    simp only [rendement, hK]
    rw [max_eq_right hraw.le, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hd])]
    ring
  have hEq : voordeelUitSparenEnBeleggen p
        ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ -
        voordeelUitSparenEnBeleggen p v =
      (p.rendementSchulden - p.rendementBanktegoeden) * d *
        grondslagSparenEnBeleggen p .zonderPartner v / rendementsgrondslag p .zonderPartner v := by
    simp only [voordeel_eq, grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan]
    rw [hG, hR']
    ring
  refine ⟨hEq, fun hH => ?_⟩
  rw [← sub_nonneg, hEq]
  have hc : 0 ≤ (p.rendementSchulden - p.rendementBanktegoeden) * d :=
    mul_nonneg (sub_nonneg.mpr hr) hd
  simp only [grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan]
  rcases le_or_gt (rendementsgrondslag p .zonderPartner v) p.heffingvrijVermogen with h | h
  · rw [max_eq_left (by linarith), mul_zero, zero_div]
  · exact div_nonneg (mul_nonneg hc (le_max_left _ _)) (by linarith)

/-- In the 2026 single-person example (bank € 40.000, shares € 200.000, loan € 50.000), repaying
€ 10.000 of the loan from the bank raises box 3 tax by € 33,22 (1,37%) or € 35,46 (1,28%).
`tax ⟨30.000, 200.000, 40.000⟩ − tax ⟨40.000, 200.000, 50.000⟩ = 2.823.303 / 85.000` under
`p2026Wettekst` and `28.636.359 / 807.500` under `p2026Voorlopig` (art. 2.13, 5.2, 5.3 lid 3 f). -/
theorem repaying_debt_example_2026 :
    belastingBox3 p2026Wettekst
          (voordeelUitSparenEnBeleggen p2026Wettekst ⟨30000, 200000, 40000⟩) -
        belastingBox3 p2026Wettekst
          (voordeelUitSparenEnBeleggen p2026Wettekst ⟨40000, 200000, 50000⟩) =
      2823303 / 85000 ∧
    belastingBox3 p2026Voorlopig
          (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨30000, 200000, 40000⟩) -
        belastingBox3 p2026Voorlopig
          (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨40000, 200000, 50000⟩) =
      28636359 / 807500 := by
  decide +kernel

/-- The effective percentage of the forfait has no upper bound: with enough borrowed money in
shares, a net wealth of € 100.000 can be deemed to return more than any given percentage.
For every `M` there is wealth with `B, O, S ≥ 0` and rendementsgrondslag 100.000 whose effective
percentage is above `M`, under both 2026 sets (art. 5.2 lid 2, 5.3 lid 1 and 3 f). The witness:
shares `100.000 + K` and debts `3.800 + K` with `K = 4.000.000 · (|M| + 1)`. -/
theorem effective_percentage_unbounded_2026 (M : ℚ) :
    ∃ v : Vermogen, 0 ≤ v.banktegoeden ∧ 0 ≤ v.overigeBezittingen ∧ 0 ≤ v.schulden ∧
      rendementsgrondslag p2026Wettekst .zonderPartner v = 100000 ∧
      rendementsgrondslag p2026Voorlopig .zonderPartner v = 100000 ∧
      M < effectiefRendementspercentage p2026Wettekst .zonderPartner v ∧
      M < effectiefRendementspercentage p2026Voorlopig .zonderPartner v := by
  have hK : (0 : ℚ) ≤ 4000000 * (|M| + 1) := by positivity
  obtain ⟨gW, rW⟩ := leveraged_wealth p2026Wettekst rfl rfl rfl _ hK
  obtain ⟨gV, rV⟩ := leveraged_wealth p2026Voorlopig rfl rfl rfl _ hK
  have hM : M < (6000 + 33 / 1000 * (4000000 * (|M| + 1))) / 100000 := by
    linarith [le_abs_self M, abs_nonneg M]
  refine ⟨⟨0, 100000 + 4000000 * (|M| + 1), 3800 + 4000000 * (|M| + 1)⟩, le_rfl,
    by simp only; linarith, by simp only; linarith, gW, gV, ?_, ?_⟩
  · simp only [effectiefRendementspercentage, gW, rW]
    exact hM
  · simp only [effectiefRendementspercentage, gV, rV]
    exact hM

/-! ## 5. The leegwaarderatio table: cliffs in the value of a let home -/

/-- Any rent above a row boundary of the leegwaarderatio table, however small the excess, raises
the box 3 value of a let home by 5% or 6% of its WOZ value at once.
For `WOZ > 0` and `ε > 0`, with `w(h) = waardeVerhuurdeWoning WOZ h` (yearly rent `h`):
`w(5% · WOZ + ε) − w(5% · WOZ) = 5% · WOZ`, and if `ε ≤ 1% · WOZ` the jumps at 1%, 2%, 3% and 4%
are 6%, 5%, 6% and 5% of WOZ (Wet IB 2001 art. 5.20 lid 3; UB IB 2001 art. 17a lid 1 and 2). This
is the table for a dwelling let as a whole, without the € 20 000 reduction of art. 17a lid 4 and
the market-value cap of lid 6. -/
theorem let_home_value_jumps (woz ε : Euro) (hwoz : 0 < woz) (hε : 0 < ε) :
    waardeVerhuurdeWoning woz (pct 5 * woz + ε) - waardeVerhuurdeWoning woz (pct 5 * woz) =
        pct 5 * woz ∧
    (ε ≤ pct 1 * woz →
      waardeVerhuurdeWoning woz (pct 1 * woz + ε) - waardeVerhuurdeWoning woz (pct 1 * woz) =
          pct 6 * woz ∧
      waardeVerhuurdeWoning woz (pct 2 * woz + ε) - waardeVerhuurdeWoning woz (pct 2 * woz) =
          pct 5 * woz ∧
      waardeVerhuurdeWoning woz (pct 3 * woz + ε) - waardeVerhuurdeWoning woz (pct 3 * woz) =
          pct 6 * woz ∧
      waardeVerhuurdeWoning woz (pct 4 * woz + ε) - waardeVerhuurdeWoning woz (pct 4 * woz) =
          pct 5 * woz) := by
  have hw : woz ≠ 0 := hwoz.ne'
  have hk (k : ℚ) : (pct k * woz + ε) / woz * 100 = k + ε / woz * 100 := by
    unfold pct
    field_simp
  have hk0 (k : ℚ) : pct k * woz / woz * 100 = k := by
    unfold pct
    field_simp
  have ht : 0 < ε / woz * 100 := by positivity
  simp only [waardeVerhuurdeWoning, hk, hk0]
  refine ⟨?_, fun hε1 => ?_⟩
  · have h : leegwaarderatio (5 + ε / woz * 100) = pct 100 ∧ leegwaarderatio 5 = pct 95 := by
      constructor <;> unfold leegwaarderatio <;> split_ifs <;> first | rfl | (exfalso; linarith)
    simp only [h]
    unfold pct
    ring
  · have ht1 : ε / woz * 100 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hwoz]
      unfold pct at hε1
      linarith
    have h : leegwaarderatio (1 + ε / woz * 100) = pct 79 ∧ leegwaarderatio 1 = pct 73 ∧
        leegwaarderatio (2 + ε / woz * 100) = pct 84 ∧ leegwaarderatio 2 = pct 79 ∧
        leegwaarderatio (3 + ε / woz * 100) = pct 90 ∧ leegwaarderatio 3 = pct 84 ∧
        leegwaarderatio (4 + ε / woz * 100) = pct 95 ∧ leegwaarderatio 4 = pct 90 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold leegwaarderatio <;> split_ifs <;>
        first | rfl | (exfalso; linarith)
    simp only [h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold pct <;> ring

/-- One cent more monthly rent on a let home with a WOZ value of € 300.000 (from € 1.250, a yearly
rent of exactly 5%, to € 1.250,01) raises its box 3 value by € 15.000 and, for an owner who also
has € 40.000 in the bank, the box 3 tax by € 318,63 (1,37%) or € 318,52 (1,28%).
With tenant protection and no exception (art. 5.20 lid 3 and 5) and the yearly rent of UB IB 2001
art. 17a lid 3 (`jaarhuur`): the value rises by 15.000, the voordeel by 4.890.053.127 / 5.525.000
and the tax by 44.010.478.143 / 138.125.000 under `p2026Wettekst`, and by 611.056.311 / 690.625
and 5.499.506.799 / 17.265.625 under `p2026Voorlopig` (art. 2.13, 5.2; UB IB 2001 art. 17a lid 1
to 3). Where the market-value cap of lid 6 applies the jump can be smaller. -/
theorem one_cent_more_monthly_rent_2026 :
    waardeWoning 300000 (jaarhuur (125001 / 100)) true false -
        waardeWoning 300000 (jaarhuur 1250) true false = 15000 ∧
    voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨40000, waardeWoning 300000 (jaarhuur (125001 / 100)) true false, 0⟩ -
        voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨40000, waardeWoning 300000 (jaarhuur 1250) true false, 0⟩ =
      4890053127 / 5525000 ∧
    belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨40000, waardeWoning 300000 (jaarhuur (125001 / 100)) true false, 0⟩) -
        belastingBox3 p2026Wettekst (voordeelUitSparenEnBeleggen p2026Wettekst
          ⟨40000, waardeWoning 300000 (jaarhuur 1250) true false, 0⟩) =
      44010478143 / 138125000 ∧
    voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨40000, waardeWoning 300000 (jaarhuur (125001 / 100)) true false, 0⟩ -
        voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨40000, waardeWoning 300000 (jaarhuur 1250) true false, 0⟩ =
      611056311 / 690625 ∧
    belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨40000, waardeWoning 300000 (jaarhuur (125001 / 100)) true false, 0⟩) -
        belastingBox3 p2026Voorlopig (voordeelUitSparenEnBeleggen p2026Voorlopig
          ⟨40000, waardeWoning 300000 (jaarhuur 1250) true false, 0⟩) =
      5499506799 / 17265625 := by
  decide +kernel

/-- Under this model's reading, a home let with tenant protection for no rent counts at its full
WOZ value, but for a rent of € 1 a year at 73% of it: the value is not monotone in the rent at nil.
`waardeWoning 300.000 0 true false = 300.000` and `waardeWoning 300.000 1 true false = 219.000`
(UB IB 2001 art. 17a lid 2, whose first row starts at «meer dan 0%»; the 100% at a rent of nil is
the model's choice `leegwaarderatioZonderHuur`). Use for no rent is hardly verhuur, so art. 5.20
lid 3 would not apply, and a token rent between related parties falls under art. 5.20 lid 5 b. -/
theorem zero_rent_counts_in_full :
    waardeWoning 300000 0 true false = 300000 ∧ waardeWoning 300000 1 true false = 219000 := by
  decide +kernel

/-! ## 6. The debt threshold -/

/-- Debts up to the threshold do not change your deemed benefit at all: it is the same as with
no debts, for a single person (up to € 3.800) and for partners (up to € 7.600 together).
For parameters with non-negative thresholds: if `S ≤ schuldendrempel` then
`voordeel ⟨B, O, S⟩ = voordeel ⟨B, O, 0⟩`, and if `S ≤ schuldendrempelPartners` then
`voordeelPartner ⟨B, O, S⟩ a = voordeelPartner ⟨B, O, 0⟩ a` for every split `a` (art. 5.2 lid 2
and 5, 5.3 lid 1 and 3 f). -/
theorem small_debts_do_not_count (p : Parameters) (v : Vermogen) :
    (0 ≤ p.schuldendrempel → v.schulden ≤ p.schuldendrempel →
      voordeelUitSparenEnBeleggen p v =
        voordeelUitSparenEnBeleggen p ⟨v.banktegoeden, v.overigeBezittingen, 0⟩) ∧
    (0 ≤ p.schuldendrempelPartners → v.schulden ≤ p.schuldendrempelPartners → ∀ a : ℚ,
      voordeelUitSparenEnBeleggenPartner p v a =
        voordeelUitSparenEnBeleggenPartner p ⟨v.banktegoeden, v.overigeBezittingen, 0⟩ a) := by
  constructor
  · intro h0 hs
    have h1 : schuldenInAanmerking p .zonderPartner v = 0 := schuldenInAanmerking_eq_zero _ _ _ hs
    have h2 : schuldenInAanmerking p .zonderPartner ⟨v.banktegoeden, v.overigeBezittingen, 0⟩ = 0 :=
      schuldenInAanmerking_eq_zero _ _ _ h0
    simp only [voordeel_eq, rendement, rendementsgrondslag, h1, h2]
  · intro h0 hs a
    have h1 : schuldenInAanmerking p .metPartner v = 0 := schuldenInAanmerking_eq_zero _ _ _ hs
    have h2 : schuldenInAanmerking p .metPartner ⟨v.banktegoeden, v.overigeBezittingen, 0⟩ = 0 :=
      schuldenInAanmerking_eq_zero _ _ _ h0
    simp only [voordeelPartner_eq, effectiefRendementspercentage, grondslagSparenEnBeleggen,
      rendement, rendementsgrondslag, h1, h2]

/-- In 2026, borrowing up to € 3.800 and keeping the money in the bank raises the deemed benefit
of a saver above the heffingvrij vermogen by the bank percentage of the loan: € 52,06 (1,37%) or
€ 48,64 (1,28%) for the full € 3.800, because the loan does not count and the cash does.
For `B ≥ 59.357` and `0 ≤ d ≤ 3.800`: `voordeel ⟨B + d, 0, d⟩ − voordeel ⟨B, 0, 0⟩ = 1,37% · d`
under `p2026Wettekst` and `1,28% · d` under `p2026Voorlopig` (art. 5.2, 5.3 lid 3 f). In the
actual return (art. 5.27 lid 2) the interest on that loan counts from the first euro. -/
theorem borrowing_below_threshold_2026 (B d : Euro) (hB : 59357 ≤ B) (hd0 : 0 ≤ d) (hd : d ≤ 3800) :
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨B + d, 0, d⟩ -
        voordeelUitSparenEnBeleggen p2026Wettekst ⟨B, 0, 0⟩ = pct 1.37 * d ∧
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨B + d, 0, d⟩ -
        voordeelUitSparenEnBeleggen p2026Voorlopig ⟨B, 0, 0⟩ = pct 1.28 * d := by
  have rW : (0 : ℚ) ≤ p2026Wettekst.rendementBanktegoeden := by norm_num [p2026Wettekst, pct]
  have rV : (0 : ℚ) ≤ p2026Voorlopig.rendementBanktegoeden := by
    norm_num [p2026Voorlopig, p2026Wettekst, pct]
  have hW : (0 : ℚ) ≤ p2026Wettekst.heffingvrijVermogen := by norm_num [p2026Wettekst]
  have hV : (0 : ℚ) ≤ p2026Voorlopig.heffingvrijVermogen := by
    norm_num [p2026Voorlopig, p2026Wettekst]
  have z : (0 : ℚ) ≤ 3800 := by norm_num
  rw [voordeel_bank_only p2026Wettekst rW hW _ _ hd, voordeel_bank_only p2026Wettekst rW hW _ _ z,
    voordeel_bank_only p2026Voorlopig rV hV _ _ hd, voordeel_bank_only p2026Voorlopig rV hV _ _ z]
  have e1 : p2026Wettekst.rendementBanktegoeden = pct 1.37 := rfl
  have e2 : p2026Voorlopig.rendementBanktegoeden = pct 1.28 := rfl
  have e3 : p2026Wettekst.heffingvrijVermogen = 59357 := rfl
  have e4 : p2026Voorlopig.heffingvrijVermogen = 59357 := rfl
  rw [e1, e2, e3, e4, max_eq_right (by linarith), max_eq_right (by linarith)]
  constructor <;> ring

end NlTax.Theorems.Box3
