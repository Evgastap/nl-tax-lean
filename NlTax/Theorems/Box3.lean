import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import NlTax.Inkomstenbelasting
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Rat

/-!
# Theorems: box 3 in 2026, the forfait and the tegenbewijsregeling

Results about `NlTax.Box3` (Wet IB 2001 art. 2.13, 2.17, 5.1 to 5.5, 5.20, 5.25 to 5.28; UB IB 2001
art. 17a). The 2026 results are stated for both sets of figures: `p2026Wettekst` (1,37% on bank
balances, the statute text) and `p2026Voorlopig` (1,28%, the Belastingdienst's provisional figure).
General results take any `Parameters` with the sign conditions they need, which both sets meet.
Wealth is written `⟨bank, other assets, debts⟩`, after exemptions and valuation.

In this file
1. Without the tegenbewijsregeling: tax on a loss, and no limit on the tax rate on what you really
   earned.
2. With the tegenbewijsregeling: at most 36% of the actual return, also in the whole assessment.
3. Partners: what the joint computation costs or saves against two single ones.
4. The deemed return as a function of wealth: no cliffs, and what moving money or repaying debt
   does.
5. The value of a let home jumps at each row of the leegwaarderatio table.
6. Small debts do not count.

Claims that turn out to be false
* "Full-year partners never pay more box 3 tax than two singles." Under the forfait they can pay
  € 878,49 (1,37%) or € 895,57 (1,28%) more, for every split (`joint_assessment_costs_more_2026`).
* "Paying off debt with savings lowers box 3 tax." Under the forfait it raises the tax while the
  debt left stays above the threshold, the rendement is positive and the wealth is above the
  heffingvrij vermogen (`repaying_debt_from_savings_raises_voordeel`, `repaying_debt_example_2026`).
* "Moving bank money to other assets always raises the deemed return." Not while debts keep the
  rendement at nil (`bank_to_other_assets_needs_unfloored_rendement`).

Left out: the cliffs of art. 5.10 a and UB IB 2001 art. 17a lid 6, which are in
`NlTax.Theorems.Box3Vrijstellingen`.

Open legal questions
* The 2026 bank and debt percentages are not final. That repaying debt raises the tax rests on the
  bank percentage being the lower one.
* The 100% for a rent of nil (`zero_rent_counts_in_full`) is the model's choice, not the statute.
-/

namespace NlTax.Theorems.Box3

open NlTax NlTax.Box3 Topology Filter

/-! ## Helpers -/

/-- The deemed return of a single person written out: `R / G · max 0 (G − H)`. -/
lemma voordeel_eq (p : Parameters) (v : Vermogen) :
    voordeelUitSparenEnBeleggen p v =
      rendement p .zonderPartner v / rendementsgrondslag p .zonderPartner v *
        max 0 (rendementsgrondslag p .zonderPartner v - p.heffingvrijVermogen) := rfl

/-- A partner's deemed return is their share `a` of the joint one (art. 5.2 lid 5, 2.17 lid 2). -/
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

/-- The deemed return of one person is never negative when `H ≥ 0`. -/
lemma voordeel_nonneg (p : Parameters) (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen) :
    0 ≤ voordeelUitSparenEnBeleggen p v :=
  share_nonneg hH (le_max_left _ _)

/-- A partner's deemed return is never negative when `H ≥ 0` and `a ≥ 0`. -/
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

/-- Without debts that count, and with amounts and percentages that are not negative, the
rendementsgrondslag is bank plus other assets and the rendement the sum of their returns. -/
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

/-- `r · G / G · max 0 (G − H)` is `r · max 0 (G − H)`, also when `G` is nil. -/
lemma share_one_rate {r G H : ℚ} (hr : 0 ≤ r) (hH : 0 ≤ H) :
    max 0 (r * G) / G * max 0 (G - H) = r * max 0 (G - H) := by
  rcases le_or_gt G H with h | h
  · simp [max_eq_left (sub_nonpos.2 h)]
  · have hG : 0 < G := hH.trans_lt h
    rw [max_eq_right (by positivity)]
    field_simp

/-- With only bank balances and no debts that count, the deemed return is the bank percentage of the
part above the heffingvrij vermogen. -/
lemma voordeel_bank_only (p : Parameters) (hrB : 0 ≤ p.rendementBanktegoeden)
    (hH : 0 ≤ p.heffingvrijVermogen) (t s : Euro) (hs : s ≤ p.schuldendrempel) :
    voordeelUitSparenEnBeleggen p ⟨t, 0, s⟩ =
      p.rendementBanktegoeden * max 0 (t - p.heffingvrijVermogen) := by
  have hK : schuldenInAanmerking p .zonderPartner ⟨t, 0, s⟩ = 0 :=
    schuldenInAanmerking_eq_zero _ _ _ hs
  simp only [voordeel_eq, rendement, rendementsgrondslag, hK, mul_zero, add_zero, sub_zero]
  exact share_one_rate hrB hH

/-- With only other assets and no debts that count, effective percentage times grondslag is the
other-asset percentage of the part above the heffingvrij vermogen. For a single person this is the
voordeel, for partners the joint amount they split. -/
lemma deemed_only_other_assets (p : Parameters) (s : Situatie)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hH : 0 ≤ heffingvrijVermogenVan p s) (O S : Euro)
    (hS : S ≤ schuldendrempelVan p s) :
    effectiefRendementspercentage p s ⟨0, O, S⟩ * grondslagSparenEnBeleggen p s ⟨0, O, S⟩ =
      p.rendementOverigeBezittingen * max 0 (O - heffingvrijVermogenVan p s) := by
  have hK : schuldenInAanmerking p s ⟨0, O, S⟩ = 0 := schuldenInAanmerking_eq_zero _ _ _ hS
  simp only [effectiefRendementspercentage, grondslagSparenEnBeleggen, voorZoverMeerDan, rendement,
    rendementsgrondslag, hK, mul_zero, zero_add, sub_zero]
  exact share_one_rate hrO hH

/-- When two people have the same rendementsgrondslag, their deemed returns differ by the difference
in rendement times the taxed share. -/
lemma voordeel_sub (p : Parameters) {v w : Vermogen}
    (hG : rendementsgrondslag p .zonderPartner w = rendementsgrondslag p .zonderPartner v) :
    voordeelUitSparenEnBeleggen p w - voordeelUitSparenEnBeleggen p v =
      (rendement p .zonderPartner w - rendement p .zonderPartner v) *
        grondslagSparenEnBeleggen p .zonderPartner v / rendementsgrondslag p .zonderPartner v := by
  simp only [voordeel_eq, grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan, hG]
  ring

/-- The box 3 tax of two partners together does not depend on how they split. -/
lemma belastingPartner_som (p : Parameters) (v : Vermogen) (a : ℚ) :
    belastingBox3 p (voordeelUitSparenEnBeleggenPartner p v a) +
        belastingBox3 p (voordeelUitSparenEnBeleggenPartner p v (1 - a)) =
      belastingBox3 p (effectiefRendementspercentage p .metPartner v *
        grondslagSparenEnBeleggen p .metPartner v) := by
  simp only [belastingBox3, ← mul_add, voordeelPartner_som]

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

/-- With no bank balance, other assets `100.000 + K` and debts `3.800 + K`, the rendementsgrondslag
is 100.000 and the rendement 6.000 + 3,3% · K, with the 2026 threshold, other-asset and debt
percentages. -/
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

/-! ## 1. Without the tegenbewijsregeling -/

/-- Without debts that count, the deemed return of a single person is between the bank percentage
and the other-asset percentage of their wealth above the heffingvrij vermogen.
Exact claim: for `0 ≤ rB ≤ rO`, `H ≥ 0`, `B, O ≥ 0` and `schulden ≤ schuldendrempel` (2026:
€ 3.800), `rB · max 0 (B + O − H) ≤ voordeel ≤ rO · max 0 (B + O − H)` (art. 5.2 lid 1 and 2, 5.3
lid 3 f). -/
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

/-- In 2026 a single person with at most € 3.800 of debts pays, without the tegenbewijsregeling,
between 0,4932% (0,4608% with the provisional bank percentage) and 2,16% of the bank balances and
other assets above € 59.357, whatever they really earned.
Exact claim: with `x = max 0 (B + O − 59.357)`, `36% · rB · x ≤ tax ≤ 36% · 6% · x`, where `rB` is
1,37% or 1,28%, for `B, O ≥ 0` and no persoonsgebonden aftrek (art. 2.13, 5.1, 5.2, 5.3 lid 3 f,
5.5). These bound the total tax, not the tax on an extra euro. -/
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
  have key (p : Parameters) (hrB : 0 ≤ p.rendementBanktegoeden)
      (hr : p.rendementBanktegoeden ≤ p.rendementOverigeBezittingen)
      (hH : 0 ≤ p.heffingvrijVermogen) (hs : v.schulden ≤ p.schuldendrempel) (hT : 0 ≤ p.tarief) :
      p.tarief * (p.rendementBanktegoeden *
            max 0 (v.banktegoeden + v.overigeBezittingen - p.heffingvrijVermogen)) ≤
          belastingBox3 p
            (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) none 0) ∧
        belastingBox3 p
            (belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) none 0) ≤
          p.tarief * (p.rendementOverigeBezittingen *
            max 0 (v.banktegoeden + v.overigeBezittingen - p.heffingvrijVermogen)) := by
    obtain ⟨h1, h2⟩ := voordeel_between_rates p hrB hr hH v hb ho hs
    have e : belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p v) none 0 =
        voordeelUitSparenEnBeleggen p v := by
      simp only [belastbaarInkomenSparenEnBeleggen, inkomenVoorPersoonsgebondenAftrek,
        verminderdTotNihil, sub_zero]
      exact max_eq_right (voordeel_nonneg p hH v)
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_left h1 hT, mul_le_mul_of_nonneg_left h2 hT⟩
  exact ⟨key p2026Wettekst (by decide +kernel) (by decide +kernel) (by decide +kernel) hs
      (by decide +kernel),
    key p2026Voorlopig (by decide +kernel) (by decide +kernel) (by decide +kernel) hs
      (by decide +kernel)⟩

/-- Without the tegenbewijsregeling you pay box 3 tax in a year in which you lost money: a single
person whose € 1.000.000 of shares fell to € 900.000 pays € 20.317,89 for 2026, and nothing with the
tegenbewijsregeling.
Exact claim: the actual return is −100.000 and the tax 25.397.361 / 1.250 under both 2026 sets,
since there is no bank balance (art. 2.13, 5.1, 5.2, 5.25 lid 1 and 2, 5.26 to 5.28). -/
theorem forfait_taxes_a_loss :
    werkelijkRendement { saldoBegin := 1000000, saldoEinde := 900000 } = -100000 ∧
    belastingBox3 p2026Wettekst (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 1000000, 0⟩) none 0) = 25397361 / 1250 ∧
    belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 1000000, 0⟩) none 0) = 25397361 / 1250 ∧
    belastingBox3 p2026Wettekst (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Wettekst ⟨0, 1000000, 0⟩)
        (some (werkelijkRendement { saldoBegin := 1000000, saldoEinde := 900000 })) 0) = 0 ∧
    belastingBox3 p2026Voorlopig (belastbaarInkomenSparenEnBeleggen
        (voordeelUitSparenEnBeleggen p2026Voorlopig ⟨0, 1000000, 0⟩)
        (some (werkelijkRendement { saldoBegin := 1000000, saldoEinde := 900000 })) 0) = 0 := by
  decide +kernel

/-- Without the tegenbewijsregeling the box 3 tax can be any multiple of what you really earned.
Exact claim: for every `M` there are wealth `v` and a year `i` starting from it with an actual
return `W > 0` and `M · W <` the 2026 tax, under both sets (art. 2.13, 5.1, 5.2, 5.26 to 5.28). The
example behind it: € 1.000.000 of shares that rise by `1 / (|M| + 1)` euro. The tegenbewijsregeling
caps the rate at 36% (`tegenbewijs_caps_box3_tax`). -/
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
  have hw : werkelijkRendement
      { saldoBegin := 1000000, saldoEinde := 1000000 + 1 / (|M| + 1) } = 1 / (|M| + 1) := by
    simp only [werkelijkRendement, vermogensaanwas]
    ring
  have hlt : M * (1 / (|M| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one hM]
    linarith [le_abs_self M]
  obtain ⟨-, hW, hV, -⟩ := forfait_taxes_a_loss
  refine ⟨⟨0, 1000000, 0⟩, { saldoBegin := 1000000, saldoEinde := 1000000 + 1 / (|M| + 1) },
    by norm_num, ?_, ?_, ?_⟩
  · rw [hw]; positivity
  · rw [hw, hW]; linarith
  · rw [hw, hV]; linarith

/-! ## 2. With the tegenbewijsregeling -/

/-- With the tegenbewijsregeling your box 3 income is at most your actual return and at most the
deemed return, and after a loss it is nil.
Exact claim: for a deemed return `V ≥ 0`, actual return `w` and remaining persoonsgebonden aftrek
`pga ≥ 0`, the income is between 0 and `min V (max 0 w)`, at most the income without the claim, and
0 when `w ≤ 0` (art. 5.1, 5.25 lid 1 and 2, 6.2 lid 2). -/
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

/-- With the tegenbewijsregeling your box 3 tax is at most 36% of your actual return, nil after a
loss, and never more than without it.
Exact claim: for parameters with `tarief ≥ 0` and `H ≥ 0`, wealth `v`, actual return `w` and
`pga ≥ 0`, the tax `T` with the claim has `0 ≤ T ≤ tarief · max 0 w`, `T ≤` the tax without it, and
`T = 0` when `w ≤ 0` (art. 2.13, 5.1, 5.2, 5.25 lid 1 and 2, 6.2 lid 2). -/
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

/-- With the tegenbewijsregeling a full-year partner's box 3 tax is at most 36% of their part of the
joint actual return, and nil when the joint return is a loss.
Exact claim: for a share `a ≥ 0` of the joint grondslag, joint wealth `v`, joint actual return `W`
and `pga ≥ 0`, `T ≤ tarief · max 0 (a · W)`, and `T = 0` when `W ≤ 0` (art. 2.13, 2.17 lid 2, 5.2
lid 5, 5.25 lid 1, 2, 4 and 5). -/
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

/-- In the whole 2026 assessment, a taxpayer without a partner who invokes the tegenbewijsregeling
pays at most 36% of the actual return in box 3, and nothing after a loss, whatever their other
income.
Exact claim: for every `Aangifte` with `werkelijkRendement = some w`,
`belastingSparenEnBeleggen ≤ 36% · max 0 w`, and `= 0` when `w ≤ 0`, under `jaar2026` and
`jaar2026Voorlopig` (art. 2.13, 5.1, 5.25, 6.2 lid 2). -/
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
    (by decide +kernel) (by decide +kernel) a.vermogen w _ (hpga Inkomstenbelasting.jaar2026)
  obtain ⟨-, hV1, -, hV3⟩ := tegenbewijs_caps_box3_tax p2026Voorlopig
    (by decide +kernel) (by decide +kernel) a.vermogen w _
    (hpga Inkomstenbelasting.jaar2026Voorlopig)
  exact ⟨⟨hW1, hW3⟩, ⟨hV1, hV3⟩⟩

/-! ## 3. Partners: one joint computation against two single ones -/

/-- For two full-year partners who each have at least the heffingvrij vermogen and no debts that
count, the joint computation changes their total deemed return by an exact amount. It is positive
exactly when the partner with more wealth has the lower effective percentage.
Exact claim: with `G_A, G_B` the single rendementsgrondslagen, `e_A, e_B` the single effective
percentages and `H` the heffingvrij vermogen of one person, for every split `a`, `V_partner(a) +
V_partner(1 − a) − (V_A + V_B) = H · (e_A − e_B) · (G_B − G_A) / (G_A + G_B)` (art. 2.17 lid 2, 5.2
lid 1, 2 and 5, 5.3 lid 3 f, 5.5). It needs `H > 0`, percentages that are not negative and a
partners' threshold of at least twice the single one. -/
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

/-- Two full-year partners who each have at least the heffingvrij vermogen and no debts that count
have more deemed return together than alone exactly when the partner with more wealth has the lower
effective percentage: for example the richer one with money in the bank and the other with shares.
Exact claim: `V_A + V_B < V_partner(a) + V_partner(1 − a) ↔ 0 < (e_A − e_B) · (G_B −
G_A)` for every split `a`, under the conditions of `partners_joint_minus_singles` (art. 2.17 lid 2,
5.2 lid 1, 2 and 5, 5.5). The tax follows the deemed return when there is no persoonsgebonden aftrek
and no tegenbewijs. -/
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

/-- Being full-year partners can cost box 3 tax under the forfait, whatever the split: with € 59.357
in shares on one side and € 1.000.000 in the bank on the other, they pay € 878,49 more (€ 895,57
with the provisional bank percentage) than two singles would. The tegenbewijsregeling, which this
leaves out, can shrink or remove the difference.
Exact claim: for every split `a` the two partners' taxes add up to the two single taxes plus
77.553.073.959.339 / 88.279.750.000 (`p2026Wettekst`) or 9.882.573.139.527 / 11.034.968.750
(`p2026Voorlopig`) (art. 2.13, 2.17 lid 2, 5.2 lid 5). Why: together, the shareholder's heffingvrij
vermogen is applied at the average percentage, which the bank balance pulls down. Full-year partners
cannot opt out. -/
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
  simp only [belastingPartner_som]
  decide +kernel

/-- Being full-year partners can also save box 3 tax under the forfait: with € 118.714 in shares
held by one partner and nothing by the other, the couple pays nothing for 2026, and the owner alone
would pay € 1.282,11.
Exact claim: for every split `a` the two partners' taxes add up to 0, and the two single taxes to
1.602.639 / 1.250, under both 2026 sets (art. 2.13, 5.2 lid 1 and 5, 5.5); the tegenbewijsregeling
is left out. -/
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
  simp only [belastingPartner_som]
  decide +kernel

/-! ## 4. The deemed return as a function of wealth -/

/-- The deemed return has no cliff as a function of bank balances, other assets and debts, also not
at the heffingvrij vermogen or the debt threshold, for a single person and for each partner.
Exact claim: for `H > 0` (2026: € 59.357), `(B, O, S) ↦ voordeel ⟨B, O, S⟩` and, for every split
`a`, `(B, O, S) ↦ voordeelPartner ⟨B, O, S⟩ a` are continuous on `ℚ³` (art. 5.2 lid 1, 2 and 5, 5.3
lid 1 and 3 f, 5.5). The values put in come after exemptions and valuation, which can jump (section
5). -/
theorem voordeel_continuous (p : Parameters) (hH : 0 < p.heffingvrijVermogen) :
    Continuous (fun x : ℚ × ℚ × ℚ => voordeelUitSparenEnBeleggen p ⟨x.1, x.2.1, x.2.2⟩) ∧
    ∀ a : ℚ,
      Continuous
        (fun x : ℚ × ℚ × ℚ => voordeelUitSparenEnBeleggenPartner p ⟨x.1, x.2.1, x.2.2⟩ a) := by
  refine ⟨deemed_benefit_continuous p .zonderPartner hH, fun a => ?_⟩
  simp only [voordeelPartner_eq]
  exact continuous_const.mul
    (deemed_benefit_continuous p .metPartner (by simp only [heffingvrijVermogenVan]; linarith))

/-- A higher bank balance or more other assets never lower your deemed return, and more debt never
raises it, alone or as a partner.
Exact claim: for percentages that are not negative and `H ≥ 0`, if `B ≤ B'`, `O ≤ O'` and `S' ≤ S`
then `voordeel ⟨B, O, S⟩ ≤ voordeel ⟨B', O', S'⟩`, and the same for a partner with any share `a ≥ 0`
(art. 5.2 lid 1, 2 and 5, 5.3). Changing two of them at once can go the other way: see
`repaying_debt_from_savings_raises_voordeel`. -/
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

/-- Moving money from the bank to other assets raises the deemed return of a single person by the
difference in percentages, times the amount, times the taxed share of their wealth, as long as their
rendement is positive.
Exact claim: for `rB ≤ rO`, `d ≥ 0` and `rendement > 0`, `voordeel ⟨B − d, O + d, S⟩ − voordeel ⟨B,
O, S⟩ = (rO − rB) · d · g / G`, with `g` the grondslag sparen en beleggen and `G` the
rendementsgrondslag (art. 5.2 lid 1 and 2, 5.3 lid 1). A real move has `d ≤ B`: the law treats an
overdrawn account as a debt. -/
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
  have hraw := (lt_max_iff.mp hR).resolve_left (lt_irrefl _)
  have hR' : rendement p .zonderPartner ⟨v.banktegoeden - d, v.overigeBezittingen + d, v.schulden⟩ -
      rendement p .zonderPartner v =
        (p.rendementOverigeBezittingen - p.rendementBanktegoeden) * d := by
    simp only [rendement, hK]
    rw [max_eq_right hraw.le, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hd])]
    ring
  rw [voordeel_sub p (by simp only [rendementsgrondslag, hK]; ring), hR']

/-- In 2026, moving € 1 from the bank to other assets raises the deemed return of a single person by
4,63 cents (4,72 with the provisional bank percentage) times the taxed share of their wealth, while
their rendement is positive.
Exact claim: for `d ≥ 0` and `rendement > 0`, `voordeel ⟨B − d, O + d, S⟩ − voordeel ⟨B, O, S⟩` is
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
      pct 4.63 := by decide +kernel
  have eV : p2026Voorlopig.rendementOverigeBezittingen - p2026Voorlopig.rendementBanktegoeden =
      pct 4.72 := by decide +kernel
  rw [← eW, ← eV]
  exact ⟨bank_to_other_assets_exact p2026Wettekst (by decide +kernel) v d hd,
    bank_to_other_assets_exact p2026Voorlopig (by decide +kernel) v d hd⟩

/-- When debts keep the rendement at nil, moving bank money to other assets can leave the deemed
return at nil: with € 500.000 in the bank and € 403.800 of debt in 2026, moving € 1 changes nothing.
Exact claim: `rendement ⟨500.000, 0, 403.800⟩ = 0` and the voordeel is 0 before and after, while the
formula of `bank_to_other_assets_exact` would give 18.817.709 / 10⁹, or 1,88 cents, under
`p2026Wettekst` (art. 5.2 lid 2, third sentence). So that theorem needs its condition
`0 < rendement`. -/
theorem bank_to_other_assets_needs_unfloored_rendement :
    rendement p2026Wettekst .zonderPartner ⟨500000, 0, 403800⟩ = 0 ∧
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨500000 - 1, 0 + 1, 403800⟩ = 0 ∧
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨500000, 0, 403800⟩ = 0 ∧
    (p2026Wettekst.rendementOverigeBezittingen - p2026Wettekst.rendementBanktegoeden) * 1 *
        grondslagSparenEnBeleggen p2026Wettekst .zonderPartner ⟨500000, 0, 403800⟩ /
        rendementsgrondslag p2026Wettekst .zonderPartner ⟨500000, 0, 403800⟩ =
      18817709 / 1000000000 := by
  decide +kernel

/-- Paying off debt with savings never lowers the deemed return of a single person, when the debt
percentage is at least the bank percentage (as in 2026), the debt left stays above the threshold and
the rendement is positive. It raises it by the difference between the two percentages, times the
amount repaid, times the taxed share of the wealth.
Exact claim: for `rB ≤ rS`, `d ≥ 0`, `drempel + d ≤ S` and `rendement > 0`, `voordeel ⟨B − d, O, S −
d⟩ − voordeel ⟨B, O, S⟩ = (rS − rB) · d · g / G`, which is `≥ 0` when `H ≥ 0` (art. 5.2 lid 1 and 2,
5.3 lid 1 and 3 f). Both 2026 sets have `rB < rS`. -/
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
  have hraw := (lt_max_iff.mp hR).resolve_left (lt_irrefl _)
  have hc : 0 ≤ (p.rendementSchulden - p.rendementBanktegoeden) * d :=
    mul_nonneg (sub_nonneg.mpr hr) hd
  have hR' : rendement p .zonderPartner ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ -
      rendement p .zonderPartner v = (p.rendementSchulden - p.rendementBanktegoeden) * d := by
    simp only [rendement, hK]
    rw [max_eq_right hraw.le, max_eq_right (by nlinarith)]
    ring
  have hEq := voordeel_sub p (v := v)
    (w := ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩)
    (by simp only [rendementsgrondslag, hK]; ring)
  rw [hR'] at hEq
  refine ⟨hEq, fun hH => ?_⟩
  rw [← sub_nonneg, hEq]
  simp only [grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan]
  rcases le_or_gt (rendementsgrondslag p .zonderPartner v) p.heffingvrijVermogen with h | h
  · rw [max_eq_left (by linarith), mul_zero, zero_div]
  · exact div_nonneg (mul_nonneg hc (le_max_left _ _)) (by linarith)

/-- In 2026, a single person with € 40.000 in the bank, € 200.000 in shares and a loan of € 50.000
who repays € 10.000 of the loan from the bank pays € 33,22 more box 3 tax (€ 35,46 with the
provisional bank percentage), without the tegenbewijsregeling.
Exact claim: `tax ⟨30.000, 200.000, 40.000⟩ − tax ⟨40.000, 200.000,
50.000⟩` is 2.823.303 / 85.000 under `p2026Wettekst` and 28.636.359 / 807.500 under `p2026Voorlopig`
(art. 2.13, 5.2, 5.3 lid 3 f). -/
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

/-- The effective percentage of the 2026 forfait has no upper limit: with enough borrowed money in
shares, a rendementsgrondslag of € 100.000 can be deemed to return more than any given percentage.
Exact claim: for every `M` there is wealth with `B, O, S ≥ 0` and rendementsgrondslag 100.000 whose
effective percentage is above `M`, under both sets (art. 5.2 lid 2, 5.3 lid 1 and 3 f). The example
behind it has shares `100.000 + K` and debts `3.800 + K` with `K = 4.000.000 · (|M| + 1)`, so a net
wealth of € 96.200. -/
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

/-! ## 5. The value of a let home -/

/-- One euro of rent above a row boundary of the leegwaarderatio table, or any other excess, raises
the box 3 value of a let home by 5% or 6% of its WOZ value at once.
Exact claim: for `WOZ > 0`, `ε > 0` and `w(h)` the table value at yearly rent `h`,
`w(5% · WOZ + ε) − w(5% · WOZ) = 5% · WOZ`, and if `ε ≤ 1% · WOZ` the jumps at 1%, 2%, 3% and 4% are
6%, 5%, 6% and 5% of WOZ (Wet IB 2001 art. 5.20 lid 3; UB IB 2001 art. 17a lid 1 and 2). The home is
let as a whole, and lid 4 and 6 of art. 17a are left out. -/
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

/-- One cent more rent a month can cost € 318,63 of box 3 tax: for a home let with tenant
protection, with a WOZ value of € 300.000, going from € 1.250 to € 1.250,01 raises the box 3 value
by € 15.000. That is the tax in 2026 for a single owner who also has € 40.000 in the bank (€ 318,52
with the provisional bank percentage), without the tegenbewijsregeling.
Exact claim: € 1.250 a month is exactly 5% of the WOZ value a year. The value rises by 15.000, the
voordeel by 4.890.053.127 / 5.525.000 and the tax by 44.010.478.143 / 138.125.000 under
`p2026Wettekst`, and by 611.056.311 / 690.625 and 5.499.506.799 / 17.265.625 under `p2026Voorlopig`
(art. 2.13, 5.2, 5.20 lid 3; UB IB 2001 art. 17a lid 1 to 3). Where the market-value cap of lid 6
applies, the jump can be smaller. -/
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

/-- In this model a home let with tenant protection for no rent counts at its full WOZ value, and
for a rent of € 1 a year at 73% of it.
Exact claim: with WOZ value 300.000, `waardeWoning` is 300.000 at a rent of 0 and 219.000 at a rent
of 1. The first row of the table in UB IB 2001 art. 17a lid 2 is for a rent above 0%, so the 100% at
a rent of nil is the model's choice (`leegwaarderatioZonderHuur`). In practice letting for nothing
is hardly letting, and a token rent between related parties falls under art. 5.20 lid 5 b. -/
theorem zero_rent_counts_in_full :
    waardeWoning 300000 0 true false = 300000 ∧ waardeWoning 300000 1 true false = 219000 := by
  decide +kernel

/-! ## 6. The debt threshold -/

/-- Debts up to the threshold (€ 3.800, and € 7.600 for full-year partners together) do not change
your deemed return at all.
Exact claim: for thresholds that are not negative, `voordeel ⟨B, O, S⟩ = voordeel ⟨B, O, 0⟩` if
`S ≤ schuldendrempel`, and `voordeelPartner ⟨B, O, S⟩ a = voordeelPartner ⟨B, O, 0⟩ a` if
`S ≤ schuldendrempelPartners`, for every split `a` (art. 5.2 lid 2 and 5, 5.3 lid 1 and 3 f). -/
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

/-- In 2026, a single saver above the heffingvrij vermogen who borrows up to € 3.800 and keeps it in
the bank has a higher deemed return, because the loan does not count and the cash does: € 52,06 for
the full € 3.800 (€ 48,64 with the provisional bank percentage).
Exact claim: for `B ≥ 59.357` and `0 ≤ d ≤ 3.800`, `voordeel ⟨B + d, 0, d⟩ − voordeel ⟨B, 0, 0⟩` is
`1,37% · d` under `p2026Wettekst` and `1,28% · d` under `p2026Voorlopig` (art. 5.2, 5.3 lid 3 f). In
the actual return the interest on that loan counts from the first euro (art. 5.27 lid 2). -/
theorem borrowing_below_threshold_2026 (B d : Euro) (hB : 59357 ≤ B) (hd0 : 0 ≤ d) (hd : d ≤ 3800) :
    voordeelUitSparenEnBeleggen p2026Wettekst ⟨B + d, 0, d⟩ -
        voordeelUitSparenEnBeleggen p2026Wettekst ⟨B, 0, 0⟩ = pct 1.37 * d ∧
    voordeelUitSparenEnBeleggen p2026Voorlopig ⟨B + d, 0, d⟩ -
        voordeelUitSparenEnBeleggen p2026Voorlopig ⟨B, 0, 0⟩ = pct 1.28 * d := by
  have key (p : Parameters) (hrB : 0 ≤ p.rendementBanktegoeden) (hH : p.heffingvrijVermogen = 59357)
      (hS : p.schuldendrempel = 3800) :
      voordeelUitSparenEnBeleggen p ⟨B + d, 0, d⟩ - voordeelUitSparenEnBeleggen p ⟨B, 0, 0⟩ =
        p.rendementBanktegoeden * d := by
    have h0 : 0 ≤ p.heffingvrijVermogen := by rw [hH]; norm_num
    rw [voordeel_bank_only p hrB h0 _ _ (hd.trans hS.ge),
      voordeel_bank_only p hrB h0 _ _ (by rw [hS]; norm_num), hH,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  exact ⟨key p2026Wettekst (by decide +kernel) rfl rfl,
    key p2026Voorlopig (by decide +kernel) rfl rfl⟩

end NlTax.Theorems.Box3
