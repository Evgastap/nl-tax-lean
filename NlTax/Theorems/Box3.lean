import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import NlTax.Inkomstenbelasting
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Rat

/-!
# Theorems: box 3 in 2026, the forfait and the tegenbewijsregeling

Facts about `NlTax.Box3` (Wet IB 2001 art. 2.13, 2.17, 5.1 to 5.5, 5.20, 5.25 to 5.28; UB IB 2001
art. 17a) with the 2026 parameter sets `p2026Wettekst` (1,37% / 6% / 2,70%, the statute text that
applies to 2026 today) and `p2026Voorlopig` (1,28% / 6% / 2,70%, the Belastingdienst's provisional
percentages). General theorems take any `Parameters` with the sign conditions they need; both 2026
sets meet them. All amounts are exact rationals.

Sections
1. Helpers: the voordeel written out, and how it moves with the rendement and the grondslag.
2. Without the tegenbewijsregeling the forfait is due on a loss, and the tax can be any multiple
   of a positive actual return.
3. With the tegenbewijsregeling the income is at most the actual return (floored at nil) and at
   most the forfait; a loss means no box 3 tax, also in the whole 2026 assessment.
4. Partners: the joint computation of art. 5.2 lid 5 against two single computations, an exact
   formula for the difference, and instances in both directions.
5. The forfait as a function of wealth: continuous (no cliff at the heffingvrij vermogen),
   between the bank and the other-asset percentage of the excess, monotone in each category;
   moving bank money to other assets or into debt repayment changes it by an exact amount; the
   effective percentage has no upper bound.
6. The leegwaarderatio table makes the value of a let home jump at each row boundary; the
   model's 100% for a rent of nil makes the value fall when the first euro of rent is charged.
7. Debts up to the threshold of art. 5.3 lid 3 f do not count.

Findings (claims that are false, each proved false below)
* "Moving bank money to other assets raises the forfait by (6% − bank%) · g/G per euro": false
  when the floor of art. 5.2 lid 2 binds (`bank_to_other_assets_needs_unfloored_rendement`).
* "A full-year partnership never costs box 3 tax": false; it can cost € 878,49 (1,37%) or
  € 895,57 (1,28%) for every split (`joint_assessment_costs_more_2026`).
* "Paying off debt with savings lowers box 3 tax": false; while the debt left stays above the
  threshold of art. 5.3 lid 3 f and the rendement is positive, it never lowers the forfait and
  raises it (by (debt% − bank%) · g/G per euro) when the wealth is above the heffingvrij vermogen
  and the debt percentage is above the bank percentage, as in both 2026 sets
  (`repaying_debt_from_savings_raises_voordeel`, `repaying_debt_example_2026`).

Scope: every statement is about the module's functions, which take values after exemptions and
valuation (afdelingen 5.2 to 5.4) as inputs. The cliffs those rules create (art. 5.10 a, the
leegwaarderatio) are outside sections 1 to 5; section 6 covers the leegwaarderatio.
-/

namespace NlTax.Theorems.Box3

open NlTax NlTax.Box3 Topology Filter

/-! ## 1. Helpers -/

/-- The deemed benefit of a single person is the rendement times the share of the
rendementsgrondslag above the heffingvrij vermogen.
`voordeelUitSparenEnBeleggen p v = R / G · max 0 (G − H)` (art. 5.2 lid 1 and 2). -/
theorem voordeel_eq (p : Parameters) (v : Vermogen) :
    voordeelUitSparenEnBeleggen p v =
      rendement p .zonderPartner v / rendementsgrondslag p .zonderPartner v *
        max 0 (rendementsgrondslag p .zonderPartner v - p.heffingvrijVermogen) := rfl

/-- A partner's deemed benefit is their share of the joint deemed benefit.
`voordeelUitSparenEnBeleggenPartner p v a = a · (effectief · grondslag)` (art. 5.2 lid 5,
2.17 lid 2). -/
theorem voordeelPartner_eq (p : Parameters) (v : Vermogen) (a : ℚ) :
    voordeelUitSparenEnBeleggenPartner p v a =
      a * (effectiefRendementspercentage p .metPartner v *
        grondslagSparenEnBeleggen p .metPartner v) := by
  simp only [voordeelUitSparenEnBeleggenPartner, toegerekendeGrondslag]
  ring

/-- Helper: `R / G · max 0 (G − H)` is never negative when `R ≥ 0` and `H ≥ 0`. -/
theorem share_nonneg {R G H : ℚ} (hH : 0 ≤ H) (hR : 0 ≤ R) : 0 ≤ R / G * max 0 (G - H) := by
  rcases le_or_gt G H with h | h
  · rw [max_eq_left (by linarith), mul_zero]
  · exact mul_nonneg (div_nonneg hR (by linarith)) (le_max_left _ _)

/-- Helper: `R / G · max 0 (G − H)` grows with `R` and with `G` when `R ≥ 0` and `H ≥ 0`. -/
theorem share_mono {R R' G G' H : ℚ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hRR : R ≤ R') (hGG : G ≤ G') :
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

/-- The deemed benefit of one person is never negative.
`0 ≤ voordeelUitSparenEnBeleggen p v` when `H ≥ 0` (art. 5.2 lid 1 and 2: the rendement is floored
at nil and the grondslag is the part above `H`). -/
theorem voordeel_nonneg (p : Parameters) (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen) :
    0 ≤ voordeelUitSparenEnBeleggen p v :=
  share_nonneg hH (le_max_left _ _)

/-- A partner's deemed benefit is never negative.
`0 ≤ voordeelUitSparenEnBeleggenPartner p v a` when `H ≥ 0` and `a ≥ 0` (art. 5.2 lid 5). -/
theorem voordeelPartner_nonneg (p : Parameters) (hH : 0 ≤ p.heffingvrijVermogen) (v : Vermogen)
    {a : ℚ} (ha : 0 ≤ a) : 0 ≤ voordeelUitSparenEnBeleggenPartner p v a := by
  rw [voordeelPartner_eq]
  have hH2 : 0 ≤ heffingvrijVermogenVan p .metPartner := by
    simp only [heffingvrijVermogenVan]
    linarith
  exact mul_nonneg ha (share_nonneg hH2 (le_max_left _ _))

/-- Debts up to the threshold count as nil.
`schulden ≤ drempel → schuldenInAanmerking p s v = 0` (art. 5.3 lid 3 f). -/
theorem schuldenInAanmerking_eq_zero (p : Parameters) (s : Situatie) (v : Vermogen)
    (h : v.schulden ≤ schuldendrempelVan p s) : schuldenInAanmerking p s v = 0 :=
  max_eq_left (by linarith)

/-! ## 2. Without the tegenbewijsregeling: tax on a loss, and no bound on the effective rate -/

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
  have hK : schuldenInAanmerking p .zonderPartner v = 0 := schuldenInAanmerking_eq_zero _ _ _ hs
  have hG : rendementsgrondslag p .zonderPartner v = v.banktegoeden + v.overigeBezittingen := by
    simp only [rendementsgrondslag, hK, sub_zero]
  have hR : rendement p .zonderPartner v =
      p.rendementBanktegoeden * v.banktegoeden +
        p.rendementOverigeBezittingen * v.overigeBezittingen := by
    simp only [rendement, hK, mul_zero, sub_zero]
    exact max_eq_right (by have := hrB.trans hr; positivity)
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
€ 59.357, whatever the actual return was.
These are bounds on the total, not on the tax per extra euro. For a single person with
`B, O ≥ 0`, debts ≤ € 3.800 (which do not count) and no persoonsgebonden aftrek, with
`x = max 0 (B + O − 59.357)`: `36% · 1,37% · x ≤ tax ≤ 36% · 6% · x` under `p2026Wettekst` and
`36% · 1,28% · x ≤ tax ≤ 36% · 6% · x` under `p2026Voorlopig` (art. 2.13, 5.1, 5.2, 5.3 lid 3 f,
5.5). The actual return does not enter the formula at all. -/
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
  have hW : pct 1.37 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357) ≤
        voordeelUitSparenEnBeleggen p2026Wettekst v ∧
      voordeelUitSparenEnBeleggen p2026Wettekst v ≤
        pct 6 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357) :=
    voordeel_between_rates p2026Wettekst (by norm_num [p2026Wettekst, pct])
      (by norm_num [p2026Wettekst, pct]) (by norm_num [p2026Wettekst]) v hb ho hs
  have hV : pct 1.28 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357) ≤
        voordeelUitSparenEnBeleggen p2026Voorlopig v ∧
      voordeelUitSparenEnBeleggen p2026Voorlopig v ≤
        pct 6 * max 0 (v.banktegoeden + v.overigeBezittingen - 59357) :=
    voordeel_between_rates p2026Voorlopig (by norm_num [p2026Voorlopig, p2026Wettekst, pct])
      (by norm_num [p2026Voorlopig, p2026Wettekst, pct])
      (by norm_num [p2026Voorlopig, p2026Wettekst]) v hb ho hs
  have eW : belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p2026Wettekst v) none 0 =
      voordeelUitSparenEnBeleggen p2026Wettekst v := by
    simp only [belastbaarInkomenSparenEnBeleggen, inkomenVoorPersoonsgebondenAftrek,
      verminderdTotNihil, sub_zero]
    exact max_eq_right (voordeel_nonneg p2026Wettekst (by norm_num [p2026Wettekst]) v)
  have eV :
      belastbaarInkomenSparenEnBeleggen (voordeelUitSparenEnBeleggen p2026Voorlopig v) none 0 =
        voordeelUitSparenEnBeleggen p2026Voorlopig v := by
    simp only [belastbaarInkomenSparenEnBeleggen, inkomenVoorPersoonsgebondenAftrek,
      verminderdTotNihil, sub_zero]
    exact max_eq_right
      (voordeel_nonneg p2026Voorlopig (by norm_num [p2026Voorlopig, p2026Wettekst]) v)
  have h36 : (0 : ℚ) ≤ pct 36 := by norm_num [pct]
  rw [eW, eV]
  exact ⟨⟨mul_le_mul_of_nonneg_left hW.1 h36, mul_le_mul_of_nonneg_left hW.2 h36⟩,
    ⟨mul_le_mul_of_nonneg_left hV.1 h36, mul_le_mul_of_nonneg_left hV.2 h36⟩⟩

/-- Without the tegenbewijsregeling you pay box 3 tax on a year in which you lost money: a single
person whose shares of € 1.000.000 fell to € 900.000 pays € 20.317,89.
Wealth `⟨0, 1.000.000, 0⟩` on 1 January; the year `⟨0, 0, 1.000.000, 900.000, 0, 0⟩` (no regular
benefits or interest, saldo 1.000.000 at the start and 900.000 at the end, no stortingen or
onttrekkingen) has actual return −100.000 (art. 5.26 to 5.28). The forfait tax (art. 2.13, 5.1,
5.2) is 25.397.361 / 1.250 under both `p2026Wettekst` and `p2026Voorlopig` (no bank balance, so
the bank percentage does not matter); invoking the tegenbewijsregeling (art. 5.25 lid 1 and 2)
brings it to nil under both. -/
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
For every `M` there are wealth `v` and a year `i` that start from that wealth with actual return
`W > 0` and `M · W <` the forfait tax, under both `p2026Wettekst` and `p2026Voorlopig`
(art. 2.13, 5.1, 5.2, 5.26 to 5.28). The witness: shares of € 1.000.000 that end the year
`1 / (|M| + 1)` euro higher, against a forfait tax of € 20.317,89. Invoking the
tegenbewijsregeling caps the rate at 36% (`tegenbewijs_caps_box3_tax`). -/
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

/-! ## 3. With the tegenbewijsregeling -/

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
For any parameters with `tarief ≥ 0` and `H ≥ 0`, wealth `v`, actual return `w` and remaining
persoonsgebonden aftrek `pga ≥ 0`, with `T` the tax when the tegenbewijs is invoked:
`0 ≤ T ≤ tarief · max 0 w`, `T ≤` the tax without it, and `T = 0` when `w ≤ 0` (art. 2.13, 5.1,
5.2, 5.25 lid 1 and 2, 6.2 lid 2). For both 2026 sets `tarief = 36%`. -/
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
For `0 ≤ a` (the partner's share of the joint grondslag, which fixes the share of the joint actual
return), joint wealth `v`, joint actual return `W` and `pga ≥ 0`:
`T ≤ tarief · max 0 (a · W)` and `T = 0` when `W ≤ 0` (art. 2.13, 2.17 lid 2, 5.2 lid 5, 5.25
lid 1, 2, 4 and 5). -/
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
6.2 lid 2). The assessment module computes box 3 without a partner, so this is the single-person
case; `tegenbewijs_caps_box3_tax_partner` covers partners. -/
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

/-! ## 4. Partners: the joint computation against two single computations -/

/-- For two full-year partners who each own at least the heffingvrij vermogen and have no debts
that count, the joint computation changes their total deemed benefit by an exact amount, which is
positive (they pay more together) exactly when the partner with more wealth has the lower
effective percentage.
With `G_A, G_B` the single rendementsgrondslagen, `e_A, e_B` the single effective percentages and
`H` the heffingvrij vermogen of one person, for every split `a`:
`V_partner(a) + V_partner(1 − a) − (V_A + V_B) = H · (e_A − e_B) · (G_B − G_A) / (G_A + G_B)`
(art. 2.17 lid 2, 5.2 lid 1, 2 and 5, 5.3 lid 3 f, 5.5). Conditions: `H > 0`, bank and other-asset
percentages ≥ 0, partners' debt threshold at least twice the single one (2026: 7.600 = 2 · 3.800),
and each partner with `B, O ≥ 0`, debts ≤ the single threshold and `G ≥ H`. -/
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
  have hKA : schuldenInAanmerking p .zonderPartner A = 0 := schuldenInAanmerking_eq_zero _ _ _ hAs
  have hKB : schuldenInAanmerking p .zonderPartner B = 0 := schuldenInAanmerking_eq_zero _ _ _ hBs
  have hKJ : schuldenInAanmerking p .metPartner (A.tezamen B) = 0 := by
    apply schuldenInAanmerking_eq_zero
    simp only [Vermogen.tezamen, schuldendrempelVan]
    linarith
  have hGA : rendementsgrondslag p .zonderPartner A = A.banktegoeden + A.overigeBezittingen := by
    simp only [rendementsgrondslag, hKA, sub_zero]
  have hGB : rendementsgrondslag p .zonderPartner B = B.banktegoeden + B.overigeBezittingen := by
    simp only [rendementsgrondslag, hKB, sub_zero]
  have hGJ : rendementsgrondslag p .metPartner (A.tezamen B) =
      (A.banktegoeden + A.overigeBezittingen) + (B.banktegoeden + B.overigeBezittingen) := by
    simp only [rendementsgrondslag]
    rw [hKJ]
    simp only [Vermogen.tezamen]
    ring
  have hRA : rendement p .zonderPartner A =
      p.rendementBanktegoeden * A.banktegoeden +
        p.rendementOverigeBezittingen * A.overigeBezittingen := by
    simp only [rendement, hKA, mul_zero, sub_zero]
    exact max_eq_right (by positivity)
  have hRB : rendement p .zonderPartner B =
      p.rendementBanktegoeden * B.banktegoeden +
        p.rendementOverigeBezittingen * B.overigeBezittingen := by
    simp only [rendement, hKB, mul_zero, sub_zero]
    exact max_eq_right (by positivity)
  have hRJ : rendement p .metPartner (A.tezamen B) =
      (p.rendementBanktegoeden * A.banktegoeden +
          p.rendementOverigeBezittingen * A.overigeBezittingen) +
        (p.rendementBanktegoeden * B.banktegoeden +
          p.rendementOverigeBezittingen * B.overigeBezittingen) := by
    simp only [rendement]
    rw [hKJ]
    simp only [Vermogen.tezamen, mul_zero, sub_zero]
    rw [max_eq_right (by positivity)]
    ring
  simp only [voordeel_eq, effectiefRendementspercentage, grondslagSparenEnBeleggen,
    voorZoverMeerDan, heffingvrijVermogenVan]
  rw [hGA, hGB, hGJ, hRA, hRB, hRJ]
  rw [hGA] at hAG
  rw [hGB] at hBG
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  have h1 : A.banktegoeden + A.overigeBezittingen ≠ 0 := by intro h; linarith
  have h2 : B.banktegoeden + B.overigeBezittingen ≠ 0 := by intro h; linarith
  have h3 :
      A.banktegoeden + A.overigeBezittingen + (B.banktegoeden + B.overigeBezittingen) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- Under the same conditions, partners' total deemed benefit (and so their box 3 tax, 36% of it
when there is no persoonsgebonden aftrek or tegenbewijs) is higher together than alone exactly when
the partner with more wealth has the lower effective percentage (for example most of the money in
the bank with the richer partner, shares with the other); by `partners_joint_minus_singles`, with
equal wealth or equal percentages the two computations agree.
`V_A + V_B < V_partner(a) + V_partner(1 − a) ↔ 0 < (e_A − e_B) · (G_B − G_A)` for every split `a`
(art. 2.17 lid 2, 5.2 lid 1, 2 and 5, 5.3 lid 3 f, 5.5), from `partners_joint_minus_singles`
with `H > 0` and `G_A + G_B > 0`. -/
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
For every `a`, with `J = A.tezamen B`:
`tax(V_partner J a) + tax(V_partner J (1 − a)) = tax(V_A) + tax(V_B) + 77.553.073.959.339 /
88.279.750.000` under `p2026Wettekst`, and `+ 9.882.573.139.527 / 11.034.968.750` under
`p2026Voorlopig` (art. 2.13, 2.17 lid 2, 5.2 lid 5; box3-huidig.md P9). Alone A pays nothing and
B pays 36% of 1,37% (1,28%) of 940.643; together the heffingvrij vermogen of A is applied at the
joint average percentage, which B's bank balance pulls down. Full-year partners cannot opt out. -/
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
For every `a`: the joint tax `tax(V_partner J a) + tax(V_partner J (1 − a))` is 0, while
`tax(V_A) + tax(V_B) = 1.602.639 / 1.250`, under both `p2026Wettekst` and `p2026Voorlopig`
(art. 2.13, 5.2 lid 1 and 5, 5.5; box3-huidig.md P9). -/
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

/-! ## 5. The forfait as a function of wealth -/

/-- Helper: the rendementsgrondslag is continuous in (bank, other assets, debts). -/
theorem rendementsgrondslag_continuous (p : Parameters) (s : Situatie) :
    Continuous fun x : ℚ × ℚ × ℚ => rendementsgrondslag p s ⟨x.1, x.2.1, x.2.2⟩ := by
  unfold rendementsgrondslag schuldenInAanmerking voorZoverMeerDan
  fun_prop

/-- Helper: the rendement is continuous in (bank, other assets, debts). -/
theorem rendement_continuous (p : Parameters) (s : Situatie) :
    Continuous fun x : ℚ × ℚ × ℚ => rendement p s ⟨x.1, x.2.1, x.2.2⟩ := by
  unfold rendement schuldenInAanmerking voorZoverMeerDan
  fun_prop

/-- Helper: effective percentage times grondslag is continuous in (bank, other assets, debts)
whenever the heffingvrij vermogen that applies is positive. -/
theorem deemed_benefit_continuous (p : Parameters) (s : Situatie)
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

/-- The deemed benefit has no cliff as a function of bank balances, other assets and debts, in
particular not at the heffingvrij vermogen or the debt threshold: it is continuous, for a single
person and for each partner. (The values put in come after exemptions and valuation, which can
jump: see section 6.)
For any parameters with `H > 0` (both 2026 sets: € 59.357), the maps
`(B, O, S) ↦ voordeelUitSparenEnBeleggen p ⟨B, O, S⟩` and, for every split `a`,
`(B, O, S) ↦ voordeelUitSparenEnBeleggenPartner p ⟨B, O, S⟩ a` are continuous on `ℚ³`
(art. 5.2 lid 1, 2 and 5, 5.3 lid 1 and 3 f, 5.5). The debt threshold, the floor on the rendement
and the heffingvrij vermogen all enter through `max`, and the division by the rendementsgrondslag
only matters where it is above `H > 0`. With `voordeel_between_rates`: without counted debts, the
voordeel is at most 6% of the assets above `H` (a bound on the total, not per extra euro). -/
theorem voordeel_continuous (p : Parameters) (hH : 0 < p.heffingvrijVermogen) :
    Continuous (fun x : ℚ × ℚ × ℚ => voordeelUitSparenEnBeleggen p ⟨x.1, x.2.1, x.2.2⟩) ∧
    ∀ a : ℚ,
      Continuous
        (fun x : ℚ × ℚ × ℚ => voordeelUitSparenEnBeleggenPartner p ⟨x.1, x.2.1, x.2.2⟩ a) := by
  refine ⟨deemed_benefit_continuous p .zonderPartner hH, fun a => ?_⟩
  simp only [voordeelPartner_eq]
  exact continuous_const.mul
    (deemed_benefit_continuous p .metPartner (by simp only [heffingvrijVermogenVan]; linarith))

/-- In 2026 the deemed benefit has no cliff: under both parameter sets it is a continuous function
of bank balances, other assets and debts, for a single person and for each partner.
`voordeel_continuous` for `p2026Wettekst` and `p2026Voorlopig` (`H = 59.357 > 0`; art. 5.2, 5.3,
5.5). -/
theorem voordeel_continuous_2026 :
    (Continuous (fun x : ℚ × ℚ × ℚ =>
        voordeelUitSparenEnBeleggen p2026Wettekst ⟨x.1, x.2.1, x.2.2⟩) ∧
      ∀ a : ℚ, Continuous (fun x : ℚ × ℚ × ℚ =>
        voordeelUitSparenEnBeleggenPartner p2026Wettekst ⟨x.1, x.2.1, x.2.2⟩ a)) ∧
    (Continuous (fun x : ℚ × ℚ × ℚ =>
        voordeelUitSparenEnBeleggen p2026Voorlopig ⟨x.1, x.2.1, x.2.2⟩) ∧
      ∀ a : ℚ, Continuous (fun x : ℚ × ℚ × ℚ =>
        voordeelUitSparenEnBeleggenPartner p2026Voorlopig ⟨x.1, x.2.1, x.2.2⟩ a)) :=
  ⟨voordeel_continuous p2026Wettekst (by norm_num [p2026Wettekst]),
    voordeel_continuous p2026Voorlopig (by norm_num [p2026Voorlopig, p2026Wettekst])⟩

/-- Helper: effective percentage times grondslag grows with bank balances and other assets and
falls with debts, when the percentages and the heffingvrij vermogen are not negative. -/
theorem deemed_benefit_mono (p : Parameters) (s : Situatie) (hrB : 0 ≤ p.rendementBanktegoeden)
    (hrO : 0 ≤ p.rendementOverigeBezittingen) (hrS : 0 ≤ p.rendementSchulden)
    (hH : 0 ≤ heffingvrijVermogenVan p s) (v w : Vermogen) (hb : v.banktegoeden ≤ w.banktegoeden)
    (ho : v.overigeBezittingen ≤ w.overigeBezittingen) (hs : w.schulden ≤ v.schulden) :
    effectiefRendementspercentage p s v * grondslagSparenEnBeleggen p s v ≤
      effectiefRendementspercentage p s w * grondslagSparenEnBeleggen p s w := by
  have hK : schuldenInAanmerking p s w ≤ schuldenInAanmerking p s v := by
    unfold schuldenInAanmerking voorZoverMeerDan
    exact max_le_max le_rfl (by linarith)
  have hR : rendement p s v ≤ rendement p s w := by
    have h1 := mul_le_mul_of_nonneg_left hb hrB
    have h2 := mul_le_mul_of_nonneg_left ho hrO
    have h3 := mul_le_mul_of_nonneg_left hK hrS
    unfold rendement
    exact max_le_max le_rfl (by linarith)
  have hG : rendementsgrondslag p s v ≤ rendementsgrondslag p s w := by
    unfold rendementsgrondslag
    linarith
  have hR0 : 0 ≤ rendement p s v := le_max_left _ _
  exact share_mono hH hR0 hR hG

/-- More bank balance or more other assets never lower your deemed benefit, and more debt never
raises it, alone or as a partner.
For parameters with non-negative percentages and `H ≥ 0` (both 2026 sets), if `B ≤ B'`, `O ≤ O'`
and `S' ≤ S` then `voordeel ⟨B, O, S⟩ ≤ voordeel ⟨B', O', S'⟩`, and the same for
`voordeelUitSparenEnBeleggenPartner` with any split `a ≥ 0` (art. 5.2 lid 1, 2 and 5, 5.3; P16 in
box3-huidig.md). This does not say that net wealth moves the benefit one way: see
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

/-- Moving money from the bank to other assets raises your deemed benefit by exactly the
difference in percentages times the moved amount times the share of your wealth that is taxed, as
long as your rendement is positive.
For `rB ≤ rO`, `d ≥ 0` and `rendement > 0`:
`voordeel ⟨B − d, O + d, S⟩ − voordeel ⟨B, O, S⟩ = (rO − rB) · d · g / G` with `g` the grondslag
sparen en beleggen and `G` the rendementsgrondslag of `⟨B, O, S⟩` (art. 5.2 lid 1 and 2, 5.3
lid 1). `G` and `g` do not change; only the rendement does. A real move has `d ≤ B`; the identity
also holds for larger `d` in the model, but there the law would treat an overdrawn account as a
debt, not as a negative bank balance. -/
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
  have hraw : 0 < p.rendementBanktegoeden * v.banktegoeden +
      p.rendementOverigeBezittingen * v.overigeBezittingen -
      p.rendementSchulden * schuldenInAanmerking p .zonderPartner v := by
    by_contra h
    rw [not_lt] at h
    simp only [rendement] at hR
    rw [max_eq_left h] at hR
    exact lt_irrefl _ hR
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
For `d ≥ 0` and `rendement > 0`:
`voordeel ⟨B − d, O + d, S⟩ − voordeel ⟨B, O, S⟩ = 4,63% · d · g / G` under `p2026Wettekst` and
`4,72% · d · g / G` under `p2026Voorlopig` (art. 5.2 lid 1 and 2). -/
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
  constructor
  · intro hR
    rw [bank_to_other_assets_exact p2026Wettekst (by norm_num [p2026Wettekst, pct]) v d hd hR]
    have : p2026Wettekst.rendementOverigeBezittingen - p2026Wettekst.rendementBanktegoeden =
        pct 4.63 := by
      norm_num [p2026Wettekst, pct]
    rw [this]
  · intro hR
    rw [bank_to_other_assets_exact p2026Voorlopig
      (by norm_num [p2026Voorlopig, p2026Wettekst, pct]) v d hd hR]
    have : p2026Voorlopig.rendementOverigeBezittingen - p2026Voorlopig.rendementBanktegoeden =
        pct 4.72 := by
      norm_num [p2026Voorlopig, p2026Wettekst, pct]
    rw [this]

/-- FINDING: the exact formula for moving bank money to other assets fails when the rendement is
floored at nil: with € 500.000 in the bank and € 403.800 of debt, moving € 1 changes nothing,
although the formula predicts 1,88 cents.
Under `p2026Wettekst`: `rendement ⟨500.000, 0, 403.800⟩ = 0`, the voordeel is 0 before and after
moving € 1, while `(rO − rB) · 1 · g / G = 18.817.709 / 10⁹ > 0` (art. 5.2 lid 2, third sentence;
box3-huidig.md P4 and P6). So the condition `0 < rendement` in `bank_to_other_assets_exact` is
needed. -/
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
For `rB ≤ rS`, `d ≥ 0`, `drempel + d ≤ S` and `rendement > 0`:
`voordeel ⟨B − d, O, S − d⟩ − voordeel ⟨B, O, S⟩ = (rS − rB) · d · g / G`, and with `H ≥ 0` this is
`≥ 0` (art. 5.2 lid 1 and 2, 5.3 lid 1 and 3 f; box3-huidig.md P7). It is strictly positive when
`d > 0`, `rB < rS` and `g > 0`. Both 2026 sets have `rB < rS = 2,70%`, so repaying debt from
savings raises box 3 tax there; the sign rests on the provisional or 2025 bank percentage. -/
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
  suffices hEq :
      voordeelUitSparenEnBeleggen p ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ -
          voordeelUitSparenEnBeleggen p v =
        (p.rendementSchulden - p.rendementBanktegoeden) * d *
          grondslagSparenEnBeleggen p .zonderPartner v / rendementsgrondslag p .zonderPartner v by
    refine ⟨hEq, fun hH => ?_⟩
    rw [← sub_nonneg, hEq]
    have hc : 0 ≤ (p.rendementSchulden - p.rendementBanktegoeden) * d :=
      mul_nonneg (sub_nonneg.mpr hr) hd
    simp only [grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan]
    rcases le_or_gt (rendementsgrondslag p .zonderPartner v) p.heffingvrijVermogen with h | h
    · rw [max_eq_left (by linarith), mul_zero, zero_div]
    · exact div_nonneg (mul_nonneg hc (le_max_left _ _)) (by linarith)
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
  have hraw : 0 < p.rendementBanktegoeden * v.banktegoeden +
      p.rendementOverigeBezittingen * v.overigeBezittingen -
      p.rendementSchulden * schuldenInAanmerking p .zonderPartner v := by
    by_contra h
    rw [not_lt] at h
    simp only [rendement] at hR
    rw [max_eq_left h] at hR
    exact lt_irrefl _ hR
  have hR' : rendement p .zonderPartner ⟨v.banktegoeden - d, v.overigeBezittingen, v.schulden - d⟩ =
      rendement p .zonderPartner v + (p.rendementSchulden - p.rendementBanktegoeden) * d := by
    simp only [rendement, hK]
    rw [max_eq_right hraw.le, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hd])]
    ring
  simp only [voordeel_eq, grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan]
  rw [hG, hR']
  ring

/-- In the 2026 single-person example (bank € 40.000, shares € 200.000, loan € 50.000), repaying
€ 10.000 of the loan from the bank raises box 3 tax by € 33,22 (1,37%) or € 35,46 (1,28%).
`tax ⟨30.000, 200.000, 40.000⟩ − tax ⟨40.000, 200.000, 50.000⟩ = 2.823.303 / 85.000` under
`p2026Wettekst` and `28.636.359 / 807.500` under `p2026Voorlopig` (art. 2.13, 5.2, 5.3 lid 3 f;
box3-huidig.md section 12.1 and P7). -/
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

/-- Helper: with no bank balance, other assets `100.000 + K` and debts `3.800 + K`, the
rendementsgrondslag is 100.000 and the rendement is 6.000 + 3,3% · K, for any parameters with the
2026 threshold, other-asset and debt percentages. -/
theorem leveraged_wealth (p : Parameters) (hp : p.schuldendrempel = 3800)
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

/-- The effective percentage of the forfait has no upper bound: with enough borrowed money in
shares, a net wealth of € 100.000 can be deemed to return more than any given percentage.
For every `M` there is wealth with `B, O, S ≥ 0` and rendementsgrondslag 100.000 whose effective
percentage is above `M`, under both `p2026Wettekst` and `p2026Voorlopig` (art. 5.2 lid 2, 5.3
lid 1 and 3 f; box3-huidig.md P5). The witness: shares `100.000 + K` and debts `3.800 + K` with
`K = 4.000.000 · (|M| + 1)`, so the effective percentage is `6% + 1,32 · (|M| + 1)`. -/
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

/-! ## 6. The leegwaarderatio table: cliffs in the value of a let home -/

/-- Helper: the rows of the leegwaarderatio table (UB IB 2001 art. 17a lid 2), each open on the
left and closed on the right. -/
theorem leegwaarderatio_rows (x : ℚ) :
    (0 < x → x ≤ 1 → leegwaarderatio x = pct 73) ∧ (1 < x → x ≤ 2 → leegwaarderatio x = pct 79) ∧
    (2 < x → x ≤ 3 → leegwaarderatio x = pct 84) ∧ (3 < x → x ≤ 4 → leegwaarderatio x = pct 90) ∧
    (4 < x → x ≤ 5 → leegwaarderatio x = pct 95) ∧ (5 < x → leegwaarderatio x = pct 100) := by
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_,
    fun h0 => ?_⟩ <;>
  · unfold leegwaarderatio
    split_ifs <;> first | rfl | (exfalso; linarith)

/-- Any rent above a row boundary of the leegwaarderatio table, however small the excess, raises
the box 3 value of a let home by 5% or 6% of its WOZ value at once.
For `WOZ > 0` and `ε > 0`, with `w(h) = waardeVerhuurdeWoning WOZ h` (yearly rent `h`):
`w(5% · WOZ + ε) − w(5% · WOZ) = 5% · WOZ`, and if `ε ≤ 1% · WOZ` also
`w(1% · WOZ + ε) − w(1% · WOZ) = 6% · WOZ`, `w(2% · WOZ + ε) − w(2% · WOZ) = 5% · WOZ`,
`w(3% · WOZ + ε) − w(3% · WOZ) = 6% · WOZ`, `w(4% · WOZ + ε) − w(4% · WOZ) = 5% · WOZ`
(Wet IB 2001 art. 5.20 lid 3; UB IB 2001 art. 17a lid 1 and 2). This is the table as the module
encodes it, for a dwelling let as a whole: the module leaves out the € 20 000 reduction of
art. 17a lid 4 (which moves the boundaries and the jumps to the reduced WOZ value) and the
market-value cap of lid 6 (which can replace the value). -/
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
  · rw [(leegwaarderatio_rows _).2.2.2.2.2 (by linarith),
      (leegwaarderatio_rows _).2.2.2.2.1 (by norm_num) le_rfl]
    unfold pct
    ring
  · have ht1 : ε / woz * 100 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hwoz]
      unfold pct at hε1
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(leegwaarderatio_rows _).2.1 (by linarith) (by linarith),
        (leegwaarderatio_rows _).1 (by norm_num) le_rfl]
      unfold pct
      ring
    · rw [(leegwaarderatio_rows _).2.2.1 (by linarith) (by linarith),
        (leegwaarderatio_rows _).2.1 (by norm_num) le_rfl]
      unfold pct
      ring
    · rw [(leegwaarderatio_rows _).2.2.2.1 (by linarith) (by linarith),
        (leegwaarderatio_rows _).2.2.1 (by norm_num) le_rfl]
      unfold pct
      ring
    · rw [(leegwaarderatio_rows _).2.2.2.2.1 (by linarith) (by linarith),
        (leegwaarderatio_rows _).2.2.2.1 (by norm_num) le_rfl]
      unfold pct
      ring

/-- One cent more monthly rent on a let home with a WOZ value of € 300.000 (from € 1.250, a yearly
rent of exactly 5%, to € 1.250,01) raises its box 3 value by € 15.000 and, for an owner who also
has € 40.000 in the bank, the box 3 tax by € 318,63 (1,37%) or € 318,52 (1,28%).
The yearly rent of the table is twelve times the monthly rent on 1 January (UB IB 2001 art. 17a
lid 3, `jaarhuur`): € 15.000 and € 15.000,12. With tenant protection and no exception (art. 5.20
lid 3 and 5): `waardeWoning 300.000 (jaarhuur 1.250,01) − waardeWoning 300.000 (jaarhuur 1.250) =
15.000`; the voordeel rises by 4.890.053.127 / 5.525.000 and the tax by 44.010.478.143 /
138.125.000 under `p2026Wettekst`, and by 611.056.311 / 690.625 and 5.499.506.799 / 17.265.625
under `p2026Voorlopig` (art. 2.13, 5.2; UB IB 2001 art. 17a lid 1 to 3; box3-huidig.md P13, which
uses a yearly rent of € 15.001 and gets the same numbers). The module leaves out lid 4 and 6 of
art. 17a; where the market-value cap of lid 6 applies the jump can be smaller. -/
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
the module's choice `leegwaarderatioZonderHuur`, not the statute). This is a fact about the model,
not a claim about the law: use for no rent is hardly verhuur at all, so art. 5.20 lid 3 would not
apply, and a token rent between related parties falls under the exception of art. 5.20 lid 5 b. -/
theorem zero_rent_counts_in_full :
    waardeWoning 300000 0 true false = 300000 ∧ waardeWoning 300000 1 true false = 219000 := by
  decide +kernel

/-! ## 7. The debt threshold -/

/-- Debts up to the threshold do not change your deemed benefit at all: it is the same as with
no debts, for a single person (up to € 3.800) and for partners (up to € 7.600 together).
For any parameters with non-negative thresholds: if `S ≤ schuldendrempel` then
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

/-- A saver with only bank balances and no debts that count has a deemed benefit of the bank
percentage times the part above the heffingvrij vermogen: a straight line from nil at `H`.
For `rB ≥ 0`, `H ≥ 0` and `S ≤ schuldendrempel`: `voordeel ⟨t, 0, S⟩ = rB · max 0 (t − H)`
(art. 5.2 lid 1 and 2, 5.3 lid 3 f; box3-huidig.md P3). -/
theorem voordeel_bank_only (p : Parameters) (hrB : 0 ≤ p.rendementBanktegoeden)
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

/-- In 2026, borrowing up to € 3.800 and keeping the money in the bank raises the deemed benefit
of a saver above the heffingvrij vermogen by the bank percentage of the loan: € 52,06 (1,37%) or
€ 48,64 (1,28%) for the full € 3.800, because the loan does not count and the cash does.
For `B ≥ 59.357` and `0 ≤ d ≤ 3.800`: `voordeel ⟨B + d, 0, d⟩ − voordeel ⟨B, 0, 0⟩ = 1,37% · d`
under `p2026Wettekst` and `1,28% · d` under `p2026Voorlopig` (art. 5.2, 5.3 lid 3 f;
box3-huidig.md P8). In the actual return (art. 5.27 lid 2) the interest on that loan counts from
the first euro. -/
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
