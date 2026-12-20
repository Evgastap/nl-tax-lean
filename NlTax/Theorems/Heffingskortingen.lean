import NlTax.Theorems.MarginaleDruk
import NlTax.Theorems.Tarief

/-!
# Theorems: tax credits (heffingskortingen), 2026

Facts about `NlTax.Heffingskortingen` with `p2026` and about the whole 2026 assessment
`NlTax.Inkomstenbelasting.verschuldigd jaar2026`, mostly for two returns, both born in 1946 or
later, with no own home, deductions, box 2 or box 3:
* "an employee with wage `x`": `{ overigInkomenWerkEnWoning := x, arbeidsinkomen := x }`, below
  the AOW age all year, no IACK unless stated;
* "a pensioner with income `x`": `{ overigInkomenWerkEnWoning := x, arbeidsinkomen := 0,
  aow := .bereiktVoorHetJaar }`, past the AOW age all year, no work.

In this file
1. The arbeidskorting just above 11.965, where onderdeel a and b both run and an extra euro of
   wage lowers what the employee owes.
2. The algemene heffingskorting reaches nil at 78.423,09, 2,91 euro before the top bracket starts,
   with the marginal rates around that point.
3. The IACK: crossing the partner's arbeidsinkomen costs the whole credit; for the couple it moves
   to the other partner without a jump.
4. The cap: what is due lies between nil and the levy, and how the credit is divided over tax and
   premium changes nothing.
5. The ouderenkorting: nil from 59.782, with a pensioner's marginal rates around its phase-out.

The marginal rates on every income range are in `NlTax.Theorems.MarginaleDruk`.

Left out: the second sentence of art. 8.11 lid 2 (at least the arbeidskorting granted in the wage
tax). The employee results up to 45.592 describe someone whose payroll granted no more than the
first-sentence amount; for others the fall in section 1 can disappear.

Open legal question: whether the offsets of art. 2.7 lid 3 and Wfsv art. 9 lid 2 stop at nil
(section 4; see the module header).
-/

namespace NlTax.Theorems.Heffingskortingen

open NlTax NlTax.Heffingskortingen
open MarginaleDruk (tariff_second_row ahk_phase_out ahk_nil arbeidskorting_double_build_up
  arbeidskorting_b_build_up arbeidskorting_phase_out
  arbeidskorting_le ouderenkorting_phase_out ouderenkorting_nil)

/-! ## Helpers -/

/-- Up to 46.002 the ouderenkorting is the full 2.067 (art. 8.17 lid 2). -/
lemma ouk_full {v : Euro} (h : v ≤ 46002) : ouderenkorting p2026 v = 2067 := by
  norm_num [ouderenkorting, verminderdTotNihil, voorZoverMeerDan, p2026, max_eq_left
    (show v - 46002 ≤ 0 by linarith)]

/-- In the window above 11.965: onderdeel a (8,324% of the whole arbeidsinkomen, below its maximum
996) plus onderdeel b (31,009% above 11.965) (art. 8.11 lid 2 a and b). -/
lemma ak_window {x : Euro} (h1 : 11965 < x) (h2 : x ≤ 996 / pct 8.324) :
    arbeidskorting p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) :=
  arbeidskorting_double_build_up h1.le (by norm_num [pct] at h2; linarith)

/-- Above the window the two-segment formula overstates the arbeidskorting. -/
lemma ak_above_window_lt {x : Euro} (hw : 996 / pct 8.324 < x) :
    arbeidskorting p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965) := by
  have hw' : 24900000 / 2081 < x := by norm_num [pct] at hw; exact hw
  rcases le_total x (801422685 / 31009) with h' | h'
  · rw [arbeidskorting_b_build_up hw'.le h']
    norm_num [pct]; linarith
  · refine (arbeidskorting_le x).trans_lt ?_
    norm_num [pct]; linarith

/-- With a qualifying child and one partner, the IACK applies exactly when the arbeidsinkomen is
above 6.239 and below the partner's, or equal and the taxpayer is older (art. 8.14a lid 1 and 3).
The short-partnership flag plays no part in the statute. -/
lemma iackRecht_one_partner_iff (a b : Euro) (o k : Bool) :
    iackRecht p2026 a true [⟨b, o, k⟩] = true ↔ 6239 < a ∧ (a < b ∨ (a = b ∧ o = true)) := by
  simp only [iackRecht, lagerArbeidsinkomenDan, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rfl

/-- With one partner: the IACK on one's own arbeidsinkomen if the lower earner, else nil. -/
lemma iack_one_partner (a b : Euro) (o k : Bool) :
    inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, k⟩])
    = if a < b ∨ (a = b ∧ o = true) then inkomensafhankelijkeCombinatiekorting p2026 a true
      else 0 := by
  have hlow : a ≤ 6239 → inkomensafhankelijkeCombinatiekorting p2026 a true = 0 := by
    intro ha
    show min (p2026.iackPercentage * voorZoverMeerDan a p2026.iackGrens) p2026.iackMaximum = 0
    rw [show voorZoverMeerDan a p2026.iackGrens = 0 from max_eq_left (sub_nonpos.2 ha), mul_zero]
    norm_num [p2026]
  have hr := iackRecht_one_partner_iff a b o k
  by_cases hc : a < b ∨ (a = b ∧ o = true)
  · rw [ite_eq_left hc]
    by_cases ha : 6239 < a
    · rw [hr.2 ⟨ha, hc⟩]
    · rw [Bool.eq_false_iff.2 fun h => ha (hr.1 h).1, hlow (not_lt.mp ha)]
      rfl
  · rw [ite_eq_right hc, Bool.eq_false_iff.2 fun h => hc (hr.1 h).2]
    rfl

/-- The lower-earning parent gets 11,45% above 6.239, at most 3.032; the higher-earning parent
gets nothing (art. 8.14a lid 1 c and lid 2). -/
lemma iack_lower_and_higher_parent {a b : Euro} (o k : Bool) :
    (6239 < a → a < b → inkomensafhankelijkeCombinatiekorting p2026 a
        (iackRecht p2026 a true [⟨b, o, k⟩]) = min (pct 11.45 * (a - 6239)) 3032)
    ∧ (b < a → inkomensafhankelijkeCombinatiekorting p2026 a
        (iackRecht p2026 a true [⟨b, o, k⟩]) = 0) := by
  constructor
  · intro ha hab
    rw [iack_one_partner, ite_eq_left (Or.inl hab)]
    show min (p2026.iackPercentage * voorZoverMeerDan a p2026.iackGrens) p2026.iackMaximum = _
    rw [show voorZoverMeerDan a p2026.iackGrens = a - 6239 from max_eq_right (sub_nonneg.2 ha.le)]
    rfl
  · intro hba
    rw [iack_one_partner, ite_eq_right (by rintro (h | ⟨h, _⟩) <;> linarith)]

/-- Without AOW premium, 17,85/35,75 = 357/715 of the credits with an AOW part is left (art. 8.3
to 8.6 with Wfsv 12 lid 1 a). -/
lemma aow_factor_eq : (gecombineerdHeffingspercentage p2026 - p2026.premieAow)
    / gecombineerdHeffingspercentage p2026 = 357 / 715 := by
  decide +kernel

/-- In 2026 the credit before the cap is not negative when the premium fractions are not. -/
lemma credit_nonneg_2026 (q : Persoon) (h1 : 0 ≤ q.premieplicht.aow)
    (h2 : 0 ≤ q.premieplicht.anw) (h3 : 0 ≤ q.premieplicht.wlz) (hg : 0 ≤ q.groeneVrijstelling) :
    0 ≤ gecombineerdeHeffingskortingVoorMaximum p2026 q := by
  have hahk : 0 ≤ algemeneHeffingskorting p2026 q.verzamelinkomen := le_max_left _ _
  have hak : 0 ≤ arbeidskorting p2026 q.arbeidsinkomen := le_max_left _ _
  have hiack : 0 ≤ inkomensafhankelijkeCombinatiekorting p2026 q.arbeidsinkomen q.iackRecht := by
    unfold inkomensafhankelijkeCombinatiekorting
    split_ifs
    · exact le_min (mul_nonneg (by norm_num [p2026, pct]) (le_max_left _ _))
        (by norm_num [p2026])
    · exact le_rfl
  have hjgk :
      0 ≤ jonggehandicaptenkorting p2026 (jonggehandicaptenkortingGeldt q.wajong q.aow) := by
    unfold jonggehandicaptenkorting
    split_ifs <;> norm_num [p2026]
  have houk : 0 ≤ (if ouderenkortingGeldt q.aow then ouderenkorting p2026 q.verzamelinkomen
      else 0) := by
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have haok : 0 ≤ alleenstaandeOuderenkorting p2026
      (q.alleenstaandeOuderenkortingRecht && ouderenkortingGeldt q.aow) := by
    unfold alleenstaandeOuderenkorting
    split_ifs <;> norm_num [p2026]
  have hgr : 0 ≤ kortingGroeneBeleggingen p2026 q.groeneVrijstelling :=
    mul_nonneg (by norm_num [p2026, pct]) hg
  have hA : 0 ≤ deelMetAowDeel (kortingen p2026 q) := by
    simp only [deelMetAowDeel, kortingen]
    linarith
  have hZ : 0 ≤ deelZonderAowDeel (kortingen p2026 q) := by
    simp only [deelZonderAowDeel, kortingen]
    linarith
  simp only [gecombineerdeHeffingskortingVoorMaximum, heffingskortingInkomstenbelasting,
    heffingskortingVolksverzekeringen, heffingskortingAow, heffingskortingAnw, heffingskortingWlz]
  generalize deelMetAowDeel (kortingen p2026 q) = A at *
  generalize deelZonderAowDeel (kortingen p2026 q) = Z at *
  simp only [gecombineerdHeffingspercentage, p2026, pct]
  norm_num
  nlinarith [mul_nonneg h1 hA, mul_nonneg h2 hA, mul_nonneg h2 hZ, mul_nonneg h3 hA,
    mul_nonneg h3 hZ]

/-! ### The assessment as levy minus credit -/

/-- With only box 1 income, what is due is the box 1 levy minus the uncapped credit, or nil
(art. 2.18, 3.1, 8.1 lid 1 b, 8.8, 2.7). -/
lemma due_only_box1_income (x w : Euro) (s : AowStatus) (r : Bool) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := w, aow := s, iackRecht := r }
    = max 0 (Box1.gecombineerdeHeffingBox1 Box1.jaar2026 (Inkomstenbelasting.aowPositie s) false
        x 0
      - gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := x, arbeidsinkomen := w, aow := s, iackRecht := r }) := by
  have hpga : min (0 : ℚ) (max 0 x) = 0 := min_eq_left (le_max_left _ _)
  have hb3 : Box3.voordeelUitSparenEnBeleggen Box3.p2026Wettekst ⟨0, 0, 0⟩ = 0 := by
    decide +kernel
  have hb3' : Box3.belastbaarInkomenSparenEnBeleggen 0 none 0 = 0 := by decide +kernel
  have hg : Box1.somGrondslagverminderendePosten ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0 := by decide +kernel
  have hb3t : Box3.belastingBox3 Box3.p2026Wettekst 0 = 0 := by decide +kernel
  rw [Inkomstenbelasting.verschuldigd, verschuldigd_eq]
  simp only [Inkomstenbelasting.inkomenAanmerkelijkBelangNaAftrek_of_zero,
    Inkomstenbelasting.belastingAanmerkelijkBelang_of_zero,
    Inkomstenbelasting.gecombineerdeInkomensheffing, Inkomstenbelasting.heffingBox1,
    Inkomstenbelasting.belastingSparenEnBeleggen,
    Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen,
    Inkomstenbelasting.voordeelSparenEnBeleggen, Inkomstenbelasting.persoonsgebondenAftrekBox1,
    Inkomstenbelasting.saldoEigenWoning, Inkomstenbelasting.belastbaarInkomenWerkEnWoning,
    Inkomstenbelasting.inkomenWerkEnWoning, Inkomstenbelasting.grondslagverminderendePosten,
    Inkomstenbelasting.aftrekbareKostenEigenWoning, Inkomstenbelasting.persoon,
    Inkomstenbelasting.verzamelinkomen, Inkomstenbelasting.jaar2026, hpga, hb3, hb3', hg, hb3t,
    add_zero, sub_zero]

/-- An employee owes his box 1 tax plus 27,65% premium up to 38.883 minus the algemene
heffingskorting, the arbeidskorting and the IACK, or nil (art. 2.10, Wfsv 10, art. 8.2 to 8.8,
2.7). -/
lemma employee_due_eq (x : Euro) (r : Bool) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, iackRecht := r }
    = max 0 (Box1.belastingWerkEnWoning Box1.tarief2026 x + pct 27.65 * min (max 0 x) 38883
        - (algemeneHeffingskorting p2026 x + arbeidskorting p2026 x
          + inkomensafhankelijkeCombinatiekorting p2026 x r)) := by
  have h := due_only_box1_income x x .nietBereikt r
  rw [voorMaximum_volledigPremieplichtig _ _ (by decide +kernel) (by decide +kernel) rfl] at h
  rw [h]
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Inkomstenbelasting.aowPositie,
    show Box1.tabel Box1.jaar2026 false = Box1.tarief2026 from rfl, Tarief.correction_2026_zero,
    MarginaleDruk.premium_eq, MarginaleDruk.premium_rate_under_aow_age, add_zero,
    standaardheffingskorting, som, kortingen, jonggehandicaptenkorting,
    jonggehandicaptenkortingGeldt, ouderenkortingGeldt, alleenstaandeOuderenkorting,
    kortingGroeneBeleggingen, Bool.false_eq_true, Bool.and_false, Bool.false_and, ite_false]
  norm_num [p2026, pct]

/-- A pensioner with income between 38.883 and 78.426 owes 3.149 plus 37,56% above 38.883, plus the
Anw and Wlz premium over 38.883, minus 357/715 of the algemene heffingskorting and the
ouderenkorting, or nil. -/
lemma pensioner_due_second_row {x : Euro} (h0 : 38883 < x) (h1 : x ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    = max 0 (3149 + pct 37.56 * (x - 38883) + pct 9.75 * 38883
        - (algemeneHeffingskorting p2026 x * (357 / 715) + ouderenkorting p2026 x)) := by
  have h := MarginaleDruk.due_pensioner x
  rw [tariff_second_row h0 h1, max_eq_right (by linarith : (0 : ℚ) ≤ x), min_eq_right h0.le] at h
  exact h

/-! ## 1. The arbeidskorting window: onderdeel a and b both accrue -/

/-- Just above an arbeidsinkomen of 11.965 there is a range of 40 cents, the "window", where
onderdeel b of the arbeidskorting already runs and onderdeel a has not reached its maximum.
Exact claim: `996 / 8,324% = 24900000/2081`, which lies between 11.965 and 11.965,41, and the
threshold of onderdeel b is 11.965 (art. 8.11 lid 2 a and b). -/
theorem arbeidskorting_window_bounds :
    p2026.akMaximumA / p2026.akPercentageA = 24900000 / 2081 ∧ p2026.akGrensB = 11965
    ∧ (11965 : ℚ) < 24900000 / 2081 ∧ (24900000 : ℚ) / 2081 < 11965.41 := by
  decide +kernel

/-- Above 11.965 the arbeidskorting is 8,324% of the whole arbeidsinkomen plus 31,009% of the part
above 11.965 up to 996 / 8,324%, and nowhere further up.
Exact claim: for `x > 11965` the formula holds iff `x ≤ 996 / 8,324%`, and above that the credit
is strictly smaller (art. 8.11 lid 2, first sentence). -/
theorem arbeidskorting_two_segments_iff {x : Euro} (h : 11965 < x) :
    (arbeidskorting p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) ↔ x ≤ 996 / pct 8.324)
    ∧ (996 / pct 8.324 < x →
      arbeidskorting p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965)) :=
  ⟨⟨fun heq => not_lt.mp fun hw => (ak_above_window_lt hw).ne heq, ak_window h⟩,
    ak_above_window_lt⟩

/-- Between 11.965 and ≈ 11.965,40 every extra euro of arbeidsinkomen adds 39,333 cents of
arbeidskorting.
Exact claim: for `11965 < x ≤ y ≤ 996 / 8,324%` the difference is `(8,324% + 31,009%) × (y − x)`
(art. 8.11 lid 2 a and b). -/
theorem arbeidskorting_slope_in_window {x y : Euro} (hx : 11965 < x) (hxy : x ≤ y)
    (hy : y ≤ 996 / pct 8.324) :
    arbeidskorting p2026 y - arbeidskorting p2026 x = (pct 8.324 + pct 31.009) * (y - x) := by
  rw [ak_window hx (le_trans hxy hy), ak_window (lt_of_lt_of_le hx hxy) hy]
  ring

/-- An employee with a wage between 11.965 and ≈ 11.965,40 owes less when he earns more: each extra
euro lowers his tax and premium after credits by 3,583 cents (8,10% + 27,65% − 8,324% − 31,009%).
Exact claim: for `11965 < x < y ≤ 996 / 8,324%` the employee owes `3,583% × (y − x)` less at `y`,
and the rate is `gecombineerdHeffingspercentage − akPercentageA − akPercentageB` (art. 2.10 lid 1,
Wfsv 10, art. 8.10, 8.11 lid 2 a and b, 8.8). The wage-tax floor of art. 8.11 lid 2, second
sentence, which is left out, can remove the fall. -/
theorem employee_due_falls_in_window {x y : Euro} (hx : 11965 < x) (hxy : x < y)
    (hy : y ≤ 996 / pct 8.324) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = -(pct 3.583) * (y - x)
    ∧ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      < Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
    ∧ gecombineerdHeffingspercentage p2026 - p2026.akPercentageA - p2026.akPercentageB
      = -(pct 3.583) := by
  have h : Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x } = -(pct 3.583) * (y - x) :=
    MarginaleDruk.employee_negative_marginal_rate_11965_to_11965_40 hx.le hxy.le
      (by norm_num [pct] at hy; linarith)
  exact ⟨h, by norm_num [pct] at h; linarith, by decide +kernel⟩

/-- Outside that window an employee owes more when he earns more: 27,426 cents per extra euro from
11.357,84 to 11.965 (35,75% − 8,324%) and 4,741 cents from ≈ 11.965,40 to 25.844,84 (35,75% −
31,009%).
Exact claim: the first rate on `[3115 / (35,75% − 8,324%) ; 11965]` (from 11.357,84, where
something is first due), the second on `[996 / 8,324% ; 11965 + 4304 / 31,009%]` (to 25.844,84)
(art. 2.10 lid 1, Wfsv 10, art. 8.10, 8.11 lid 2 a and b, 8.8). -/
theorem employee_marginal_rate_around_window :
    (∀ x y : Euro, 3115 / (pct 35.75 - pct 8.324) ≤ x → x < y → y ≤ 11965 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
        = (pct 35.75 - pct 8.324) * (y - x))
    ∧ (∀ x y : Euro, 996 / pct 8.324 ≤ x → x < y → y ≤ 11965 + 4304 / pct 31.009 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
        = (pct 35.75 - pct 31.009) * (y - x)) := by
  refine ⟨fun x y hx hxy hy => ?_, fun x y hx hxy hy => ?_⟩
  · rw [show pct 35.75 - pct 8.324 = pct 27.426 by norm_num [pct]]
    exact MarginaleDruk.employee_marginal_rate_11357_to_11965
      (by norm_num [pct] at hx; linarith) hxy.le hy
  · rw [show pct 35.75 - pct 31.009 = pct 4.741 by norm_num [pct]]
    exact MarginaleDruk.employee_marginal_rate_11965_40_to_25844_84
      (by norm_num [pct] at hx; linarith) hxy.le (by norm_num [pct] at hy; linarith)

/-! ## 2. The algemene heffingskorting reaches nil before 78.426 -/

/-- The algemene heffingskorting is nil exactly from 29.736 + 3.115 / 6,398% = 78.423,0897...,
and positive below it.
Exact claim: `algemeneHeffingskorting p2026 v = 0 ↔ 29736 + 3115 / 6,398% ≤ v`
(art. 8.10 lid 2). -/
theorem algemeneHeffingskorting_eq_zero_iff (v : Euro) :
    algemeneHeffingskorting p2026 v = 0 ↔ 29736 + 3115 / pct 6.398 ≤ v := by
  rw [show 29736 + 3115 / pct 6.398 = 250875464 / 3199 by norm_num [pct]]
  refine ⟨fun h => ?_, ahk_nil⟩
  by_contra hv
  rw [not_le] at hv
  rcases le_total v 29736 with h' | h'
  · rw [MarginaleDruk.ahk_full h'] at h; norm_num at h
  · rw [ahk_phase_out h' hv.le] at h; norm_num [pct] at h; linarith

/-- The algemene heffingskorting reaches nil at ≈ 78.423,09, 2,91 euro before 78.426, where the
Belastingdienst tables end the phase-out and the top bracket starts.
Exact claim: `29736 + 3115 / 6,398% = 35839352/457` and `78426 − 35839352/457 = 1330/457`
(art. 8.10 lid 2, art. 2.10 lid 1). -/
theorem ahk_zero_point_value :
    29736 + 3115 / pct 6.398 = 35839352 / 457
    ∧ (78426 : ℚ) - 35839352 / 457 = 1330 / 457
    ∧ (78423.08 : ℚ) < 35839352 / 457 ∧ (35839352 : ℚ) / 457 < 78423.09 := by
  decide +kernel

/-- From 45.592 to ≈ 78.423,09 an employee pays 50,468% on each extra euro: 37,56% tax, 6,398%
lost algemene heffingskorting and 6,51% lost arbeidskorting.
Exact claim: for `45592 ≤ x < y ≤ 29736 + 3115 / 6,398%` the difference is
`(37,56% + 6,398% + 6,51%) × (y − x)` (art. 2.10 lid 1, Wfsv 8 lid 3, art. 8.10, 8.11 lid 2 d,
8.8). -/
theorem employee_marginal_rate_before_ahk_zero {x y : Euro} (hx : 45592 ≤ x) (hxy : x < y)
    (hy : y ≤ 29736 + 3115 / pct 6.398) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = (pct 37.56 + pct 6.398 + pct 6.51) * (y - x) := by
  rw [show pct 37.56 + pct 6.398 + pct 6.51 = pct 50.468 by norm_num [pct]]
  exact MarginaleDruk.employee_marginal_rate_45592_to_78423_09 hx hxy.le
    (by norm_num [pct] at hy; linarith)

/-- From ≈ 78.423,09 to 78.426 an employee pays only 44,07% on each extra euro (37,56% tax plus
6,51% lost arbeidskorting): the algemene heffingskorting is gone and the top bracket has not begun.
Exact claim: for `29736 + 3115 / 6,398% ≤ x < y ≤ 78426` the difference is
`(37,56% + 6,51%) × (y − x)` (art. 2.10 lid 1, Wfsv 8 lid 3, art. 8.10, 8.11 lid 2 d, 8.8). -/
theorem employee_marginal_rate_dip {x y : Euro} (hx : 29736 + 3115 / pct 6.398 ≤ x)
    (hxy : x < y) (hy : y ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = (pct 37.56 + pct 6.51) * (y - x) := by
  rw [show pct 37.56 + pct 6.51 = pct 44.07 by norm_num [pct]]
  exact MarginaleDruk.employee_marginal_rate_78423_09_to_78426
    (by norm_num [pct] at hx; linarith) hxy.le hy

/-- Above 78.426, while some arbeidskorting is left, the employee's marginal rate is 56,01%:
49,50% tax plus 6,51% lost arbeidskorting.
Exact claim: for `78426 < x < y ≤ 45592 + 5685 / 6,51%` (132.919,19) the difference is
`(49,50% + 6,51%) × (y − x)` (art. 2.10 lid 1, Wfsv 8 lid 3, art. 8.10, 8.11 lid 2 d, 8.8). -/
theorem employee_marginal_rate_top {x y : Euro} (hx : 78426 < x) (hxy : x < y)
    (hy : y ≤ 45592 + 5685 / pct 6.51) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = (pct 49.50 + pct 6.51) * (y - x) := by
  rw [show pct 49.50 + pct 6.51 = pct 56.01 by norm_num [pct]]
  exact MarginaleDruk.employee_marginal_rate_78426_to_132919_19 hx hxy.le
    (by norm_num [pct] at hy; linarith)

/-! ## 3. IACK: only the partner with the lower arbeidsinkomen -/

/-- For a parent with a child under 12 at home, earning more than the partner instead of less costs
the whole IACK at once: one euro of extra arbeidsinkomen can cost 3.032.
Exact claim: for `6239 < a < b < a'` the IACK at `a` minus that at `a'` is
`min (11,45% × (a − 6239)) 3032`; and for a partner income `b ≥ 7492731/229 + 1/2` (32.719,85)
the IACK at `b − 1/2` is 3.032 and at `b + 1/2` nil (art. 8.14a lid 1 c and lid 2). -/
theorem iack_cliff_at_partner_income (o k : Bool) :
    (∀ a a' b : Euro, 6239 < a → a < b → b < a' →
      inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, k⟩])
        - inkomensafhankelijkeCombinatiekorting p2026 a' (iackRecht p2026 a' true [⟨b, o, k⟩])
      = min (pct 11.45 * (a - 6239)) 3032)
    ∧ (∀ b : Euro, 7492731 / 229 + 1 / 2 ≤ b →
      inkomensafhankelijkeCombinatiekorting p2026 (b - 1 / 2)
          (iackRecht p2026 (b - 1 / 2) true [⟨b, o, k⟩]) = 3032
      ∧ inkomensafhankelijkeCombinatiekorting p2026 (b + 1 / 2)
          (iackRecht p2026 (b + 1 / 2) true [⟨b, o, k⟩]) = 0) := by
  constructor
  · intro a a' b ha hab hba
    rw [(iack_lower_and_higher_parent o k).1 ha hab, (iack_lower_and_higher_parent o k).2 hba,
      sub_zero]
  · intro b hb
    have h1 : (7492731 : ℚ) / 229 > 6239 := by norm_num
    refine ⟨?_, (iack_lower_and_higher_parent o k).2 (by linarith)⟩
    rw [(iack_lower_and_higher_parent o k).1 (by linarith) (by linarith),
      min_eq_right (by norm_num [pct] at hb ⊢; linarith)]

/-- For a parent with a child under 12 at home who earns between 45.592 and 78.423, crossing the
partner's arbeidsinkomen raises what he owes by the whole 3.032 on top of the normal 50,468%
marginal rate.
Exact claim: for `45592 ≤ a < b < a' ≤ 29736 + 3115 / 6,398%`, with the IACK right from
`iackRecht`, the parent owes `3032 + (37,56% + 6,398% + 6,51%) × (a' − a)` more at `a'` (art.
8.14a lid 1 c and lid 2, art. 2.10, Wfsv 10, art. 8.10, 8.11, 8.8). -/
theorem parent_due_jumps_when_crossing_partner {a a' b : Euro} (o k : Bool) (ha : 45592 ≤ a)
    (hab : a < b) (hba : b < a') (ha' : a' ≤ 29736 + 3115 / pct 6.398) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := a', arbeidsinkomen := a',
          iackRecht := iackRecht p2026 a' true [⟨b, o, k⟩] }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := a, arbeidsinkomen := a,
          iackRecht := iackRecht p2026 a true [⟨b, o, k⟩] }
      = 3032 + (pct 37.56 + pct 6.398 + pct 6.51) * (a' - a) := by
  have hz : a' ≤ 250875464 / 3199 := by norm_num [pct] at ha'; linarith
  rw [employee_due_eq a', employee_due_eq a, (iack_lower_and_higher_parent o k).2 hba,
    (iack_lower_and_higher_parent o k).1 (by linarith) hab,
    min_eq_right (by norm_num [pct]; linarith : (3032 : ℚ) ≤ pct 11.45 * (a - 6239)),
    tariff_second_row (by linarith) (by linarith), tariff_second_row (by linarith) (by linarith),
    max_eq_right (by linarith : (0 : ℚ) ≤ a'), max_eq_right (by linarith : (0 : ℚ) ≤ a),
    min_eq_right (by linarith : (38883 : ℚ) ≤ a'), min_eq_right (by linarith : (38883 : ℚ) ≤ a),
    ahk_phase_out (by linarith) hz, ahk_phase_out (by linarith) (by linarith),
    arbeidskorting_phase_out (by linarith) (by linarith),
    arbeidskorting_phase_out (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

/-- With a child under 12 at home and a partner earning 50.000, a parent who earns 50.000,50 instead
of 49.999,50 owes 3.032,50468 more. Exact claim: the difference of `Inkomstenbelasting.verschuldigd
jaar2026` between the two wages is 3.032,50468, an instance of
`parent_due_jumps_when_crossing_partner` (art. 8.14a, 2.10, 8.10, 8.11, 8.8). -/
theorem parent_due_jump_example (o k : Bool) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 50000.5, arbeidsinkomen := 50000.5,
          iackRecht := iackRecht p2026 50000.5 true [⟨50000, o, k⟩] }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 49999.5, arbeidsinkomen := 49999.5,
          iackRecht := iackRecht p2026 49999.5 true [⟨50000, o, k⟩] }
      = 3032.50468 := by
  rw [parent_due_jumps_when_crossing_partner o k (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [pct])]
  norm_num [pct]

/-- For the couple the IACK does not jump when one partner overtakes the other: it moves to the
other partner and is always the IACK on the lower of the two arbeidsinkomens, if both have the
child in their household. If the other partner has no qualifying child, it is lost.
Exact claim: (1) the two IACKs, with exactly one partner the older, add up to the IACK on
`min a b`; (2) if B's child condition fails and `b < a`, both are nil (art. 8.14a lid 1 to 3).
Partners born on the same day (the law is silent) are not covered. -/
theorem iack_couple_total (a b : Euro) (o kA kB : Bool) :
    inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, kA⟩])
      + inkomensafhankelijkeCombinatiekorting p2026 b (iackRecht p2026 b true [⟨a, !o, kB⟩])
      = inkomensafhankelijkeCombinatiekorting p2026 (min a b) true
    ∧ (b < a → inkomensafhankelijkeCombinatiekorting p2026 a (iackRecht p2026 a true [⟨b, o, kA⟩])
      + inkomensafhankelijkeCombinatiekorting p2026 b (iackRecht p2026 b false [⟨a, !o, kB⟩])
      = 0) := by
  constructor
  · rw [iack_one_partner, iack_one_partner]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [ite_eq_left (Or.inl h), ite_eq_right (by rintro (h' | ⟨h', _⟩) <;> linarith),
        add_zero, min_eq_left h.le]
    · cases o <;> simp
    · rw [ite_eq_right (by rintro (h' | ⟨h', _⟩) <;> linarith), ite_eq_left (Or.inl h),
        zero_add, min_eq_right h.le]
  · intro hba
    have hB : iackRecht p2026 b false [⟨a, !o, kB⟩] = false := by
      simp [iackRecht]
    rw [(iack_lower_and_higher_parent o kA).2 hba, hB, zero_add]
    rfl

/-! ## 4. The cap of art. 8.8 -/

/-- Credits never make what is due negative, and nothing is due exactly when the credit covers the
levy, for any parameters, person and levy.
Exact claim: `0 ≤ verschuldigd p q heffing`, and it is nil iff
`heffing ≤ gecombineerdeHeffingskortingVoorMaximum p q` (art. 8.8, 2.7, Wfsv 9). The increase of
art. 8.9 is separate (`verhogingMinstverdienendePartner`). -/
theorem due_after_credits_nonneg (p : Parameters) (q : Persoon) (heffing : Euro) :
    0 ≤ verschuldigd p q heffing
    ∧ (verschuldigd p q heffing = 0 ↔ heffing ≤ gecombineerdeHeffingskortingVoorMaximum p q) := by
  rw [verschuldigd_eq]
  refine ⟨le_max_left _ _, ?_⟩
  rw [max_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- Income tax and premium computed separately, each with its own share of the credit and the
cross-offsets, add up to the capped total, for every person, premium liability and split of the
levy into tax and premium.
Exact claim: `verschuldigdeInkomstenbelasting + verschuldigdePremie = verschuldigd p q (B + P)`
(art. 2.7 lid 3, Wfsv 9 lid 2, art. 8.8). Rests on the model's reading that each offset stops at
nil (`verschuldigdeInkomstenbelasting`). -/
theorem split_over_tax_and_premium_irrelevant (p : Parameters) (q : Persoon) (B P : Euro) :
    verschuldigdeInkomstenbelasting B (heffingskortingInkomstenbelasting p (kortingen p q)) P
        (heffingskortingVolksverzekeringen p (kortingen p q) q.premieplicht)
      + verschuldigdePremie P (heffingskortingVolksverzekeringen p (kortingen p q) q.premieplicht)
        B (heffingskortingInkomstenbelasting p (kortingen p q))
    = verschuldigd p q (B + P) := by
  rw [verschuldigd_som, verschuldigd_eq]
  rfl

/-- For someone liable for all three premiums all year, income tax plus premium due is the levy
minus the plain sum of the seven credits, or nil: the split over tax and premium is irrelevant.
Exact claim: with `q.premieplicht = ⟨1, 1, 1⟩`, tax plus premium due is
`max 0 (B + P − standaardheffingskorting p2026 q)` (art. 8.2 to 8.8, 2.7, Wfsv 9 and 12). -/
theorem total_due_full_premium_liability (q : Persoon) (hq : q.premieplicht = ⟨1, 1, 1⟩)
    (B P : Euro) :
    verschuldigdeInkomstenbelasting B (heffingskortingInkomstenbelasting p2026 (kortingen p2026 q))
        P (heffingskortingVolksverzekeringen p2026 (kortingen p2026 q) q.premieplicht)
      + verschuldigdePremie P
        (heffingskortingVolksverzekeringen p2026 (kortingen p2026 q) q.premieplicht) B
        (heffingskortingInkomstenbelasting p2026 (kortingen p2026 q))
    = max 0 (B + P - standaardheffingskorting p2026 q) := by
  rw [split_over_tax_and_premium_irrelevant, verschuldigd_eq,
    voorMaximum_volledigPremieplichtig _ _ (by decide +kernel) (by decide +kernel) hq]

/-- In the whole 2026 assessment, what is due is never negative and never more than the levy: the
credits only lower it, and at most to nil.
Exact claim: `0 ≤ verschuldigd jaar2026 a ≤ max 0 (gecombineerdeInkomensheffing jaar2026 a)` for
every return `a` (art. 8.8, 2.7, Wfsv 9 and 12). The payout of art. 8.9 is left out of the
assessment. -/
theorem assessment_due_between_nil_and_levy (a : Inkomstenbelasting.Aangifte) :
    0 ≤ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 a
    ∧ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 a
      ≤ max 0 (Inkomstenbelasting.gecombineerdeInkomensheffing Inkomstenbelasting.jaar2026 a) := by
  have hf : 0 ≤ premieplichtAowFractie a.aow := by
    cases a.aow <;> simp only [premieplichtAowFractie] <;> positivity
  have hC : 0 ≤ gecombineerdeHeffingskortingVoorMaximum p2026
      (Inkomstenbelasting.persoon Inkomstenbelasting.jaar2026 a) :=
    credit_nonneg_2026 _ hf (by norm_num [Inkomstenbelasting.persoon, premieplichtIngezetene])
      (by norm_num [Inkomstenbelasting.persoon, premieplichtIngezetene])
      (by norm_num [Inkomstenbelasting.persoon])
  have hp : Inkomstenbelasting.jaar2026.kortingen = p2026 := rfl
  rw [Inkomstenbelasting.verschuldigd, verschuldigd_eq, hp]
  exact ⟨le_max_left _ _, max_le_max le_rfl (by linarith)⟩

/-! ## 5. Ouderenkorting: the AOW-age marginal rate -/

/-- The ouderenkorting is nil exactly from a verzamelinkomen of 59.782.
Exact claim: `ouderenkorting p2026 v = 0 ↔ 59782 ≤ v` (art. 8.17 lid 2). -/
theorem ouderenkorting_eq_zero_iff (v : Euro) : ouderenkorting p2026 v = 0 ↔ 59782 ≤ v := by
  refine ⟨fun h => ?_, ouderenkorting_nil⟩
  by_contra hv
  rw [not_le] at hv
  rcases le_total v 46002 with h' | h'
  · rw [ouk_full h'] at h; norm_num at h
  · rw [ouderenkorting_phase_out h' hv.le] at h; norm_num [pct] at h; linarith

/-- Where the ouderenkorting phases out (46.002 to 59.782), a pensioner pays 55,7545% on each extra
euro: 37,56% tax, 15% lost ouderenkorting and 3,1945% lost algemene heffingskorting.
Exact claim: for `46002 ≤ x < y ≤ 59782` the difference is
`(37,56% + 15% + 6,398% × 17,85/35,75) × (y − x)`, and that rate is `19932243/35750000` (art.
2.10 lid 1, Wfsv 10 lid 2, art. 8.7, 8.10, 8.17, 8.8, Wfsv 12 lid 1 a). -/
theorem pensioner_marginal_rate_in_overlap {x y : Euro} (hx : 46002 ≤ x) (hxy : x < y)
    (hy : y ≤ 59782) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = (pct 37.56 + pct 15 + pct 6.398 * ((gecombineerdHeffingspercentage p2026 - p2026.premieAow)
          / gecombineerdHeffingspercentage p2026)) * (y - x)
    ∧ pct 37.56 + pct 15 + pct 6.398 * ((gecombineerdHeffingspercentage p2026 - p2026.premieAow)
          / gecombineerdHeffingspercentage p2026) = 19932243 / 35750000 := by
  rw [aow_factor_eq]
  exact ⟨MarginaleDruk.pensioner_marginal_rate_46002_to_59782 hx hxy.le hy, by norm_num [pct]⟩

/-- On either side of the ouderenkorting phase-out the pensioner's marginal rate is 15 points
lower: 40,7545% (37,56% tax and 3,1945% lost algemene heffingskorting).
Exact claim: for `38883 < x < y ≤ 46002` and for `59782 ≤ x < y ≤ 29736 + 3115 / 6,398%` the
difference is `(37,56% + 6,398% × 357/715) × (y − x)`, and that rate is `14569743/35750000`
(art. 2.10 lid 1, Wfsv 10 lid 2, art. 8.10, 8.17, 8.8, Wfsv 12 lid 1 a). -/
theorem pensioner_marginal_rate_outside_overlap :
    (∀ x y : Euro, 38883 < x → x < y → y ≤ 46002 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        = (pct 37.56 + pct 6.398 * (357 / 715)) * (y - x))
    ∧ (∀ x y : Euro, 59782 ≤ x → x < y → y ≤ 29736 + 3115 / pct 6.398 →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := y, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
        = (pct 37.56 + pct 6.398 * (357 / 715)) * (y - x))
    ∧ pct 37.56 + pct 6.398 * (357 / 715) = 14569743 / 35750000 := by
  refine ⟨fun x y hx hxy hy => ?_, fun x y hx hxy hy => ?_, by norm_num [pct]⟩
  · rw [pensioner_due_second_row (by linarith) (by linarith),
      pensioner_due_second_row hx (by linarith),
      ahk_phase_out (by linarith) (by linarith), ahk_phase_out (by linarith) (by linarith),
      ouk_full hy, ouk_full (by linarith)]
    rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
    ring
  · have hz : y ≤ 250875464 / 3199 := by norm_num [pct] at hy; linarith
    rw [pensioner_due_second_row (by linarith) (by linarith),
      pensioner_due_second_row (by linarith) (by linarith),
      ahk_phase_out (by linarith) hz, ahk_phase_out (by linarith) (by linarith),
      ouderenkorting_nil (by linarith), ouderenkorting_nil hx]
    rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
    ring

end NlTax.Theorems.Heffingskortingen
