import NlTax.Inkomstenbelasting

/-!
# Theorems: tax credits (heffingskortingen), 2026

What is in it: facts about `NlTax.Heffingskortingen` with `p2026`, and about the whole 2026
assessment `NlTax.Inkomstenbelasting.verschuldigd jaar2026`, mostly for two returns:
* "an employee with wage `x`": `{ overigInkomenWerkEnWoning := x, arbeidsinkomen := x }`, born in
  1946 or later, below the AOW age all year, no own home, deductions, box 2 or box 3, and no IACK
  unless stated;
* "a pensioner with income `x`": `{ overigInkomenWerkEnWoning := x, arbeidsinkomen := 0,
  aow := .bereiktVoorHetJaar }`, AOW age reached before 2026, born in 1946 or later, no work.

Results:
1. Arbeidskorting window: on (11.965 ; 11.965,4012] onderdeel a and b both accrue, and an
   employee's tax and premium after credits fall by 3,583% per extra euro.
2. Algemene heffingskorting: nil from 78.423,0897..., 2,91 euro before the top bracket starts at
   78.426. The employee's marginal rate is 50,468% from 45.592 to 78.423,09, 44,07% from there to
   78.426, and 56,01% from 78.426 to 132.919,19.
3. IACK: crossing the partner's arbeidsinkomen costs the whole credit (up to 3.032 for one euro);
   for the couple it moves to the other partner without a jump.
4. Cap (art. 8.8, 2.7, Wfsv 9): what is due lies between nil and the levy, and the split of the
   credit over tax and premium changes nothing.
5. Ouderenkorting: nil from 59.782. A pensioner's marginal rate is 55,7545% on [46.002 ; 59.782],
   and 40,7545% on (38.883 ; 46.002] and on [59.782 ; 78.423,09].
6. Art. 8.9 under toetsniveau reading (i): it can lift a pensioner above his own uncapped credit.

Left out: the second sentence of art. 8.11 lid 2, «Ingeval het arbeidsinkomen niet meer bedraagt
dan € 45.592, bedraagt de arbeidskorting ten minste de volgens artikel 22a van de Wet op de
loonbelasting 1964 toegekende arbeidskorting ...». So the employee results up to 45.592 describe
someone whose payroll granted no more than the first-sentence amount (no loonheffingskorting
applied, or income from overige werkzaamheden). Otherwise sections 1 and 2 can differ.

Open legal questions: the toetsniveau of art. 8.9 at AOW age (section 6) and whether the offsets of
art. 2.7 lid 3 and Wfsv art. 9 lid 2 stop at nil (section 4); see the module header.

Findings:
* Art. 8.9 reading (i) pays an AOW-age taxpayer more than his own uncapped credit, and his net
  result jumps by 17,90/35,75 of his algemene heffingskorting when his levy crosses his credit
  (section 6). With a verzamelinkomen of 59.782 or more that is at most 1.192,65692 × 358/715 =
  597,16, at 59.782 exactly (computed outside Lean, not a theorem). Reading (ii) has neither
  effect. It is reachable in the assembled model: losses carried forward lower the levy but not
  the verzamelinkomen.
* Under the first sentence of art. 8.11 lid 2 alone, tax and premium after credits fall as the
  arbeidsinkomen rises on a 40-cent window above 11.965 (section 1): at most 1,4 cents in total,
  but a negative marginal rate. The wage-tax floor of the second sentence can remove it.

Every number here was also recomputed outside Lean
(`(working notes, not published)`).
-/

namespace NlTax.Theorems.Heffingskortingen

open NlTax NlTax.Heffingskortingen

/-! ## Helpers

Closed forms of the rate table, the premiums and each credit on a range, and the reduction of the
whole assessment to "levy minus credit" for the employee and the pensioner. -/

/-! ### The statute's phrases and the box 1 table -/

/-- Above the threshold, «voor zover meer dan» is a plain difference. -/
lemma voorZoverMeerDan_of_le {x g : Euro} (h : g ≤ x) : voorZoverMeerDan x g = x - g :=
  max_eq_right (by linarith)

/-- Below the threshold nothing is above it. -/
lemma voorZoverMeerDan_of_ge {x g : Euro} (h : x ≤ g) : voorZoverMeerDan x g = 0 :=
  max_eq_left (by linarith)

/-- A reduction that does not reach nil is a plain subtraction. -/
lemma verminderdTotNihil_of_le {x a : Euro} (h : a ≤ x) : verminderdTotNihil x a = x - a :=
  max_eq_right (by linarith)

/-- With nothing deducted, the correction of art. 2.10 lid 2 is nil. -/
lemma tariefsaanpassing_nothing_deducted (x : Euro) :
    Box1.tariefsaanpassing Box1.tarief2026 x 0 = 0 := by
  unfold Box1.tariefsaanpassing voorZoverMeerDan
  rw [mul_zero]
  exact min_eq_right (mul_nonneg (by norm_num [Box1.tarief2026, pct]) (le_max_left _ _))

/-- Someone born in 1946 or later is taxed under the table of art. 2.10, not 2.10a. -/
lemma tabel_born_1946_or_later : Box1.tabel Box1.jaar2026 false = Box1.tarief2026 := rfl

/-- First bracket: 8,10% of the income (art. 2.10 lid 1). -/
lemma tax_first_bracket {x : Euro} (h0 : 0 < x) (h1 : x ≤ 38883) :
    Box1.belastingWerkEnWoning Box1.tarief2026 x = pct 8.10 * x := by
  have hx : ¬ x ≤ 0 := by linarith
  simp only [Box1.belastingWerkEnWoning, Box1.tarief2026, hx, h1, ↓reduceIte]

/-- Second bracket: 3.149 plus 37,56% above 38.883 (art. 2.10 lid 1, kolom III as printed). -/
lemma tax_second_bracket {x : Euro} (h1 : 38883 < x) (h2 : x ≤ 78426) :
    Box1.belastingWerkEnWoning Box1.tarief2026 x = 3149 + pct 37.56 * (x - 38883) := by
  have hx : ¬ x ≤ 0 := by linarith
  have hx' : ¬ x ≤ 38883 := by linarith
  simp only [Box1.belastingWerkEnWoning, Box1.tarief2026, hx, hx', h2, ↓reduceIte]

/-- Third bracket: 18.001 plus 49,50% above 78.426 (art. 2.10 lid 1, kolom III as printed). -/
lemma tax_third_bracket {x : Euro} (h1 : 78426 < x) :
    Box1.belastingWerkEnWoning Box1.tarief2026 x = 18001 + pct 49.50 * (x - 78426) := by
  have hx : ¬ x ≤ 0 := by linarith
  have hx' : ¬ x ≤ 38883 := by linarith
  have hx'' : ¬ x ≤ 78426 := by linarith
  simp only [Box1.belastingWerkEnWoning, Box1.tarief2026, hx, hx', hx'', ↓reduceIte]

/-- Below the AOW age the premium is 27,65% of the income up to 38.883 (Wfsv 8 lid 3, 10, 11). -/
lemma premium_below_aow_age {x : Euro} (h0 : 0 ≤ x) :
    Box1.premieVolksverzekeringen Box1.jaar2026 .onder false x = pct 27.65 * min x 38883 := by
  simp only [Box1.premieVolksverzekeringen, Box1.premiepercentage, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.jaar2026, Box1.premies2026, Box1.tarief2026, max_eq_right h0]
  norm_num [pct]

/-- At AOW age the premium is 9,75% (Anw and Wlz) of the income up to 38.883 (Wfsv 10 lid 2). -/
lemma premium_at_aow_age {x : Euro} (h0 : 0 ≤ x) :
    Box1.premieVolksverzekeringen Box1.jaar2026 .erboven false x = pct 9.75 * min x 38883 := by
  simp only [Box1.premieVolksverzekeringen, Box1.premiepercentage, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.jaar2026, Box1.premies2026, Box1.tarief2026, max_eq_right h0]
  norm_num [pct]

/-! ### Each credit on a range -/

/-- Up to 29.736 the algemene heffingskorting is the full 3.115 (art. 8.10 lid 2). -/
lemma ahk_full {v : Euro} (h : v ≤ 29736) : algemeneHeffingskorting p2026 v = 3115 := by
  unfold algemeneHeffingskorting
  rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h), mul_zero,
    verminderdTotNihil_of_le (by norm_num [p2026])]
  norm_num [p2026]

/-- From 29.736 to its zero point: 3.115 minus 6,398% above 29.736 (art. 8.10 lid 2). -/
lemma ahk_phaseout {v : Euro} (h1 : 29736 ≤ v) (h2 : v ≤ 29736 + 3115 / pct 6.398) :
    algemeneHeffingskorting p2026 v = 3115 - pct 6.398 * (v - 29736) := by
  unfold algemeneHeffingskorting
  rw [voorZoverMeerDan_of_le (by simpa [p2026] using h1),
    verminderdTotNihil_of_le (by norm_num [p2026, pct] at h2 ⊢; linarith)]
  rfl

/-- Up to 46.002 the ouderenkorting is the full 2.067 (art. 8.17 lid 2). -/
lemma ouk_full {v : Euro} (h : v ≤ 46002) : ouderenkorting p2026 v = 2067 := by
  unfold ouderenkorting
  rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h), mul_zero,
    verminderdTotNihil_of_le (by norm_num [p2026])]
  norm_num [p2026]

/-- From 46.002 to 59.782: 2.067 minus 15% above 46.002 (art. 8.17 lid 2). -/
lemma ouk_phaseout {v : Euro} (h1 : 46002 ≤ v) (h2 : v ≤ 59782) :
    ouderenkorting p2026 v = 2067 - pct 15 * (v - 46002) := by
  unfold ouderenkorting
  rw [voorZoverMeerDan_of_le (by simpa [p2026] using h1),
    verminderdTotNihil_of_le (by norm_num [p2026, pct]; linarith)]
  rfl

/-- Up to 11.965 the arbeidskorting is 8,324% of the arbeidsinkomen (art. 8.11 lid 2 a). -/
lemma ak_below_window {x : Euro} (h0 : 0 ≤ x) (h1 : x ≤ 11965) :
    arbeidskorting p2026 x = pct 8.324 * x := by
  have hA : arbeidskortingA p2026 x = pct 8.324 * x := by
    unfold arbeidskortingA
    rw [min_eq_left (by norm_num [p2026, pct]; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = pct 8.324 * x := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct]; linarith)]
  have hABC : arbeidskortingABC p2026 x = pct 8.324 * x := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct]; linarith)]
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero,
    verminderdTotNihil_of_le (by norm_num [pct]; linarith), sub_zero]

/-- In the window above 11.965: onderdeel a (8,324% of the whole arbeidsinkomen, below its maximum
996) plus onderdeel b (31,009% above 11.965) (art. 8.11 lid 2 a and b). -/
lemma ak_window {x : Euro} (h1 : 11965 < x) (h2 : x ≤ 996 / pct 8.324) :
    arbeidskorting p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) := by
  have hw : 996 / pct 8.324 < 11966 := by norm_num [pct]
  have hA : arbeidskortingA p2026 x = pct 8.324 * x := by
    unfold arbeidskortingA
    rw [min_eq_left (by norm_num [p2026, pct] at h2 ⊢; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_left (by norm_num [p2026, pct]; linarith)]
    rfl
  have hABC : arbeidskortingABC p2026 x = pct 8.324 * x + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct]; linarith)]
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero,
    verminderdTotNihil_of_le (by norm_num [pct]; linarith), sub_zero]

/-- After the window, until onderdeel b reaches 5.300 at 25.844,84: 996 plus 31,009% above 11.965
(art. 8.11 lid 2 a and b). -/
lemma ak_after_window {x : Euro} (h1 : 996 / pct 8.324 ≤ x)
    (h2 : x ≤ 11965 + 4304 / pct 31.009) :
    arbeidskorting p2026 x = 996 + pct 31.009 * (x - 11965) := by
  have hw : (11965 : ℚ) < 996 / pct 8.324 := by norm_num [pct]
  have hc : 11965 + 4304 / pct 31.009 < 25845 := by norm_num [pct]
  have hA : arbeidskortingA p2026 x = 996 := by
    unfold arbeidskortingA
    rw [min_eq_right (by norm_num [p2026, pct] at h1 ⊢; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = 996 + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_left (by norm_num [p2026, pct] at h2 ⊢; linarith)]
    rfl
  have hABC : arbeidskortingABC p2026 x = 996 + pct 31.009 * (x - 11965) := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero, add_zero,
      min_eq_left (by norm_num [p2026, pct] at h2 ⊢; linarith)]
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_ge (by simp only [p2026]; linarith), mul_zero,
    verminderdTotNihil_of_le (by norm_num [pct]; linarith), sub_zero]

/-- From 45.592 to its zero point: 5.685 minus 6,51% above 45.592 (art. 8.11 lid 2 c and d). -/
lemma ak_phaseout {x : Euro} (h1 : 45592 ≤ x) (h2 : x ≤ 45592 + 5685 / pct 6.51) :
    arbeidskorting p2026 x = 5685 - pct 6.51 * (x - 45592) := by
  have hA : arbeidskortingA p2026 x = 996 := by
    unfold arbeidskortingA
    rw [min_eq_right (by norm_num [p2026, pct]; linarith)]
    rfl
  have hAB : arbeidskortingAB p2026 x = 5300 := by
    unfold arbeidskortingAB
    rw [hA, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_right (by norm_num [p2026, pct]; linarith)]
    rfl
  have hABC : arbeidskortingABC p2026 x = 5685 := by
    unfold arbeidskortingABC
    rw [hAB, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
      min_eq_right (by norm_num [p2026, pct]; linarith)]
    rfl
  unfold arbeidskorting
  rw [hABC, voorZoverMeerDan_of_le (by simp only [p2026]; linarith),
    verminderdTotNihil_of_le (by norm_num [p2026, pct] at h2 ⊢; linarith)]
  rfl

/-- Above the window the two-segment formula overstates the arbeidskorting. -/
lemma ak_above_window_lt {x : Euro} (h : 11965 < x) (hw : 996 / pct 8.324 < x) :
    arbeidskorting p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965) := by
  have hw' : 24900000 / 2081 < x := by norm_num [pct] at hw; exact hw
  have hA : arbeidskortingA p2026 x ≤ 996 := min_le_right _ _
  have hAB : arbeidskortingAB p2026 x
      ≤ arbeidskortingA p2026 x + pct 31.009 * voorZoverMeerDan x 11965 := min_le_left _ _
  have hABC1 : arbeidskortingABC p2026 x
      ≤ arbeidskortingAB p2026 x + pct 1.950 * voorZoverMeerDan x 25845 := min_le_left _ _
  have hABC2 : arbeidskortingABC p2026 x ≤ 5685 := min_le_right _ _
  have hD : 0 ≤ pct 6.51 * voorZoverMeerDan x 45592 :=
    mul_nonneg (by norm_num [pct]) (le_max_left _ _)
  have hAK : arbeidskorting p2026 x ≤ max 0 (arbeidskortingABC p2026 x) :=
    max_le_max le_rfl (by simp only [p2026]; linarith)
  have hpos : 0 < pct 8.324 * x + pct 31.009 * (x - 11965) := by norm_num [pct]; linarith
  have hlt : arbeidskortingABC p2026 x < pct 8.324 * x + pct 31.009 * (x - 11965) := by
    rcases le_total x 25845 with hx | hx
    · rw [voorZoverMeerDan_of_ge hx] at hABC1
      rw [voorZoverMeerDan_of_le h.le] at hAB
      norm_num [pct] at hABC1 hAB hA ⊢
      linarith
    · norm_num [pct] at hABC2 ⊢
      linarith
  exact lt_of_le_of_lt hAK (max_lt hpos hlt)

/-- Without the right to it the IACK is nil (art. 8.14a lid 1). -/
lemma iack_without_right (x : Euro) : inkomensafhankelijkeCombinatiekorting p2026 x false = 0 :=
  rfl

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
    rw [voorZoverMeerDan_of_ge (by simpa [p2026] using ha), mul_zero]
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
    rw [voorZoverMeerDan_of_le (by simp only [p2026]; linarith)]
    rfl
  · intro hba
    rw [iack_one_partner, ite_eq_right (by rintro (h | ⟨h, _⟩) <;> linarith)]

/-- Without AOW premium, 17,85/35,75 = 357/715 of the credits with an AOW part is left (art. 8.3
to 8.6 with Wfsv 12 lid 1 a). -/
lemma aow_factor_eq : (gecombineerdHeffingspercentage p2026 - p2026.premieAow)
    / gecombineerdHeffingspercentage p2026 = 357 / 715 := by
  decide +kernel

/-- Toetsniveau reading (ii) for a pensioner: the algemene heffingskorting times 357/715. -/
lemma toetsniveauZonderAowDeel_pensioner (v : Euro) :
    toetsniveauZonderAowDeel p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    = algemeneHeffingskorting p2026 v * (357 / 715) := by
  simp only [toetsniveauZonderAowDeel, heffingskortingInkomstenbelasting,
    heffingskortingVolksverzekeringen, heffingskortingAow, heffingskortingAnw,
    heffingskortingWlz, deelMetAowDeel, deelZonderAowDeel, premieplichtIngezetene,
    premieplichtAowFractie]
  generalize algemeneHeffingskorting p2026 v = A
  simp only [gecombineerdHeffingspercentage, p2026, pct]
  norm_num
  ring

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

/-- An employee owes his box 1 tax plus premium minus the algemene heffingskorting, the
arbeidskorting and the IACK, or nil (art. 2.10, Wfsv 10, art. 8.2 to 8.8, 2.7). -/
lemma employee_due_eq (x : Euro) (r : Bool) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, iackRecht := r }
    = max 0 (Box1.belastingWerkEnWoning Box1.tarief2026 x
        + Box1.premieVolksverzekeringen Box1.jaar2026 .onder false x
        - (algemeneHeffingskorting p2026 x + arbeidskorting p2026 x
          + inkomensafhankelijkeCombinatiekorting p2026 x r)) := by
  have h := due_only_box1_income x x .nietBereikt r
  rw [voorMaximum_volledigPremieplichtig _ _ (by decide +kernel) (by decide +kernel) rfl] at h
  rw [h]
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Inkomstenbelasting.aowPositie,
    tabel_born_1946_or_later, tariefsaanpassing_nothing_deducted, add_zero,
    standaardheffingskorting, som, kortingen, jonggehandicaptenkorting,
    jonggehandicaptenkortingGeldt, ouderenkortingGeldt, alleenstaandeOuderenkorting,
    kortingGroeneBeleggingen, Bool.false_eq_true, Bool.and_false, Bool.false_and, ite_false]
  norm_num [p2026, pct]

/-- A pensioner's credit is the algemene heffingskorting without its AOW part plus the full
ouderenkorting (art. 8.3 to 8.7, Wfsv 12 lid 1 a). -/
lemma pensioner_credit_eq (v : Euro) :
    gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    = algemeneHeffingskorting p2026 v
        * ((gecombineerdHeffingspercentage p2026 - p2026.premieAow)
          / gecombineerdHeffingspercentage p2026)
      + ouderenkorting p2026 v := by
  have hak : arbeidskorting p2026 0 = 0 := by decide +kernel
  simp only [gecombineerdeHeffingskortingVoorMaximum, heffingskortingInkomstenbelasting,
    heffingskortingVolksverzekeringen, heffingskortingAow, heffingskortingAnw,
    heffingskortingWlz, deelMetAowDeel, deelZonderAowDeel, kortingen, hak,
    inkomensafhankelijkeCombinatiekorting, jonggehandicaptenkorting,
    jonggehandicaptenkortingGeldt, ouderenkortingGeldt, alleenstaandeOuderenkorting,
    kortingGroeneBeleggingen, premieplichtIngezetene, premieplichtAowFractie]
  generalize algemeneHeffingskorting p2026 v = A
  generalize ouderenkorting p2026 v = O
  simp only [gecombineerdHeffingspercentage, p2026, pct]
  norm_num
  ring

/-- A pensioner owes his box 1 tax plus the Anw and Wlz premium minus 357/715 of the algemene
heffingskorting and the ouderenkorting, or nil. -/
lemma pensioner_due_eq (x : Euro) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    = max 0 (Box1.belastingWerkEnWoning Box1.tarief2026 x
        + Box1.premieVolksverzekeringen Box1.jaar2026 .erboven false x
        - (algemeneHeffingskorting p2026 x * (357 / 715) + ouderenkorting p2026 x)) := by
  have h := due_only_box1_income x 0 .bereiktVoorHetJaar false
  rw [h, pensioner_credit_eq, aow_factor_eq]
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Inkomstenbelasting.aowPositie,
    tabel_born_1946_or_later, tariefsaanpassing_nothing_deducted, add_zero]

/-- In the arbeidskorting window an employee owes 31,009% × 11.965 − 3.115 − 3,583% of the wage
(between 166,50 and 166,53). -/
lemma employee_due_in_window {x : Euro} (h1 : 11965 < x) (h2 : x ≤ 996 / pct 8.324) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
    = pct 31.009 * 11965 - 3115 - pct 3.583 * x := by
  have hw : 996 / pct 8.324 < 11966 := by norm_num [pct]
  rw [employee_due_eq x false, tax_first_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), min_eq_left (by linarith), ahk_full (by linarith),
    ak_window h1 h2, iack_without_right]
  rw [max_eq_right (by norm_num [pct]; linarith)]
  norm_num [pct]
  ring

/-! ## 1. The arbeidskorting window: onderdeel a and b both accrue -/

/-- The window where onderdeel a has not reached its maximum but onderdeel b already runs is 40
cents wide.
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
  ⟨⟨fun heq => not_lt.mp fun hw => (ak_above_window_lt h hw).ne heq, ak_window h⟩,
    ak_above_window_lt h⟩

/-- In the window every extra euro of arbeidsinkomen adds 39,333 cents of arbeidskorting.
Exact claim: for `11965 < x ≤ y ≤ 996 / 8,324%` the difference is `(8,324% + 31,009%) × (y − x)`
(art. 8.11 lid 2 a and b). -/
theorem arbeidskorting_slope_in_window {x y : Euro} (hx : 11965 < x) (hxy : x ≤ y)
    (hy : y ≤ 996 / pct 8.324) :
    arbeidskorting p2026 y - arbeidskorting p2026 x = (pct 8.324 + pct 31.009) * (y - x) := by
  rw [ak_window hx (le_trans hxy hy), ak_window (lt_of_lt_of_le hx hxy) hy]
  ring

/-- In the window a higher wage means LESS tax and premium after credits: each extra euro lowers
what the employee owes by 3,583 cents (8,10% + 27,65% − 8,324% − 31,009%).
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
  rw [employee_due_in_window (lt_trans hx hxy) hy, employee_due_in_window hx (le_trans hxy.le hy)]
  refine ⟨by ring, by norm_num [pct]; linarith, by decide +kernel⟩

/-- On both sides of the window the employee's net levy rises again: by 27,426 cents per euro
just below it (35,75% − 8,324%) and 4,741 cents just above it (35,75% − 31,009%).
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
  have hl : (11357 : ℚ) < 3115 / (pct 35.75 - pct 8.324) := by norm_num [pct]
  have hw : (11965 : ℚ) < 996 / pct 8.324 := by norm_num [pct]
  have hc : 11965 + 4304 / pct 31.009 < 25845 := by norm_num [pct]
  constructor
  · intro x y hx hxy hy
    rw [employee_due_eq y false, employee_due_eq x false,
      tax_first_bracket (by linarith) (by linarith), tax_first_bracket (by linarith) (by linarith),
      premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith),
      ahk_full (by linarith), ahk_full (by linarith),
      ak_below_window (by linarith) hy, ak_below_window (by linarith) (by linarith),
      iack_without_right, iack_without_right]
    have hx' : 3115 ≤ (pct 35.75 - pct 8.324) * x := by
      rw [div_le_iff₀ (by norm_num [pct])] at hx
      linarith
    rw [max_eq_right (by norm_num [pct] at hx' ⊢; linarith),
      max_eq_right (by norm_num [pct] at hx' ⊢; linarith)]
    norm_num [pct]
    ring
  · intro x y hx hxy hy
    rw [employee_due_eq y false, employee_due_eq x false,
      tax_first_bracket (by linarith) (by linarith), tax_first_bracket (by linarith) (by linarith),
      premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith),
      ahk_full (by linarith), ahk_full (by linarith),
      ak_after_window (by linarith) hy, ak_after_window hx (by linarith),
      iack_without_right, iack_without_right]
    rw [max_eq_right (by norm_num [pct] at hx ⊢; linarith),
      max_eq_right (by norm_num [pct] at hx ⊢; linarith)]
    norm_num [pct]
    ring

/-! ## 2. The algemene heffingskorting reaches nil before 78.426 -/

/-- The algemene heffingskorting is nil exactly from 29.736 + 3.115 / 6,398% = 78.423,0897...,
and positive below it.
Exact claim: `algemeneHeffingskorting p2026 v = 0 ↔ 29736 + 3115 / 6,398% ≤ v`
(art. 8.10 lid 2). -/
theorem algemeneHeffingskorting_eq_zero_iff (v : Euro) :
    algemeneHeffingskorting p2026 v = 0 ↔ 29736 + 3115 / pct 6.398 ≤ v := by
  unfold algemeneHeffingskorting verminderdTotNihil
  rw [max_eq_left_iff]
  rcases le_total v 29736 with h | h
  · rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    linarith
  · rw [voorZoverMeerDan_of_le (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    constructor <;> intro <;> linarith

/-- The zero point lies 2,91 euro before 78.426, where the Belastingdienst tables end the phase-out
and the top bracket starts.
Exact claim: `29736 + 3115 / 6,398% = 35839352/457` and `78426 − 35839352/457 = 1330/457`
(art. 8.10 lid 2, art. 2.10 lid 1). -/
theorem ahk_zero_point_value :
    29736 + 3115 / pct 6.398 = 35839352 / 457
    ∧ (78426 : ℚ) - 35839352 / 457 = 1330 / 457
    ∧ (78423.08 : ℚ) < 35839352 / 457 ∧ (35839352 : ℚ) / 457 < 78423.09 := by
  decide +kernel

/-- From 45.592 to the zero point an employee pays 50,468% on each extra euro: 37,56% tax, 6,398%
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
  have hz : 29736 + 3115 / pct 6.398 < 78424 := by norm_num [pct]
  have hk : (78424 : ℚ) < 45592 + 5685 / pct 6.51 := by norm_num [pct]
  rw [employee_due_eq y false, employee_due_eq x false,
    tax_second_bracket (by linarith) (by linarith), tax_second_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    ahk_phaseout (by linarith) hy, ahk_phaseout (by linarith) (by linarith),
    ak_phaseout (by linarith) (by linarith), ak_phaseout (by linarith) (by linarith),
    iack_without_right, iack_without_right]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

/-- From the zero point to 78.426 the employee's marginal rate DIPS to 44,07% (37,56% tax plus
6,51% lost arbeidskorting): the phase-out has ended and the top bracket has not begun.
Exact claim: for `29736 + 3115 / 6,398% ≤ x < y ≤ 78426` the difference is
`(37,56% + 6,51%) × (y − x)` (art. 2.10 lid 1, Wfsv 8 lid 3, art. 8.10, 8.11 lid 2 d, 8.8). -/
theorem employee_marginal_rate_dip {x y : Euro} (hx : 29736 + 3115 / pct 6.398 ≤ x)
    (hxy : x < y) (hy : y ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := y, arbeidsinkomen := y }
      - Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x }
      = (pct 37.56 + pct 6.51) * (y - x) := by
  have hz : (78423 : ℚ) < 29736 + 3115 / pct 6.398 := by norm_num [pct]
  have hk : (78426 : ℚ) < 45592 + 5685 / pct 6.51 := by norm_num [pct]
  rw [employee_due_eq y false, employee_due_eq x false,
    tax_second_bracket (by linarith) hy, tax_second_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    (algemeneHeffingskorting_eq_zero_iff y).2 (by linarith),
    (algemeneHeffingskorting_eq_zero_iff x).2 hx,
    ak_phaseout (by linarith) (by linarith), ak_phaseout (by linarith) (by linarith),
    iack_without_right, iack_without_right]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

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
  have hz : 29736 + 3115 / pct 6.398 < 78426 := by norm_num [pct]
  rw [employee_due_eq y false, employee_due_eq x false,
    tax_third_bracket (by linarith), tax_third_bracket hx,
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    (algemeneHeffingskorting_eq_zero_iff y).2 (by linarith),
    (algemeneHeffingskorting_eq_zero_iff x).2 (by linarith),
    ak_phaseout (by linarith) hy, ak_phaseout (by linarith) (by linarith),
    iack_without_right, iack_without_right]
  rw [max_eq_right (by norm_num [pct] at hy ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
  ring

/-! ## 3. IACK: only the partner with the lower arbeidsinkomen -/

/-- Earning more than the partner instead of less costs the whole IACK at once: one euro of extra
arbeidsinkomen can cost 3.032.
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

/-- For a parent earning between 45.592 and 78.423, crossing the partner's arbeidsinkomen raises
what he owes by the whole 3.032 on top of the normal 50,468% marginal rate.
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
  have hz : 29736 + 3115 / pct 6.398 < 78424 := by norm_num [pct]
  have hk : (78424 : ℚ) < 45592 + 5685 / pct 6.51 := by norm_num [pct]
  rw [employee_due_eq a', employee_due_eq a, (iack_lower_and_higher_parent o k).2 hba,
    (iack_lower_and_higher_parent o k).1 (by linarith) hab,
    min_eq_right (by norm_num [pct]; linarith),
    tax_second_bracket (by linarith) (by linarith), tax_second_bracket (by linarith) (by linarith),
    premium_below_aow_age (by linarith), premium_below_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    ahk_phaseout (by linarith) ha', ahk_phaseout (by linarith) (by linarith),
    ak_phaseout (by linarith) (by linarith), ak_phaseout (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

/-- With a partner earning 50.000, a parent who earns 50.000,50 instead of 49.999,50 owes
3.032,50468 more.
Exact claim: the difference of `Inkomstenbelasting.verschuldigd jaar2026` between the two wages
is 3.032,50468, an instance of `parent_due_jumps_when_crossing_partner` (art. 8.14a, 2.10, 8.10,
8.11, 8.8). -/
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
  unfold ouderenkorting verminderdTotNihil
  rw [max_eq_left_iff]
  rcases le_total v 46002 with h | h
  · rw [voorZoverMeerDan_of_ge (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    linarith
  · rw [voorZoverMeerDan_of_le (by simpa [p2026] using h)]
    norm_num [p2026, pct]
    constructor <;> intro <;> linarith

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
  have hz : (78423 : ℚ) < 29736 + 3115 / pct 6.398 := by norm_num [pct]
  rw [aow_factor_eq]
  refine ⟨?_, by norm_num [pct]⟩
  rw [pensioner_due_eq y, pensioner_due_eq x,
    tax_second_bracket (by linarith) (by linarith), tax_second_bracket (by linarith) (by linarith),
    premium_at_aow_age (by linarith), premium_at_aow_age (by linarith),
    min_eq_right (by linarith), min_eq_right (by linarith),
    ahk_phaseout (by linarith) (by linarith), ahk_phaseout (by linarith) (by linarith),
    ouk_phaseout (by linarith) hy, ouk_phaseout hx (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  ring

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
  have hz : (78423 : ℚ) < 29736 + 3115 / pct 6.398 := by norm_num [pct]
  have hz' : 29736 + 3115 / pct 6.398 < 78424 := by norm_num [pct]
  refine ⟨fun x y hx hxy hy => ?_, fun x y hx hxy hy => ?_, by norm_num [pct]⟩
  · rw [pensioner_due_eq y, pensioner_due_eq x,
      tax_second_bracket (by linarith) (by linarith),
      tax_second_bracket (by linarith) (by linarith),
      premium_at_aow_age (by linarith), premium_at_aow_age (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith),
      ahk_phaseout (by linarith) (by linarith), ahk_phaseout (by linarith) (by linarith),
      ouk_full hy, ouk_full (by linarith)]
    rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
    ring
  · rw [pensioner_due_eq y, pensioner_due_eq x,
      tax_second_bracket (by linarith) (by linarith),
      tax_second_bracket (by linarith) (by linarith),
      premium_at_aow_age (by linarith), premium_at_aow_age (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith),
      ahk_phaseout (by linarith) hy, ahk_phaseout (by linarith) (by linarith),
      (ouderenkorting_eq_zero_iff y).2 (by linarith), (ouderenkorting_eq_zero_iff x).2 hx]
    rw [max_eq_right (by norm_num [pct] at hy ⊢; linarith),
      max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
    ring

/-! ## 6. Art. 8.9 under toetsniveau reading (i) -/

/-- Under toetsniveau reading (i), a pensioner with no ouderenkorting left whose levy is below his
credit is raised, from his partner's room, to his FULL algemene heffingskorting: more than his
credit with no cap at all, by 17,90/35,75 of it. Under reading (ii) he is raised exactly to his
own credit, so under (i) his net result jumps when his levy crosses it.
Exact claim, for `59782 ≤ v < 29736 + 3115 / 6,398%`, a levy `h` below the credit `k`, enough
partner room, and the birth-year and six-month conditions of art. 8.9 met:
(1) capped credit plus increase is `algemeneHeffingskorting p2026 v`; (2) `k` is that minus its
17,90/35,75 share, so (3) strictly less; (4) under reading (ii) the sum is `k`; (5) for a levy
`h' ≥ k` there is no increase (art. 8.8, 8.9 lid 1, 8.10, 8.17, Wfsv 12 lid 1 a). -/
theorem reading_i_raises_pensioner_above_own_credit {v h hp kp : Euro} (hv1 : 59782 ≤ v)
    (hv2 : v < 29736 + 3115 / pct 6.398)
    (hh : h < gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
    (hroom : algemeneHeffingskorting p2026 v - h ≤ hp - min kp hp) :
    gecombineerdeHeffingskorting p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } h
      + verhogingMinstverdienendePartner true true
        (toetsniveau p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
        (gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }) h hp kp 0
      = algemeneHeffingskorting p2026 v
    ∧ gecombineerdeHeffingskortingVoorMaximum p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = algemeneHeffingskorting p2026 v
        - algemeneHeffingskorting p2026 v * (p2026.premieAow / gecombineerdHeffingspercentage p2026)
    ∧ gecombineerdeHeffingskortingVoorMaximum p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      < algemeneHeffingskorting p2026 v
    ∧ gecombineerdeHeffingskorting p2026
        { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } h
      + verhogingMinstverdienendePartner true true
        (toetsniveauZonderAowDeel p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
        (gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }) h hp kp 0
      = gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    ∧ ∀ h' : Euro, gecombineerdeHeffingskortingVoorMaximum p2026
          { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } ≤ h' →
        gecombineerdeHeffingskorting p2026
            { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } h'
          + verhogingMinstverdienendePartner true true
            (toetsniveau p2026
              { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar })
            (gecombineerdeHeffingskortingVoorMaximum p2026
              { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }) h' hp kp 0
          = gecombineerdeHeffingskortingVoorMaximum p2026
              { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } := by
  have hk : gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = algemeneHeffingskorting p2026 v * (357 / 715) := by
    rw [pensioner_credit_eq, aow_factor_eq, (ouderenkorting_eq_zero_iff v).2 hv1, add_zero]
  have hpos : 0 < algemeneHeffingskorting p2026 v := by
    rcases (le_max_left _ _ : 0 ≤ algemeneHeffingskorting p2026 v).lt_or_eq with h | h
    · exact h
    · exact absurd ((algemeneHeffingskorting_eq_zero_iff v).1 h.symm) (not_le.mpr hv2)
  have hT : toetsniveau p2026
      { verzamelinkomen := v, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = algemeneHeffingskorting p2026 v := rfl
  rw [hk] at hh ⊢
  rw [hT, toetsniveauZonderAowDeel_pensioner]
  generalize algemeneHeffingskorting p2026 v = A at *
  have hmin : min (A * (357 / 715)) h = h := min_eq_right hh.le
  refine ⟨?_, by norm_num [p2026, gecombineerdHeffingspercentage, pct]; ring, by linarith, ?_, ?_⟩
  · unfold gecombineerdeHeffingskorting verhogingMinstverdienendePartner
    rw [hk, hmin, ite_eq_left (by simp [hh, show h < A by linarith]),
      min_eq_left hroom, verminderdTotNihil_of_le (by linarith)]
    ring
  · unfold gecombineerdeHeffingskorting verhogingMinstverdienendePartner
    rw [hk, hmin, ite_eq_left (by simp [hh]),
      min_eq_left (by linarith), verminderdTotNihil_of_le (by linarith)]
    ring
  · intro h' hh'
    unfold gecombineerdeHeffingskorting verhogingMinstverdienendePartner
    rw [hk, min_eq_left hh', ite_eq_right (by simp [not_lt.mpr hh'])]
    ring

/- Not vacuous: the hypotheses of `reading_i_raises_pensioner_above_own_credit` hold for
verzamelinkomen 70.000, own levy 53,55 and a partner with levy 20.000 and credit 5.000. -/
example : (59782 : ℚ) ≤ 70000 ∧ (70000 : ℚ) < 29736 + 3115 / pct 6.398
    ∧ (53.55 : ℚ) < gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := 70000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    ∧ algemeneHeffingskorting p2026 70000 - 53.55 ≤ 20000 - min 5000 20000 := by
  decide +kernel

/-- A pensioner with box 1 income 70.000 and 69.700 of losses carried forward has a verzamelinkomen
of 70.000 but a levy of 53,55 and a credit of 269,08. Under reading (i) the increase lifts him to
538,91 and he receives 485,36 net, under reading (ii) 215,53.
Exact claim: for that return and a partner with levy 20.000 and credit 5.000, the credit is
`k = 92495487/343750`, the assessment nil, the toetsniveau 538,90928, and the increase 485,35928
under (i) and `k − 53,55` under (ii) (art. 2.18, 3.1, 3.150, 8.8, 8.9, 8.10, Wfsv 12). -/
theorem reading_i_example_with_losses :
    let a : Inkomstenbelasting.Aangifte :=
      { aow := .bereiktVoorHetJaar, overigInkomenWerkEnWoning := 70000, arbeidsinkomen := 0,
        teVerrekenenVerliezen := 69700 }
    let q := Inkomstenbelasting.persoon Inkomstenbelasting.jaar2026 a
    let h := Inkomstenbelasting.gecombineerdeInkomensheffing Inkomstenbelasting.jaar2026 a
    let k := gecombineerdeHeffingskortingVoorMaximum p2026 q
    q.verzamelinkomen = 70000 ∧ h = 53.55 ∧ k = 92495487 / 343750
    ∧ Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026 a = 0
    ∧ toetsniveau p2026 q = 538.90928
    ∧ verhogingMinstverdienendePartner true true (toetsniveau p2026 q) k h 20000 5000 0
      = 485.35928
    ∧ verhogingMinstverdienendePartner true true (toetsniveauZonderAowDeel p2026 q) k h 20000 5000 0
      = k - 53.55 := by
  decide +kernel

end NlTax.Theorems.Heffingskortingen
