import NlTax.Inkomstenbelasting

/-!
# Theorems: the own home in box 1 (tax year 2026)

Results about `NlTax.Box1.EigenWoning`, `NlTax.Box1.Tarief`, `NlTax.Heffingskortingen` and
`NlTax.Inkomstenbelasting`, with the 2026 parameter sets:
1. the eigenwoningforfait (art. 3.112 lid 1): where it jumps, by exactly how much, where it is
   continuous, and that it never falls when the WOZ value rises;
2. the Hillen deduction (art. 3.123a): what is left of the forfait, and what an extra euro of
   deductible interest saves in tax in each part of the box 1 table, with two findings where extra
   interest raises the tax (at 78.426 and 38.883), because kolom III of art. 2.10 lid 1 is printed
   a little below the exact amount;
3. the repayment test (art. 3.119c lid 1): its curve, the zero-rate choice, the linear schedule,
   and a finding on the decree of 24 January 2025;
4. the room-letting amount test (art. 3.114 lid 1).

Left out:
* partners, letting and part years: in section 2 one owner of one main home, with the costs `k`
  both paid in the year (art. 3.110) and allocated to it (art. 3.123a lid 4).

Open legal questions: those of `NlTax.Box1.EigenWoning`. Section 3 rests on two of them, the zero
rate and the monthly rate as annual rate / 12. All amounts are exact.
-/

namespace NlTax.Theorems.EigenWoning

open NlTax NlTax.EigenWoning Filter Topology Set

/-! ## Helpers

The rows of the forfait table, two facts about continuity, the closed form of what an employee with
an own home owes, and the box 1 levy and credits in the income ranges the results use. -/

/-- Row 1 of art. 3.112 lid 1 (2026): up to € 12.500 the forfait is nil. -/
lemma forfait_row0 (w : Euro) (h : w ≤ 12500) : eigenwoningforfait p2026 w = 0 := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Row 2 (2026): 0,10% of the whole value. -/
lemma forfait_row1 (w : Euro) (h1 : 12500 < w) (h2 : w ≤ 25000) :
    eigenwoningforfait p2026 w = pct 0.10 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Row 3 (2026): 0,20% of the whole value. -/
lemma forfait_row2 (w : Euro) (h1 : 25000 < w) (h2 : w ≤ 50000) :
    eigenwoningforfait p2026 w = pct 0.20 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Row 4 (2026): 0,25% of the whole value. -/
lemma forfait_row3 (w : Euro) (h1 : 50000 < w) (h2 : w ≤ 75000) :
    eigenwoningforfait p2026 w = pct 0.25 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Row 5 (2026): 0,35% of the whole value. -/
lemma forfait_row4 (w : Euro) (h1 : 75000 < w) (h2 : w ≤ 1350000) :
    eigenwoningforfait p2026 w = pct 0.35 * w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- Top row (2026): € 4.725 plus 2,35% of the part above € 1.350.000. -/
lemma forfait_row5 (w : Euro) (h : 1350000 < w) :
    eigenwoningforfait p2026 w = 4725 + pct 2.35 * (w - 1350000) := by
  have hm : voorZoverMeerDan w 1350000 = w - 1350000 := by
    unfold voorZoverMeerDan; exact max_eq_right (by linarith)
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct, hm] at * <;> linarith

/-- A function that rises by at least `J > 0` just to the right of `b` is not continuous at `b`. -/
lemma not_continuousAt_of_jump (f : ℚ → ℚ) (b J r : ℚ) (hJ : 0 < J) (hr : 0 < r)
    (h : ∀ ε, 0 < ε → ε ≤ r → J ≤ f (b + ε) - f b) : ¬ ContinuousAt f b := by
  intro hc
  have hmem : f ⁻¹' Iio (f b + J) ∈ 𝓝 b := hc (Iio_mem_nhds (by linarith))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmem
  set ε := min ((u - b) / 2) r with hε
  have hε0 : 0 < ε := lt_min (by linarith) hr
  have hεu : ε ≤ (u - b) / 2 := min_le_left _ _
  have hin : b + ε ∈ Ioo l u := ⟨by linarith, by linarith⟩
  have hlt : f (b + ε) < f b + J := hsub hin
  have := h ε hε0 (min_le_right _ _)
  linarith

/-- A function that agrees near `w` with a function continuous at `w` is continuous at `w`. -/
lemma continuousAt_of_eqOn_Ioo (f g : ℚ → ℚ) (a b w : ℚ) (ha : a < w) (hb : w < b)
    (hg : ContinuousAt g w) (h : ∀ y, a < y → y < b → f y = g y) : ContinuousAt f w := by
  refine hg.congr ?_
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  exact (h y hy.1 hy.2).symm

/-- For an employee with wage `x` (also the arbeidsinkomen) and one main home with WOZ value `woz`
and costs `k`, the belastbaar inkomen uit werk en woning is the wage plus the own-home balance. -/
lemma belastbaar_werknemer (j : Inkomstenbelasting.Jaar) (x woz k : Euro) :
    Inkomstenbelasting.belastbaarInkomenWerkEnWoning j
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      x + saldoEigenWoning j.eigenWoning woz k := by
  simp [Inkomstenbelasting.belastbaarInkomenWerkEnWoning, Inkomstenbelasting.inkomenWerkEnWoning,
    Inkomstenbelasting.persoonsgebondenAftrekBox1, Inkomstenbelasting.saldoEigenWoning]

/-- What that employee owes, in closed form: the box 1 levy with the correction of art. 2.10 lid 2
on the costs `k`, minus the algemene heffingskorting on the belastbaar inkomen and the
arbeidskorting on the wage, never below nil (art. 2.7, 8.8). The hypotheses hold for 2025 and
2026 (no zero denominator in the credit split, no box 3 income from zero wealth). -/
lemma verschuldigd_werknemer (j : Inkomstenbelasting.Jaar) (x woz k : Euro) (hk : 0 ≤ k)
    (hG : Heffingskortingen.gecombineerdHeffingspercentage j.kortingen ≠ 0)
    (hG' : Heffingskortingen.gecombineerdHeffingspercentage j.kortingen - j.kortingen.premieAow ≠ 0)
    (h3 : Box3.belastbaarInkomenSparenEnBeleggen (Box3.voordeelUitSparenEnBeleggen j.box3 ⟨0, 0, 0⟩)
      none 0 = 0) :
    Inkomstenbelasting.verschuldigd j
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      max 0 (Box1.gecombineerdeHeffingBox1 j.box1 .onder false
          (x + saldoEigenWoning j.eigenWoning woz k) k -
        (Heffingskortingen.algemeneHeffingskorting j.kortingen
            (x + saldoEigenWoning j.eigenWoning woz k) +
          Heffingskortingen.arbeidskorting j.kortingen x)) := by
  have hpga : Inkomstenbelasting.persoonsgebondenAftrekBox1 j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } = 0 := by
    simp [Inkomstenbelasting.persoonsgebondenAftrekBox1]
  have hy := belastbaar_werknemer j x woz k
  have hb3 : Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } = 0 := by
    unfold Inkomstenbelasting.belastbaarInkomenSparenEnBeleggen
      Inkomstenbelasting.voordeelSparenEnBeleggen
    rw [hpga]; simpa using h3
  have hv : Inkomstenbelasting.verzamelinkomen j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      x + saldoEigenWoning j.eigenWoning woz k := by
    unfold Inkomstenbelasting.verzamelinkomen
    rw [hb3]
    simp [Inkomstenbelasting.inkomenWerkEnWoning, hpga, Inkomstenbelasting.saldoEigenWoning]
  have hg : Box1.somGrondslagverminderendePosten (Inkomstenbelasting.grondslagverminderendePosten j
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) }) = k := by
    simp [Box1.somGrondslagverminderendePosten, Inkomstenbelasting.grondslagverminderendePosten,
      Inkomstenbelasting.aftrekbareKostenEigenWoning, hpga, hk]
  unfold Inkomstenbelasting.verschuldigd
  rw [Heffingskortingen.verschuldigd_eq,
    Heffingskortingen.voorMaximum_volledigPremieplichtig _ _ hG hG' rfl]
  congr 1
  unfold Inkomstenbelasting.gecombineerdeInkomensheffing Inkomstenbelasting.heffingBox1
    Inkomstenbelasting.belastingSparenEnBeleggen
  rw [hy, hg, hb3]
  simp only [Heffingskortingen.standaardheffingskorting, Heffingskortingen.som,
    Heffingskortingen.kortingen, Inkomstenbelasting.persoon, hv]
  simp [Box3.belastingBox3, Heffingskortingen.inkomensafhankelijkeCombinatiekorting,
    Heffingskortingen.jonggehandicaptenkorting, Heffingskortingen.jonggehandicaptenkortingGeldt,
    Heffingskortingen.ouderenkortingGeldt, Heffingskortingen.alleenstaandeOuderenkorting,
    Heffingskortingen.kortingGroeneBeleggingen, Inkomstenbelasting.aowPositie]

/-- `belastbaar_werknemer` for 2026. -/
lemma belastbaar_werknemer_2026 (x woz k : Euro) :
    Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      x + saldoEigenWoning p2026 woz k :=
  belastbaar_werknemer Inkomstenbelasting.jaar2026 x woz k

/-- `verschuldigd_werknemer` for 2026. -/
lemma verschuldigd_werknemer_2026 (x woz k : Euro) (hk : 0 ≤ k) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      max 0 (Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false
          (x + saldoEigenWoning p2026 woz k) k -
        (Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026
            (x + saldoEigenWoning p2026 woz k) +
          Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x)) :=
  verschuldigd_werknemer Inkomstenbelasting.jaar2026 x woz k hk (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The 2026 box 1 levy under the AOW age above 78.426: 18.001 + 49,50% of the excess, plus 11,94%
of all costs (art. 2.10 lid 2) and the maximum premium of 27,65% × 38.883. -/
lemma heffing2026_top (y g : Euro) (hy : 78426 < y) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      18001 + pct 49.50 * (y - 78426) + pct 11.94 * g + pct 27.65 * 38883 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2026 levy in the second row when income plus costs stay at or below 78.426, so that
art. 2.10 lid 2 adds nothing. -/
lemma heffing2026_middle (y g : Euro) (hy : 38883 < y) (hyg : y + g ≤ 78426) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      3149 + pct 37.56 * (y - 38883) + pct 27.65 * 38883 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2026 levy in the second row when income plus costs reach 78.426: art. 2.10 lid 2 adds
11,94% of the excess. -/
lemma heffing2026_middle_capped (y g : Euro) (hy : 38883 < y) (hy2 : y ≤ 78426)
    (hyg : 78426 ≤ y + g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g =
      3149 + pct 37.56 * (y - 38883) + pct 11.94 * (y + g - 78426) + pct 27.65 * 38883 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2026 levy in the first row (8,10% tax plus 27,65% premium) when income plus costs stay at
or below 78.426. -/
lemma heffing2026_first (y g : Euro) (hy : 0 < y) (hy2 : y ≤ 38883) (hyg : y + g ≤ 78426)
    (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2026 .onder false y g = pct 8.10 * y + pct 27.65 * y := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2026, Box1.tarief2026, Box1.premies2026, pct]
  split_ifs <;> linarith

/-- The 2025 levy in the top row (correction 12,02%, premium 27,65% of at most 38.441). -/
lemma heffing2025_top (y g : Euro) (hy : 76817 < y) (hg : 0 ≤ g) :
    Box1.gecombineerdeHeffingBox1 Box1.jaar2025 .onder false y g =
      17523 + pct 49.50 * (y - 76817) + pct 12.02 * g + pct 27.65 * 38441 := by
  simp only [Box1.gecombineerdeHeffingBox1, Box1.belastingBox1, Box1.belastingWerkEnWoning,
    Box1.tariefsaanpassing, Box1.premieVolksverzekeringen, Box1.premieInkomen,
    Box1.maximumPremieInkomen, Box1.premiepercentage, Box1.tabel, voorZoverMeerDan, max_def,
    min_def]
  norm_num [Box1.jaar2025, Box1.tarief2025, Box1.premies2025, pct]
  split_ifs <;> linarith

/-- The 2026 algemene heffingskorting is nil from a verzamelinkomen of 78.424 (art. 8.10). -/
lemma ahk2026_zero (v : Euro) (h : 78424 ≤ v) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v = 0 := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl
  rw [e, max_eq_right (by linarith : (0 : ℚ) ≤ v - 29736)]
  exact max_eq_left (by norm_num [pct]; linarith)

/-- Between 29.736 and 78.423 the 2026 algemene heffingskorting falls by 6,398% of the income
above 29.736 (art. 8.10). -/
lemma ahk2026_phaseout (v : Euro) (h1 : 29736 ≤ v) (h2 : v ≤ 78423) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      3115 - pct 6.398 * (v - 29736) := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl
  rw [e, max_eq_right (by linarith : (0 : ℚ) ≤ v - 29736)]
  exact max_eq_right (by norm_num [pct]; linarith)

/-- Up to 29.736 the 2026 algemene heffingskorting is the full € 3.115 (art. 8.10). -/
lemma ahk2026_full (v : Euro) (h : v ≤ 29736) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v = 3115 := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2026 v =
      max 0 (3115 - pct 6.398 * max 0 (v - 29736)) := rfl
  rw [e, max_eq_left (by linarith : v - 29736 ≤ (0 : ℚ))]
  norm_num

/-- The 2025 algemene heffingskorting is nil from a verzamelinkomen of 76.821 (art. 8.10). -/
lemma ahk2025_zero (v : Euro) (h : 76821 ≤ v) :
    Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025 v = 0 := by
  have e : Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025 v =
      max 0 (3068 - pct 6.337 * max 0 (v - 28406)) := rfl
  rw [e, max_eq_right (by linarith : (0 : ℚ) ≤ v - 28406)]
  exact max_eq_left (by norm_num [pct]; linarith)

/-- The 2026 arbeidskorting lies between nil and € 5.685 (art. 8.11 lid 2). -/
lemma arbeidskorting2026_bounds (x : Euro) :
    0 ≤ Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x ∧
    Heffingskortingen.arbeidskorting Heffingskortingen.p2026 x ≤ 5685 := by
  unfold Heffingskortingen.arbeidskorting verminderdTotNihil
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have h1 : Heffingskortingen.arbeidskortingABC Heffingskortingen.p2026 x ≤ 5685 := by
    unfold Heffingskortingen.arbeidskortingABC
    exact (min_le_right _ _).trans (by norm_num [Heffingskortingen.p2026])
  have h2 : 0 ≤ Heffingskortingen.p2026.akAfbouwpercentage *
      voorZoverMeerDan x Heffingskortingen.p2026.akAfbouwgrens :=
    mul_nonneg (by norm_num [Heffingskortingen.p2026, pct]) (le_max_left _ _)
  linarith

/-- The 2025 arbeidskorting lies between nil and € 5.599 (art. 8.11 lid 2, 2025). -/
lemma arbeidskorting2025_bounds (x : Euro) :
    0 ≤ Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x ∧
    Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x ≤ 5599 := by
  unfold Heffingskortingen.arbeidskorting verminderdTotNihil
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have h1 : Heffingskortingen.arbeidskortingABC Heffingskortingen.p2025 x ≤ 5599 := by
    unfold Heffingskortingen.arbeidskortingABC
    exact (min_le_right _ _).trans (by norm_num [Heffingskortingen.p2025])
  have h2 : 0 ≤ Heffingskortingen.p2025.akAfbouwpercentage *
      voorZoverMeerDan x Heffingskortingen.p2025.akAfbouwgrens :=
    mul_nonneg (by norm_num [Heffingskortingen.p2025, pct]) (le_max_left _ _)
  linarith

/-- The maximum debt of art. 3.119c lid 1 depends continuously on the monthly rate at every rate
above −100%, the zero rate included (topology of ℚ). -/
lemma maximaleEigenwoningschuld_continuousAt_rate (b0 : ℚ) (n x : ℕ) (hn : n ≠ 0) (i : ℚ)
    (hi : -1 < i) : ContinuousAt (fun r => maximaleEigenwoningschuld b0 r n x) i := by
  simp only [maximaleEigenwoningschuld_meetkundig]
  exact continuousAt_const.mul (continuousAt_const.sub
    (ContinuousAt.div₀ (by fun_prop) (by fun_prop) (geom_sum_rate_pos i hi n hn).ne'))

/-! ## 1. Eigenwoningforfait (art. 3.112 lid 1) -/

/-- A higher WOZ value never gives a lower eigenwoningforfait.

`Monotone (eigenwoningforfait p2026)`: the percentages rise from row to row, so every jump of the
2026 table of art. 3.112 lid 1 goes up. -/
theorem eigenwoningforfait_monotone : Monotone (eigenwoningforfait p2026) := by
  intro a b hab
  simp only [eigenwoningforfait, voorZoverMeerDan, max_def]
  split_ifs <;> norm_num [p2026, pct] at * <;> linarith

/-- One euro of WOZ value past € 12.500, € 25.000, € 50.000 or € 75.000 adds about € 12,50,
€ 25, € 25 or € 75 to the eigenwoningforfait, because the next row's percentage then applies to the
whole value (for an owner in the Hillen zone only 28,133% of that reaches box 1 income).

The exact jumps, for every increase `ε` that stays inside the next row (art. 3.112 lid 1: «meer dan
… maar niet meer dan», each percentage «van deze waarde»):
* at 12.500: `F(12.500 + ε) − F(12.500) = 12,50 + 0,10% × ε` for `0 < ε ≤ 12.500`;
* at 25.000: `F(25.000 + ε) − F(25.000) = 25 + 0,20% × ε` for `0 < ε ≤ 25.000`;
* at 50.000: `F(50.000 + ε) − F(50.000) = 25 + 0,25% × ε` for `0 < ε ≤ 25.000`;
* at 75.000: `F(75.000 + ε) − F(75.000) = 75 + 0,35% × ε` for `0 < ε ≤ 1.275.000`. -/
theorem eigenwoningforfait_jumps :
    (∀ ε : Euro, 0 < ε → ε ≤ 12500 →
      eigenwoningforfait p2026 (12500 + ε) - eigenwoningforfait p2026 12500 = 12.5 + pct 0.10 * ε) ∧
    (∀ ε : Euro, 0 < ε → ε ≤ 25000 →
      eigenwoningforfait p2026 (25000 + ε) - eigenwoningforfait p2026 25000 = 25 + pct 0.20 * ε) ∧
    (∀ ε : Euro, 0 < ε → ε ≤ 25000 →
      eigenwoningforfait p2026 (50000 + ε) - eigenwoningforfait p2026 50000 = 25 + pct 0.25 * ε) ∧
    (∀ ε : Euro, 0 < ε → ε ≤ 1275000 →
      eigenwoningforfait p2026 (75000 + ε) - eigenwoningforfait p2026 75000 =
        75 + pct 0.35 * ε) := by
  refine ⟨fun ε h1 h2 => ?_, fun ε h1 h2 => ?_, fun ε h1 h2 => ?_, fun ε h1 h2 => ?_⟩
  · rw [forfait_row1 _ (by linarith) (by linarith), forfait_row0 _ le_rfl]; norm_num [pct]; ring
  · rw [forfait_row2 _ (by linarith) (by linarith), forfait_row1 _ (by norm_num) le_rfl]
    norm_num [pct]; ring
  · rw [forfait_row3 _ (by linarith) (by linarith), forfait_row2 _ (by norm_num) le_rfl]
    norm_num [pct]; ring
  · rw [forfait_row4 _ (by linarith) (by linarith), forfait_row3 _ (by norm_num) le_rfl]
    norm_num [pct]; ring

/-- The concrete one-euro steps in 2026: € 12.501 instead of € 12.500 adds € 12,501 of forfait,
€ 25.001 adds € 25,002, € 50.001 adds € 25,0025, € 75.001 adds € 75,0035, and € 1.350.001
instead of € 1.350.000 adds only € 0,0235 (art. 3.112 lid 1). -/
theorem eigenwoningforfait_one_euro_steps :
    eigenwoningforfait p2026 12501 - eigenwoningforfait p2026 12500 = 12.501 ∧
    eigenwoningforfait p2026 25001 - eigenwoningforfait p2026 25000 = 25.002 ∧
    eigenwoningforfait p2026 50001 - eigenwoningforfait p2026 50000 = 25.0025 ∧
    eigenwoningforfait p2026 75001 - eigenwoningforfait p2026 75000 = 75.0035 ∧
    eigenwoningforfait p2026 1350001 - eigenwoningforfait p2026 1350000 = 0.0235 := by
  decide +kernel

/-- The eigenwoningforfait is continuous at every WOZ value except € 12.500, € 25.000, € 50.000
and € 75.000; at € 1.350.000 only its slope changes.

`ContinuousAt (eigenwoningforfait p2026) w` holds exactly when `w` is none of those four values
(topology of ℚ). There the next row's percentage applies to the whole value (art. 3.112 lid 1,
«van deze waarde»); at € 1.350.000 the top row starts at 0,35% × 1.350.000 = € 4.725, exactly the
amount the fifth row reaches. -/
theorem eigenwoningforfait_continuousAt_iff (w : Euro) :
    ContinuousAt (eigenwoningforfait p2026) w ↔
      w ≠ 12500 ∧ w ≠ 25000 ∧ w ≠ 50000 ∧ w ≠ 75000 := by
  obtain ⟨j1, j2, j3, j4⟩ := eigenwoningforfait_jumps
  constructor
  · intro hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact not_continuousAt_of_jump _ _ 12.5 12500 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j1 ε h1 h2]; norm_num [pct]; linarith) hc
    · exact not_continuousAt_of_jump _ _ 25 25000 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j2 ε h1 h2]; norm_num [pct]; linarith) hc
    · exact not_continuousAt_of_jump _ _ 25 25000 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j3 ε h1 h2]; norm_num [pct]; linarith) hc
    · exact not_continuousAt_of_jump _ _ 75 1275000 (by norm_num) (by norm_num)
        (fun ε h1 h2 => by rw [j4 ε h1 h2]; norm_num [pct]; linarith) hc
  · rintro ⟨n1, n2, n3, n4⟩
    rcases lt_or_gt_of_ne n1 with h1 | h1
    · exact continuousAt_of_eqOn_Ioo _ (fun _ => 0) (w - 1) 12500 w (by linarith) h1
        continuousAt_const (fun y _ hy => forfait_row0 y hy.le)
    rcases lt_or_gt_of_ne n2 with h2 | h2
    · exact continuousAt_of_eqOn_Ioo _ (fun y => pct 0.10 * y) 12500 25000 w h1 h2
        (by fun_prop) (fun y hy1 hy2 => forfait_row1 y hy1 hy2.le)
    rcases lt_or_gt_of_ne n3 with h3 | h3
    · exact continuousAt_of_eqOn_Ioo _ (fun y => pct 0.20 * y) 25000 50000 w h2 h3
        (by fun_prop) (fun y hy1 hy2 => forfait_row2 y hy1 hy2.le)
    rcases lt_or_gt_of_ne n4 with h4 | h4
    · exact continuousAt_of_eqOn_Ioo _ (fun y => pct 0.25 * y) 50000 75000 w h3 h4
        (by fun_prop) (fun y hy1 hy2 => forfait_row3 y hy1 hy2.le)
    · refine continuousAt_of_eqOn_Ioo _ (fun y => pct 0.35 * y + pct 2 * max 0 (y - 1350000))
        75000 (w + 1) w h4 (by linarith) (by fun_prop) (fun y hy1 _ => ?_)
      rcases le_or_gt y 1350000 with hy | hy
      · rw [forfait_row4 y hy1 hy, max_eq_left (by linarith)]; ring
      · rw [forfait_row5 y hy, max_eq_right (by linarith)]; norm_num [pct]; ring

/-- The forfait is continuous at € 1.350.000, the start of the 2,35% top row (art. 3.112 lid 1):
the top row's € 4.725 is exactly 0,35% of € 1.350.000. -/
theorem eigenwoningforfait_continuousAt_1350000 :
    ContinuousAt (eigenwoningforfait p2026) 1350000 :=
  (eigenwoningforfait_continuousAt_iff 1350000).mpr (by norm_num)

/-! ## 2. The Hillen deduction (art. 3.123a) and what an extra euro of interest is worth -/

/-- A home owner whose deductible costs are at most the forfait is taxed in box 1 on only
28,133% of the difference between forfait and costs.

For every WOZ value and every `k ≤ eigenwoningforfait p2026 woz`:
`saldoEigenWoning p2026 woz k = 28,133% × (forfait − k)`; the Hillen deduction of art. 3.123a lid 2
takes away 71,867% of it (art. 3.110, art. 3.1 lid 2 e and h). -/
theorem saldo_hillen_zone (woz k : Euro) (hk : k ≤ eigenwoningforfait p2026 woz) :
    saldoEigenWoning p2026 woz k = pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
  rw [saldo_hillen_zone_param p2026 woz k hk]
  norm_num [p2026, pct]

/-- A home without any debt adds exactly 28,133% of its forfait to box 1 income in 2026.

`saldoEigenWoning p2026 woz 0 = 28,133% × eigenwoningforfait p2026 woz` for every WOZ value
(art. 3.112 lid 1, 3.110, 3.123a lid 2). -/
theorem saldo_without_debt (woz : Euro) :
    saldoEigenWoning p2026 woz 0 = pct 28.133 * eigenwoningforfait p2026 woz := by
  rw [saldo_hillen_zone woz 0 (forfait_nonneg woz), sub_zero]

/-- Once the deductible costs reach the forfait, there is no Hillen deduction and the own home
adds forfait minus costs to box 1 income (a negative amount above the forfait).

`saldoEigenWoning p2026 woz k = forfait − k` for every `k ≥ eigenwoningforfait p2026 woz`
(art. 3.110; art. 3.123a lid 1 needs the benefits to exceed the costs). -/
theorem saldo_above_forfait (woz k : Euro) (hk : eigenwoningforfait p2026 woz ≤ k) :
    saldoEigenWoning p2026 woz k = eigenwoningforfait p2026 woz - k :=
  saldo_above_forfait_param p2026 woz k hk

/-- While the costs stay at or below the forfait, an extra euro of deductible interest lowers
box 1 income by only € 0,28133, not by a euro.

For all `k`, `δ ≥ 0` with `k + δ ≤ eigenwoningforfait p2026 woz`:
`saldoEigenWoning p2026 woz k − saldoEigenWoning p2026 woz (k + δ) = 28,133% × δ`
(art. 3.110 with art. 3.123a lid 2). Above the forfait the same euro lowers income by a full euro
(`saldo_above_forfait`). -/
theorem extra_interest_in_hillen_zone (woz k δ : Euro)
    (h : k + δ ≤ eigenwoningforfait p2026 woz) (hδ : 0 ≤ δ) :
    saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = pct 28.133 * δ ∧
    (δ = 1 → saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = 0.28133) := by
  have h1 : saldoEigenWoning p2026 woz k - saldoEigenWoning p2026 woz (k + δ) = pct 28.133 * δ := by
    rw [saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) h]; ring
  refine ⟨h1, fun h2 => ?_⟩
  rw [h1, h2]; norm_num [pct]

/-- In 2026, for an employee in the top bracket whose home costs stay at or below the forfait, an
extra euro of mortgage interest saves just under 2 cents of tax: € 0,01985835.

For wage `x`, costs `0 ≤ k`, `δ ≥ 0` with `k + δ ≤ forfait` and belastbaar inkomen above 78.426 after
the extra costs: `verschuldigd(k) − verschuldigd(k + δ) = 0,01985835 × δ`. The euro lowers income by
0,28133 (art. 3.123a lid 2), worth 49,50% of that (0,13925835; art. 2.10 lid 1), but the correction
of art. 2.10 lid 2 adds back 11,94% of the whole euro (a post of art. 2.10 lid 3 d). The algemene
heffingskorting is nil there (art. 8.10). -/
theorem extra_interest_saving_hillen_top_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 78426 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.01985835 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hy0 : 78426 < x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct] at hy ⊢; linarith
  rw [heffing2026_top _ _ hy0 hk, heffing2026_top _ _ hy (by linarith),
    ahk2026_zero _ (by linarith), ahk2026_zero _ (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, for an employee in the second bracket whose home costs stay at or below the forfait and
whose income plus costs stay at or below 78.423, an extra euro of mortgage interest saves
€ 0,1236670414.

Hypotheses as in `extra_interest_saving_hillen_top_bracket`, with belastbaar inkomen above 38.883
after the extra costs and at most 78.423 with the costs `k + δ` added. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,1236670414 × δ = 0,28133 × (37,56% + 6,398%) × δ`
(art. 3.123a lid 2, art. 2.10 lid 1, and art. 8.10 lid 2 for the algemene heffingskorting). The
correction of art. 2.10 lid 2 adds nothing there. -/
theorem extra_interest_saving_hillen_second_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 38883 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78423) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.1236670414 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy hcap
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hy0 : 38883 < x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct] at hy ⊢; linarith
  have hcap0 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤ 78423 := by
    norm_num [pct] at hcap ⊢; linarith
  rw [heffing2026_middle _ _ hy0 (by linarith) hk,
    heffing2026_middle _ _ hy (by linarith) (by linarith),
    ahk2026_phaseout _ (by linarith) (by linarith), ahk2026_phaseout _ (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy hy0 ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, in the second bracket where art. 2.10 lid 2 already applies to part of the home
costs, an extra euro of mortgage interest within the Hillen zone saves € 0,0378578434.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`, belastbaar inkomen above 38.883 after the extra
costs, at most 78.423 before them, and income plus costs at least 78.426 before them. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,0378578434 × δ`: income falls by 0,28133 per euro (worth
37,56% + 6,398%), but income plus costs rise by 0,71867, and art. 2.10 lid 2 takes 11,94% of that. -/
theorem extra_interest_saving_hillen_second_bracket_capped (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 38883 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy0 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } ≤ 78423)
    (hcap : 78426 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } + k) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.0378578434 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0 hcap
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have h1 : x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct]; linarith
  have h2 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct]; linarith
  rw [heffing2026_middle_capped _ _ (by linarith) (by linarith) hcap,
    heffing2026_middle_capped _ _ hy (by linarith) (by linarith),
    ahk2026_phaseout _ (by linarith) hy0, ahk2026_phaseout _ (by linarith) (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy hy0 h1 hcap ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy hy0 h1 h2 hcap ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, in the first bracket within the phase-out of the algemene heffingskorting, an extra
euro of mortgage interest within the Hillen zone saves € 0,1185749684.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`, belastbaar inkomen at least 29.736 after the extra
costs and at most 38.883 before them, and income plus costs at most 78.426 after them. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,28133 × (8,10% + 27,65% + 6,398%) × δ`
(art. 3.123a lid 2; art. 2.10 lid 1 first row; Wfsv art. 10; art. 8.10 lid 2). -/
theorem extra_interest_saving_hillen_first_bracket (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 29736 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy0 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } ≤ 38883)
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.1185749684 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy hcap
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have h1 : x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct]; linarith
  have h2 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct]; linarith
  rw [heffing2026_first _ _ (by linarith) hy0 (by linarith) hk,
    heffing2026_first _ _ (by linarith) (by linarith) hcap (by linarith),
    ahk2026_phaseout _ (by linarith) (by linarith), ahk2026_phaseout _ hy (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy h1 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, in the first bracket below the phase-out of the algemene heffingskorting, an extra
euro of mortgage interest within the Hillen zone saves € 0,100575475.

Hypotheses: costs `0 ≤ k`, `k + δ ≤ forfait`, belastbaar inkomen at least 24.700 after the extra
costs and at most 29.736 before them, income plus costs at most 78.426 after them. Then
`verschuldigd(k) − verschuldigd(k + δ) = 0,28133 × (8,10% + 27,65%) × δ`. The bound 24.700 is
sufficient, not sharp: it keeps the levy above the largest possible credits (€ 3.115 + € 5.685), so
the cap of art. 8.8 does not bind; at low enough incomes the extra interest saves nothing. -/
theorem extra_interest_saving_hillen_first_bracket_low (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy : 24700 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy0 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } ≤ 29736)
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.100575475 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy hcap
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have h1 : x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - k) := by
    norm_num [pct]; linarith
  have h2 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤
      x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct]; linarith
  rw [heffing2026_first _ _ (by linarith) (by linarith) (by linarith) hk,
    heffing2026_first _ _ (by linarith) (by linarith) hcap (by linarith),
    ahk2026_full _ hy0, ahk2026_full _ (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy h1 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy ⊢; linarith)]
  norm_num [pct]; ring

/-- In 2026, extra mortgage interest in the Hillen zone that moves the belastbaar inkomen from
above € 78.426 to between € 78.424 and € 78.426 costs a fixed € 0,3508 more tax, minus the usual
€ 0,01985835 per euro; so a small amount of extra interest raises what is due.

For costs `0 ≤ k`, `k + δ ≤ forfait`: `verschuldigd(k + δ) − verschuldigd(k) = 0,3508 −
0,01985835 × δ`, positive for every `δ` below 17,66. Cause: kolom III of art. 2.10 lid 1 prints
€ 18.001 for the third row, while the second row reaches € 18.001,3508 at 78.426, so the table drops
by € 0,3508 there; a euro of interest moves income by only 0,28133 in the Hillen zone
(art. 3.123a lid 2), and the correction of art. 2.10 lid 2 applies on both sides. Outside that zone
the drop outweighs the saving only for `δ` below 0,93. -/
theorem extra_interest_crossing_78426_in_hillen_zone (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy0 : 78426 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) })
    (hy1 : 78424 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy2 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } ≤
        78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      0.3508 - 0.01985835 * δ := by
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz (k + δ) hF] at hy1 hy2
  rw [belastbaar_werknemer_2026, saldo_hillen_zone woz k (by linarith)] at hy0
  have hcap : 78426 ≤ x + pct 28.133 * (eigenwoningforfait p2026 woz - (k + δ)) + (k + δ) := by
    norm_num [pct] at hy0 ⊢; linarith
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  rw [heffing2026_top _ _ hy0 hk, heffing2026_middle_capped _ _ (by linarith) hy2 hcap,
    ahk2026_zero _ hy1, ahk2026_zero _ (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy0 hy1 hcap ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy0 hy1 hcap ⊢; linarith)]
  norm_num [pct]; ring

/-- Finding (refutes "in 2026 extra deductible interest never raises the tax"): an employee with a
wage of € 77.722,90 and a home with WOZ value € 1.000.000 (forfait € 3.500) who pays € 1.001
instead of € 1.000 of mortgage interest owes € 0,33094165 MORE.

So "for every wage, WOZ value and `k ≥ 0`, `verschuldigd(k + 1) ≤ verschuldigd(k)`" is false. The
belastbaar inkomen is 78.426,225 before and 78.425,94367 after: the case δ = 1 of
`extra_interest_crossing_78426_in_hillen_zone` (art. 2.10 lid 1 kolom III, 2.10 lid 2, 3.123a
lid 2). The same happens, with a larger rise, at 38.883
(`extra_interest_can_raise_tax_2026_near_38883`). -/
theorem extra_interest_can_raise_tax_2026 :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 77722.9, arbeidsinkomen := 77722.9,
          eigenWoning := some (1000000, 1001) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 77722.9, arbeidsinkomen := 77722.9,
          eigenWoning := some (1000000, 1000) } = 0.33094165 ∧
    ¬ (∀ x woz k : Euro, 0 ≤ k →
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + 1) } ≤
        Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) }) := by
  refine ⟨by decide +kernel, fun hall => absurd (hall 77722.9 1000000 1000 (by norm_num)) ?_⟩
  decide +kernel

/-- In 2026, extra mortgage interest in the Hillen zone that moves the belastbaar inkomen from
above € 38.883 to at most € 38.883 can raise the tax by nearly € 0,523: for every extra amount
below € 4,22 what is due goes up.

With `y₀ > 38.883` before and `29.736 ≤ y₁ ≤ 38.883` after the extra costs (`k + δ ≤ forfait`, and
`y₁ + k + δ ≤ 78.426`): `verschuldigd(k + δ) − verschuldigd(k) = 0,523 − 37,56% × (y₀ − 38.883) −
35,75% × (38.883 − y₁) − 0,0179994934 × δ ≥ 0,523 − 0,1236670414 × δ`. Cause: kolom III of
art. 2.10 lid 1 prints € 3.149 for the second row, while the first row reaches € 3.149,523 at 38.883
(with art. 3.123a lid 2 and art. 8.10; the premium, Wfsv art. 8 lid 3 and 10, is continuous there). -/
theorem extra_interest_crossing_38883_in_hillen_zone (x woz k δ : Euro) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hF : k + δ ≤ eigenwoningforfait p2026 woz)
    (hy0 : 38883 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) })
    (hy1 : 29736 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) })
    (hy2 : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } ≤
        38883)
    (hcap : Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } +
        (k + δ) ≤ 78426) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } =
      0.523 - 0.3756 * (Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
          38883) -
        0.3575 * (38883 - Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) -
        0.0179994934 * δ ∧
    0.523 - 0.1236670414 * δ ≤
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } -
        Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
          { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } := by
  simp only [belastbaar_werknemer_2026] at hy0 hy1 hy2 hcap ⊢
  rw [saldo_hillen_zone woz (k + δ) hF] at hy1 hy2 hcap ⊢
  rw [saldo_hillen_zone woz k (by linarith)] at hy0 ⊢
  rw [verschuldigd_werknemer_2026 x woz k hk, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_hillen_zone woz k (by linarith), saldo_hillen_zone woz (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hcap0 : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) + k ≤ 78426 := by
    norm_num [pct] at hcap ⊢; linarith
  have hy0' : x + pct 28.133 * (eigenwoningforfait p2026 woz - k) ≤ 78423 := by
    norm_num [pct] at hy1 hy2 hcap ⊢; linarith
  rw [heffing2026_middle _ _ hy0 hcap0 hk,
    heffing2026_first _ _ (by linarith) hy2 hcap (by linarith),
    ahk2026_phaseout _ (by linarith) hy0', ahk2026_phaseout _ hy1 (by linarith)]
  rw [max_eq_right (by norm_num [pct] at hy1 ⊢; linarith),
    max_eq_right (by norm_num [pct] at hy0 ⊢; linarith)]
  constructor
  · norm_num [pct]; ring
  · norm_num [pct] at hy0 hy2 ⊢; nlinarith

/-- Finding: an employee with a wage of € 38.179,90 and a home with WOZ value € 1.000.000
(forfait € 3.500) who pays € 1.001 instead of € 1.000 of mortgage interest owes € 0,4003525316
MORE in 2026.

The belastbaar inkomen is 38.883,225 before and 38.882,94367 after: the case δ = 1 of
`extra_interest_crossing_38883_in_hillen_zone` (art. 2.10 lid 1 kolom III, 3.123a lid 2, 8.10). -/
theorem extra_interest_can_raise_tax_2026_near_38883 :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 38179.9, arbeidsinkomen := 38179.9,
          eigenWoning := some (1000000, 1001) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := 38179.9, arbeidsinkomen := 38179.9,
          eigenWoning := some (1000000, 1000) } = 0.4003525316 := by
  decide +kernel

/-- For contrast: in 2026, in the top bracket, once the home costs are at or above the forfait
(no Hillen deduction), an extra euro of mortgage interest saves € 0,3756.

For costs `k ≥ forfait`, extra costs `δ ≥ 0` and belastbaar inkomen above 78.426 after them:
`verschuldigd(k) − verschuldigd(k + δ) = 0,3756 × δ`, 49,50% of the full euro minus the 11,94% of
art. 2.10 lid 2 (art. 2.10 lid 1 to 3 d, 3.110). Compare € 0,01985835 inside the Hillen zone
(`extra_interest_saving_hillen_top_bracket`). -/
theorem extra_interest_saving_above_forfait_top_bracket (x woz k δ : Euro) (hk0 : 0 ≤ k)
    (hk : eigenwoningforfait p2026 woz ≤ k) (hδ : 0 ≤ δ)
    (hy : 78426 < Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2026
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2026
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      0.3756 * δ := by
  rw [belastbaar_werknemer_2026, saldo_above_forfait woz (k + δ) (by linarith)] at hy
  rw [verschuldigd_werknemer_2026 x woz k hk0, verschuldigd_werknemer_2026 x woz (k + δ) (by linarith),
    saldo_above_forfait woz k hk, saldo_above_forfait woz (k + δ) (by linarith)]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2026_bounds x
  have hy0 : 78426 < x + (eigenwoningforfait p2026 woz - k) := by linarith
  rw [heffing2026_top _ _ hy0 hk0, heffing2026_top _ _ hy (by linarith),
    ahk2026_zero _ (by linarith), ahk2026_zero _ (by linarith)]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  norm_num [pct]; ring

/-- Comparison with 2025: under the 2025 rules an extra euro of mortgage interest in the Hillen zone
raised the tax of a top-bracket employee by € 0,0047; in 2026 it lowers it by € 0,01985835
(`extra_interest_saving_hillen_top_bracket`).

With the 2025 parameter sets, costs `0 ≤ k`, `k + δ ≤ eigenwoningforfait p2025 woz` and belastbaar
inkomen at least 76.821 after the extra costs (where the 2025 algemene heffingskorting is nil):
`verschuldigd(k) − verschuldigd(k + δ) = −0,0047 × δ`. The euro lowered income by 1 − 76 2/3% = 7/30
(art. 3.123a lid 2), saving 49,50% × 7/30 = 0,1155, while art. 2.10 lid 2 (12,02% in 2025) added
0,1202. -/
theorem extra_interest_raised_tax_hillen_top_bracket_2025 (x woz k δ : Euro) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hF : k + δ ≤ eigenwoningforfait p2025 woz)
    (hy : 76821 ≤ Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2025
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) }) :
    Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2025
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k) } -
      Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2025
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, k + δ) } =
      -0.0047 * δ := by
  have hb : ∀ c, Inkomstenbelasting.belastbaarInkomenWerkEnWoning Inkomstenbelasting.jaar2025
      { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, c) } =
      x + saldoEigenWoning p2025 woz c :=
    fun c => belastbaar_werknemer Inkomstenbelasting.jaar2025 x woz c
  have hv : ∀ c, 0 ≤ c → Inkomstenbelasting.verschuldigd Inkomstenbelasting.jaar2025
        { overigInkomenWerkEnWoning := x, arbeidsinkomen := x, eigenWoning := some (woz, c) } =
      max 0 (Box1.gecombineerdeHeffingBox1 Box1.jaar2025 .onder false
          (x + saldoEigenWoning p2025 woz c) c -
        (Heffingskortingen.algemeneHeffingskorting Heffingskortingen.p2025
            (x + saldoEigenWoning p2025 woz c) +
          Heffingskortingen.arbeidskorting Heffingskortingen.p2025 x)) := fun c hc =>
    verschuldigd_werknemer Inkomstenbelasting.jaar2025 x woz c hc (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hs : ∀ c, c ≤ eigenwoningforfait p2025 woz →
      saldoEigenWoning p2025 woz c = 7 / 30 * (eigenwoningforfait p2025 woz - c) := by
    intro c hc
    rw [saldo_hillen_zone_param p2025 woz c hc]
    norm_num [p2025, pct]
  rw [hb, hs (k + δ) hF] at hy
  rw [hv k hk, hv (k + δ) (by linarith), hs k (by linarith), hs (k + δ) hF]
  obtain ⟨hak0, hak1⟩ := arbeidskorting2025_bounds x
  have hy0 : 76821 ≤ x + 7 / 30 * (eigenwoningforfait p2025 woz - k) := by linarith
  rw [heffing2025_top _ _ (by linarith) hk, heffing2025_top _ _ (by linarith) (by linarith),
    ahk2025_zero _ hy0, ahk2025_zero _ hy]
  rw [max_eq_right (by norm_num [pct]; linarith), max_eq_right (by norm_num [pct]; linarith)]
  norm_num [pct]; ring

/-! ## 3. The repayment test (art. 3.119c lid 1) -/

/-- No repayment is required at the start, and the debt must be gone at the end of the maximum
term, at every monthly rate above −100% (so also at zero and negative rates).

For `n ≥ 1` and `i > −1`: `maximaleEigenwoningschuld b0 i n 0 = b0` and
`maximaleEigenwoningschuld b0 i n n = 0` (art. 3.119c lid 1, B_0 and B_n). -/
theorem maximaleEigenwoningschuld_start_and_end (b0 i : ℚ) (n : ℕ) (hi : -1 < i) (hn : n ≠ 0) :
    maximaleEigenwoningschuld b0 i n 0 = b0 ∧ maximaleEigenwoningschuld b0 i n n = 0 := by
  refine ⟨maximaleEigenwoningschuld_start b0 i n, ?_⟩
  rw [maximaleEigenwoningschuld_meetkundig, div_self (geom_sum_rate_pos i hi n hn).ne']
  ring

/-- Every month that passes lowers the maximum debt: the curve falls strictly, at every rate above
−100%.

For `b0 > 0`, `n ≥ 1` and `i > −1`, `x ↦ maximaleEigenwoningschuld b0 i n x` is strictly
decreasing in the elapsed months `x` (art. 3.119c lid 1); at the zero rate by the module's choice. -/
theorem maximaleEigenwoningschuld_strictAnti (b0 i : ℚ) (n : ℕ) (hb : 0 < b0) (hi : -1 < i)
    (hn : n ≠ 0) : StrictAnti (fun x : ℕ => maximaleEigenwoningschuld b0 i n x) := by
  intro x y hxy
  simp only [maximaleEigenwoningschuld_meetkundig]
  have hS := geom_sum_rate_pos i hi n hn
  have hlt : ∑ j ∈ Finset.range x, (1 + i) ^ j < ∑ j ∈ Finset.range y, (1 + i) ^ j :=
    Finset.sum_lt_sum_of_subset (Finset.range_mono hxy.le) (Finset.mem_range.mpr hxy)
      (by simp) (pow_pos (by linarith) x) (fun j _ _ => (pow_pos (by linarith) j).le)
  have := div_lt_div_of_pos_right hlt hS
  exact mul_lt_mul_of_pos_left (by linarith) hb

/-- The module's choice for a zero interest rate, where the printed formula of art. 3.119c lid 1 is
0/0, is the only value that fits that formula: as the rate goes to zero, the formula tends to the
linear schedule `b0 × (1 − x/n)`, and to nothing else.

For `n ≥ 1`: along rates `r ≠ 0`, `maximaleEigenwoningschuld b0 r n x → b0 × (1 − x/n)`, and any
limit along those rates equals it. For `b0 ≠ 0` and `0 < x < n` it differs from `b0` and from 0, the
values Lean's `a / 0 = 0` would give the printed and the rewritten form. The law is silent at a zero
rate; this shows the choice is the only one that keeps the formula continuous. -/
theorem zero_rate_value_is_limit_of_printed_formula (b0 : ℚ) (n x : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r => maximaleEigenwoningschuld b0 r n x) (𝓝[≠] 0) (𝓝 (b0 * (1 - (x : ℚ) / n))) ∧
    ∀ v, Tendsto (fun r => maximaleEigenwoningschuld b0 r n x) (𝓝[≠] 0) (𝓝 v) →
      v = b0 * (1 - (x : ℚ) / n) := by
  have h0 : maximaleEigenwoningschuld b0 0 n x = b0 * (1 - (x : ℚ) / n) := by
    unfold maximaleEigenwoningschuld; simp
  have ht : Tendsto (fun r => maximaleEigenwoningschuld b0 r n x) (𝓝[≠] 0)
      (𝓝 (b0 * (1 - (x : ℚ) / n))) := by
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (maximaleEigenwoningschuld_continuousAt_rate b0 n x hn 0 (by norm_num)).tendsto
  exact ⟨ht, fun v hv => tendsto_nhds_unique hv ht⟩

/-- A loan repaid in equal monthly instalments of principal (linear) over the full term passes the
repayment test at any moment strictly inside the term if and only if the interest rate is not
negative.

For `b0 > 0`, `i > −1` and `0 < x < n`: a debt of `b0 × (1 − x/n)` satisfies
`voldoetAanAflossingseis` exactly when `i ≥ 0`. At a positive rate the curve of art. 3.119c lid 1
lies on or above the straight line (as the MvT says, a linear loan passes); at a negative rate it
lies strictly below. -/
theorem linear_schedule_passes_iff_rate_nonneg (b0 i : ℚ) (n x : ℕ) (hb : 0 < b0) (hi : -1 < i)
    (hx0 : 0 < x) (hxn : x < n) :
    voldoetAanAflossingseis (b0 * (1 - (x : ℚ) / n)) b0 i n x ↔ 0 ≤ i := by
  have hn : n ≠ 0 := by omega
  have hSn := geom_sum_rate_pos i hi n hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx0
  have hxnq : (x : ℚ) < n := by exact_mod_cast hxn
  have hcast : ((n - x : ℕ) : ℚ) = n - x := Nat.cast_sub hxn.le
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => (1 + i) ^ j) hxn.le
  unfold voldoetAanAflossingseis
  rw [maximaleEigenwoningschuld_meetkundig, mul_le_mul_iff_of_pos_left hb, sub_le_sub_iff_left,
    div_le_div_iff₀ hSn hnq]
  constructor
  · intro h
    by_contra hneg
    push Not at hneg
    have hq0 : 0 < 1 + i := by linarith
    have hq1 : 1 + i < 1 := by linarith
    have h1 : (x : ℚ) * (1 + i) ^ x < ∑ j ∈ Finset.range x, (1 + i) ^ j := by
      have := Finset.sum_lt_sum_of_nonempty (s := Finset.range x) (f := fun _ => (1 + i) ^ x)
        (g := fun j => (1 + i) ^ j) (Finset.nonempty_range_iff.mpr (by omega))
        (fun j hj => pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Finset.mem_range.mp hj))
      simpa using this
    have h2 : ∑ j ∈ Finset.Ico x n, (1 + i) ^ j ≤ ((n - x : ℕ) : ℚ) * (1 + i) ^ x := by
      have := Finset.sum_le_card_nsmul (Finset.Ico x n) (fun j => (1 + i) ^ j) ((1 + i) ^ x)
        (fun j hj => pow_le_pow_of_le_one hq0.le hq1.le (Finset.mem_Ico.mp hj).1)
      simpa using this
    rw [hcast] at h2
    rw [← hsplit] at h
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℚ) < n - x),
      mul_le_mul_of_nonneg_left h2 hxq.le]
  · intro hi0
    have hq1 : 1 ≤ 1 + i := by linarith
    have h1 : ∑ j ∈ Finset.range x, (1 + i) ^ j ≤ (x : ℚ) * (1 + i) ^ x := by
      have := Finset.sum_le_card_nsmul (Finset.range x) (fun j => (1 + i) ^ j) ((1 + i) ^ x)
        (fun j hj => pow_le_pow_right₀ hq1 (Finset.mem_range.mp hj).le)
      simpa using this
    have h2 : ((n - x : ℕ) : ℚ) * (1 + i) ^ x ≤ ∑ j ∈ Finset.Ico x n, (1 + i) ^ j := by
      have := Finset.card_nsmul_le_sum (Finset.Ico x n) (fun j => (1 + i) ^ j) ((1 + i) ^ x)
        (fun j hj => pow_le_pow_right₀ hq1 (Finset.mem_Ico.mp hj).1)
      simpa using this
    rw [hcast] at h2
    rw [← hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℚ) ≤ n - x),
      mul_le_mul_of_nonneg_left h2 hxq.le]

/-- Finding on the decree of 24 January 2025 (BWBR0050717): the decree treats the loan «voor een
bedrag van € 305.227» as on the market-rate curve, but the exact curve value is € 305.226,41…, so a
debt of € 305.227 is about 59 cents too high and fails the repayment test; € 305.226 passes.

Loan of € 320.000 from 1 March 2020, tested on 30 November 2022 (33 elapsed months), market rate
4,5% a year, so 0,375% a month, term 360 months (art. 3.119c lid 1). The decree rounds up; the
statute has no rounding rule, and «niet meer bedraagt dan» leaves no margin for cents. This uses the
module's readings of x and of the monthly rate as annual rate / 12; with the effective monthly rate
the curve value is about 305.001, so 305.227 and 305.226 both fail. The decree is an approval and may
be more generous than the statute, so this shows only that its rounded figure lies above the
statutory curve. -/
theorem decree_2025_balance_305227_fails_repayment_test :
    verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true = 33 ∧
    305226.41 < maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) ∧
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) < 305226.42 ∧
    ¬ voldoetAanAflossingseis 305227 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) ∧
    voldoetAanAflossingseis 305226 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd
      (verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true) := by
  decide +kernel

/-! ## 4. Room letting (art. 3.114 lid 1) -/

/-- Room-letting proceeds of at most € 6.633 a year pass the amount test of the room-letting
exemption; any amount above it, even one cent, fails it, with no tolerance and no partial
exemption.

`kamerverhuurvrijstelling p2026 r ↔ r ≤ 6.633`; it holds at 6.633 and fails at `6.633 + ε` for every
`ε > 0` (art. 3.114 lid 1: «niet meer bedragen dan € 6.633 per jaar»). This checks the 2026 figure;
what happens when the test fails (the proceeds are then no longer exempt) is not modelled. -/
theorem room_letting_exemption_cliff :
    (∀ r : Euro, kamerverhuurvrijstelling p2026 r ↔ r ≤ 6633) ∧
    kamerverhuurvrijstelling p2026 6633 ∧ ¬ kamerverhuurvrijstelling p2026 6634 ∧
    ∀ ε : Euro, 0 < ε → ¬ kamerverhuurvrijstelling p2026 (6633 + ε) := by
  refine ⟨fun r => by simp [kamerverhuurvrijstelling, p2026], by decide +kernel,
    by decide +kernel, fun ε hε h => ?_⟩
  simp only [kamerverhuurvrijstelling, p2026] at h
  linarith

end NlTax.Theorems.EigenWoning
