import NlTax.Heffingskortingen

/-!
# Tests for the heffingskortingen (tax year 2026, some 2025)

Every check is proved by the kernel (`decide +kernel`). Sources, as keyed in the research notes
`testcases.md` (all accessed 2026-12-19):

* [S3] Belastingdienst, Fiscale informatie 2026, ch. 21 Heffingskortingen (tables, §21.6.3,
  §21.8.2, §21.9.1)
* [S6], [S7] Belastingdienst tables algemene heffingskorting 2026 and arbeidskorting 2026
* [S8], [S22] Belastingdienst, credits for AOW pensioners; Fiscale informatie 2025, ch. 21
* [S10] Rekenvoorschriften voor de geautomatiseerde loonadministratie, January 2026, version 2
* [S12] White month wage-tax table 2026 (annual amounts = 12 × the month amounts)
* [S19] Belastingdienst, Heffingskortingen laten uitbetalen
* [S20] Toelichting C-biljet 2025; [S21] Hoe werken heffingskortingen?
* [S52] Besluit heffingskortingen, Stcrt. 2024, 38558

Exact values are the statute. A rounded official figure is reproduced only through practice
helpers, never in the module: `heleEuroOmhoog` and `heleEuroOmlaag` from `NlTax.Basic`, and the
split rounding of the Rekenvoorschriften below.
-/

namespace NlTax.Heffingskortingen.Tests

/-! ## Practice rounding (not law)

The law has no rounding rule for credits, their split, the cap or the tax due. The Belastingdienst
rounds whole euros in the taxpayer's favour («Rond alle bedragen af op hele euro's. U mag afronden
in uw voordeel.», toelichting C-biljet 2025), and the wage-tax Rekenvoorschriften 2026 §9.2 round
the split factors to five decimals and each part up to whole euros. -/

/-- Rounded half up ("rekenkundig") to `n` decimals. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def rekenkundigAfgerond (n : ℕ) (x : ℚ) : ℚ := (heleEuroRekenkundig (x * 10 ^ n) : ℚ) / 10 ^ n

/-- One part of a credit as the Rekenvoorschriften 2026 §9.2 compute it: the factor rounded half
up to five decimals, times the yearly amount, rounded up to whole euros («rond elk deel naar boven
af op hele euro's»). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def deelAfgerond (factor bedrag : ℚ) : Euro :=
  heleEuroOmhoog (bedrag * rekenkundigAfgerond 5 factor)

/-- A credit percentage split the same way: each part rounded half up to three decimals of a
percent (five decimals of the fraction), then added. This is how the published AOW-age rates
(3,195%, 4,156%, ...) arise. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def percentageDeelAfgerond (factor percentage : ℚ) : ℚ :=
  rekenkundigAfgerond 5 (percentage * rekenkundigAfgerond 5 factor)

/-! ## Algemene heffingskorting 2026, below AOW age [S3] [S6]

Table: t/m 29.736 → 3.115; 29.737 t/m 78.426 → 3.115 − 6,398% × (vi − 29.736); from 78.427 → 0. -/

example : algemeneHeffingskorting p2026 0 = 3115 := by decide +kernel
example : algemeneHeffingskorting p2026 29736 = 3115 := by decide +kernel
example : algemeneHeffingskorting p2026 78427 = 0 := by decide +kernel

/-- Middle row of the table: the statute and the table formula give the same amount. -/
example : algemeneHeffingskorting p2026 50000 = 3115 - pct 6.398 * (50000 - 29736)
    ∧ algemeneHeffingskorting p2026 50000 = 1818.50928 := by decide +kernel

/-- Known gap (error register E19): at 78.426 the table's formula row would give −0,1862; the
statute stops at nil. -/
example : algemeneHeffingskorting p2026 78426 = 0
    ∧ 3115 - pct 6.398 * (78426 - 29736) = -0.1862 := by decide +kernel

/-- The credit reaches nil at exactly 29.736 + 3.115 / 6,398% = 78.423,0897..., before the end of
the table. -/
example : algemeneHeffingskorting p2026 (29736 + 3115 / pct 6.398) = 0
    ∧ 0 < algemeneHeffingskorting p2026 78423 := by decide +kernel

/-! ## Arbeidskorting 2026, below AOW age [S3] [S7]

Table: t/m 11.965 → 8,324% × ai; t/m 25.845 → 996 + 31,009% × (ai − 11.965); t/m 45.592 → 5.300 +
1,950% × (ai − 25.845); t/m 132.920 → 5.685 − 6,510% × (ai − 45.592); from 132.921 → 0. The
statute uses the maxima 996, 5.300 and 5.685 as caps, the table as starting values; where they
differ the statute is tested and the table value noted. -/

example : arbeidskorting p2026 5000 = pct 8.324 * 5000 := by decide +kernel
example : arbeidskorting p2026 11965 = 995.9666 := by decide +kernel
example : arbeidskorting p2026 20000 = 996 + pct 31.009 * (20000 - 11965)
    ∧ arbeidskorting p2026 20000 = 3487.57315 := by decide +kernel
example : arbeidskorting p2026 30000 = 5300 + pct 1.950 * (30000 - 25845)
    ∧ arbeidskorting p2026 30000 = 5381.0225 := by decide +kernel
example : arbeidskorting p2026 60000 = 5685 - pct 6.510 * (60000 - 45592)
    ∧ arbeidskorting p2026 60000 = 4747.0392 := by decide +kernel
example : arbeidskorting p2026 132921 = 0 := by decide +kernel

/-- Known gap (E19): at 25.845 the table gives 5.300,0492, the statute caps at 5.300. -/
example : arbeidskorting p2026 25845 = 5300
    ∧ 996 + pct 31.009 * (25845 - 11965) = 5300.0492 := by decide +kernel

/-- Known gap (E19): at 45.592 the table gives 5.685,0665, the statute caps at 5.685. -/
example : arbeidskorting p2026 45592 = 5685
    ∧ 5300 + pct 1.950 * (45592 - 25845) = 5685.0665 := by decide +kernel

/-- Known gap (E19): at 132.920 the table formula gives −0,0528, the statute gives nil. The
credit is nil from 45.592 + 5.685 / 6,51% = 132.919,19. -/
example : arbeidskorting p2026 132920 = 0
    ∧ 5685 - pct 6.510 * (132920 - 45592) = -0.0528
    ∧ arbeidskorting p2026 (45592 + 5685 / pct 6.51) = 0
    ∧ 0 < arbeidskorting p2026 132919 := by decide +kernel

/-- No arbeidskorting on nil or negative arbeidsinkomen. -/
example : arbeidskorting p2026 0 = 0 ∧ arbeidskorting p2026 (-10000) = 0 := by decide +kernel

/-! ## Inkomensafhankelijke combinatiekorting 2026 [S3]

Table: t/m 6.239 → 0; 6.240 t/m 32.711 → 11,45% × (ai − 6.239); above 32.711 → 3.032. No official
worked example with a euro amount was found. -/

example : inkomensafhankelijkeCombinatiekorting p2026 6239 true = 0 := by decide +kernel
example : inkomensafhankelijkeCombinatiekorting p2026 20000 true = 1575.6345 := by decide +kernel
example : inkomensafhankelijkeCombinatiekorting p2026 40000 true = 3032 := by decide +kernel
example : inkomensafhankelijkeCombinatiekorting p2026 40000 false = 0 := by decide +kernel

/-- Known gap (E19): the table uses the formula row up to and including 32.711 (statute and table
both 3.031,044 there, which rounds up to 3.032) and prints 3.032 above it; from 32.712 to 32.719
the table is up to € 0,84 higher than the statute, which reaches 3.032 only at 32.719,35. -/
example : inkomensafhankelijkeCombinatiekorting p2026 32711 true = 3031.044
    ∧ heleEuroOmhoog (inkomensafhankelijkeCombinatiekorting p2026 32711 true) = 3032
    ∧ inkomensafhankelijkeCombinatiekorting p2026 32719 true = 3031.96
    ∧ inkomensafhankelijkeCombinatiekorting p2026 32720 true = 3032 := by decide +kernel

/-! ## Ouderenkorting, alleenstaande ouderenkorting, jonggehandicaptenkorting 2026 [S3] [S8] -/

example : ouderenkorting p2026 46002 = 2067 := by decide +kernel
example : ouderenkorting p2026 50000 = 1467.3 := by decide +kernel
/-- Phase-out ends at exactly 59.782 (table: t/m 59.782). -/
example : ouderenkorting p2026 59781 = 0.15 ∧ ouderenkorting p2026 59782 = 0 := by decide +kernel
example : alleenstaandeOuderenkorting p2026 true = 540
    ∧ alleenstaandeOuderenkorting p2026 false = 0 := by decide +kernel
/-- Derived from the text: no alleenstaande ouderenkorting before the AOW age is reached, whatever
the input says (art. 8.18 lid 1 with art. 7 lid 1 a AOW); reached during the year, the full 540. -/
example :
    let jong : Persoon := { verzamelinkomen := 20000, arbeidsinkomen := 0,
                            alleenstaandeOuderenkortingRecht := true }
    let oud : Persoon := { jong with aow := .bereiktIn 11 3 }
    (kortingen p2026 jong).alleenstaandeOuderen = 0
    ∧ (kortingen p2026 oud).alleenstaandeOuderen = 540 := by decide +kernel
example : jonggehandicaptenkorting p2026 true = 923 := by decide +kernel
/-- Someone with a Wajong who reached the AOW age by the end of the year has no
jonggehandicaptenkorting (art. 8.16a lid 1), also when the AOW age is reached during the year. -/
example : jonggehandicaptenkortingGeldt true .nietBereikt = true
    ∧ jonggehandicaptenkortingGeldt true (.bereiktIn 6 15) = false
    ∧ jonggehandicaptenkortingGeldt true .bereiktVoorHetJaar = false := by decide +kernel

/-! ## Split percentages [S3] §21.9.1 [S10] [S20] -/

/-- The published combined percentage is 35,75% (17,85% without the AOW premium) in 2026 and
35,82% in 2025. -/
example : gecombineerdHeffingspercentage p2026 = pct 35.75
    ∧ gecombineerdHeffingspercentage p2026 - p2026.premieAow = pct 17.85
    ∧ gecombineerdHeffingspercentage p2025 = pct 35.82 := by decide +kernel

/-- C-biljet 2025 [S20] p. 71-72, in the parts for (qualifying and other) non-residents: the
income-tax share of the total credits is 45,59% for those who reached the AOW age before 2025,
the rounded 8,17/17,92. Checked here for a resident AOW pensioner all year (no AOW premium): the
exact income-tax part is that ratio of the whole credit, also for the ouderenkorting (art. 8.7).
The form's 21,79% for people below AOW age does not equal 8,17/35,82 = 22,81% and is not
reproduced (unexplained in the notes). -/
example :
    let q : Persoon := { verzamelinkomen := 20000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    let deel := p2025.tariefEersteSchijf / (gecombineerdHeffingspercentage p2025 - p2025.premieAow)
    rekenkundigAfgerond 4 deel = 0.4559
    ∧ heffingskortingInkomstenbelasting p2025 (kortingen p2025 q)
      = deel * gecombineerdeHeffingskortingVoorMaximum p2025 q := by decide +kernel

/-- C-biljet 2025 [S20] p. 70 prints the arbeidskorting as three steps of at most 980, 4.240 and
379, together 5.599: the differences between the statutory maxima of onderdelen a, b and c. -/
example : p2025.akMaximumA = 980 ∧ p2025.akMaximumB - p2025.akMaximumA = 4240
    ∧ p2025.akMaximumC - p2025.akMaximumB = 379 ∧ p2025.akMaximumC = 5599 := by decide +kernel

/-! ## AOW-age amounts (T06, T07, T08) [S10] §9.2, p. 22 and 30-31

The statute has no table for AOW pensioners: without AOW premium, the AOW part of the credits with
an AOW part drops out (Wfsv art. 12 lid 1 a), leaving 17,85/35,75 of them. The Rekenvoorschriften
round the two remaining factors (8,10/35,75 and 9,75/35,75) to five decimals and each part up to
whole euros; that practice gives the published amounts, up to 1,48 euro above the statute. -/

/-- T06, statute: the algemene heffingskorting for an AOW pensioner with a low income is
3.115 × 17,85/35,75 = 1.555,3217 (published: 1.556). -/
example :
    let k : Kortingen := ⟨3115, 0, 0, 0, 0, 0, 0⟩
    heffingskortingInkomstenbelasting p2026 k
      + heffingskortingVolksverzekeringen p2026 k (premieplichtIngezetene .bereiktVoorHetJaar)
      = 222411 / 143 := by decide +kernel

/-- T06, practice: 3.115 × 0,22657 up to 706, plus 3.115 × 0,27273 up to 850, is 1.556. The same
two steps give every other published AOW-age amount of the 2026 tables: 498, 2.647 and 2.840 for
the arbeidskorting and 1.514 for the IACK. -/
example :
    let f1 := p2026.tariefEersteSchijf / gecombineerdHeffingspercentage p2026
    let f2 := (p2026.premieAnw + p2026.premieWlz) / gecombineerdHeffingspercentage p2026
    deelAfgerond f1 3115 = 706 ∧ deelAfgerond f2 3115 = 850
    ∧ deelAfgerond f1 996 + deelAfgerond f2 996 = 498
    ∧ deelAfgerond f1 5300 + deelAfgerond f2 5300 = 2647
    ∧ deelAfgerond f1 5685 + deelAfgerond f2 5685 = 2840
    ∧ deelAfgerond f1 3032 + deelAfgerond f2 3032 = 1514 := by decide +kernel

/-- Practice: the published AOW-age percentages 3,195%, 4,156%, 15,483%, 0,974%, 3,250% and
5,717% are the two rounded parts added. -/
example :
    let f1 := p2026.tariefEersteSchijf / gecombineerdHeffingspercentage p2026
    let f2 := (p2026.premieAnw + p2026.premieWlz) / gecombineerdHeffingspercentage p2026
    percentageDeelAfgerond f1 (pct 6.398) + percentageDeelAfgerond f2 (pct 6.398) = pct 3.195
    ∧ percentageDeelAfgerond f1 (pct 8.324) + percentageDeelAfgerond f2 (pct 8.324) = pct 4.156
    ∧ percentageDeelAfgerond f1 (pct 31.009) + percentageDeelAfgerond f2 (pct 31.009) = pct 15.483
    ∧ percentageDeelAfgerond f1 (pct 1.950) + percentageDeelAfgerond f2 (pct 1.950) = pct 0.974
    ∧ percentageDeelAfgerond f1 (pct 6.510) + percentageDeelAfgerond f2 (pct 6.510) = pct 3.250
    ∧ percentageDeelAfgerond f1 (pct 11.45) + percentageDeelAfgerond f2 (pct 11.45) = pct 5.717 := by
  decide +kernel

/-- 2025, practice with the 2025 rates (8,17/35,82): the published AOW-age amounts 1.536, 491,
2.612 and 2.802 [S22]. -/
example :
    let f1 := p2025.tariefEersteSchijf / gecombineerdHeffingspercentage p2025
    let f2 := (p2025.premieAnw + p2025.premieWlz) / gecombineerdHeffingspercentage p2025
    deelAfgerond f1 3068 + deelAfgerond f2 3068 = 1536
    ∧ deelAfgerond f1 980 + deelAfgerond f2 980 = 491
    ∧ deelAfgerond f1 5220 + deelAfgerond f2 5220 = 2612
    ∧ deelAfgerond f1 5599 + deelAfgerond f2 5599 = 2802 := by decide +kernel

/-- T07, statute and practice: 923 without its AOW part is 460,85; the Rekenvoorschriften give
210 + 252 = 462 (their page prints the second factor as 0,27093, a misprint for 0,27273). This is
the arithmetic of the split only: someone to whom the ouderenkorting applies has no
jonggehandicaptenkorting at all (art. 8.16a lid 1). -/
example :
    let k : Kortingen := ⟨0, 0, 0, 923, 0, 0, 0⟩
    let f1 := p2026.tariefEersteSchijf / gecombineerdHeffingspercentage p2026
    let f2 := (p2026.premieAnw + p2026.premieWlz) / gecombineerdHeffingspercentage p2026
    heffingskortingInkomstenbelasting p2026 k + heffingskortingVolksverzekeringen p2026 k ⟨0, 1, 1⟩
      = 25347 / 55
    ∧ deelAfgerond f1 923 = 210 ∧ deelAfgerond f2 923 = 252 := by decide +kernel

/-- T08: ouderenkorting and alleenstaande ouderenkorting at AOW age in the Rekenvoorschriften
situation CI (premium-liable for AOW and Anw, not for the Wlz; at AOW age there is no AOW part, so
the Anw part is the only premium part). Their factors use 17,85 as denominator (art. 8.7).
Statute: 2.067 → 949,546 and 540 → 248,067. Practice (factors 0,45378 and 0,00560, parts up):
938 + 12 = 950 and 246 + 4 = 250. -/
example :
    let ouk : Kortingen := ⟨0, 0, 0, 0, 2067, 0, 0⟩
    let aok : Kortingen := ⟨0, 0, 0, 0, 0, 540, 0⟩
    let noemer := gecombineerdHeffingspercentage p2026 - p2026.premieAow
    let f1 := p2026.tariefEersteSchijf / noemer
    let f2 := p2026.premieAnw / noemer
    heffingskortingInkomstenbelasting p2026 ouk
        + heffingskortingVolksverzekeringen p2026 ouk ⟨0, 1, 0⟩ = 112996 / 119
    ∧ heffingskortingInkomstenbelasting p2026 aok
        + heffingskortingVolksverzekeringen p2026 aok ⟨0, 1, 0⟩ = 29520 / 119
    ∧ deelAfgerond f1 2067 = 938 ∧ deelAfgerond f2 2067 = 12
    ∧ deelAfgerond f1 540 = 246 ∧ deelAfgerond f2 540 = 4 := by decide +kernel

/-- T09 [S3] §21.9.1: arbeidskorting 184, taxed all year, premium-liable 4 of the 12 months
(120/360 = 1/3). Statute: 41,69 + 47,44 = 89,13. Published: 42 + 48 = 90, which is each part
rounded up. The page's intermediate "27,65/35,75 × € 184 = € 142" is rounded down (exact 142,31),
so the official rounding is not one consistent rule; only the result is reproduced. -/
example :
    let k : Kortingen := ⟨0, 184, 0, 0, 0, 0, 0⟩
    let ib := heffingskortingInkomstenbelasting p2026 k
    let vv := heffingskortingVolksverzekeringen p2026 k ⟨120 / 360, 120 / 360, 120 / 360⟩
    ib = 29808 / 715 ∧ vv = 101752 / 2145
    ∧ heleEuroOmhoog ib = 42 ∧ heleEuroOmhoog vv = 48
    ∧ heleEuroOmhoog ib + heleEuroOmhoog vv = 90 := by decide +kernel

/-! ## Year of reaching the AOW age (no official example found)

Derived from the text, not official. AOW age reached on 15 June 2026: reading (a) used by the
model counts 5 × 30 + 14 = 164 of 360 days; reading (b), by months like the premium, 5/12. On the
full algemene heffingskorting the difference is € 60,65. -/

example : premieplichtAowFractie (.bereiktIn 6 15) = 164 / 360
    ∧ premieplichtAowFractieMaandlezing (.bereiktIn 6 15) = 5 / 12
    ∧ premieplichtAowFractie (.bereiktIn 1 1) = 0
    ∧ premieplichtAowFractie (.bereiktIn 12 31) = 1
    ∧ premieplichtAowFractie .nietBereikt = 1 := by decide +kernel

/-- A pensioner from 15 June with verzamelinkomen 20.000 and no work: algemene heffingskorting
2.265,84 plus the full ouderenkorting 2.067, no jonggehandicaptenkorting despite a Wajong. -/
example :
    let q : Persoon := { verzamelinkomen := 20000, arbeidsinkomen := 0, aow := .bereiktIn 6 15,
                         wajong := true }
    gecombineerdeHeffingskortingVoorMaximum p2026 q = 14580692 / 6435 + 2067
    ∧ 3115 * pct 17.90 / pct 35.75 * (164 / 360 - 5 / 12) = 780619 / 12870 := by decide +kernel

/-- An AOW pensioner all year with verzamelinkomen 20.000: 1.555,32 plus the ouderenkorting. -/
example :
    gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := 20000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = 222411 / 143 + 2067 := by decide +kernel

/-! ## Art. 8.9, lower-earning partner (T10) -/

/-- T10 [S20] p. 60, fictitious amounts, structure only: own levy 1.462, credit 3.070 (all
algemene heffingskorting), partner's levy 13.430 and credit 7.068: increase 1.608. The source
writes "€ 1.462 min € 3.070" and adds the partner's credits 1.536 + 5.599 to 7.068 (7.135); the
printed 7.068 is used here. -/
example : verhogingMinstverdienendePartner true true 3070 3070 1462 13430 7068 0 = 1608 := by
  decide +kernel

/-- [S3] §21.8.2, 2026: born 20 December 1962, no income, partner with enough tax: € 3.115.
Born in 1963 or later: nothing [S19]. -/
example :
    let q : Persoon := { verzamelinkomen := 0, arbeidsinkomen := 0 }
    let k := gecombineerdeHeffingskortingVoorMaximum p2026 q
    verhogingMinstverdienendePartner true true (toetsniveau p2026 q) k 0 20000 5000 0 = 3115
    ∧ verhogingMinstverdienendePartner false true (toetsniveau p2026 q) k 0 20000 5000 0 = 0 := by
  decide +kernel

/-- The increase needs art. 8.8 to cut the credit: an AOW pensioner with verzamelinkomen 70.000,
no work and own levy 1.000 has a credit of 269,08 (no ouderenkorting left), below the art. 8.10
amount 538,91, but the levy does not cap it, so nothing is paid out (derived, not official). -/
example :
    let q : Persoon := { verzamelinkomen := 70000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    let k := gecombineerdeHeffingskortingVoorMaximum p2026 q
    k < toetsniveau p2026 q ∧ k < 1000
    ∧ verhogingMinstverdienendePartner true true (toetsniveau p2026 q) k 1000 20000 5000 0 = 0 := by
  decide +kernel

/-- Derived, not official: the consequence of toetsniveau reading (i) noted at `toetsniveau`. The
same pensioner with a levy of only 100 has the capped credit raised to the full art. 8.10 amount
538,91, above his own uncapped credit 269,08; under reading (ii) it is raised to 269,08. -/
example :
    let q : Persoon := { verzamelinkomen := 70000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    let k := gecombineerdeHeffingskortingVoorMaximum p2026 q
    let v := verhogingMinstverdienendePartner true true (toetsniveau p2026 q) k 100 20000 5000 0
    let v' := verhogingMinstverdienendePartner true true (toetsniveauZonderAowDeel p2026 q) k 100
      20000 5000 0
    100 + v = 538.90928 ∧ k < 100 + v ∧ 100 + v' = k := by
  decide +kernel

/-- T11 [S21], fictitious amounts, structure only: tax 9.370 minus credits 5.924 is 3.446. -/
example : verschuldigdeInkomstenbelasting 9370 5924 0 0 = 3446 := by decide +kernel

/-! ## Who gets the IACK (T12, T13, T14) [S3] §21.6.3

P has a child of 10 in the household all year and arbeidsinkomen 25.000; B earns 40.000, C 20.000.
The statute-only answer uses `iackRecht`, the official one adds the policy approval for
partnerships shorter than six months (`iackRechtMetGoedkeuring`). -/

/-- T12: C is P's partner from 1 August (5 months) and lives there too. Official: P gets it, C
does not (the child is in C's household only five months). The statute alone gives P nothing,
because P has a partner with a lower income. -/
example :
    iackRecht p2026 25000 true [⟨20000, false, true⟩] = false
    ∧ iackRechtMetGoedkeuring p2026 25000 true [⟨20000, false, true⟩] = true
    ∧ iackRecht p2026 20000 false [⟨25000, false, true⟩] = false := by decide +kernel

/-- T13: B is P's partner until 1 July, C from 1 July (six months each, so no short partnership).
Official: only C gets it. C's household has the child for six months. -/
example :
    iackRechtMetGoedkeuring p2026 25000 true [⟨40000, false, false⟩, ⟨20000, false, false⟩] = false
    ∧ iackRecht p2026 40000 true [⟨25000, false, false⟩] = false
    ∧ iackRecht p2026 20000 true [⟨25000, false, false⟩] = true := by decide +kernel

/-- T14: B until 1 July, C from 1 October (three months). Official: only P gets it, because only
the partnership with B counts. The statute alone (lower than every partner) gives P nothing. -/
example :
    iackRecht p2026 25000 true [⟨40000, false, false⟩, ⟨20000, false, true⟩] = false
    ∧ iackRechtMetGoedkeuring p2026 25000 true [⟨40000, false, false⟩, ⟨20000, false, true⟩] = true
    ∧ iackRecht p2026 40000 true [⟨25000, false, false⟩] = false
    ∧ iackRecht p2026 20000 false [⟨25000, false, true⟩] = false := by decide +kernel

/-- Art. 8.14a lid 3: with equal arbeidsinkomen only the older partner gets it. -/
example :
    iackRecht p2026 30000 true [⟨30000, true, false⟩] = true
    ∧ iackRecht p2026 30000 true [⟨30000, false, false⟩] = false := by decide +kernel

/-! ## Wage-tax table 2026 as an extra check [S10] [S12]

The wage-tax table is not the statute: it rounds to whole euros and has its own levy formula.
Below AOW age, its two outputs per row (credited arbeidskorting, levy after credits) come out
exactly when the statutory algemene heffingskorting and arbeidskorting are rounded up to whole
euros. Checked for all 2.465 rows outside Lean (`(working notes, not published)`) and
by the kernel for the rows below; `x1` is the table's levy before credits, taken as given. Rows
where both outputs are 0 do not pin the credits down. The AOW-age groups use rounded, non-statutory
parameters (1.556, 3,195%, ...) and are left out. -/

/-- The table's credits for one row, from the statutory credits rounded up (practice): the
credited arbeidskorting is at most what is left of the levy after the algemene heffingskorting,
and the levy after credits is `x1 − min x1 (⌈AHK⌉ + ⌈AK⌉)`. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst (Rekenvoorschriften 2026), alleen voor tests"]
def loonbelastingtabelRij (L x1 : ℚ) : ℚ × ℚ :=
  let ahk : ℚ := heleEuroOmhoog (algemeneHeffingskorting p2026 L)
  let ak : ℚ := heleEuroOmhoog (arbeidskorting p2026 L)
  (min ak (max 0 (x1 - ahk)), x1 - min x1 (ahk + ak))

example : loonbelastingtabelRij 8694 3108 = (0, 0) := by decide +kernel
example : loonbelastingtabelRij 8748 3127 = (12, 0) := by decide +kernel
example : loonbelastingtabelRij 11934 4266 = (994, 157) := by decide +kernel
example : loonbelastingtabelRij 11988 4285 = (1004, 166) := by decide +kernel
example : loonbelastingtabelRij 19980 7142 = (3482, 545) := by decide +kernel
example : loonbelastingtabelRij 25812 9227 = (5290, 822) := by decide +kernel
example : loonbelastingtabelRij 25866 9247 = (5301, 831) := by decide +kernel
example : loonbelastingtabelRij 29754 10637 = (5377, 2146) := by decide +kernel
example : loonbelastingtabelRij 38880 13899 = (5555, 5814) := by decide +kernel
example : loonbelastingtabelRij 45576 16413 = (5685, 8626) := by decide +kernel
example : loonbelastingtabelRij 45630 16434 = (5683, 8652) := by decide +kernel
example : loonbelastingtabelRij 50004 18077 = (5398, 10860) := by decide +kernel
example : loonbelastingtabelRij 59778 21748 = (4762, 15793) := by decide +kernel
example : loonbelastingtabelRij 78408 28745 = (3549, 25195) := by decide +kernel
example : loonbelastingtabelRij 78462 28769 = (3546, 25223) := by decide +kernel
example : loonbelastingtabelRij 100008 39435 = (2143, 37292) := by decide +kernel
example : loonbelastingtabelRij 120042 49351 = (839, 48512) := by decide +kernel
example : loonbelastingtabelRij 132894 55713 = (2, 55711) := by decide +kernel
example : loonbelastingtabelRij 133110 55820 = (0, 55820) := by decide +kernel

/-! ## Levy minus credits, below AOW age (derived, not official)

A single wage earner below AOW age with no deductions. `heffing` is the exact box 1 tax plus
premium for that income (computed in the notes, heffingskortingen.md §11, from art. 2.10 and Wfsv
art. 10), taken here as given. -/

example :
    (∀ y ∈ [(0 : ℚ), 5000, 11357], verschuldigd p2026 ⟨y, y, .nietBereikt, false, false, false, 0,
        premieplichtIngezetene .nietBereikt⟩ (pct 35.75 * y) = 0)
    ∧ verschuldigd p2026 { verzamelinkomen := 11358, arbeidsinkomen := 11358 } (pct 35.75 * 11358)
        = 1127 / 25000
    ∧ verschuldigd p2026 { verzamelinkomen := 20000, arbeidsinkomen := 20000 } 7150
        = 547.42685
    ∧ verschuldigd p2026 { verzamelinkomen := 45592, arbeidsinkomen := 45592 } 16420.0499
        = 8634.51678
    ∧ verschuldigd p2026 { verzamelinkomen := 60000, arbeidsinkomen := 60000 } 21831.6947
        = 15905.94622
    ∧ verschuldigd p2026 { verzamelinkomen := 132920, arbeidsinkomen := 132920 } 55726.6795
        = 55726.6795 := by decide +kernel

/-- The same person with a child that gives right to the IACK: at 20.000 the credits (8.178) are
larger than the levy (7.150), so nothing is due (derived). -/
example :
    let recht := iackRecht p2026 20000 true []
    verschuldigd p2026 { verzamelinkomen := 20000, arbeidsinkomen := 20000, iackRecht := recht }
      7150 = 0 := by decide +kernel

/-- Published income limits [S3] §21.8: with a box 1 income that «lager is dan € 11.365» one pays
«geen of weinig belasting»; a partner who gets only the algemene heffingskorting and the
arbeidskorting has an «inkomensgrens» of «€ 32.167» (read here as: the income from which he owes
the 3.115 that can be paid out). Both are read for a wage earner below AOW age with no other
credits. Statute (derived, not official): nothing is due up to 11.357,84, and 3.115 is due from
32.162,13. No stated rule gives the published numbers. With the levy rounded down and each
credit rounded up (practice), 11.365 and 32.167 are the last whole-euro incomes with at most 0,
respectively 3.115, due (scan in `(working notes, not published)`), but the
same rounding already gives € 1 of tax at 11.363 and the full 3.115 at 32.166: consistent with
the figures, not an explanation of them. -/
example :
    let exact := fun y : ℚ => verschuldigd p2026 { verzamelinkomen := y, arbeidsinkomen := y }
      (gecombineerdHeffingspercentage p2026 * y)
    let praktijk := fun y : ℚ => heleEuroOmlaag (gecombineerdHeffingspercentage p2026 * y)
      - heleEuroOmhoog (algemeneHeffingskorting p2026 y)
      - heleEuroOmhoog (arbeidskorting p2026 y)
    exact 11357 = 0 ∧ 0 < exact 11358 ∧ praktijk 11365 = 0 ∧ praktijk 11366 = 1
    ∧ praktijk 11363 = 1 ∧ praktijk 11364 = 1
    ∧ exact 32162 < 3115 ∧ 3115 < exact 32163 ∧ praktijk 32167 = 3115 ∧ praktijk 32168 = 3116
    ∧ praktijk 32166 = 3115 ∧ praktijk 32165 = 3114 := by
  decide +kernel

/-- Income tax and premium computed separately (art. 2.7 and Wfsv art. 9) add up to the total
(derived, not official; the total is the 547,42685 of heffingskortingen.md §11): wage 20.000,
income tax 1.620 and premium 5.530, credits split 8,10/35,75 and 27,65/35,75. -/
example :
    let k := kortingen p2026 { verzamelinkomen := 20000, arbeidsinkomen := 20000 }
    let ib := heffingskortingInkomstenbelasting p2026 k
    let vv := heffingskortingVolksverzekeringen p2026 k ⟨1, 1, 1⟩
    verschuldigdeInkomstenbelasting 1620 ib 5530 vv + verschuldigdePremie 5530 vv 1620 ib
      = 547.42685 := by decide +kernel

end NlTax.Heffingskortingen.Tests
