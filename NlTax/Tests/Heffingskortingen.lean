import NlTax.Heffingskortingen
import NlTax.Inkomstenbelasting

/-!
# Tests for the heffingskortingen (tax years 2026 and 2027, some 2025 and four court cases)

Every check is proved by the kernel (`decide +kernel`). Exact values are the statute. A rounded
official figure is reproduced only with the practice helpers `heleEuroOmhoog` and `heleEuroOmlaag`
of `NlTax.Basic` and the split rounding of the Rekenvoorschriften below; the law orders no rounding
of credits. "Derived" marks a check that follows from the statute but has no official example.

Sources (accessed 19 December 2026 unless a date is given)
* Fiscale informatie 2026 and 2025, hoofdstuk 21 Heffingskortingen, Belastingdienst.
  https://www.belastingdienst.nl/wps/wcm/connect/fisin/fisin2026/heffingskortingen
* Tabel algemene heffingskorting 2026 and Tabel arbeidskorting 2026, Belastingdienst.
* Heffingskortingen voor AOW-gerechtigden; Heffingskortingen laten uitbetalen; Hoe werken
  heffingskortingen?, Belastingdienst.
* Rekenvoorschriften voor de geautomatiseerde loonadministratie, januari 2026, versie 2
  (lh991z62fd), Belastingdienst.
* Witte maandloontabel 2026, Nederland, standaard, Belastingdienst.
* Toelichting C-biljet 2025 (IB 316 - 1T51FD), Belastingdienst.
* For 2027, accessed 24 December 2026: Fiscale informatie 2027, hoofdstuk 21; the tables algemene
  heffingskorting, arbeidskorting and inkomensafhankelijke combinatiekorting 2027; and Voorlopige
  aanslag 2027: gebruikte tarieven en heffingskortingen, Belastingdienst.
* Besluit heffingskortingen, Stcrt. 2024, 38558.
* Hof Arnhem-Leeuwarden 11 May 2021, ECLI:NL:GHARL:2021:4512, and 20 February 2024,
  ECLI:NL:GHARL:2024:1290; Rechtbank Noord-Nederland 29 August 2023, ECLI:NL:RBNNE:2023:3585;
  Rechtbank Zeeland-West-Brabant 18 September 2025, ECLI:NL:RBZWB:2025:6274.

Official figures of 2027 the law does not give
* Fiscale informatie 2027 §21.3.1 starts the third row of the arbeidskorting at «€ 5.500». Art. 8.11
  lid 2 b says € 5.400, as the table arbeidskorting 2027 does.
* The table of the IACK and Fiscale informatie 2027 §21.6.2 end the build-up at € 31.891 and print
  € 1.465 at AOW age. Both fit a maximum of € 2.926, not the € 2.927 they print.
* The table algemene heffingskorting 2027 has «€ 80.919» for AOW age, a misprint for € 80.819.
* The income limits «€ 11.480», «€ 32.714» and «€ 37.090» of Fiscale informatie 2027 §21.8 lie a few
  euros above what the statute gives, as those of 2026 do.
-/

namespace NlTax.Heffingskortingen.Tests

/-! ## Practice rounding (not law)

The Belastingdienst rounds whole euros in the taxpayer's favour («Rond alle bedragen af op hele
euro's. U mag afronden in uw voordeel.», toelichting C-biljet 2025), and the wage-tax
Rekenvoorschriften 2026 §9.2 round the split factors to five decimals and each part up to whole
euros. -/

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

/-! ## Algemene heffingskorting 2026, below AOW age (Fiscale informatie 2026, tabel)

Table: t/m 29.736 → 3.115; 29.737 t/m 78.426 → 3.115 − 6,398% × (vi − 29.736); from 78.427 → 0. -/

example : algemeneHeffingskorting p2026 0 = 3115 := by decide +kernel
example : algemeneHeffingskorting p2026 29736 = 3115 := by decide +kernel
example : algemeneHeffingskorting p2026 78427 = 0 := by decide +kernel

/-- Middle row of the table: the statute and the table formula give the same amount. -/
example : algemeneHeffingskorting p2026 50000 = 3115 - pct 6.398 * (50000 - 29736)
    ∧ algemeneHeffingskorting p2026 50000 = 1818.50928 := by decide +kernel

/-- The table's formula row would give −0,1862 at 78.426; the statute stops at nil. -/
example : algemeneHeffingskorting p2026 78426 = 0
    ∧ 3115 - pct 6.398 * (78426 - 29736) = -0.1862 := by decide +kernel

/-- The credit reaches nil at exactly 29.736 + 3.115 / 6,398% = 78.423,0897..., before the end of
the table. -/
example : algemeneHeffingskorting p2026 (29736 + 3115 / pct 6.398) = 0
    ∧ 0 < algemeneHeffingskorting p2026 78423 := by decide +kernel

/-- 2027. Table: t/m 30.910 → 3.164; 30.911 t/m 80.819 → 3.164 − 6,340% × (vi − 30.910); from
80.820 → 0. The credit reaches nil at exactly 30.910 + 3.164 / 6,340% = 80.815,3627... -/
example : algemeneHeffingskorting p2027 30910 = 3164
    ∧ algemeneHeffingskorting p2027 50000 = 3164 - pct 6.340 * (50000 - 30910)
    ∧ algemeneHeffingskorting p2027 (30910 + 3164 / pct 6.340) = 0
    ∧ 0 < algemeneHeffingskorting p2027 80815 := by decide +kernel

/-! ## Arbeidskorting 2026, below AOW age (Fiscale informatie 2026, tabel)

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

/-- Known gap: at 25.845 the table gives 5.300,0492, the statute caps at 5.300. -/
example : arbeidskorting p2026 25845 = 5300
    ∧ 996 + pct 31.009 * (25845 - 11965) = 5300.0492 := by decide +kernel

/-- Known gap: at 45.592 the table gives 5.685,0665, the statute caps at 5.685. -/
example : arbeidskorting p2026 45592 = 5685
    ∧ 5300 + pct 1.950 * (45592 - 25845) = 5685.0665 := by decide +kernel

/-- Known gap: at 132.920 the table formula gives −0,0528, the statute gives nil. The
credit is nil from 45.592 + 5.685 / 6,51% = 132.919,19. -/
example : arbeidskorting p2026 132920 = 0
    ∧ 5685 - pct 6.510 * (132920 - 45592) = -0.0528
    ∧ arbeidskorting p2026 (45592 + 5685 / pct 6.51) = 0
    ∧ 0 < arbeidskorting p2026 132919 := by decide +kernel

/-- 2027. Table: t/m 12.438 → 8,273% × ai; t/m 26.865 → 1.029 + 30,297% × (ai − 12.438); t/m
47.784 → 5.400 + 1,869% × (ai − 26.865); t/m 136.740 → 5.791 − 6,510% × (ai − 47.784); from 136.741
→ 0. The credit reaches nil at exactly 47.784 + 5.791 / 6,51% = 136.739,4531... -/
example : arbeidskorting p2027 5000 = pct 8.273 * 5000
    ∧ arbeidskorting p2027 20000 = 1029 + pct 30.297 * (20000 - 12438)
    ∧ arbeidskorting p2027 30000 = 5400 + pct 1.869 * (30000 - 26865)
    ∧ arbeidskorting p2027 60000 = 5791 - pct 6.510 * (60000 - 47784)
    ∧ arbeidskorting p2027 (47784 + 5791 / pct 6.51) = 0
    ∧ 0 < arbeidskorting p2027 136739 := by decide +kernel

/-- At 47.784 the build-up of 2027 ends at 5.790,98, two cents short of the printed maximum of
5.791, and from there the credit falls. Rounded up it is the 5.791. -/
example : arbeidskorting p2027 47784 = 5790.97611
    ∧ heleEuroOmhoog (arbeidskorting p2027 47784) = 5791
    ∧ arbeidskorting p2027 47785 = 5790.9297 := by decide +kernel

/-- No arbeidskorting on nil or negative arbeidsinkomen. -/
example : arbeidskorting p2026 0 = 0 ∧ arbeidskorting p2026 (-10000) = 0 := by decide +kernel

/-! ## Inkomensafhankelijke combinatiekorting 2026 (Fiscale informatie 2026, tabel)

Table: t/m 6.239 → 0; 6.240 t/m 32.711 → 11,45% × (ai − 6.239); above 32.711 → 3.032. No official
worked example with a euro amount was found. -/

example : inkomensafhankelijkeCombinatiekorting p2026 6239 true = 0 := by decide +kernel
example : inkomensafhankelijkeCombinatiekorting p2026 20000 true = 1575.6345 := by decide +kernel
example : inkomensafhankelijkeCombinatiekorting p2026 40000 true = 3032 := by decide +kernel
example : inkomensafhankelijkeCombinatiekorting p2026 40000 false = 0 := by decide +kernel

/-- Known gap: the table uses the formula row up to and including 32.711 (statute and table
both 3.031,044 there, which rounds up to 3.032) and prints 3.032 above it; from 32.712 to 32.719
the table is up to € 0,84 higher than the statute, which reaches 3.032 only at 32.719,35. -/
example : inkomensafhankelijkeCombinatiekorting p2026 32711 true = 3031.044
    ∧ heleEuroOmhoog (inkomensafhankelijkeCombinatiekorting p2026 32711 true) = 3032
    ∧ inkomensafhankelijkeCombinatiekorting p2026 32719 true = 3031.96
    ∧ inkomensafhankelijkeCombinatiekorting p2026 32720 true = 3032 := by decide +kernel

/-- 2027: nothing t/m 6.336, then 11,45% above it, and 2.927 from 31.899,32. The page on the
voorlopige aanslag 2027 prints «vanaf € 31.899». Not reproduced: the table of 2027 gives 2.927 from
31.891, where the statute gives 2.926,05. That limit fits a maximum of 3.079 − 153 = 2.926 (see
`p2027`), which is reached at 31.890,59. -/
example : inkomensafhankelijkeCombinatiekorting p2027 6336 true = 0
    ∧ inkomensafhankelijkeCombinatiekorting p2027 20000 true = 1564.528
    ∧ inkomensafhankelijkeCombinatiekorting p2027 31891 true = 2926.0475
    ∧ inkomensafhankelijkeCombinatiekorting p2027 31899 true = 2926.9635
    ∧ inkomensafhankelijkeCombinatiekorting p2027 31900 true = 2927
    ∧ ⌈6336 + 2926 / pct 11.45⌉ = 31891 := by decide +kernel

/-! ## Ouderenkorting, alleenstaande ouderenkorting, jonggehandicaptenkorting 2026

From Fiscale informatie 2026 and "Heffingskortingen voor AOW-gerechtigden". -/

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
    let oud : Persoon := { jong with aow := .bereiktIn 10 }
    (kortingen p2026 jong).alleenstaandeOuderen = 0
    ∧ (kortingen p2026 oud).alleenstaandeOuderen = 540 := by decide +kernel
example : jonggehandicaptenkorting p2026 true = 923 := by decide +kernel
/-- 2027: ouderenkorting 2.100 t/m 46.718 and nil from exactly 60.718, alleenstaande ouderenkorting
549, jonggehandicaptenkorting 938 (Fiscale informatie 2027 §21.4 and §21.5). -/
example : ouderenkorting p2027 46718 = 2100
    ∧ ouderenkorting p2027 60717 = 0.15 ∧ ouderenkorting p2027 60718 = 0
    ∧ alleenstaandeOuderenkorting p2027 true = 549
    ∧ jonggehandicaptenkorting p2027 true = 938 := by decide +kernel
/-- Someone with a Wajong who reached the AOW age by the end of the year has no
jonggehandicaptenkorting (art. 8.16a lid 1), also when the AOW age is reached during the year. -/
example : jonggehandicaptenkortingGeldt true .nietBereikt = true
    ∧ jonggehandicaptenkortingGeldt true (.bereiktIn 5) = false
    ∧ jonggehandicaptenkortingGeldt true .bereiktVoorHetJaar = false := by decide +kernel

/-! ## Split percentages (Fiscale informatie 2026 §21.9.1) -/

/-- The published combined percentage is 35,75% (17,85% without the AOW premium) in 2026, 35,82%
in 2025 and 35,84% (17,94%) in 2027. -/
example : gecombineerdHeffingspercentage p2026 = pct 35.75
    ∧ gecombineerdHeffingspercentage p2026 - p2026.premieAow = pct 17.85
    ∧ gecombineerdHeffingspercentage p2025 = pct 35.82
    ∧ gecombineerdHeffingspercentage p2027 = pct 35.84
    ∧ gecombineerdHeffingspercentage p2027 - p2027.premieAow = pct 17.94 := by decide +kernel

/-- Toelichting C-biljet 2025, p. 71-72, in the parts for (qualifying and other) non-residents: the
income-tax share of the total credits is 45,59% for those who reached the AOW age before 2025,
the rounded 8,17/17,92. Checked here for a resident AOW pensioner all year (no AOW premium): the
exact income-tax part is that ratio of the whole credit, also for the ouderenkorting (art. 8.7).
The form's 21,79% for people below AOW age does not equal 8,17/35,82 = 22,81% and is not
reproduced (no explanation found). -/
example :
    let q : Persoon := { verzamelinkomen := 20000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    let deel := p2025.tariefEersteSchijf / (gecombineerdHeffingspercentage p2025 - p2025.premieAow)
    rekenkundigAfgerond 4 deel = 0.4559
    ∧ heffingskortingInkomstenbelasting p2025 (kortingen p2025 q)
      = deel * gecombineerdeHeffingskortingVoorMaximum p2025 q := by decide +kernel

/-- Toelichting C-biljet 2025, p. 70, prints the arbeidskorting as three steps of at most 980, 4.240
and 379, together 5.599: the differences between the statutory maxima of onderdelen a, b and c. -/
example : p2025.akMaximumA = 980 ∧ p2025.akMaximumB - p2025.akMaximumA = 4240
    ∧ p2025.akMaximumC - p2025.akMaximumB = 379 ∧ p2025.akMaximumC = 5599 := by decide +kernel

/-! ## AOW-age amounts (Rekenvoorschriften 2026 §9.2, p. 22 and 30-31)

The statute has no table for AOW pensioners: without AOW premium, the AOW part of the credits with
an AOW part drops out (Wfsv art. 12 lid 1 a), leaving 17,85/35,75 of them. The Rekenvoorschriften
round the two remaining factors (8,10/35,75 and 9,75/35,75) to five decimals and each part up to
whole euros; that practice gives the published amounts, up to 1,48 euro above the statute. -/

/-- Statute: the algemene heffingskorting for an AOW pensioner with a low income is
3.115 × 17,85/35,75 = 1.555,3217 (published: 1.556). -/
example :
    let k : Kortingen := ⟨3115, 0, 0, 0, 0, 0, 0⟩
    heffingskortingInkomstenbelasting p2026 k
      + heffingskortingVolksverzekeringen p2026 k (premieplichtIngezetene .bereiktVoorHetJaar)
      = 222411 / 143 := by decide +kernel

/-- Practice: 3.115 × 0,22657 up to 706, plus 3.115 × 0,27273 up to 850, is 1.556. The same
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
    ∧ percentageDeelAfgerond f1 (pct 11.45) + percentageDeelAfgerond f2 (pct 11.45)
      = pct 5.717 := by
  decide +kernel

/-- 2025, practice with the 2025 rates (8,17/35,82): the published AOW-age amounts 1.536, 491,
2.612 and 2.802 (Fiscale informatie 2025). -/
example :
    let f1 := p2025.tariefEersteSchijf / gecombineerdHeffingspercentage p2025
    let f2 := (p2025.premieAnw + p2025.premieWlz) / gecombineerdHeffingspercentage p2025
    deelAfgerond f1 3068 + deelAfgerond f2 3068 = 1536
    ∧ deelAfgerond f1 980 + deelAfgerond f2 980 = 491
    ∧ deelAfgerond f1 5220 + deelAfgerond f2 5220 = 2612
    ∧ deelAfgerond f1 5599 + deelAfgerond f2 5599 = 2802 := by decide +kernel

/-- 2027, practice with the 2027 rates (8,19/35,84): the published AOW-age amounts 1.585, 516, 2.705
and 2.900 and the percentages 3,174%, 4,142%, 15,165%, 0,935%, 3,259% and 5,732% (the tables of 2027
and Fiscale informatie 2027 §21.2, §21.3 and §21.6). Not reproduced: the 1.465 of the IACK. The same
steps make 1.466 of a maximum of 2.927, and 1.465 of one of 2.926. -/
example :
    let f1 := p2027.tariefEersteSchijf / gecombineerdHeffingspercentage p2027
    let f2 := (p2027.premieAnw + p2027.premieWlz) / gecombineerdHeffingspercentage p2027
    deelAfgerond f1 3164 + deelAfgerond f2 3164 = 1585
    ∧ deelAfgerond f1 1029 + deelAfgerond f2 1029 = 516
    ∧ deelAfgerond f1 5400 + deelAfgerond f2 5400 = 2705
    ∧ deelAfgerond f1 5791 + deelAfgerond f2 5791 = 2900
    ∧ deelAfgerond f1 2927 + deelAfgerond f2 2927 = 1466
    ∧ deelAfgerond f1 2926 + deelAfgerond f2 2926 = 1465
    ∧ [pct 6.340, pct 8.273, pct 30.297, pct 1.869, pct 6.510, pct 11.45].map
        (fun q => percentageDeelAfgerond f1 q + percentageDeelAfgerond f2 q)
      = [3.174, 4.142, 15.165, 0.935, 3.259, 5.732].map pct := by decide +kernel

/-- Statute and practice: 923 without its AOW part is 460,85; the Rekenvoorschriften give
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

/-- Ouderenkorting and alleenstaande ouderenkorting at AOW age in the Rekenvoorschriften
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

/-- Fiscale informatie 2026 §21.9.1: arbeidskorting 184, taxed all year, premium-liable 4 of the 12
months (120/360 = 1/3). Statute: 41,69 + 47,44 = 89,13. Published: 42 + 48 = 90, which is each part
rounded up. The page's intermediate "27,65/35,75 × € 184 = € 142" is rounded down (exact 142,31), so
the official rounding is not one consistent rule; only the result is reproduced. -/
example :
    let k : Kortingen := ⟨0, 184, 0, 0, 0, 0, 0⟩
    let ib := heffingskortingInkomstenbelasting p2026 k
    let vv := heffingskortingVolksverzekeringen p2026 k ⟨120 / 360, 120 / 360, 120 / 360⟩
    ib = 29808 / 715 ∧ vv = 101752 / 2145
    ∧ heleEuroOmhoog ib = 42 ∧ heleEuroOmhoog vv = 48
    ∧ heleEuroOmhoog ib + heleEuroOmhoog vv = 90 := by decide +kernel

/-- Fiscale informatie 2027 §21.9.1, the same case with the rates of 2027, again published as
42 + 48 = 90. Statute: 42,05 + 47,32 = 89,37. Each part rounded up would now be 43 + 48 = 91: the
page rounds the first part to the nearest euro. -/
example :
    let k : Kortingen := ⟨0, 184, 0, 0, 0, 0, 0⟩
    let ib := heffingskortingInkomstenbelasting p2027 k
    let vv := heffingskortingVolksverzekeringen p2027 k ⟨120 / 360, 120 / 360, 120 / 360⟩
    ib = 2691 / 64 ∧ vv = 9085 / 192
    ∧ heleEuroRekenkundig ib = 42 ∧ heleEuroOmhoog ib = 43 ∧ heleEuroOmhoog vv = 48 := by
  decide +kernel

/-! ## Year of reaching the AOW age

Premieplicht for the AOW ends on the first day of the month in which the AOW age is reached (Wfsv
art. 10 lid 2), so `.bereiktIn 5` (June) has 5 of 12 months, 150 of 360 days. -/

example : premieplichtAowFractie (.bereiktIn 5) = 150 / 360
    ∧ premieplichtAowFractie (.bereiktIn 0) = 0
    ∧ premieplichtAowFractie (.bereiktIn 11) = 11 / 12
    ∧ premieplichtAowFractie .nietBereikt = 1
    ∧ premieplichtAowFractie .bereiktVoorHetJaar = 0 := by decide +kernel

/-- The figures of 2020 that the case below needs: the first-bracket rate 9,70% (37,35% with the
27,65% of premiums, which were the same as in 2026). The other fields play no part in it. -/
@[modelkeuze "cijfers 2020 uit de uitspraak, alleen voor tests"]
def p2020 : Parameters := { p2026 with tariefEersteSchijf := pct 9.70 }

/-- Rechtbank Noord-Nederland, ECLI:NL:RBNNE:2023:3585, r.o. 5 (tax year 2020, AOW age on 2 June
2020): the arbeidskorting of € 3.676 is cut to «26,9083/37,35», € 2.648 (exactly 2.648,33). Hof
Arnhem-Leeuwarden, ECLI:NL:GHARL:2024:1290, r.o. 4.6, uses the same end of the premieplicht, on
1 June, for someone who reached the AOW age on 18 June 2020. -/
example :
    let k : Kortingen := ⟨0, 3676, 0, 0, 0, 0, 0⟩
    heleEuroOmlaag (heffingskortingInkomstenbelasting p2020 k
      + heffingskortingVolksverzekeringen p2020 k (premieplichtIngezetene (.bereiktIn 5)))
      = 2648 := by decide +kernel

/-- Derived: a pensioner who reaches the AOW age in June, with verzamelinkomen 20.000, no work and
a Wajong: algemene heffingskorting 2.205,19 plus the full ouderenkorting 2.067, and no
jonggehandicaptenkorting. -/
example :
    gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := 20000, arbeidsinkomen := 0, aow := .bereiktIn 5, wajong := true }
      = 1892051 / 858 + 2067 := by decide +kernel

/-- Derived: an AOW pensioner all year with verzamelinkomen 20.000 has 1.555,32 plus the
ouderenkorting. -/
example :
    gecombineerdeHeffingskortingVoorMaximum p2026
      { verzamelinkomen := 20000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
      = 222411 / 143 + 2067 := by decide +kernel

/-! ## Art. 8.9, lower-earning partner -/

/-- Toelichting C-biljet 2025, p. 60, fictitious amounts, structure only: own levy 1.462, credit
3.070 (all algemene heffingskorting), partner's levy 13.430 and credit 7.068: increase 1.608. The
source writes "€ 1.462 min € 3.070" and adds the partner's credits 1.536 + 5.599 to 7.068 (7.135);
the printed 7.068 is used here. -/
example : verhogingMinstverdienendePartner true true 3070 3070 1462 13430 7068 0 = 1608 := by
  decide +kernel

/-- Fiscale informatie 2026 §21.8.2: born 20 December 1962, no income, partner with enough tax:
€ 3.115. Born in 1963 or later: nothing (Heffingskortingen laten uitbetalen). -/
example :
    let q : Persoon := { verzamelinkomen := 0, arbeidsinkomen := 0 }
    let k := gecombineerdeHeffingskortingVoorMaximum p2026 q
    verhogingMinstverdienendePartner true true (toetsniveau p2026 q) k 0 20000 5000 0 = 3115
    ∧ verhogingMinstverdienendePartner false true (toetsniveau p2026 q) k 0 20000 5000 0 = 0 := by
  decide +kernel

/-- Fiscale informatie 2027 §21.8.2, the same example: € 3.164. -/
example :
    let q : Persoon := { verzamelinkomen := 0, arbeidsinkomen := 0 }
    verhogingMinstverdienendePartner true true (toetsniveau p2027 q)
      (gecombineerdeHeffingskortingVoorMaximum p2027 q) 0 20000 5000 0 = 3164 := by
  decide +kernel

/-- The figures of 2017 that the first case below needs. The other fields play no part: no
arbeidsinkomen, and an income far below the phase-outs. -/
@[modelkeuze "cijfers 2017 uit art. 8.10 en 8.17 (tekst 2017), alleen voor tests"]
def p2017 : Parameters :=
  { p2026 with ahkBedrag := 2254, oukBedrag := 1292, tariefEersteSchijf := pct 8.90 }

/-- The figures of 2022 that the second case below needs; the other fields play no part. -/
@[modelkeuze "cijfers 2022 uit de uitspraak, alleen voor tests"]
def p2022 : Parameters :=
  { p2026 with ahkBedrag := 2888, oukBedrag := 1726, tariefEersteSchijf := pct 9.42 }

/-- Hof Arnhem-Leeuwarden, ECLI:NL:GHARL:2021:4512, r.o. 2.4 and 4.7 (tax year 2017, AOW age
reached in August, as the premium of € 683 on € 3.385 shows): algemene heffingskorting € 1.795,
credits € 3.087, levy € 984, so the toetsniveau is € 1.795 and the payout € 811. The partner owes
€ 13.477 after his credits. Exactly 1.794,05, 3.086,05 and 810,05. -/
example :
    let q : Persoon := { verzamelinkomen := 3385, arbeidsinkomen := 0, aow := .bereiktIn 7 }
    let k := gecombineerdeHeffingskortingVoorMaximum p2017 q
    heleEuroOmhoog (toetsniveau p2017 q) = 1795 ∧ heleEuroOmhoog k = 3087
    ∧ heleEuroOmhoog (verhogingMinstverdienendePartner true true (toetsniveau p2017 q) k 984
      13477 0 0) = 811 := by decide +kernel

/-- Rechtbank Zeeland-West-Brabant, ECLI:NL:RBZWB:2025:6274, r.o. 3.4 and 5.2-5.3 (tax year 2022,
AOW age reached in June): toetsniveau € 2.074 (734 + 1.340; exactly 2.074,52), credits € 3.800,
levy € 2.041, payout € 33. With the full art. 8.10 amount of € 2.888 it would have been € 847. -/
example :
    let q : Persoon := { verzamelinkomen := 7671, arbeidsinkomen := 0, aow := .bereiktIn 5 }
    let k := gecombineerdeHeffingskortingVoorMaximum p2022 q
    heleEuroOmlaag (toetsniveau p2022 q) = 2074 ∧ heleEuroOmlaag k = 3800
    ∧ heleEuroOmlaag (verhogingMinstverdienendePartner true true (toetsniveau p2022 q) k 2041
      1780 0 0) = 33 := by decide +kernel

/-- Derived: an AOW pensioner with verzamelinkomen 70.000 and no work has a credit, and a
toetsniveau, of 269,08 (no ouderenkorting left). A levy of 1.000 does not cut it, so nothing is
paid out; a levy of 100 does, and the increase brings him to 269,08. -/
example :
    let q : Persoon := { verzamelinkomen := 70000, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    let k := gecombineerdeHeffingskortingVoorMaximum p2026 q
    let v (heffing : Euro) :=
      verhogingMinstverdienendePartner true true (toetsniveau p2026 q) k heffing 20000 5000 0
    k = 92495487 / 343750 ∧ toetsniveau p2026 q = k ∧ v 1000 = 0 ∧ 100 + v 100 = k := by
  decide +kernel

/-- Hoe werken heffingskortingen?, fictitious amounts, structure only: tax 9.370 minus credits 5.924
is 3.446. -/
example : verschuldigdeInkomstenbelasting 9370 5924 0 0 = 3446 := by decide +kernel

/-! ## Who gets the IACK (Fiscale informatie 2026 §21.6.3)

P has a child of 10 in the household all year and arbeidsinkomen 25.000; B earns 40.000, C 20.000.
The statute-only answer uses `iackRecht`, the official one adds the policy approval for
partnerships shorter than six months (`iackRechtMetGoedkeuring`). -/

/-- First example: C is P's partner from 1 August (5 months) and lives there too. Official: P gets
it, C does not (the child is in C's household only five months). The statute alone gives P nothing,
because P has a partner with a lower income. -/
example :
    iackRecht p2026 25000 true [⟨20000, false, true⟩] = false
    ∧ iackRechtMetGoedkeuring p2026 25000 true [⟨20000, false, true⟩] = true
    ∧ iackRecht p2026 20000 false [⟨25000, false, true⟩] = false := by decide +kernel

/-- Second example: B is P's partner until 1 July, C from 1 July (six months each, so no short
partnership). Official: only C gets it. C's household has the child for six months. -/
example :
    iackRechtMetGoedkeuring p2026 25000 true [⟨40000, false, false⟩, ⟨20000, false, false⟩] = false
    ∧ iackRecht p2026 40000 true [⟨25000, false, false⟩] = false
    ∧ iackRecht p2026 20000 true [⟨25000, false, false⟩] = true := by decide +kernel

/-- Third example: B until 1 July, C from 1 October (three months). Official: only P gets it,
because only the partnership with B counts. The statute alone (lower than every partner) gives P
nothing. -/
example :
    iackRecht p2026 25000 true [⟨40000, false, false⟩, ⟨20000, false, true⟩] = false
    ∧ iackRechtMetGoedkeuring p2026 25000 true [⟨40000, false, false⟩, ⟨20000, false, true⟩] = true
    ∧ iackRecht p2026 40000 true [⟨25000, false, false⟩] = false
    ∧ iackRecht p2026 20000 false [⟨25000, false, true⟩] = false := by decide +kernel

/-- Art. 8.14a lid 3: with equal arbeidsinkomen only the older partner gets it. -/
example :
    iackRecht p2026 30000 true [⟨30000, true, false⟩] = true
    ∧ iackRecht p2026 30000 true [⟨30000, false, false⟩] = false := by decide +kernel

/-! ## Wage-tax table 2026 as an extra check (Rekenvoorschriften 2026, witte maandloontabel 2026)

The wage-tax table is not the statute: it rounds to whole euros and has its own levy formula.
Below AOW age, its two outputs per row (credited arbeidskorting, levy after credits) come out
exactly when the statutory algemene heffingskorting and arbeidskorting are rounded up to whole
euros. The rows below are checked; `L` is the yearly wage (12 times the month) and `x1` the
table's levy before credits, taken as given. Rows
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

/-! ## Levy minus credits, below AOW age (derived)

A single wage earner below AOW age with no deductions. The levy is the exact box 1 tax plus premium
for that income (art. 2.10 and Wfsv art. 10), taken here as given. -/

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

/-- Published income limits (Fiscale informatie 2026 §21.8): with a box 1 income that «lager is dan
€ 11.365» one pays «geen of weinig belasting»; a partner who gets only the algemene heffingskorting
and the arbeidskorting has an «inkomensgrens» of «€ 32.167» (read here as: the income from which he
owes the 3.115 that can be paid out). Both are read for a wage earner below AOW age with no other
credits. Statute (derived, not official): nothing is due up to 11.357,84, and 3.115 is due from
32.162,13. No stated rule gives the published numbers. With the levy rounded down and each credit
rounded up (practice), 11.365 and 32.167 owe 0 and 3.115 and the next euro owes more, but the same
rounding already gives € 1 of tax at 11.363 and the full 3.115 at 32.166: consistent with the
figures, not an explanation of them. -/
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

/-- The income limits of 2027 (Fiscale informatie 2027 §21.8): «€ 11.480», «€ 32.714» and, for a
partner with the AOW age, «€ 37.090». Statute, read as above: nothing is due up to 11.477,49, and
3.164 is due from 32.709,65. A partner with the AOW age all year, no work and the ouderenkorting
owes 3.164 from 37.079,08. -/
example :
    let exact := fun y : ℚ => verschuldigd p2027 { verzamelinkomen := y, arbeidsinkomen := y }
      (gecombineerdHeffingspercentage p2027 * y)
    let metAow := fun y : ℚ => verschuldigd p2027
      { verzamelinkomen := y, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar } (pct 17.94 * y)
    exact 11477 = 0 ∧ 0 < exact 11478 ∧ exact 32709 < 3164 ∧ 3164 < exact 32710
    ∧ metAow 37079 < 3164 ∧ 3164 < metAow 37080 := by
  decide +kernel

/-- Own example: the whole assessment for 2027 of an employee below AOW age with only a wage. At
45.000 the levy of 16.250,75 minus 2.270,69 of algemene heffingskorting and 5.738,94 of
arbeidskorting leaves 8.241,12 (2026: 8.385,76). At 60.000: 21.953,75 − 1.319,69 − 4.995,74 =
15.638,32 (2026: 15.905,95). With a right to the IACK the first owes 2.927 less. -/
example :
    let loon (y : Euro) (kind : Bool) : Inkomstenbelasting.Aangifte :=
      { overigInkomenWerkEnWoning := y, arbeidsinkomen := y, iackRecht := kind }
    Inkomstenbelasting.aanslag Inkomstenbelasting.jaar2027 (loon 45000 false) = 8241.11595
    ∧ Inkomstenbelasting.aanslag Inkomstenbelasting.jaar2027 (loon 60000 false) = 15638.3207
    ∧ Inkomstenbelasting.aanslag Inkomstenbelasting.jaar2027 (loon 45000 true)
        = 8241.11595 - 2927 := by decide +kernel

/-- Own example: the same employee with € 150.000 in the bank on 1 January, with the box 3
percentages for provisional assessments. Box 3 adds 410,20 of tax (the example of the page Box
3-inkomen op mijn voorlopige aanslag 2027), and its income of 1.139,44 lowers the algemene
heffingskorting by 72,24. -/
example :
    Inkomstenbelasting.aanslag Inkomstenbelasting.jaar2027Voorlopig
        { overigInkomenWerkEnWoning := 45000, arbeidsinkomen := 45000,
          vermogen := ⟨150000, 0, 0⟩ }
      = 8241.11595 + pct 36 * 1139.444 + pct 6.340 * 1139.444 := by decide +kernel

/-- Income tax and premium computed separately (art. 2.7 and Wfsv art. 9) add up to the total
(derived; the total is the 547,42685 above): wage 20.000, income tax 1.620 and premium 5.530,
credits split 8,10/35,75 and 27,65/35,75. -/
example :
    let k := kortingen p2026 { verzamelinkomen := 20000, arbeidsinkomen := 20000 }
    let ib := heffingskortingInkomstenbelasting p2026 k
    let vv := heffingskortingVolksverzekeringen p2026 k ⟨1, 1, 1⟩
    verschuldigdeInkomstenbelasting 1620 ib 5530 vv + verschuldigdePremie 5530 vv 1620 ib
      = 547.42685 := by decide +kernel

end NlTax.Heffingskortingen.Tests
