import NlTax.Box1.Inkomensvoorzieningen

/-!
# Tests: annuity premiums, surrender and revisierente

Official worked examples, checked by the Lean kernel. Every example checks the exact amount of the
law. Where the source prints whole euros, the rounding of the official tool is checked too; that is
practice, not law. "Own example" marks our own arithmetic.

`jaarruimte r true x v` is the jaarruimte of someone below the age limit (`true`) with last year's
income `x` and a pension reduction `v`.

Sources (Belastingdienst unless another publisher is named, accessed 19 December 2026; the figures
for 2027 on 24 December 2026)
* [Tool lijfrente] Hulpmiddel lijfrentepremie, version 1.100.45.01: the test cases in its source.
  https://www.belastingdienst.nl/common/js/iah/lijfrentepremie.js
* [Tool revisierente] Hulpmiddel revisierente, version 1.13.13.03: the test cases in its source.
  https://www.belastingdienst.nl/common/js/iah/revisierente.js
* [Cijfers 2026] Overzicht cijfers leven 2026, 18 December 2025, on odb.belastingdienst.nl.
* [MvT pensioenen] Memorie van toelichting Wet toekomst pensioenen, Kamerstuk 36 067, nr. 3, par.
  7.5.2. https://zoek.officielebekendmakingen.nl/kst-36067-3.html
* [KG 2025:5], [KG 2024:4], [KG 2024:6]: Kennisgroep positions KG:070:2025:5, KG:070:2024:4 and
  KG:212:2024:6. https://kennisgroepen.belastingdienst.nl/publicaties/
* [Aftrekken] Aftrekken lijfrentepremies.
* [Niet afgetrokken] Hebt u betaalde premies of stortingen niet (geheel) afgetrokken.
* [Afkoop] Waarover betaalt u belasting? (about surrendering a lijfrente).
* [Staking] Extra lijfrentepremieaftrek bij stakende ondernemers 2026.
* [FI 2026] Fiscale informatie 2026: par. 2.4.3 (payments), 4.2.1 and 4.3 (revisierente) and 15.2.3
  (stakingslijfrente). [FI 2027]: the same paragraphs, and 15.2.2 (jaarruimte).
* [Bijlage 1148485] Annex to a parliamentary paper, blg-1148485.
  https://zoek.officielebekendmakingen.nl/blg-1148485.pdf
* [Stcrt 2016] Stcrt. 2016, 2495, par. 4.
  https://zoek.officielebekendmakingen.nl/stcrt-2016-2495.html

Official figures that do not follow from the law
* [Tool lijfrente] case 40 prints 29.161 where exact rounding gives 29.160. In floating point
  6,27 x 600 is 3761,9999..., which the tool rounds down to 3.761.
* [MvT pensioenen] uses the maximum of the bill, € 38.000. With the € 42.753 in force, Nico can
  deduct 57.753, not 53.000.
* [FI 2026] par. 4.2.1 gives € 47.000 as the limit at disability, where the law takes the higher of
  € 51.440 and the average. [FI 2027] has the same example.
* [FI 2027] prints a maximum reserveringsruimte of € 43.287 (par. 15.2.2) and the limit at
  disability of 2026, € 51.440 (par. 4.2.1). The law says € 43.418 and € 52.240.
* [Afkoop] uses the limit of 2025 (€ 50.664) for a surrender in 2026.

Not found: an official example that applies the maximum of art. 3.129 with earlier provisions. The
one below is an own example.
-/

namespace NlTax.Inkomensvoorzieningen.Tests

open NlTax.Inkomensvoorzieningen

/-! ## Helpers used only by these tests -/

/-- The jaarruimte as the official tool computes it [Tool lijfrente]: the premiegrondslag, the
percentage of it and the result each rounded up to whole euros. `vermindering` holds the reductions,
where the caller rounds factor A and nettopensioen down as the tool does. -/
@[modelkeuze "afronding van het Hulpmiddel lijfrentepremie (vanaf 2025); alleen voor de tests"]
def jaarruimteHulpmiddel (r : Ruimteparameters) (inkomen vermindering : Euro) : ℤ :=
  heleEuroOmhoog (verminderdTotNihil
    (heleEuroOmhoog (r.percentage * heleEuroOmhoog (premiegrondslag r inkomen))) vermindering)

/-- Amounts for consecutive years, starting in `jaar`. -/
@[modelkeuze "bedragen voor opeenvolgende jaren; alleen voor de tests"]
def vanaf (jaar : ℕ) (bedragen : List Euro) : BedragPerJaar :=
  (List.range' jaar bedragen.length).zip bedragen

/-! ## Figures -/

-- The nettofactor is 100% - 49,50% = 50,5% in 2025, 2026 and 2027 (art. 5.16 lid 4;
-- KG:070:2023:6).
example : ruimte2025.nettofactor = pct 50.5 ∧ ruimte2026.nettofactor = pct 50.5 ∧
    ruimte2027.nettofactor = pct 50.5 := by
  decide +kernel

-- Own example: the highest jaarruimte of each year, 2016 to 2027.
example : [ruimte2016, ruimte2017, ruimte2018, ruimte2019, ruimte2020, ruimte2021, ruimte2022,
      ruimte2023, ruimte2024, ruimte2025, ruimte2026, ruimte2027].map
        (fun r => jaarruimte r true 200000 0)
    = [12354.174, 12597.33, 12361.818, 12677.294, 12985.987, 13235.761, 13569.857,
      34549.2, 36076.5, 35797.5, 35588.4, 35372.4] := by decide +kernel

/-! ## Jaarruimte and reserveringsruimte (art. 3.127) -/

/-- [Tool lijfrente] case 43, 2026: income 101.000, pension build-up 4.185, four unused years of
1.000. Official: jaarruimte 20.364, reserveringsruimte 4.000, together 24.364. Exact: 20.363,40. The
600 is the tool's field "premiebedrag A", read as an amount already converted. -/
theorem jaarruimte_en_reserveringsruimte :
    let inkomen := Inkomsten.totaal
      { loon := 81000, resultaat := 6000, periodiekeUitkeringen := 14000 }
    let vermindering := verminderingPensioenopbouw ruimte2026
      [.oudeRegeling 500, .vlakkePremie 600, .vlakkePremie 450] 0
    let reserve := reserveringsruimte p2026 2026 (vanaf 2022 [1000, 1000, 1000, 1000])
    inkomen = 101000 ∧ vermindering = 4185 ∧
      jaarruimte ruimte2026 true inkomen vermindering = 20363.4 ∧
      jaarruimteHulpmiddel ruimte2026 inkomen vermindering = 20364 ∧
      reserve = 4000 ∧ 20364 + reserve = 24364 := by decide +kernel

-- [Tool lijfrente] case 44, 2026, born 1 September 1954: the tool says the age condition is met
-- (`true`) and allows ruimte of nine years, all but 2022 (AOW age reached in 2021, the five extra
-- years since 2023). Official: jaarruimte 9.249 (exact 9.248,40), reserveringsruimte 9.000,
-- together 18.249.
example : jaarruimte ruimte2026 true 50000 0 = 9248.4 ∧
    jaarruimteHulpmiddel ruimte2026 50000 0 = 9249 ∧
    reserveringsruimte p2026 2026
      (vanaf 2016 (List.replicate 6 1000) ++ vanaf 2023 (List.replicate 3 1000)) = 9000 := by
  decide +kernel

-- [Tool lijfrente] case 45, 2026: two old schemes (factor A 750, and 2% of 70.000 - 13.000),
-- "premiebedrag A" 680, and two new ones (550, and 2% of 50.000 - 9.000). Official: 16.350. Exact:
-- 16.348,10; the tool rounds the two old schemes down to 4.702 and 7.147.
example : jaarruimte ruimte2026 true 120000 (verminderingPensioenopbouw ruimte2026
      [.oudeRegeling 750, .oudeRegeling (pct 2 * (70000 - 13000)), .vlakkePremie 680,
        .vlakkePremie 550, .vlakkePremie (pct 2 * (50000 - 9000))] 0) = 16348.1 ∧
    heleEuroOmlaag (6.27 * 750) = 4702 ∧ heleEuroOmlaag (6.27 * (pct 2 * 57000)) = 7147 ∧
    jaarruimteHulpmiddel ruimte2026 120000 (4702 + 7147 + 680 + 550 + 820) = 16350 := by
  decide +kernel

-- [Cijfers 2026], [Tool lijfrente] cases 30 and 17: the published maximum is 35.589 (2026), 35.798
-- (2025) and 36.077 (2024); the exact amounts end on ,40, ,50 and ,50 (table above).
example : jaarruimteHulpmiddel ruimte2026 140000 0 = 35589 ∧
    jaarruimteHulpmiddel ruimte2025 140000 0 = 35798 ∧
    jaarruimteHulpmiddel ruimte2024 140000 0 = 36077 := by decide +kernel

-- [Tool lijfrente] case 27, 2025: one euro above the franchise. Official: 1. Exact: 0,30.
example : jaarruimte ruimte2025 true 18476 0 = 0.3 ∧
    jaarruimteHulpmiddel ruimte2025 18476 0 = 1 := by decide +kernel

-- [Tool lijfrente] case 29, 2025: ten unused years of 11.000, so the yearly maximum applies.
-- Official: jaarruimte 9.458 (exact 9.457,50), reserveringsruimte 42.108.
example : jaarruimte ruimte2025 true 50000 0 = 9457.5 ∧
    jaarruimteHulpmiddel ruimte2025 50000 0 = 9458 ∧
    reserveringsruimte p2025 2025 (vanaf 2015 (List.replicate 10 11000)) = 42108 := by
  decide +kernel

-- [FI 2027] par. 15.2.2: «Hebt u uw jaarruimte in 2017 tot en met 2026 niet helemaal gebruikt?
-- [...] Dan mag u deze in 2027 nog gebruiken.» So of eleven unused years of 1.000 from 2016 on, ten
-- count. With 11.000 a year the maximum applies: 43.418 by law, where the page prints 43.287.
example : reserveringsruimte p2027 2027 (vanaf 2016 (List.replicate 11 1000)) = 10000 ∧
    reserveringsruimte p2027 2027 (vanaf 2016 (List.replicate 11 11000)) = 43418 := by
  decide +kernel

-- [Tool lijfrente] case 39, 2025: the pension franchise is for 70% part-time, the one of art. 3.127
-- is not. Official: 15.110. Exact: 15.109,50.
example :
    let vermindering := verminderingPensioenopbouw ruimte2025
      [.vlakkePremie 1200, .vlakkePremie (pct 3 * (80000 - pct 70 * 12000))] 0
    vermindering = 3348 ∧ jaarruimte ruimte2025 true 80000 vermindering = 15109.5 ∧
      jaarruimteHulpmiddel ruimte2025 80000 vermindering = 15110 := by decide +kernel

-- [Tool lijfrente] case 42, 2025: a profit of 80.000 with 1.500 + 500 released from the
-- oudedagsreserve counts for 78.000 (art. 10a.29 lid 10). Official: 17.858. Exact: 17.857,50.
example : Inkomsten.totaal { winst := 80000 - 1500 - 500 } = 78000 ∧
    jaarruimte ruimte2025 true 78000 0 = 17857.5 ∧
    jaarruimteHulpmiddel ruimte2025 78000 0 = 17858 := by decide +kernel

-- [Tool lijfrente] case 40, 2025, does not follow: the tool prints 29.161. With exact rounding it
-- is 35.798 - 3.762 - 500 - 2.376 = 29.160.
example : jaarruimte ruimte2025 true 150000
      (verminderingPensioenopbouw ruimte2025 [.oudeRegeling 600, .vlakkePremie 500] 1200)
      = 35797.5 - 3762 - 500 - 1200 / 0.505 ∧
    heleEuroOmlaag (6.27 * 600) = 3762 ∧ heleEuroOmlaag (1200 / 0.505) = 2376 ∧
    jaarruimteHulpmiddel ruimte2025 150000 (3762 + 500 + 2376) = 29160 := by decide +kernel

/-- [MvT pensioenen], Nico: a premiegrondslag of 50.000 each year and nothing deducted since 2016
gives 92.050 of unused ruimte. «Nico kan in het jaar 2026 maximaal € 38.000 van de
reserveringsruimte benutten en € 15.000 aan jaarruimte», together 53.000. The € 38.000 was the
amount in the bill; with the € 42.753 in force in 2026 it is 57.753. -/
theorem reserveringsruimte_nico :
    let ruimte (r : Ruimteparameters) := jaarruimte r true (r.franchise + 50000) 0
    let onbenut := vanaf 2016 ([ruimte2016, ruimte2017, ruimte2018, ruimte2019, ruimte2020,
      ruimte2021, ruimte2022, ruimte2023, ruimte2024, ruimte2025].map ruimte)
    onbenut = vanaf 2016 [6900, 6900, 6650, 6650, 6650, 6650, 6650, 15000, 15000, 15000] ∧
      som onbenut = 92050 ∧ ruimte ruimte2026 = 15000 ∧
      reserveringsruimte { p2026 with maximumReserveringsruimte := 38000 } 2026 onbenut = 38000 ∧
      reserveringsruimte p2026 2026 onbenut + ruimte ruimte2026 = 57753 := by decide +kernel

/-- [KG 2025:5]: age 65, pensioengrondslag and premiegrondslag 80.000, pension premium 20.000.
Reduction 15.000, jaarruimte 9.000, fully used. A later catch-up premium of 3.000 makes them 17.250
and 6.750, so the negatieve uitgaven are 2.250. -/
theorem pensioenverbetering :
    let vermindering (premie : Euro) :=
      verminderingPensioenopbouw ruimte2025 [.leeftijdsafhankelijkePremie 65 80000 premie] 0
    let ruimte (premie : Euro) :=
      jaarruimte ruimte2025 true (ruimte2025.franchise + 80000) (vermindering premie)
    vermindering 20000 = 15000 ∧ ruimte 20000 = 9000 ∧
      vermindering 23000 = 17250 ∧ ruimte 23000 = 6750 ∧
      negatieveUitgavenBijPensioenverbetering 9000 (ruimte 23000) = 2250 := by decide +kernel

-- [Aftrekken]: jaarruimte 1.555, premium 1.500: deduct 1.500 and carry 55 forward.
example : aftrekbareLijfrentepremie 1500 1555 0 = 1500 ∧ onbenutteJaarruimte 1555 1500 0 = 55 := by
  decide +kernel

-- [Aftrekken]: jaarruimte 1.600, premiums 1.500 + 500: deduct 1.600, nothing to carry forward. The
-- other 400 is never deductible: «Niet in 2026, en ook niet in een later jaar.»
example : aftrekbareLijfrentepremie (1500 + 500) 1600 0 = 1600 ∧
    onbenutteJaarruimte 1600 1600 0 = 0 := by decide +kernel

-- Own example: the order within the reserve. 2016 no longer counts in 2027, and a premium of
-- 1.500 in 2026 takes 2016 first, then 2017. This year's unused jaarruimte joins the list.
example : onbenutVolgendJaar 2026 [(2015, 900), (2016, 1000), (2017, 1000)] 1500 700
      = [(2016, 0), (2017, 500), (2026, 700)] ∧
    reserveringsruimte p2026 2027 [(2016, 1000), (2017, 500), (2026, 700)] = 1200 := by
  decide +kernel

/-! ## Entrepreneurs who stop (art. 3.129, 3.130) -/

-- [Staking], 2026, AOW age 67: 574.867 from 62 years, 287.445 from 52 years, otherwise 143.732.
example : [62 * 12, 62 * 12 - 1, 52 * 12, 52 * 12 - 1].map (fun leeftijd =>
      maximumStakingslijfrente p2026 { leeftijd, aowLeeftijd := 67 * 12 })
    = [574867, 287445, 287445, 143732] := by decide +kernel

-- [FI 2027] par. 15.2.3, 2027, for the same four ages: 583.806, 291.915 and 145.967.
example : [62 * 12, 62 * 12 - 1, 52 * 12, 52 * 12 - 1].map (fun leeftijd =>
      maximumStakingslijfrente p2027 { leeftijd, aowLeeftijd := 67 * 12 })
    = [583806, 291915, 291915, 145967] := by decide +kernel

-- [Stcrt 2016]: staking profit 110.000, of which 98.000 goes into a lijfrente; 12.000 stays taxed.
example : 110000 - min 98000 (ruimteStakingslijfrente p2026
    { leeftijd := 50 * 12, aowLeeftijd := 67 * 12 } 110000 0) = 12000 := by decide +kernel

-- Own example: staking profit 200.000, provisions 50.000, third row. The law takes the
-- provisions off the maximum: 93.732. [FI 2026] par. 15.2.3 takes them off the profit: 143.732.
example : ruimteStakingslijfrente p2026 { leeftijd := 50 * 12, aowLeeftijd := 67 * 12 } 200000
      (Voorzieningen.totaal { eerderJaarruimteEnReserve := 50000 }) = 93732 ∧
    min (200000 - 50000) p2026.maximumStakingC = 143732 := by decide +kernel

-- [KG 2024:6]: a premium paid in February 2027 can count in 2026 for a stakingslijfrente, not for
-- the ordinary jaarruimte or reserveringsruimte; one paid in July never can.
example : aftrekjaar 2027 2 true true = 2026 ∧ aftrekjaar 2027 2 false true = 2027 ∧
    aftrekjaar 2027 7 true true = 2027 := by decide +kernel

-- Own example: each kind of premium has its own limit; disability insurance has none.
example : uitgavenVoorInkomensvoorzieningen
    { lijfrente := 10000, lijfrenteStaking := 100000, lijfrenteOudedagsreserve := 20000,
      arbeidsongeschiktheid := 6000 } 4000 3000 93732
      (afnemingOudedagsreserve 25000 30000 20000) = 4000 + 3000 + 93732 + 20000 + 6000 := by
  decide +kernel

/-! ## The saldomethode (art. 3.107a) -/

/-- [Niet afgetrokken]: 2.000 a year from 2014 to 2025, never deducted, makes a saldo of 24.000.
Payments of 2.200 a year from 2026 are untaxed for ten years; in year 11 200 is taxed, after that
everything. -/
theorem saldomethode :
    saldoNietAfgetrokken (vanaf 2014 (List.replicate 12 2000)) = 24000 ∧
      belasteTermijnen 24000 (List.replicate 13 2200)
        = List.replicate 10 0 ++ [200, 2200, 2200] := by decide +kernel

-- [FI 2026] par. 2.4.3: saldo 20.000, payments of 2.450 from 2026: untaxed through 2033, 2.050
-- taxed in 2034, then 2.450.
example : belasteTermijnen 20000 (List.replicate 10 2450)
    = List.replicate 8 0 ++ [2050, 2450] := by decide +kernel

-- [Niet afgetrokken], on premiums of «2009 of eerder»: «Voor deze premies geldt geen
-- maximumbedrag.» From 2010 on it is 2.269 a year.
example : nietAfgetrokkenInAanmerking 1998 10000 = 10000 ∧
    nietAfgetrokkenInAanmerking 2009 10000 = 10000 ∧
    nietAfgetrokkenInAanmerking 2010 10000 = 2269 := by decide +kernel

-- [Niet afgetrokken], [FI 2026] par. 2.4.3: contract A 3.000 and B 4.000 a year in 2009 and 2010,
-- nothing deducted. With A from before 14 September 1999 the maximum is per contract: 5.269 + 6.269
-- = 11.538. Otherwise it is for both together: 9.269.
example : saldoNietAfgetrokken [(2009, 3000), (2010, 3000)] = 5269 ∧
    saldoNietAfgetrokken [(2009, 4000), (2010, 4000)] = 6269 ∧
    saldoNietAfgetrokken [(2009, 3000 + 4000), (2010, 3000 + 4000)] = 9269 := by decide +kernel

/-! ## Surrender and revisierente (art. 3.133, 3.137, AWR art. 30i) -/

-- [Bijlage 1148485], limit of 2024 (5.364): a surrender of 5.364 costs no revisierente, one of
-- 5.365 costs 1.073.
example :
    let p := { p2026 with grensKleineAfkoop := 5364 }
    revisierente (Afkoop.negatieveUitgaven p { waarde := 5364 }) = 0 ∧
      revisierente (Afkoop.negatieveUitgaven p { waarde := 5365 }) = 1073 := by decide +kernel

-- [FI 2027] par. 4.2.1: no revisierente «als de afkoopsom die u krijgt niet meer is dan € 5.599».
-- One of 5.600 costs 1.120.
example : revisierente (Afkoop.negatieveUitgaven p2027 { waarde := 5599 }) = 0 ∧
    revisierente (Afkoop.negatieveUitgaven p2027 { waarde := 5600 }) = 1120 := by decide +kernel

-- [KG 2024:4]: a lijfrenterekening of 2018, surrendered in 2024 with 118.000 on it. Negatieve
-- uitgaven 118.000, revisierente 23.600. The counter-proof is open; the source gives no amount for
-- it.
example : Afkoop.negatieveUitgaven p2026 { waarde := 118000 } = 118000 ∧
    revisierente 118000 = 23600 ∧ 2024 ≤ 2018 + 10 := by decide +kernel

/-- The result of the official tool [Tool revisierente]: the lower of 20% of the value and the
counter-proof. -/
@[modelkeuze "invoer zoals in het Hulpmiddel revisierente; alleen voor de tests"]
def revisierenteHulpmiddel (eindjaar : ℕ) (waarde : Euro) (contractjaar : ℕ)
    (aftrek : BedragPerJaar) : Euro :=
  revisierenteMetTegenbewijs waarde (tegenbewijs aftrek eindjaar) contractjaar eindjaar

/-- [Tool revisierente] case 17: 50.000 surrendered in 2026, contract of 2017, 5.000 a year deducted
from 2017 to 2026. 20% would be 10.000; the counter-proof gives 5.374, made up of the amounts per
year. -/
theorem tegenbewijs_per_premiejaar :
    (vanaf 2017 (List.replicate 10 5000)).map (fun b => tegenbewijs [b] 2026)
        = [1025, 925, 825, 750, 650, 550, 381, 206, 62, 0] ∧
      revisierenteHulpmiddel 2026 50000 2017 (vanaf 2017 (List.replicate 10 5000)) = 5374 := by
  decide +kernel

-- [Tool revisierente], the other cases of 2025 and 2026. Case 18: 20% (7.000) is lower than the
-- counter-proof (10.273). Cases 16 and 19: the original contracts are too old.
example : revisierenteHulpmiddel 2026 35000 2019 (vanaf 2019 (List.replicate 8 15000)) = 7000 ∧
    tegenbewijs (vanaf 2019 (List.replicate 8 15000)) 2026 = 10273 ∧
    revisierenteHulpmiddel 2026 45000 2015 [] = 9000 ∧
    revisierenteHulpmiddel 2025 40000 2014 [] = 8000 ∧
    revisierenteHulpmiddel 2025 20000 2020 (vanaf 2020 [2000, 3000, 4000, 5000, 6000, 7000])
      = 1258 ∧
    revisierenteHulpmiddel 2025 40000 2017 (vanaf 2017 (List.replicate 9 20000)) = 8000 := by
  decide +kernel

-- Own example: case 17 one year later. The interest over 2027 is 5,5%; at 5% it would be 6.561.
example : revisierenteHulpmiddel 2027 50000 2017 (vanaf 2017 (List.replicate 10 5000)) = 6676 := by
  decide +kernel

-- [Tool revisierente], cases 7 to 13, surrenders in 2023 and 2024.
example : revisierenteHulpmiddel 2023 40000 2013 (vanaf 2013 (List.replicate 11 1000)) = 1015 ∧
    revisierenteHulpmiddel 2023 50000 2013 (vanaf 2013
      [1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000, 10000, 11000]) = 3985 ∧
    revisierenteHulpmiddel 2023 20000 2013 (vanaf 2013
      [2500, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000, 10000, 11000]) = 4000 ∧
    revisierenteHulpmiddel 2023 20000 2022 (vanaf 2022 [10000, 8000]) = 150 ∧
    revisierenteHulpmiddel 2024 100000 2014 (vanaf 2014
      [3000, 4000, 4000, 5000, 5000, 6000, 6000, 7000, 7000, 8000, 8000]) = 5640 ∧
    revisierenteHulpmiddel 2024 40000 2018 (vanaf 2018 (List.replicate 7 20000)) = 8000 ∧
    revisierenteHulpmiddel 2024 30000 2013 [] = 6000 := by decide +kernel

-- [Tool revisierente], cases 1, 2, 3, 5 and 6, surrenders in 2020 to 2022. (Case 4 is a value of
-- nil.)
example : revisierenteHulpmiddel 2020 50000 2015 (vanaf 2015 [5000, 4000, 2500, 1830, 3213, 4500])
      = 858 ∧
    revisierenteHulpmiddel 2021 15000 2010 [] = 3000 ∧
    revisierenteHulpmiddel 2021 10000 2010 [] = 2000 ∧
    revisierenteHulpmiddel 2022 15000 2012 (vanaf 2012
      [5000, 5000, 5000, 5000, 5000, 5000, 4000, 2500, 1830, 3213, 4500]) = 3000 ∧
    revisierenteHulpmiddel 2022 40000 2012 (vanaf 2012 (List.replicate 11 1000)) = 956 := by
  decide +kernel

-- [FI 2026] par. 4.2.1, long-term disability, 2026. Taking out 25.000: no revisierente. Income
-- 46.000 in 2025 and 48.000 in 2024, average 47.000: the page gives 47.000 as the limit. The law
-- takes the higher of 51.440 and the average; 45.000 is within both.
example : (46000 + 48000) / 2 = (47000 : ℚ) ∧
    grensAfkoopArbeidsongeschikt p2026 46000 48000 = 51440 ∧
    negatieveUitgavenArbeidsongeschikt 25000 51440 = 0 ∧
    negatieveUitgavenArbeidsongeschikt 45000 51440 = 0 := by decide +kernel

-- [FI 2027] par. 4.2.1, the same example with an income of 46.000 in 2026 and 48.000 in 2025: again
-- «Het in 2027 maximaal op te nemen bedrag bedraagt hierdoor € 47.000.» By law it is 52.240.
example : grensAfkoopArbeidsongeschikt p2027 46000 48000 = 52240 ∧
    negatieveUitgavenArbeidsongeschikt 45000 52240 = 0 := by decide +kernel

-- [FI 2026] par. 4.3, [Afkoop]: a contract of 1 January 2016 surrendered in 2026 may use the
-- counter-proof (here one of nil), one of 2013 may not; one of 1 January 2018 may «voor 1 januari
-- 2029».
example : revisierenteMetTegenbewijs 10000 0 2016 2026 = 0 ∧
    revisierenteMetTegenbewijs 10000 0 2013 2026 = 2000 ∧
    revisierenteMetTegenbewijs 10000 0 2018 2028 = 0 ∧
    revisierenteMetTegenbewijs 10000 0 2018 2029 = 2000 := by decide +kernel

/-- [Afkoop], disability: 67.552 surrendered in 2026, contract of 2019, 7.000 a year deducted from
2019 to 2025. Official: with the page's limit of 50.664 (the one of 2025) 16.888 is above it, 25% of
the whole; the page then enters 16.888 and 1.750 a year in the tool and stops. The rest is our own
arithmetic: the 20% is 3.377,60; the counter-proof by the formula of AWR art. 30i lid 3 is 1.198,25;
the tool's rounding per year with 1.750 gives 1.195. The limit in force in 2026 (51.440) leaves
16.112. -/
theorem arbeidsongeschikt_boven_de_grens :
    let grens (p : Parameters) := grensAfkoopArbeidsongeschikt p 50000 50000
    let negatief := negatieveUitgavenArbeidsongeschikt 67552 (grens p2025)
    termijnArbeidsongeschikt 67552 (grens p2025) = 50664 ∧ negatief = 16888 ∧
      negatief = pct 25 * 67552 ∧ revisierente negatief = 3377.6 ∧
      tegenbewijsArbeidsongeschikt (tegenbewijs (vanaf 2019 (List.replicate 7 7000)) 2026)
        negatief 67552 = 1198.25 ∧
      tegenbewijs (vanaf 2019 (List.replicate 7 1750)) 2026 = 1195 ∧
      negatieveUitgavenArbeidsongeschikt 67552 (grens p2026) = 16112 := by decide +kernel

-- Own example: the saldo lowers the negatieve uitgaven of a surrender, not those of another
-- broken condition, where the value is at least the premiums paid.
example : Afkoop.negatieveUitgaven p2026 { waarde := 20000, saldo := 4000 } = 16000 ∧
    Afkoop.termijn p2026 { waarde := 5000, saldo := 4000 } = 1000 ∧
    negatieveUitgavenGeenAfkoop 20000 24000 true = 24000 ∧
    negatieveUitgavenGeenAfkoop 20000 24000 false = 20000 := by decide +kernel

end NlTax.Inkomensvoorzieningen.Tests
