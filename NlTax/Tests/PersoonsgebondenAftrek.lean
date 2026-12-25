import NlTax.PersoonsgebondenAftrek
import NlTax.Inkomstenbelasting

/-!
# Tests: personal deductions

Official worked examples and published court cases, checked by the Lean kernel. The statute does not
round here: where a source prints whole euros, the exact amount is checked and the difference is
named. "Own example" marks our own arithmetic.

Sources (Belastingdienst unless another publisher is named, accessed 19 December 2026; the figures
for 2027 on 24 December 2026)
* [Cultuur] Voorbeelden berekening giften aan een culturele ANBI.
* [Giften] Zijn giften aan goede doelen aftrekbaar?
  https://www.belastingdienst.nl/wps/wcm/connect/nl/aftrek-en-kortingen/content/gift-aftrekken
* [Periodiek] Periodieke giften en gewone giften.
* [FI 2026] Fiscale informatie 2026: giften, specifieke zorgkosten, partneralimentatie and fiscaal
  partnerschap. https://www.belastingdienst.nl/wps/wcm/connect/fisin/fisin2026/aftrek_giften
  [FI 2025] and [FI 2027]: the same chapters of those editions.
* [C-biljet 2025] Toelichting C-biljet 2025.
* [KG] Kennisgroep position KG:202:2024:29.
* [RBDHA 2017] Rechtbank Den Haag 7 June 2017, ECLI:NL:RBDHA:2017:6306.
* [GHARL 2015] Hof Arnhem-Leeuwarden 15 December 2015, ECLI:NL:GHARL:2015:9645.
* [Kst 31706] Memorie van toelichting, Kamerstuk 31 706, nr. 3 (the rules of 2009).
  https://zoek.officielebekendmakingen.nl/kst-31706-3.html
* [Kst 36202] Kamerstuk 36 202, nr. 24 (the maximum for periodieke giften).
  https://zoek.officielebekendmakingen.nl/kst-36202-24.html
* [Kst 36342] Memorie van toelichting, Kamerstuk 36 342, nr. 3 (gifts in kind).
  https://zoek.officielebekendmakingen.nl/kst-36342-3.html

Official figures that do not follow from the law
* [C-biljet 2025] has an eigenwoningforfait of € 1.500 for a WOZ value of € 400.000; the 2025 table
  gives € 1.400.
* [FI 2026] uses 42,148% for an income of € 29.000, but the algemene heffingskorting falls only
  above € 29.736. That rate is checked at € 35.000. [FI 2027] does the same with 42,18% at
  € 30.000, below the € 30.910 of that year; it is checked at € 36.000.
* The gift worksheet of [FI 2025], [FI 2026] and [FI 2027] contradicts art. 6.39a lid 3; the example
  under "The worksheet" shows the difference.
-/

namespace NlTax.PersoonsgebondenAftrek.Tests

open NlTax.PersoonsgebondenAftrek

/-! ## Giften -/

/-- [Cultuur]: income 35.000, andere giften 5.000 of which 200 cultural. «Totaal maximaal
aftrekbaar: € 3.500 plus € 50 verhoging is € 3.550.» -/
theorem maximum_met_culturele_gift :
    aftrekGiften p2026 35000 { andere := 5000, andereCultureel := 200 } = 3550 := by
  decide +kernel

-- [Cultuur], [FI 2026]: a periodieke gift of 6.000 to a cultural institution. «Berekening
-- aftrekbare giften: € 6.000 plus € 1.250 verhoging is € 7.250.» (The income plays no part.) [FI
-- 2027] prints the same for 2027.
example : aftrekGiften p2026 35000 { periodiek := 6000, periodiekCultureel := 6000 } = 7250 ∧
    aftrekGiften p2027 35000 { periodiek := 6000, periodiekCultureel := 6000 } = 7250 := by
  decide +kernel

/-- [Cultuur]: income 40.000, periodiek 4.000 and andere giften 2.400, all cultural. «€ 6.000 plus
€ 1.250 verhoging is € 7.250.» The increase on the andere giften is only 250 of the 600. -/
theorem periodiek_en_andere_gift :
    aftrekGiften p2026 40000 { periodiek := 4000, periodiekCultureel := 4000,
                               andere := 2400, andereCultureel := 2400 } = 7250 := by
  decide +kernel

-- [Giften]: income 35.000, andere giften 425 of which 300 cultural. «U mag dus in totaal aftrekken
-- € 500 − € 350 = € 150.»
example : aftrekGiften p2026 35000 { andere := 425, andereCultureel := 300 } = 150 := by
  decide +kernel

-- [Giften]: income 35.000, andere giften 4.000 of which 500 cultural: the maximum 3.500 + 125.
example : aftrekGiften p2026 35000 { andere := 4000, andereCultureel := 500 } = 3625 := by
  decide +kernel

-- [Giften], [FI 2026], [FI 2027]: a periodieke cultural gift of 500 counts for 625.
example : aftrekGiften p2026 35000 { periodiek := 500, periodiekCultureel := 500 } = 625 ∧
    aftrekGiften p2027 35000 { periodiek := 500, periodiekCultureel := 500 } = 625 := by
  decide +kernel

-- [Periodiek]: income 27.000, gifts 450: threshold 270, deduction 180.
example : aftrekGiften p2026 27000 { andere := 450 } = 180 := by decide +kernel

-- [FI 2026]: a volunteer waives 600 and has 750 of costs. «Het bedrag van de aftrekbare gift is
-- € 600 + € 150 (€ 750 min € 600) = € 750.»
example : vrijwilligersgift 600 750 = 750 := by decide +kernel

-- [Kst 36202]: the maximum, then 250.000, covers the total of all periodieke
-- giften: 220.000 and 60.000 are treated like 280.000. Under the 2026 maximum nothing is cut.
example :
    aftrekGiften { p2026 with maximumPeriodiekeGiften := 250000 } 0 { periodiek := 220000 + 60000 }
      = 250000 ∧
    aftrekGiften p2026 0 { periodiek := 280000 } = 280000 := by decide +kernel

-- [Kst 36342], voorbeeld 1: a work of art lent for five years, thought to be
-- worth 500.000 and appraised at 400.000: 80.000 a year.
example : giftenInNatura false (500000 / 5) (400000 / 5) = 80000 := by decide +kernel

-- [Kst 36342], voorbeeld 2: partners, 2.000 a year (with an invoice) and 240.000 a year, appraised
-- at 200.000. «Dat betekent dat A en B voor de aangifte moeten uitgaan van periodieke giften in
-- natura van € 202.000 per jaar».
example : giftenInNatura true (2000 + 240000) (2000 + 200000) = 202000 := by decide +kernel

-- Own example: above the limit without proof nothing counts; up to the limit no proof is needed.
example : giftenInNatura false 10001 0 = 0 ∧ giftenInNatura false 10000 0 = 10000 ∧
    giftenInNatura true 20000 0 = 20000 := by decide +kernel

-- Own example: gifts under an obligation from before 4 October 2022 do not use up the maximum in
-- 2026. In 2027 they fall under it, also when there are no other gifts.
example :
    let g : Giften := { periodiek := 2000000, periodiekOudeVerplichting := 300000 }
    aftrekPeriodiekeGiften p2026 g = 1800000 ∧ aftrekPeriodiekeGiften p2027 g = 1500000 ∧
      aftrekPeriodiekeGiften p2027 { periodiekOudeVerplichting := 2000000 } = 1500000 := by
  decide +kernel

-- Own example: the € 60 applies up to an income of 6.000, also with no or a negative income; then
-- nothing is deductible, because the maximum is nil.
example : drempelAndereGiften 6000 = 60 ∧ drempelAndereGiften 6001 = 60.01 ∧
    drempelAndereGiften (-5000) = 60 ∧ aftrekAndereGiften (-5000) 1000 0 = 0 := by decide +kernel

/-! ### The worksheet of [FI 2025], [FI 2026] and [FI 2027]

Its row M raises the 10% maximum with the increase on both kinds of gifts («Neem over: F plus B.»).
Art. 6.39a lid 3 raises it only with the increase on andere giften; so does [C-biljet 2025]
(«Neem over van F.»). -/

/-- Income 10.000, periodiek cultural 4.000, andere giften 3.000 of which 1.000 cultural. By the
statute the andere giften give 1.250; with the worksheet's maximum (1.000 + 250 + 1.000) they would
give 2.250. Own example. -/
theorem werkblad_wijkt_af_van_wet :
    let g : Giften := { periodiek := 4000, periodiekCultureel := 4000,
                        andere := 3000, andereCultureel := 1000 }
    aftrekAndereGiften 10000 g.andere g.verhogingAndereGiften = 1250 ∧
      min (voorZoverMeerDan (g.andere + g.verhogingAndereGiften) (drempelAndereGiften 10000))
        (pct 10 * 10000 + g.verhogingAndereGiften + g.verhogingPeriodiek) = 2250 := by
  decide +kernel

/-! ## Specifieke zorgkosten -/

/-- Figures for the two court cases, about 2012 and 2014. At an income between 7.457 and 39.618 the
threshold was 1,65% of it, as in 2026. The courts applied the 113%, so the income limit of the
increase is set high enough. -/
@[modelkeuze "drempel 2012 en 2014, middelste schijf; inkomensgrens niet opgezocht; rechtspraak"]
def pRechtspraak : Parameters :=
  { p2026 with drempelgrens := 7457, drempelgrensHoog := 39618, verhogingsgrens := 33670 }

/-- [RBDHA 2017], tax year 2014: income 33.670, over the AOW age, doctor 121, transport 236,
aids 121. The court: «te worden verhoogd met 113%, ofwel tot € 882», threshold 555, deduction 327.
Exact 881,41 - 555,555 = 325,855; the court rounds each step in her favour. The doctor's bill is
not increased. -/
theorem verhoging_113_procent :
    let h : Huishouden := { verzamelinkomen := 33670, aowLeeftijd := true }
    let z : Zorgkosten := { geneeskundigeHulp := 121, vervoer := 236, hulpmiddelen := 121 }
    z.naVerhoging pRechtspraak h = 881.41 ∧
      drempelZorgkosten pRechtspraak false 33670 = 555.555 ∧
      aftrekZorgkosten pRechtspraak h z = 325.855 := by
  decide +kernel

-- [GHARL 2015] r.o. 2.3, tax year 2012, as filed: medicines 3, changes to the home
-- 1.113 (deductible then, no longer), transport 1.180, clothing 310, dentist 18. Printed
-- 5.569 - 519 = 5.050; exact 5.568,78 - 519,255 = 5.049,525.
example :
    aftrekZorgkosten pRechtspraak { verzamelinkomen := 31470, aowLeeftijd := true }
      { medicijnen := 3, hulpmiddelen := 1113, vervoer := 1180, kleding := 310,
        geneeskundigeHulp := 18 } = 5049.525 := by decide +kernel

-- [GHARL 2015] r.o. 2.5, the same case as decided, without the transport: printed 3.055 - 519 =
-- 2.536; exact 2.536,125.
example :
    aftrekZorgkosten pRechtspraak { verzamelinkomen := 31470, aowLeeftijd := true }
      { medicijnen := 3, hulpmiddelen := 1113, kleding := 310, geneeskundigeHulp := 18 }
      = 2536.125 := by decide +kernel

-- [Kst 31706], annex, rows 13 to 15, for 2009: costs of 720 for someone of 65 or
-- older. Printed 1.534 - 218 = 1.316; exact 1.533,6 - 218 = 1.315,6. The other two columns (477 and
-- 407) are 720 minus a printed threshold, without any increase; their incomes are not printed.
example :
    aftrekZorgkosten { p2026 with drempelbedrag := 218 }
      { verzamelinkomen := 0, aowLeeftijd := true } { medicijnen := 720 } = 1315.6 := by
  decide +kernel

-- [FI 2026]: two diets that partly overlap. «U mag alleen het hoogste bedrag meetellen: € 1.500.»
example : dieetkosten p2026
    [[.koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrij,
      .koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrijTarwevrij]] = 1500 := by decide +kernel

-- [FI 2026]: different diets for one disease: «(€ 900 + € 550 =) € 1.450»; the same diet for COPD
-- and cystic fibrosis: 1.050 once.
example : dieetkosten p2026 [[.tarwevrij], [.koemelkeiwitvrijSojaEiwitvrij]] = 1450 ∧
    dieetkosten p2026 [[.energieverrijktEiwitverrijkt, .energieverrijktEiwitverrijkt]] = 1050 := by
  decide +kernel

-- [FI 2027]: the same three cases and amounts for 2027.
example :
    dieetkosten p2027 [[.koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrij,
      .koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrijTarwevrij]] = 1500 ∧
    dieetkosten p2027 [[.tarwevrij], [.koemelkeiwitvrijSojaEiwitvrij]] = 1450 ∧
    dieetkosten p2027 [[.energieverrijktEiwitverrijkt, .energieverrijktEiwitverrijkt]] = 1050 := by
  decide +kernel

-- [FI 2025]: the same three cases with the 2025 amounts: 2.000, 2.150 and 650.
example :
    dieetkosten p2025 [[.koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrij,
      .koemelkeiwitvrijKippeneiEiwitvrijSojaEiwitvrijTarwevrij]] = 2000 ∧
    dieetkosten p2025 [[.tarwevrij], [.koemelkeiwitvrijSojaEiwitvrij]] = 2150 ∧
    dieetkosten p2025 [[.energieverrijktEiwitverrijkt, .energieverrijktEiwitverrijkt]] = 650 := by
  decide +kernel

-- [FI 2026]: «Als u bijvoorbeeld vanaf 1 oktober extra uitgaven hebt, neemt u 3/12 van het
-- aftrekbare bedrag.» In 2026: 82,50, or 206,25 with proof of more than 660.
example : naarTijdsgelang 3 (kledingEnBeddengoed p2026 660) = 82.5 ∧
    naarTijdsgelang 3 (kledingEnBeddengoed p2026 661) = 206.25 := by decide +kernel

-- Own example, transport: 100 km by car and 12,50 parking, at € 0,23 in 2025 and € 0,25 in 2026.
example : vervoerskosten p2025 100 12.5 0 = 35.5 ∧ vervoerskosten p2026 100 12.5 0 = 37.5 ∧
    reiskostenZiekenbezoek 10 35.5 = 0 ∧ reiskostenZiekenbezoek 10.1 35.5 = 35.5 ∧
    vervoerBijLoopbeperking p2026 225 = 700 := by decide +kernel

/-! ### Boundary values (art. 6.17 lid 3, 6.19 and 6.20)

The limits of the Belastingdienst pages for 2026; the amounts are our own arithmetic. -/

-- The threshold for care costs, single and partners.
example : drempelZorgkosten p2026 false 9680 = 166 ∧ drempelZorgkosten p2026 true 9681 = 332 ∧
    drempelZorgkosten p2026 false 19360 = 319.44 ∧
    drempelZorgkosten p2026 false 41123 = 678.5295 ∧
    drempelZorgkosten p2026 false 51411 = 848.2815 ∧ drempelZorgkosten p2026 true 51411 = 848.2815 ∧
    drempelZorgkosten p2026 false 60000 = 1342.149 ∧
    drempelZorgkosten p2025 false 50635 = 835.4775 := by decide +kernel

-- The threshold of 2027 in [FI 2027]: «€ 168» up to 9.831, for partners «€ 336» up to 19.662, and
-- «€ 862 + 5,75% van het bedrag boven € 52.211». The 862 is 861,4815 rounded up.
example : drempelZorgkosten p2027 false 9831 = 168 ∧ drempelZorgkosten p2027 true 19662 = 336 ∧
    drempelZorgkosten p2027 false 52211 = 861.4815 ∧
    heleEuroOmhoog (drempelZorgkosten p2027 false 52211) = 862 ∧
    drempelZorgkosten p2027 false 60000 = 861.4815 + pct 5.75 * (60000 - 52211) := by
  decide +kernel

-- The threshold for gezinshulp jumps at each limit, because the percentage takes the whole income.
example : drempelGezinshulp p2026 39701 = 0 ∧ drempelGezinshulp p2026 39702 = 397.02 ∧
    drempelGezinshulp p2026 59549 = 595.49 ∧ drempelGezinshulp p2026 59550 = 1191 ∧
    drempelGezinshulp p2026 79387 = 1587.74 ∧ drempelGezinshulp p2026 79388 = 2381.64 := by
  decide +kernel

-- 2027, the limits of [FI 2027]: 40.319, 60.475 and 80.622.
example : drempelGezinshulp p2027 40319 = 0 ∧ drempelGezinshulp p2027 40320 = 403.2 ∧
    drempelGezinshulp p2027 60475 = 604.75 ∧ drempelGezinshulp p2027 60476 = 1209.52 ∧
    drempelGezinshulp p2027 80622 = 1612.44 ∧ drempelGezinshulp p2027 80623 = 2418.69 := by
  decide +kernel

-- The income limit of the increase, taken from the table of art. 2.10a, is the figure of the
-- Belastingdienst page "Verhoging specifieke zorgkosten": «Uw gezamenlijke drempelinkomen is niet
-- hoger dan € 41.123» (2026) and «[...] niet hoger dan € 40.502» (2025). [FI 2027] prints € 41.763.
example : p2025.verhogingsgrens = 40502 ∧ p2026.verhogingsgrens = 41123 ∧
    p2027.verhogingsgrens = 41763 := by decide +kernel

-- The increase: 113% when one full-year partner had the AOW age, also if it is the other one; a
-- part-year partner's age does not count; nothing above 41.123.
example :
    verhogingspercentage p2026 { verzamelinkomen := 41123, partner := true,
                                 aowLeeftijdPartner := true } = pct 113 ∧
    verhogingspercentage p2026 { verzamelinkomen := 41123, aowLeeftijdPartner := true } = pct 40 ∧
    verhogingspercentage p2026 { verzamelinkomen := 41124, aowLeeftijd := true } = 0 := by
  decide +kernel

/-! ## Weekenduitgaven voor gehandicapten -/

-- Own example: four days and 200 km: 52 + 46 = 98 in 2025, 52 + 50 = 102 in 2026 (€ 0,25 per
-- kilometre) and 56 + 50 = 106 in 2027 (€ 14 per day).
example : weekenduitgaven p2025 4 200 = 98 ∧ weekenduitgaven p2026 4 200 = 102 ∧
    weekenduitgaven p2027 4 200 = 106 := by decide +kernel

-- Own example: two halves, each rounded up, can exceed the whole: one day is 13, each partner
-- deducts 7. With kilometres the excess can be 1,75: two days and 81 km are 46,25, each partner
-- deducts 24.
example : weekenduitgavenHelft (weekenduitgaven p2026 1 0) = 7 ∧
    weekenduitgaven p2026 2 81 = 46.25 ∧
    weekenduitgavenHelft (weekenduitgaven p2026 2 81) = 24 := by decide +kernel

/-! ## Onderhoudsverplichtingen -/

-- [FI 2026]: half owner of the home where the ex-partner lives, eigenwoningforfait 1.200: 600.
example : aftrekOnderhoudsverplichtingen 0 0 (huisvestingExpartner 1200 (1 / 2)) = 600 := by
  decide +kernel

-- [C-biljet 2025]: the same step with a printed forfait of 1.500 gives 750. The 2025 table gives
-- 1.400 for the printed WOZ value of 400.000, so 700 by the statute.
example : huisvestingExpartner 1500 (1 / 2) = 750 ∧
    huisvestingExpartner (EigenWoning.eigenwoningforfait EigenWoning.p2025 400000) (1 / 2)
      = 700 := by decide +kernel

/-! ## The total, the split and the assessment -/

-- Own example, one couple: joint income 60.000, alimony 3.000, medicines 2.000, gifts 1.000 and
-- 500 left from last year. Above 41.123 nothing is increased: care 2.000 - 1.342,149, gifts
-- 1.000 - 600.
example : persoonsgebondenAftrek p2026 { verzamelinkomen := 60000, partner := true }
    { onderhoudsverplichtingen := 3000, zorgkosten := { medicijnen := 2000 },
      giften := { andere := 1000 } } 500 = 4557.851 := by decide +kernel

open NlTax.Inkomstenbelasting

/-- An employee: income `inkomen` from work, a persoonsgebonden aftrek of `aftrek`. -/
@[modelkeuze "testinvoer: werknemer met alleen loon"]
def werknemer (inkomen aftrek : Euro) : Aangifte where
  overigInkomenWerkEnWoning := inkomen
  arbeidsinkomen := inkomen
  persoonsgebondenAftrek := aftrek

/-- [FI 2026]: where partners put a gift deduction of 5.000. On 85.000 of income it saves «37,56%
van € 5.000 = € 1.878»; on 14.000 «35,75% van € 5.000 = € 1.788» (exact 1.787,50, before credits, as
the page does). Here from two whole assessments each. -/
theorem verdeling_giftenaftrek :
    verschuldigd jaar2026 (werknemer 85000 0) - verschuldigd jaar2026 (werknemer 85000 5000)
        = 1878 ∧
      gecombineerdeInkomensheffing jaar2026 (werknemer 14000 0)
        - gecombineerdeInkomensheffing jaar2026 (werknemer 14000 5000) = 1787.5 := by
  decide +kernel

-- [FI 2026], the same example: «42,148% van € 5.000 = € 2.108» (exact 2.107,40) includes the
-- falling algemene heffingskorting. The page says so for an income of 29.000, where the credit does
-- not fall yet and the deduction saves 1.787,50; it holds at 35.000.
example :
    verschuldigd jaar2026 (werknemer 35000 0) - verschuldigd jaar2026 (werknemer 35000 5000)
      = 2107.4 ∧
    verschuldigd jaar2026 (werknemer 29000 0) - verschuldigd jaar2026 (werknemer 29000 5000)
      = 1787.5 := by decide +kernel

/-- [FI 2027] par. 1.5.1, the same example for 2027: «38,02 % van € 5.000 = € 1.901» on 85.000 and
«35,84% van € 5.000 = € 1.792» on 14.000, before credits. Exact 1.900,5436 for the first: the fixed
amount of € 18.992 in the third row is 46 cents below the tax at the end of the second. In the whole
assessment he saves 1.952,24, because an income of 80.000 still has some algemene heffingskorting.
«42,18% van € 5.000 = € 2.109» holds at 36.000, not at the 30.000 of the page. -/
example :
    gecombineerdeInkomensheffing jaar2027 (werknemer 85000 0)
        - gecombineerdeInkomensheffing jaar2027 (werknemer 85000 5000) = 1900.5436 ∧
      heleEuroRekenkundig 1900.5436 = 1901 ∧
      gecombineerdeInkomensheffing jaar2027 (werknemer 14000 0)
        - gecombineerdeInkomensheffing jaar2027 (werknemer 14000 5000) = 1792 ∧
      verschuldigd jaar2027 (werknemer 85000 0) - verschuldigd jaar2027 (werknemer 85000 5000)
        = 1952.2376 ∧
      verschuldigd jaar2027 (werknemer 36000 0) - verschuldigd jaar2027 (werknemer 36000 5000)
        = 2109 ∧
      verschuldigd jaar2027 (werknemer 30000 0) - verschuldigd jaar2027 (werknemer 30000 5000)
        = 1792 := by decide +kernel

-- [KG]: a remainder of 10.000 and a box 1 income of 30.000 in 2018, 2019 and 2020.
-- It goes to the first year that can still be corrected: 20.000 is left of the income and nothing
-- of the remainder. With an income of 4.000 instead, 6.000 would go on to the next year.
example :
    inkomenWerkEnWoning jaar2026 (werknemer 30000 10000) = 20000 ∧
    restantVolgendJaar 10000 (persoonsgebondenAftrekBox1 jaar2026 (werknemer 30000 10000)) = 0 ∧
    restantVolgendJaar 10000 (persoonsgebondenAftrekBox1 jaar2026 (werknemer 4000 10000))
      = 6000 := by decide +kernel

-- The income for every threshold is the verzamelinkomen without the aftrek, so it does not change
-- when the aftrek goes into the assessment.
example :
    let vi := verzamelinkomen jaar2026 { werknemer 30000 0 with persoonsgebondenAftrek := 0 }
    let aftrek := persoonsgebondenAftrek p2026 { verzamelinkomen := vi }
      { zorgkosten := { medicijnen := 1000 } } 0
    vi = 30000 ∧ aftrek = 905 ∧
      verzamelinkomen jaar2026 { werknemer 30000 aftrek with persoonsgebondenAftrek := 0 } = vi ∧
      verzamelinkomen jaar2026 (werknemer 30000 aftrek) = 29095 := by decide +kernel

end NlTax.PersoonsgebondenAftrek.Tests
