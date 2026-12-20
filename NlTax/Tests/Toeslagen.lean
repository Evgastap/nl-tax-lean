import NlTax.Toeslagen.Zorgtoeslag
import NlTax.Toeslagen.KindgebondenBudget
import NlTax.Toeslagen.Huurtoeslag
import NlTax.Toeslagen.Kinderopvangtoeslag

/-!
# Tests: the four toeslagen against official examples

Every test is checked by the Lean kernel (`decide +kernel`). Each test runs the whole household
model (months, rounding, € 24 minimum, wealth test) unless it says otherwise. A test marked "own
arithmetic" is our own example where we found no official one.

The law awards a toeslag per year and rounds it once (Awir art. 14 lid 4). The official sheets also
print an amount per month, rounded down to whole euros; that is how the advance is paid, not law.
So a test checks the exact amount, the sheet's rounded month where it prints one, and the award for
the year.

In this file
1. Awir: the month rule and the € 24 minimum
2. Zorgtoeslag
3. Kindgebonden budget and kinderbijslag
4. Huurtoeslag
5. Kinderopvangtoeslag

Sources (Dienst Toeslagen unless another publisher is named; web pages read in December 2026)
* [Z] Berekening zorgtoeslag 2026, TG 082 - 1Z61FD, January 2026,
  https://download.belastingdienst.nl/toeslagen/docs/berekening_zorgtoeslag_tg0821z61fd.pdf
* [T] Hoeveel zorgtoeslag krijg ik?, table 2026,
  https://www.belastingdienst.nl/wps/wcm/connect/nl/zorgtoeslag/content/hoeveel-zorgtoeslag
* [P] Vanaf welk moment zijn wij toeslagpartners? (web page)
* [A] Als je 18 jaar wordt, kun je zorgtoeslag krijgen (web page)
* [K] Berekening kindgebonden budget 2026, TG 081 - 1Z61FD, January 2026,
 https://download.belastingdienst.nl/toeslagen/docs/berekening_kindgebonden_budget_tg0811z61fd.pdf
* [H23] Handboek Toeslagen, hoofdstuk 23 Kindgebonden budget,
  https://handboek.toeslagen.nl/htsn/23-kindgebonden-budget-kindgebonden-budget/
* [HB] Berekening huurtoeslag 2026, TG 083 - 1Z62FD,
  https://download.belastingdienst.nl/toeslagen/docs/berekening_huurtoeslag_tg0831z62fd.pdf
* [RO] Rijksoverheid, Werking en berekening huurtoeslag,
  https://www.rijksoverheid.nl/onderwerpen/huurtoeslag/werking-en-berekening-huurtoeslag
* [BV] Belastingdienst, Maximaal vermogen huurtoeslag,
 https://www.belastingdienst.nl/wps/wcm/connect/nl/huurtoeslag/content/maximaal-vermogen-huurtoeslag
* [BM] Belastingdienst, Wie telt als medebewoner?,
  https://www.belastingdienst.nl/wps/wcm/connect/nl/huurtoeslag/content/wie-telt-als-medebewoner
* [KB] Berekening kinderopvangtoeslag 2026, TG 080 - 1Z61FD, January 2026,
  https://download.belastingdienst.nl/toeslagen/docs/berekening_kinderopvangtoeslag_tg0801z61fd.pdf
* [NvT] Nota van toelichting, Staatsblad 2026, 391, table 3 (indicative amounts for 2026)
* [H22] Handboek Toeslagen, hoofdstuk 22 Kinderopvangtoeslag,
  https://handboek.toeslagen.nl/htsn/22-kinderopvangtoeslag-kinderopvangtoeslag/

Not reproduced, with the reason
* [Z] voorbeeld 3 (Jan and Kathleen in Belgium, € 1.092,48): people insured abroad (Wzt art. 4a,
  woonlandfactor 0,8165) are not in the model. The exact figure is 1.092,47498.
* [K] voorbeeld 4 (Curaçao, € 4.174,84): children abroad (Wkb art. 2 lid 12 to 14, factor 90%)
  are not in the model. The exact figure is 0,9 × 4.638,716 = 4.174,8444.
* [H22] € 8.550 (90% of € 9.500 paid out of € 10.000 billed): 90% is not a rate of 2026, and the
  model takes only the costs paid (Wko art. 1.5 lid 1).
* Belastingdienst, "Mijn kind woont thuis en verdient geld", voorbeeld 2, uses the exempt amount of
  2027 (€ 6.380). The same rule with the amount of 2026 is checked as own arithmetic.
* [BV] uses the wealth limits of 2027. The outcomes are the same with the limits of 2026, which are
  checked.
* We found no official example with numbers for a partner during part of the year (zorgtoeslag),
  the 18th birthday, a partner under 18, the higher amount from 16 or the wealth limits; those are
  own arithmetic.
-/

namespace NlTax.Toeslagen.Tests

/-- True in month `k` and every later month: a fact that starts in month `k`. -/
@[modelkeuze "testhulp: vanaf maand k"]
def vanafMaand (k m : ℕ) : Bool := decide (k ≤ m)

/-! ## 1. Awir -/

section Awir

open Awir

-- [P]: «U trouwt op 14 mei 2027. U bent vanaf 1 juni 2027 toeslagpartners.» and «U trouwde op
-- 1 november 2026. U bent sinds 1 november 2026 toeslagpartners.» (Awir art. 5)
example : ingangsmaand 5 14 = 6 ∧ ingangsmaand 11 1 = 11 := by decide

-- Own arithmetic: the € 24 minimum after rounding. 23,49 gives nothing, 23,50 gives 24.
example : tegemoetkoming 23.49 = 0 ∧ tegemoetkoming 23.5 = 24 ∧ tegemoetkoming 1550.5 = 1551 := by
  decide +kernel

end Awir

/-! ## 2. Zorgtoeslag -/

section Zorgtoeslag

open Zorgtoeslag

/-- A single person insured all year, with income `x` and wealth `w`. -/
@[modelkeuze "testhuishouden: alleenstaande"]
def alleenstaande (x : Euro) (w : Euro := 0) : Awir.Huishouden :=
  { toetsingsinkomen := x, rendementsgrondslag := w }

/-- Partners all year, with incomes `x` and `y` and wealth `w` and `v`. -/
@[modelkeuze "testhuishouden: partners het hele jaar"]
def partners (x y : Euro) (w v : Euro := 0) : Awir.Huishouden :=
  { toetsingsinkomen := x, toetsingsinkomenPartner := y, partnerInMaand := fun _ => true,
    rendementsgrondslag := w, rendementsgrondslagPartner := v }

/-- [Z] rekenvoorbeeld 1: single, toetsingsinkomen € 19.000. «Zorgtoeslag per jaar € 1.550,45»,
«Bedrag per maand € 129,20 (na afronding € 129)». Exact 1.550,44768; award 1.550; the month
figure 129 is 1.550 / 12 rounded down. -/
theorem z1_alleenstaande_19000 :
    Awir.jaarbedrag (bedragInMaand p2026 (alleenstaande 19000) {}) = 1550.44768 ∧
      zorgtoeslag p2026 (alleenstaande 19000) {} = 1550 ∧
      heleEuroOmlaag ((zorgtoeslag p2026 (alleenstaande 19000) {} : ℚ) / 12) = 129 := by
  decide +kernel

/-- [Z] rekenvoorbeeld 2: Rik (€ 7.000) applies; his wife Marit (€ 26.200) is a soldier and not
verzekerde, so 50%. «Normpremie = 4,289% x € 29.736 + 13,73% (€ 33.200 – € 29.736) = € 1.750,98»,
«Zorgtoeslag per jaar € 1.243,51», «(na afronding € 103)». Exact 1.243,50788; award 1.244. The
sheet's «Bedrag per maand € 103,02» is a misprint for 103,63; the rounded 103 matches. -/
theorem z2_partner_niet_verzekerd :
    Awir.jaarbedrag (bedragInMaand p2026 (partners 7000 26200) { partner := fun _ => false })
        = 1243.50788 ∧
      zorgtoeslag p2026 (partners 7000 26200) { partner := fun _ => false } = 1244 ∧
      heleEuroOmlaag
        ((zorgtoeslag p2026 (partners 7000 26200) { partner := fun _ => false } : ℚ) / 12)
        = 103 := by
  decide +kernel

-- [Z] stap 3: the maximum is € 1.550 single and € 2.963 with a partner (see also
-- `maximum_alleenstaande`, `maximum_partners`).
example : zorgtoeslag p2026 (alleenstaande 29736) {} = 1550 ∧
    zorgtoeslag p2026 (partners 20000 9736) {} = 2963 := by decide +kernel

-- [Z] stap 2: «Uw klant heeft geen recht op zorgtoeslag als het toetsingsinkomen hoger is dan:»
-- «€ 40.857 (aanvrager zonder toeslagpartner)» and «€ 51.142 (aanvrager met toeslagpartner)».
-- Exact amounts 23,53438 and 23,57916 at the limits, both awarded as 24.
example : zorgtoeslag p2026 (alleenstaande 40857) {} = 24 ∧
    zorgtoeslag p2026 (alleenstaande 40858) {} = 0 ∧
    zorgtoeslag p2026 (partners 40000 11142) {} = 24 ∧
    zorgtoeslag p2026 (partners 40000 11143) {} = 0 := by decide +kernel

-- [T] «Tabel zorgtoeslag per maand 2026», all 23 rows without a partner and all 44 with one
-- («Toetsingsinkomen tot», «Bedrag per maand»). Each month figure is the yearly award / 12,
-- rounded down (display rule, not law). The exact amount / 12 rounded down would miss single
-- 35.000 (68 against 69), joint 32.000 (220 against 221) and joint 44.500 (77 against 78).
example : ∀ r ∈ ([(29500, 129), (30000, 126), (30500, 120), (31000, 114), (31500, 109),
      (32000, 103), (32500, 97), (33000, 91), (33500, 86), (34000, 80), (34500, 74), (35000, 69),
      (35500, 63), (36000, 57), (36500, 51), (37000, 46), (37500, 40), (38000, 34), (38500, 28),
      (39000, 23), (39500, 17), (40000, 11), (40500, 6)] : List (ℚ × ℤ)),
    heleEuroOmlaag ((zorgtoeslag p2026 (alleenstaande r.1) {} : ℚ) / 12) = r.2 := by
  decide +kernel

example : ∀ r ∈ ([(29500, 246), (30000, 243), (30500, 238), (31000, 232), (31500, 226),
      (32000, 221), (32500, 215), (33000, 209), (33500, 203), (34000, 198), (34500, 192),
      (35000, 186), (35500, 180), (36000, 175), (36500, 169), (37000, 163), (37500, 158),
      (38000, 152), (38500, 146), (39000, 140), (39500, 135), (40000, 129), (40500, 123),
      (41000, 118), (41500, 112), (42000, 106), (42500, 100), (43000, 95), (43500, 89),
      (44000, 83), (44500, 78), (45000, 72), (45500, 66), (46000, 60), (46500, 55), (47000, 49),
      (47500, 43), (48000, 37), (48500, 32), (49000, 26), (49500, 20), (50000, 15), (50500, 9),
      (51000, 3)] : List (ℚ × ℤ)),
    heleEuroOmlaag ((zorgtoeslag p2026 (partners r.1 0) {} : ℚ) / 12) = r.2 := by
  decide +kernel

-- [A]: «Je krijgt dan de helft van het toeslagbedrag voor iemand met een toeslagpartner ouder dan
-- 18 jaar.» (Wzt art. 2 lid 4)
-- Own arithmetic: partners all year, joint income 20.000, one of them turns 18 in October:
-- 10/12 × 1.481,31148 + 2/12 × 2.962,62296 = 1.728,19673, award 1.728, whichever of the two
-- applies.
example :
    Awir.jaarbedrag (bedragInMaand p2026 (partners 20000 0) { partner := verzekerdVanaf18 10 })
        = 10 / 12 * (2962.62296 / 2) + 2 / 12 * 2962.62296 ∧
      zorgtoeslag p2026 (partners 20000 0) { partner := verzekerdVanaf18 10 } = 1728 ∧
      zorgtoeslag p2026 (partners 0 20000) { aanvrager := verzekerdVanaf18 10 } = 1728 := by
  decide +kernel

-- Own arithmetic: single January to April, partner from May; own income
-- 25.000, partner 20.000. 4/12 × 1.550,44768 + 8/12 × (2.962,62296 − 13,73% × 15.264)
-- = 1.094,73307 (rounded), award 1.095.
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 25000, toetsingsinkomenPartner := 20000,
                                 partnerInMaand := vanafMaand 5 }
    Awir.jaarbedrag (bedragInMaand p2026 h {}) = 4 / 12 * 1550.44768 + 8 / 12 * 866.87576 ∧
      zorgtoeslag p2026 h {} = 1095 := by
  decide +kernel

-- [A]: «Je wordt op 10 oktober van dit jaar 18 jaar. Je hebt dan vanaf 1 november recht op
-- zorgtoeslag.» (Wzt art. 1 lid 1 c) Own arithmetic for the amount, income 5.000:
-- 2/12 × 1.550,44768 = 258,40795 (rounded), award 258.
example :
    verzekerdVanaf18 10 10 = false ∧ verzekerdVanaf18 10 11 = true ∧
    Awir.jaarbedrag (bedragInMaand p2026 (alleenstaande 5000) { aanvrager := verzekerdVanaf18 10 })
        = 2 / 12 * 1550.44768 ∧
      zorgtoeslag p2026 (alleenstaande 5000) { aanvrager := verzekerdVanaf18 10 } = 258 := by
  decide +kernel

-- Own arithmetic: the wealth limit. One euro over € 146.011 (single) or
-- € 184.633 (joint, however divided) costs the whole year.
example : zorgtoeslag p2026 (alleenstaande 20000 146011) {} = 1550 ∧
    zorgtoeslag p2026 (alleenstaande 20000 146012) {} = 0 ∧
    zorgtoeslag p2026 (partners 10000 10000 184633 0) {} = 2963 ∧
    zorgtoeslag p2026 (partners 10000 10000 92317 92317) {} = 0 := by decide +kernel

-- Own arithmetic: with a partner for part of the year only the claimant's own wealth counts,
-- against the single limit, for all months.
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 20000, partnerInMaand := vanafMaand 2,
                                 rendementsgrondslag := 146011, rendementsgrondslagPartner := 1 }
    zorgtoeslag p2026 h {} = 2845 := by decide +kernel

end Zorgtoeslag

/-! ## 3. Kindgebonden budget and kinderbijslag -/

section KindgebondenBudget

open KindgebondenBudget

/-- [K] rekenvoorbeeld 1: Richard (€ 25.000) and Kevin (€ 20.000), children of 4 and 8.
«Vermindering: € 5.859 x 7,6% € 445,28», «Totaal kindgebonden budget per jaar € 4.714,72».
Exact 4.714,716; award 4.715. -/
theorem k1_partners_twee_jonge_kinderen :
    let h : Awir.Huishouden := { toetsingsinkomen := 20000, toetsingsinkomenPartner := 25000,
                                 partnerInMaand := fun _ => true }
    let kinderen : List Kind := [{ geboortejaar := 2021, geboortemaand := 6 },
                                 { geboortejaar := 2017, geboortemaand := 6 }]
    Awir.jaarbedrag (bedragInMaand p2026 h kinderen) = 4714.716 ∧
      kindgebondenBudget p2026 h kinderen = 4715 := by
  decide +kernel

/-- [K] rekenvoorbeeld 2: Tim (€ 16.000) and Vera (€ 29.000), children of 16 and 13.
«Verhoging € 1.688,00», «Totaal kindgebonden budget per jaar € 6.402,72», «Bedrag per maand
€ 533,56». Exact 6.402,716; award 6.403. The sheet's text «€ 510 per maand» is a misprint. -/
theorem k2_partners_kinderen_16_en_13 :
    let h : Awir.Huishouden := { toetsingsinkomen := 16000, toetsingsinkomenPartner := 29000,
                                 partnerInMaand := fun _ => true }
    let kinderen : List Kind := [{ geboortejaar := 2009, geboortemaand := 12 },
                                 { geboortejaar := 2012, geboortemaand := 12 }]
    Awir.jaarbedrag (bedragInMaand p2026 h kinderen) = 6402.716 ∧
      kindgebondenBudget p2026 h kinderen = 6403 := by
  decide +kernel

/-- [K] rekenvoorbeeld 3: Mario, single parent, € 30.000, one child of 8. «Vermindering: € 264 x
7,6% € 20,06», «Totaal kindgebonden budget per jaar € 5.975,94». Exact 5.975,936; award 5.976. -/
theorem k3_alleenstaande_ouder_30000 :
    let kinderen : List Kind := [{ geboortejaar := 2018, geboortemaand := 3 }]
    Awir.jaarbedrag (bedragInMaand p2026 { toetsingsinkomen := 30000 } kinderen) = 5975.936 ∧
      kindgebondenBudget p2026 { toetsingsinkomen := 30000 } kinderen = 5976 := by
  decide +kernel

-- [K] stap 1 table: maximum single parent 5.996 (1 child) and 8.576 (2 children); partners 2.580
-- and 5.160; «Verhoging vanaf 3e kind € 2.580». [K] stap 4: single «tot en met € 29.736»,
-- partners «tot en met € 39.141» (joint income). These use the formula for one situation, not
-- the household model.
example : kindgebondenBudgetJaarbedrag p2026 false 1 0 0 29736 = 5996 ∧
    kindgebondenBudgetJaarbedrag p2026 false 2 0 0 29736 = 8576 ∧
    kindgebondenBudgetJaarbedrag p2026 true 1 0 0 39141 = 2580 ∧
    kindgebondenBudgetJaarbedrag p2026 true 2 0 0 39141 = 5160 ∧
    kindgebondenBudgetJaarbedrag p2026 true 3 0 0 39141 = 7740 := by decide +kernel

-- [H23] par. 1.6: «Het eerste kind van A wordt geboren op 1 augustus. A kan niet eerder dan per 1
-- september aanspraak maken op kindgebonden budget.» «Het enige kind van B wordt op 1 april 18
-- jaar. B kan uiterlijk tot 1 mei aanspraak maken op kindgebonden budget.» «Het kind van D wordt
-- op 1 juli 12 jaar. D heeft aanspraak op de verhoging ... per 1 augustus.»
example : aanspraakVoorKind p2026 { geboortejaar := 2026, geboortemaand := 8 } 8 = false ∧
    aanspraakVoorKind p2026 { geboortejaar := 2026, geboortemaand := 8 } 9 = true ∧
    aanspraakVoorKind p2026 { geboortejaar := 2008, geboortemaand := 4 } 4 = true ∧
    aanspraakVoorKind p2026 { geboortejaar := 2008, geboortemaand := 4 } 5 = false ∧
    isTwaalfTotZestien p2026 { geboortejaar := 2014, geboortemaand := 7 } 7 = false ∧
    isTwaalfTotZestien p2026 { geboortejaar := 2014, geboortemaand := 7 } 8 = true := by
  decide +kernel

-- [H23] par. 1.10: «Een ouder heeft van januari tot en met april geen partner. Vanaf mei heeft de
-- ouder wel een partner. Deze ouder heeft dat jaar dan recht op 4/12e van de ALO-kop.» Own
-- arithmetic for the amount: parent 20.000, partner 15.000, one child under
-- 12: 4/12 × 5.996 + 8/12 × 2.580 = 3.718,6667, award 3.719; the ALO-kop part is 4/12 × 3.416.
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 20000, toetsingsinkomenPartner := 15000,
                                 partnerInMaand := vanafMaand 5 }
    let kinderen : List Kind := [{ geboortejaar := 2020, geboortemaand := 1 }]
    Awir.jaarbedrag (bedragInMaand p2026 h kinderen) = 4 / 12 * 3416 + 2580 ∧
      kindgebondenBudget p2026 h kinderen = 3719 := by
  decide +kernel

-- Own arithmetic: partners, joint 30.000, one child turning 12 in May:
-- 5/12 × 2.580 + 7/12 × 3.304 = 3.002,3333, award 3.002.
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 30000, partnerInMaand := fun _ => true }
    kindgebondenBudget p2026 h [{ geboortejaar := 2014, geboortemaand := 5 }] = 3002 := by
  decide +kernel

-- Own arithmetic: partners, joint 50.000, one child turning 16 in May (the € 724 still in May):
-- 5/12 × (3.304 − 825,284) + 7/12 × (3.544 − 825,284) = 2.618,716, award 2.619.
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 50000, partnerInMaand := fun _ => true }
    Awir.jaarbedrag (bedragInMaand p2026 h [{ geboortejaar := 2010, geboortemaand := 5 }])
        = 2618.716 ∧
      kindgebondenBudget p2026 h [{ geboortejaar := 2010, geboortemaand := 5 }] = 2619 := by
  decide +kernel

-- Own arithmetic: single parent, income at most 29.736, only child turns 18 in March:
-- 3/12 × 6.960 = 1.740.
example : kindgebondenBudget p2026 { toetsingsinkomen := 25000 }
    [{ geboortejaar := 2008, geboortemaand := 3 }] = 1740 := by decide +kernel

-- Own arithmetic: a single parent with 20.000 and one child
-- under 12 gets 5.996; with a partner without income 2.580; with a partner of 20.000 2.515.
-- The wealth limit: 146.011 gives 5.996, 146.012 nothing.
example :
    let kinderen : List Kind := [{ geboortejaar := 2020, geboortemaand := 1 }]
    kindgebondenBudget p2026 { toetsingsinkomen := 20000 } kinderen = 5996 ∧
      kindgebondenBudget p2026 { toetsingsinkomen := 20000, partnerInMaand := fun _ => true }
        kinderen = 2580 ∧
      kindgebondenBudget p2026 { toetsingsinkomen := 20000, toetsingsinkomenPartner := 20000,
                                 partnerInMaand := fun _ => true } kinderen = 2515 ∧
      kindgebondenBudget p2026 { toetsingsinkomen := 20000, rendementsgrondslag := 146011 }
        kinderen = 5996 ∧
      kindgebondenBudget p2026 { toetsingsinkomen := 20000, rendementsgrondslag := 146012 }
        kinderen = 0 := by
  decide +kernel

-- Own arithmetic: kinderbijslag 2026 for a child in one age
-- group all year (295,07 + 295,07 + 298,40 + 298,40 and so on), and for a child born on 10 March
-- 2020: 5 on 1 January, 6 on 1 April, so 295,07 + 358,30 + 362,35 + 362,35 = 1.378,07.
example : kinderbijslag2026 3 3 3 3 = 1186.94 ∧ kinderbijslag2026 8 8 8 8 = 1441.30 ∧
    kinderbijslag2026 14 14 14 14 = 1695.64 ∧ kinderbijslag2026 5 6 6 6 = 1378.07 := by
  decide +kernel

end KindgebondenBudget

/-! ## 4. Huurtoeslag -/

section Huurtoeslag

open Huurtoeslag

/-- A tenant alone all year, with income `x` and wealth `w`. -/
@[modelkeuze "testhuishouden: huurder alleen"]
def huurderAlleen (x : Euro) (w : Euro := 0) : Awir.Huishouden :=
  { toetsingsinkomen := x, rendementsgrondslag := w }

/-- A home with the same rent and the same medebewoners all year. -/
@[modelkeuze "testwoning: vaste huur"]
def woning (huur : Euro) (medebewoners : ℕ := 0) (jongeren : Bool := false) : Woning :=
  { rekenhuur := fun _ => huur, aantalMedebewoners := fun _ => medebewoners,
    jongeren := fun _ => jongeren }

/-- [HB] voorbeeld 1: Sem, 20, alone, income € 22.000, rent € 600. Young household, so the
limit is € 498,20 and only part A counts: 498,20 − 202,52. «Totaal per maand € 295,68 (na
afronding € 295)». Year: 12 × 295,68 = 3.548,16, award 3.548. -/
theorem hb1_sem :
    bedragInMaand p2026 (huurderAlleen 22000) (woning 600 0 true) 1 = 295.68 ∧
      heleEuroOmlaag (bedragInMaand p2026 (huurderAlleen 22000) (woning 600 0 true) 1) = 295 ∧
      huurtoeslag p2026 (huurderAlleen 22000) (woning 600 0 true) = 3548 := by
  decide +kernel

/-- [HB] voorbeeld 2: Demi (30, € 26.000) and Sophie (27, € 8.000) with a child of 2, rent
€ 1.200. Three persons: A 297,49, B 172,861, C 67,516, reduction 45,8333. «Totaal per maand
€ 492,03 (na afronding € 492)». Exact 492,03366...; year 5.904,404, award 5.904. -/
theorem hb2_demi_en_sophie :
    let h : Awir.Huishouden :=
      { toetsingsinkomen := 26000, toetsingsinkomenPartner := 8000,
        partnerInMaand := fun _ => true }
    bedragInMaand p2026 h (woning 1200 1) 1 = 1476101 / 3000 ∧
      heleEuroOmlaag (bedragInMaand p2026 h (woning 1200 1) 1) = 492 ∧
      huurtoeslag p2026 h (woning 1200 1) = 5904 := by
  decide +kernel

/-- [HB] voorbeeld 3: Marina, 69, alone, income € 29.000, rent € 710. A 295,68, B 137,67,
reduction 125,4375. «Totaal per maand € 307,91 (na afronding € 307)». Exact 307,9125; year
3.694,95, award 3.695. Nothing special for the AOW age. -/
theorem hb3_marina :
    bedragInMaand p2026 (huurderAlleen 29000) (woning 710) 1 = 307.9125 ∧
      heleEuroOmlaag (bedragInMaand p2026 (huurderAlleen 29000) (woning 710) 1) = 307 ∧
      huurtoeslag p2026 (huurderAlleen 29000) (woning 710) = 3695 := by
  decide +kernel

-- [RO]: «De basishuur is € 202,52 voor eenpersoonshuishoudens en € 200,71 voor huishoudens van
-- twee personen of meer.»
example : basishuur p2026 1 = 202.52 ∧ basishuur p2026 2 = 200.71 ∧ basishuur p2026 4 = 200.71 := by
  decide +kernel

-- [BM]: «Uw medebewoner staat vanaf 4 mei op uw adres ingeschreven.
-- Wij tellen deze persoon dan vanaf 1 juni mee voor de huurtoeslag.» Likewise 1 July from 1 July
-- (Awir art. 5).
example : Awir.ingangsmaand 5 4 = 6 ∧ Awir.ingangsmaand 7 1 = 7 := by decide

-- [BV], with the 2026 limits (38.479 and 76.958):
-- 35.000 with a partner who has 20.000: a right; tenant 10.000 with his mother (45.000) living in:
-- no right; tenant 10.000 with a child of 27 (40.000): no right; tenant 30.000 with a child of 17
-- (10.000, counted with the parent): no right.
example :
    Awir.vermogenstoets p2026.awir
        { toetsingsinkomen := 0, partnerInMaand := fun _ => true, rendementsgrondslag := 35000,
          rendementsgrondslagPartner := 20000 } = true ∧
      Awir.vermogenstoetsMedebewoners p2026.awir
        { toetsingsinkomen := 0, rendementsgrondslagMedebewoners := [45000] } = false ∧
      Awir.vermogenstoetsMedebewoners p2026.awir
        { toetsingsinkomen := 0, rendementsgrondslagMedebewoners := [40000] } = false ∧
      Awir.vermogenstoets p2026.awir (huurderAlleen 0 (30000 + 10000)) = false := by
  decide +kernel

-- Own arithmetic: a child under 23 earning 12.000 counts for
-- 12.000 − 6.218 = 5.782 (Awir art. 7 lid 6). The official page shows 12.000 − 6.380 with the
-- amount of 2027.
example : Awir.inkomenMedebewoner Awir.p2026 true 12000 = 5782 := by decide +kernel

-- Own arithmetic: alone, rent 700, income 15.000, turns 21 on 1 July, so
-- the high limit counts from July (Awir art. 5). 6 × 295,68 + 6 × 426,85 = 4.335,18, award 4.335.
example :
    let w : Woning := { rekenhuur := fun _ => 700,
                        jongeren := fun m => !vanafMaand (Awir.ingangsmaand 7 1) m }
    (Awir.maanden.map (bedragInMaand p2026 (huurderAlleen 15000) w)).sum = 4335.18 ∧
      huurtoeslag p2026 (huurderAlleen 15000) w = 4335 := by
  decide +kernel

end Huurtoeslag

/-! ## 5. Kinderopvangtoeslag -/

section Kinderopvangtoeslag

open Kinderopvangtoeslag

/-- Two parents, partners all year, with incomes `x` and `y`. -/
@[modelkeuze "testhuishouden: twee ouders"]
def ouders (x y : Euro) : Awir.Huishouden :=
  { toetsingsinkomen := x, toetsingsinkomenPartner := y, partnerInMaand := fun _ => true }

/-- A child with the same care every month. -/
@[modelkeuze "testkind: elke maand dezelfde opvang"]
def kind (soort : Opvangsoort) (uren : ℚ) (prijs : Euro) : KindInOpvang :=
  ⟨fun _ => ⟨soort, uren, prijs⟩⟩

/-- [KB] voorbeeld 1: parents with € 40.000 and € 20.000; one child, 122 hours of dagopvang at
€ 10,50. Costs € 1.281, 93,9%. «€ 1.202,86 per maand (afgerond naar beneden € 1.202)».
Exact 1.202,859; year 14.434,308, award 14.434. -/
theorem kb1_een_kind :
    bedragInMaand p2026 (ouders 40000 20000) { kinderen := [kind .dagopvang 122 10.50] } 1
        = 1202.859 ∧
      heleEuroOmlaag (bedragInMaand p2026 (ouders 40000 20000)
        { kinderen := [kind .dagopvang 122 10.50] } 1) = 1202 ∧
      kinderopvangtoeslag p2026 (ouders 40000 20000)
        { kinderen := [kind .dagopvang 122 10.50] } = 14434 := by
  decide +kernel

/-- [KB] voorbeeld 2: parents with € 100.000 and € 20.000. Child A: 87 hours of dagopvang at
€ 12,45 (capped to 11,23); child B: 65 hours of buitenschoolse opvang at € 10,10 (capped to 9,98).
A has more hours, so A is the first child at 60,6%; B gets 87,9%. «€ 1.162,28 (na afronding
€ 1.162)». Exact 592,06806 + 570,2073 = 1.162,27536; year 13.947,30, award 13.947. -/
theorem kb2_twee_kinderen :
    let g : Gezin :=
      { kinderen := [kind .dagopvang 87 12.45, kind .buitenschoolseOpvang 65 10.10] }
    bedragInMaand p2026 (ouders 100000 20000) g 1 = 1162.27536 ∧
      heleEuroOmlaag (bedragInMaand p2026 (ouders 100000 20000) g 1) = 1162 ∧
      kinderopvangtoeslag p2026 (ouders 100000 20000) g = 13947 := by
  decide +kernel

/-- [KB] voorbeeld 3: single parent with € 40.000; 240 hours with a gastouder at € 8,25, of
which 230 count. 96% of € 1.897,50. «€ 1.821,60 per maand (naar beneden afgerond € 1.821)».
Year 21.859,20, award 21.859. -/
theorem kb3_gastouder_230_uren :
    bedragInMaand p2026 { toetsingsinkomen := 40000 }
        { kinderen := [kind .gastouderopvang 240 8.25] } 1 = 1821.60 ∧
      heleEuroOmlaag (bedragInMaand p2026 { toetsingsinkomen := 40000 }
        { kinderen := [kind .gastouderopvang 240 8.25] } 1) = 1821 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 40000 }
        { kinderen := [kind .gastouderopvang 240 8.25] } = 21859 := by
  decide +kernel

/-- [KB] voorbeeld 4: parents with € 35.000 and € 15.000; 108 hours with a gastouder at € 9,52
(capped to 8,49). 96% of € 916,92. «€ 880,24 per maand (na afronding € 880)». Year 10.562,92,
award 10.563. Step 4 of the brochure prints «€ 35.000» as the joint income but uses € 50.000;
both give 96%. -/
theorem kb4_gastouder_boven_maximumprijs :
    bedragInMaand p2026 (ouders 35000 15000) { kinderen := [kind .gastouderopvang 108 9.52] } 1
        = 880.2432 ∧
      heleEuroOmlaag (bedragInMaand p2026 (ouders 35000 15000)
        { kinderen := [kind .gastouderopvang 108 9.52] } 1) = 880 ∧
      kinderopvangtoeslag p2026 (ouders 35000 15000)
        { kinderen := [kind .gastouderopvang 108 9.52] } = 10563 := by
  decide +kernel

/-- [NvT] table 3: two children, each two days a week in dagopvang at the median price € 11,53
(capped to 11,23). Column 2026: «KOT per jaar» € 24.666 (low and 1 × modal income), € 21.609
(2 × modal) and € 16.509 (€ 152.000); «Eigen bijdrage per jaar» € 1.714, € 4.772 and € 9.872.
The hours are not printed: 1.144 a year per child (2 × 11 hours × 52 weeks) is the only whole number
from 1.000 to 1.299 that gives all figures. 2 × modal is not printed either; row 32 (€ 92.292 to
€ 96.091) is the only row with the right rates, and € 94.000 lies in it. -/
theorem nvt_indicatieve_bedragen :
    let g : Gezin := { kinderen := [kind .dagopvang (1144 / 12) 11.53,
                                     kind .dagopvang (1144 / 12) 11.53] }
    kinderopvangtoeslag p2026 { toetsingsinkomen := 40000 } g = 24666 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 94000 } g = 21609 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 152000 } g = 16509 ∧
      heleEuroRekenkundig (11.53 * 2288 - somMaandbedragen p2026 { toetsingsinkomen := 40000 } g)
        = 1714 ∧
      heleEuroRekenkundig (11.53 * 2288 - somMaandbedragen p2026 { toetsingsinkomen := 94000 } g)
        = 4772 ∧
      heleEuroRekenkundig (11.53 * 2288 - somMaandbedragen p2026 { toetsingsinkomen := 152000 } g)
        = 9872 := by
  decide +kernel

/-- [H22] par. 1.8.2: a child in care 200 hours a month, but 240 in April, September and
November: «dan 2.490 uren (9 x 200 + 3 x 230)». -/
theorem h22_maandmaximum :
    let k : KindInOpvang := ⟨fun m => ⟨.dagopvang, if m = 4 ∨ m = 9 ∨ m = 11 then 240 else 200, 10⟩⟩
    (Awir.maanden.map (urenDieTellen p2026 (jaarmaximumUren p2026 { kinderen := [k] }) k)).sum
      = 2490 := by
  decide +kernel

/-- [H22] par. 1.8.3.3, «Jaarrecht»: a single parent works in March and April, keeps the right
three more months, and studies from September to December; the child is in care 150 hours every
month. «De aanvrager bouwt 2.070 uren (9 x 230) op», so all 1.800 hours of the year count, also
those in the months without work. -/
theorem h22_jaarrecht :
    let k : KindInOpvang := ⟨fun _ => ⟨.dagopvang, 150, 10⟩⟩
    let g : Gezin := { kinderen := [k], maandenAanvrager := 9 }
    jaarmaximumUren p2026 g = 2070 ∧
      (Awir.maanden.map (urenDieTellen p2026 (jaarmaximumUren p2026 g) k)).sum = 1800 := by
  decide +kernel

-- Own arithmetic: with 3 months of work and 230 hours every month the year maximum of 690 hours
-- is used up in January to March (the model's choice of order; the law is silent).
example :
    let k : KindInOpvang := ⟨fun _ => ⟨.dagopvang, 230, 10⟩⟩
    let g : Gezin := { kinderen := [k], maandenAanvrager := 3 }
    Awir.maanden.map (urenDieTellen p2026 (jaarmaximumUren p2026 g) k)
      = [230, 230, 230, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- Bijlage I at a band edge: € 56.412 is the last income at 96% and 96%; € 56.413 gives 95,5% and
-- 95,6%. An income with cents stays in the band of its whole euros.
example :
    percentageEersteKind p2026 56412 = 96 ∧ percentageVolgendKind p2026 56412.99 = 96 ∧
      percentageEersteKind p2026 56413 = 95.5 ∧ percentageVolgendKind p2026 56413 = 95.6 ∧
      percentageEersteKind p2026 1000000 = 36.5 ∧ percentageVolgendKind p2026 1000000 = 68.2 := by
  decide +kernel

end Kinderopvangtoeslag

end NlTax.Toeslagen.Tests
