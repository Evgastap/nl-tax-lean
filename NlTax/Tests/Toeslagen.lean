import NlTax.Toeslagen.Zorgtoeslag
import NlTax.Toeslagen.KindgebondenBudget

/-!
# Zorgtoeslag and kindgebonden budget 2026: official examples, checked by the Lean kernel

The notes `(working notes, not published)` (part C) and `kindgebonden-budget.md` (section
8) hold the full quotes. Each test runs the full household model (months, rounding, € 24 minimum,
wealth test) unless it says otherwise. The sheets print yearly amounts in cents; the exact amount
is checked, and the award is that amount rounded once (Awir art. 14 lid 4). Monthly figures are
display only: the law awards per year.

## Sources
* [Z] Dienst Toeslagen, "Berekening zorgtoeslag 2026" (TG 082 - 1Z61FD, January 2026)
* [T] Dienst Toeslagen, "Hoeveel zorgtoeslag krijg ik?" (table 2026)
* [P] Dienst Toeslagen, "Vanaf welk moment zijn wij toeslagpartners?"
* [A] Dienst Toeslagen, "Als je 18 jaar wordt, kun je zorgtoeslag krijgen"
* [K] Dienst Toeslagen, "Berekening kindgebonden budget 2026" (TG 081 - 1Z61FD, January 2026)
* [H] Handboek Toeslagen, hoofdstuk 23 Kindgebonden budget

## Not reproduced, with the reason
* [Z] voorbeeld 3 (Jan and Kathleen in Belgium, 1.092,48): persons insured abroad (Wzt art. 4a,
  woonlandfactor 0,8165) are not modelled. The exact figure is 1.092,47498.
* [K] voorbeeld 4 (Curaçao, 4.174,84): children abroad (Wkb art. 2 lid 12 to 14, factor 90%) are
  not modelled. The exact figure is 0,9 × 4.638,716 = 4.174,8444.
* No official number example was found for a partner during part of the year (zorgtoeslag), the
  18th birthday, a partner under 18, the 16th birthday increase or the wealth cliff; those are
  checked on the notes' own arithmetic, labelled "own arithmetic".
-/

namespace NlTax.Toeslagen.Tests

/-! ## Awir -/

section Awir

open Awir

-- [P]: «U trouwt op 14 mei 2027. U bent vanaf 1 juni 2027 toeslagpartners.» and «U trouwde op
-- 1 november 2026. U bent sinds 1 november 2026 toeslagpartners.» (Awir art. 5)
example : ingangsmaand 5 14 = 6 ∧ ingangsmaand 11 1 = 11 := by decide

-- Own arithmetic: the € 24 minimum after rounding. 23,49 gives nothing, 23,50 gives 24.
example : tegemoetkoming 23.49 = 0 ∧ tegemoetkoming 23.5 = 24 ∧ tegemoetkoming 1550.5 = 1551 := by
  decide +kernel

end Awir

/-! ## Zorgtoeslag -/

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

-- [A]: «Je krijgt dan de helft
-- van het toeslagbedrag voor iemand met een toeslagpartner ouder dan 18 jaar.» (Wzt art. 2 lid 4)
-- Own arithmetic: partners all year, joint income 20.000, one of them turns 18 in October:
-- 10/12 × 1.481,31148 + 2/12 × 2.962,62296 = 1.728,19673, award 1.728, whichever of the two
-- applies.
example :
    Awir.jaarbedrag (bedragInMaand p2026 (partners 20000 0) { partner := verzekerdVanaf18 10 })
        = 10 / 12 * (2962.62296 / 2) + 2 / 12 * 2962.62296 ∧
      zorgtoeslag p2026 (partners 20000 0) { partner := verzekerdVanaf18 10 } = 1728 ∧
      zorgtoeslag p2026 (partners 0 20000) { aanvrager := verzekerdVanaf18 10 } = 1728 := by
  decide +kernel

-- Own arithmetic (zorgtoeslag.md part C): single January to April, partner from May; own income
-- 25.000, partner 20.000. 4/12 × 1.550,44768 + 8/12 × (2.962,62296 − 13,73% × 15.264)
-- = 1.094,73307 (rounded), award 1.095.
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 25000, toetsingsinkomenPartner := 20000,
                                 partnerInMaand := Awir.vanafMaand 5 }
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

-- Own arithmetic (zorgtoeslag.md D5): the wealth cliff. One euro over € 146.011 (single) or
-- € 184.633 (joint, however divided) costs the whole year.
example : zorgtoeslag p2026 (alleenstaande 20000 146011) {} = 1550 ∧
    zorgtoeslag p2026 (alleenstaande 20000 146012) {} = 0 ∧
    zorgtoeslag p2026 (partners 10000 10000 184633 0) {} = 2963 ∧
    zorgtoeslag p2026 (partners 10000 10000 92317 92317) {} = 0 := by decide +kernel

-- Own arithmetic: with a partner for part of the year only the claimant's own wealth counts,
-- against the single limit, for all months (zorgtoeslag.md B6).
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 20000, partnerInMaand := Awir.vanafMaand 2,
                                 rendementsgrondslag := 146011, rendementsgrondslagPartner := 1 }
    zorgtoeslag p2026 h {} = 2845 := by decide +kernel

end Zorgtoeslag

/-! ## Kindgebonden budget -/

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

-- [H] par. 1.6: «Het eerste kind van A wordt geboren op 1 augustus. A kan niet eerder dan per 1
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

-- [H] par. 1.10: «Een ouder heeft van januari tot en met april geen partner. Vanaf mei heeft de
-- ouder wel een partner. Deze ouder heeft dat jaar dan recht op 4/12e van de ALO-kop.» Own
-- arithmetic (kindgebonden-budget.md section 8): parent 20.000, partner 15.000, one child under
-- 12: 4/12 × 5.996 + 8/12 × 2.580 = 3.718,6667, award 3.719; the ALO-kop part is 4/12 × 3.416.
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 20000, toetsingsinkomenPartner := 15000,
                                 partnerInMaand := Awir.vanafMaand 5 }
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

-- Own arithmetic (kindgebonden-budget.md section 9): a single parent with 20.000 and one child
-- under 12 gets 5.996; with a partner without income 2.580; with a partner of 20.000 2.515.
-- The wealth cliff: 146.011 gives 5.996, 146.012 nothing.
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

-- Own arithmetic (kindgebonden-budget.md section 7): kinderbijslag 2026 for a child in one age
-- group all year (295,07 + 295,07 + 298,40 + 298,40 and so on), and for a child born on 10 March
-- 2020: 5 on 1 January, 6 on 1 April, so 295,07 + 358,30 + 362,35 + 362,35 = 1.378,07.
example : kinderbijslag2026 3 3 3 3 = 1186.94 ∧ kinderbijslag2026 8 8 8 8 = 1441.30 ∧
    kinderbijslag2026 14 14 14 14 = 1695.64 ∧ kinderbijslag2026 5 6 6 6 = 1378.07 := by
  decide +kernel

end KindgebondenBudget

end NlTax.Toeslagen.Tests
