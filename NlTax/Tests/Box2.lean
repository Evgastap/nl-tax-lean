import NlTax.Box2.AanmerkelijkBelang

/-!
# Box 2: official worked examples, checked by the Lean kernel

B01 to B33 are the numbers of `(working notes, not published)`, which holds the full
quotes; [S..] are its source keys. Every published figure below is reproduced exactly; where the
source prints whole euros, the exact amount is checked too and the rounding (practice, not law: no
rule rounds box 2 income or tax) is named. Inputs the law leaves to the facts (market values, which
debts count, which assets are business assets) are taken from the example.

## Sources
* [S02] Belastingdienst, "Box 2: uitleg en tarieven", Internet Archive captures of 2025 and 2026
  (B01, B02); [S01] the live page (B03)
* [S03] Belastingdienst, "Inkomsten uit aanmerkelijk belang" (B04)
* [S04] Fiscale informatie 2026, 14 Aanmerkelijk belang (B05, B09, B16, B18, B26)
* [S06] Belastingdienst, "Excessief lenen van bv beperkt vanaf 2023" (B17)
* [S07] Toelichting C-biljet 2025 (B19 to B21)
* [S09] Belastingdienst, "Verlies omzetten in belastingkorting" (B27)
* [S10] MvT Wet excessief lenen bij eigen vennootschap, Kamerstuk 35 496, nr. 3 (B22)
* [S11] MvT Belastingplan 2023, Kamerstuk 36 202, nr. 3, par. 4.12 (B30)
* [S18] KG:003:2026:4 (B10); [S19] KG:003:2025:7 (B11); [S20] KG:003:2025:1 (B06);
  [S21] KG:003:2024:3 (B23); [S22] KG:003:2022:5 (B12); [S23] KG:003:2024:1 (B13);
  [S26] KG:003:2025:2 (B28)
* [S24] MvT Kamerstuk 32 129, nr. 3 (B14, B15)
* [S27] MvT Belastingplan 2026, Kamerstuk 36 812, nr. 3 (B31, B32)
* [S33] MvT Belastingplan 2019, Kamerstuk 35 026, nr. 3 (B33)

## Not reproduced, with the reason
* B03 (2027, 70.000 gives 16.514): 2027 law is adopted but not in the Staatsblad; the page rounds
  335,53 up to 336 where B01 and B02 round down; and the adopted text keeps € 16.866 in kolom III,
  which gives 17.201,53 (diagnosis below).
* B07 (2025 worksheet) is B02's formula: with every line rounded down it equals the statute.
* B08 (credits of qualifying non-residents): non-residents are not modelled.
* B13 (emigration): the gains are checked; the choice to net them is about te conserveren inkomen
  (art. 2.8), which is not modelled.
* B22 nos. 11 and 12: the 2023 flat rate and the collection law (Invorderingswet 1990).
* B24 (home debt without a mortgage): which debts count is a fact (art. 4.14a lid 6, 10a.23); no
  amount to compute.
* B25 (worksheets 23m and 23p): with C = D = H = 0 they are `maximumbedrag` and
  `saldoFictiefRegulierVoordeel`; with a partnership that ended they subtract the part allocated to
  the taxpayer, against UB IB 2001 art. 15ter lid 1 (E12), and partnerships that end are not
  modelled.
* B29 (1999, guilders, three years back): superseded law.
* B31, B32 (lucratief belang): the 36/31 multiplier starts in 2028; the printed tax also uses
  24,5% of 67.804 unrounded (16.611,98) instead of kolom III (diagnosis below).
* No official example was found for carry-back, average price, repayment of capital, liquidation
  or the persoonsgebonden aftrek in box 2 (box2-testcases.md, open questions 3, 6, 7); those rules
  are checked below on the notes' own arithmetic, labelled as such.
-/

namespace NlTax.Box2.Tests

open NlTax.Box2

/-! ## Parameter sets used only by these tests -/

/-- 2024, art. 2.12 as it then read. Stcrt. 2024, 38492 gives the 2024 limit and kolom III: «In de
in artikel 2.12 opgenomen tabel wordt ‘€ 67.000’ telkens vervangen door ‘€ 67.804’ en wordt
‘€ 16.415’ vervangen door ‘€ 16.611’». [S04] 2024 edition gives the rates: «Hierover betaalt u tot
een inkomen van € 67.000 24,50% belasting. Over het eventuele deel boven € 67.000 is het tarief
33%.» Only for B30. -/
@[modelkeuze "tabel 2024 (art. 2.12, tekst 2024); alleen voor test B30"]
def p2024 : Parameters where
  grensEersteSchijf := 67000
  bedragTweedeSchijf := 16415
  percentageEersteSchijf := pct 24.5
  percentageTweedeSchijf := pct 33
  maximumbedragSchulden := 500000

/-- 2022: one rate of 26,9% for all box 2 income ([S20]; box2-testcases.md table 1.3). Written as a
table whose two rows have the same rate and kolom III = 26,9% of the limit, which is the flat rate
exactly. Art. 4.14a did not exist yet (in force from 2023, Kamerstuk 35 496, nr. 3), so the
borrowing field is nil and unused. Only for B06. -/
@[modelkeuze "vlak tarief 2022 (26,9%) als tabel met twee gelijke rijen; alleen voor test B06"]
def p2022 : Parameters where
  grensEersteSchijf := 100
  bedragTweedeSchijf := 26.9
  percentageEersteSchijf := pct 26.9
  percentageTweedeSchijf := pct 26.9
  maximumbedragSchulden := 0

/-- The 2027 figures adopted on 15 December 2026, NOT in the Staatsblad on 2026-12-19
(Kamerstuk 37 053, gewijzigd voorstel). Art. II A: «In de in artikel 2.12 opgenomen tabel wordt in
de vierde kolom van die tabel het als eerste vermelde percentage vervangen door “23,5%” en het als
tweede vermelde percentage vervangen door “29%”.» Art. II B: «In de artikelen 4.14a, tweede lid,
4.14b, eerste en tweede lid, en 4.14c, eerste lid, wordt “€ 500.000” vervangen door “€ 420.000”.»
Kolom III stays € 16.866, as the adopted text leaves it; the limit stays € 68.843 (no indexation,
Belastingplan 2027 art. XLVIIIB). Only for the diagnosis of B03, B16 and B27. -/
@[modelkeuze "cijfers 2027 aangenomen, niet in Staatsblad gevonden; alleen diagnose B03, B16, B27"]
def p2027Aangenomen : Parameters :=
  { p2026 with percentageEersteSchijf := pct 23.5, percentageTweedeSchijf := pct 29,
               maximumbedragSchulden := 420000 }

/-! ## The table (art. 2.12) -/

/-- B01 [S02], 2026: «U ontvangt € 70.000 aan dividend [...] In totaal betaalt u € 17.224
(€ 16.866 + € 358) aan belasting.» Exact 17.224,67; the page rounds down. -/
theorem b01_dividend_70000 :
    belastingAanmerkelijkBelang p2026 70000 = 17224.67 ∧
      heleEuroOmlaag (belastingAanmerkelijkBelang p2026 70000) = 17224 := by
  decide +kernel

-- B02 [S02, capture 2025-04-24], 2025: «In totaal betaalt u € 17.291 (€ 16.611 plus € 680)».
-- Exact 17.291,76, rounded down. (B07, the 2025 worksheet, is the same formula.)
example : belastingAanmerkelijkBelang p2025 70000 = 17291.76 ∧
    heleEuroOmlaag (belastingAanmerkelijkBelang p2025 70000) = 17291 := by decide +kernel

-- Kolom III is 24,5% of the limit rounded down to whole euros, in 2026 and 2025 (box2.md 11.1).
example : heleEuroOmlaag (pct 24.5 * 68843) = p2026.bedragTweedeSchijf ∧
    heleEuroOmlaag (pct 24.5 * 67804) = p2025.bedragTweedeSchijf := by decide +kernel

-- So the exact tax falls from 16.866,535 at 68.843 to 16.866,31 at 68.844.
example : belastingAanmerkelijkBelang p2026 68843 = 16866.535 ∧
    belastingAanmerkelijkBelang p2026 68844 = 16866.31 := by decide +kernel

-- B03 diagnosis [S01], 2027, DO-NOT-USE: the page prints 16.178 + 336 = 16.514. The adopted text
-- (kolom III still 16.866) gives 17.201,53; with kolom III = 16.178 it would be 16.513,53, which is
-- 16.514 only when rounded half up.
example : belastingAanmerkelijkBelang p2027Aangenomen 70000 = 17201.53 ∧
    belastingAanmerkelijkBelang { p2027Aangenomen with bedragTweedeSchijf := 16178 } 70000
      = 16513.53 ∧
    heleEuroRekenkundig
      (belastingAanmerkelijkBelang { p2027Aangenomen with bedragTweedeSchijf := 16178 } 70000)
      = 16514 := by decide +kernel

/-! ## Reguliere voordelen and costs (art. 4.12 a, 4.15) -/

-- B04 [S03], 2026: «In uw aangifte geeft u onder reguliere voordelen het bruto dividend aan van
-- € 10.000. Over 2026 betaalt u hierover € 2.450 inkomstenbelasting.» The 1.500 dividend tax is a
-- voorheffing (art. 9.2 lid 1 b), not a cost (art. 4.15 lid 4 a).
example : (⟨10000, 0, 0⟩ : Voordelen).inkomenVoorPersoonsgebondenAftrek = 10000 ∧
    belastingAanmerkelijkBelang p2026 10000 = 2450 := by decide +kernel

-- B05 [S04 par. 14.4.2]: gross dividend 5.000, bank costs 250, dividend tax 750: income 4.750.
-- The tax (not printed) is 1.163,75.
example : (⟨5000, 250, 0⟩ : Voordelen).inkomenVoorPersoonsgebondenAftrek = 4750 ∧
    belastingAanmerkelijkBelang p2026 4750 = 1163.75 := by decide +kernel

-- B06 [S20], 2022 flat rate: «een regulier voordeel aangegeven van € 17.647 (verschuldigde belasting
-- 26,9% is € 4.747)». Exact 4.747,043, rounded down. The 17.647 (100/85 gross-up of the dividend
-- tax, Wet DB 1965 art. 6) is an input. The bonus shares themselves are no regulier voordeel
-- (art. 4.13 lid 3), so art. 4.26 adds nothing to the verkrijgingsprijs, as [S20] answers.
example : belastingAanmerkelijkBelang p2022 17647 = 4747.043 ∧
    heleEuroOmlaag (belastingAanmerkelijkBelang p2022 17647) = 4747 := by decide +kernel

/-! ## Disposals and the acquisition price (afdeling 4.6) -/

-- B09 [S04 par. 14.5.2]: sale to a son-in-law for 20.000, market value 35.000: «Als
-- overdrachtsprijs voor u en als aankoopprijs voor uw schoonzoon geldt in dat geval de waarde in het
-- economisch verkeer: € 35.000.»
example : (⟨20000, 0, 35000, false⟩ : Transactie).overdrachtsprijs = 35000 ∧
    (⟨20000, 0, 35000, false⟩ : Transactie).verkrijgingsprijs = 35000 := by decide +kernel

-- B10 [S18]: shares returned for nothing, value 5.000.000, acquisition price 1.000.000: «bedraagt
-- de overdrachtsprijs van de aandelen € 5.000.000. [...] zodat het vervreemdingsvoordeel
-- € 4.000.000 bedraagt.» [S18] reasons through art. 4.20 (the return is the consideration); the
-- route of art. 4.22 used here gives the same number. Tax if nothing else (not printed):
-- 1.235.524,67.
example : vervreemdingsvoordeel (⟨0, 0, 5000000, false⟩ : Transactie).overdrachtsprijs 1000000
      = 4000000 ∧
    belastingAanmerkelijkBelang p2026 4000000 = 1235524.67 := by decide +kernel

-- B11 [S19], death: A BV worth 850.000 (price 50.000), B BV worth 1.000.000 (price 1.200.000):
-- «A’s inkomen uit aanmerkelijk belang bedraagt derhalve € 600.000.» Death is a disposal without
-- consideration (art. 4.16 lid 1 e), so market value (art. 4.22). Art. 4.12a for the heir is not
-- modelled.
example :
    vervreemdingsvoordeel (⟨0, 0, 850000, false⟩ : Transactie).overdrachtsprijs 50000 = 800000 ∧
    vervreemdingsvoordeel (⟨0, 0, 1000000, false⟩ : Transactie).overdrachtsprijs 1200000
      = -200000 ∧
    (⟨0, 0, 800000 + -200000⟩ : Voordelen).inkomenVoorPersoonsgebondenAftrek = 600000 := by
  decide +kernel

-- B12 [S22]: B shares (price 100) sold for 10 to BV A, which the seller fully owns: «Het negatieve
-- vervreemdingvoordeel van € 90 mag X [...] niet in aanmerking nemen. Dit negatieve
-- vervreemdingsvoordeel wordt [...] gevoegd bij de verkrijgingsprijs van de aandelen in BV A.»
example : vervreemdingsvoordeel 10 100 = -90 ∧
    vervreemdingsvoordeelInAanmerking (-90) true = 0 ∧ nietGenomenVerlies (-90) true = 90 := by
  decide +kernel

-- B13 [S23], emigration (USE-RULE): A BV value 1.500, price 2.000; B BV value 3.000, price 500:
-- -500 and +2.500, together 2.000. Whether to net them is a choice for te conserveren inkomen.
example :
    vervreemdingsvoordeel (⟨0, 0, 1500, false⟩ : Transactie).overdrachtsprijs 2000 = -500 ∧
    vervreemdingsvoordeel (⟨0, 0, 3000, false⟩ : Transactie).overdrachtsprijs 500 = 2500 := by
  decide +kernel

/-! ### Roll-over at death and gift (USE-TOL: the 2026 text adds the 5% rule)

[S24] predates art. 4.17a lid 6 b. With the business part as published, the published numbers come
out; with the 2026 text (`ondernemingsvermogen`) the intermediate numbers change but the gain (nil)
and the heirs' or donee's price do not (box2-testcases.md B14, B15). -/

-- B14 [S24, onderdeel P]: value 1.000 (business 800, investments 200), price 300, two heirs: taxed
-- transfer price 200, price used 200, gain nil, 100 rolled over, «De verkrijgingsprijs voor B en C
-- bedraagt in totaal 300, dus 150 voor ieder.»
example :
    verkrijgingsprijsBijDoorschuiving 300 (1000 - 800) = 200 ∧
    vervreemdingsvoordeel (1000 - 800) (verkrijgingsprijsBijDoorschuiving 300 (1000 - 800)) = 0 ∧
    doorgeschovenVerkrijgingsprijs 300 200 = 100 ∧
    ((1000 - 800) + doorgeschovenVerkrijgingsprijs 300 200) / 2 = 150 := by decide +kernel

-- B14 under the 2026 text: business part 840, taxed 160, gain nil, heirs still 150 each.
example :
    ondernemingsvermogen 800 200 = 840 ∧
    vervreemdingsvoordeel (1000 - 840) (verkrijgingsprijsBijDoorschuiving 300 (1000 - 840)) = 0 ∧
    ((1000 - 840) + doorgeschovenVerkrijgingsprijs 300 (verkrijgingsprijsBijDoorschuiving 300
      (1000 - 840))) / 2 = 150 := by decide +kernel

-- B15 [S24, onderdeel Q]: gift of 30 of 90 shares (price 450 for all); the 30 are worth 300
-- (business 200, investments 100): taxed 100, price used 100 instead of 150, gain nil, donee 150,
-- donor keeps 60 shares at 300.
example :
    (⟨90, 450⟩ : Pakket).verkrijgingsprijsVan 30 = 150 ∧
    ((⟨90, 450⟩ : Pakket).verkoop 30).aantal = 60 ∧
    ((⟨90, 450⟩ : Pakket).verkoop 30).totaleVerkrijgingsprijs = 300 ∧
    nietVervreemdBijSchenking 300 200 0 = 200 ∧
    verkrijgingsprijsBijDoorschuiving 150 (300 - 200) = 100 ∧
    vervreemdingsvoordeel (300 - 200) 100 = 0 ∧
    (300 - 200) + doorgeschovenVerkrijgingsprijs 150 100 = 150 := by decide +kernel

-- B15 under the 2026 text: business part 210, taxed 90, gain nil, donee still 150.
example :
    nietVervreemdBijSchenking 300 (ondernemingsvermogen 200 100) 0 = 210 ∧
    vervreemdingsvoordeel (300 - 210) (verkrijgingsprijsBijDoorschuiving 150 (300 - 210)) = 0 ∧
    (300 - 210) + doorgeschovenVerkrijgingsprijs 150 (verkrijgingsprijsBijDoorschuiving 150
      (300 - 210)) = 150 := by decide +kernel

/-! ## Excessive borrowing (art. 4.13 lid 1 f, 4.14a, 4.14b) -/

/-- B16 [S04 "Voorbeeld" under Drempel], 2025 to 2027 with a base of 500.000 every year: debts
600.000, 650.000, 525.000 give +100.000, +50.000, -125.000, and the next maximum 525.000. «In 2026
is uw drempel (€ 500.000 + € 100.000 =) € 600.000. Op 31 december 2026 is uw lening € 650.000. [...]
U geeft in uw aangifte inkomstenbelasting 2026 € 50.000 aan als inkomsten uit aanmerkelijk belang.»
The 2027 step holds only with the old base (see the next example). -/
theorem b16_excessief_lenen :
    fictiefRegulierVoordeel 500000 0 600000 = 100000 ∧
    fictiefRegulierVoordeel 500000 100000 650000 = 50000 ∧
    fictiefRegulierVoordeel 500000 150000 525000 = -125000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 150000 525000) = 525000 := by
  decide +kernel

-- B16 with the adopted 2027 base of 420.000 (not law yet; our computation): -45.000.
example : fictiefRegulierVoordeel p2027Aangenomen.maximumbedragSchulden 150000 525000 = -45000 := by
  decide +kernel

-- B17 [S06], base 700.000 in 2023 and 500.000 after: debts 800.000, 850.000, 725.000 give
-- +100.000, +250.000, -125.000. «In 2025 is uw drempel (€ 500.000 + € 350.000 =) € 850.000.»
example :
    fictiefRegulierVoordeel 700000 0 800000 = 100000 ∧
    fictiefRegulierVoordeel 500000 100000 850000 = 250000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 100000 850000) = 850000 ∧
    fictiefRegulierVoordeel 500000 350000 725000 = -125000 := by decide +kernel

-- B18 [S04]: debt 900.000 in 2023 and 2024: «Dit is € 900.000 schuld - (€ 500.000 drempelbedrag
-- voor 2024 + € 200.000 fictief regulier voordeel 2023).»
example :
    fictiefRegulierVoordeel 700000 0 900000 = 200000 ∧
    fictiefRegulierVoordeel 500000 200000 900000 = 200000 := by decide +kernel

-- B19 [S07 p. 22] (USE-TOL): eldest child 500.000 (200.000 own-home debt) plus that child's partner
-- 250.000; the form gets 750.000 and 200.000. The amount that counts, 50.000, is not printed.
example : toegerekendeSchuldVerbondenPersoon 500000 (500000 + 250000) 200000 1 = 50000 := by
  decide +kernel

-- B20 [S07 p. 22, Voorbeeld 1]: child owes 1.500.000, of which 500.000 own-home debt; both
-- ex-partners have an aanmerkelijk belang: «U geeft beiden bij vraag 23g € 250.000 aan.» Below the
-- maximum, so no fictief voordeel (ours).
example : toegerekendeSchuldVerbondenPersoon 500000 1500000 500000 2 = 250000 ∧
    fictiefRegulierVoordeel 500000 0 250000 = 0 := by decide +kernel

-- B21 [S07, Voorbeeld 2]: the same parents as fiscal partners: 250.000 each (art. 4.14b lid 4),
-- counted once for the couple, 500.000 against one maximum of 500.000 (art. 4.14a lid 3): nil.
example : toegerekendeSchuldVerbondenPersoon 500000 1500000 500000 2
      + toegerekendeSchuldVerbondenPersoon 500000 1500000 500000 2 = 500000 ∧
    fictiefRegulierVoordeel 500000 0 500000 = 0 := by decide +kernel

/-- B22 [S10], the examples of the memorie van toelichting with a base of 500.000.
1: debt 700.000 gives 200.000 and a maximum of 700.000. 2: repaying to 400.000 gives «negatief
€ 200.000» (not 300.000) and the maximum is back at 500.000. 3: partners owe 600.000 and 700.000:
«Het bovenmatige gedeelte van de schulden bedraagt [...] dus € 800.000.» 4: all shares sold in year
2, debt 700.000 stays: -200.000 (art. 4.14a lid 5). 5: own 400.000 and a daughter's 700.000: «De
relevante schulden van X bedragen dan € 600.000», voordeel 100.000. 6: then the shares are given to
the daughter: she has 200.000, the father -100.000. 7: a son owes 1.200.000 to the company of both
partners: 350.000 each, joint income 700.000 minus 500.000 = 200.000 («Zij mogen dit inkomen
onderling verdelen op basis van artikel 2.17 Wet IB 2001.»). 10: death, the child inherits shares
and debt: «een negatief fictief regulier voordeel van € 200.000» for the deceased (debt taken as
nil), +200.000 for the heir. -/
theorem b22_memorie_van_toelichting :
    fictiefRegulierVoordeel 500000 0 700000 = 200000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 0 700000) = 700000 ∧
    fictiefRegulierVoordeel 500000 200000 400000 = -200000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 200000 400000) = 500000 ∧
    fictiefRegulierVoordeel 500000 0 (600000 + 700000) = 800000 ∧
    fictiefRegulierVoordeel 500000 200000 (schuldenEindeJaar 700000 false) = -200000 ∧
    fictiefRegulierVoordeel 500000 0
      (400000 + toegerekendeSchuldVerbondenPersoon 500000 700000 0 1) = 100000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 0 600000) = 600000 ∧
    fictiefRegulierVoordeel 500000 0 700000 = 200000 ∧
    fictiefRegulierVoordeel 500000 100000 (schuldenEindeJaar 400000 false) = -100000 ∧
    toegerekendeSchuldVerbondenPersoon 500000 1200000 0 2 = 350000 ∧
    fictiefRegulierVoordeel 500000 0 (350000 + 350000) = 200000 ∧
    fictiefRegulierVoordeel 500000 200000 0 = -200000 := by
  decide +kernel

-- B22 nos. 8 and 9 (USE-RULE, emigration, art. 4.14d): the exit gain is increased by the negative
-- amount that would follow with nil debt: 800.000 - 200.000 = 600.000 and 1.400.000 - 300.000 =
-- 1.100.000 conserved. Emigration itself is not modelled; this checks only the amount.
example : 800000 + fictiefRegulierVoordeel 500000 200000 0 = 600000 ∧
    1400000 + fictiefRegulierVoordeel 500000 300000 0 = 1100000 := by decide +kernel

-- B23 [S21], 2023 (base 700.000): a bank loan of 200.000 secured by the company counts; debts
-- 900.000: «Het totaalbedrag van de schulden bedraagt namelijk € 200.000 meer dan het
-- maximumbedrag». Which debts count is a fact; the amount follows.
example : fictiefRegulierVoordeel 700000 0 900000 = 200000 := by decide +kernel

/-! ## Losses (afdeling 4.10) -/

/-- B33 [S33]: AB income 2016 to 2025 of -300, -250, -200, -150, -100, -50, 0, 0, 0, +750. In 2025
the losses go in the order of art. XXXVI: 2016 (300), then 2019 (150), then 2017 (250), then 50 of
2020. «Hierna wordt het verlies geleden in 2019 verrekend met het inkomen van 2025 (en dus niet de
verliezen die zijn geleden in 2017 en 2018).» «Tot slot wordt (een deel van) het verlies geleden in
2020 verrekend met de [...] in 2025 nog resterende inkomen uit aanmerkelijk belang van 50.» Left
over (ours): 50 of 2020, 200 of 2018, 50 of 2021, in that order. -/
theorem b33_verliesvolgorde :
    (verrekenJaren ⟨2015, 0, []⟩ [-300, -250, -200, -150, -100, -50, 0, 0, 0, 750]).getLast?.map
        (fun r => (r.gebruikt, r.verrekend, r.stand.verliezen)) =
      some ([⟨2016, 300⟩, ⟨2019, 150⟩, ⟨2017, 250⟩, ⟨2020, 50⟩], 750,
        [⟨2020, 50⟩, ⟨2018, 200⟩, ⟨2021, 50⟩]) := by
  decide +kernel

-- B33 continued (ours): in 2026 the 2020 rest still goes first, and an income of 260 uses 50 of
-- 2020, then 200 of 2018, then 10 of 2021.
example :
    (verrekenJaar ⟨2025, 0, [⟨2020, 50⟩, ⟨2018, 200⟩, ⟨2021, 50⟩]⟩ 260).gebruikt =
      [⟨2020, 50⟩, ⟨2018, 200⟩, ⟨2021, 10⟩] := by decide +kernel

-- Carry-back, own example (no official one found): 5.000 of 2026 is still open and 2027 has a loss
-- of 8.000: 5.000 goes back to 2026, a loss of 3.000 of 2027 is left.
example :
    (verrekenJaar ⟨2026, 5000, []⟩ (-8000)).achterwaarts = 5000 ∧
    (verrekenJaar ⟨2026, 5000, []⟩ (-8000)).stand.verliezen = [⟨2027, 3000⟩] := by decide +kernel

-- A loss of 2019 has expired in 2026 (2019 + 6 = 2025): it is not used but stays on the list for
-- the belastingkorting of art. 4.53. One of 2018 (nine years) is still used.
example :
    verrekenMetVerliezen 2026 1000 [⟨2019, 100⟩, ⟨2018, 100⟩] = ([⟨2018, 100⟩], [⟨2019, 100⟩]) := by
  decide +kernel

/-- B26 [S04 par. 14.6.1]: a loss of 20.000 left after selling all shares in 2024, converted in
2026: «een belastingkorting van € 4.900 (24,50% van € 20.000)» and «tot uiterlijk 2033». The same
page's offset against 2024 (E4) and chapter 25's 2032 (E5) contradict art. 4.53 lid 4. -/
theorem b26_belastingkorting :
    belastingkortingVerlies p2026 20000 = 4900 ∧ laatsteJaarBelastingkorting 2026 2024 = 2033 := by
  decide +kernel

-- B27 [S09]: loss of 2025, converted in 2027: «tot uiterlijk 2034 (2025 + 9 jaar)». The 4.700 uses
-- the adopted 2027 rate of 23,5% (not law yet; diagnosis only).
example : laatsteJaarBelastingkorting 2027 2025 = 2034 ∧
    belastingkortingVerlies p2027Aangenomen 20000 = 4700 := by decide +kernel

-- B28 [S26]: loss of 2011, company dissolved in 2017, conversion from 2019: «In dit geval kan de
-- belastingkorting derhalve in 2019 en 2020 worden gebruikt.»
example : laatsteJaarBelastingkorting 2019 2011 = 2020 := by decide +kernel

/-! ## Partners (art. 2.17) -/

-- B30 [S11], 2024 table: «[...] een aanmerkelijkbelanghouder die inkomen uit aanmerkelijk belang
-- geniet van € 134.000 en de partners kiezen het inkomen gelijk over hen te verdelen, het lage
-- tarief van toepassing op het volledige inkomen uit aanmerkelijk belang van € 134.000.» Both
-- halves stay in the first bracket: 2 × 16.415 = 32.830 = 24,5% of 134.000 (not printed); all with
-- one partner it would be 38.525.
example :
    belastingAanmerkelijkBelang p2024 (toegerekendInkomen aandeelZonderKeuze 134000)
        + belastingAanmerkelijkBelang p2024 (toegerekendInkomen (1 - aandeelZonderKeuze) 134000)
      = 32830 ∧
    pct 24.5 * 134000 = 32830 ∧ belastingAanmerkelijkBelang p2024 134000 = 38525 := by
  decide +kernel

-- B30 in 2026 terms (ours): 137.686 split equally costs 33.733,07, with one partner 38.207,33.
example :
    belastingAanmerkelijkBelang p2026 (toegerekendInkomen aandeelZonderKeuze 137686)
        + belastingAanmerkelijkBelang p2026 (toegerekendInkomen (1 - aandeelZonderKeuze) 137686)
      = 33733.07 ∧
    belastingAanmerkelijkBelang p2026 137686 = 38207.33 := by decide +kernel

/-! ## Lucratief belang (B31, B32): DO-NOT-USE, diagnosis only

[S27] prints 31.592 for 116.129 and 93.592 for 316.129 with the 2025 rates «(€ 67.804 x 24,5%) +
(€ 48.325 x 31%)». The statute's kolom III gives 31.591,75 and 93.591,75; the printed figures are
the floor of 24,5% of 67.804 unrounded (16.611,98) plus the second bracket. -/

example : belastingAanmerkelijkBelang p2025 116129 = 31591.75 ∧
    heleEuroOmlaag (pct 24.5 * 67804 + pct 31 * 48325) = 31592 ∧
    belastingAanmerkelijkBelang p2025 316129 = 93591.75 ∧
    heleEuroOmlaag (pct 24.5 * 67804 + pct 31 * (316129 - 67804)) = 93592 := by decide +kernel

/-! ## The 5% test (art. 4.6 to 4.10): the notes' own examples, not official -/

-- Exactly 5% is an aanmerkelijk belang; 4,99% is not (box2.md 2.1, 12.1).
example : behoortTotAanmerkelijkBelang [{ aandelen := 5, geplaatst := 100 }] false false := by
  decide +kernel
example : ¬ behoortTotAanmerkelijkBelang [{ aandelen := 4.99, geplaatst := 100 }] false false := by
  decide +kernel
-- Art. 4.8: 4,9 of 100 issued, 5 bought back to be cancelled: 4,9 / 95 is over 5%.
example :
    behoortTotAanmerkelijkBelang [{ aandelen := 4.9, geplaatst := 100, ingekocht := 5 }] false false := by
  decide +kernel
-- Art. 4.7 (box2.md 2.2): 100 of 1.000 class B shares and none of 99.000 class A: 0,1% of all
-- capital but 10% of class B.
example : behoortTotAanmerkelijkBelang
    [{ aandelen := 0, geplaatst := 99000 }, { aandelen := 100, geplaatst := 1000 }] false false := by
  decide +kernel
-- Art. 4.6 «tezamen met zijn partner»: 3% each is 6% together, so both have one.
example : behoortTotAanmerkelijkBelang [{ aandelen := 3 + 3, geplaatst := 100 }] false false := by
  decide +kernel
-- Model choice: 3% in shares plus rights to 3% more is not added up.
example : ¬ behoortTotAanmerkelijkBelang
    [{ aandelen := 3, rechten := 3, geplaatst := 100 }] false false := by decide +kernel
-- Art. 4.10: 1% is box 2 when a parent has an aanmerkelijk belang in the company.
example : behoortTotAanmerkelijkBelang [{ aandelen := 1, geplaatst := 100 }] true false := by
  decide +kernel

/-! ## The notes' own worked examples (box2.md 15), not official -/

-- 15.1: single DGA, 2026. Dividend 80.000, interest 2.000, debt to the BV 560.000 (voordeel
-- 60.000), 20 of 100 shares bought for 25.000 in all sold for 30.000 minus 1.000 costs, loss of
-- 2023 of 10.000: income 162.000, belastbaar 152.000, tax 42.644,67; 80 shares keep 20.000.
example :
    fictiefRegulierVoordeel 500000 0 560000 = 60000 ∧
    (⟨100, 25000⟩ : Pakket).verkrijgingsprijsVan 20 = 5000 ∧
    ((⟨100, 25000⟩ : Pakket).verkoop 20).totaleVerkrijgingsprijs = 20000 ∧
    (⟨30000, 1000, 30000, true⟩ : Transactie).overdrachtsprijs = 29000 ∧
    inkomenUitAanmerkelijkBelang
      (⟨80000 + 60000, 2000, 29000 - 5000⟩ : Voordelen).inkomenVoorPersoonsgebondenAftrek 0
      = 162000 ∧
    (verrekenJaar ⟨2025, 0, [⟨2023, 10000⟩]⟩ 162000).verrekend = 10000 ∧
    belastingAanmerkelijkBelang p2026 (belastbaarInkomen 162000 10000) = 42644.67 := by
  decide +kernel

-- 15.2: partners with a joint 180.000: split equally 46.849,34, all to one partner 51.324,67,
-- each their own (168.750 / 11.250) 50.593,42, one at the limit 46.849,875.
example :
    belastingAanmerkelijkBelang p2026 (toegerekendInkomen aandeelZonderKeuze 180000)
        + belastingAanmerkelijkBelang p2026 (toegerekendInkomen (1 - aandeelZonderKeuze) 180000)
      = 46849.34 ∧
    belastingAanmerkelijkBelang p2026 180000 = 51324.67 ∧
    belastingAanmerkelijkBelang p2026 168750 + belastingAanmerkelijkBelang p2026 11250
      = 50593.42 ∧
    belastingAanmerkelijkBelang p2026 68843 + belastingAanmerkelijkBelang p2026 111157
      = 46849.875 := by decide +kernel

-- The persoonsgebonden aftrek in box 2 (no official example): 3.000 left after box 1 and box 3
-- lowers an income of 10.000 to 7.000, and does nothing to a loss of 2.000.
example : inkomenUitAanmerkelijkBelang 10000 3000 = 7000 ∧
    inkomenUitAanmerkelijkBelang (-2000) 3000 = -2000 := by decide +kernel

-- Repayment of capital and liquidation (no official example): 30.000 repaid on shares with price
-- 20.000 under the conditions of art. 4.13 lid 1 b gives 10.000 regulier and a price of nil; a
-- liquidation payment of 5.000 on price 8.000 gives nil and leaves 3.000, a loss of 3.000 when the
-- liquidation ends.
example : teruggaafRegulierVoordeel 30000 20000 true = 10000 ∧
    verkrijgingsprijsNaTeruggaaf 20000 30000 true = 0 ∧
    teruggaafRegulierVoordeel 30000 20000 false = 30000 ∧
    liquidatievoordeel 5000 8000 = 0 ∧ verkrijgingsprijsNaLiquidatieuitkering 5000 8000 = 3000 ∧
    vervreemdingsvoordeelBijOntbinding 3000 = -3000 := by decide +kernel

end NlTax.Box2.Tests
