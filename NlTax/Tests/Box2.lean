import NlTax.Box2.AanmerkelijkBelang

/-!
# Tests: box 2 against official worked examples

Every test is checked by the kernel (`decide +kernel`). Each published figure is reproduced exactly.
Where a source prints whole euros, the exact amount is checked too, and the rounding. That rounding
is Belastingdienst practice; no rule of law rounds box 2 income or tax. Market values, which debts
count and which assets are business assets are taken from the examples. A test marked "ours" is our
own example, not an official one.

In this file
1. The tax table (art. 2.12)
2. Dividend and costs (art. 4.12 a, 4.15)
3. Sales, gifts and death (afdeling 4.6)
4. Borrowing from the own company (art. 4.14a, 4.14b)
5. Losses and the belastingkorting (afdeling 4.10)
6. Partners (art. 2.17)
7. The 5% test (art. 4.6 to 4.10)
8. Whole cases and rules without an official example

Sources (Belastingdienst unless another publisher is named, accessed 19 December 2026; the figures
for 2027 on 24 December 2026)
* [Box 2] Box 2: uitleg en tarieven. The live page shows 2027; the texts for 2025 and 2026 come from
  the Internet Archive (copies of 24 April 2025 and 12 February 2026).
* [Inkomsten] Inkomsten uit aanmerkelijk belang.
* [FI 2026] Fiscale informatie 2026, hoofdstuk 14 Aanmerkelijk belang and 25 Te verrekenen
  verliezen; [FI 2027] the same chapters of Fiscale informatie 2027; [FI 2024] Fiscale informatie
  2024, the chapter Aanmerkelijk belang.
* [Excessief lenen] Excessief lenen van bv beperkt vanaf 2023.
* [Belastingkorting] Verlies omzetten in belastingkorting.
* [C-biljet 2025] Toelichting C-biljet 2025 (IB 316 - 1T51FD).
* Positions of the Kennisgroepen, named by number: KG:003:2022:5, KG:003:2024:1, KG:003:2024:3,
  KG:003:2025:1, KG:003:2025:2, KG:003:2025:7, KG:003:2026:4.
* [MvT 32129] Memorie van toelichting, Kamerstuk 32 129, nr. 3.
* [MvT 35026] Memorie van toelichting Belastingplan 2019, Kamerstuk 35 026, nr. 3.
* [MvT 35496] Memorie van toelichting Wet excessief lenen bij eigen vennootschap, Kamerstuk 35 496,
  nr. 3.
* [MvT 36202] Memorie van toelichting Belastingplan 2023, Kamerstuk 36 202, nr. 3.
* [MvT 36812] Memorie van toelichting Belastingplan 2026, Kamerstuk 36 812, nr. 3.
* Stcrt. 2024, 38492: the amounts of 2025, which it puts in place of those of 2024.
* The box 2 figures of 2027 are in Stb. 2026, 484 and 489 and Stcrt. 2026, 43889.

Official figures the law does not give
* [FI 2026] lets a belastingkorting of 2026 be set off against 2024 first, and in hoofdstuk 25 until
  2032. Art. 4.53 lid 4 gives 2026 to 2033.
* [FI 2027] hoofdstuk 14 still opens the rule on borrowing with € 500.000 for 31 December 2027; the
  law says € 420.000, as the rest of the page does. The last step of its example is wrong too (see
  `lening_van_eigen_bv_2026_en_2027`).
* [FI 2027] hoofdstuk 25 lets the belastingkorting for a loss of 2025 run until 2033. Art. 4.53
  lid 4 gives 2034, as hoofdstuk 14 and [Belastingkorting] do.
* [MvT 36812] uses 24,5% of € 67.804 without rounding instead of kolom III, so it is up to € 1
  higher.

Official examples not used: non-residents, emigration beyond the amounts below, home debts without
a mortgage (which debts count is a fact), partnerships that ended, the flat rate of 2023, the
collection of the tax, and the law of 1999. None was found for a loss that goes back a year, the
average price, repaid capital, a liquidation, or the persoonsgebonden aftrek in box 2.
-/

namespace NlTax.Box2.Tests

open NlTax.Box2

/-! ## Figures of other years, used only here -/

/-- The table of 2024: the limit and kolom III from Stcrt. 2024, 38492 («wordt ‘€ 67.000’ telkens
vervangen door ‘€ 67.804’ en wordt ‘€ 16.415’ vervangen door ‘€ 16.611’»), the rates from [FI 2024]
(«tot een inkomen van € 67.000 24,50% belasting. Over het eventuele deel boven € 67.000 is het
tarief 33%.»). -/
@[modelkeuze "tabel 2024 (art. 2.12, tekst 2024), alleen voor een test"]
def p2024 : Parameters where
  grensEersteSchijf := 67000
  bedragTweedeSchijf := 16415
  percentageEersteSchijf := pct 24.5
  percentageTweedeSchijf := pct 33
  maximumbedragSchulden := 500000

/-- 2022 had one rate, 26,9% (KG:003:2025:1). It is written as a table with the same rate in both
rows. The rule on borrowing did not exist yet, so that amount is nil and not used. -/
@[modelkeuze "vlak tarief 2022 (26,9%) als tabel met twee gelijke rijen, alleen voor een test"]
def p2022 : Parameters where
  grensEersteSchijf := 100
  bedragTweedeSchijf := 26.9
  percentageEersteSchijf := pct 26.9
  percentageTweedeSchijf := pct 26.9
  maximumbedragSchulden := 0

/-! ## 1. The tax table (art. 2.12) -/

/-- [Box 2], 2026: «U ontvangt € 70.000 aan dividend [...] In totaal betaalt u € 17.224 (€ 16.866 +
€ 358) aan belasting.» Exact € 17.224,67; the page rounds down. -/
theorem dividend_70000_in_2026 :
    belastingAanmerkelijkBelang p2026 70000 = 17224.67 ∧
      heleEuroOmlaag (belastingAanmerkelijkBelang p2026 70000) = 17224 := by
  decide +kernel

-- [Box 2], 2025: «In totaal betaalt u € 17.291 (€ 16.611 plus € 680)». Exact 17.291,76.
example : belastingAanmerkelijkBelang p2025 70000 = 17291.76 ∧
    heleEuroOmlaag (belastingAanmerkelijkBelang p2025 70000) = 17291 := by decide +kernel

-- Kolom III is the tax at the limit, rounded down to whole euros, in 2025, 2026 and 2027.
example : heleEuroOmlaag (pct 24.5 * 67804) = p2025.bedragTweedeSchijf ∧
    heleEuroOmlaag (pct 24.5 * 68843) = p2026.bedragTweedeSchijf ∧
    heleEuroOmlaag (pct 23.5 * 68843) = p2027.bedragTweedeSchijf := by decide +kernel

-- So the exact tax falls from 16.866,535 at 68.843 to 16.866,31 at 68.844.
example : belastingAanmerkelijkBelang p2026 68843 = 16866.535 ∧
    belastingAanmerkelijkBelang p2026 68844 = 16866.31 := by decide +kernel

/-- [Box 2], 2027: a dividend of € 70.000 costs € 16.514 (16.178 + 336). Exact € 16.513,53. The page
rounds to the nearest euro here, and down in its examples for 2025 and 2026. -/
theorem dividend_70000_in_2027 :
    belastingAanmerkelijkBelang p2027 70000 = 16513.53 ∧
      heleEuroRekenkundig (belastingAanmerkelijkBelang p2027 70000) = 16514 := by
  decide +kernel

-- [MvT 36812] prints 31.592 for an income of 116.129 and 93.592 for 316.129 in 2025: «(€ 67.804 x
-- 24,5%) + (€ 48.325 x 31%)». The table gives 31.591,75 and 93.591,75.
example : belastingAanmerkelijkBelang p2025 116129 = 31591.75 ∧
    heleEuroOmlaag (pct 24.5 * 67804 + pct 31 * 48325) = 31592 ∧
    belastingAanmerkelijkBelang p2025 316129 = 93591.75 ∧
    heleEuroOmlaag (pct 24.5 * 67804 + pct 31 * (316129 - 67804)) = 93592 := by decide +kernel

/-! ## 2. Dividend and costs (art. 4.12 a, 4.15) -/

-- [Inkomsten], 2026: «In uw aangifte geeft u onder reguliere voordelen het bruto dividend aan van
-- € 10.000. Over 2026 betaalt u hierover € 2.450 inkomstenbelasting.» The dividend tax of 1.500 is
-- not a cost (art. 4.15 lid 4 a).
example : (⟨10000, 0, 0⟩ : Voordelen).inkomenVoorPersoonsgebondenAftrek = 10000 ∧
    belastingAanmerkelijkBelang p2026 10000 = 2450 := by decide +kernel

-- [FI 2026] and [FI 2027] par. 14.4.2: gross dividend 5.000, bank costs 250, dividend tax 750:
-- income 4.750. The tax (not printed) is 1.163,75 in 2026 and 1.116,25 in 2027.
example : (⟨5000, 250, 0⟩ : Voordelen).inkomenVoorPersoonsgebondenAftrek = 4750 ∧
    belastingAanmerkelijkBelang p2026 4750 = 1163.75 ∧
    belastingAanmerkelijkBelang p2027 4750 = 1116.25 := by decide +kernel

-- KG:003:2025:1, year 2022: «een regulier voordeel aangegeven van € 17.647 (verschuldigde belasting
-- 26,9% is € 4.747)». Exact 4.747,043.
example : belastingAanmerkelijkBelang p2022 17647 = 4747.043 ∧
    heleEuroOmlaag (belastingAanmerkelijkBelang p2022 17647) = 4747 := by decide +kernel

/-! ## 3. Sales, gifts and death (afdeling 4.6) -/

-- [FI 2026] and [FI 2027] hoofdstuk 14: sale to a son-in-law for 20.000, market value 35.000: «Als
-- overdrachtsprijs voor u en als aankoopprijs voor uw schoonzoon geldt in dat geval de waarde in
-- het economisch verkeer: € 35.000.»
example : (⟨20000, 0, 35000, false⟩ : Transactie).overdrachtsprijs = 35000 ∧
    (⟨20000, 0, 35000, false⟩ : Transactie).verkrijgingsprijs = 35000 := by decide +kernel

-- KG:003:2026:4: shares returned for nothing, value 5.000.000, bought for 1.000.000: «bedraagt de
-- overdrachtsprijs van de aandelen € 5.000.000. [...] zodat het vervreemdingsvoordeel € 4.000.000
-- bedraagt.» The tax on that alone (not printed) is 1.235.524,67.
example : vervreemdingsvoordeel (⟨0, 0, 5000000, false⟩ : Transactie).overdrachtsprijs 1000000
      = 4000000 ∧
    belastingAanmerkelijkBelang p2026 4000000 = 1235524.67 := by decide +kernel

-- KG:003:2025:7, a death: A BV is worth 850.000 (bought for 50.000), B BV 1.000.000 (bought for
-- 1.200.000): «A’s inkomen uit aanmerkelijk belang bedraagt derhalve € 600.000.»
example :
    vervreemdingsvoordeel (⟨0, 0, 850000, false⟩ : Transactie).overdrachtsprijs 50000 = 800000 ∧
    vervreemdingsvoordeel (⟨0, 0, 1000000, false⟩ : Transactie).overdrachtsprijs 1200000
      = -200000 ∧
    (⟨0, 0, 800000 + -200000⟩ : Voordelen).inkomenVoorPersoonsgebondenAftrek = 600000 := by
  decide +kernel

-- KG:003:2022:5: shares bought for 100 are sold for 10 to BV A, which the seller owns: «Het
-- negatieve vervreemdingvoordeel van € 90 mag X [...] niet in aanmerking nemen. Dit negatieve
-- vervreemdingsvoordeel wordt [...] gevoegd bij de verkrijgingsprijs van de aandelen in BV A.»
example : vervreemdingsvoordeel 10 100 = -90 ∧
    vervreemdingsvoordeelInAanmerking (-90) true = 0 ∧ nietGenomenVerlies (-90) true = 90 := by
  decide +kernel

-- KG:003:2024:1, emigration: A BV is worth 1.500 (bought for 2.000), B BV 3.000 (bought for 500).
example :
    vervreemdingsvoordeel (⟨0, 0, 1500, false⟩ : Transactie).overdrachtsprijs 2000 = -500 ∧
    vervreemdingsvoordeel (⟨0, 0, 3000, false⟩ : Transactie).overdrachtsprijs 500 = 2500 := by
  decide +kernel

/-! ### Passing a business on

The two examples of [MvT 32129] are older than the rule that counts investments up to 5% as business
assets (art. 4.17a lid 6 b). Each is checked as published, and again under the text of 2026. The
amounts in between change; the gain (nil) and the price the heirs or the donee take over do not. -/

-- [MvT 32129], onderdeel P, a death: shares worth 1.000 (business 800, investments 200), bought for
-- 300, two heirs. Taxed part 200, price used 200, gain nil, 100 passed on: «De verkrijgingsprijs
-- voor B en C bedraagt in totaal 300, dus 150 voor ieder.»
example :
    verkrijgingsprijsBijDoorschuiving 300 (1000 - 800) = 200 ∧
    vervreemdingsvoordeel (1000 - 800) (verkrijgingsprijsBijDoorschuiving 300 (1000 - 800)) = 0 ∧
    doorgeschovenVerkrijgingsprijs 300 200 = 100 ∧
    ((1000 - 800) + doorgeschovenVerkrijgingsprijs 300 200) / 2 = 150 := by decide +kernel

-- The same in 2026: business part 840, taxed 160, gain nil, still 150 for each heir.
example :
    ondernemingsvermogen 800 200 = 840 ∧
    vervreemdingsvoordeel (1000 - 840) (verkrijgingsprijsBijDoorschuiving 300 (1000 - 840)) = 0 ∧
    ((1000 - 840) + doorgeschovenVerkrijgingsprijs 300 (verkrijgingsprijsBijDoorschuiving 300
      (1000 - 840))) / 2 = 150 := by decide +kernel

-- [MvT 32129], onderdeel Q, a gift of 30 of 90 shares (bought for 450 together). The 30 are worth
-- 300 (business 200, investments 100): taxed 100, price used 100 instead of 150, gain nil, price
-- for the donee 150. The donor keeps 60 shares, bought for 300.
example :
    (⟨90, 450⟩ : Pakket).verkrijgingsprijsVan 30 = 150 ∧
    ((⟨90, 450⟩ : Pakket).verkoop 30).aantal = 60 ∧
    ((⟨90, 450⟩ : Pakket).verkoop 30).totaleVerkrijgingsprijs = 300 ∧
    nietVervreemdBijSchenking 300 200 0 = 200 ∧
    verkrijgingsprijsBijDoorschuiving 150 (300 - 200) = 100 ∧
    vervreemdingsvoordeel (300 - 200) 100 = 0 ∧
    (300 - 200) + doorgeschovenVerkrijgingsprijs 150 100 = 150 := by decide +kernel

-- The same in 2026: business part 210, taxed 90, gain nil, still 150 for the donee.
example :
    nietVervreemdBijSchenking 300 (ondernemingsvermogen 200 100) 0 = 210 ∧
    vervreemdingsvoordeel (300 - 210) (verkrijgingsprijsBijDoorschuiving 150 (300 - 210)) = 0 ∧
    (300 - 210) + doorgeschovenVerkrijgingsprijs 150 (verkrijgingsprijsBijDoorschuiving 150
      (300 - 210)) = 150 := by decide +kernel

-- Ours: a child pays 990.000 for shares worth 1.000.000 (business part 900.000), and the seller has
-- 15.000 of costs. The overdrachtsprijs of 985.000 is below what the child pays, so the untaxed
-- part is nil, not negative. Nor does a business worth less than nil leave room for investments.
example :
    (⟨990000, 15000, 1000000, false⟩ : Transactie).overdrachtsprijs = 985000 ∧
    nietVervreemdBijSchenking 985000 900000 990000 = 0 ∧
    ondernemingsvermogen (-100) 500 = -100 := by decide +kernel

/-! ## 4. Borrowing from the own company (art. 4.13 lid 1 f, 4.14a, 4.14b) -/

/-- [FI 2026], the example on the threshold, with € 500.000 in every year. Debts of € 600.000,
€ 650.000 and € 525.000 at the end of 2025, 2026 and 2027: «In 2026 is uw drempel (€ 500.000 +
€ 100.000 =) € 600.000. Op 31 december 2026 is uw lening € 650.000. [...] U geeft in uw aangifte
inkomstenbelasting 2026 € 50.000 aan als inkomsten uit aanmerkelijk belang.» The repayment in 2027
gives € 125.000 back. -/
theorem lening_van_eigen_bv_drie_jaren :
    fictiefRegulierVoordeel 500000 0 600000 = 100000 ∧
    fictiefRegulierVoordeel 500000 100000 650000 = 50000 ∧
    fictiefRegulierVoordeel 500000 150000 525000 = -125000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 150000 525000) = 525000 := by
  decide +kernel

-- Ours: with the € 420.000 of 2027, that last year gives 45.000 back.
example : fictiefRegulierVoordeel p2027.maximumbedragSchulden 150000 525000 = -45000 := by
  decide +kernel

/-- [FI 2027] hoofdstuk 14, debts of € 600.000 and € 650.000 at the end of 2026 and 2027: «In 2027
is uw drempel (€ 420.000 + € 100.000 =) € 520.000. Op 31 december 2027 is uw lening € 650.000. [...]
U geeft in uw aangifte inkomstenbelasting 2027 € 130.000 aan als inkomsten uit aanmerkelijk belang.»

Not reproduced: the next step, a repayment of € 130.000 that would give − € 130.000. The page calls
that year 2027 again, keeps the € 420.000 and leaves the € 100.000 of 2026 out of the threshold.
With the € 340.000 of 2028 (Stb. 2026, 489, art. III) it gives − € 50.000. -/
theorem lening_van_eigen_bv_2026_en_2027 :
    fictiefRegulierVoordeel p2026.maximumbedragSchulden 0 600000 = 100000 ∧
    fictiefRegulierVoordeel p2027.maximumbedragSchulden 100000 650000 = 130000 ∧
    fictiefRegulierVoordeel 340000 (100000 + 130000) (650000 - 130000) = -50000 := by
  decide +kernel

-- [Excessief lenen], with € 700.000 in 2023 and € 500.000 after it: debts of 800.000, 850.000 and
-- 725.000. «In 2025 is uw drempel (€ 500.000 + € 350.000 =) € 850.000.»
example :
    fictiefRegulierVoordeel 700000 0 800000 = 100000 ∧
    fictiefRegulierVoordeel 500000 100000 850000 = 250000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 100000 850000) = 850000 ∧
    fictiefRegulierVoordeel 500000 350000 725000 = -125000 := by decide +kernel

-- [FI 2026]: a debt of 900.000 in 2023 and in 2024: «Dit is € 900.000 schuld - (€ 500.000
-- drempelbedrag voor 2024 + € 200.000 fictief regulier voordeel 2023).»
example :
    fictiefRegulierVoordeel 700000 0 900000 = 200000 ∧
    fictiefRegulierVoordeel 500000 200000 900000 = 200000 := by decide +kernel

-- [C-biljet 2025] p. 22: a child owes 500.000, of which 200.000 for the own home, and the child's
-- partner 250.000. The amount that counts (not printed) is 50.000.
example : toegerekendeSchuldVerbondenPersoon 500000 (500000 + 250000) 200000 1 = 50000 := by
  decide +kernel

-- [C-biljet 2025] p. 22, voorbeeld 1: a child owes 1.500.000, of which 500.000 for the own home.
-- Both parents, no longer partners, have an aanmerkelijk belang: «U geeft beiden bij vraag 23g
-- € 250.000 aan.» That is below the maximum, so nothing is taxed.
example : toegerekendeSchuldVerbondenPersoon 500000 1500000 500000 2 = 250000 ∧
    fictiefRegulierVoordeel 500000 0 250000 = 0 := by decide +kernel

-- [C-biljet 2025], voorbeeld 2: the same parents as partners: 250.000 each, 500.000 together
-- against one maximum of 500.000, so nothing is taxed.
example : toegerekendeSchuldVerbondenPersoon 500000 1500000 500000 2
      + toegerekendeSchuldVerbondenPersoon 500000 1500000 500000 2 = 500000 ∧
    fictiefRegulierVoordeel 500000 0 500000 = 0 := by decide +kernel

/-- The examples 1 to 7 and 10 of [MvT 35496] on borrowing from the own company, with a base of
€ 500.000. The comments say which line belongs to which example. -/
theorem lening_voorbeelden_memorie_van_toelichting :
    -- 1: a debt of 700.000 gives 200.000, and the maximum becomes 700.000
    fictiefRegulierVoordeel 500000 0 700000 = 200000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 0 700000) = 700000 ∧
    -- 2: paid back to 400.000: «negatief € 200.000», not 300.000; the maximum is 500.000 again
    fictiefRegulierVoordeel 500000 200000 400000 = -200000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 200000 400000) = 500000 ∧
    -- 3: partners owe 600.000 and 700.000: «Het bovenmatige gedeelte [...] dus € 800.000.»
    fictiefRegulierVoordeel 500000 0 (600000 + 700000) = 800000 ∧
    -- 4: all shares sold, the debt of 700.000 stays (art. 4.14a lid 5)
    fictiefRegulierVoordeel 500000 200000 (schuldenEindeJaar 700000 false) = -200000 ∧
    -- 5: own debt 400.000, a daughter owes 700.000: «€ 600.000» counts, so 100.000 is taxed
    fictiefRegulierVoordeel 500000 0
      (400000 + toegerekendeSchuldVerbondenPersoon 500000 700000 0 1) = 100000 ∧
    maximumbedrag 500000 (saldoFictiefRegulierVoordeel 500000 0 600000) = 600000 ∧
    -- 6: then the daughter is given the shares: 200.000 for her, 100.000 back for the father
    fictiefRegulierVoordeel 500000 0 700000 = 200000 ∧
    fictiefRegulierVoordeel 500000 100000 (schuldenEindeJaar 400000 false) = -100000 ∧
    -- 7: a son owes 1.200.000 to the company of two partners: 350.000 each, together 200.000 taxed
    toegerekendeSchuldVerbondenPersoon 500000 1200000 0 2 = 350000 ∧
    fictiefRegulierVoordeel 500000 0 (350000 + 350000) = 200000 ∧
    -- 10: at death, «een negatief fictief regulier voordeel van € 200.000» for the deceased
    fictiefRegulierVoordeel 500000 200000 0 = -200000 := by
  decide +kernel

-- [MvT 35496], examples 8 and 9, emigration: the gain of 800.000 goes down by 200.000, and one of
-- 1.400.000 by 300.000. Emigration itself is not modelled.
example : 800000 + fictiefRegulierVoordeel 500000 200000 0 = 600000 ∧
    1400000 + fictiefRegulierVoordeel 500000 300000 0 = 1100000 := by decide +kernel

-- KG:003:2024:3, year 2023: a bank loan of 200.000 secured by the company counts too, debts
-- 900.000: «Het totaalbedrag van de schulden bedraagt namelijk € 200.000 meer dan het
-- maximumbedrag».
example : fictiefRegulierVoordeel 700000 0 900000 = 200000 := by decide +kernel

/-! ## 5. Losses and the belastingkorting (afdeling 4.10) -/

/-- [MvT 35026]: losses of 300, 250, 200, 150, 100 and 50 in 2016 to 2021, nothing in 2022 to 2024,
an income of 750 in 2025. The loss of 2016 goes first, then 2019: «Hierna wordt het verlies geleden
in 2019 verrekend met het inkomen van 2025 (en dus niet de verliezen die zijn geleden in 2017 en
2018).» Then 2017, and the last 50 comes from 2020. What is left (ours): 50 of 2020, 200 of 2018 and
50 of 2021, in that order. -/
theorem volgorde_van_verliezen_2016_tot_2021 :
    (verrekenJaren ⟨2015, 0, []⟩ [-300, -250, -200, -150, -100, -50, 0, 0, 0, 750]).getLast?.map
        (fun r => (r.gebruikt, r.verrekend, r.stand.verliezen)) =
      some ([⟨2016, 300⟩, ⟨2019, 150⟩, ⟨2017, 250⟩, ⟨2020, 50⟩], 750,
        [⟨2020, 50⟩, ⟨2018, 200⟩, ⟨2021, 50⟩]) := by
  decide +kernel

-- Ours, one year on: an income of 260 in 2026 uses 50 of 2020, 200 of 2018 and 10 of 2021.
example :
    (verrekenJaar ⟨2025, 0, [⟨2020, 50⟩, ⟨2018, 200⟩, ⟨2021, 50⟩]⟩ 260).gebruikt =
      [⟨2020, 50⟩, ⟨2018, 200⟩, ⟨2021, 10⟩] := by decide +kernel

-- Ours: 5.000 of the income of 2026 is still open and 2027 has a loss of 8.000. So 5.000 goes back
-- to 2026, and 3.000 is kept.
example :
    (verrekenJaar ⟨2026, 5000, []⟩ (-8000)).achterwaarts = 5000 ∧
    (verrekenJaar ⟨2026, 5000, []⟩ (-8000)).stand.verliezen = [⟨2027, 3000⟩] := by decide +kernel

-- Ours: a loss of 2019 can no longer be used in 2026, but stays on the list for the
-- belastingkorting. One of 2018 has nine years and is used.
example :
    verrekenMetVerliezen 2026 1000 [⟨2019, 100⟩, ⟨2018, 100⟩] = ([⟨2018, 100⟩], [⟨2019, 100⟩]) := by
  decide +kernel

/-- [FI 2026] par. 14.6.1: a loss of € 20.000 is left after the sale of all shares in 2024 and is
converted in 2026: «een belastingkorting van € 4.900 (24,50% van € 20.000)», to be used «tot
uiterlijk 2033». -/
theorem belastingkorting_voor_verlies_van_2024 :
    belastingkortingVerlies p2026 20000 = 4900 ∧ laatsteJaarBelastingkorting 2026 2024 = 2033 := by
  decide +kernel

-- [Belastingkorting] and [FI 2027] par. 14.6.1: a loss of € 20.000 of 2025, converted in 2027: «een
-- belastingkorting van € 4.700 (23,5% van € 20.000)», «tot uiterlijk 2034 (2025 + 9 jaar)».
example : laatsteJaarBelastingkorting 2027 2025 = 2034 ∧
    belastingkortingVerlies p2027 20000 = 4700 := by decide +kernel

-- KG:003:2025:2: a loss of 2011, converted for 2019: «In dit geval kan de belastingkorting derhalve
-- in 2019 en 2020 worden gebruikt.»
example : laatsteJaarBelastingkorting 2019 2011 = 2020 := by decide +kernel

/-! ## 6. Partners (art. 2.17) -/

-- [MvT 36202], 2024: for an income of € 134.000, if «de partners kiezen het inkomen gelijk over hen
-- te verdelen», is «het lage tarief van toepassing op het volledige inkomen». So 24,5% of 134.000 =
-- 32.830 (not printed). All with one partner it would be 38.525.
example :
    belastingAanmerkelijkBelang p2024 (toegerekendInkomen aandeelZonderKeuze 134000)
        + belastingAanmerkelijkBelang p2024 (toegerekendInkomen (1 - aandeelZonderKeuze) 134000)
      = 32830 ∧
    pct 24.5 * 134000 = 32830 ∧ belastingAanmerkelijkBelang p2024 134000 = 38525 := by
  decide +kernel

-- Ours, the same in 2026: 137.686 split equally costs 33.733,07, with one partner 38.207,33.
example :
    belastingAanmerkelijkBelang p2026 (toegerekendInkomen aandeelZonderKeuze 137686)
        + belastingAanmerkelijkBelang p2026 (toegerekendInkomen (1 - aandeelZonderKeuze) 137686)
      = 33733.07 ∧
    belastingAanmerkelijkBelang p2026 137686 = 38207.33 := by decide +kernel

-- Ours: a joint income of 180.000 costs 46.849,34 split equally, 51.324,67 with one partner,
-- 50.593,42 as 168.750 and 11.250, and 46.849,875 with one partner exactly at the limit.
example :
    belastingAanmerkelijkBelang p2026 (toegerekendInkomen aandeelZonderKeuze 180000)
        + belastingAanmerkelijkBelang p2026 (toegerekendInkomen (1 - aandeelZonderKeuze) 180000)
      = 46849.34 ∧
    belastingAanmerkelijkBelang p2026 180000 = 51324.67 ∧
    belastingAanmerkelijkBelang p2026 168750 + belastingAanmerkelijkBelang p2026 11250
      = 50593.42 ∧
    belastingAanmerkelijkBelang p2026 68843 + belastingAanmerkelijkBelang p2026 111157
      = 46849.875 := by decide +kernel

/-! ## 7. The 5% test (art. 4.6 to 4.10), all ours -/

-- Exactly 5% is an aanmerkelijk belang; 4,99% is not.
example : behoortTotAanmerkelijkBelang [{ aandelen := 5, geplaatst := 100 }] false false := by
  decide +kernel
example : ¬ behoortTotAanmerkelijkBelang [{ aandelen := 4.99, geplaatst := 100 }] false false := by
  decide +kernel
-- Art. 4.8: 4,9 of 100 issued, 5 bought back to be cancelled: 4,9 / 95 is over 5%.
example : behoortTotAanmerkelijkBelang
    [{ aandelen := 4.9, geplaatst := 100, ingekocht := 5 }] false false := by
  decide +kernel
-- Art. 4.7: 100 of the 1.000 class B shares and none of the 99.000 class A: 0,1% of all capital,
-- but 10% of class B.
example : behoortTotAanmerkelijkBelang
    [{ aandelen := 0, geplaatst := 99000 }, { aandelen := 100, geplaatst := 1000 }]
    false false := by decide +kernel
-- Art. 4.6 «tezamen met zijn partner»: 3% each is 6% together, so both have one.
example : behoortTotAanmerkelijkBelang [{ aandelen := 3 + 3, geplaatst := 100 }] false false := by
  decide +kernel
-- Model choice: 3% in shares plus rights to 3% more is not added up.
example : ¬ behoortTotAanmerkelijkBelang
    [{ aandelen := 3, rechten := 3, geplaatst := 100 }] false false := by decide +kernel
-- Art. 4.10: 1% is box 2 when a parent has an aanmerkelijk belang in the company.
example : behoortTotAanmerkelijkBelang [{ aandelen := 1, geplaatst := 100 }] true false := by
  decide +kernel

/-! ## 8. Whole cases and rules without an official example, all ours -/

-- The only shareholder of a BV in 2026: dividend 80.000, interest costs 2.000, a debt to the BV of
-- 560.000 (60.000 is taxed), and 20 of the 100 shares, bought for 25.000 together, sold for 30.000
-- with 1.000 costs. With a loss of 10.000 from 2023: income 162.000, belastbaar 152.000, tax
-- 42.644,67. The 80 shares that are left cost 20.000.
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

-- The persoonsgebonden aftrek: 3.000 left after box 1 and box 3 lowers an income of 10.000 to
-- 7.000, and does nothing to a loss of 2.000.
example : inkomenUitAanmerkelijkBelang 10000 3000 = 7000 ∧
    inkomenUitAanmerkelijkBelang (-2000) 3000 = -2000 := by decide +kernel

-- Repaid capital: 30.000 on shares bought for 20.000 gives 10.000 of income and leaves a price of
-- nil; without the decision of the shareholders all 30.000 is income. A liquidation payment of
-- 5.000 on shares bought for 8.000 is not taxed and leaves 3.000, a loss when the winding up is
-- complete.
example : teruggaafRegulierVoordeel 30000 20000 true = 10000 ∧
    verkrijgingsprijsNaTeruggaaf 20000 30000 true = 0 ∧
    teruggaafRegulierVoordeel 30000 20000 false = 30000 ∧
    liquidatievoordeel 5000 8000 = 0 ∧ verkrijgingsprijsNaLiquidatieuitkering 5000 8000 = 3000 ∧
    vervreemdingsvoordeelBijOntbinding 3000 = -3000 := by decide +kernel

end NlTax.Box2.Tests
