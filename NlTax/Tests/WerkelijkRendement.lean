import NlTax.Box3.WerkelijkRendement

/-!
# Tests: Wet werkelijk rendement box 3 (FUTURE law, adopted 15 December 2026, not in force)

Official worked examples, kernel-checked. Sources:
* [MvT] memorie van toelichting Wet werkelijk rendement box 3, Kamerstuk 36 748 nr. 3, par. 2,
  3.7 and 8.1, examples 1–4 and 9–13, and the article notes (example 14). The MvT computes with
  the bill's flat 36% («Er is gerekend met [...] een vlak belastingtarief van 36%, een
  vastgoedbijtelling van 3,35%, een heffingsvrij resultaat van € 1.800 en een verliesdrempel van
  € 500»), so those tests use `pMvT`. The tax tests of examples 10, 11 and 13 also give the
  result under the adopted table (`pAangenomen`, Belastingplan 2027 art. LXIA); those figures are
  hand computations (also in the research notes), not official numbers.
* [Novelle] memorie van toelichting Novelle uitbreiding vermogenswinstbelasting box 3, Kamerstuk
  37 053 nr. 3 (the "Henk" average-cost example).
* [Nota 37 022] nota naar aanleiding van het verslag, Belastingplan 2027, Kamerstuk 37 022, E, table
  «Overzicht van de verschuldigde belasting bij verscheidene huishoudtypen en
  vermogensverdelingen» (35,5% / 38,5% versus 36%).
* [Nota 37 053 D] nota naar aanleiding van het verslag, novelle, Kamerstuk 37 053, D, question of
  the PRO group (crypto held directly).

The MvT's year labels are off in examples 11 and 12 (example 11 is about 2029 but says «Belasting
box 3 over 2028»; example 12 is about 2030 but says 2029); the amounts are not affected.

The novelle moved all financial instruments to realisation taxation. MvT examples 1, 4, 11 and 12
apply yearly accrual to shares; those tests check the accrual arithmetic of 5.8 only, and the
labels say so.
-/

namespace NlTax.WerkelijkRendement.Tests

open NlTax NlTax.WerkelijkRendement

/-! ## MvT example 1 (Gerwin, a share under accrual; superseded for shares by the novelle) -/

/-- [MvT] ex. 1, year 1: value 1.000 to 1.010, dividend 20, «Belastbaar voordeel € 30». Accrual
arithmetic only: under the novelle a share is a financial instrument taxed on realisation. -/
theorem mvt1_jaar1 :
    resultaatBezittingenEnSchulden
      { saldoBegin := 1000, saldoEinde := 1010, stortingen := 0, onttrekkingen := 0,
        reguliereVoordelen := 20, verschuldigdeRente := 0 } = 30 := by decide +kernel

/-- [MvT] ex. 1, year 2: 1.010 to 1.020, dividend 25, «€ 35». Accrual arithmetic only. -/
theorem mvt1_jaar2 :
    resultaatBezittingenEnSchulden
      { saldoBegin := 1010, saldoEinde := 1020, stortingen := 0, onttrekkingen := 0,
        reguliereVoordelen := 25, verschuldigdeRente := 0 } = 35 := by decide +kernel

/-- [MvT] ex. 1, year 3: sold for 1.150 (a withdrawal at that value), «€ 130»; total «€ 195».
Accrual arithmetic only. -/
theorem mvt1_jaar3_en_totaal :
    resultaatBezittingenEnSchulden
        { saldoBegin := 1020, saldoEinde := 0, stortingen := 0, onttrekkingen := 1150,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } = 130 ∧
      (30 : Euro) + 35 + 130 = 195 := by decide +kernel

/-! ## MvT example 2 (Rita, a let property under realisation) -/

/-- [MvT] ex. 2, years 1 and 2: a property let all year gives its rent, 20.000 and 25.000,
whatever its value (the vastgoedbijtelling plays no role under 5.15 lid 2 a). -/
theorem mvt2_jaar1_jaar2 (w : Euro) :
    resultaatOnroerendeZaak pAangenomen
        { waarde := w, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 20000, verhuurdNagenoegGeheel := true,
          vervreemdingsvoordeel := 0 } = 20000 ∧
      resultaatOnroerendeZaak pAangenomen
        { waarde := w, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 25000, verhuurdNagenoegGeheel := true,
          vervreemdingsvoordeel := 0 } = 25000 := by
  simp [resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling]

/-- [MvT] ex. 2, year 3: rent 25.000 plus the gain on the sale for 520.000 of a property with cost
price 500.000: «Belastbaar voordeel» 45.000; total over the three years 90.000. -/
theorem mvt2_jaar3_en_totaal (w : Euro) :
    resultaatOnroerendeZaak pAangenomen
        { waarde := w, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 25000, verhuurdNagenoegGeheel := true,
          vervreemdingsvoordeel :=
            vervreemdingsvoordeel (overdrachtsprijs 520000 0) (verkrijgingsprijs 500000 0) } =
        45000 ∧
      (20000 : Euro) + 25000 + 45000 = 90000 := by
  refine ⟨?_, by norm_num⟩
  simp [resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling,
    vervreemdingsvoordeel, overdrachtsprijs, verkrijgingsprijs]
  norm_num

/-! ## MvT example 3 (Willem, a bank account) -/

/-- [MvT] ex. 3: begin 20.000, end 25.400, deposits 45.400 (salary 45.000 and the credited interest
400), withdrawals 40.000, interest 400: «Vermogensmutatie € 0», «Jaarvoordeel € 400». -/
theorem mvt3 :
    vermogensaanwas
        { saldoBegin := 20000, saldoEinde := 25400, stortingen := 45400, onttrekkingen := 40000,
          reguliereVoordelen := 400, verschuldigdeRente := 0 } = 0 ∧
      resultaatBezittingenEnSchulden
        { saldoBegin := 20000, saldoEinde := 25400, stortingen := 45400, onttrekkingen := 40000,
          reguliereVoordelen := 400, verschuldigdeRente := 0 } = 400 := by decide +kernel

/-! ## MvT example 4 (Piet and Emma, sale below value to a relative; shares superseded) -/

/-- [MvT] ex. 4: shares worth 95 sold at a value of 100 to a daughter for 1 count as a withdrawal of
100 for Piet and a deposit of 100 for Emma; Emma's shares are worth 105 at year end and sold for 80
the next year. «De uitkomst van Piet en Emma gecombineerd» is the fall from 95 to 80, i.e. −15.
Accrual arithmetic only (shares are realisation-taxed under the novelle). -/
theorem mvt4 :
    vermogensaanwas
        { saldoBegin := 95, saldoEinde := 0, stortingen := 0, onttrekkingen := 100,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } +
      vermogensaanwas
        { saldoBegin := 0, saldoEinde := 105, stortingen := 100, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } +
      vermogensaanwas
        { saldoBegin := 105, saldoEinde := 0, stortingen := 0, onttrekkingen := 80,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } = -15 := by decide +kernel

/-! ## MvT example 9 (Alex, mixed use of a home) -/

/-- [MvT] ex. 9: WOZ 300.000, let for half of 2028 (183 of 366 days) for 15.000. Half a year is not «nagenoeg
geheel» (MvT 90% test). The vastgoedbijtelling is «€ 10.050 (3,35% x € 300.000)»; the rent is
higher, so «vindt bij Alex een heffing plaats over € 15.000», less maintenance 2.000: 13.000. The
improvement of 4.000 does not enter the year's result; it raises the acquisition price (5.25
lid 2). -/
theorem mvt9 :
    nagenoegGeheelVerhuurd 183 366 366 = false ∧
      vastgoedbijtelling pAangenomen
        { waarde := 300000, dagenInJaar := 366, dagenInBezitNietInAanbouw := 366,
          reguliereVoordelen := 15000, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 183 366 366,
          vervreemdingsvoordeel := 0 } = 10050 ∧
      resultaat 0
        (resultaatOnroerendeZaak pAangenomen
          { waarde := 300000, dagenInJaar := 366, dagenInBezitNietInAanbouw := 366,
            reguliereVoordelen := 15000, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 183 366 366,
            vervreemdingsvoordeel := 0 })
        0 2000 = 13000 := by decide +kernel

/-! ## MvT example 10 (Xavier, a saver) -/

/-- [MvT] ex. 10: interest 4.000, bank costs 20: «Resultaat uit sparen en beleggen € 3.980»,
«Inkomen uit sparen en beleggen € 2.180 (= € 3.980 [minus] € 1.800)», no losses, so taxable income
2.180. The MvT gives no account balances; per its remark on bank accounts («zal het voordeel [...]
alleen uit de rente bestaan, minus bankkosten») the accrual is taken as nil. -/
theorem mvt10_inkomen :
    resultaat
        (resultaatBezittingenEnSchulden
          { saldoBegin := 500000, saldoEinde := 500000, stortingen := 0, onttrekkingen := 0,
            reguliereVoordelen := 4000, verschuldigdeRente := 0 })
        0 0 20 = 3980 ∧
      inkomen pMvT 3980 0 = 2180 ∧
      belastbaarInkomen 2180 0 = 2180 := by decide +kernel

/-- [MvT] ex. 10, tax at the MvT's 36%: «€ 784 (= € 2.180 x 36%)». Exact 784,80; the MvT cuts it
to whole euros (practice helper `belastingAfgerond`, not law). -/
theorem mvt10_belasting36 :
    belasting pMvT 2180 = 784.8 ∧ belastingAfgerond pMvT 2180 = 784 := by decide +kernel

/-- Example 10 under the adopted table (35,5%): 773,90 (own computation, not in the MvT). -/
theorem mvt10_belastingAangenomen : belasting pAangenomen 2180 = 773.9 := by decide +kernel

/-! ## MvT examples 11 and 12 (Yuri; the share portfolio is accrual-taxed, superseded) -/

/-- [MvT] ex. 11: portfolio 500.000 to 560.000 with 20.000 in and 10.000 out: «€ 50.000»;
savings interest 1.000 less costs 20; «Resultaat uit sparen en beleggen € 50.980», «Inkomen [...]
€ 49.180», with 25.000 of losses carried in «Belastbaar inkomen [...] € 24.180». The portfolio
part is accrual arithmetic only. -/
theorem mvt11_inkomen :
    vermogensaanwas
        { saldoBegin := 500000, saldoEinde := 560000, stortingen := 20000, onttrekkingen := 10000,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } = 50000 ∧
      resultaat (50000 + 1000) 0 0 20 = 50980 ∧
      inkomen pMvT 50980 0 = 49180 ∧
      belastbaarInkomen 49180 25000 = 24180 := by decide +kernel

/-- [MvT] ex. 11, tax at 36%: «€ 8.704 (= 36% x € 24.180)», exact 8.704,80 cut to whole euros. The
carried loss is used up. Under the adopted table: 8.583,90 (own computation). -/
theorem mvt11_belasting :
    belasting pMvT 24180 = 8704.8 ∧ belastingAfgerond pMvT 24180 = 8704 ∧
      (jaar pMvT ⟨25000⟩ 50980).1 = 8704.8 ∧
      (jaar pMvT ⟨25000⟩ 50980).2.teVerrekenenVerliezen = 0 ∧
      belasting pAangenomen 24180 = 8583.9 := by decide +kernel

/-- [MvT] ex. 12: portfolio 560.000 to 540.000, interest 930 less costs 20: «Resultaat [...]
[minus] € 19.090», «Verlies uit sparen en beleggen € 18.590 (= € 19.090 [minus] € 500)»,
«Belastbaar inkomen [...] € 0», «Belasting box 3 [...] € 0». Only the part above € 500 becomes a
loss (5.65 franchise). The MvT's taxable income of € 0 is NOT reproduced: art. 5.1 gives income
less carried losses, −19.090 − 0 = −19.090, and the bill's own 2.13 lid 2 («Indien het belastbare
inkomen uit sparen en beleggen negatief is») presupposes that taxable income can be negative. The
MvT shows the floored amount; only the tax is nil, and that is reproduced. -/
theorem mvt12 :
    resultaat
        (resultaatBezittingenEnSchulden
          { saldoBegin := 560000, saldoEinde := 540000, stortingen := 0, onttrekkingen := 0,
            reguliereVoordelen := 930, verschuldigdeRente := 0 })
        0 0 20 = -19090 ∧
      inkomen pMvT (-19090) 0 = -19090 ∧
      nieuwVerlies pMvT (-19090) = 18590 ∧
      belastbaarInkomen (-19090) 0 = -19090 ∧ max 0 (belastbaarInkomen (-19090) 0) = 0 ∧
      belasting pMvT (belastbaarInkomen (-19090) 0) = 0 := by decide +kernel

/-- [MvT] ex. 11 then ex. 12 as two consecutive years from a carried loss of 25.000: tax 8.704,80
in the first year and nil in the second, with 18.590 of loss carried out. -/
theorem mvt11_12_overJaren :
    (overJaren pMvT ⟨25000⟩ [50980, -19090]).1 = 8704.8 ∧
      (overJaren pMvT ⟨25000⟩ [50980, -19090]).2.teVerrekenenVerliezen = 18590 := by
  decide +kernel

/-! ## MvT example 13 (Xavier, a let home with a loan) -/

/-- [MvT] ex. 13: home bought for 400.000 and let all year for 25.000 (WOZ 380.000), maintenance
5.000, loan 100.000 with 4.000 interest (a debt in the accrual pool, 5.7 lid 2): «€ 16.000 (=
€ 25.000 – € 5.000 – € 4.000)», «Inkomen [...] € 14.200», no losses. The solar panels (10.000)
raise the acquisition price to 410.000 (5.25 lid 2), not the year's result; the 410.000 is derived
from the statute (no purchase costs given), the MvT prints no figure for it. -/
theorem mvt13_inkomen :
    resultaat
        (resultaatBezittingenEnSchulden
          { saldoBegin := -100000, saldoEinde := -100000, stortingen := 0, onttrekkingen := 0,
            reguliereVoordelen := 0, verschuldigdeRente := 4000 })
        (resultaatOnroerendeZaak pAangenomen
          { waarde := 380000, dagenInJaar := 366, dagenInBezitNietInAanbouw := 366,
            reguliereVoordelen := 25000, verhuurdNagenoegGeheel := true,
            vervreemdingsvoordeel := 0 })
        0 5000 = 16000 ∧
      inkomen pMvT 16000 0 = 14200 ∧
      belastbaarInkomen 14200 0 = 14200 ∧
      verkrijgingsprijsNaVerbetering (verkrijgingsprijs 400000 0) 10000 = 410000 := by
  decide +kernel

/-- [MvT] ex. 13, tax: «€ 5.112 (= 36% x € 14.200)», exact. Under the adopted table 5.041 (own
computation). -/
theorem mvt13_belasting :
    belasting pMvT 14200 = 5112 ∧ belasting pAangenomen 14200 = 5041 := by decide +kernel

/-! ## MvT example 14 (Eef, forgiveness of an uncollectible debt, art. 5.14) -/

/-- [MvT] ex. 14 (notes on art. 5.14): debt 100.000 forgiven, interest 7.000, carried losses
50.000: «Gezamenlijk bedrag € 58.800», «Kwijtscheldingsvoordeelvrijstelling € 41.200»,
«Belastbaar inkomen uit sparen en beleggen € 0». The forgiveness shows as an accrual of 100.000
(the debt of 100.000 disappears); without it the result would have been −7.000. -/
theorem mvt14 :
    resultaatBezittingenEnSchulden
        { saldoBegin := -100000, saldoEinde := 0, stortingen := 0, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 7000 } = 93000 ∧
      kwijtscheldingsvoordeelvrijstelling pMvT ⟨50000⟩ 100000 (93000 - 100000) = 41200 ∧
      inkomen pMvT (resultaat (93000 - 41200) 0 0 0) 0 = 50000 ∧
      belastbaarInkomen 50000 50000 = 0 ∧
      (jaar pMvT ⟨50000⟩ (93000 - 41200)).1 = 0 ∧
      (jaar pMvT ⟨50000⟩ (93000 - 41200)).2.teVerrekenenVerliezen = 0 := by decide +kernel

/-! ## Novelle example (Henk, average acquisition price of shares, art. 5.26) -/

/-- [Novelle] Henk holds 1 share worth 1.000 on 1 January 2029 (acquisition price by 10a.31) and
buys 2 more at 1.600 each: «De gemiddelde verkrijgingsprijs van de 3 aandelen in bv X bedraagt
€ 1.400.» Dividend 50 in 2029: «Het belastbare voordeel in 2029 bedraagt € 50». -/
theorem henk_2029 :
    ((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).gemiddeldeVerkrijgingsprijs
        = 1400 ∧
      resultaatFinancieleInstrumenten
        { reguliereVoordelen := 50, verschuldigdeRente := 0, vervreemdingsvoordelen := 0 } = 50 := by
  decide +kernel

/-- [Novelle] In 2030 Henk sells 1 share for 1.700 and receives 40 dividend: gain 300 (the
row of taxed realised gains in the MvT's table), benefit «in 2030 € 340», total 390; the remaining 2 shares keep «een
gemiddelde verkrijgingsprijs van € 1.400» (5.26 lid 2). -/
theorem henk_2030 :
    (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
        (overdrachtsprijs 1700 0)).1 = 300 ∧
      resultaatFinancieleInstrumenten
        { reguliereVoordelen := 40, verschuldigdeRente := 0,
          vervreemdingsvoordelen :=
            (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
              (overdrachtsprijs 1700 0)).1 } = 340 ∧
      (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
          (overdrachtsprijs 1700 0)).2.aantal = 2 ∧
      (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
          (overdrachtsprijs 1700 0)).2.gemiddeldeVerkrijgingsprijs = 1400 ∧
      (50 : Euro) + 340 = 390 := by decide +kernel

/-! ## Nota 37 022 (Belastingplan 2027): the adopted table 35,5% / 38,5% against 36%

The table gives, per household, the box 3 profit, the taxable box 3 profit, the tax at 36% and the
tax with the amendment that became the adopted table. Single persons get € 1.800, partners € 3.600 (5.2 lid 3); the table then taxes all of a
partner household's income with one person. -/

/-- [Nota 37 022] single with € 100.000 savings, box 3 profit 1.500: taxable 0, tax 0 under both
tables (a profit below the heffingsvrij resultaat costs nothing). -/
theorem nota37022_alleenstaande_1500 :
    inkomen pAangenomen 1500 0 = 0 ∧ belasting pAangenomen 0 = 0 ∧ belasting pMvT 0 = 0 := by
  decide +kernel

/-- [Nota 37 022] single, box 3 profit 15.000, taxable 13.200: 4.686 new, 4.752 at 36%. -/
theorem nota37022_alleenstaande_15000 :
    inkomen pAangenomen 15000 0 = 13200 ∧
      belasting pAangenomen 13200 = 4686 ∧ belasting pMvT 13200 = 4752 := by decide +kernel

/-- [Nota 37 022] partners, joint profit 21.000, taxable 17.400 (all to one partner): 6.177 new,
6.264 at 36%. -/
theorem nota37022_partners_21000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 21000 0 = 17400 ∧
      inkomenPartner 17400 1 0 = 17400 ∧
      belasting pAangenomen 17400 = 6177 ∧ belasting pMvT 17400 = 6264 := by decide +kernel

/-- [Nota 37 022] partners, joint profit 51.000, taxable 47.400: the 36% column (17.064) is
reproduced. NOT reproduced: the table's new-rate figure 16.449, which the theorem refutes.
35,5% × 47.400 = 16.827 exactly (hand computation, not an official figure); no split between the
partners changes that (both halves stay below € 60.000). Diagnosis: an error in the official
table (its own difference column, −615 = 16.449 − 17.064, carries the same wrong figure); the
notes reached the same conclusion. -/
theorem nota37022_partners_51000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 51000 0 = 47400 ∧
      belasting pMvT 47400 = 17064 ∧ belasting pAangenomen 47400 = 16827 ∧
      belasting pAangenomen 47400 ≠ 16449 := by decide +kernel

/-- [Nota 37 022] partners, joint profit 75.000, taxable 71.400 with one partner: 25.689 new
(21.300 + 38,5% × 11.400), 25.704 at 36%. -/
theorem nota37022_partners_75000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 75000 0 = 71400 ∧
      belasting pAangenomen 71400 = 25689 ∧ belasting pMvT 71400 = 25704 := by decide +kernel

/-- [Nota 37 022] partners, joint profit 120.000, taxable 116.400 with one partner: 43.014 new,
41.904 at 36%. -/
theorem nota37022_partners_120000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 120000 0 = 116400 ∧
      belasting pAangenomen 116400 = 43014 ∧ belasting pMvT 116400 = 41904 := by decide +kernel

/-- [Nota 37 022] single, profit 555.000, taxable 553.200: 211.182 new, 199.152 at 36%. -/
theorem nota37022_alleenstaande_555000 :
    inkomen pAangenomen 555000 0 = 553200 ∧
      belasting pAangenomen 553200 = 211182 ∧ belasting pMvT 553200 = 199152 := by decide +kernel

/-- [Nota 37 022] «Men gaat meer belasting betalen bij een belastbaar rendement op vermogen hoger
dan € 73.800»: for a single person a result of 73.800 gives income 72.000, where both tables give
25.920; one euro more costs more under the new table, one euro less costs less. -/
theorem nota37022_omslagpunt :
    inkomen pAangenomen 73800 0 = 72000 ∧
      belasting pAangenomen 72000 = 25920 ∧ belasting pMvT 72000 = 25920 ∧
      belasting pMvT (inkomen pMvT 73801 0) < belasting pAangenomen (inkomen pAangenomen 73801 0) ∧
      belasting pAangenomen (inkomen pAangenomen 73799 0) < belasting pMvT (inkomen pMvT 73799 0) := by
  decide +kernel

/-! ## Nota 37 053 D (PRO question: crypto held directly, accrual) -/

/-- [Nota 37 053 D] crypto held directly, 20.000 on 1 January 2029, doubles in 2029 and halves in
2030. The PRO group says the holder pays «ruim € 6.400» over 2029; the government does not dispute
the amount, and confirms there is no carry-back. Exact: 35,5% × 18.200 = 6.461 in 2029, nil in
2030, with a loss of 19.500 carried forward although the two-year return is nil. The 2030 figures follow
the adopted text; the government's answer assumes a further law for 2030 (step-up and realisation
taxation), under which that loss would count only on sale. -/
theorem nota37053D_crypto :
    resultaatBezittingenEnSchulden
        { saldoBegin := 20000, saldoEinde := 40000, stortingen := 0, onttrekkingen := 0,
          reguliereVoordelen := 0, verschuldigdeRente := 0 } = 20000 ∧
      (jaar pAangenomen ⟨0⟩ 20000).1 = 6461 ∧ (6400 : Euro) < 6461 ∧
      (overJaren pAangenomen ⟨0⟩ [20000, -20000]).1 = 6461 ∧
      (overJaren pAangenomen ⟨0⟩ [20000, -20000]).2.teVerrekenenVerliezen = 19500 := by
  decide +kernel

/-! ## Checks derived from the statute text and the MvT explanations (no official numbers) -/

/-- Art. 5.65 is a franchise (only the part above € 500 is a loss): −400 and −500 give no loss,
−501 gives a loss of 1. -/
theorem drempel_vrijstelling :
    nieuwVerlies pAangenomen (-400) = 0 ∧ nieuwVerlies pAangenomen (-500) = 0 ∧
      nieuwVerlies pAangenomen (-501) = 1 := by decide +kernel

/-- MvT on 5.65: if a negative joint income goes to one partner «dan geldt alleen voor die partner
de [...] drempel van € 500»; if it is divided, both partners have the threshold. With a joint
result of −1.000: all to one partner leaves a loss of 500; the default 50/50 split leaves none. -/
theorem drempel_partners :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 1).1.2.teVerrekenenVerliezen = 500 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 1).2.2.teVerrekenenVerliezen = 0 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 standaardAandeel).1.2.teVerrekenenVerliezen = 0 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 standaardAandeel).2.2.teVerrekenenVerliezen = 0 := by
  decide +kernel

/-- MvT par. 3.7.1: «In een regulier kalenderjaar wordt uitgegaan van 328 dagen (90% van 365
dagen), in een schrikkeljaar 329 dagen (90% van 366 dagen).» -/
theorem negentigProcent_dagen :
    nagenoegGeheelVerhuurd 328 365 365 = true ∧ nagenoegGeheelVerhuurd 327 365 365 = false ∧
      nagenoegGeheelVerhuurd 329 366 366 = true ∧ nagenoegGeheelVerhuurd 328 366 366 = false := by
  decide +kernel

/-- MvT note on art. 5.15 («ten minste 90% van de periode»), for a property held part of the year
(no official figures; checks of the model's choice): held 1 day and never let does not count as
let; 9 of 10 days does; 8 of 9 days (88,9%) does not; 91 of 101 days (90,1%) does. -/
theorem negentigProcent_deelVanJaar :
    nagenoegGeheelVerhuurd 0 1 365 = false ∧ nagenoegGeheelVerhuurd 9 10 365 = true ∧
      nagenoegGeheelVerhuurd 8 9 365 = false ∧ nagenoegGeheelVerhuurd 91 101 366 = true := by
  decide +kernel

/-- Art. 2.13 as printed is continuous: kolom III of the second row, € 21.300, is 35,5% of
€ 60.000. -/
theorem tabel_kolomIII_doorlopend :
    tabel tariefAangenomen 60000 = tariefAangenomen.bedragKolomIII := by decide +kernel

/-- The open question on art. 2.13 (LXIA dropped the nil floor of 36 748 A): read literally, a
taxable income of −1.000 gives a tax of −355; this model's `belasting` gives nil. -/
theorem tabel_letterlijk_negatief :
    tabel tariefAangenomen (-1000) = -355 ∧ belasting pAangenomen (-1000) = 0 := by decide +kernel

/-- Notes example (research notes section 6.1, own computation, not official): a home with WOZ
400.000, business-like rent 6.000, no costs, adopted rates. Let for at least 90% of the year: tax
1.491; let just under 90% with the same rent: the vastgoedbijtelling of 13.400 applies, tax 4.118.
One day of letting changes the tax by 2.627. -/
theorem notities_negentigProcentKlif :
    belasting pAangenomen (inkomen pAangenomen (resultaat 0
        (resultaatOnroerendeZaak pAangenomen
          { waarde := 400000, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
            reguliereVoordelen := 6000, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 328 365 365,
            vervreemdingsvoordeel := 0 }) 0 0) 0) = 1491 ∧
      belasting pAangenomen (inkomen pAangenomen (resultaat 0
        (resultaatOnroerendeZaak pAangenomen
          { waarde := 400000, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
            reguliereVoordelen := 6000, verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 327 365 365,
            vervreemdingsvoordeel := 0 }) 0 0) 0) = 4118 := by decide +kernel

/-! ## Added rules: small cash, deemed disposals, options, deceased partner, verzamelinkomen

For the cash exemption the Belastingdienst prints a worked example under the identically worded art.
5.10 d of the law in force (Fiscale informatie 2026 and 2027); it is checked below. For the other
rules no official worked example with figures was found in the MvT (36 748 nr. 3), the nota's (36 748
nr. 6, F, H; 37 053 D, G) or the MvT of the novelle (37 053 nr. 3). (The example in nota nr. 6 of a
taxpayer who dies, Joep, is about the end of a usufruct, 5.27, which is not modelled.) Those tests
check the rules as the MvT and the nota state them, for all inputs. The one figure that combines an
official example with an official rule (verzamelinkomen of example 11) is labelled as such: the MvT
does not print it. -/

/-- [36 748 A, art. I onderdeel R, art. 5.56 d] prints «€ 661» and, for partners, «€ 1.322»;
[nota 36 748 nr. 6]: «De vrijstelling geldt tot een bedrag van € 661 (bedrag 2025).», which is the
amount of Wet IB 2001 art. 5.10 d as in force on 1 January 2025 («€ 661», «€ 1.322»). -/
theorem contantGeld_wetsvoorstel :
    contantGeldBedragenWetsvoorstel.bedrag = 661 ∧
      contantGeldBedragenWetsvoorstel.bedragPartners = 1322 := by decide +kernel

/-- [Wet IB 2001 art. 5.10 d, as in force on 1 January 2026]: «€ 672» and, for partners,
«€ 1.344»; [36 748 A art. VI lid 2 a] puts the 5.10 d amounts in place of the bill's at the start
(the 2026 amounts stand in for those of the day before the start; see the docstring of
`contantGeldBedragenArtVI2026`). -/
theorem contantGeld_artVI_2026 :
    contantGeldBedragenArtVI2026.bedrag = 672 ∧ contantGeldBedragenArtVI2026.bedragPartners = 1344 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 false = 672 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 true = 1344 := by decide +kernel

/-- [Belastingdienst, Fiscale informatie 2026, par. 13.3.8.1], on the law in force (Wet IB 2001 art.
5.10 d): partners with € 1.500 of cash together, one child with € 1.000 and one with € 300. «In
totaal telt dus € 484 mee bij uw bezittingen in box 3 (€ 1.500 - € 1.344 = € 156 voor u en uw
fiscale partner en € 1000 - € 672 = € 328 voor uw kind).» Art. 5.56 d has the same words (MvT 36 748
nr. 3: 5.56 is «in beginsel gelijkluidend aan het huidige artikel 5.10 Wet IB 2001» and differs only
in onderdeel a), so this fixes the reading that only the part above the amount counts. -/
theorem fisin2026_contantGeld :
    contantGeldBezitting contantGeldBedragenArtVI2026 true 1500 = 156 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 false 1000 = 328 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 false 300 = 0 ∧
      (156 : Euro) + 328 + 0 = 484 := by decide +kernel

/-- [Belastingdienst, Fiscale informatie 2027, par. 13.3.8.1]: the same family with the 2027 amounts
it prints, € 683 and € 1.366. «In totaal telt dus € 451 mee bij uw bezittingen in box 3 (€ 1.500 -
€ 1.366 = € 134 voor u en uw fiscale partner en € 1000 - € 683 = € 317 voor uw kind).» -/
theorem fisin2027_contantGeld :
    contantGeldBezitting ⟨683, 1366⟩ true 1500 = 134 ∧
      contantGeldBezitting ⟨683, 1366⟩ false 1000 = 317 ∧
      contantGeldBezitting ⟨683, 1366⟩ false 300 = 0 ∧
      (134 : Euro) + 317 + 0 = 451 := by decide +kernel

/-- [MvT 36 748 nr. 3, on art. 5.31]: a let home that becomes an own home (box 3 to box 1) is
deemed sold at market value, so that «de waardeveranderingen die tot dat tijdstip hebben
plaatsgevonden maar nog niet in de heffing zijn betrokken, omdat de onroerende zaak niet is
vervreemd, alsnog in de heffing worden betrokken». For every market value `w` and acquisition price
`vp`, the gain is `w − vp`. -/
theorem mvt_531_waardeverandering (w vp : Euro) : fictiefVervreemdingsvoordeel w vp = w - vp := by
  simp [fictiefVervreemdingsvoordeel, vervreemdingsvoordeel, overdrachtsprijs]

/-- [MvT 36 748 nr. 3, on art. 5.29 lid 1]: «Indien een koopoptie [...] waardeloos afloopt door
niet-uitoefening is op grond van het voorgestelde artikel 5.32 Wet IB 2001 sprake van een fictieve
vervreemding. In dat geval wordt de verkrijgingsprijs van de niet-uitgeoefende koopoptie als
negatief vervreemdingsvoordeel in aanmerking genomen.» For every holding of `n ≠ 0` options with
acquisition price `c`, expiry at value nil gives a gain of `−c` and leaves nothing. -/
theorem mvt_529_optie_waardeloos {n : ℚ} (hn : n ≠ 0) (c : Euro) :
    (Positie.fictiefVervreemd ⟨n, c⟩ n 0).1 = -c ∧
      (Positie.fictiefVervreemd ⟨n, c⟩ n 0).2 = ⟨0, 0⟩ := by
  simp only [Positie.fictiefVervreemd, Positie.vervreemd, Positie.gemiddeldeVerkrijgingsprijs,
    vervreemdingsvoordeel, overdrachtsprijs, sub_zero, Positie.mk.injEq]
  constructor
  · field_simp
    ring
  · constructor
    · ring
    · field_simp
      ring

/-- [MvT 36 748 nr. 3, on art. 5.29 lid 2]: the writer's gain is «vastgesteld op het bedrag van de
overdrachtsprijs van de koopoptie» and «De verkrijgingsprijs van de onderliggende aandelen of
winstbewijzen wordt bij het bepalen van het vervreemdingsvoordeel van de koopoptie niet in
aanmerking genomen.» For every premium and cost: gain = premium − costs, and it takes no
acquisition price as input. -/
theorem mvt_529_geschreven_optie (premie kosten : Euro) :
    vervreemdingsvoordeelVerleendRecht premie kosten = premie - kosten := rfl

/-- [MvT 36 748 nr. 3, on art. 5.30 lid 1]: the holder of a put «bij de uitoefening daarvan de
verkrijgingsprijs van de verkoopoptie als kosten ter zake van de vervreemding van het onderliggende
aandeel [...] in aanmerking neemt». For every holding, exercising a put bought for `c` lowers the
gain of the sale by exactly `c`. -/
theorem mvt_530_verkoopoptie (q : Positie) (n tegenprestatie kosten c : Euro) :
    (q.vervreemdDoorUitoefening n tegenprestatie kosten c).1 =
      (q.vervreemd n (overdrachtsprijs tegenprestatie kosten)).1 - c := by
  simp only [Positie.vervreemdDoorUitoefening, Positie.vervreemd, vervreemdingsvoordeel,
    overdrachtsprijs]
  ring

/-- [MvT 36 748 nr. 3, on art. 5.67 lid 3]: «kan de overblijvende partner een verlies uit sparen en
beleggen van zijn overleden partner verrekenen [...], voor zover dit verlies is ontstaan door de
toerekening van negatieve gemeenschappelijke inkomensbestanddelen [...]. Daarnaast geldt de
voorwaarde dat zowel de belastingplichtige als de partner op het tijdstip van beëindiging van het
partnerschap binnenlandse belastingplichtige of kwalificerende buitenlandse belastingplichtige [...]
waren.» Own illustration of that rule (not an MvT figure): deceased with € 20.500 of unused loss,
€ 15.000 of it from the split, survivor with € 2.000: both resident gives the survivor € 17.000;
otherwise € 2.000. -/
theorem mvt_567_lid3 :
    (Jaarstaat.naOverlijdenPartner ⟨2000⟩ ⟨20500⟩ 15000 true).teVerrekenenVerliezen = 17000 ∧
      (Jaarstaat.naOverlijdenPartner ⟨2000⟩ ⟨20500⟩ 15000 false).teVerrekenenVerliezen = 2000 := by
  decide +kernel

/-- [MvT 36 748 nr. 3, on art. 2.18]: «Omdat bij het bepalen van het verzamelinkomen geen rekening
dient te worden gehouden met de te verrekenen verliezen, wordt voorgesteld om in artikel 2.18,
aanhef en onderdeel c, Wet IB 2001 te bepalen dat het box 3-gedeelte van het verzamelinkomen bestaat
uit het inkomen uit sparen en beleggen.» Combined with [MvT] example 11 (income 49.180, carried loss
25.000, taxable income 24.180): the box 3 part of the verzamelinkomen is 49.180, not 24.180. The MvT
does not print this figure; it follows from its two statements. -/
theorem mvt_218_voorbeeld11 :
    inkomen pMvT 50980 0 = 49180 ∧ belastbaarInkomen 49180 25000 = 24180 ∧
      verzamelinkomen 0 0 (inkomen pMvT 50980 0) 0 = 49180 := by decide +kernel

/-- [Nota 36 748 nr. 6]: «Bij het bepalen van het verzamelinkomen wordt het negatieve box 3-inkomen uit
het betreffende kalenderjaar meegerekend en in voorkomend geval gesaldeerd met eventuele positieve
inkomens uit box 1 of box 2.» For every result `r ≤ 0`, box 1 income `w` and box 2 income `ab`, the
verzamelinkomen is `w + ab + r`: the whole negative amount counts, without the € 500 of 5.65. -/
theorem nota6_negatief_inkomen_telt_mee {r : Euro} (hr : r ≤ 0) (w ab : Euro) :
    verzamelinkomen w ab (inkomen pAangenomen r 0) 0 = w + ab + r := by
  simp [verzamelinkomen, inkomen, not_lt.mpr hr]

/-- [MvT 36 748 nr. 3, on art. 5.37 lid 1]: on death real estate and instruments are deemed sold
at market value, so that «waardeveranderingen die hebben plaatsgevonden maar nog niet in de heffing
zijn betrokken, [...] alsnog in de heffing worden betrokken». For every property (market value `w`,
acquisition price `vp`) and holding `q` with market value `v`, the year of death gets `w − vp` and
`v − q.verkrijgingsprijs`. -/
theorem mvt_537_overlijden (w vp v : Euro) (q : Positie) :
    vervreemdingsvoordelenBijOverlijden [(w, vp)] [(q, v)] = (w - vp, v - q.verkrijgingsprijs) := by
  simp [vervreemdingsvoordelenBijOverlijden, fictiefVervreemdingsvoordeel, vervreemdingsvoordeel,
    overdrachtsprijs]

end NlTax.WerkelijkRendement.Tests
