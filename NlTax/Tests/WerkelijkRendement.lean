import NlTax.Box3.WerkelijkRendement

/-!
# Tests: the future box 3 against official worked examples

The law is not in force (see `NlTax.Box3.WerkelijkRendement`). Every test is checked by the kernel.

The examples in the explanation of the bill use its flat 36%, so they run with `pMvT`. The adopted
rate came later (Belastingplan 2027); figures with `pAangenomen` next to them are own computations.

In this file
1. Examples 1 to 4 of the explanation: shares, a let property, a bank account, a sale below value
2. Examples 9 to 14: mixed use of a home, a saver, losses, a let home with a loan, a forgiven debt
3. Average acquisition price of shares
4. The adopted rate table against the flat 36%
5. Crypto held directly
6. Checks of rules that have no official figures
7. Special cases: small cash, deemed disposals, options, a deceased partner, the verzamelinkomen

Sources (accessed 19 December 2026)
* [MvT] Memorie van toelichting Wet werkelijk rendement box 3, Kamerstuk 36 748, nr. 3.
* [Nota 6] Nota naar aanleiding van het verslag, Kamerstuk 36 748, nr. 6.
* [Wetsvoorstel] Gewijzigd voorstel van wet, Kamerstuk 36 748, A (12 February 2026).
* [Novelle] Memorie van toelichting Novelle uitbreiding vermogenswinstbelasting box 3, Kamerstuk
  37 053, nr. 3.
* [Nota 37 053 D] Nota naar aanleiding van het verslag, Kamerstuk 37 053, D.
* [Nota 37 022] Nota naar aanleiding van het verslag, Belastingplan 2027, Kamerstuk 37 022, E, table
  «Overzicht van de verschuldigde belasting bij verscheidene huishoudtypen en vermogensverdelingen».
* [FI 2026] and [FI 2027] Belastingdienst, Fiscale informatie 2026 and 2027, hoofdstuk 13.

The novelle moved shares from yearly growth to realised gains. So examples 1, 4, 11 and 12, which
tax shares on yearly growth, only check the arithmetic of art. 5.8.

Where an official figure does not follow from the law
* Example 12 prints a taxable income of € 0; art. 5.1 gives −19.090 (`mvt12`). The tax is nil either
  way.
* [Nota 37 022] prints 16.449 for partners with a joint profit of 51.000; the table gives 16.827
  (`nota37022_partners_51000`).
-/

namespace NlTax.WerkelijkRendement.Tests

open NlTax NlTax.WerkelijkRendement

/-! ## 1. Examples 1 to 4 of the explanation -/

/-- [MvT] example 1, year 1: a share goes from 1.000 to 1.010 and pays 20 of dividend, «Belastbaar
voordeel € 30». -/
theorem mvt1_jaar1 :
    resultaatBezittingenEnSchulden
      { saldoBegin := 1000, saldoEinde := 1010, reguliereVoordelen := 20 } = 30 := by decide +kernel

/-- [MvT] example 1, year 2: 1.010 to 1.020 with 25 of dividend, «€ 35». -/
theorem mvt1_jaar2 :
    resultaatBezittingenEnSchulden
      { saldoBegin := 1010, saldoEinde := 1020, reguliereVoordelen := 25 } = 35 := by decide +kernel

/-- [MvT] example 1, year 3: sold for 1.150, a withdrawal at that value, «€ 130»; in total «€ 195».
-/
theorem mvt1_jaar3_en_totaal :
    resultaatBezittingenEnSchulden
        { saldoBegin := 1020, saldoEinde := 0, onttrekkingen := 1150 } = 130 ∧
      (30 : Euro) + 35 + 130 = 195 := by decide +kernel

/-- [MvT] example 2, years 1 and 2: a property let all year gives its rent, 20.000 and 25.000,
whatever its value. -/
theorem mvt2_jaar1_jaar2 (w : Euro) :
    resultaatOnroerendeZaak pAangenomen
        { waarde := w, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 20000, verhuurdNagenoegGeheel := true } = 20000 ∧
      resultaatOnroerendeZaak pAangenomen
        { waarde := w, dagenInJaar := 365, dagenInBezitNietInAanbouw := 365,
          reguliereVoordelen := 25000, verhuurdNagenoegGeheel := true } = 25000 := by
  simp [resultaatOnroerendeZaak, reguliereVoordelenDanWelVastgoedbijtelling]

/-- [MvT] example 2, year 3: rent 25.000, and a sale for 520.000 of a property bought for 500.000:
«Belastbaar voordeel» 45.000, and 90.000 over the three years. -/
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

/-- [MvT] example 3, a bank account: 20.000 at the start, 25.400 at the end, 45.400 put in (salary
45.000 and the credited interest of 400) and 40.000 taken out: «Vermogensmutatie € 0», «Jaarvoordeel
€ 400». -/
theorem mvt3 :
    vermogensaanwas
        { saldoBegin := 20000, saldoEinde := 25400, stortingen := 45400, onttrekkingen := 40000,
          reguliereVoordelen := 400 } = 0 ∧
      resultaatBezittingenEnSchulden
        { saldoBegin := 20000, saldoEinde := 25400, stortingen := 45400, onttrekkingen := 40000,
          reguliereVoordelen := 400 } = 400 := by decide +kernel

/-- [MvT] example 4: shares that started the year at 95 are sold to a daughter for 1 when they are
worth 100. That counts as 100 taken out by the father and 100 put in by the daughter. Hers are worth
105 at the end of the year and are sold for 80 in the next. Together they have −15, the fall from 95
to 80. -/
theorem mvt4 :
    vermogensaanwas
        { saldoBegin := 95, saldoEinde := 0, onttrekkingen := 100 } +
      vermogensaanwas
        { saldoBegin := 0, saldoEinde := 105, stortingen := 100 } +
      vermogensaanwas
        { saldoBegin := 105, saldoEinde := 0, onttrekkingen := 80 } = -15 := by decide +kernel

/-! ## 2. Examples 9 to 14 of the explanation -/

/-- [MvT] example 9: a home with WOZ value 300.000 is let for half of 2028 (183 of 366 days) for
15.000. The vastgoedbijtelling is «€ 10.050 (3,35% x € 300.000)». The rent is higher, so «vindt bij
Alex een heffing plaats over € 15.000», less 2.000 of maintenance: 13.000. An improvement of 4.000
only raises the acquisition price (5.25 lid 2). -/
theorem mvt9 :
    nagenoegGeheelVerhuurd 183 366 366 = false ∧
      vastgoedbijtelling pAangenomen
        { waarde := 300000, dagenInJaar := 366, dagenInBezitNietInAanbouw := 366,
          reguliereVoordelen := 15000,
          verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 183 366 366 } = 10050 ∧
      resultaat 0
        (resultaatOnroerendeZaak pAangenomen
          { waarde := 300000, dagenInJaar := 366, dagenInBezitNietInAanbouw := 366,
            reguliereVoordelen := 15000,
            verhuurdNagenoegGeheel := nagenoegGeheelVerhuurd 183 366 366 })
        0 2000 = 13000 := by decide +kernel

/-- [MvT] example 10, a saver with 4.000 of interest and 20 of bank costs: «Resultaat uit sparen en
beleggen € 3.980», «Inkomen uit sparen en beleggen € 2.180 (= € 3.980 [minus] € 1.800)». The example
gives no balances, so the saldo here is ours and does not change. -/
theorem mvt10_inkomen :
    resultaat
        (resultaatBezittingenEnSchulden
          { saldoBegin := 500000, saldoEinde := 500000, reguliereVoordelen := 4000 })
        0 0 20 = 3980 ∧
      inkomen pMvT 3980 0 = 2180 ∧
      belastbaarInkomen 2180 0 = 2180 := by decide +kernel

/-- [MvT] example 10, the tax: «€ 784 (= € 2.180 x 36%)». Exactly 784,80, which the explanation cuts
to whole euros. -/
theorem mvt10_belasting36 :
    belasting pMvT 2180 = 784.8 ∧ heleEuroOmlaag (belasting pMvT 2180) = 784 := by decide +kernel

/-- Example 10 with the adopted rate of 35,5%: 773,90 (own computation). -/
theorem mvt10_belastingAangenomen : belasting pAangenomen 2180 = 773.9 := by decide +kernel

/-- [MvT] example 11: a portfolio goes from 500.000 to 560.000 with 20.000 put in and 10.000 taken
out, «€ 50.000»; interest 1.000 less costs 20; «Resultaat uit sparen en beleggen € 50.980», «Inkomen
[...] € 49.180», and with 25.000 of earlier losses «Belastbaar inkomen [...] € 24.180». -/
theorem mvt11_inkomen :
    vermogensaanwas
        { saldoBegin := 500000, saldoEinde := 560000, stortingen := 20000,
          onttrekkingen := 10000 } = 50000 ∧
      resultaat (50000 + 1000) 0 0 20 = 50980 ∧
      inkomen pMvT 50980 0 = 49180 ∧
      belastbaarInkomen 49180 25000 = 24180 := by decide +kernel

/-- [MvT] example 11, the tax: «€ 8.704 (= 36% x € 24.180)», exactly 8.704,80. The losses are used
up. With the adopted rate it is 8.583,90 (own computation). -/
theorem mvt11_belasting :
    belasting pMvT 24180 = 8704.8 ∧ heleEuroOmlaag (belasting pMvT 24180) = 8704 ∧
      (jaar pMvT ⟨25000⟩ 50980).1 = 8704.8 ∧
      (jaar pMvT ⟨25000⟩ 50980).2.teVerrekenenVerliezen = 0 ∧
      belasting pAangenomen 24180 = 8583.9 := by decide +kernel

/-- [MvT] example 12: a portfolio goes from 560.000 to 540.000, interest 930 less costs 20:
«Resultaat [...] [minus] € 19.090», «Verlies uit sparen en beleggen € 18.590 (= € 19.090 [minus]
€ 500)» and «Belasting box 3 [...] € 0». The printed «Belastbaar inkomen [...] € 0» is not what
art. 5.1 gives, which is −19.090. -/
theorem mvt12 :
    resultaat
        (resultaatBezittingenEnSchulden
          { saldoBegin := 560000, saldoEinde := 540000, reguliereVoordelen := 930 })
        0 0 20 = -19090 ∧
      inkomen pMvT (-19090) 0 = -19090 ∧
      nieuwVerlies pMvT (-19090) = 18590 ∧
      belastbaarInkomen (-19090) 0 = -19090 ∧ max 0 (belastbaarInkomen (-19090) 0) = 0 ∧
      belasting pMvT (belastbaarInkomen (-19090) 0) = 0 := by decide +kernel

/-- [MvT] examples 11 and 12 as two years in a row: 8.704,80 of tax in total, and 18.590 of losses
to carry on. -/
theorem mvt11_12_overJaren :
    (overJaren pMvT ⟨25000⟩ [50980, -19090]).1 = 8704.8 ∧
      (overJaren pMvT ⟨25000⟩ [50980, -19090]).2.teVerrekenenVerliezen = 18590 := by
  decide +kernel

/-- [MvT] example 13: a home let all year for 25.000, with 5.000 of maintenance and 4.000 of
interest on a loan of 100.000: «€ 16.000 (= € 25.000 – € 5.000 – € 4.000)», «Inkomen [...]
€ 14.200». Solar panels of 10.000 raise the acquisition price from 400.000 to 410.000 (5.25 lid 2);
the example prints no figure for that. -/
theorem mvt13_inkomen :
    resultaat
        (resultaatBezittingenEnSchulden
          { saldoBegin := -100000, saldoEinde := -100000, verschuldigdeRente := 4000 })
        (resultaatOnroerendeZaak pAangenomen
          { waarde := 380000, dagenInJaar := 366, dagenInBezitNietInAanbouw := 366,
            reguliereVoordelen := 25000, verhuurdNagenoegGeheel := true })
        0 5000 = 16000 ∧
      inkomen pMvT 16000 0 = 14200 ∧
      belastbaarInkomen 14200 0 = 14200 ∧
      verkrijgingsprijsNaVerbetering (verkrijgingsprijs 400000 0) 10000 = 410000 := by
  decide +kernel

/-- [MvT] example 13, the tax: «€ 5.112 (= 36% x € 14.200)». With the adopted rate it is 5.041 (own
computation). -/
theorem mvt13_belasting :
    belasting pMvT 14200 = 5112 ∧ belasting pAangenomen 14200 = 5041 := by decide +kernel

/-- [MvT] example 14 (note on art. 5.14): a debt of 100.000 is forgiven, with 7.000 of interest and
50.000 of carried losses: «Kwijtscheldingsvoordeelvrijstelling € 41.200», «Belastbaar inkomen uit
sparen en beleggen € 0». The forgiven debt shows as a growth of 100.000; without it the result is
−7.000. -/
theorem mvt14 :
    resultaatBezittingenEnSchulden
        { saldoBegin := -100000, saldoEinde := 0, verschuldigdeRente := 7000 } = 93000 ∧
      kwijtscheldingsvoordeelvrijstelling pMvT ⟨50000⟩ 100000 (93000 - 100000) = 41200 ∧
      inkomen pMvT (resultaat (93000 - 41200) 0 0 0) 0 = 50000 ∧
      belastbaarInkomen 50000 50000 = 0 ∧
      (jaar pMvT ⟨50000⟩ (93000 - 41200)).1 = 0 ∧
      (jaar pMvT ⟨50000⟩ (93000 - 41200)).2.teVerrekenenVerliezen = 0 := by decide +kernel

/-! ## 3. Average acquisition price of shares (art. 5.26) -/

/-- [Novelle]: Henk has 1 share worth 1.000 on 1 January 2029 and buys 2 more at 1.600: «De
gemiddelde verkrijgingsprijs van de 3 aandelen in bv X bedraagt € 1.400.» With 50 of dividend, «Het
belastbare voordeel in 2029 bedraagt € 50». -/
theorem henk_2029 :
    Positie.gemiddeldeVerkrijgingsprijs
        ((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)) = 1400 ∧
      resultaatFinancieleInstrumenten
        { reguliereVoordelen := 50 } = 50 := by
  decide +kernel

/-- [Novelle]: in 2030 he sells 1 share for 1.700 and gets 40 of dividend: a gain of 300 and a
benefit of «€ 340», 390 over the two years. The other 2 shares keep «een gemiddelde
verkrijgingsprijs van € 1.400». -/
theorem henk_2030 :
    (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
        (overdrachtsprijs 1700 0)).1 = 300 ∧
      resultaatFinancieleInstrumenten
        { reguliereVoordelen := 40,
          vervreemdingsvoordelen :=
            (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
              (overdrachtsprijs 1700 0)).1 } = 340 ∧
      (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
          (overdrachtsprijs 1700 0)).2.aantal = 2 ∧
      (((Positie.bijAanvang 1 1000).verkrijg 2 (2 * verkrijgingsprijs 1600 0)).vervreemd 1
          (overdrachtsprijs 1700 0)).2.gemiddeldeVerkrijgingsprijs = 1400 ∧
      (50 : Euro) + 340 = 390 := by decide +kernel

/-! ## 4. The adopted rate table against the flat 36%

The table of [Nota 37 022] taxes all income of partners with one of them. -/

/-- [Nota 37 022], single, profit 1.500: below the heffingsvrij resultaat, so nothing is taxed. -/
theorem nota37022_alleenstaande_1500 :
    inkomen pAangenomen 1500 0 = 0 ∧ belasting pAangenomen 0 = 0 ∧ belasting pMvT 0 = 0 := by
  decide +kernel

/-- [Nota 37 022], single, profit 15.000, taxable 13.200: 4.686, against 4.752 at 36%. -/
theorem nota37022_alleenstaande_15000 :
    inkomen pAangenomen 15000 0 = 13200 ∧
      belasting pAangenomen 13200 = 4686 ∧ belasting pMvT 13200 = 4752 := by decide +kernel

/-- [Nota 37 022], partners, joint profit 21.000, taxable 17.400 with one partner: 6.177, against
6.264 at 36%. -/
theorem nota37022_partners_21000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 21000 0 = 17400 ∧
      inkomenPartner 17400 1 0 = 17400 ∧
      belasting pAangenomen 17400 = 6177 ∧ belasting pMvT 17400 = 6264 := by decide +kernel

/-- [Nota 37 022], partners, joint profit 51.000, taxable 47.400: 17.064 at 36%, as printed. For the
new rate the table prints 16.449, but 35,5% of 47.400 is 16.827, and no split between the partners
changes that. Its difference column (−615) has the same error. -/
theorem nota37022_partners_51000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 51000 0 = 47400 ∧
      belasting pMvT 47400 = 17064 ∧ belasting pAangenomen 47400 = 16827 ∧
      belasting pAangenomen 47400 ≠ 16449 := by decide +kernel

/-- [Nota 37 022], partners, joint profit 75.000, taxable 71.400 with one partner: 25.689 (21.300 +
38,5% × 11.400), against 25.704 at 36%. -/
theorem nota37022_partners_75000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 75000 0 = 71400 ∧
      belasting pAangenomen 71400 = 25689 ∧ belasting pMvT 71400 = 25704 := by decide +kernel

/-- [Nota 37 022], partners, joint profit 120.000, taxable 116.400 with one partner: 43.014, against
41.904 at 36%. -/
theorem nota37022_partners_120000 :
    gezamenlijkInkomenVoorAftrek pAangenomen 120000 0 = 116400 ∧
      belasting pAangenomen 116400 = 43014 ∧ belasting pMvT 116400 = 41904 := by decide +kernel

/-- [Nota 37 022], single, profit 555.000, taxable 553.200: 211.182, against 199.152 at 36%. -/
theorem nota37022_alleenstaande_555000 :
    inkomen pAangenomen 555000 0 = 553200 ∧
      belasting pAangenomen 553200 = 211182 ∧ belasting pMvT 553200 = 199152 := by decide +kernel

/-- [Nota 37 022]: «Men gaat meer belasting betalen bij een belastbaar rendement op vermogen hoger
dan € 73.800». For a single person with a result of 73.800 both rates give 25.920. One euro more
costs more under the new table, one euro less costs less. -/
theorem nota37022_omslagpunt :
    inkomen pAangenomen 73800 0 = 72000 ∧
      belasting pAangenomen 72000 = 25920 ∧ belasting pMvT 72000 = 25920 ∧
      belasting pMvT (inkomen pMvT 73801 0) <
        belasting pAangenomen (inkomen pAangenomen 73801 0) ∧
      belasting pAangenomen (inkomen pAangenomen 73799 0) <
        belasting pMvT (inkomen pMvT 73799 0) := by
  decide +kernel

/-! ## 5. Crypto held directly -/

/-- [Nota 37 053 D], a question of the PRO group: crypto of 20.000 doubles in 2029 and halves in
2030. The group says the holder pays «ruim € 6.400» over 2029, and the government does not dispute
it. Exactly 35,5% × 18.200 = 6.461 in 2029 and nothing in 2030, with 19.500 of losses to carry on
although the two years together earned nothing. The government expects a further law for 2030, which
this leaves out. -/
theorem nota37053D_crypto :
    resultaatBezittingenEnSchulden
        { saldoBegin := 20000, saldoEinde := 40000 } = 20000 ∧
      (jaar pAangenomen ⟨0⟩ 20000).1 = 6461 ∧ (6400 : Euro) < 6461 ∧
      (overJaren pAangenomen ⟨0⟩ [20000, -20000]).1 = 6461 ∧
      (overJaren pAangenomen ⟨0⟩ [20000, -20000]).2.teVerrekenenVerliezen = 19500 := by
  decide +kernel

/-! ## 6. Checks of rules that have no official figures -/

/-- Only the part of a loss above € 500 counts (art. 5.65): −400 and −500 give no loss, −501 gives a
loss of 1. -/
theorem drempel_vrijstelling :
    nieuwVerlies pAangenomen (-400) = 0 ∧ nieuwVerlies pAangenomen (-500) = 0 ∧
      nieuwVerlies pAangenomen (-501) = 1 := by decide +kernel

/-- [MvT] on art. 5.65: if a negative joint income goes to one partner, «dan geldt alleen voor die
partner de [...] drempel van € 500»; if it is divided, both have it. With a joint result of −1.000,
all to one leaves a loss of 500 and the 50/50 split leaves none. -/
theorem drempel_partners :
    (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 1).1.2.teVerrekenenVerliezen = 500 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 1).2.2.teVerrekenenVerliezen = 0 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 aandeelZonderKeuze).1.2.teVerrekenenVerliezen =
        0 ∧
      (jaarPartners pAangenomen ⟨0⟩ ⟨0⟩ (-1000) 0 aandeelZonderKeuze).2.2.teVerrekenenVerliezen =
        0 := by
  decide +kernel

/-- [MvT] par. 3.7.1: «In een regulier kalenderjaar wordt uitgegaan van 328 dagen (90% van 365
dagen), in een schrikkeljaar 329 dagen (90% van 366 dagen).» -/
theorem negentigProcent_dagen :
    nagenoegGeheelVerhuurd 328 365 365 = true ∧ nagenoegGeheelVerhuurd 327 365 365 = false ∧
      nagenoegGeheelVerhuurd 329 366 366 = true ∧ nagenoegGeheelVerhuurd 328 366 366 = false := by
  decide +kernel

/-- [MvT] on art. 5.15 («ten minste 90% van de periode»), for a property held for part of the year;
the cases are ours. Held 1 day and never let does not count as let. 9 of 10 days does, 8 of 9 days
(88,9%) does not, 91 of 101 days (90,1%) does. -/
theorem negentigProcent_deelVanJaar :
    nagenoegGeheelVerhuurd 0 1 365 = false ∧ nagenoegGeheelVerhuurd 9 10 365 = true ∧
      nagenoegGeheelVerhuurd 8 9 365 = false ∧ nagenoegGeheelVerhuurd 91 101 366 = true := by
  decide +kernel

/-- The rate table has no jump at € 60.000: the € 21.300 in kolom III is 35,5% of it (art. 2.13). -/
theorem tabel_kolomIII_doorlopend :
    tabel tariefAangenomen 60000 = tariefAangenomen.bedragKolomIII := by decide +kernel

/-- Applied literally, the rate table gives a tax of −355 on a taxable income of −1.000; `belasting`
gives nil. -/
theorem tabel_letterlijk_negatief :
    tabel tariefAangenomen (-1000) = -355 ∧ belasting pAangenomen (-1000) = 0 := by decide +kernel

/-! ## 7. Special cases

Only the cash exemption has an official example with figures, on the same words in the law in force.
The other tests check the rules as the explanation states them, for all inputs. -/

/-- [Wetsvoorstel] prints «€ 661» and, for partners, «€ 1.322» in art. 5.56 onderdeel d. [Nota 6]
calls this the amount for 2025: «De vrijstelling geldt tot een bedrag van € 661 (bedrag 2025).» -/
theorem contantGeld_wetsvoorstel :
    contantGeldBedragenWetsvoorstel.bedrag = 661 ∧
      contantGeldBedragenWetsvoorstel.bedragPartners = 1322 := by decide +kernel

/-- The cash amounts of the law in force on 1 January 2026 (Wet IB 2001 art. 5.10 d): «€ 672» and,
for partners, «€ 1.344». Art. VI lid 2 a puts the amounts of that article in place of those of the
bill at the start. -/
theorem contantGeld_artVI_2026 :
    contantGeldBedragenArtVI2026.bedrag = 672 ∧ contantGeldBedragenArtVI2026.bedragPartners = 1344 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 false = 672 ∧
      contantGeldDrempel contantGeldBedragenArtVI2026 true = 1344 := by decide +kernel

/-- [FI 2026] 13.3.8.1, on the law in force: «In totaal telt dus € 484 mee bij uw bezittingen in box
3 (€ 1.500 - € 1.344 = € 156 voor u en uw fiscale partner en € 1000 - € 672 = € 328 voor uw kind).»
The other child has € 300. Art. 5.56 onderdeel d has the same words, so here too only the part above
the amount counts. -/
theorem fisin2026_contantGeld :
    contantGeldBezitting contantGeldBedragenArtVI2026 true 1500 = 156 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 false 1000 = 328 ∧
      contantGeldBezitting contantGeldBedragenArtVI2026 false 300 = 0 ∧
      (156 : Euro) + 328 + 0 = 484 := by decide +kernel

/-- [FI 2027] 13.3.8.1, the same family with the amounts it prints for 2027: «In totaal telt dus
€ 451 mee bij uw bezittingen in box 3 (€ 1.500 - € 1.366 = € 134 voor u en uw fiscale partner en
€ 1000 - € 683 = € 317 voor uw kind).» -/
theorem fisin2027_contantGeld :
    contantGeldBezitting ⟨683, 1366⟩ true 1500 = 134 ∧
      contantGeldBezitting ⟨683, 1366⟩ false 1000 = 317 ∧
      contantGeldBezitting ⟨683, 1366⟩ false 300 = 0 ∧
      (134 : Euro) + 317 + 0 = 451 := by decide +kernel

/-- [MvT] on art. 5.31: when a let home becomes the own home, its gain up to then is still taxed.
For every market value `w` and acquisition price `vp` the gain is `w − vp`. -/
theorem mvt_531_waardeverandering (w vp : Euro) : fictiefVervreemdingsvoordeel w vp = w - vp := by
  simp [fictiefVervreemdingsvoordeel, vervreemdingsvoordeel, overdrachtsprijs]

/-- [MvT] on art. 5.29 lid 1: when a call option expires worthless, «wordt de verkrijgingsprijs van
de niet-uitgeoefende koopoptie als negatief vervreemdingsvoordeel in aanmerking genomen.» For every
holding of `n ≠ 0` options bought for `c`, the gain is `−c` and nothing is left. -/
theorem mvt_529_optie_waardeloos {n : ℚ} (hn : n ≠ 0) (c : Euro) :
    (Positie.fictiefVervreemd ⟨n, c⟩ n 0).1 = -c ∧
      (Positie.fictiefVervreemd ⟨n, c⟩ n 0).2 = ⟨0, 0⟩ := by
  simp only [Positie.fictiefVervreemd, Positie.vervreemd, Positie.gemiddeldeVerkrijgingsprijs,
    vervreemdingsvoordeel, overdrachtsprijs, sub_zero, Positie.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- [MvT] on art. 5.29 lid 2: the gain of the writer of an option is «vastgesteld op het bedrag van
de overdrachtsprijs van de koopoptie». For every premium and cost it is the premium less the costs.
-/
theorem mvt_529_geschreven_optie (premie kosten : Euro) :
    vervreemdingsvoordeelVerleendRecht premie kosten = premie - kosten := rfl

/-- [MvT] on art. 5.30 lid 1: the holder of a put counts what he paid for it «als kosten ter zake
van de vervreemding van het onderliggende aandeel». For every holding, exercising a put bought for
`c` lowers the gain by exactly `c`. -/
theorem mvt_530_verkoopoptie (q : Positie) (n tegenprestatie kosten c : Euro) :
    (q.vervreemdDoorUitoefening n tegenprestatie kosten c).1 =
      (q.vervreemd n (overdrachtsprijs tegenprestatie kosten)).1 - c := by
  simp only [Positie.vervreemdDoorUitoefening, Positie.vervreemd, vervreemdingsvoordeel,
    overdrachtsprijs]
  ring

/-- [MvT] on art. 5.67 lid 3: the survivor takes over a loss «voor zover dit verlies is ontstaan
door de toerekening van negatieve gemeenschappelijke inkomensbestanddelen», when both were resident.
Own figures: the deceased has € 20.500 of unused loss, € 15.000 of it from the split, and the
survivor € 2.000. The survivor then has € 17.000, and otherwise € 2.000. -/
theorem mvt_567_lid3 :
    (Jaarstaat.naOverlijdenPartner ⟨2000⟩ ⟨20500⟩ 15000 true).teVerrekenenVerliezen = 17000 ∧
      (Jaarstaat.naOverlijdenPartner ⟨2000⟩ ⟨20500⟩ 15000 false).teVerrekenenVerliezen = 2000 := by
  decide +kernel

/-- [MvT] on art. 2.18: «het box 3-gedeelte van het verzamelinkomen bestaat uit het inkomen uit
sparen en beleggen», without set-off of losses. In example 11 that is 49.180, not the taxable income
of 24.180 (the explanation does not print this). -/
theorem mvt_218_voorbeeld11 :
    inkomen pMvT 50980 0 = 49180 ∧ belastbaarInkomen 49180 25000 = 24180 ∧
      verzamelinkomen 0 0 (inkomen pMvT 50980 0) 0 = 49180 := by decide +kernel

/-- [Nota 6]: «Bij het bepalen van het verzamelinkomen wordt het negatieve box 3-inkomen uit het
betreffende kalenderjaar meegerekend en in voorkomend geval gesaldeerd met eventuele positieve
inkomens uit box 1 of box 2.» For every result `r ≤ 0` the whole negative amount counts, also the
first € 500. -/
theorem nota6_negatief_inkomen_telt_mee {r : Euro} (hr : r ≤ 0) (w ab : Euro) :
    verzamelinkomen w ab (inkomen pAangenomen r 0) 0 = w + ab + r := by
  simp [verzamelinkomen, inkomen, not_lt.mpr hr]

/-- [MvT] on art. 5.37 lid 1: on a death, gains that have not been taxed yet «alsnog in de heffing
worden betrokken». For every property (market value `w`, acquisition price `vp`) and holding `q`
with market value `v`, the year of death gets `w − vp` and `v − q.verkrijgingsprijs`. -/
theorem mvt_537_overlijden (w vp v : Euro) (q : Positie) :
    vervreemdingsvoordelenBijOverlijden [(w, vp)] [(q, v)] = (w - vp, v - q.verkrijgingsprijs) := by
  simp [vervreemdingsvoordelenBijOverlijden, fictiefVervreemdingsvoordeel, vervreemdingsvoordeel,
    overdrachtsprijs]

end NlTax.WerkelijkRendement.Tests
