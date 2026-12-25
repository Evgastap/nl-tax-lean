import NlTax.Box1.EigenWoning

/-!
# Tests for the own home (`NlTax.Box1.EigenWoning`)

Official worked examples, each with its source and the published figure, and checks marked
"Derived": our own arithmetic from the statute, without an official example. Every check is proved
by the kernel.

The functions give exact amounts. Where the published figure is rounded, a practice helper of
`NlTax.Basic` (`heleEuroOmhoog`, `heleEuroOmlaag`, `heleEuroRekenkundig`) reproduces it. That
rounding is not law, and the Belastingdienst is not consistent: one page rounds the Hillen deduction
up, another to the nearest euro.

Official figures that do not follow from the law as modelled:
* the «€ 4.950» of [FI 2027] par. 10.3.1 for a home above € 1.370.000. Art. 3.112 lid 1 says
  € 4.795, as [Forfait] does;
* the 24 months of prepaid interest in [FI 2026] and [FI 2027] par. 10.4.4, where the statute gives
  25;
* how [FI 2026] par. 10.4.2 spreads a closing commission above the maximum;
* a balance in [Besluit 2025] that lies above the repayment curve
  (`NlTax.Theorems.EigenWoning.decree_2025_balance_305227_fails_repayment_test`);
* the year by which a mistake must be repaired in [FI 2026] and [FI 2027] par. 10.5.3.

Sources (Belastingdienst unless another publisher is named, accessed 19 December 2026; the figures
for 2027 on 24 December 2026)
* [FI 2026] Fiscale informatie 2026, hoofdstuk 10 Eigen woning en restschuld vroegere eigen woning
  and hoofdstuk 12 Eigen woning met overwaarde verkocht: de bijleenregeling. [FI 2025] and [FI
  2027]: hoofdstuk 10 of those editions.
  https://www.belastingdienst.nl/wps/wcm/connect/fisin/fisin2026/eigen_woning_en_restschuld_vroegere
* [Forfait] Hoe werkt het eigenwoningforfait?
  https://www.belastingdienst.nl/wps/wcm/connect/nl/koopwoning/content/hoe-werkt-eigenwoningforfait
* [Hillen] Geen of een kleine eigenwoningschuld (figures for 2027).
* [Toerekening] Vooruit- en achterafbetaalde rente en kosten.
* [Deel van het jaar] Deel van het jaar eigen woning.
* [Twee woningen] Verschillende eigen woningen in het jaar.
* [Uitzending] Tijdelijke uitzending of overplaatsing.
* [Hypotheek] Ik heb een hypotheek of lening.
* [Achterstand] Betalingsachterstand bij aflossen hypotheek of lening.
* [C-biljet 2025] Toelichting C-biljet 2025 (IB 316 - 1T51FD).
* [MvT] Memorie van toelichting, Tweede Kamer, Kamerstuk 33 405, nr. 3.
  https://zoek.officielebekendmakingen.nl/kst-33405-3.html
* [Besluit 2025] Decree of 24 January 2025 on excessive interest on a family loan, BWBR0050717.
-/

namespace NlTax.EigenWoning.Tests

open NlTax NlTax.EigenWoning

/-- A debt against its curve on one 31 December, without any excuse. -/
@[modelkeuze "invoer: schuld en curve op 31 december, zonder verontschuldiging"]
def stand (schuld maximaleSchuld : Euro) : Eindejaarstoets :=
  { schuld := schuld, maximaleSchuld := maximaleSchuld }

/-! ## Eigenwoningforfait (art. 3.112 and 3.115) -/

/-- [Forfait], 2026 and 2027: «€ 280.000 x 0,0035 = € 980.» Exact. -/
example : eigenwoningforfait p2026 280000 = 980 ∧ eigenwoningforfait p2027 280000 = 980 := by
  decide +kernel

/-- [Deel van het jaar]: WOZ value 276.000, registered from 15 September, so 107 of 365 days. «Het
eigenwoningforfait voor het hele jaar is: € 966» and «U vult in op uw aangifte: € 283 (€ 966 : 365 x
107)». Exact 283,18…, rounded down. -/
example : eigenwoningforfait p2026 276000 = 966 ∧
    heleEuroOmlaag (voordelenDeelVanJaar (eigenwoningforfait p2026 276000) 107) = 283 := by
  decide +kernel

/-- [Twee woningen]: an old home of 200.000 for 100 days and a new one of 300.000 for 265 days.
Published: «€ 191 (€ 700 : 365 dagen x 100)», «€ 762 (€ 1.050 : 365 x 265)» and «€ 953 (€ 191 +
€ 762)». The page rounds each home down before adding; the exact total is 954,11. -/
example :
    let oud := voordelenDeelVanJaar (eigenwoningforfait p2026 200000) 100
    let nieuw := voordelenDeelVanJaar (eigenwoningforfait p2026 300000) 265
    eigenwoningforfait p2026 200000 = 700 ∧ eigenwoningforfait p2026 300000 = 1050 ∧
      heleEuroOmlaag oud = 191 ∧ heleEuroOmlaag nieuw = 762 ∧
      heleEuroOmlaag oud + heleEuroOmlaag nieuw = 953 ∧ heleEuroOmlaag (oud + nieuw) = 954 := by
  decide +kernel

/-- [Deel van het jaar], two owners who are not partners, half each, WOZ value 300.000:
«Eigenwoningforfait voor het hele huis: € 1.050» and «U geeft aan in uw aangifte € 525». Exact. -/
example : voordelenMedeEigenaar (voordelenArt3112 p2026 .hoofdverblijf 300000) (1 / 2) = 525 := by
  decide +kernel

/-- [Uitzending]: WOZ value 300.000, abroad from 1 January 2026. «Over 2026 telt u een
eigenwoningforfait van € 1.650 (= 0,55% x € 300.000) op bij uw inkomen.» Exact. With the interest of
15.000 that the page calls deductible, the home gives −13.350 (derived). -/
example : voordelenArt3112 p2026 .tijdelijkAfwezig 300000 = 1650 ∧
    belastbareInkomsten (voordelenArt3112 p2026 .tijdelijkAfwezig 300000) 15000 = -13350 := by
  decide +kernel

/-- [Twee woningen], «Let op!»: the forfait is € 0 while a home is empty and for sale, or being
built (art. 3.112 lid 4). -/
example : voordelenArt3112 p2026 .leegstaandOfInAanbouw 300000 = 0 := by decide +kernel

/-! Derived: the jumps where a low row starts, no jump at 1.350.000 (2025: 1.330.000), and 2.700
more during temporary absence above that value. -/
example : eigenwoningforfait p2026 12500 = 0 ∧ eigenwoningforfait p2026 12501 = 12.501 := by
  decide +kernel
example : eigenwoningforfait p2026 75000 = 187.5 ∧ eigenwoningforfait p2026 75001 = 262.5035 := by
  decide +kernel
example : eigenwoningforfait p2026 1350000 = 4725 ∧
    eigenwoningforfait p2026 1350001 = 4725.0235 := by
  decide +kernel
example : forfaitUitzending p2026 1350000 = 7425 ∧
    forfaitUitzending p2026 1500000 - eigenwoningforfait p2026 1500000 = 2700 := by
  decide +kernel
example : eigenwoningforfait p2025 1330000 = 4655 ∧ forfaitUitzending p2025 1330000 = 7315 := by
  decide +kernel

/-- 2027: no jump at 1.370.000 either, with the «€ 4.795 + 2,35% van de waarde van de woning boven
€ 1.370.000» of [Forfait] and, during temporary absence, the «€ 7.535» of [FI 2027] par. 10.2.6. The
«€ 4.950» of [FI 2027] par. 10.3.1 would make a jump of 155. -/
example : eigenwoningforfait p2027 1370000 = 4795 ∧
    eigenwoningforfait p2027 1370001 = 4795.0235 ∧ forfaitUitzending p2027 1370000 = 7535 := by
  decide +kernel

/-! ## Letting the home or a room (art. 3.113, 3.114): derived -/

example : tijdelijkeVerhuur p2026 1000 = 700 := by decide +kernel
example : kamerverhuurvrijstelling p2026 6633 ∧ ¬ kamerverhuurvrijstelling p2026 6633.01 := by
  decide +kernel
example : kamerverhuurvrijstelling p2027 6927 ∧ ¬ kamerverhuurvrijstelling p2027 6927.01 := by
  decide +kernel

/-! ## The Hillen deduction (art. 3.123a) -/

/-- [Forfait], 2026: forfait 1.200, costs 1.000. «Uw aftrek voor geen of een kleine
eigenwoningschuld is € 144 (= € 200 x 71,867%). Dat betekent dat we het verschil van € 56 bij uw
'inkomen uit werk en woning' optellen.» Exact 143,734 and 56,266; the deduction is rounded up. -/
example :
    let aftrek := aftrekGeenOfGeringeEigenwoningschuld p2026 1200 1000
    aftrek = 143.734 ∧ heleEuroOmhoog aftrek = 144 ∧
      belastbareInkomsten 1200 1000 - aftrek = 56.266 ∧
      belastbareInkomsten 1200 1000 - (heleEuroOmhoog aftrek : ℚ) = 56 := by
  decide +kernel

/-- [FI 2026] par. 10.4.5: forfait 1.500, costs 1.200. «U krijgt dan een aftrek vanwege geen of een
kleine eigenwoningschuld van € 300 x 71,867% = € 216.» Exact 215,601. -/
example : aftrekGeenOfGeringeEigenwoningschuld p2026 1500 1200 = 215.601 ∧
    heleEuroOmhoog (aftrekGeenOfGeringeEigenwoningschuld p2026 1500 1200) = 216 := by
  decide +kernel

/-- [FI 2025], the same example: 230. Exact with the «76 2/3%» of the statute. The page prints
76,666%, which would give 229,998. -/
example : aftrekGeenOfGeringeEigenwoningschuld p2025 1500 1200 = 230 := by decide +kernel

/-- The phase-out of art. 10.6bis: 71,867% in 2026, 67,067% in 2027 (also printed in [Hillen] and
[FI 2027]), 4,667% in 2040, nothing from 2041. The years 2028, 2031 and 2035 are derived. -/
example : hillenpercentage 0 = p2026.hillenPct ∧ hillenpercentage 1 = p2027.hillenPct ∧
    hillenpercentage 2 = pct 62.267 ∧ hillenpercentage 5 = pct 47.867 ∧
    hillenpercentage 9 = pct 28.667 ∧ hillenpercentage 14 = pct 4.667 ∧ hillenpercentage 15 = 0 :=
    by decide +kernel

/-- [Hillen], 2027: forfait 1.200, costs 1.000. «Uw aftrek voor geen of een kleine eigenwoningschuld
is € 135 (= € 200 x 67,067%). Dat betekent dat we het verschil van € 65 bij uw 'inkomen uit werk en
woning' optellen.» Exact 134,134, so this page rounds up. -/
example : aftrekGeenOfGeringeEigenwoningschuld p2027 1200 1000 = 134.134 ∧
    heleEuroOmhoog (aftrekGeenOfGeringeEigenwoningschuld p2027 1200 1000) = 135 := by
  decide +kernel

/-- [FI 2027] par. 10.4.5: forfait 1.500, costs 1.200. «U krijgt dan een aftrek vanwege geen of een
kleine eigenwoningschuld van € 300 x 67,067% = € 201.» Exact 201,201. This page rounds to the
nearest euro; rounding up would give 202. -/
example : aftrekGeenOfGeringeEigenwoningschuld p2027 1500 1200 = 201.201 ∧
    heleEuroRekenkundig (aftrekGeenOfGeringeEigenwoningschuld p2027 1500 1200) = 201 ∧
    heleEuroOmhoog (aftrekGeenOfGeringeEigenwoningschuld p2027 1500 1200) = 202 := by
  decide +kernel

/-- [Hillen], 2027, the own-home part of the example with a wage of 80.000, forfait 4.000 and costs
3.500: «€ 500 x 67,067% = € 336. Dat betekent dat we het verschil van € 164 bij uw 'inkomen uit werk
en woning' optellen.» and «€ 80.000 + € 164 = € 80.164». Exact 335,335. The rate cap counts the
gross costs of 3.500 (art. 2.10 lid 3 d). -/
example :
    let aftrek := aftrekGeenOfGeringeEigenwoningschuld p2027 4000 3500
    aftrek = 335.335 ∧ heleEuroOmhoog aftrek = 336 ∧
      80000 + (belastbareInkomsten 4000 3500 - (heleEuroOmhoog aftrek : ℚ)) = 80164 ∧
      aftrekbareKostenVoorTariefsaanpassing 3500 = 3500 := by
  decide +kernel

/-- Derived: the same home with the 2026 percentage, 500 × 71,867% = 359,335, so 360 when rounded
up. -/
example : heleEuroOmhoog (aftrekGeenOfGeringeEigenwoningschuld p2026 4000 3500) = 360 := by
  decide +kernel

/-- [Toerekening] and [FI 2026] par. 10.4.5 (art. 3.123a lid 4): forfait 1.500, interest over the
first half of 2026 (2.400) paid in December 2025 and over the second half (2.400) in January 2027.
«Omdat de toegerekende rente over 2026 (€ 4.800) hoger is dan het eigenwoningforfait (€ 1.500),
krijgt u in dat geval geen aftrek vanwege geen of een kleine eigenwoningschuld.» Counting only what
was paid in 2026, which is nothing, would have given 1.078,005. -/
example :
    let rente := toegerekendeKosten [⟨2400, false, 6, 6, false⟩, ⟨2400, false, 6, 6, false⟩]
    rente = 4800 ∧ aftrekGeenOfGeringeEigenwoningschuld p2026 1500 rente = 0 ∧
      aftrekGeenOfGeringeEigenwoningschuld p2026 1500 0 = 1078.005 := by
  decide +kernel

/-! Derived: what a main home with WOZ value 400.000 or 1.500.000 adds to box 1 income. -/
example : saldoEigenWoning p2026 400000 0 = 393.862 ∧ saldoEigenWoning p2026 400000 1000 = 112.532 ∧
    saldoEigenWoning p2026 400000 1400 = 0 ∧ saldoEigenWoning p2026 400000 9000 = -7600 := by
  decide +kernel
example : saldoEigenWoning p2026 1500000 0 = 2320.9725 := by decide +kernel

/-! ## Partners (art. 2.17, art. 3.123a lid 3) -/

/-- [C-biljet 2025], question 44: income 3.000 and deductions 13.000 give −10.000; a partner with
60% reports 1.800, 7.800 and −6.000. Exact. -/
example : belastbareInkomsten 3000 13000 = -10000 ∧
    toegerekendAanPartner (60 / 100) 3000 = 1800 ∧ toegerekendAanPartner (60 / 100) 13000 = 7800 ∧
    toegerekendAanPartner (60 / 100) (belastbareInkomsten 3000 13000) = -6000 := by
  decide +kernel

/-! Derived: the Hillen deduction of a couple split 60/40, and half each when their joint income
from the home is 0 (a model choice). -/
example : aftrekGeenOfGeringeEigenwoningschuldPartner p2026 1500 1200 180 120 = 129.3606 ∧
    aftrekGeenOfGeringeEigenwoningschuldPartner p2026 1500 1200 100 (-100) = 107.8005 := by
  decide +kernel

/-! ## Costs (art. 3.120, 3.121) -/

/-- [FI 2026] par. 10.4.4 (art. 3.120 lid 3 a and lid 4): 24.000 of interest paid in August 2026 for
15 August 2026 to 14 August 2028. «U betaalde over 24 maanden, waarvan 5 maanden in 2026. U mag in
2025 5/24 x € 24.000 = € 5.000 aftrekken.» («2025» is a misprint for 2026.) «In 2027 is dit € 9.500
en in 2028 € 9.500.» Exact with 24 months. [FI 2027] has the same amounts one year later.

The statute counts part months as whole ones, and the period touches 25 calendar months. With 25 the
amounts are 4.800 and 9.600. -/
example : vooruitbetaaldeRenteInJaar 24000 true 5 24 = 5000 ∧
    vooruitbetaaldeRentePerLaterJaar 24000 5000 2 = 9500 := by
  decide +kernel
example : vooruitbetaaldeRenteInJaar 24000 true 5 25 = 4800 ∧
    vooruitbetaaldeRentePerLaterJaar 24000 4800 2 = 9600 := by
  decide +kernel

/-- Derived: interest paid in 2026 for a period up to 1 July 2027 is deductible at once. -/
example : vooruitbetaaldeRenteInJaar 2400 false 0 6 = 2400 := by decide +kernel

/-- [FI 2026] par. 10.4.1: «U betaalt € 3.000 rente […] De bank betaalt u […] € 2.000 negatieve
rente. […] De rente die u mag aftrekken over deze hypotheek is € 1.000.» A net receipt need not be
reported. -/
example : renteNaSaldering 3000 2000 = 1000 ∧ renteNaSaldering 2000 3000 = 0 := by decide +kernel

/-- [FI 2026] hoofdstuk 12, example 1: «Stel: uw rente is € 10.000 en uw totale hypotheek of lening
is € 200.000. Dan is de aftrekbare rente: € 10.000 x (€ 180.000 / € 200.000) = € 9.000.» Exact. -/
example : renteEigenwoningschuld 10000 200000 180000 = 9000 := by decide +kernel

/-- [FI 2026] par. 10.4.2, example 1: a closing commission of 6.030 paid on 1 July 2012 for a loan
of 20 years. «In dit voorbeeld mocht u in 2012 het maximumbedrag van € 3.630 aftrekken.» The page
does not give the debt; this holds for every debt of 242.000 or more, where 1,5% reaches 3.630.

Not reproduced: the page spreads the other 2.400 as «€ 2.400 : 19 = € 127» a year. Under the 2026
text it is prepaid cost: 6 of the 240 months fall in 2012 (60) and the rest is spread over the 20
calendar years 2013 to 2032 (117 a year, the second check). [FI 2027] gives the same figures for a
loan of 2014. -/
example (schuld : Euro) (h : 242000 ≤ schuld) :
    afsluitprovisieNietVooruitbetaald p2026 6030 schuld = 3630 := by
  have hp : (3630 : ℚ) ≤ p2026.afsluitprovisiePct * schuld := by norm_num [p2026, pct]; linarith
  rw [afsluitprovisieNietVooruitbetaald, show p2026.afsluitprovisieMax = 3630 from rfl,
    min_eq_right hp]
  norm_num
example : vooruitbetaaldeRenteInJaar 2400 true 6 240 = 60 ∧
    vooruitbetaaldeRentePerLaterJaar 2400 60 20 = 117 := by
  decide +kernel
/-- Derived: for a debt of 200.000 the maximum is 1,5% of it, 3.000. -/
example : afsluitprovisieNietVooruitbetaald p2026 6030 200000 = 3000 := by decide +kernel

/-- Derived (art. 3.121): two owners who are not partners, with purchase debts of 75.000 and 25.000,
pay 12.000 of interest together; the first also pays 500 of ground rent. He deducts
12.000 × 75% + 500. -/
example : aftrekbareKostenMedeEigenaar 12000 75000 100000 500 = 9500 := by decide +kernel

/-! ## Eigenwoningschuld and eigenwoningreserve (art. 3.119a, 3.119aa, 3.119e lid 5) -/

/-- [FI 2026] hoofdstuk 12, example 1: the old home is sold for 200.000 with 3.000 of selling costs
and an eigenwoningschuld of 109.000: «de totale overwaarde is € 88.000», the new eigenwoningreserve.
The new home costs 268.000 in all: «min eigenwoningreserve (€ 88.000) is € 180.000». A loan of
200.000 then counts for 180.000, and the reserve is used up. Exact. -/
example : vervreemdingssaldo 200000 3000 109000 = 88000 ∧
    eigenwoningreserveNaVervreemding 0 88000 = 88000 ∧
    schuldInVerbandMetEigenWoning 200000 268000 0 0 88000 0 = 180000 ∧
    eigenwoningreserveNaVerwerving 88000 268000 180000 = 0 := by
  decide +kernel

/-- Example 2 of the same chapter: net proceeds of 250.000 and an eigenwoningschuld of 225.000: «De
overwaarde is dan € 25.000»; with an earlier reserve of 40.000 «is uw nieuwe eigenwoningreserve
€ 65.000». The new home costs 350.000: «een eigenwoningschuld mag hebben van maximaal € 285.000 (=
€ 350.000 - € 65.000)». Exact. -/
example : vervreemdingssaldo 250000 0 225000 = 25000 ∧
    eigenwoningreserveNaVervreemding 40000 25000 = 65000 ∧
    schuldInVerbandMetEigenWoning 350000 350000 0 0 65000 0 = 285000 ∧
    eigenwoningreserveNaVerwerving 65000 350000 285000 = 0 := by
  decide +kernel

/-- Derived: a purchase does not raise a negative reserve, because art. 3.119aa lid 2 only lets it
fall («neemt af, doch niet verder dan tot nihil»). -/
example : eigenwoningreserveNaVerwerving (-5000) 268000 180000 = -5000 ∧
    eigenwoningreserveNaVerwerving 0 268000 180000 = 0 := by
  decide +kernel

/-- Derived (art. 3.119a lid 2 c, art. 3.119aa lid 2 a): on top of home debts of 200.000, a loan of
6.000 pays 4.000 of closing commission (1,5% × 200.000 = 3.000 counts) and 1.500 of other mortgage
costs, so 4.500 of it counts. Such a loan is part of the eigenwoningschuld that keeps the reserve
up: a home of 300.000, a reserve of 50.000 and an eigenwoningschuld of 250.000 + 4.500 leave 4.500.
An eigenwoningschuld above the purchase costs leaves the reserve as it is. -/
example : schuldVoorKostenVanDeSchulden p2026 6000 4000 1500 200000 = 4500 ∧
    eigenwoningreserveNaVerwerving 50000 300000 (250000 + 4500) = 4500 ∧
    eigenwoningreserveNaVerwerving 2000 300000 (298000 + 4500) = 2000 := by
  decide +kernel

/-- [FI 2026] hoofdstuk 12, "Partnerregeling" (art. 3.119a lid 4): you sell for 200.000 with an
eigenwoningschuld of 160.000, «Uw eigenwoningreserve is dus € 40.000». Your partner buys for 220.000
and borrows all of it: «Daardoor is zijn maximale eigenwoningschuld € 180.000». Exact. -/
example : vervreemdingssaldo 200000 0 160000 = 40000 ∧
    eigenwoningschuldNaPartnerreserve (schuldInVerbandMetEigenWoning 220000 220000 0 0 0 0) 40000 =
      180000 := by
  decide +kernel

/-- [MvT] on art. 3.119e lid 5 (lid 6 in the bill): the curve allows 180.000 at the end of 2018, the
debt is 183.000 and the home is sold for 205.000. The reserve would be «€ 205 000 minus € 183 000 =
€ 22 000», but because only 180.000 still counts, «heeft A een eigenwoningreserve van € 205 000
minus € 180 000 = € 25 000». Exact. -/
example : vervreemdingssaldo 205000 0 183000 = 22000 ∧
    eigenwoningschuldTotDeCurve 183000 180000 = 180000 ∧
    vervreemdingssaldo 205000 0 (eigenwoningschuldTotDeCurve 183000 180000) = 25000 := by
  decide +kernel

/-- [FI 2026] par. 12.3.1: «U verkoopt een woning met een overwaarde van € 20.000. 2 jaar later
verkoopt u nog een eigen woning met een overwaarde van € 10.000. Uw eigenwoningreserve is op dat
moment € 30.000 (€ 20.000 + € 10.000). Een jaar later is uw eigenwoningreserve nog maar € 10.000,
omdat er 3 jaar verstreken is sinds u de woning met een overwaarde van € 20.000 hebt verkocht.»
Exact, with 1 March 2023 and 1 March 2025 as the dates (the page gives none). Derived: one day
before the third anniversary the first gain still counts. -/
example :
    let lagen := reservelagenNaVervreemding
      (reservelagenNaVervreemding [] ⟨2023, 3, 1⟩ 20000) ⟨2025, 3, 1⟩ 10000
    reservelagenTotaal (reservelagenNaVerval ⟨2025, 3, 1⟩ lagen) = 30000 ∧
      reservelagenTotaal (reservelagenNaVerval ⟨2026, 2, 28⟩ lagen) = 30000 ∧
      reservelagenTotaal (reservelagenNaVerval ⟨2026, 3, 1⟩ lagen) = 10000 := by
  decide +kernel

/-- Derived, from the model's reading that a loss lapses too (`reservelagenNaVerval`): a loss of
20.000 on 1 March 2023 and a gain of 50.000 on 1 March 2024 give 30.000, and 50.000 once the loss
has lapsed on 1 March 2026. -/
example :
    let lagen := reservelagenNaVervreemding
      (reservelagenNaVervreemding [] ⟨2023, 3, 1⟩ (-20000)) ⟨2024, 3, 1⟩ 50000
    reservelagenTotaal (reservelagenNaVerval ⟨2025, 3, 1⟩ lagen) = 30000 ∧
      reservelagenTotaal (reservelagenNaVerval ⟨2026, 3, 1⟩ lagen) = 50000 := by
  decide +kernel

/-- [FI 2026] par. 12.3.1 (art. 3.119aa lid 2 c): «U hebt een eigenwoningreserve van € 35.000 die u
niet in uw nieuwe woning hebt gestoken. U gaat vervolgens de nieuwe woning verbouwen voor € 15.000
[…]. Uw eigenwoningreserve is dan nog maar € 20.000 (€ 35.000 - € 15.000).» Exact. -/
example : eigenwoningreserveNaVerbetering 35000 15000 = 20000 := by decide +kernel

/-- [FI 2026] par. 12.3.1 (art. 3.119a lid 10): a home of 250.000 owned half each, a reserve of
50.000 with one partner, and a joint debt of 200.000. Apart «mag uw partner dan maar over € 75.000
de rente aftrekken en u over € 100.000. Over € 25.000 aan eigenwoningschuld is de rente dan niet
aftrekbaar.» Together «is zowel van u als van uw partner de rente van deze eigenwoningschuld
aftrekbaar», each «Eigenwoningschuld: € 100.000». Exact. -/
example : schuldInVerbandMetEigenWoning 100000 125000 0 0 0 0 = 100000 ∧
    schuldInVerbandMetEigenWoning 100000 125000 0 0 50000 0 = 75000 ∧
    kanSamenTotEigenwoningschuldBehoren 200000 250000 0 0 0 50000 0 0 = 200000 ∧
    eigenwoningschuldMetGezamenlijkeSchuld 75000 25000 200000 175000 = 100000 := by
  decide +kernel

/-- [FI 2026] par. 12.2.4, "van 2 eigenaren naar 1 eigenaar": a joint home sold for 200.000 with a
joint eigenwoningschuld of 80.000, «De overwaarde is dan € 120.000 (ieder € 60.000)». You alone then
buy for 280.000: «U mag dan een eigenwoningschuld hebben van maximaal € 160.000». Exact. The
partner's reserve of 60.000 is used up by that (derived, art. 3.119aa lid 2 b). -/
example : vervreemdingssaldo 200000 0 80000 = 120000 ∧
    eigenwoningreserveGerechtigde (1 / 2) 120000 = 60000 ∧
    schuldInVerbandMetEigenWoning 280000 280000 0 0 60000 0 = 220000 ∧
    eigenwoningschuldNaPartnerreserve 220000 60000 = 160000 ∧
    eigenwoningreserveNaPartnerverlaging 60000 220000 = 0 := by
  decide +kernel

/-- [FI 2026] par. 12.2.4, "van 1 eigenaar naar 2 eigenaren": you sell for 200.000 with an
eigenwoningschuld of 50.000, «De overwaarde is dan € 150.000». Together you buy for 240.000 (120.000
each): «U hebt dan geen eigenwoningschuld meer», «Het restant van de eigenwoningreserve is
€ 30.000», and your partner's maximum is «€ 90.000». Exact.

Derived: the page says the 30.000 stays your reserve. Under art. 3.119aa lid 2 b it falls to 0
because it lowered your partner's debt, and comes back when you no longer live there together. -/
example : vervreemdingssaldo 200000 0 50000 = 150000 ∧
    schuldInVerbandMetEigenWoning 120000 120000 0 0 150000 0 = 0 ∧
    eigenwoningreserveNaVerwerving 150000 120000 0 = 30000 ∧
    eigenwoningschuldNaPartnerreserve 120000 30000 = 90000 := by
  decide +kernel
example : eigenwoningreserveNaPartnerverlaging 30000 120000 = 0 ∧
    eigenwoningreserveNaEindePartnerverlaging 0 30000 = 30000 := by
  decide +kernel

/-! ## The repayment curve (art. 3.119c lid 1) -/

/-- [MvT]: «A koopt op 1 februari 2013 een woning […] Op 31 december van dat jaar geldt dat elf
maanden van de looptijd verstreken zijn». A debt of 18 September starts «per 1 oktober van dat
jaar», so 3 months by 31 December. -/
example : verstrekenGeheleKalendermaanden 2013 2 1 2013 12 true = 11 ∧
    verstrekenGeheleKalendermaanden 2013 9 18 2013 12 true = 3 := by
  decide +kernel

/-- [Besluit 2025]: a loan of 320.000 from 1 March 2020 at 9%, where 4,5% is the market rate. On 30
November 2022 «is de omvang van de lening € 313.483, terwijl deze op basis van een rente van 4,5%
€ 305.227 zou zijn». That is 33 months. Exact 313.482,87… and 305.226,41…, rounded up. -/
example : verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true = 33 ∧
    heleEuroOmhoog (maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 33) =
      305227 ∧
    heleEuroOmhoog (maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 9)) 360 33) =
      313483 := by
  decide +kernel

/-- [Besluit 2025]: «Het bedrag aan rente in 2020 is € 23.940 op basis van een rentepercentage van
9%, terwijl de rente € 11.929 is op basis van een rentepercentage van 4,5%.» Interest over the ten
months March to December 2020 on a balance that follows the curve: exact 23.939,81… and 11.928,17…,
rounded up. This supports the model's choice of a monthly rate of one twelfth of the yearly rate. -/
example : verstrekenGeheleKalendermaanden 2020 3 1 2020 12 true = 10 ∧
    heleEuroOmhoog (∑ k ∈ Finset.range 10, maandelijkseRentevoet (pct 4.5) *
      maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 k) = 11929 ∧
    heleEuroOmhoog (∑ k ∈ Finset.range 10, maandelijkseRentevoet (pct 9) *
      maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 9)) 360 k) = 23940 := by
  decide +kernel

/-- [Hypotheek], a weak test: «U koopt in maart een eigen woning voor € 250.000 […] looptijd van 360
maanden […] Uw eigenwoningschuld op 31 december is (€ 250.000 - € 3.285 =) € 246.715.» and «Uw
eigenwoningschuld op 31 december van dat jaar is € 242.178». The page gives neither the rate nor the
day in March. A rate of 4% and a start after 1 March (9 and 21 months) were chosen to match, so this
shows only that the model can give these figures. -/
example : verstrekenGeheleKalendermaanden 2026 3 15 2026 12 true = 9 ∧
    verstrekenGeheleKalendermaanden 2026 3 15 2027 12 true = 21 ∧
    heleEuroRekenkundig (maximaleEigenwoningschuld 250000 (maandelijkseRentevoet (pct 4)) 360 9) =
      246715 ∧
    heleEuroRekenkundig (maximaleEigenwoningschuld 250000 (maandelijkseRentevoet (pct 4)) 360 21) =
      242178 := by
  decide +kernel

/-! Derived: the start and the end of the curve, and a change of schedule that changes nothing
because the rate stays the same. -/
example :
    let curve := maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360
    curve 0 = 320000 ∧ curve 360 = 0 ∧
      maximaleEigenwoningschuld (curve 33) (maandelijkseRentevoet (pct 4.5)) (360 - 33) 12 =
        curve 45 := by
  decide +kernel

/-- Derived: a loan of 200.000 repaid in equal instalments passes after 120 months at 4,5%. At a
rate of −0,5% it fails: the curve is then 129.972,92…, below the balance of 133.333,33. -/
example : voldoetAanAflossingseis (200000 * (1 - 120 / 360)) 200000
      (maandelijkseRentevoet (pct 4.5)) 360 120 ∧
    ¬ voldoetAanAflossingseis (200000 * (1 - 120 / 360)) 200000
      (maandelijkseRentevoet (pct (-0.5))) 360 120 := by
  decide +kernel

/-- Derived: at a rate of 0 the model uses equal instalments. The printed formula would divide by 0,
which Lean turns into 0, so it would give the whole 320.000. -/
example : maximaleEigenwoningschuld 320000 0 360 33 = 320000 * (1 - 33 / 360) ∧
    (320000 : ℚ) * (1 - ((1 + 0) ^ 33 - 1) / ((1 + 0) ^ 360 - 1)) = 320000 := by
  decide +kernel

/-! ## The yearly test on 31 December (art. 3.119e lid 1 to 4)

The amounts are illustrative, because the sources give none. What is checked is the official yes or
no for each year. -/

/-- [Achterstand], example (art. 3.119e lid 2 b): «In 2026 hebt u een betalingsachterstand opgelopen
door een onbedoelde fout in de betaling of berekening van de aflossing. U zorgt ervoor dat uw
aflossing voor 1 januari 2029 weer op de stand staat van de juiste berekening. […] U mag de betaalde
(hypotheek)rente blijven aftrekken.» -/
example : behoortTotEigenwoningschuldPerJaar .opSchema
    [stand 200001 200000, { stand 195001 195000 with onbedoeldeFout := true },
     stand 190000 190000] = [true, true, true] := by
  decide +kernel

/-- [FI 2026] par. 10.5.3, arrears without an excuse: «Het 1e jaar dat u een betalingsachterstand
hebt en het jaar daarna, mag u de rente nog aftrekken. […] Hebt u geen nieuw aflossingsschema
afgesproken? Dan voldoet u niet meer aan de voorwaarden en mag u de (hypotheek)rente niet meer
aftrekken. De lening valt dan in box 3 (sparen en beleggen).» -/
example : behoortTotEigenwoningschuldPerJaar .opSchema
    [stand 200001 200000, stand 195001 195000, stand 190001 190000] = [true, true, false] := by
  decide +kernel

/-- [MvT] on art. 3.119e lid 3 and 4, payment postponed: «Als dat in het vierde kalenderjaar na het
jaar van het ontstaan van de aflossingsachterstand nog steeds niet haalbaar is, wordt de betreffende
schuld met ingang van 1 januari van dat jaar niet meer aangemerkt als eigenwoningschuld». So without
a new schedule by the end of the fourth year after the arrears arose, that year does not count. With
one it does. It also counts when the debt is back on its old curve (model choice, see
`aflossingstoetsEindeJaar`). -/
example :
    let eersteVierJaar := [stand 200001 200000,
      { stand 200001 195000 with betalingsuitstel := true }, stand 200001 190000,
      stand 200001 185000]
    let perJaar := behoortTotEigenwoningschuldPerJaar .opSchema
    perJaar (eersteVierJaar ++ [stand 200001 180000]) = [true, true, true, true, false] ∧
      perJaar (eersteVierJaar ++ [{ stand 200001 180000 with nieuwSchemaNaUitstel := true }]) =
        [true, true, true, true, true] ∧
      perJaar (eersteVierJaar ++ [stand 180000 180000]) = [true, true, true, true, true] := by
  decide +kernel

/-- [MvT], example on art. 3.119e lid 2 a, in whole years: a loan of 200.000 over 30 years from
2013, arrears from 2018. In 2020 the debtor agrees a new schedule «voor het bedrag van 178 000 met
looptijd van nog 23 jaar». Seven years have passed (84 months), so 276 months are left. The example
gives no rate; 4% is used. -/
example : aflossingsschemaNaBetalingsproblemen ⟨200000, pct 4 / 12, 360⟩ 84 178000 (pct 4 / 12) =
    ⟨178000, pct 4 / 12, 23 * 12⟩ := by
  decide +kernel

/-- [FI 2026] and [FI 2027] par. 10.5.3 print a wrong year: «een betalingsachterstand die in 2022 is
ontstaan, moet u voor 1 januari 2026 herstellen.» [FI 2025] says «voor 1 januari 2025», which agrees
with art. 3.119e lid 2 b: back on the curve on 31 December 2024. A debt that is only back on 31
December 2025 no longer counts in 2024. -/
example : (behoortTotEigenwoningschuldPerJaar .opSchema
    [stand 200001 200000, { stand 195001 195000 with onbedoeldeFout := true },
     { stand 190001 190000 with onbedoeldeFout := true }, stand 185000 185000]).take 3 =
      [true, true, false] := by
  decide +kernel

/-- Derived (art. 3.119e lid 1 and 4): an annuity loan of 320.000 at 4,5% from 1 March 2024 that is
one euro above the curve on 31 December of 2024, 2025 and 2026. The interest of 2024 (11.928,17…)
and 2025 (14.097,50…) stays deductible. Of the interest of 2026 (about 13.851,30) nothing is. -/
example :
    let curve := maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360
    let rente := fun a b : ℕ => ∑ k ∈ Finset.Ico a b, maandelijkseRentevoet (pct 4.5) * curve k
    verstrekenGeheleKalendermaanden 2024 3 1 2024 12 true = 10 ∧
      aftrekbareRentePerJaar .opSchema [(stand (curve 10 + 1) (curve 10), rente 0 10),
        (stand (curve 22 + 1) (curve 22), rente 10 22),
        (stand (curve 34 + 1) (curve 34), rente 22 34)] = [rente 0 10, rente 10 22, 0] ∧
      ⌊rente 0 10 * 100⌋ = 1192817 ∧ ⌊rente 10 22 * 100⌋ = 1409750 ∧
      ⌊rente 22 34 * 100⌋ = 1385130 := by
  decide +kernel

/-- Derived (UR IB 2001 art. 17aa): the same loan, with every instalment paid on the 2nd of the next
month. On 31 December the December instalment is then still open, so the balance is a month behind
the curve. Taken literally, 2026 would be lost. With the instalment taken off, as art. 17aa says,
every year counts. -/
example :
    let curve := maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360
    let saldo := fun x : ℕ => curve (x - 1)
    let geteld := fun x : ℕ => schuldNaAflossingEersteWerkdagen (saldo x) (curve (x - 1) - curve x)
    behoortTotEigenwoningschuldPerJaar .opSchema
        ([10, 22, 34].map fun x => stand (saldo x) (curve x)) = [true, true, false] ∧
      behoortTotEigenwoningschuldPerJaar .opSchema
        ([10, 22, 34].map fun x => stand (geteld x) (curve x)) = [true, true, true] := by
  decide +kernel

/-! ## Rate change, move and refinancing (art. 3.119c lid 2 to 6, 3.119d) -/

/-- [MvT] on art. 3.119d, example 4 ("Goedkoper wonen met beschikking aflossingsstand"), in whole
years: 25, 21 and 30 years are 300, 252 and 360 months. X sells for 220.000 with an
eigenwoningschuld (EWS) of 180.000 and buys for 150.000: «De EWS is 150 000 – 40 000 = 110 000
(bijleenregeling)», «daarvan loopt 110 000 door (dus nog 25 jaar)», «Het restbedrag van 70 000 (met
nog 25 jaar te gaan) wordt vastgelegd als aflossingsstand». Four years later X sells for 150.000
with an eigenwoningschuld of 100.000 and buys for 250.000: «De EWS is 250 000 – 50 000 = 200 000»,
«X had nog een schuld van 100 000; die loopt door (dus nog 21 jaar)», «De schuld van 70 000 (stand
nog 25 jaar) herleeft door toepassing van de beschikking aflossingsstand», «X gaat een nieuwe lening
aan voor 30 000 (dus nog 30 jaar)». The example gives no rate; 4% is used. Exact. -/
example :
    vervreemdingssaldo 220000 0 180000 = 40000 ∧
    schuldInVerbandMetEigenWoning 150000 150000 0 0 40000 0 = 110000 ∧
    nieuweEigenwoningschuld [⟨180000, 300⟩] [] true 110000 (pct 4 / 12) =
      ([⟨110000, pct 4 / 12, 300⟩], [⟨70000, 300⟩]) ∧
    eigenwoningreserveNaVervreemding (eigenwoningreserveNaVerwerving 40000 150000 110000)
      (vervreemdingssaldo 150000 0 100000) = 50000 ∧
    schuldInVerbandMetEigenWoning 250000 250000 0 0 50000 0 = 200000 ∧
    nieuweEigenwoningschuld [⟨100000, 252⟩] [⟨70000, 300⟩] true 200000 (pct 4 / 12) =
      ([⟨100000, pct 4 / 12, 252⟩, ⟨70000, pct 4 / 12, 300⟩, ⟨30000, pct 4 / 12, 360⟩], []) := by
  decide +kernel

/-- Derived (art. 3.119c lid 2): after 33 months of a 360-month loan the rate falls to 3%. A debt of
300.000, below the curve, starts again from 300.000 with 327 months. A debt of 310.000, above it,
starts again from the curve (305.226,41…). -/
example :
    let schema : Aflossingsschema := ⟨320000, maandelijkseRentevoet (pct 4.5), 360⟩
    let nieuweRente := maandelijkseRentevoet (pct 3)
    aflossingsschemaNaRentewijziging schema 33 300000 nieuweRente = ⟨300000, nieuweRente, 327⟩ ∧
      (aflossingsschemaNaRentewijziging schema 33 310000 nieuweRente).startbedrag =
        schema.maximaleSchuld 33 := by
  decide +kernel

/-- Derived (art. 3.119d): a home is sold with an eigenwoningschuld of 200.000 and 300 months left,
and no new home is bought. A later debt of 250.000 gets 200.000 over the kept 300 months and 50.000
over a fresh 360. A later debt of 150.000 gets 300 months and leaves an aflossingsstand of 50.000.
-/
example : nieuweEigenwoningschuld [⟨200000, 300⟩] [] true 0 0 = ([], [⟨200000, 300⟩]) ∧
    nieuweEigenwoningschuld [] [⟨200000, 300⟩] false 250000 (pct 3 / 12) =
      ([⟨200000, pct 3 / 12, 300⟩, ⟨50000, pct 3 / 12, 360⟩], []) ∧
    nieuweEigenwoningschuld [] [⟨200000, 300⟩] false 150000 (pct 3 / 12) =
      ([⟨150000, pct 3 / 12, 300⟩], [⟨50000, 300⟩]) := by
  decide +kernel

/-- Derived (art. 3.119c lid 5): two debts of 100.000, with 300 and 240 months left, are refinanced
together for 150.000. The one with 240 months goes first. After a sale the other 50.000 becomes the
aflossingsstand. -/
example : nieuweEigenwoningschuld [⟨100000, 300⟩, ⟨100000, 240⟩] [] false 150000 (pct 3 / 12) =
      ([⟨100000, pct 3 / 12, 240⟩, ⟨50000, pct 3 / 12, 300⟩], []) ∧
    nieuweEigenwoningschuld [⟨100000, 300⟩, ⟨100000, 240⟩] [] true 150000 (pct 3 / 12) =
      ([⟨100000, pct 3 / 12, 240⟩, ⟨50000, pct 3 / 12, 300⟩], [⟨50000, 300⟩]) := by
  decide +kernel

end NlTax.EigenWoning.Tests
