import NlTax.Box1.EigenWoning

/-!
# Tests for `NlTax.Box1.EigenWoning`

Official worked examples first, each with its source, then a few checks derived from the statute
text (labelled "derived": they are our arithmetic, not an official figure). Source keys `[S..]`
are those of `(working notes, not published)`; other sources are named in full.

Each exact value is exact arithmetic on the official inputs and printed formula (the model must
match it; it is not the model's output copied back). Where the official figure is rounded, the
rounding is done by one of the practice helpers (`naarBovenAfgerond`, `naarBenedenAfgerond`,
`rekenkundigAfgerond`), which are Belastingdienst practice and not law. The Belastingdienst does not
round the Hillen deduction the same way on every page (see T20 and the Fiscale informatie 2027
example); both are reproduced, each with the helper that fits.
-/

namespace NlTax.EigenWoning.Tests

open NlTax NlTax.EigenWoning

/-! ## Eigenwoningforfait (art. 3.112) -/

/-- T17 [S9] "Hoe werkt het eigenwoningforfait": «€ 280.000 x 0,0035 = € 980.» Exact. -/
example : eigenwoningforfait p2026 280000 = 980 := by decide +kernel

/-- Belastingdienst "Deel van het jaar eigen woning" (undated page; its 0,35% is the 2026 rate): WOZ
276.000, registered from 15 September, 107 of 365 days. «Het eigenwoningforfait voor het hele jaar
is: € 966» and «U vult in op uw aangifte: € 283 (€ 966 : 365 x 107)». Exact 283,18…; the page
rounds down. -/
example : eigenwoningforfait p2026 276000 = 966 := by decide +kernel
example : naarBenedenAfgerond (voordelenDeelVanJaar (eigenwoningforfait p2026 276000) 107) = 283 := by
  decide +kernel

/-- Belastingdienst "Verschillende eigen woningen in het jaar" (undated page, 0,35%): old home WOZ
200.000 for 100 days, new home WOZ 300.000 for 265 days. Published: 700 and «€ 191 (€ 700 : 365 dagen x 100)»,
1.050 and «€ 762 (€ 1.050 : 365 x 265)», total «€ 953 (€ 191 + € 762)». The page rounds each home
down and then adds; the exact total is 954,11 (rounding the total would give 954). -/
example : eigenwoningforfait p2026 200000 = 700 := by decide +kernel
example : eigenwoningforfait p2026 300000 = 1050 := by decide +kernel
example : naarBenedenAfgerond (voordelenDeelVanJaar (eigenwoningforfait p2026 200000) 100) = 191 := by
  decide +kernel
example : naarBenedenAfgerond (voordelenDeelVanJaar (eigenwoningforfait p2026 300000) 265) = 762 := by
  decide +kernel
example : naarBenedenAfgerond (voordelenDeelVanJaar (eigenwoningforfait p2026 200000) 100) +
    naarBenedenAfgerond (voordelenDeelVanJaar (eigenwoningforfait p2026 300000) 265) = 953 := by
  decide +kernel
example : naarBenedenAfgerond (voordelenDeelVanJaar (eigenwoningforfait p2026 200000) 100 +
    voordelenDeelVanJaar (eigenwoningforfait p2026 300000) 265) = 954 := by
  decide +kernel

/-- Belastingdienst "Deel van het jaar eigen woning", co-owners who are not partners (art. 3.115):
WOZ 300.000, half each. «Eigenwoningforfait voor het hele huis: € 1.050» and «U geeft aan in uw
aangifte € 525». Exact. -/
example : voordelenMedeEigenaar (voordelenArt3112 p2026 .hoofdverblijf 300000) (1 / 2) = 525 := by
  decide +kernel

/-- Belastingdienst "Tijdelijke uitzending of overplaatsing" (2026), art. 3.112 lid 5: WOZ
300.000, abroad from 1 January 2026. «Over 2026 telt u een eigenwoningforfait van € 1.650
(= 0,55% x € 300.000) op bij uw inkomen.» Exact. The page also says the € 15.000 interest stays
deductible; the resulting belastbare inkomsten (derived, not printed) are −13.350. -/
example : voordelenArt3112 p2026 .tijdelijkAfwezig 300000 = 1650 := by decide +kernel
example : belastbareInkomsten (voordelenArt3112 p2026 .tijdelijkAfwezig 300000) 15000 = -13350 := by
  decide +kernel

/-- Belastingdienst "Verschillende eigen woningen", «Let op!»: the forfait is € 0 while the home is
empty and for sale, or being built (art. 3.112 lid 4). -/
example : voordelenArt3112 p2026 .leegstaandOfInAanbouw 300000 = 0 := by decide +kernel

/-! Derived from the statute text (art. 3.112 lid 1 and 5), not official examples: the jumps at the
low row bounds, continuity at 1.350.000, and the constant gap of 2.700 between lid 5 and lid 1 above
1.350.000. -/
example : eigenwoningforfait p2026 12500 = 0 ∧ eigenwoningforfait p2026 12501 = 12.501 := by
  decide +kernel
example : eigenwoningforfait p2026 75000 = 187.5 ∧ eigenwoningforfait p2026 75001 = 262.5035 := by
  decide +kernel
example : eigenwoningforfait p2026 1350000 = 4725 ∧ eigenwoningforfait p2026 1350001 = 4725.0235 := by
  decide +kernel
example : forfaitUitzending p2026 1350000 = 7425 ∧
    forfaitUitzending p2026 1500000 - eigenwoningforfait p2026 1500000 = 2700 := by
  decide +kernel
/-- Derived: the 2025 table (WOZ 1.330.000 threshold, € 4.655) is continuous at its top too. -/
example : eigenwoningforfait p2025 1330000 = 4655 ∧ forfaitUitzending p2025 1330000 = 7315 := by
  decide +kernel

/-! ## Temporary letting and room letting (art. 3.113, 3.114) — derived, no official figures -/

example : tijdelijkeVerhuur p2026 1000 = 700 := by decide +kernel
example : kamerverhuurvrijstelling p2026 6633 ∧ ¬ kamerverhuurvrijstelling p2026 6633.01 := by
  decide +kernel

/-! ## Aftrek wegens geen of geringe eigenwoningschuld (art. 3.123a, "Hillen") -/

/-- T18 [S9] (2026): forfait 1.200, costs 1.000. «Uw aftrek voor geen of een kleine
eigenwoningschuld is € 144 (= € 200 x 71,867%). Dat betekent dat we het verschil van € 56 bij uw
'inkomen uit werk en woning' optellen.» Exact 143,734 and 56,266; the page rounds the deduction up
(rounding to nearest gives the same here). -/
example : aftrekGeenOfGeringeEigenwoningschuld p2026 1200 1000 = 143.734 := by decide +kernel
example : naarBovenAfgerond (aftrekGeenOfGeringeEigenwoningschuld p2026 1200 1000) = 144 := by
  decide +kernel
example : belastbareInkomsten 1200 1000 - aftrekGeenOfGeringeEigenwoningschuld p2026 1200 1000 =
    56.266 := by
  decide +kernel
example : belastbareInkomsten 1200 1000 -
    (naarBovenAfgerond (aftrekGeenOfGeringeEigenwoningschuld p2026 1200 1000) : ℚ) = 56 := by
  decide +kernel

/-- T19 [S15] par. 10.4.5 (Fiscale informatie 2026): forfait 1.500, costs 1.200. «U krijgt dan een
aftrek vanwege geen of een kleine eigenwoningschuld van € 300 x 71,867% = € 216.» Exact 215,601. -/
example : aftrekGeenOfGeringeEigenwoningschuld p2026 1500 1200 = 215.601 := by decide +kernel
example : naarBovenAfgerond (aftrekGeenOfGeringeEigenwoningschuld p2026 1500 1200) = 216 := by
  decide +kernel

/-- T19, 2025 version [S23] (Fiscale informatie 2025): 300 × 76 2/3% = 230. Exact with the 2025
statute percentage «76 2/3%» (the page prints 76,666%, which would give 229,998). -/
example : aftrekGeenOfGeringeEigenwoningschuld p2025 1500 1200 = 230 := by decide +kernel

/-- The phase-out of art. 10.6bis: 2026 is the printed 71,867%; 2027 is 67,067% (the Belastingdienst
pages [S16] and [S54] print the same); the last year 2040 is 4,667%; from 2041 the deduction is
gone. The 2026 parameter set agrees with the schedule. -/
example : hillenpercentage 0 = pct 71.867 ∧ hillenpercentage 1 = pct 67.067 ∧
    hillenpercentage 14 = pct 4.667 ∧ hillenpercentage 15 = 0 := by
  decide +kernel
example : p2026.hillenPct = hillenpercentage 0 := by decide +kernel
/-- Derived (eigen-woning.md section 9.1): the table 2028 … 2035. -/
example : hillenpercentage 2 = pct 62.267 ∧ hillenpercentage 5 = pct 47.867 ∧
    hillenpercentage 9 = pct 28.667 := by
  decide +kernel

/-- T20 [S16] (2027): forfait 1.200, costs 1.000. «Uw aftrek voor geen of een kleine
eigenwoningschuld is € 135 (= € 200 x 67,067%). Dat betekent dat we het verschil van € 65 bij uw
'inkomen uit werk en woning' optellen.» Exact 134,134: this page rounds UP (to nearest would give
134). Only the 2027 Hillen percentage is fixed law; the other 2027 figures are not modelled, and the
Hillen function reads only `hillenPct`, so the 2026 set with the 2027 percentage is used. -/
example : aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 1200 1000
    = 134.134 := by
  decide +kernel
example : naarBovenAfgerond
    (aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 1200 1000)
    = 135 := by
  decide +kernel

/-- Fiscale informatie 2027, par. 10.4.5 [S54]: forfait 1.500, costs 1.200. «U krijgt dan een
aftrek vanwege geen of een kleine eigenwoningschuld van € 300 x 67,067% = € 201.» Exact 201,201.
This page does NOT round up (that would give 202, as T20's page would); it fits rounding to nearest.
Diagnosis: Belastingdienst practice is not uniform; the statute has no rounding rule. -/
example : aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 1500 1200
    = 201.201 := by
  decide +kernel
example : rekenkundigAfgerond
    (aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 1500 1200)
    = 201 := by
  decide +kernel
example : naarBovenAfgerond
    (aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 1500 1200)
    = 202 := by
  decide +kernel

/-- T21 [S16] (2027), own-home part: wage 80.000, forfait 4.000, interest and costs 3.500.
«Uw aftrek voor geen of een kleine eigenwoningschuld is: € 500 x 67,067% = € 336. Dat betekent dat
we het verschil van € 164 bij uw 'inkomen uit werk en woning' optellen.» and «€ 80.000 + € 164 =
€ 80.164». The rate-cap item is the gross 3.500 (art. 2.10 lid 3 d), not 500 and not 164. The
rate correction itself (2.845 × 11,48% = 326) uses 2027 figures of the Belastingplan 2027, which is
adopted but not yet in the Staatsblad, and belongs to the tariff module, so it is not tested here. -/
example : aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 4000 3500
    = 335.335 := by
  decide +kernel
example : naarBovenAfgerond
    (aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 4000 3500)
    = 336 := by
  decide +kernel
example : 80000 + (belastbareInkomsten 4000 3500 - (naarBovenAfgerond
    (aftrekGeenOfGeringeEigenwoningschuld { p2026 with hillenPct := hillenpercentage 1 } 4000 3500) : ℚ))
    = 80164 := by
  decide +kernel
example : aftrekbareKostenVoorTariefsaanpassing 3500 = 3500 := by decide +kernel

/-- T21b (UNVERIFIED: search-engine excerpts of an older version of [S16]; not on a live official
page). The 2026 numbers: 500 × 71,867% = 359,335, shown as 360; income 80.140. Kept as a derived
check of the own-home part only. -/
example : naarBovenAfgerond (aftrekGeenOfGeringeEigenwoningschuld p2026 4000 3500) = 360 := by
  decide +kernel

/-- T22 [S29], [S15] (2026), art. 3.123a lid 4: forfait 1.500; interest for the first half of 2026
(2.400) paid in December 2025, for the second half (2.400) paid in January 2027, nothing paid in
2026. «Omdat de toegerekende rente over 2026 (€ 4.800) hoger is dan het eigenwoningforfait
(€ 1.500), krijgt u in dat geval geen aftrek vanwege geen of een kleine eigenwoningschuld.» With the
allocated costs the deduction is 0; with the costs paid in 2026 (0) it would have been 1.078,005. -/
example : aftrekGeenOfGeringeEigenwoningschuld p2026 1500 4800 = 0 := by decide +kernel
example : aftrekGeenOfGeringeEigenwoningschuld p2026 1500 0 = 1078.005 := by decide +kernel

/-! Derived (eigen-woning.md section 9 table, our arithmetic): the whole own-home result for one
owner of a main home with WOZ 400.000 or 1.500.000. -/
example : saldoEigenWoning p2026 400000 0 = 393.862 := by decide +kernel
example : saldoEigenWoning p2026 400000 1000 = 112.532 := by decide +kernel
example : saldoEigenWoning p2026 400000 1400 = 0 := by decide +kernel
example : saldoEigenWoning p2026 400000 9000 = -7600 := by decide +kernel
example : saldoEigenWoning p2026 1500000 0 = 2320.9725 := by decide +kernel

/-! ## Partners (art. 2.17, art. 3.123a lid 3) -/

/-- T25 [S20] question 44 (C-biljet 2025 toelichting; the split arithmetic does not depend on the
year): income 3.000, deductions 13.000, balance −10.000; with a 60% share: 1.800, 7.800, −6.000.
Exact. -/
example : belastbareInkomsten 3000 13000 = -10000 := by decide +kernel
example : toegerekendAanPartner (60 / 100) 3000 = 1800 ∧ toegerekendAanPartner (60 / 100) 13000 = 7800 ∧
    toegerekendAanPartner (60 / 100) (belastbareInkomsten 3000 13000) = -6000 := by
  decide +kernel

/-! Derived, no official figures: the Hillen deduction of pooled figures split 60/40 by the
belastbare inkomsten; and the 0/0 case (joint belastbare inkomsten 0) where this model splits half
and half (a model choice, art. 3.123a lid 3 is silent). -/
example : aftrekGeenOfGeringeEigenwoningschuldPartner p2026 1500 1200 180 120 = 129.3606 := by
  decide +kernel
example : aftrekGeenOfGeringeEigenwoningschuldPartner p2026 1500 1200 100 (-100) = 107.8005 := by
  decide +kernel

/-! ## Costs (art. 3.120) -/

/-- T23 [S15] par. 10.4.4 (Fiscale informatie 2026), art. 3.120 lid 3 a and lid 4: € 24.000 paid
in August 2026 for 15 August 2026 to 14 August 2028. «U betaalde over 24 maanden, waarvan 5
maanden in 2026. U mag in 2025 5/24 x € 24.000 = € 5.000 aftrekken.» («2025» is a typo for 2026.)
«In 2027 is dit € 9.500 en in 2028 € 9.500.» Exact with 24 months and 2 later years. -/
example : vooruitbetaaldeRenteInJaar 24000 true 5 24 = 5000 := by decide +kernel
example : vooruitbetaaldeRentePerLaterJaar 24000 (vooruitbetaaldeRenteInJaar 24000 true 5 24) 2 = 9500 := by
  decide +kernel
/-- T23, register E20: the statute counts part calendar months as whole months, and the period
touches 25 calendar months (August 2026 … August 2028). With 25 the figures are 4.800 and 9.600.
Diagnosis: interpretation point (statute text vs the example's 24 interest months), not proven
wrong; the model takes both month counts as inputs. -/
example : vooruitbetaaldeRenteInJaar 24000 true 5 25 = 4800 ∧
    vooruitbetaaldeRentePerLaterJaar 24000 (vooruitbetaaldeRenteInJaar 24000 true 5 25) 2 = 9600 := by
  decide +kernel

/-- Fiscale informatie 2026, par. 10.4.2: interest prepaid in 2026 for a period up to 1 July 2027
is deductible in full in 2026 (derived value; the page gives no amount). -/
example : vooruitbetaaldeRenteInJaar 2400 false 0 6 = 2400 := by decide +kernel

/-- T24 [S15]: «U betaalt € 3.000 rente […] De bank betaalt u […] € 2.000 negatieve rente. […] De
rente die u mag aftrekken over deze hypotheek is € 1.000.» And a net receipt need not be reported. -/
example : renteNaSaldering 3000 2000 = 1000 := by decide +kernel
example : renteNaSaldering 2000 3000 = 0 := by decide +kernel

/-- Fiscale informatie 2026, chapter 12 (bijleenregeling), Voorbeeld 1: «Stel: uw rente is
€ 10.000 en uw totale hypotheek of lening is € 200.000. Dan is de aftrekbare rente: € 10.000 x
(€ 180.000 / € 200.000) = € 9.000.» Exact. -/
example : renteEigenwoningschuld 10000 200000 180000 = 9000 := by decide +kernel

/-- Fiscale informatie 2026, par. 10.4 (closing commission), Voorbeeld 1: € 6.030 paid on 1 July
2012 for a 20-year loan; «In dit voorbeeld mocht u in 2012 het maximumbedrag van € 3.630
aftrekken.» The page does not state the debt; for any debt of at least 242.000 (where 1,5% reaches
3.630) the model gives 3.630.

Not reproduced: the page then spreads the rest as «€ 2.400 : 19 = € 127» per year (2.400 / 19 =
126,32, rounded up). Under the 2026 text the rest is prepaid cost (lid 5 a contrario), and with the
cost allocated evenly over the loan's 240 months (1 July 2012 to 30 June 2032) lid 3 a keeps the
6 months of 2012 in 2012 (2.400 × 6/240 = 60, on top of the 3.630), and lid 4 spreads the other
2.340 over 2013 … 2032, 20 calendar years with the part year counted whole: 117 a year (derived
checks below). Diagnosis: the page limits the example to loans taken out before 2013 («Sloot u de
lening af vóór 1 januari 2013 en betaalde u toen afsluitprovisie?»), so it may follow the older law
or Belastingdienst practice; the 2012 text of art. 3.120 was not checked. It does not follow from
the 2026 text. The 2027 version of the page [S54] keeps the same heading and figures but dates
the case «U betaalde op 1 juli 2014 € 6.030 afsluitprovisie», a loan under the current text, so
the 19-year split is not explained by older law there. -/
example (schuld : Euro) (h : 242000 ≤ schuld) :
    afsluitprovisieNietVooruitbetaald p2026 6030 schuld = 3630 := by
  unfold afsluitprovisieNietVooruitbetaald
  have hp : (3630 : ℚ) ≤ p2026.afsluitprovisiePct * schuld := by
    norm_num [p2026, pct]; linarith
  have hm : p2026.afsluitprovisieMax = 3630 := rfl
  rw [hm, min_eq_right hp]; norm_num
/-- Derived (our reading of the 2026 text, not the page's figure): the 2.400 above the maximum,
over 240 loan months of which 6 in 2012: 60 in 2012, then 117 in each of the 20 later years. -/
example : vooruitbetaaldeRenteInJaar 2400 true 6 240 = 60 ∧
    vooruitbetaaldeRentePerLaterJaar 2400 (vooruitbetaaldeRenteInJaar 2400 true 6 240) 20 = 117 := by
  decide +kernel
/-- Derived: with a debt of 200.000 the 1,5% limit (3.000) binds before the € 3.630. -/
example : afsluitprovisieNietVooruitbetaald p2026 6030 200000 = 3000 := by decide +kernel

/-! ## Eigenwoningschuld and eigenwoningreserve (art. 3.119a, 3.119aa, 3.119e lid 5) -/

/-- Fiscale informatie 2026, chapter 12, Voorbeeld 1: old home sold for 200.000 with 3.000 selling
costs, eigenwoningschuld 109.000, no earlier reserve: «de totale overwaarde is € 88.000» and
«uw eigenwoningreserve [is] gelijk aan de overwaarde uit de oude woning: € 88.000». New home
250.000 plus 18.000 costs: «min eigenwoningreserve (€ 88.000) is € 180.000». The loan taken (any
amount of at least 180.000; the page's «Stel» uses 200.000) then counts for 180.000, and the reserve
is used up. Exact. -/
example : vervreemdingssaldo 200000 3000 109000 = 88000 := by decide +kernel
example : eigenwoningreserveNaVervreemding 0 (vervreemdingssaldo 200000 3000 109000) = 88000 := by
  decide +kernel
example : schuldInVerbandMetEigenWoning 200000 268000 0 0 88000 0 = 180000 := by decide +kernel
example : eigenwoningreserveNaVerwerving 88000 268000 180000 = 0 := by decide +kernel

/-- Same chapter, Voorbeeld 2: net proceeds 250.000, eigenwoningschuld 225.000: «De overwaarde is
dan € 25.000»; with an earlier reserve of 40.000 «is uw nieuwe eigenwoningreserve € 65.000». New
home 350.000 in total: «een eigenwoningschuld mag hebben van maximaal € 285.000 (= € 350.000 -
€ 65.000)». Exact. -/
example : vervreemdingssaldo 250000 0 225000 = 25000 := by decide +kernel
example : eigenwoningreserveNaVervreemding 40000 25000 = 65000 := by decide +kernel
example : schuldInVerbandMetEigenWoning 350000 350000 0 0 65000 0 = 285000 := by decide +kernel
example : eigenwoningreserveNaVerwerving 65000 350000 285000 = 0 := by decide +kernel

/-- Derived: a negative reserve (Fiscale informatie 2026, chapter 12: «Een negatieve overwaarde kan
leiden tot een negatieve eigenwoningreserve.») is not raised by a purchase, because art. 3.119aa
lid 2 only lets the reserve fall («neemt af, doch niet verder dan tot nihil»). -/
example : eigenwoningreserveNaVerwerving (-5000) 268000 180000 = -5000 ∧
    eigenwoningreserveNaVerwerving 0 268000 180000 = 0 := by
  decide +kernel

/-- Same chapter, "Partnerregeling" (art. 3.119a lid 4): you sell for 200.000 with an
eigenwoningschuld of 160.000, «Uw eigenwoningreserve is dus € 40.000». Your partner buys for
220.000 including costs and borrows 220.000: «Daardoor is zijn maximale eigenwoningschuld
€ 180.000». Exact. -/
example : vervreemdingssaldo 200000 0 160000 = 40000 := by decide +kernel
example : eigenwoningschuldNaPartnerreserve (schuldInVerbandMetEigenWoning 220000 220000 0 0 0 0)
    40000 = 180000 := by
  decide +kernel

/-- MvT Kamerstuk 33 405 nr. 3, art. 3.119e lid 5 (numbered lid 6 in the bill): the curve allows
180.000 at the end of 2018 but the debt is 183.000; on a sale for 205.000 the reserve would be
«€ 205 000 minus € 183 000 = € 22 000», but because only 180.000 counts as eigenwoningschuld at
that test moment, «heeft A een eigenwoningreserve van € 205 000 minus € 180 000 = € 25 000».
Exact. (The MvT states the curve value 180.000 without a rate, so it is an input here.) -/
example : vervreemdingssaldo 205000 0 183000 = 22000 := by decide +kernel
example : eigenwoningschuldOpToetsmomentBTotD 183000 180000 = 180000 := by decide +kernel
example : vervreemdingssaldo 205000 0 (eigenwoningschuldOpToetsmomentBTotD 183000 180000) = 25000 := by
  decide +kernel

/-! ## The repayment test (art. 3.119c) -/

/-- MvT Kamerstuk 33 405 nr. 3: «A koopt op 1 februari 2013 een woning […] Op 31 december van dat
jaar geldt dat elf maanden van de looptijd verstreken zijn»; and a debt entered into on 18 September
starts its schedule «per 1 oktober van dat jaar» (so 3 months by 31 December). -/
example : verstrekenGeheleKalendermaanden 2013 2 1 2013 12 true = 11 := by decide +kernel
example : verstrekenGeheleKalendermaanden 2013 9 18 2013 12 true = 3 := by decide +kernel

/-- Decree of 24 January 2025, BWBR0050717 (excessive interest on a family loan): € 320.000
entered into on 1 March 2020, 360 months, contractual rate 9% a year, market rate 4,5%; on
30 November 2022 «is de omvang van de lening € 313.483, terwijl deze op basis van een rente van 4,5%
€ 305.227 zou zijn». x = 33 (March 2020 … November 2022). Exact values 305.226,41… and
313.482,87…; the decree rounds up. -/
example : verstrekenGeheleKalendermaanden 2020 3 1 2022 11 true = 33 := by decide +kernel
example : naarBovenAfgerond
    (maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) maximaleLooptijd 33) = 305227 := by
  decide +kernel
example : naarBovenAfgerond
    (maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 9)) maximaleLooptijd 33) = 313483 := by
  decide +kernel
example : 305226.41 < maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 33 ∧
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 33 < 305226.42 := by
  decide +kernel
example : 313482.87 < maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 9)) 360 33 ∧
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 9)) 360 33 < 313482.88 := by
  decide +kernel

/-- The same decree: «Het bedrag aan rente in 2020 is € 23.940 op basis van een rentepercentage van
9%, terwijl de rente € 11.929 is op basis van een rentepercentage van 4,5%.» Reproduced as the
interest over the ten months March … December 2020 of a 360-month annuity whose balance follows the
curve (exact 11.928,17… and 23.939,81…, rounded up). This is independent evidence for
`maandelijkseRentevoet` = annual rate / 12. -/
example : verstrekenGeheleKalendermaanden 2020 3 1 2020 12 true = 10 := by decide +kernel
example : naarBovenAfgerond (∑ k ∈ Finset.range 10, maandelijkseRentevoet (pct 4.5) *
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 k) = 11929 := by
  decide +kernel
example : naarBovenAfgerond (∑ k ∈ Finset.range 10, maandelijkseRentevoet (pct 9) *
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 9)) 360 k) = 23940 := by
  decide +kernel

/-- A finding on the decree example: the decree treats the loan «voor een bedrag van € 305.227» as
eigenwoningschuld, but the exact curve value is 305.226,41…, so a debt of 305.227 is 0,59 above it
and fails the test of art. 3.119c lid 1 at that moment (a rate change is a test moment, lid 7 c; by
art. 3.119e lid 5 the 0,59 would leave the eigenwoningschuld). 305.226 passes. Diagnosis: the
decree rounds up; the statute has no rounding. -/
example : ¬ voldoetAanAflossingseis 305227 320000 (maandelijkseRentevoet (pct 4.5)) 360 33 := by
  decide +kernel
example : voldoetAanAflossingseis 305226 320000 (maandelijkseRentevoet (pct 4.5)) 360 33 := by
  decide +kernel

/-- Belastingdienst "Ik heb een hypotheek of lening" (eigenwoningschuld page): «U koopt in maart een
eigen woning voor € 250.000 […] looptijd van 360 maanden […] Uw eigenwoningschuld op 31 december is
(€ 250.000 - € 3.285 =) € 246.715.» and «Uw eigenwoningschuld op 31 december van dat jaar is
€ 242.178». WEAK TEST: the page gives neither the rate nor the day in March. The rate 4% a year was
fitted by the note writer (one rate fits both years); the loan is taken as entered into after
1 March (x = 9, then 21). With those inputs the exact values 246.714,59… and 242.178,15… round to
nearest to the published figures. Both inputs are fitted to the outputs, so this shows the model
can match the page, not that it is right: the page's «Over de periode maart tot en met december»
reads like 10 repayment months, and with x = 10 and 22 no annual rate on a 0,01% grid from 1% to
9,99% fits both figures within a euro (checked with exact fractions). -/
example : verstrekenGeheleKalendermaanden 2026 3 15 2026 12 true = 9 ∧
    verstrekenGeheleKalendermaanden 2026 3 15 2027 12 true = 21 := by
  decide +kernel
example : rekenkundigAfgerond
    (maximaleEigenwoningschuld 250000 (maandelijkseRentevoet (pct 4)) 360 9) = 246715 := by
  decide +kernel
example : rekenkundigAfgerond
    (maximaleEigenwoningschuld 250000 (maandelijkseRentevoet (pct 4)) 360 21) = 242178 := by
  decide +kernel

/-! Derived checks on the formula (eigen-woning.md section 6.2, our arithmetic). -/

/-- Derived: a rate change that resets the curve while the debt is exactly on it changes nothing
(art. 3.119c lid 2 with B0 = the debt, n = the remaining months). -/
example : maximaleEigenwoningschuld
      (maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 33)
      (maandelijkseRentevoet (pct 4.5)) (360 - 33) 12 =
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 45 := by
  decide +kernel

/-- Derived: at the end of the term nothing may be left, and at the start nothing need be repaid. -/
example : maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 360 = 0 ∧
    maximaleEigenwoningschuld 320000 (maandelijkseRentevoet (pct 4.5)) 360 0 = 320000 := by
  decide +kernel

/-- Derived: a linear loan passes at a positive rate (200.000 at 4,5%, after 120 months: linear
133.333,33 is below the curve), and fails at a negative rate (−0,5% a year: the curve is
129.972,92…, below the linear balance). -/
example : voldoetAanAflossingseis (200000 * (1 - 120 / 360)) 200000 (maandelijkseRentevoet (pct 4.5)) 360
    120 := by
  decide +kernel
example : ¬ voldoetAanAflossingseis (200000 * (1 - 120 / 360)) 200000
    (maandelijkseRentevoet (pct (-0.5))) 360 120 := by
  decide +kernel
example : 129972.92 < maximaleEigenwoningschuld 200000 (maandelijkseRentevoet (pct (-0.5))) 360 120 ∧
    maximaleEigenwoningschuld 200000 (maandelijkseRentevoet (pct (-0.5))) 360 120 < 129972.93 := by
  decide +kernel

/-- The zero-rate trap (model choice, see `maximaleEigenwoningschuld`): Lean's `a / 0 = 0` makes
the printed formula give B0 at a zero rate and the rewritten form give 0. The model's value is the
linear schedule: 320.000 × (1 − 33/360). -/
example : (320000 : ℚ) * (1 - ((1 + 0) ^ 33 - 1) / ((1 + 0) ^ 360 - 1)) = 320000 := by
  decide +kernel
example : (320000 : ℚ) * ((1 + 0) ^ 360 - (1 + 0) ^ 33) / ((1 + 0) ^ 360 - 1) = 0 := by
  decide +kernel
example : maximaleEigenwoningschuld 320000 0 360 33 = 320000 * (1 - 33 / 360) := by decide +kernel

end NlTax.EigenWoning.Tests
