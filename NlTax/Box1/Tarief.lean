import NlTax.Basic

/-!
# Box 1: the tariff and the national-insurance premiums

Wet IB 2001 art. 2.10 and 2.10a (the tax on the belastbaar inkomen uit werk en woning, with the
correction for grondslagverminderende posten in lid 2 and 3), and the premie voor de
volksverzekeringen of the Wfsv (art. 8, 10 and 11) with the Regeling Wfsv (art. 2.4 to 2.7).
Parameter sets: 2026 (model year) and 2025 (all figures are law). For 2027 only the premium
percentages are law (`premies2027`); the 2027 tables are adopted but not yet in the Staatsblad,
so they are not here.

What the model does
* Each table is encoded as printed, kolom III included. Kolom III holds whole euros that lie
  below the exact tax at each boundary, so the tax drops a little at 38.883 and 78.426 (and at
  41.123 under art. 2.10a). A sum of brackets is not the statute.
* Every amount is exact. The only rounding is the one the law orders: Regeling Wfsv art. 2.6
  rounds the blended premium percentage of the year in which the AOW age is reached down to
  hundredths of a percent.
* Belastingdienst practice (whole euros in the taxpayer's favour) sits in separate helpers marked
  as practice (`heleEuroNaarBeneden`, `heleEuroNaarBoven`, `…Afgerond`). They are used only in
  tests that reproduce rounded official figures.

Modelling choices (each also stated in the docstring where it applies)
1. A belastbaar inkomen of nil or less gives nil tax under the table; the table is silent.
2. The premie-inkomen is floored at nil; the Wfsv has no floor.
3. A negative art. 3.120 own-home amount counts as nil in the art. 2.10 lid 3 sum.
4. Art. 2.10 lid 2 uses the signed belastbaar inkomen, as its text says.
5. Facts about age are inputs: born before 1 January 1946 (`Bool`) and the position towards the
   AOW age in the year (`AowPositie`).
6. Part-year insurance (Regeling Wfsv art. 2.4 and 2.5): all bounds are read as caps on the same
   premie-inkomen; the insured days are an input counted per art. 2.7; the prorated cap is not
   rounded; combined with reaching the AOW age the blend stays over the whole year.

Left out
* The exceptions to premie-inkomen of Regeling Wfsv art. 2.3 and the Besluit uitbreiding en
  beperking kring verzekerden volksverzekeringen 1999; gemoedsbezwaarden (Wfsv art. 64).
* A premium percentage that changes during the year (Wfsv art. 11 lid 4): none found for 2025
  or 2026.
* Withholding (Wfsv art. 8 lid 2): a prepayment, not the liability.
* Te conserveren inkomen (art. 2.8, 2.9), non-residents' income (afdeling 7.2; the table is the
  same), double-tax relief, credits (hoofdstuk 8, another module).
-/

namespace NlTax.Box1

/-! ## Art. 2.10 and 2.10a Wet IB 2001: the tables -/

/-- One tariff table of art. 2.10 lid 1 or art. 2.10a lid 1, with the percentage of lid 2.

«Bij een belastbaar inkomen uit werk en woning van meer dan | maar niet meer dan | bedraagt de
belasting het in kolom III vermelde bedrag, vermeerderd met het bedrag dat wordt berekend door het
in kolom IV vermelde percentage te nemen van het gedeelte van het belastbare inkomen uit werk en
woning dat het in kolom I vermelde bedrag te boven gaat»

The printed table has three rows. Kolom II of a row equals kolom I of the next row, so two
boundaries hold all of kolom I and II. Kolom III of the first row is «–» (nil) and has no field.
Percentages are fractions (`pct 37.56` is 37,56%). -/
@[artikel "Wet IB 2001" "2.10 lid 1-2; 2.10a lid 1-2"]
structure Tariefparameters where
  /-- Kolom II of the first row, which is also kolom I of the second row (2026: 38.883). -/
  grensEersteSchijf : Euro
  /-- Kolom II of the second row, which is also kolom I of the third row: «het in de eerste kolom
  van de in het eerste lid opgenomen tabel laatstvermelde bedrag» of lid 2 (2026: 78.426). -/
  grensTweedeSchijf : Euro
  /-- Kolom III of the second row, as printed (2026: 3.149). -/
  bedragTweedeSchijf : Euro
  /-- Kolom III of the third row, as printed (2026: 18.001). -/
  bedragDerdeSchijf : Euro
  /-- Kolom IV of the first row (2026: 8,10%). Art. 8.1 lid 1 a calls it «belastingtarief eerste
  schijf». -/
  percentageEersteSchijf : ℚ
  /-- Kolom IV of the second row (2026: 37,56%). -/
  percentageTweedeSchijf : ℚ
  /-- Kolom IV of the third row (2026: 49,50%). -/
  percentageDerdeSchijf : ℚ
  /-- The percentage of lid 2 (2026: 11,94%). Art. 10.2a sets it each year to the third minus
  the second percentage of kolom IV of art. 2.10. -/
  percentageTariefsaanpassing : ℚ

attribute [artikel "Wet IB 2001" "2.10 lid 1 kolom I-II; 2.10a lid 1 kolom I-II"]
  Tariefparameters.grensEersteSchijf Tariefparameters.grensTweedeSchijf
attribute [artikel "Wet IB 2001" "2.10 lid 1 kolom III; 2.10a lid 1 kolom III"]
  Tariefparameters.bedragTweedeSchijf Tariefparameters.bedragDerdeSchijf
attribute [artikel "Wet IB 2001" "2.10 lid 1 kolom IV; 2.10a lid 1 kolom IV"]
  Tariefparameters.percentageEersteSchijf Tariefparameters.percentageTweedeSchijf
  Tariefparameters.percentageDerdeSchijf
attribute [artikel "Wet IB 2001" "2.10 lid 2; 2.10a lid 2; 10.2a"]
  Tariefparameters.percentageTariefsaanpassing

/-- The table of art. 2.10 lid 1 and the percentage of lid 2, in force on 1 January 2026
(Bijstellingsregeling, Stcrt. 2025, 40487).

«- | € 38.883 | – | 8,10%»
«€ 38.883 | € 78.426 | € 3.149 | 37,56%»
«€ 78.426 | – | € 18.001 | 49,50%»
Lid 2: «vermeerderd met 11,94% van het bedrag waarmee [...]» -/
@[artikel "Wet IB 2001" "2.10 lid 1-2 (2026)"]
def tarief2026 : Tariefparameters where
  grensEersteSchijf := 38883
  grensTweedeSchijf := 78426
  bedragTweedeSchijf := 3149
  bedragDerdeSchijf := 18001
  percentageEersteSchijf := pct 8.10
  percentageTweedeSchijf := pct 37.56
  percentageDerdeSchijf := pct 49.50
  percentageTariefsaanpassing := pct 11.94

/-- The table of art. 2.10a lid 1 (born before 1 January 1946) and the percentage of lid 2, in
force on 1 January 2026.

«In afwijking van artikel 2.10 wordt voor de belastingplichtige die geboren is vóór 1 januari 1946
de belasting op het belastbare inkomen uit werk en woning (afdeling 3.1 respectievelijk afdeling
7.2) bepaald aan de hand van de volgende tabel.»
«- | € 41.123 | – | 8,10%»
«€ 41.123 | € 78.426 | € 3.330 | 37,56%»
«€ 78.426 | – | € 17.341 | 49,50%» -/
@[artikel "Wet IB 2001" "2.10a lid 1-2 (2026)"]
def tarief2026Voor1946 : Tariefparameters where
  grensEersteSchijf := 41123
  grensTweedeSchijf := 78426
  bedragTweedeSchijf := 3330
  bedragDerdeSchijf := 17341
  percentageEersteSchijf := pct 8.10
  percentageTweedeSchijf := pct 37.56
  percentageDerdeSchijf := pct 49.50
  percentageTariefsaanpassing := pct 11.94

/-- The table of art. 2.10 lid 1 and the percentage of lid 2, in force on 1 January 2025
(Stcrt. 2024, 38492).

«– | € 38.441 | – | 8,17%»
«€ 38.441 | € 76.817 | € 3.140 | 37,48%»
«€ 76.817 | – | € 17.523 | 49,50%»
Lid 2: «vermeerderd met 12,02% van het bedrag waarmee [...]» -/
@[artikel "Wet IB 2001" "2.10 lid 1-2 (2025)"]
def tarief2025 : Tariefparameters where
  grensEersteSchijf := 38441
  grensTweedeSchijf := 76817
  bedragTweedeSchijf := 3140
  bedragDerdeSchijf := 17523
  percentageEersteSchijf := pct 8.17
  percentageTweedeSchijf := pct 37.48
  percentageDerdeSchijf := pct 49.50
  percentageTariefsaanpassing := pct 12.02

/-- The table of art. 2.10a lid 1 (born before 1 January 1946) and the percentage of lid 2, in
force on 1 January 2025.

«– | € 40.502 | – | 8,17%»
«€ 40.502 | € 76.817 | € 3.309 | 37,48%»
«€ 76.817 | – | € 16.919 | 49,50%» -/
@[artikel "Wet IB 2001" "2.10a lid 1-2 (2025)"]
def tarief2025Voor1946 : Tariefparameters where
  grensEersteSchijf := 40502
  grensTweedeSchijf := 76817
  bedragTweedeSchijf := 3309
  bedragDerdeSchijf := 16919
  percentageEersteSchijf := pct 8.17
  percentageTweedeSchijf := pct 37.48
  percentageDerdeSchijf := pct 49.50
  percentageTariefsaanpassing := pct 12.02

/-- The tax on the belastbaar inkomen uit werk en woning `x` under the table, art. 2.10 lid 1
(or 2.10a lid 1 when `p` is that table).

«De belasting op het belastbare inkomen uit werk en woning (afdeling 3.1 respectievelijk afdeling
7.2) wordt bepaald aan de hand van de volgende tabel.»
«Bij een belastbaar inkomen uit werk en woning van meer dan | maar niet meer dan | bedraagt de
belasting het in kolom III vermelde bedrag, vermeerderd met het bedrag dat wordt berekend door het
in kolom IV vermelde percentage te nemen van het gedeelte van het belastbare inkomen uit werk en
woning dat het in kolom I vermelde bedrag te boven gaat»

Each row is kolom III plus kolom IV of the part above kolom I. The upper bounds are inclusive
(«maar niet meer dan»), so `grensEersteSchijf` itself falls in the first row. Kolom III is the
printed amount, not the exact tax at the boundary.
Model choice: for `x ≤ 0` the tax is nil. The first row has no amount in kolom I and the law
does not say what a negative income gives; a negative amount is a loss (art. 3.148) that is set
off in other years (art. 3.150), not a negative tax. -/
@[artikel "Wet IB 2001" "2.10 lid 1; 2.10a lid 1",
  modelkeuze "belastbaar inkomen van nihil of minder geeft nihil belasting; de tabel zwijgt"]
def belastingWerkEnWoning (p : Tariefparameters) (x : Euro) : Euro :=
  if x ≤ 0 then 0
  else if x ≤ p.grensEersteSchijf then p.percentageEersteSchijf * x
  else if x ≤ p.grensTweedeSchijf then
    p.bedragTweedeSchijf + p.percentageTweedeSchijf * (x - p.grensEersteSchijf)
  else p.bedragDerdeSchijf + p.percentageDerdeSchijf * (x - p.grensTweedeSchijf)

/-! ## Art. 2.10 lid 2 and 3: correction for grondslagverminderende posten -/

/-- The amounts that art. 2.10 lid 3 (and 2.10a lid 3) lists, as deducted in box 1.

«De grondslagverminderende posten, bedoeld in het tweede lid, zijn:
a. de ondernemersaftrek, bedoeld in artikel 3.74;
b. de MKB-winstvrijstelling, bedoeld in artikel 3.79a, mits het gezamenlijke bedrag van de met de
ondernemersaftrek verminderde winst, bedoeld in artikel 3.79a, positief is;
c. de terbeschikkingstellingsvrijstelling, bedoeld in artikel 3.99b, mits het gezamenlijke bedrag
van het resultaat uit werkzaamheden, bedoeld in artikel 3.99b, tweede lid, positief is;
d. de aftrekbare kosten met betrekking tot een eigen woning, bedoeld in artikel 3.120;
e. de persoonsgebonden aftrek, bedoeld in artikel 6.1.»

Not on the list, so no correction: uitgaven voor inkomensvoorzieningen (lijfrente), the
aftrek wegens geen of geringe eigenwoningschuld (art. 3.123a), te verrekenen verliezen. -/
@[artikel "Wet IB 2001" "2.10 lid 3; 2.10a lid 3"]
structure GrondslagverminderendePosten where
  /-- Onderdeel a: the ondernemersaftrek (art. 3.74). Non-negative by its own rules. -/
  ondernemersaftrek : Euro
  /-- Onderdeel b: the MKB-winstvrijstelling (art. 3.79a). -/
  mkbWinstvrijstelling : Euro
  /-- The condition of onderdeel b: «het gezamenlijke bedrag van de met de ondernemersaftrek
  verminderde winst». -/
  winstNaOndernemersaftrek : Euro
  /-- Onderdeel c: the terbeschikkingstellingsvrijstelling (art. 3.99b). -/
  terbeschikkingstellingsvrijstelling : Euro
  /-- The condition of onderdeel c: «het gezamenlijke bedrag van het resultaat uit
  werkzaamheden, bedoeld in artikel 3.99b, tweede lid». -/
  resultaatUitWerkzaamheden : Euro
  /-- Onderdeel d: the aftrekbare kosten of art. 3.120, gross (not net of the
  eigenwoningforfait). Can be negative, for example when refunded interest exceeds interest paid. -/
  aftrekbareKostenEigenWoning : Euro
  /-- Onderdeel e: the persoonsgebonden aftrek deducted from box 1 income (art. 6.2 lid 1
  limits it), including earlier years' remainder. Non-negative. -/
  persoonsgebondenAftrek : Euro

attribute [artikel "Wet IB 2001" "2.10 lid 3 a"] GrondslagverminderendePosten.ondernemersaftrek
attribute [artikel "Wet IB 2001" "2.10 lid 3 b"]
  GrondslagverminderendePosten.mkbWinstvrijstelling
  GrondslagverminderendePosten.winstNaOndernemersaftrek
attribute [artikel "Wet IB 2001" "2.10 lid 3 c"]
  GrondslagverminderendePosten.terbeschikkingstellingsvrijstelling
  GrondslagverminderendePosten.resultaatUitWerkzaamheden
attribute [artikel "Wet IB 2001" "2.10 lid 3 d"]
  GrondslagverminderendePosten.aftrekbareKostenEigenWoning
attribute [artikel "Wet IB 2001" "2.10 lid 3 e"]
  GrondslagverminderendePosten.persoonsgebondenAftrek

/-- The sum of the grondslagverminderende posten that were deducted («de in aftrek gebrachte
bedragen ter zake van grondslagverminderende posten als bedoeld in het derde lid»).

Onderdeel b and c count only when their condition («mits ... positief is») holds.
Model choice: a negative own-home amount (onderdeel d) counts as nil. Lid 3 d has no
«mits [...] positief is» condition, but a negative amount is not «in aftrek gebracht»; the
Belastingdienst's 2025 worksheet (W5) also enters 0 when it is negative. With non-negative a, b,
c and e the sum is non-negative. -/
@[artikel "Wet IB 2001" "2.10 lid 2-3; 2.10a lid 2-3",
  modelkeuze "negatieve aftrekbare kosten eigen woning tellen als nihil; lid 3 d zwijgt"]
def somGrondslagverminderendePosten (q : GrondslagverminderendePosten) : Euro :=
  q.ondernemersaftrek
    + (if 0 < q.winstNaOndernemersaftrek then q.mkbWinstvrijstelling else 0)
    + (if 0 < q.resultaatUitWerkzaamheden then q.terbeschikkingstellingsvrijstelling else 0)
    + max 0 q.aftrekbareKostenEigenWoning
    + q.persoonsgebondenAftrek

/-- The correction of art. 2.10 lid 2 (and 2.10a lid 2), for belastbaar inkomen `x` and the sum
`g` of the grondslagverminderende posten deducted (`somGrondslagverminderendePosten`).

«Indien bij het bepalen van het belastbare inkomen uit werk en woning een of meer bedragen ter
zake van grondslagverminderende posten als bedoeld in het derde lid in aftrek zijn gebracht,
bedraagt de belasting op het belastbare inkomen uit werk en woning het op basis van het eerste lid
bepaalde bedrag vermeerderd met 11,94% van het bedrag waarmee de som van het belastbare inkomen
uit werk en woning en de in aftrek gebrachte bedragen ter zake van grondslagverminderende posten
als bedoeld in het derde lid, het in de eerste kolom van de in het eerste lid opgenomen tabel
laatstvermelde bedrag te boven gaat, doch ten hoogste met 11,94% van de in aftrek gebrachte
bedragen ter zake van grondslagverminderende posten als bedoeld in het derde lid.»

The code takes the smaller of the percentage of the excess of `x + g` over the start of the top
row, and the percentage of `g`. With `g = 0` (nothing deducted) it gives nil.
Model choice: `x` is signed, as the text adds «het belastbare inkomen» itself; for a negative `x`
the correction is smaller than with `x` set to nil. The caller supplies `g ≥ 0`. -/
@[artikel "Wet IB 2001" "2.10 lid 2; 2.10a lid 2",
  modelkeuze "negatief belastbaar inkomen telt met zijn teken mee in de som van lid 2"]
def tariefsaanpassing (p : Tariefparameters) (x g : Euro) : Euro :=
  min (p.percentageTariefsaanpassing * voorZoverMeerDan (x + g) p.grensTweedeSchijf)
    (p.percentageTariefsaanpassing * g)

/-- The tax on the belastbaar inkomen uit werk en woning: the table of lid 1 plus the correction
of lid 2.

«bedraagt de belasting op het belastbare inkomen uit werk en woning het op basis van het eerste lid
bepaalde bedrag vermeerderd met [...]»

`x` is the belastbaar inkomen uit werk en woning, `g` the sum of the grondslagverminderende
posten deducted. -/
@[artikel "Wet IB 2001" "2.10 lid 1-2; 2.10a lid 1-2"]
def belastingBox1 (p : Tariefparameters) (x g : Euro) : Euro :=
  belastingWerkEnWoning p x + tariefsaanpassing p x g

/-! ## Wfsv: premie voor de volksverzekeringen -/

/-- The three premium percentages of Wfsv art. 11, as fractions. Art. 10 lid 1 takes their sum.

«Het premiepercentage voor de algemene ouderdomsverzekering wordt bij regeling van Onze Minister
vastgesteld. Het bedraagt ten hoogste 18,25.»
«Het premiepercentage voor de nabestaandenverzekering wordt bij regeling van Onze Minister
vastgesteld.»
«Het premiepercentage voor de verzekering langdurige zorg wordt vastgesteld bij regeling van Onze
Minister van Volksgezondheid, Welzijn en Sport in overeenstemming met Onze Minister.» -/
@[artikel "Wfsv" "11 lid 1-3"]
structure Premieparameters where
  /-- Algemene ouderdomsverzekering (AOW), art. 11 lid 1. -/
  aow : ℚ
  /-- Nabestaandenverzekering (Anw), art. 11 lid 2. -/
  anw : ℚ
  /-- Verzekering langdurige zorg (Wlz), art. 11 lid 3. -/
  wlz : ℚ

attribute [artikel "Wfsv" "11 lid 1"] Premieparameters.aow
attribute [artikel "Wfsv" "11 lid 2"] Premieparameters.anw
attribute [artikel "Wfsv" "11 lid 3"] Premieparameters.wlz

/-- Premium percentages for 2026.

Stcrt. 2025, 42324, art. I: «Het premiepercentage voor de algemene ouderdomsverzekering, bedoeld
in artikel 11, eerste lid, van de Wet financiering sociale verzekeringen, is voor het jaar 2026
17,90%.»
Art. II: «Het premiepercentage voor de nabestaandenverzekering, bedoeld in artikel 11, tweede lid,
van de Wet financiering sociale verzekeringen, is voor het jaar 2026 0,10%.»
Regeling vaststelling premiepercentage Wlz (Stcrt. 2018, 70642), art. 1: «Het premiepercentage,
bedoeld in artikel 11, derde lid, van de Wet financiering sociale verzekeringen, wordt met ingang
van 1 januari 2019 vastgesteld op 9,65%.» That regulation has no end date. -/
@[artikel "Wfsv" "11 lid 1-3 (Stcrt. 2025, 42324 art. I-II; Stcrt. 2018, 70642 art. 1)"]
def premies2026 : Premieparameters where
  aow := pct 17.90
  anw := pct 0.10
  wlz := pct 9.65

/-- Premium percentages for 2025.

Stcrt. 2024, 38722, art. I: «Het premiepercentage voor de algemene ouderdomsverzekering, bedoeld
in artikel 11, eerste lid, van de Wet financiering sociale verzekeringen, is voor het jaar 2025
17,90%.» Art. II: «[...] is voor het jaar 2025 0,10%.» Wlz 9,65% as in `premies2026`. -/
@[artikel "Wfsv" "11 lid 1-3 (Stcrt. 2024, 38722 art. I-II; Stcrt. 2018, 70642 art. 1)"]
def premies2025 : Premieparameters where
  aow := pct 17.90
  anw := pct 0.10
  wlz := pct 9.65

/-- Premium percentages for 2027. These are law: the regulation of 23 November 2026 is published
(Stcrt. 2026, 42053). The 2027 tax tables are not (Belastingplan 2027 was adopted on
15 December 2026 but no Staatsblad publication was found on 19 December 2026), so there is no
`tarief2027` here.

Stcrt. 2026, 42053, art. I, onderdeel A: «1. Het premiepercentage voor de algemene
ouderdomsverzekering, bedoeld in artikel 11, eerste lid, van de Wet financiering sociale
verzekeringen, is voor het jaar 2027 17,90%.» «2. Het premiepercentage voor de
nabestaandenverzekering, bedoeld in artikel 11, tweede lid, van de Wet financiering sociale
verzekeringen, is voor het jaar 2027 0,10%.» Wlz 9,65% as in `premies2026`. -/
@[artikel "Wfsv" "11 lid 1-3 (Stcrt. 2026, 42053 art. I A; Stcrt. 2018, 70642 art. 1)"]
def premies2027 : Premieparameters where
  aow := pct 17.90
  anw := pct 0.10
  wlz := pct 9.65

/-- The parameters of one year for box 1: both tables and the premium percentages. -/
@[modelkeuze "bundel van de box 1-parameters van één jaar"]
structure Jaarparameters where
  /-- The table of art. 2.10. -/
  tarief : Tariefparameters
  /-- The table of art. 2.10a (born before 1 January 1946). -/
  tariefVoor1946 : Tariefparameters
  /-- The premium percentages of Wfsv art. 11. -/
  premies : Premieparameters

attribute [artikel "Wet IB 2001" "2.10"] Jaarparameters.tarief
attribute [artikel "Wet IB 2001" "2.10a"] Jaarparameters.tariefVoor1946
attribute [artikel "Wfsv" "11"] Jaarparameters.premies

/-- Box 1 parameters for 2026, all in force on 1 January 2026. -/
@[modelkeuze "bundel van de box 1-parameters van 2026"]
def jaar2026 : Jaarparameters where
  tarief := tarief2026
  tariefVoor1946 := tarief2026Voor1946
  premies := premies2026

/-- Box 1 parameters for 2025, all in force on 1 January 2025. -/
@[modelkeuze "bundel van de box 1-parameters van 2025"]
def jaar2025 : Jaarparameters where
  tarief := tarief2025
  tariefVoor1946 := tarief2025Voor1946
  premies := premies2025

/-- The table that applies: art. 2.10a for a taxpayer born before 1 January 1946, else art. 2.10.

«In afwijking van artikel 2.10 wordt voor de belastingplichtige die geboren is vóór 1 januari 1946
de belasting op het belastbare inkomen uit werk en woning (afdeling 3.1 respectievelijk afdeling
7.2) bepaald aan de hand van de volgende tabel.» -/
@[artikel "Wet IB 2001" "2.10a lid 1"]
def tabel (j : Jaarparameters) (geborenVoor1946 : Bool) : Tariefparameters :=
  if geborenVoor1946 then j.tariefVoor1946 else j.tarief

/-- The maximum premie-inkomen: the end of the first row of the table of art. 2.10, or of
art. 2.10a for someone born before 1 January 1946.

«Het premie-inkomen wordt tot geen hoger bedrag in aanmerking genomen dan het als eerste vermelde
bedrag in kolom II van de tarieftabel in artikel 2.10, eerste lid, van de Wet inkomstenbelasting
2001. In afwijking van de eerste volzin wordt het premie-inkomen van een premieplichtige die is
geboren vóór 1 januari 1946 tot geen hoger bedrag in aanmerking genomen dan het als eerste vermelde
bedrag in kolom II van de tarieftabel in artikel 2.10a, eerste lid, van de Wet inkomstenbelasting
2001.» -/
@[artikel "Wfsv" "8 lid 3"]
def maximumPremieInkomen (j : Jaarparameters) (geborenVoor1946 : Bool) : Euro :=
  if geborenVoor1946 then j.tariefVoor1946.grensEersteSchijf else j.tarief.grensEersteSchijf

/-- The premie-inkomen taken into account, for a belastbaar inkomen uit werk en woning `x`.

Art. 8 lid 1: «Voor de heffing van de premie voor de volksverzekeringen bij wege van aanslag
wordt onder premie-inkomen verstaan het belastbare inkomen uit werk en woning, bepaald volgens de
regels van hoofdstuk 3 van de Wet inkomstenbelasting 2001.»
Lid 3 caps it (see `maximumPremieInkomen`).

Model choice: the premie-inkomen is floored at nil. The Wfsv has no floor, and a negative
premium makes no sense. The split of shared items between partners (lid 1, second and third
sentence) is already inside `x`. -/
@[artikel "Wfsv" "8 lid 1, 3",
  modelkeuze "premie-inkomen is minimaal nihil; de Wfsv heeft geen ondergrens"]
def premieInkomen (j : Jaarparameters) (geborenVoor1946 : Bool) (x : Euro) : Euro :=
  min (max 0 x) (maximumPremieInkomen j geborenVoor1946)

/-- Where the insured person stands towards the AOW age (pensioengerechtigde leeftijd, AOW
art. 7a lid 1) in the tax year.

* `onder`: reaches it after the year, so the AOW premium is due all year.
* `bereiktInMaand m`: reaches it in calendar month `m + 1` of the year (`m = 0` is January,
  `m = 11` December), so the AOW premium is due for `m` whole months.
* `erboven`: reached it before the year.

The AOW age itself (67 in 2026 and 2027, Stcrt. 2020, 65110 and Stcrt. 2021, 46409) and the
birth date that leads to it are outside the model; the caller supplies the position. -/
@[modelkeuze "AOW-positie in het jaar als invoer, niet afgeleid van de geboortedatum"]
inductive AowPositie where
  /-- Reaches the AOW age after the year. -/
  | onder
  /-- Reaches the AOW age in calendar month `m + 1` (`0` = January). -/
  | bereiktInMaand (m : Fin 12)
  /-- Reached the AOW age before the year. -/
  | erboven

/-- The age facts that are consistent: someone born before 1 January 1946 reached the AOW age
(65 then) in 2010 or earlier, so is past it in every year this model covers. The combination of
art. 2.10a with an AOW premium cannot occur. Theorems about real people can assume this. -/
@[modelkeuze "geboren vóór 1946 impliceert AOW-leeftijd al bereikt"]
def leeftijdsgegevensGeldig (geborenVoor1946 : Bool) (a : AowPositie) : Prop :=
  geborenVoor1946 = true → a = AowPositie.erboven

/-- Rounding of the heffingspercentage: down to hundredths of a percent. Percentages are
fractions here, so a hundredth of a percent is `1/10000`.

«Het heffingspercentage wordt afgerond op honderdsten naar beneden.» -/
@[artikel "Regeling Wfsv" "2.6 tweede volzin"]
def afgerondOpHonderdstenNaarBeneden (r : ℚ) : ℚ :=
  (⌊r * 10000⌋ : ℚ) / 10000

/-- The premium percentage for the year (a fraction): the sum of the three art. 11 percentages,
without the AOW part once the AOW age is reached, blended over the year in the year it is reached.

Wfsv art. 10 lid 1: «De premie voor de volksverzekeringen wordt vastgesteld op de som van de
percentages bedoeld in artikel 11 van het premie-inkomen.»
Lid 2: «Tot de premie, bedoeld in het eerste lid, behoort met ingang van de eerste dag van de
maand waarin de verzekerde de pensioengerechtigde leeftijd, bedoeld in artikel 7a, eerste lid, van
de Algemene Ouderdomswet, zal bereiken niet de premie voor de algemene ouderdomsverzekering.»
Regeling Wfsv art. 2.6: «Ingeval zich ten aanzien van een verzekerde die in de premieheffing bij
wege van aanslag wordt betrokken in het kalenderjaar tijdvakken voordoen waarin anders dan
ingevolge artikel 11, vierde lid, van de Wfsv verschillende premiepercentages gelden, wordt van hem
de premie geheven naar een percentage (heffingspercentage) dat is samengesteld uit tijdsevenredige
delen van die verschillende premiepercentages. Het heffingspercentage wordt afgerond op honderdsten
naar beneden.»
Art. 2.7: «een kalenderjaar op 360 dagen gesteld; een kalendermaand op 30 dagen gesteld; de dag
waarop het tijdvak aanvangt als een gehele dag in aanmerking genomen; de dag waarop het tijdvak
eindigt niet in aanmerking genomen.»

In the month case the AOW premium runs from 1 January up to the first day of the month of
reaching the AOW age: `m` months of 30 days, out of 360. Reaching the AOW age in January leaves
one percentage for the whole year, so art. 2.6 and its rounding do not apply. -/
@[artikel "Wfsv" "10 lid 1-2; Regeling Wfsv 2.6, 2.7"]
def premiepercentage (pp : Premieparameters) : AowPositie → ℚ
  | .onder => pp.aow + pp.anw + pp.wlz
  | .erboven => pp.anw + pp.wlz
  | .bereiktInMaand m =>
    if m.val = 0 then pp.anw + pp.wlz
    else afgerondOpHonderdstenNaarBeneden
      ((30 * (m.val : ℚ) * (pp.aow + pp.anw + pp.wlz)
        + (360 - 30 * (m.val : ℚ)) * (pp.anw + pp.wlz)) / 360)

/-- The premie voor de volksverzekeringen, before credits, for a person insured all year.

Wfsv art. 10 lid 1: «De premie voor de volksverzekeringen wordt vastgesteld op de som van de
percentages bedoeld in artikel 11 van het premie-inkomen.»
One percentage on one base: there are not three separately computed premiums. -/
@[artikel "Wfsv" "10 lid 1"]
def premieVolksverzekeringen (j : Jaarparameters) (a : AowPositie) (geborenVoor1946 : Bool)
    (x : Euro) : Euro :=
  premiepercentage j.premies a * premieInkomen j geborenVoor1946 x

/-- The premie-inkomen of someone who is not premieplichtig for part of the year other than by
death. `buitenlandsDeel` is the part of the premie-inkomen that falls under another state's
social-security law (≥ 0), `dagen` the days premieplichtig in the year, counted per art. 2.7
(360-day year, 30-day months).

Regeling Wfsv art. 2.4: «Ten aanzien van degene die gedurende een gedeelte van het kalenderjaar
niet premieplichtig is, wordt voor de premieheffing bij wege van aanslag als premie-inkomen geen
hoger bedrag in aanmerking genomen dan het premie-inkomen verminderd met het gedeelte daarvan
waarop, op grond van een internationale regeling inzake sociale zekerheid die tussen Nederland en
een of meer andere mogendheden van kracht is, de wetgeving van een andere mogendheid van
toepassing is, of dat, bij gebreke van een internationale regeling, is onderworpen aan
premieheffing krachtens een wettelijke regeling inzake uitkeringen bij ouderdom en overlijden van
een andere mogendheid.»
Art. 2.5: «Ten aanzien van degene die gedurende een deel van het kalenderjaar anders dan door
overlijden niet premieplichtig is, wordt voor de premieheffing bij wege van aanslag als
premie-inkomen in aanmerking genomen het bedrag dat naar tijdsevenredigheid is afgeleid van het in
artikel 8, derde lid, van de Wfsv vermelde premie-inkomen dat maximaal in aanmerking zou zijn
genomen indien gedurende het gehele kalenderjaar sprake zou zijn geweest van premieplicht, tenzij
toepassing van de bepalingen in die wet of van de overige bepalingen in deze regeling tot een lager
premie-inkomen leidt.»

The result is the lowest of: the premie-inkomen of Wfsv art. 8 (`premieInkomen`), the
belastbaar inkomen less the foreign part (art. 2.4, floored at nil), and the maximum premie-inkomen
times `dagen / 360` (art. 2.5).
Model choices: (1) art. 2.4 and 8 lid 3 are both read as caps on the same premie-inkomen, so the
foreign part comes off the uncapped income; the Belastingdienst's example (Fiscale informatie
2026, 27.4.1) does the same. (2) `dagen` is an input; the model does not count days from dates.
(3) The prorated cap is not rounded; the regulation is silent (the official example shows 22.681
for 22.681,75). (4) After death during the year art. 2.5 does not apply and the cap is not
reduced: use `premieInkomen` for that case. -/
@[artikel "Regeling Wfsv" "2.4, 2.5, 2.7",
  modelkeuze "art. 2.4 en 8 lid 3 als maxima op hetzelfde premie-inkomen; dagen als invoer"]
def premieInkomenDeeljaar (j : Jaarparameters) (geborenVoor1946 : Bool)
    (x buitenlandsDeel : Euro) (dagen : ℕ) : Euro :=
  min (premieInkomen j geborenVoor1946 x)
    (min (max 0 (x - buitenlandsDeel)) (maximumPremieInkomen j geborenVoor1946 * dagen / 360))

/-- The premie voor de volksverzekeringen for someone not premieplichtig for part of the year
(see `premieInkomenDeeljaar`).

Wfsv art. 10 lid 1: «De premie voor de volksverzekeringen wordt vastgesteld op de som van de
percentages bedoeld in artikel 11 van het premie-inkomen.»

Model choice: the percentage is `premiepercentage`, blended over the whole calendar year when the
AOW age is reached in the year. Whether art. 2.6 blends over 360 days or over the insured period
when both happen in one year was not found in any source. -/
@[artikel "Wfsv" "10 lid 1; Regeling Wfsv 2.4-2.5",
  modelkeuze "AOW-leeftijd bereikt en deeljaar verzekerd: weging over het hele kalenderjaar"]
def premieVolksverzekeringenDeeljaar (j : Jaarparameters) (a : AowPositie)
    (geborenVoor1946 : Bool) (x buitenlandsDeel : Euro) (dagen : ℕ) : Euro :=
  premiepercentage j.premies a * premieInkomenDeeljaar j geborenVoor1946 x buitenlandsDeel dagen

/-! ## Together -/

/-- The box 1 part of the gecombineerde inkomensheffing (art. 8.1 lid 1 b): the tax on the
belastbaar inkomen uit werk en woning (art. 2.10 or 2.10a, lid 1 and 2) plus the premie voor de
volksverzekeringen (Wfsv art. 10), before credits, for a person insured all year.

Art. 8.1 lid 1 b: «gecombineerde inkomensheffing: het gezamenlijke bedrag, na toepassing van
regelingen ter voorkoming van dubbele belasting, van de belasting op het belastbare inkomen uit
werk en woning, de belasting op het belastbare inkomen uit aanmerkelijk belang, de belasting op het
belastbare inkomen uit sparen en beleggen en de volgens artikel 10 van de Wet financiering sociale
verzekeringen berekende premie voor de volksverzekeringen;»

Box 2, box 3 and double-tax relief are not part of this function. `x` is the belastbaar inkomen
uit werk en woning, `g` the sum of the grondslagverminderende posten deducted. The correction of
lid 2 does not touch the premium. -/
@[artikel "Wet IB 2001" "8.1 lid 1 b (box 1-deel); 2.10; 2.10a; Wfsv 10"]
def gecombineerdeHeffingBox1 (j : Jaarparameters) (a : AowPositie) (geborenVoor1946 : Bool)
    (x g : Euro) : Euro :=
  belastingBox1 (tabel j geborenVoor1946) x g + premieVolksverzekeringen j a geborenVoor1946 x

/-! ## Belastingdienst practice: whole euros (not law)

The law has no rounding rule for income, tax or premium in an assessment. The Belastingdienst's
forms say «Rond alle bedragen af op hele euro's. U mag afronden in uw voordeel.» (toelichting
C-biljet 2025). These helpers reproduce that practice for tests against rounded official figures.
Theorems are about the exact functions above. -/

/-- An amount owed, rounded down to whole euros (in the taxpayer's favour). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def heleEuroNaarBeneden (b : Euro) : Euro := (⌊b⌋ : ℚ)

/-- An amount in the taxpayer's favour (a deduction, a saving), rounded up to whole euros. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def heleEuroNaarBoven (b : Euro) : Euro := (⌈b⌉ : ℚ)

/-- The premium rounded down to whole euros, as the Belastingdienst publishes maximum premiums. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def premieVolksverzekeringenAfgerond (j : Jaarparameters) (a : AowPositie)
    (geborenVoor1946 : Bool) (x : Euro) : Euro :=
  heleEuroNaarBeneden (premieVolksverzekeringen j a geborenVoor1946 x)

/-- Tax plus premium rounded down to whole euros once, at the end. The Belastingdienst's own
chain is not documented: its 2025 worksheet rounds each line, which can differ by a euro. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def gecombineerdeHeffingBox1Afgerond (j : Jaarparameters) (a : AowPositie)
    (geborenVoor1946 : Bool) (x g : Euro) : Euro :=
  heleEuroNaarBeneden (gecombineerdeHeffingBox1 j a geborenVoor1946 x g)

end NlTax.Box1
