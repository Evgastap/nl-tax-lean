import NlTax.Box1.Tarief
import NlTax.Box1.EigenWoning
import NlTax.Box1.Winst
import NlTax.Box1.Inkomensvoorzieningen
import NlTax.Box1.Verliezen
import NlTax.PersoonsgebondenAftrek
import NlTax.Heffingskortingen
import NlTax.Box2.AanmerkelijkBelang
import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs

/-!
# The assessment: what one taxpayer owes for a year

Start here. This file follows the steps of a tax return and leaves the detail to the modules it
calls. `aanslag` at the end of step 7 is the whole calculation in one function. For an employee with
a wage of € 45.000 and nothing else:

`aanslag jaar2026 { overigInkomenWerkEnWoning := 45000, arbeidsinkomen := 45000 }`

The steps
1. The figures of the year (`jaar2026`, `jaar2027`) and the amounts of the return (`Aangifte`).
2. Box 1, work and home: the income (art. 3.1) and its tax and premiums (art. 2.10).
3. Box 3, savings and investments: the income (art. 5.1) and its tax (art. 2.13).
4. Box 2, a substantial share in a company: the income (art. 4.1) and its tax (art. 2.12).
5. The total income, the tax credits that depend on it, and what is due: `verschuldigd`
   (art. 2.7, 2.18, 8.8).
6. Home debt that counts in box 3 instead of box 1 (art. 2.14 lid 3 a).
7. From facts to amounts: the function that works out the amounts of a business, annuity premiums,
   personal deductions and old losses.

The personal deductions (persoonsgebonden aftrek) come off box 1 first, then off box 3, then off
box 2 (art. 6.2). That is why box 3 comes before box 2 here.

Who it is for: someone who lives and is insured in the Netherlands all year, without a fiscal
partner whose share matters.

Amounts the caller gives, because no module computes them
* Wages, pensions, periodic payments, the result of freelance work and the profit of a business.
* Box 2 income before the personal deductions; `NlTax.Box2` has the rules.
* The room for a stakingslijfrente and the release of an oudedagsreserve (in `Premiegegevens`);
  `NlTax.Inkomensvoorzieningen` has the functions.
* For someone with a partner: his own share of the joint amounts (art. 2.17), such as the joint
  persoonsgebonden aftrek (`PersoonsgebondenAftrek.toegerekendeAftrek`).

Left out
* The income-related Zvw contribution (Zorgverzekeringswet art. 43). It is a separate levy, also due
  by assessment on profit, freelance income and alimony received, and comes on top of what is due.
* The revisierente (AWR art. 30i), also due on top, and the dividend tax already paid (art. 9.2).
* The credit for box 2 losses (art. 4.53), the credit for green investments (art. 8.19) and the
  payout to a partner with little income (art. 8.9).
* Part-year residence and insurance, double-tax relief, te conserveren inkomen (art. 2.18, 6.2
  lid 4) and the thresholds below which no assessment follows (art. 9.4).

Open legal questions: none of its own. The modules document the readings it relies on.
-/

namespace NlTax.Inkomstenbelasting

open NlTax

/-! ## 1. The figures of the year and the return -/

/-- The parameters of every module for one year. -/
@[modelkeuze "bundel van de parameters van alle modules voor één jaar"]
structure Jaar where
  /-- Box 1 rate tables and premium percentages. -/
  box1 : Box1.Jaarparameters
  /-- Own-home amounts. -/
  eigenWoning : EigenWoning.Parameters
  /-- Ondernemersaftrek, MKB-winstvrijstelling and the other figures for a business. -/
  winst : Winst.Parameters
  /-- Jaarruimte and the other limits on premiums. -/
  inkomensvoorzieningen : Inkomensvoorzieningen.Parameters
  /-- Thresholds and maxima of the personal deductions. -/
  persoonsgebondenAftrek : PersoonsgebondenAftrek.Parameters
  /-- How far a box 1 loss goes back and forward. -/
  verliezen : Box1.Verliezen.Parameters
  /-- Tax credits. -/
  kortingen : Heffingskortingen.Parameters
  /-- Box 2 table (art. 2.12) and the amount of art. 4.14a and 4.14b. -/
  box2 : Box2.Parameters
  /-- Box 3 percentages, threshold, heffingvrij vermogen and rate. -/
  box3 : Box3.Parameters

attribute [modelkeuze "box 1-parameters van het jaar"] Jaar.box1
attribute [modelkeuze "eigenwoningparameters van het jaar"] Jaar.eigenWoning
attribute [modelkeuze "winstparameters van het jaar"] Jaar.winst
attribute [modelkeuze "parameters inkomensvoorzieningen van het jaar"] Jaar.inkomensvoorzieningen
attribute [modelkeuze "parameters van hoofdstuk 6 van het jaar"] Jaar.persoonsgebondenAftrek
attribute [modelkeuze "termijnen van art. 3.150 van het jaar"] Jaar.verliezen
attribute [modelkeuze "heffingskortingparameters van het jaar"] Jaar.kortingen
attribute [modelkeuze "box 2-parameters van het jaar"] Jaar.box2
attribute [modelkeuze "box 3-parameters van het jaar"] Jaar.box3

/-- 2026, with the box 3 percentages in the statute today: 1,37% on bank balances, 6% on other
assets and 2,70% on debts. The final 2026 percentages for bank balances and debts were not set on
24 December 2026; `jaar2026Voorlopig` has the ones for provisional assessments. -/
@[modelkeuze "parameters 2026; box 3 volgens de geldende wettekst"]
def jaar2026 : Jaar where
  box1 := Box1.jaar2026
  eigenWoning := EigenWoning.p2026
  winst := Winst.p2026
  inkomensvoorzieningen := Inkomensvoorzieningen.p2026
  persoonsgebondenAftrek := PersoonsgebondenAftrek.p2026
  verliezen := Box1.Verliezen.p2026
  kortingen := Heffingskortingen.p2026
  box2 := Box2.p2026
  box3 := Box3.p2026Wettekst

/-- 2026 with the box 3 percentages for provisional assessments (1,28% / 6% / 2,70%). -/
@[modelkeuze "parameters 2026; box 3 met de voorlopige percentages van de Belastingdienst"]
def jaar2026Voorlopig : Jaar := { jaar2026 with box3 := Box3.p2026Voorlopig }

/-- 2027, as published up to 24 December 2026, with the box 3 percentages the statute text has on
1 January 2027: 1,37% on bank balances, 6,38% on other assets and 2,70% on debts. The first and the
last are still those of 2025; `jaar2027Voorlopig` has the ones for provisional assessments. -/
@[modelkeuze "parameters 2027; box 3 volgens de wettekst op 1 januari 2027"]
def jaar2027 : Jaar where
  box1 := Box1.jaar2027
  eigenWoning := EigenWoning.p2027
  winst := Winst.p2027
  inkomensvoorzieningen := Inkomensvoorzieningen.p2027
  persoonsgebondenAftrek := PersoonsgebondenAftrek.p2027
  verliezen := Box1.Verliezen.p2027
  kortingen := Heffingskortingen.p2027
  box2 := Box2.p2027
  box3 := Box3.p2027Wettekst

/-- 2027 with the box 3 percentages for provisional assessments (1,27% / 6,38% / 2,85%). -/
@[modelkeuze "parameters 2027; box 3 met de voorlopige percentages van de Belastingdienst"]
def jaar2027Voorlopig : Jaar := { jaar2027 with box3 := Box3.p2027Voorlopig }

/-- 2025, for comparison. All figures are law. -/
@[modelkeuze "parameters 2025 van alle modules; alle cijfers zijn wet"]
def jaar2025 : Jaar where
  box1 := Box1.jaar2025
  eigenWoning := EigenWoning.p2025
  winst := Winst.p2025
  inkomensvoorzieningen := Inkomensvoorzieningen.p2025
  persoonsgebondenAftrek := PersoonsgebondenAftrek.p2025
  verliezen := Box1.Verliezen.p2025
  kortingen := Heffingskortingen.p2025
  box2 := Box2.p2025
  box3 := Box3.p2025

/-- The amounts of one taxpayer that the assessment adds up. Fields with a default can be left out.

An employee fills in his wage twice: as box 1 income and as arbeidsinkomen, the income from work
that the arbeidskorting depends on. For a business, annuity premiums, personal deductions and old
losses, step 7 fills in the amounts. -/
@[modelkeuze "invoer van één belastingplichtige; bedragen buiten het model zijn invoer"]
structure Aangifte where
  /-- Born before 1 January 1946 (art. 2.10a, Wfsv art. 8 lid 3). -/
  geborenVoor1946 : Bool := false
  /-- Whether and when he reached the AOW age. -/
  aow : Heffingskortingen.AowStatus := .nietBereikt
  /-- Box 1 income other than the own home: loon, winst, resultaat uit overige werkzaamheden,
  periodieke uitkeringen and negative items, minus uitgaven voor inkomensvoorzieningen
  (art. 3.1 lid 2 a-d, f, g, i), each after its own rules. -/
  overigInkomenWerkEnWoning : Euro
  /-- Arbeidsinkomen: winst, loon and resultaat from present work (art. 8.1 lid 1 e and lid 2). -/
  arbeidsinkomen : Euro
  /-- The own home, if any: its WOZ value, and the aftrekbare kosten of art. 3.120, such as mortgage
  interest. -/
  eigenWoning : Option (Euro × Euro) := none
  /-- On 1 January, the debts entered into for the own home, and the part of them that is
  eigenwoningschuld (art. 3.119a; for a debt from before 2013 art. 10bis.1). Only step 6 reads
  it. -/
  schuldenEigenWoning : Option (Euro × Euro) := none
  /-- Persoonsgebonden aftrek, including what earlier years left (hoofdstuk 6). When step 7 works
  out the items of the year, fill in only what earlier years left (art. 6.1 lid 1 b). -/
  persoonsgebondenAftrek : Euro := 0
  /-- Losses of other years to set off in box 1 (afdeling 3.13). -/
  teVerrekenenVerliezen : Euro := 0
  /-- Box 3 wealth on 1 January, after exemptions. -/
  vermogen : Box3.Vermogen := ⟨0, 0, 0⟩
  /-- The actual box 3 return, for someone who uses the tegenbewijsregeling (art. 5.25). -/
  werkelijkRendement : Option Euro := none
  /-- Box 2 income before the persoonsgebonden aftrek: reguliere voordelen minus aftrekbare kosten
  plus vervreemdingsvoordelen (`Box2.Voordelen.inkomenVoorPersoonsgebondenAftrek`); with a partner
  his share of the joint sum (`Box2.toegerekendInkomen`). Negative for a loss. -/
  inkomenAanmerkelijkBelang : Euro := 0
  /-- The box 2 losses still open at the end of the year before (`Box2.Verliesstand`). By default
  none. -/
  verliezenAanmerkelijkBelang : Box2.Verliesstand := ⟨2025, 0, []⟩
  /-- He meets the conditions of the inkomensafhankelijke combinatiekorting (art. 8.14a). -/
  iackRecht : Bool := false
  /-- He is entitled to a Wajong benefit (art. 8.16a). -/
  wajong : Bool := false
  /-- He is entitled to the AOW pension for a single person (art. 8.18). -/
  alleenstaandeOuderenkortingRecht : Bool := false
  /-- Ondernemersaftrek. This field and the four below only limit the rate at which deductions count
  (art. 2.10 lid 3 a-c). They are nil for an employee, and step 7 fills them in. -/
  ondernemersaftrek : Euro := 0
  /-- MKB-winstvrijstelling (art. 3.79a). -/
  mkbWinstvrijstelling : Euro := 0
  /-- Winst na ondernemersaftrek (condition of art. 2.10 lid 3 b). -/
  winstNaOndernemersaftrek : Euro := 0
  /-- Terbeschikkingstellingsvrijstelling (art. 3.99b). -/
  terbeschikkingstellingsvrijstelling : Euro := 0
  /-- Resultaat uit werkzaamheden (condition of art. 2.10 lid 3 c). -/
  resultaatUitWerkzaamheden : Euro := 0

attribute [artikel "Wet IB 2001" "2.10a lid 1"] Aangifte.geborenVoor1946
attribute [artikel "Wet IB 2001" "8.17 lid 1; AOW 7a lid 1"] Aangifte.aow
attribute [artikel "Wet IB 2001" "3.1 lid 2 a-d, f, g, i"] Aangifte.overigInkomenWerkEnWoning
attribute [artikel "Wet IB 2001" "8.1 lid 1 e en lid 2"] Aangifte.arbeidsinkomen
attribute [artikel "Wet IB 2001" "3.110, 3.112, 3.120"] Aangifte.eigenWoning
attribute [artikel "Wet IB 2001" "6.1"] Aangifte.persoonsgebondenAftrek
attribute [artikel "Wet IB 2001" "3.1 lid 1, 3.150"] Aangifte.teVerrekenenVerliezen
attribute [artikel "Wet IB 2001" "2.10 lid 3 a"] Aangifte.ondernemersaftrek
attribute [artikel "Wet IB 2001" "2.10 lid 3 b"] Aangifte.mkbWinstvrijstelling
  Aangifte.winstNaOndernemersaftrek
attribute [artikel "Wet IB 2001" "2.10 lid 3 c"] Aangifte.terbeschikkingstellingsvrijstelling
  Aangifte.resultaatUitWerkzaamheden
attribute [artikel "Wet IB 2001" "4.12 a en b, 2.17 lid 5 b"] Aangifte.inkomenAanmerkelijkBelang
attribute [artikel "Wet IB 2001" "4.47, 4.49 lid 1 en 3"] Aangifte.verliezenAanmerkelijkBelang
attribute [artikel "Wet IB 2001" "5.3"] Aangifte.vermogen
attribute [artikel "Wet IB 2001" "5.25"] Aangifte.werkelijkRendement
attribute [artikel "Wet IB 2001" "8.14a lid 1 en 3"] Aangifte.iackRecht
attribute [artikel "Wet IB 2001" "8.16a lid 1"] Aangifte.wajong
attribute [artikel "Wet IB 2001" "8.18 lid 1"] Aangifte.alleenstaandeOuderenkortingRecht
attribute [artikel "Wet IB 2001" "2.14 lid 3 a, 3.119a lid 1"] Aangifte.schuldenEigenWoning

variable (j : Jaar) (a : Aangifte)

/-! ## 2. Box 1: work and home -/

/-- What the own home adds to box 1, usually a negative amount: the fixed percentage of the WOZ
value minus the interest, and minus the deduction for someone with little or no home debt (art. 3.1
lid 2 e minus h). Nil without an own home. -/
@[artikel "Wet IB 2001" "3.1 lid 2 e en h"]
def saldoEigenWoning : Euro :=
  match a.eigenWoning with
  | none => 0
  | some (woz, kosten) => EigenWoning.saldoEigenWoning j.eigenWoning woz kosten

/-- The part of the persoonsgebonden aftrek that comes off box 1.

«De persoonsgebonden aftrek vermindert het inkomen uit werk en woning van het kalenderjaar, maar
niet verder dan tot nihil.» -/
@[artikel "Wet IB 2001" "6.2 lid 1"]
def persoonsgebondenAftrekBox1 : Euro :=
  min a.persoonsgebondenAftrek (max 0 (a.overigInkomenWerkEnWoning + saldoEigenWoning j a))

/-- Inkomen uit werk en woning: the box 1 income after the persoonsgebonden aftrek and before old
losses (art. 3.1 lid 2). -/
@[artikel "Wet IB 2001" "3.1 lid 2, 6.2 lid 1"]
def inkomenWerkEnWoning : Euro :=
  a.overigInkomenWerkEnWoning + saldoEigenWoning j a - persoonsgebondenAftrekBox1 j a

/-- The box 1 income that is taxed.

«Belastbaar inkomen uit werk en woning is het inkomen uit werk en woning verminderd met de te
verrekenen verliezen uit werk en woning (afdeling 3.13).» -/
@[artikel "Wet IB 2001" "3.1 lid 1"]
def belastbaarInkomenWerkEnWoning : Euro :=
  inkomenWerkEnWoning j a - a.teVerrekenenVerliezen

/-- The aftrekbare kosten of the own home, such as mortgage interest. Nil without an own home. -/
@[artikel "Wet IB 2001" "2.10 lid 3 d, 3.120"]
def aftrekbareKostenEigenWoning : Euro :=
  match a.eigenWoning with
  | none => 0
  | some (_, kosten) => kosten

/-- The deductions that save tax at no more than the rate of the second bracket (art. 2.10 lid 2 and
3). Of the persoonsgebonden aftrek only the part that came off box 1 counts (lid 3 e: «in aftrek
gebracht»). -/
@[artikel "Wet IB 2001" "2.10 lid 3"]
def grondslagverminderendePosten : Box1.GrondslagverminderendePosten where
  ondernemersaftrek := a.ondernemersaftrek
  mkbWinstvrijstelling := a.mkbWinstvrijstelling
  winstNaOndernemersaftrek := a.winstNaOndernemersaftrek
  terbeschikkingstellingsvrijstelling := a.terbeschikkingstellingsvrijstelling
  resultaatUitWerkzaamheden := a.resultaatUitWerkzaamheden
  aftrekbareKostenEigenWoning := aftrekbareKostenEigenWoning a
  persoonsgebondenAftrek := persoonsgebondenAftrekBox1 j a

/-- The AOW position as the tariff module needs it, from the AOW status of the credit module: the
same three cases. -/
@[modelkeuze "omzetting AOW-status naar AOW-positie"]
def aowPositie : Heffingskortingen.AowStatus → Box1.AowPositie
  | .nietBereikt => .onder
  | .bereiktIn maand => .bereiktInMaand maand
  | .bereiktVoorHetJaar => .erboven

/-- What box 1 costs before credits: the tax, with the limit on the deductions above, plus the
premie volksverzekeringen. -/
@[artikel "Wet IB 2001" "2.10; 2.10a; Wfsv 10"]
def heffingBox1 : Euro :=
  Box1.gecombineerdeHeffingBox1 j.box1 (aowPositie a.aow) a.geborenVoor1946
    (belastbaarInkomenWerkEnWoning j a)
    (Box1.somGrondslagverminderendePosten (grondslagverminderendePosten j a))

/-! ## 3. Box 3: savings and investments -/

/-- The voordeel uit sparen en beleggen: the return the law assumes on the wealth of 1 January. -/
@[artikel "Wet IB 2001" "5.2"]
def voordeelSparenEnBeleggen : Euro :=
  Box3.voordeelUitSparenEnBeleggen j.box3 a.vermogen

/-- The box 3 income that is taxed: the assumed return, or the actual return if that is proved and
lower, minus the persoonsgebonden aftrek that box 1 did not take (art. 6.2 lid 2). -/
@[artikel "Wet IB 2001" "5.1, 5.25, 6.2 lid 2"]
def belastbaarInkomenSparenEnBeleggen : Euro :=
  Box3.belastbaarInkomenSparenEnBeleggen (voordeelSparenEnBeleggen j a) a.werkelijkRendement
    (a.persoonsgebondenAftrek - persoonsgebondenAftrekBox1 j a)

/-- Box 3 tax. -/
@[artikel "Wet IB 2001" "2.13"]
def belastingSparenEnBeleggen : Euro :=
  Box3.belastingBox3 j.box3 (belastbaarInkomenSparenEnBeleggen j a)

/-- The part of the persoonsgebonden aftrek that came off box 3: the income before it minus the
income after it.

«Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning van het kalenderjaar niet
vermindert, vermindert de aftrek het belastbaar inkomen uit sparen en beleggen van het jaar, maar
niet verder dan tot nihil.» -/
@[artikel "Wet IB 2001" "6.2 lid 2"]
def persoonsgebondenAftrekSparenEnBeleggen : Euro :=
  Box3.inkomenVoorPersoonsgebondenAftrek (voordeelSparenEnBeleggen j a) a.werkelijkRendement
    - belastbaarInkomenSparenEnBeleggen j a

/-! ## 4. Box 2: a substantial share in a company -/

/-- What box 1 and box 3 left of the persoonsgebonden aftrek. Never negative
(`restantPersoonsgebondenAftrek_nonneg`). -/
@[artikel "Wet IB 2001" "6.2 lid 3"]
def restantPersoonsgebondenAftrek : Euro :=
  a.persoonsgebondenAftrek - persoonsgebondenAftrekBox1 j a
    - persoonsgebondenAftrekSparenEnBeleggen j a

/-- The part of the persoonsgebonden aftrek that comes off box 2.

«Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning en het belastbaar inkomen uit
sparen en beleggen van het kalenderjaar niet vermindert, vermindert de aftrek het inkomen uit
aanmerkelijk belang van het jaar, maar niet verder dan tot nihil.» -/
@[artikel "Wet IB 2001" "6.2 lid 3"]
def persoonsgebondenAftrekAanmerkelijkBelang : Euro :=
  Box2.persoonsgebondenAftrekBox2 (restantPersoonsgebondenAftrek j a) a.inkomenAanmerkelijkBelang

/-- Inkomen uit aanmerkelijk belang: the box 2 income, «verminderd met de persoonsgebonden aftrek
(hoofdstuk 6)» (art. 4.12). -/
@[artikel "Wet IB 2001" "4.12, 6.2 lid 3"]
def inkomenAanmerkelijkBelangNaAftrek : Euro :=
  a.inkomenAanmerkelijkBelang - persoonsgebondenAftrekAanmerkelijkBelang j a

/-- The set-off of box 2 losses in this year. `.verrekend` comes off this year's income and `.stand`
is the position for the next year. A loss of this year goes back first (`.achterwaarts`); that
lowers last year's assessment, not this one.

Art. 4.49 lid 1: «Het verlies uit aanmerkelijk belang wordt verrekend met de inkomens uit
aanmerkelijk belang van het voorafgaande kalenderjaar en de zes volgende kalenderjaren.» -/
@[artikel "Wet IB 2001" "4.47, 4.49 lid 1 en 3"]
def verliesverrekeningAanmerkelijkBelang : Box2.Jaarverrekening :=
  Box2.verrekenJaar a.verliezenAanmerkelijkBelang (inkomenAanmerkelijkBelangNaAftrek j a)

/-- The box 2 income that is taxed.

«Belastbaar inkomen uit aanmerkelijk belang is het inkomen uit aanmerkelijk belang verminderd met de
te verrekenen verliezen uit aanmerkelijk belang (afdeling 4.10).» -/
@[artikel "Wet IB 2001" "4.1"]
def belastbaarInkomenAanmerkelijkBelang : Euro :=
  Box2.belastbaarInkomen (inkomenAanmerkelijkBelangNaAftrek j a)
    (verliesverrekeningAanmerkelijkBelang j a).verrekend

/-- Box 2 tax, by the table of art. 2.12. Nil when there is no positive income. -/
@[artikel "Wet IB 2001" "2.12"]
def belastingAanmerkelijkBelang : Euro :=
  Box2.belastingAanmerkelijkBelang j.box2 (belastbaarInkomenAanmerkelijkBelang j a)

/-! ## 5. The total income, the credits and what is due -/

/-- The verzamelinkomen, the total income that the credits and the toeslagen depend on. The personal
deductions are off, old losses are not.

«Verzamelinkomen is het gezamenlijke bedrag van: a. het inkomen uit werk en woning; b. het inkomen
uit aanmerkelijk belang en c. het belastbare inkomen uit sparen en beleggen, verminderd met daarin
begrepen te conserveren inkomen». Te conserveren inkomen is left out. -/
@[artikel "Wet IB 2001" "2.18, 6.2 lid 3"]
def verzamelinkomen : Euro :=
  inkomenWerkEnWoning j a + inkomenAanmerkelijkBelangNaAftrek j a
    + belastbaarInkomenSparenEnBeleggen j a

/-- The gecombineerde inkomensheffing: the tax on the three boxes plus the premie
volksverzekeringen, before credits. -/
@[artikel "Wet IB 2001" "8.1 lid 1 b, 2.7 lid 1"]
def gecombineerdeInkomensheffing : Euro :=
  heffingBox1 j a + belastingAanmerkelijkBelang j a + belastingSparenEnBeleggen j a

/-- The taxpayer as the credit module sees him. -/
@[modelkeuze "koppeling van de aangifte aan de invoer van hoofdstuk 8"]
def persoon : Heffingskortingen.Persoon where
  verzamelinkomen := verzamelinkomen j a
  arbeidsinkomen := a.arbeidsinkomen
  aow := a.aow
  iackRecht := a.iackRecht
  wajong := a.wajong
  alleenstaandeOuderenkortingRecht := a.alleenstaandeOuderenkortingRecht

/-- What the taxpayer owes: the gecombineerde inkomensheffing minus the credits. The credits can
bring it to nil but not below (art. 8.8). -/
@[artikel "Wet IB 2001" "2.7 lid 1 en 3, 8.8; Wfsv 9"]
def verschuldigd : Euro :=
  Heffingskortingen.verschuldigd j.kortingen (persoon j a) (gecombineerdeInkomensheffing j a)

/-! ## 6. Home debt that counts in box 3 (art. 2.14 lid 3 a) -/

/-- The part of the debts for the own home that is not eigenwoningschuld. Its interest is not
deductible in box 1, and it counts as a debt in box 3.

«In afwijking in zoverre van het eerste en tweede lid worden: a. [...] schulden die zijn aangegaan
in verband met een eigen woning, doch niet behoren tot de eigenwoningschuld, bedoeld in artikel
3.119a, in aanmerking genomen bij de bepaling van het belastbare inkomen uit sparen en beleggen;»
Lid 3 a also names debts whose interest another rule excludes; the caller puts those in
`vermogen.schulden`.
Model choice: an eigenwoningschuld above the debts (impossible by art. 3.119a lid 1) gives nil, not
a negative debt. -/
@[artikel "Wet IB 2001" "2.14 lid 3 a",
  modelkeuze "eigenwoningschuld boven de woningschulden telt als nihil"]
def schuldEigenWoningInBox3 : Euro :=
  match a.schuldenEigenWoning with
  | none => 0
  | some (schulden, eigenwoningschuld) => voorZoverMeerDan schulden eigenwoningschuld

/-- Box 3 wealth with that home debt added to the other debts, so that they share one threshold of
€ 3.800 (art. 5.3 lid 3 f). -/
@[artikel "Wet IB 2001" "2.14 lid 3 a, 5.3 lid 3"]
def vermogenSparenEnBeleggen : Box3.Vermogen :=
  { a.vermogen with schulden := a.vermogen.schulden + schuldEigenWoningInBox3 a }

/-- The return with the home debt that is not eigenwoningschuld moved to box 3. The field it came
from is cleared, so a second call changes nothing.

The caller keeps the interest on that debt out of `eigenWoning` (art. 3.120 lid 1 a), and counts it
in `werkelijkRendement` if that is used (art. 5.27 lid 2 a). -/
@[artikel "Wet IB 2001" "2.14 lid 3 a"]
def Aangifte.metSchuldEigenWoningInBox3 : Aangifte :=
  { a with vermogen := vermogenSparenEnBeleggen a, schuldenEigenWoning := none }

/-! ## 7. From facts to amounts

For someone with a business, annuity premiums, personal deductions or old losses,
`Aangifte.metFeiten` works out the amounts of the return. It follows the order of the statute, and
each step reads only what the steps before it filled in:
* the winst uit onderneming and the terbeschikkingstelling (art. 3.1 lid 2 a and c);
* minus the uitgaven voor inkomensvoorzieningen (art. 3.1 lid 2 i);
* minus the persoonsgebonden aftrek, whose thresholds use the income without that aftrek (art. 6.1);
* minus the losses of other years, as far as the income left can take them (art. 3.150). -/

/-- The annuity premiums of the year, and the facts that decide how much of them can be deducted. -/
@[artikel "Wet IB 2001" "3.124 lid 1, 3.127, 3.129"]
structure Premiegegevens where
  /-- What was paid in the year, per kind of premium. -/
  betaald : Inkomensvoorzieningen.Premies
  /-- The income of the year before, which sets the jaarruimte. -/
  inkomenVorigJaar : Inkomensvoorzieningen.Inkomsten := {}
  /-- The pension schemes, with their figures of the year before. -/
  pensioenregelingen : List Inkomensvoorzieningen.Pensioenregeling := []
  /-- The premiums for a nettopensioen paid in the year before. -/
  premieNettopensioen : Euro := 0
  /-- At the start of the year he was not yet five years past the AOW age. -/
  onderLeeftijdsgrens : Bool := true
  /-- The unused jaarruimte of the ten years before, oldest year first. -/
  onbenutteJaarruimte : Inkomensvoorzieningen.BedragPerJaar := []
  /-- For someone who ends his business: `Inkomensvoorzieningen.ruimteStakingslijfrente`. -/
  ruimteStaking : Euro := 0
  /-- `Inkomensvoorzieningen.afnemingOudedagsreserve`; the same amount is part of the winst. -/
  afnemingOudedagsreserve : Euro := 0

attribute [artikel "Wet IB 2001" "3.124 lid 1"] Premiegegevens.betaald
attribute [artikel "Wet IB 2001" "3.127 lid 3"] Premiegegevens.inkomenVorigJaar
attribute [artikel "Wet IB 2001" "3.127 lid 4, 10a.25"]
  Premiegegevens.pensioenregelingen Premiegegevens.premieNettopensioen
attribute [artikel "Wet IB 2001" "3.127 lid 1"] Premiegegevens.onderLeeftijdsgrens
attribute [artikel "Wet IB 2001" "3.127 lid 2"] Premiegegevens.onbenutteJaarruimte
attribute [artikel "Wet IB 2001" "3.129"] Premiegegevens.ruimteStaking
attribute [artikel "Wet IB 2001" "10a.29 lid 1 en 12"] Premiegegevens.afnemingOudedagsreserve

/-- The facts behind the amounts. `none` means: leave the amounts of the return as they are. -/
@[modelkeuze "invoer: feiten waaruit de modules de bedragen van de aangifte bepalen"]
structure Feiten where
  /-- The business of an ondernemer, with the winst of the year and his hours. -/
  onderneming : Option Winst.Ondernemer := none
  /-- The result of making assets available to an own company or a relative, such as rent minus
  costs. -/
  terbeschikkingstelling : Option Euro := none
  /-- Premiums for a lijfrente or a disability insurance. -/
  premies : Option Premiegegevens := none
  /-- The personal deductions of the year: alimony, care costs, gifts. -/
  aftrekposten : Option PersoonsgebondenAftrek.Aftrekposten := none
  /-- The box 1 loss position at the end of the year before, such as `⟨2025, [], [⟨2024, 8000⟩]⟩`
  for a loss of € 8.000 in 2024 that is not used yet. -/
  verliezen : Option Box1.Verliezen.Verliesstand := none

attribute [artikel "Wet IB 2001" "3.1 lid 2 a"] Feiten.onderneming
attribute [artikel "Wet IB 2001" "3.1 lid 2 c, 3.91, 3.92"] Feiten.terbeschikkingstelling
attribute [artikel "Wet IB 2001" "3.1 lid 2 i"] Feiten.premies
attribute [artikel "Wet IB 2001" "6.1 lid 1 a"] Feiten.aftrekposten
attribute [artikel "Wet IB 2001" "3.1 lid 1, 3.150"] Feiten.verliezen

/-- Whether someone had reached the AOW age «bij het begin van het kalenderjaar»: before the year or
on 1 January. The zelfstandigenaftrek is then halved and the care costs go up by 113%.

The Belastingdienst also looks at 1 January. Fiscale informatie 2026, specifieke zorgkosten: the
increase «hangt af van uw leeftijd op 1 januari van het betreffende jaar». -/
@[artikel "Wet IB 2001" "3.76 lid 4, 6.19 lid 1 a"]
def aowBijBegin : Heffingskortingen.AowStatus → Bool
  | .bereiktVoorHetJaar => true
  | _ => false

/-- The return with a business added. The belastbare winst joins the box 1 income, and the
deductions in it are noted for the limit of art. 2.10 lid 2. The winst before those deductions joins
the arbeidsinkomen; winst as medegerechtigde does not.

Art. 8.1 lid 1 e: «arbeidsinkomen: het gezamenlijke bedrag van hetgeen door de belastingplichtige
met tegenwoordige arbeid is genoten als winst uit een of meer ondernemingen, loon en resultaat uit
een of meer werkzaamheden.»
The AOW age comes from `Aangifte.aow`; `Winst.Ondernemer.aowBijBegin` is not read. -/
@[artikel "Wet IB 2001" "3.1 lid 2 a, 2.10 lid 3 a en b, 8.1 lid 1 e"]
def Aangifte.metOnderneming : Option Winst.Ondernemer → Aangifte
  | none => a
  | some onderneming =>
    let o := { onderneming with aowBijBegin := aowBijBegin a.aow }
    { a with
      overigInkomenWerkEnWoning := a.overigInkomenWerkEnWoning + Winst.belastbareWinst j.winst o
      arbeidsinkomen := a.arbeidsinkomen + o.winst
      ondernemersaftrek := Winst.ondernemersaftrek j.winst o
      mkbWinstvrijstelling := Winst.mkbWinstvrijstelling j.winst o
      winstNaOndernemersaftrek := Winst.winstNaOndernemersaftrek j.winst o }

/-- The return with the result of making assets available added, minus the
terbeschikkingstellingsvrijstelling. It is not arbeidsinkomen: it is not earned with present
work. -/
@[artikel "Wet IB 2001" "3.1 lid 2 c, 3.90, 2.10 lid 3 c"]
def Aangifte.metTerbeschikkingstelling : Option Euro → Aangifte
  | none => a
  | some resultaat =>
    { a with
      overigInkomenWerkEnWoning :=
        a.overigInkomenWerkEnWoning + Winst.belastbaarResultaat j.winst resultaat 0
      terbeschikkingstellingsvrijstelling :=
        Winst.terbeschikkingstellingsvrijstelling j.winst resultaat
      resultaatUitWerkzaamheden := resultaat }

/-- The uitgaven voor inkomensvoorzieningen that can be deducted: the ordinary lijfrente premiums up
to the jaarruimte plus the reserveringsruimte, and the other premiums with their own limit or none
(`Inkomensvoorzieningen.uitgavenVoorInkomensvoorzieningen`). -/
@[artikel "Wet IB 2001" "3.124 lid 1, 3.127"]
def Premiegegevens.aftrek (v : Premiegegevens) : Euro :=
  let p := j.inkomensvoorzieningen
  let vermindering := Inkomensvoorzieningen.verminderingPensioenopbouw p.ruimte
    v.pensioenregelingen v.premieNettopensioen
  let jaarruimte := Inkomensvoorzieningen.jaarruimte p.ruimte v.onderLeeftijdsgrens
    v.inkomenVorigJaar.totaal vermindering
  let reserveringsruimte :=
    Inkomensvoorzieningen.reserveringsruimte p j.winst.jaar v.onbenutteJaarruimte
  Inkomensvoorzieningen.uitgavenVoorInkomensvoorzieningen v.betaald jaarruimte reserveringsruimte
    v.ruimteStaking v.afnemingOudedagsreserve

/-- The return with the deductible annuity premiums subtracted from the box 1 income. The
arbeidsinkomen stays the same. -/
@[artikel "Wet IB 2001" "3.1 lid 2 i"]
def Aangifte.metPremies : Option Premiegegevens → Aangifte
  | none => a
  | some premies =>
    { a with overigInkomenWerkEnWoning := a.overigInkomenWerkEnWoning - premies.aftrek j }

/-- The income that the thresholds and maxima of the personal deductions use: «het verzamelinkomen
vóór toepassing van de persoonsgebonden aftrek», which the Belastingdienst calls the drempelinkomen.
It is also before the losses of other years (art. 2.18 a). -/
@[artikel "Wet IB 2001" "6.17 lid 3, 6.19 lid 1, 6.20 lid 1, 6.39 lid 1"]
def drempelinkomen : Euro := verzamelinkomen j { a with persoonsgebondenAftrek := 0 }

/-- The return with the personal deductions of the year added to what earlier years left (art. 6.1
lid 1). This person counts alone. With a partner all year the thresholds use both incomes: compute
the joint amount with `NlTax.PersoonsgebondenAftrek` and put this person's share in the return. -/
@[artikel "Wet IB 2001" "6.1 lid 1"]
def Aangifte.metAftrekposten : Option PersoonsgebondenAftrek.Aftrekposten → Aangifte
  | none => a
  | some posten =>
    let h : PersoonsgebondenAftrek.Huishouden :=
      { verzamelinkomen := drempelinkomen j a, aowLeeftijd := aowBijBegin a.aow }
    { a with
      persoonsgebondenAftrek := PersoonsgebondenAftrek.persoonsgebondenAftrek
        j.persoonsgebondenAftrek h posten a.persoonsgebondenAftrek }

/-- The set-off of box 1 losses in this year, for the loss position `s` at the end of the year
before (`Box1.Verliezen.verrekenJaar`): `.verrekend` comes off this year's income, `.stand` is the
position for the next year. A loss of this year goes back first (`.achterwaarts`); that lowers the
assessments of those years, not this one. -/
@[artikel "Wet IB 2001" "3.150 lid 1 en 5"]
def verliesverrekeningWerkEnWoning (s : Box1.Verliezen.Verliesstand) :
    Box1.Verliezen.Jaarverrekening :=
  Box1.Verliezen.verrekenJaar j.verliezen s (inkomenWerkEnWoning j a)

/-- The return with the old losses filled in, as far as this year's income takes them (art. 3.1
lid 1). `s` is the position at the end of the year before: `s.jaar` is 2025 for 2026. -/
@[artikel "Wet IB 2001" "3.1 lid 1, 3.150"]
def Aangifte.metVerliezen : Option Box1.Verliezen.Verliesstand → Aangifte
  | none => a
  | some s =>
    { a with teVerrekenenVerliezen := (verliesverrekeningWerkEnWoning j a s).verrekend }

/-- The return with all these amounts worked out and filled in, in the order of art. 3.1. Call it
once per return, because a second call would add the winst again. -/
@[artikel "Wet IB 2001" "3.1"]
def Aangifte.metFeiten (f : Feiten) : Aangifte :=
  let metWinst :=
    (a.metOnderneming j f.onderneming).metTerbeschikkingstelling j f.terbeschikkingstelling
  let metPremies := metWinst.metPremies j f.premies
  let metAftrek := metPremies.metAftrekposten j f.aftrekposten
  metAftrek.metVerliezen j f.verliezen

/-- The whole assessment in one call: what is due for the return `a` with the facts `f`. The home
debt moves to box 3 first, because box 3 income counts for the thresholds of the personal
deductions. -/
@[artikel "Wet IB 2001" "2.7, 3.1"]
def aanslag (f : Feiten := {}) : Euro :=
  verschuldigd j (a.metSchuldEigenWoningInBox3.metFeiten j f)

/-! ## Helpers -/

/-- The persoonsgebonden aftrek that box 1 and box 3 leave is never negative (art. 6.2 lid 1
to 3). -/
lemma restantPersoonsgebondenAftrek_nonneg : 0 ≤ restantPersoonsgebondenAftrek j a := by
  unfold restantPersoonsgebondenAftrek persoonsgebondenAftrekSparenEnBeleggen
    belastbaarInkomenSparenEnBeleggen Box3.belastbaarInkomenSparenEnBeleggen verminderdTotNihil
  grind

/-- Box 2 absorbs between nil and what box 1 and box 3 left (art. 6.2 lid 3). -/
lemma persoonsgebondenAftrekAanmerkelijkBelang_bounds :
    0 ≤ persoonsgebondenAftrekAanmerkelijkBelang j a ∧
      persoonsgebondenAftrekAanmerkelijkBelang j a ≤ restantPersoonsgebondenAftrek j a :=
  ⟨le_min (restantPersoonsgebondenAftrek_nonneg j a) (le_max_left _ _), min_le_left _ _⟩

/-- Without box 2 income the box 2 part of the verzamelinkomen is nil, whatever the
persoonsgebonden aftrek (art. 2.18, 6.2 lid 3). -/
@[simp] lemma inkomenAanmerkelijkBelangNaAftrek_of_zero (h : a.inkomenAanmerkelijkBelang = 0) :
    inkomenAanmerkelijkBelangNaAftrek j a = 0 := by
  simp [inkomenAanmerkelijkBelangNaAftrek, persoonsgebondenAftrekAanmerkelijkBelang,
    Box2.persoonsgebondenAftrekBox2, h, restantPersoonsgebondenAftrek_nonneg]

/-- The losses used in a year add up to nil or more: only positive parts are taken (art. 4.49). -/
lemma verrekend_nonneg (s : Box2.Verliesstand) (x : Euro) :
    0 ≤ (Box2.verrekenJaar s x).verrekend := by
  have key (jaar : ℕ) (l : List Box2.Verlies) :
      ∀ r : Euro, 0 ≤ Box2.som (Box2.verrekenMetVerliezen jaar r l).1 := by
    induction l <;> grind [Box2.verrekenMetVerliezen, Box2.som]
  grind [Box2.verrekenJaar, Box2.Jaarverrekening.verrekend, Box2.som]

/-- Without box 2 income the box 2 tax is nil, whatever the persoonsgebonden aftrek and the
losses carried forward (art. 2.12, 4.1, 6.2 lid 3). -/
@[simp] lemma belastingAanmerkelijkBelang_of_zero (h : a.inkomenAanmerkelijkBelang = 0) :
    belastingAanmerkelijkBelang j a = 0 := by
  have hv := verrekend_nonneg a.verliezenAanmerkelijkBelang (inkomenAanmerkelijkBelangNaAftrek j a)
  unfold belastingAanmerkelijkBelang belastbaarInkomenAanmerkelijkBelang Box2.belastbaarInkomen
    verliesverrekeningAanmerkelijkBelang
  rw [inkomenAanmerkelijkBelangNaAftrek_of_zero j a h] at hv ⊢
  exact ite_eq_left (by linarith)

/-- The verzamelinkomen is box 1 plus box 2 plus box 3 income minus the part of the
persoonsgebonden aftrek that box 2 absorbs (art. 2.18, 6.2 lid 3). -/
lemma verzamelinkomen_eq :
    verzamelinkomen j a
      = inkomenWerkEnWoning j a + a.inkomenAanmerkelijkBelang
        + belastbaarInkomenSparenEnBeleggen j a - persoonsgebondenAftrekAanmerkelijkBelang j a := by
  unfold verzamelinkomen inkomenAanmerkelijkBelangNaAftrek
  ring

/-- The home debt that moves to box 3 is never negative (art. 2.14 lid 3 a). -/
lemma schuldEigenWoningInBox3_nonneg : 0 ≤ schuldEigenWoningInBox3 a := by
  unfold schuldEigenWoningInBox3
  split
  · exact le_refl 0
  · exact le_max_left _ _

/-- The home debt that is not eigenwoningschuld and the other box 3 debts share one threshold:
the debts that count are the part of their sum above € 3.800 (€ 7.600 for partners) (art. 2.14
lid 3 a, 5.3 lid 3 f). -/
lemma schuldenInAanmerking_metSchuldEigenWoningInBox3 (s : Box3.Situatie) :
    Box3.schuldenInAanmerking j.box3 s a.metSchuldEigenWoningInBox3.vermogen
      = voorZoverMeerDan (a.vermogen.schulden + schuldEigenWoningInBox3 a)
          (Box3.schuldendrempelVan j.box3 s) :=
  rfl

/-- Box 3 depends on the wealth only through the bank balances, the other assets and the debts
that count. -/
lemma voordeelUitSparenEnBeleggen_congr (p : Box3.Parameters) {v w : Box3.Vermogen}
    (hb : v.banktegoeden = w.banktegoeden) (ho : v.overigeBezittingen = w.overigeBezittingen)
    (hs : Box3.schuldenInAanmerking p .zonderPartner v
      = Box3.schuldenInAanmerking p .zonderPartner w) :
    Box3.voordeelUitSparenEnBeleggen p v = Box3.voordeelUitSparenEnBeleggen p w := by
  simp only [Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage,
    Box3.rendement, Box3.grondslagSparenEnBeleggen, Box3.rendementsgrondslag, hb, ho, hs]

/-! ## Results: a first example, and figures that two modules share -/

/-- An employee under the AOW age with a wage of € 45.000 and nothing else owes about € 8.385,76 for
2026, tax and premie volksverzekeringen together, after the algemene heffingskorting and the
arbeidskorting (art. 2.7, 2.10, 8.10, 8.11). Model numbers, not an official example. -/
theorem aanslag_werknemer_voorbeeld :
    aanslag jaar2026 { overigInkomenWerkEnWoning := 45000, arbeidsinkomen := 45000 }
      = 8385.76292 := by decide +kernel

/-- The credit module and the tariff module use the same first-bracket rate and premium percentages
for 2026 (art. 8.1 lid 1 a and c; art. 2.10; Wfsv art. 11). -/
theorem jaar2026_consistent :
    jaar2026.kortingen.tariefEersteSchijf = jaar2026.box1.tarief.percentageEersteSchijf ∧
    jaar2026.kortingen.premieAow = jaar2026.box1.premies.aow ∧
    jaar2026.kortingen.premieAnw = jaar2026.box1.premies.anw ∧
    jaar2026.kortingen.premieWlz = jaar2026.box1.premies.wlz := by
  decide +kernel

/-- The credit module and the tariff module use the same first-bracket rate and premium percentages
for 2025 (art. 8.1 lid 1 a and c; art. 2.10; Wfsv art. 11). -/
theorem jaar2025_consistent :
    jaar2025.kortingen.tariefEersteSchijf = jaar2025.box1.tarief.percentageEersteSchijf ∧
    jaar2025.kortingen.premieAow = jaar2025.box1.premies.aow ∧
    jaar2025.kortingen.premieAnw = jaar2025.box1.premies.anw ∧
    jaar2025.kortingen.premieWlz = jaar2025.box1.premies.wlz := by
  decide +kernel

/-- The credit module and the tariff module use the same first-bracket rate and premium percentages
for 2027 (art. 8.1 lid 1 a and c; art. 2.10; Wfsv art. 11). -/
theorem jaar2027_consistent :
    jaar2027.kortingen.tariefEersteSchijf = jaar2027.box1.tarief.percentageEersteSchijf ∧
    jaar2027.kortingen.premieAow = jaar2027.box1.premies.aow ∧
    jaar2027.kortingen.premieAnw = jaar2027.box1.premies.anw ∧
    jaar2027.kortingen.premieWlz = jaar2027.box1.premies.wlz := by
  decide +kernel

/-! ## Results: the personal deductions over the three boxes -/

/-- The personal deductions leave the box 2 income alone when there is no positive box 2 income, or
when box 1 and box 3 already take them all (art. 6.2 lid 3, 4.12). -/
theorem inkomenAanmerkelijkBelangNaAftrek_eq_of
    (h : a.inkomenAanmerkelijkBelang ≤ 0 ∨ restantPersoonsgebondenAftrek j a ≤ 0) :
    inkomenAanmerkelijkBelangNaAftrek j a = a.inkomenAanmerkelijkBelang := by
  have hb := persoonsgebondenAftrekAanmerkelijkBelang_bounds j a
  have h0 : persoonsgebondenAftrekAanmerkelijkBelang j a = 0 := by
    rcases h with h | h
    · exact le_antisymm ((min_le_right _ _).trans (max_eq_left h).le) hb.1
    · linarith
  rw [inkomenAanmerkelijkBelangNaAftrek, h0, sub_zero]

/-- The verzamelinkomen is never more than the sum of the box 1 income, the box 2 income before the
personal deductions and the box 3 income (art. 2.18, 6.2 lid 3). -/
theorem verzamelinkomen_le :
    verzamelinkomen j a
      ≤ inkomenWerkEnWoning j a + a.inkomenAanmerkelijkBelang
        + belastbaarInkomenSparenEnBeleggen j a := by
  rw [verzamelinkomen_eq]
  linarith [(persoonsgebondenAftrekAanmerkelijkBelang_bounds j a).1]

/-- No euro of the personal deductions is used twice: what comes off box 1, box 3 and box 2 together
is at most the persoonsgebonden aftrek (art. 6.2 lid 1 to 3). -/
theorem persoonsgebondenAftrek_hoogstens_eenmaal :
    persoonsgebondenAftrekBox1 j a + persoonsgebondenAftrekSparenEnBeleggen j a
      + persoonsgebondenAftrekAanmerkelijkBelang j a ≤ a.persoonsgebondenAftrek := by
  have := (persoonsgebondenAftrekAanmerkelijkBelang_bounds j a).2
  unfold restantPersoonsgebondenAftrek at this
  linarith

/-- The personal deductions are used in full in the year itself when the box 2 income is at least
what box 1 and box 3 left of them (art. 6.2 lid 1 to 3). -/
theorem persoonsgebondenAftrek_volledig_benut
    (h : restantPersoonsgebondenAftrek j a ≤ a.inkomenAanmerkelijkBelang) :
    persoonsgebondenAftrekBox1 j a + persoonsgebondenAftrekSparenEnBeleggen j a
      + persoonsgebondenAftrekAanmerkelijkBelang j a = a.persoonsgebondenAftrek := by
  have h1 : persoonsgebondenAftrekAanmerkelijkBelang j a = restantPersoonsgebondenAftrek j a :=
    min_eq_left (le_trans h (le_max_right _ _))
  rw [h1, restantPersoonsgebondenAftrek]
  ring

/-- Personal deductions that box 1 cannot take lower the box 2 income, and that can bring back a
credit. With € 10.000 of box 1 income, € 100.000 of box 2 income and € 50.000 of persoonsgebonden
aftrek, box 1 takes € 10.000 and box 2 the other € 40.000. The verzamelinkomen is then € 60.000 and
the algemene heffingskorting € 1.178,70928 (art. 2.18, 6.2 lid 1 and 3, 8.10 lid 2; 2026 figures).
Model numbers, not an official example. -/
theorem verzamelinkomen_box2_voorbeeld :
    let t : Aangifte :=
      { overigInkomenWerkEnWoning := 10000, arbeidsinkomen := 0,
        persoonsgebondenAftrek := 50000, inkomenAanmerkelijkBelang := 100000 }
    persoonsgebondenAftrekBox1 jaar2026 t = 10000 ∧
      persoonsgebondenAftrekAanmerkelijkBelang jaar2026 t = 40000 ∧
      verzamelinkomen jaar2026 t = 60000 ∧
      Heffingskortingen.algemeneHeffingskorting jaar2026.kortingen
        (persoon jaar2026 t).verzamelinkomen = 1178.70928 := by
  decide +kernel

/-! ## Results: box 2 tax in the assessment -/

/-- Someone with € 70.000 of dividend in box 2 and nothing else pays € 17.224,67 of box 2 tax in
2026 (art. 2.12, 4.1, 4.12). It is the example on the Belastingdienst page «Box 2: uitleg en
tarieven» of 2026, which prints € 17.224, rounded down. -/
theorem belastingAanmerkelijkBelang_dividend_70000 :
    let t : Aangifte :=
      { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0, inkomenAanmerkelijkBelang := 70000 }
    belastingAanmerkelijkBelang jaar2026 t = 17224.67 ∧
      heleEuroOmlaag (belastingAanmerkelijkBelang jaar2026 t) = 17224 := by
  decide +kernel

/-- The persoonsgebonden aftrek and an earlier loss both lower the box 2 tax, but only the aftrek
lowers the verzamelinkomen. In `verzamelinkomen_box2_voorbeeld` the tax is 24,5% of the € 60.000
left after the aftrek, € 14.700, not € 26.524,67. € 70.000 of box 2 income with a € 10.000 loss
of 2023 is also taxed as € 60.000, while the verzamelinkomen stays € 70.000 (art. 2.12, 2.18
b, 4.1, 4.49, 6.2 lid 3; 2026 figures). Model numbers, not an official example. -/
theorem belastingAanmerkelijkBelang_aftrek_en_verlies :
    let t : Aangifte :=
      { overigInkomenWerkEnWoning := 10000, arbeidsinkomen := 0,
        persoonsgebondenAftrek := 50000, inkomenAanmerkelijkBelang := 100000 }
    let u : Aangifte :=
      { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0, inkomenAanmerkelijkBelang := 70000,
        verliezenAanmerkelijkBelang := ⟨2025, 0, [⟨2023, 10000⟩]⟩ }
    belastingAanmerkelijkBelang jaar2026 t = 14700 ∧
      belastingAanmerkelijkBelang jaar2026 u = 14700 ∧ verzamelinkomen jaar2026 u = 70000 := by
  decide +kernel

/-! ## Results: home debt in box 3 -/

/-- Home debt moves to box 3 once: applying the rule a second time changes nothing (art. 2.14
lid 3 a). -/
theorem metSchuldEigenWoningInBox3_idempotent :
    a.metSchuldEigenWoningInBox3.metSchuldEigenWoningInBox3 = a.metSchuldEigenWoningInBox3 := by
  simp [Aangifte.metSchuldEigenWoningInBox3, vermogenSparenEnBeleggen, schuldEigenWoningInBox3]

/-- Moving home debt that is not eigenwoningschuld to box 3 leaves box 1 alone: the inkomen uit werk
en woning and the box 1 tax with premium stay the same (art. 2.14 lid 3 a). The box 3 income, and
with it the verzamelinkomen and the credits, can change. -/
theorem metSchuldEigenWoningInBox3_box1 :
    inkomenWerkEnWoning j a.metSchuldEigenWoningInBox3 = inkomenWerkEnWoning j a ∧
      heffingBox1 j a.metSchuldEigenWoningInBox3 = heffingBox1 j a :=
  ⟨rfl, rfl⟩

/-- Home debt that is not eigenwoningschuld changes nothing in box 3 as long as it and the other
box 3 debts together stay within the threshold (€ 3.800 in 2026): the voordeel uit sparen en
beleggen is the same as without it (art. 2.14 lid 3 a, 5.3 lid 3 f). -/
theorem voordeel_metSchuldEigenWoningInBox3_binnen_drempel
    (h : a.vermogen.schulden + schuldEigenWoningInBox3 a ≤ j.box3.schuldendrempel) :
    voordeelSparenEnBeleggen j a.metSchuldEigenWoningInBox3 = voordeelSparenEnBeleggen j a := by
  have he := schuldEigenWoningInBox3_nonneg a
  unfold voordeelSparenEnBeleggen
  refine voordeelUitSparenEnBeleggen_congr j.box3 rfl rfl ?_
  rw [schuldenInAanmerking_metSchuldEigenWoningInBox3]
  grind [Box3.schuldenInAanmerking, Box3.schuldendrempelVan, voorZoverMeerDan]

/-- A home loan of € 310.000 of which € 300.000 is eigenwoningschuld, and no other debts: € 10.000
moves to box 3 and € 6.200 of it counts after the € 3.800 threshold. With € 303.000 of loan the
€ 3.000 excess stays under the threshold and counts for nothing (art. 2.14 lid 3 a, 5.3 lid 3 f;
2026 figures). Model numbers, not an official example. -/
theorem schuldEigenWoning_drempel_voorbeeld :
    let t : Aangifte :=
      { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0,
        schuldenEigenWoning := some (310000, 300000) }
    let u : Aangifte :=
      { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0,
        schuldenEigenWoning := some (303000, 300000) }
    schuldEigenWoningInBox3 t = 10000 ∧
      Box3.schuldenInAanmerking jaar2026.box3 .zonderPartner t.metSchuldEigenWoningInBox3.vermogen
        = 6200 ∧
      Box3.schuldenInAanmerking jaar2026.box3 .zonderPartner u.metSchuldEigenWoningInBox3.vermogen
        = 0 := by
  decide +kernel

/-! ## Results: from facts to amounts -/

/-- The personal deductions do not change their own thresholds: the income those use is the same
before and after the deductions are filled in, so nothing is circular (art. 6.19, 6.20, 6.39). -/
theorem drempelinkomen_metAftrekposten
    (posten : Option PersoonsgebondenAftrek.Aftrekposten) :
    drempelinkomen j (a.metAftrekposten j posten) = drempelinkomen j a := by
  cases posten <;> rfl

/-- Old losses bring a positive box 1 income down to nil at most, never below, whatever the
business, the own home and the deductions gave (art. 3.1 lid 1, 3.150). -/
theorem metVerliezen_nooit_onder_nihil (s : Box1.Verliezen.Verliesstand)
    (hs : ∀ v ∈ s.verliezen, 0 ≤ v.bedrag) (h : 0 ≤ inkomenWerkEnWoning j a) :
    0 ≤ belastbaarInkomenWerkEnWoning j (a.metVerliezen j (some s)) ∧
      belastbaarInkomenWerkEnWoning j (a.metVerliezen j (some s)) ≤ inkomenWerkEnWoning j a :=
  Box1.Verliezen.verrekening_tot_nihil j.verliezen s (inkomenWerkEnWoning j a) h hs

/-- An ondernemer with € 60.000 of winst and 1.600 hours, € 5.000 of lijfrente premium (winst last
year € 55.000), € 1.000 of gifts and € 8.000 of old loss. The belastbare winst is € 51.332,40; the
premium fits in the jaarruimte; of the gifts € 536,676 is above 1% of € 46.332,40; the loss leaves
€ 37.795,724 to tax. Due for 2026: about € 6.677,43 (art. 3.1, 3.76, 3.79a, 3.127, 3.150, 6.39,
8.10, 8.11). Model numbers, not an official example. -/
theorem metFeiten_ondernemer_voorbeeld :
    let t : Aangifte := { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0 }
    let u := t.metFeiten jaar2026
      { onderneming := some { winst := 60000, uren := 1600 }
        premies := some
          { betaald := { lijfrente := 5000 }, inkomenVorigJaar := { winst := 55000 } }
        aftrekposten := some { giften := { andere := 1000 } }
        verliezen := some ⟨2025, [], [⟨2024, 8000⟩]⟩ }
    u.arbeidsinkomen = 60000 ∧ u.ondernemersaftrek = 1200 ∧ u.mkbWinstvrijstelling = 7467.6 ∧
      u.overigInkomenWerkEnWoning = 46332.4 ∧ u.persoonsgebondenAftrek = 536.676 ∧
      u.teVerrekenenVerliezen = 8000 ∧ verzamelinkomen jaar2026 u = 45795.724 ∧
      belastbaarInkomenWerkEnWoning jaar2026 u = 37795.724 ∧
      verschuldigd jaar2026 u = 6677.43327152 := by
  decide +kernel

/-- An ondernemer who was past the AOW age before the year: € 30.000 of winst, 1.300 hours, € 10.000
of rent from his own bv and € 2.000 of medicine costs. The zelfstandigenaftrek is halved to € 600,
12% of the rent is free, and the care costs go up by 113%, so € 3.691,3077 is above the threshold
(art. 3.76 lid 4, 3.99b, 6.19 lid 1 a, 6.20; 2026 figures). Model numbers, not an official
example. -/
theorem metFeiten_aow_voorbeeld :
    let t : Aangifte :=
      { overigInkomenWerkEnWoning := 0, arbeidsinkomen := 0, aow := .bereiktVoorHetJaar }
    let u := t.metFeiten jaar2026
      { onderneming := some { winst := 30000, uren := 1300 }
        terbeschikkingstelling := some 10000
        aftrekposten := some { zorgkosten := { medicijnen := 2000 } } }
    u.arbeidsinkomen = 30000 ∧ u.ondernemersaftrek = 600 ∧
      u.terbeschikkingstellingsvrijstelling = 1200 ∧ u.overigInkomenWerkEnWoning = 34466.2 ∧
      u.persoonsgebondenAftrek = 3691.3077 ∧ verzamelinkomen jaar2026 u = 30774.8923 := by
  decide +kernel

/-- A lijfrente premium can raise another deduction. With a wage of € 42.000 and € 2.000 of medicine
costs, a premium of € 1.000 brings the drempelinkomen from € 42.000 to € 41.000, below the limit of
€ 41.123. The care costs then go up by 40%, and their deduction from € 1.307 to € 2.123,50, so the
premium saves about € 797,86 (art. 3.1 lid 2 i, 6.19, 6.20; 2026 figures). Model numbers, not an
official example. -/
theorem lijfrentepremie_verhoogt_zorgkostenaftrek :
    let t : Aangifte := { overigInkomenWerkEnWoning := 42000, arbeidsinkomen := 42000 }
    let zorg : PersoonsgebondenAftrek.Aftrekposten := { zorgkosten := { medicijnen := 2000 } }
    let zonder := t.metFeiten jaar2026 { aftrekposten := some zorg }
    let met := t.metFeiten jaar2026
      { aftrekposten := some zorg
        premies := some
          { betaald := { lijfrente := 1000 }, inkomenVorigJaar := { loon := 42000 } } }
    zonder.persoonsgebondenAftrek = 1307 ∧ met.persoonsgebondenAftrek = 2123.5 ∧
      verschuldigd jaar2026 zonder - verschuldigd jaar2026 met = 797.85642 := by
  decide +kernel

end NlTax.Inkomstenbelasting
