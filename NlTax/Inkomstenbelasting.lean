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
# The whole assessment for one taxpayer (art. 2.7, 2.12, 2.18, 3.1, 4.1, 6.2, 8.8)

In this file
* `Jaar`, the parameters of every module for one year: `jaar2026` (box 3 as in the statute text),
  `jaar2026Voorlopig` (the Belastingdienst's provisional box 3 percentages) and `jaar2025`.
* `Aangifte`, the amounts of one taxpayer: resident and insured all year, no fiscal partner whose
  allocation matters. An employee fills in his wage and nothing else.
* `Feiten` and `Aangifte.metFeiten`: the facts of a business, lijfrente premiums, personal
  deductions and old losses, and the function that works out their amounts with the modules and
  fills them in.
* The assessment, step by step:
  1. box 1 income (art. 3.1): other box 1 income plus the own-home balance (afdeling 3.6 and
     3.6a), minus the persoonsgebonden aftrek as far as box 1 can absorb it (art. 6.2 lid 1),
     minus carried-forward losses;
  2. box 1 tax with the correction of art. 2.10 lid 2, plus the premie volksverzekeringen (Wfsv);
  3. box 3 income (art. 5.1, 5.25) after the rest of the persoonsgebonden aftrek (art. 6.2
     lid 2), and its tax (art. 2.13);
  4. box 2 income after what is still left of the persoonsgebonden aftrek (art. 4.12, 6.2
     lid 3), the loss set-off of the year (art. 4.1, 4.49) and the box 2 tax (art. 2.12);
  5. the verzamelinkomen (art. 2.18), with the box 2 income after the aftrek and before the
     losses;
  6. the credits (hoofdstuk 8) on the verzamelinkomen and arbeidsinkomen, capped by the total
     levy (art. 8.8), and what is due (art. 2.7 with Wfsv art. 9).
* Art. 2.14 lid 3 a: home debt that is not eigenwoningschuld moves to box 3
  (`Aangifte.metSchuldEigenWoningInBox3`).
* Results: the credit and tariff modules agree on the rates they both carry; the persoonsgebonden
  aftrek is used at most once over the three boxes; the box 2 tax of the official 2026 example;
  moving home debt to box 3 leaves box 1 alone and changes nothing while the debts stay under the
  box 3 threshold; the persoonsgebonden aftrek does not move its own thresholds; old losses never
  bring the box 1 income below nil; three returns worked out from the facts.

Inputs that stay amounts, because no module computes them
* Wages, pensions, periodic payments and the result of freelance work, and the part of them that is
  arbeidsinkomen; the winst itself (`Winst.Ondernemer.winst`).
* The room for a stakingslijfrente and the release of an oudedagsreserve (in `Premiegegevens`):
  `NlTax.Inkomensvoorzieningen` has the functions, the caller applies them.
* For a partner: his share of the joint persoonsgebonden aftrek
  (`PersoonsgebondenAftrek.toegerekendeAftrek`), because the thresholds use both incomes.

Left out
* Box 2 benefits: the caller passes the income before the aftrek (reguliere voordelen minus
  costs plus vervreemdingsvoordelen), worked out with `NlTax.Box2`, and for a partner his share
  of the joint sum (art. 2.17 lid 5 b). The belastingkorting voor verlies (art. 4.53) and the
  dividend tax as a voorheffing (art. 9.2) are not in the assessment.
* The partner allocation of art. 2.17: the caller passes each partner's own amounts.
* The payout of art. 8.9, part-year residence and insurance, double-tax relief, te conserveren
  inkomen (art. 2.18, 6.2 lid 4) and the assessment thresholds of art. 9.4.
* The first group of art. 2.14 lid 3 a (debts whose interest a specific rule excludes): the
  caller puts those in `vermogen.schulden`.

Open legal questions: none of its own. The readings it relies on are documented in the modules.
-/

namespace NlTax.Inkomstenbelasting

open NlTax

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

/-- 2026, with the box 3 percentages of the statute text as it applies to 2026 today
(`Box3.p2026Wettekst`: 1,37% / 6% / 2,70%). The final 2026 bank and debt percentages were not set
on 2026-12-19; use `jaar2026Voorlopig` to match the Belastingdienst's provisional figures. -/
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

/-- 2026 with the Belastingdienst's provisional box 3 percentages (1,28% / 6% / 2,70%). -/
@[modelkeuze "parameters 2026; box 3 met de voorlopige percentages van de Belastingdienst"]
def jaar2026Voorlopig : Jaar := { jaar2026 with box3 := Box3.p2026Voorlopig }

/-- 2025, all figures law: the 2025 tables and premium percentages (`Box1.jaar2025`), the
own-home figures of the text in force on 1 January 2025 (`EigenWoning.p2025`), the 2025 credits
(`Heffingskortingen.p2025`), the 2025 box 2 table (`Box2.p2025`: 24,5% up to € 67.804), the final
2025 box 3 figures (`Box3.p2025`: 1,37% / 5,88% / 2,70%, € 57.684) and the `p2025` of the other
box 1 modules and of hoofdstuk 6. For comparison with 2026; the model year is 2026. -/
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

/-- The AOW position as the tariff module needs it (month of reaching the AOW age), from the
AOW status the credit module uses (month and day).
Model choice: month numbers outside 1..12 are clamped, as `premieplichtAowFractie` does. -/
@[modelkeuze "omzetting AOW-status (maand en dag) naar AOW-positie (maand)"]
def aowPositie : Heffingskortingen.AowStatus → Box1.AowPositie
  | .nietBereikt => .onder
  | .bereiktIn maand _ => .bereiktInMaand ⟨min maand 12 - 1, by omega⟩
  | .bereiktVoorHetJaar => .erboven

/-- The amounts of one taxpayer that the assessment adds up. Fields with a default can be left out.

`Aangifte.metFeiten` works out the amounts of a business, lijfrente premiums, personal deductions
and old losses, and fills them in. Wages, the WOZ value, deductible interest and the box 2 benefits
are always inputs. -/
@[modelkeuze "invoer van één belastingplichtige; bedragen buiten het model zijn invoer"]
structure Aangifte where
  /-- Born before 1 January 1946 (art. 2.10a, Wfsv art. 8 lid 3). -/
  geborenVoor1946 : Bool := false
  /-- AOW status in the year. -/
  aow : Heffingskortingen.AowStatus := .nietBereikt
  /-- Box 1 income other than the own home: winst, loon, resultaat uit overige werkzaamheden,
  periodieke uitkeringen and negative items, minus uitgaven voor inkomensvoorzieningen
  (art. 3.1 lid 2 a-d, f, g, i), each after its own rules. `metFeiten` adds the winst and the
  terbeschikkingstelling and subtracts the uitgaven. -/
  overigInkomenWerkEnWoning : Euro
  /-- Arbeidsinkomen (art. 8.1 lid 1 e and lid 2). `metFeiten` adds the winst. -/
  arbeidsinkomen : Euro
  /-- The own home, if any: WOZ value and the aftrekbare kosten of art. 3.120 for the year. -/
  eigenWoning : Option (Euro × Euro) := none
  /-- Persoonsgebonden aftrek of the year, including earlier remainders (hoofdstuk 6). With
  `metFeiten`: only what earlier years left (art. 6.1 lid 1 b); it adds the items of the year. -/
  persoonsgebondenAftrek : Euro := 0
  /-- Te verrekenen verliezen uit werk en woning (afdeling 3.13). `metFeiten` fills it in from a
  loss position. -/
  teVerrekenenVerliezen : Euro := 0
  /-- Ondernemersaftrek, MKB-winstvrijstelling and their condition, terbeschikkingstellings-
  vrijstelling and its condition (art. 2.10 lid 3 a-c); all zero for an employee. `metFeiten` fills
  these five fields in. -/
  ondernemersaftrek : Euro := 0
  /-- MKB-winstvrijstelling (art. 3.79a). -/
  mkbWinstvrijstelling : Euro := 0
  /-- Winst na ondernemersaftrek (condition of art. 2.10 lid 3 b). -/
  winstNaOndernemersaftrek : Euro := 0
  /-- Terbeschikkingstellingsvrijstelling (art. 3.99b). -/
  terbeschikkingstellingsvrijstelling : Euro := 0
  /-- Resultaat uit werkzaamheden (condition of art. 2.10 lid 3 c). -/
  resultaatUitWerkzaamheden : Euro := 0
  /-- Inkomen uit aanmerkelijk belang before the persoonsgebonden aftrek: reguliere voordelen
  minus aftrekbare kosten plus vervreemdingsvoordelen (art. 4.12 a and b,
  `Box2.Voordelen.inkomenVoorPersoonsgebondenAftrek`); for a partner his share of the joint sum
  (art. 2.17 lid 5 b, `Box2.toegerekendInkomen`). Negative for a loss; nil means no box 2. -/
  inkomenAanmerkelijkBelang : Euro := 0
  /-- The box 2 loss position at the end of the year before (`Box2.Verliesstand`): that year,
  its income still open to a carry-back, and the unused losses in the order of set-off. The
  default has no losses; its year (2025) only matters for losses in the list. -/
  verliezenAanmerkelijkBelang : Box2.Verliesstand := ⟨2025, 0, []⟩
  /-- Box 3 wealth on 1 January, after exemptions. -/
  vermogen : Box3.Vermogen := ⟨0, 0, 0⟩
  /-- Actual box 3 return when the taxpayer invokes the tegenbewijsregeling (art. 5.25). -/
  werkelijkRendement : Option Euro := none
  /-- IACK applies (art. 8.14a lid 1 and 3). -/
  iackRecht : Bool := false
  /-- Wajong entitlement (art. 8.16a). -/
  wajong : Bool := false
  /-- Entitled to the single-person AOW pension (art. 8.18). -/
  alleenstaandeOuderenkortingRecht : Bool := false
  /-- For art. 2.14 lid 3 a: on the peildatum (1 January), the debts entered into in connection
  with the own home, and the part of them that is eigenwoningschuld (art. 3.119a; for a debt from
  before 2013 the bestaande eigenwoningschuld of art. 10bis.1). Only
  `Aangifte.metSchuldEigenWoningInBox3` reads this field: apply it before the assessment, or the
  part that is not eigenwoningschuld is missing from box 3. -/
  schuldenEigenWoning : Option (Euro × Euro) := none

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

/-- The own-home balance in box 1 (art. 3.1 lid 2 e minus h): belastbare inkomsten uit eigen
woning minus the aftrek wegens geen of geringe eigenwoningschuld. Nil without an own home. -/
@[artikel "Wet IB 2001" "3.1 lid 2 e en h"]
def saldoEigenWoning : Euro :=
  match a.eigenWoning with
  | none => 0
  | some (woz, kosten) => EigenWoning.saldoEigenWoning j.eigenWoning woz kosten

/-- The aftrekbare kosten of art. 3.120 (for art. 2.10 lid 3 d). Nil without an own home. -/
@[artikel "Wet IB 2001" "2.10 lid 3 d, 3.120"]
def aftrekbareKostenEigenWoning : Euro :=
  match a.eigenWoning with
  | none => 0
  | some (_, kosten) => kosten

/-- «De persoonsgebonden aftrek vermindert het inkomen uit werk en woning van het kalenderjaar,
maar niet verder dan tot nihil.» The part of the persoonsgebonden aftrek that box 1 absorbs. -/
@[artikel "Wet IB 2001" "6.2 lid 1"]
def persoonsgebondenAftrekBox1 : Euro :=
  min a.persoonsgebondenAftrek (max 0 (a.overigInkomenWerkEnWoning + saldoEigenWoning j a))

/-- Inkomen uit werk en woning (art. 3.1 lid 2), after the persoonsgebonden aftrek of art. 6.2
lid 1 and before loss set-off. This is the box 1 part of the verzamelinkomen (art. 2.18 a). -/
@[artikel "Wet IB 2001" "3.1 lid 2, 6.2 lid 1"]
def inkomenWerkEnWoning : Euro :=
  a.overigInkomenWerkEnWoning + saldoEigenWoning j a - persoonsgebondenAftrekBox1 j a

/-- «Belastbaar inkomen uit werk en woning is het inkomen uit werk en woning verminderd met de te
verrekenen verliezen uit werk en woning (afdeling 3.13).» -/
@[artikel "Wet IB 2001" "3.1 lid 1"]
def belastbaarInkomenWerkEnWoning : Euro :=
  inkomenWerkEnWoning j a - a.teVerrekenenVerliezen

/-- The grondslagverminderende posten that were deducted (art. 2.10 lid 3), for the correction
of art. 2.10 lid 2. Only the part of the persoonsgebonden aftrek that box 1 absorbed counts
(lid 3 e speaks of amounts «in aftrek gebracht» in box 1). -/
@[artikel "Wet IB 2001" "2.10 lid 3"]
def grondslagverminderendePosten : Box1.GrondslagverminderendePosten where
  ondernemersaftrek := a.ondernemersaftrek
  mkbWinstvrijstelling := a.mkbWinstvrijstelling
  winstNaOndernemersaftrek := a.winstNaOndernemersaftrek
  terbeschikkingstellingsvrijstelling := a.terbeschikkingstellingsvrijstelling
  resultaatUitWerkzaamheden := a.resultaatUitWerkzaamheden
  aftrekbareKostenEigenWoning := aftrekbareKostenEigenWoning a
  persoonsgebondenAftrek := persoonsgebondenAftrekBox1 j a

/-- Box 1 tax with the correction of art. 2.10 lid 2, plus the premie volksverzekeringen. -/
@[artikel "Wet IB 2001" "2.10; 2.10a; Wfsv 10"]
def heffingBox1 : Euro :=
  Box1.gecombineerdeHeffingBox1 j.box1 (aowPositie a.aow) a.geborenVoor1946
    (belastbaarInkomenWerkEnWoning j a)
    (Box1.somGrondslagverminderendePosten (grondslagverminderendePosten j a))

/-- The voordeel uit sparen en beleggen (art. 5.2), full year, no partner. -/
@[artikel "Wet IB 2001" "5.2"]
def voordeelSparenEnBeleggen : Euro :=
  Box3.voordeelUitSparenEnBeleggen j.box3 a.vermogen

/-- Belastbaar inkomen uit sparen en beleggen (art. 5.1 and 5.25), after the part of the
persoonsgebonden aftrek that box 1 did not absorb (art. 6.2 lid 2). -/
@[artikel "Wet IB 2001" "5.1, 5.25, 6.2 lid 2"]
def belastbaarInkomenSparenEnBeleggen : Euro :=
  Box3.belastbaarInkomenSparenEnBeleggen (voordeelSparenEnBeleggen j a) a.werkelijkRendement
    (a.persoonsgebondenAftrek - persoonsgebondenAftrekBox1 j a)

/-- Box 3 tax (art. 2.13). -/
@[artikel "Wet IB 2001" "2.13"]
def belastingSparenEnBeleggen : Euro :=
  Box3.belastingBox3 j.box3 (belastbaarInkomenSparenEnBeleggen j a)

/-! ## Box 2: the rest of the persoonsgebonden aftrek, the losses and the tax

What box 1 and box 3 cannot absorb reduces the box 2 income (art. 6.2 lid 3, art. 4.12), and so
the verzamelinkomen. `Aangifte.inkomenAanmerkelijkBelang` is the box 2 income BEFORE the aftrek.
The earlier losses then give the belastbaar inkomen (art. 4.1), taxed by the table of art. 2.12;
they do not lower the verzamelinkomen. -/

/-- The part of the persoonsgebonden aftrek that box 3 absorbs: box 3 income before the aftrek
minus the belastbaar inkomen uit sparen en beleggen after it.

«Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning van het kalenderjaar niet
vermindert, vermindert de aftrek het belastbaar inkomen uit sparen en beleggen van het jaar, maar
niet verder dan tot nihil.» -/
@[artikel "Wet IB 2001" "6.2 lid 2"]
def persoonsgebondenAftrekSparenEnBeleggen : Euro :=
  Box3.inkomenVoorPersoonsgebondenAftrek (voordeelSparenEnBeleggen j a) a.werkelijkRendement
    - belastbaarInkomenSparenEnBeleggen j a

/-- What box 1 and box 3 left of the persoonsgebonden aftrek.

«Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning en het belastbaar inkomen uit
sparen en beleggen van het kalenderjaar niet vermindert, [...]» (art. 6.2 lid 3). Never negative
(`restantPersoonsgebondenAftrek_nonneg`). -/
@[artikel "Wet IB 2001" "6.2 lid 3"]
def restantPersoonsgebondenAftrek : Euro :=
  a.persoonsgebondenAftrek - persoonsgebondenAftrekBox1 j a
    - persoonsgebondenAftrekSparenEnBeleggen j a

/-- The part of the persoonsgebonden aftrek that box 2 absorbs.

«Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning en het belastbaar inkomen uit
sparen en beleggen van het kalenderjaar niet vermindert, vermindert de aftrek het inkomen uit
aanmerkelijk belang van het jaar, maar niet verder dan tot nihil.»
The rule of the box 2 module (`Box2.persoonsgebondenAftrekBox2`) on what box 1 and box 3 left:
the rest, but no more than the box 2 income, and nothing when that income is nil or negative. -/
@[artikel "Wet IB 2001" "6.2 lid 3"]
def persoonsgebondenAftrekAanmerkelijkBelang : Euro :=
  Box2.persoonsgebondenAftrekBox2 (restantPersoonsgebondenAftrek j a) a.inkomenAanmerkelijkBelang

/-- Inkomen uit aanmerkelijk belang after the persoonsgebonden aftrek.

Art. 4.12: «Inkomen uit aanmerkelijk belang is het gezamenlijke bedrag van: a. [...] (reguliere
voordelen), verminderd met de aftrekbare kosten en b. [...] (vervreemdingsvoordelen); verminderd
met de persoonsgebonden aftrek (hoofdstuk 6).» The box 2 input, read as the income before the
aftrek (onderdelen a and b), minus the part of art. 6.2 lid 3. -/
@[artikel "Wet IB 2001" "4.12, 6.2 lid 3"]
def inkomenAanmerkelijkBelangNaAftrek : Euro :=
  a.inkomenAanmerkelijkBelang - persoonsgebondenAftrekAanmerkelijkBelang j a

/-- The loss set-off of the year (`Box2.verrekenJaar`) on the box 2 income after the aftrek.

Art. 4.49 lid 1: «Het verlies uit aanmerkelijk belang wordt verrekend met de inkomens uit
aanmerkelijk belang van het voorafgaande kalenderjaar en de zes volgende kalenderjaren.» Lid 3:
«De verrekening vindt plaats in de volgorde waarin de verliezen zijn ontstaan en de inkomens zijn
genoten.» A positive income takes the earlier losses in order; a negative one is a new loss
(art. 4.47), carried back first. `.stand` is the position for the next year; the carry-back
(`.achterwaarts`) reduces last year's assessment, not this one. -/
@[artikel "Wet IB 2001" "4.47, 4.49 lid 1 en 3"]
def verliesverrekeningAanmerkelijkBelang : Box2.Jaarverrekening :=
  Box2.verrekenJaar a.verliezenAanmerkelijkBelang (inkomenAanmerkelijkBelangNaAftrek j a)

/-- «Belastbaar inkomen uit aanmerkelijk belang is het inkomen uit aanmerkelijk belang
verminderd met de te verrekenen verliezen uit aanmerkelijk belang (afdeling 4.10).» The income
after the aftrek minus the losses used this year. -/
@[artikel "Wet IB 2001" "4.1"]
def belastbaarInkomenAanmerkelijkBelang : Euro :=
  Box2.belastbaarInkomen (inkomenAanmerkelijkBelangNaAftrek j a)
    (verliesverrekeningAanmerkelijkBelang j a).verrekend

/-- «De belasting op het belastbare inkomen uit aanmerkelijk belang (afdeling 4.1 respectievelijk
afdeling 7.3) wordt bepaald aan de hand van de volgende tabel.» The table of the year
(`Box2.belastingAanmerkelijkBelang`, nil for a belastbaar inkomen of nil or less) on the
belastbaar inkomen uit aanmerkelijk belang. -/
@[artikel "Wet IB 2001" "2.12"]
def belastingAanmerkelijkBelang : Euro :=
  Box2.belastingAanmerkelijkBelang j.box2 (belastbaarInkomenAanmerkelijkBelang j a)

/-- «Verzamelinkomen is het gezamenlijke bedrag van: a. het inkomen uit werk en woning; b. het
inkomen uit aanmerkelijk belang en c. het belastbare inkomen uit sparen en beleggen, verminderd
met daarin begrepen te conserveren inkomen». Onderdeel b is the box 2 income after the part of the
persoonsgebonden aftrek of art. 6.2 lid 3. Te conserveren inkomen is left out (nil). -/
@[artikel "Wet IB 2001" "2.18, 6.2 lid 3"]
def verzamelinkomen : Euro :=
  inkomenWerkEnWoning j a + inkomenAanmerkelijkBelangNaAftrek j a
    + belastbaarInkomenSparenEnBeleggen j a

/-- The gecombineerde inkomensheffing (art. 8.1 lid 1 b): tax on the three boxes plus the premie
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

/-- Income tax plus premie volksverzekeringen due, after the credits capped by art. 8.8.
Never negative (the payout of art. 8.9 is left out). -/
@[artikel "Wet IB 2001" "2.7 lid 1 en 3, 8.8; Wfsv 9"]
def verschuldigd : Euro :=
  Heffingskortingen.verschuldigd j.kortingen (persoon j a) (gecombineerdeInkomensheffing j a)

/-! ## Art. 2.14 lid 3 a: home debt that is not eigenwoningschuld goes to box 3 -/

/-- The part of the debts for the own home that is not eigenwoningschuld, which counts as a box 3
debt.

«In afwijking in zoverre van het eerste en tweede lid worden: a. schulden ter zake waarvan de
renten op basis van een specifieke bepaling in hoofdstuk 3 of hoofdstuk 4 van aftrek zijn
uitgesloten en schulden die zijn aangegaan in verband met een eigen woning, doch niet behoren tot
de eigenwoningschuld, bedoeld in artikel 3.119a, in aanmerking genomen bij de bepaling van het
belastbare inkomen uit sparen en beleggen;»
The home debts minus the eigenwoningschuld, both from `Aangifte.schuldenEigenWoning`; nil without
that input. The first group of lid 3 a (debts whose interest a specific rule excludes) is not
covered; the caller puts those in `vermogen.schulden`.
Model choice: an eigenwoningschuld above the debts (impossible by art. 3.119a lid 1) gives nil, not
a negative debt. -/
@[artikel "Wet IB 2001" "2.14 lid 3 a",
  modelkeuze "eigenwoningschuld boven de woningschulden telt als nihil"]
def schuldEigenWoningInBox3 : Euro :=
  match a.schuldenEigenWoning with
  | none => 0
  | some (schulden, eigenwoningschuld) => voorZoverMeerDan schulden eigenwoningschuld

/-- Box 3 wealth on the peildatum with the home debt of art. 2.14 lid 3 a added to the other
debts, before the threshold of art. 5.3 lid 3 f, so both share one € 3.800 threshold. -/
@[artikel "Wet IB 2001" "2.14 lid 3 a, 5.3 lid 3"]
def vermogenSparenEnBeleggen : Box3.Vermogen :=
  { a.vermogen with schulden := a.vermogen.schulden + schuldEigenWoningInBox3 a }

/-- The return with art. 2.14 lid 3 a applied: the home debt that is not eigenwoningschuld moves
into the box 3 debts (`vermogenSparenEnBeleggen`) and the input is cleared, so applying it twice
changes nothing more. Two inputs stay as the caller gave them: the interest on the moved debt does
not belong in the aftrekbare kosten of `eigenWoning` (art. 3.120 lid 1 a), and in the
tegenbewijsregeling it is a negative regular benefit that must already be in `werkelijkRendement`
(art. 5.27 lid 2 a). -/
@[artikel "Wet IB 2001" "2.14 lid 3 a"]
def Aangifte.metSchuldEigenWoningInBox3 : Aangifte :=
  { a with vermogen := vermogenSparenEnBeleggen a, schuldenEigenWoning := none }

/-! ## From facts to amounts

For someone with a business, lijfrente premiums, personal deductions or old losses,
`Aangifte.metFeiten` works out the amounts of `Aangifte` with the modules. It follows the order of
the statute, and each step reads only what the steps before it filled in:
1. the winst uit onderneming and the terbeschikkingstelling (art. 3.1 lid 2 a and c);
2. minus the uitgaven voor inkomensvoorzieningen (art. 3.1 lid 2 i);
3. minus the persoonsgebonden aftrek, whose thresholds use the verzamelinkomen without that aftrek
   (art. 6.1);
4. minus the losses of other years, set off against the inkomen that steps 1 to 3 give
   (art. 3.150). -/

/-- The premiums of the year, and the facts that decide how much of them can be deducted. -/
@[artikel "Wet IB 2001" "3.124 lid 1, 3.127, 3.129"]
structure Premiegegevens where
  /-- What was paid in the year, per kind of premium. -/
  betaald : Inkomensvoorzieningen.Premies
  /-- The income of the year BEFORE, which sets the jaarruimte. -/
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

/-- The AOW age is reached at the start of the calendar year, also by someone who reaches it on
1 January (Kamerstuk 32 128, nr. 3, example 4). The zelfstandigenaftrek is then halved and the care
costs go up by 113%. -/
@[artikel "Wet IB 2001" "3.76 lid 4, 6.19 lid 1 a"]
def aowBijBegin : Heffingskortingen.AowStatus → Bool
  | .nietBereikt => false
  | .bereiktIn maand dag => maand = 1 ∧ dag = 1
  | .bereiktVoorHetJaar => true

/-- Step 1, the business. The belastbare winst joins the box 1 income, and the deductions in it are
noted for the correction of art. 2.10 lid 2. The winst before those deductions joins the
arbeidsinkomen; winst as medegerechtigde does not.

Art. 3.1 lid 2: «Inkomen uit werk en woning is het gezamenlijke bedrag van: a. de belastbare winst
uit onderneming (afdeling 3.2); [...]». Art. 8.1 lid 1 e: «arbeidsinkomen: het gezamenlijke bedrag
van hetgeen door de belastingplichtige met tegenwoordige arbeid is genoten als winst uit een of meer
ondernemingen, loon en resultaat uit een of meer werkzaamheden.»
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

/-- Step 1, making assets available. The result minus the terbeschikkingstellingsvrijstelling joins
the box 1 income. It is not arbeidsinkomen: it is not earned with present labour.

Art. 3.1 lid 2 c: «het belastbare resultaat uit overige werkzaamheden (afdeling 3.4)». -/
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

/-- Step 2: the box 1 income is «verminderd met: [...] i. de uitgaven voor inkomensvoorzieningen
(afdeling 3.7)». The arbeidsinkomen stays the same. -/
@[artikel "Wet IB 2001" "3.1 lid 2 i"]
def Aangifte.metPremies : Option Premiegegevens → Aangifte
  | none => a
  | some premies =>
    { a with overigInkomenWerkEnWoning := a.overigInkomenWerkEnWoning - premies.aftrek j }

/-- «het verzamelinkomen vóór toepassing van de persoonsgebonden aftrek»: the income that the
thresholds and maxima of hoofdstuk 6 use (the Belastingdienst says drempelinkomen). It is also
before the losses of other years (art. 2.18 a). -/
@[artikel "Wet IB 2001" "6.17 lid 3, 6.19 lid 1, 6.20 lid 1, 6.39 lid 1"]
def drempelinkomen : Euro := verzamelinkomen j { a with persoonsgebondenAftrek := 0 }

/-- Step 3: the persoonsgebonden aftrek is the items of the year plus what earlier years left, which
is the amount already in the return (art. 6.1 lid 1). This person counts alone. With a partner all
year the thresholds use both incomes: compute the joint amount with `NlTax.PersoonsgebondenAftrek`
and put this person's share in the return. -/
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

/-- Step 4: the «te verrekenen verliezen uit werk en woning» of art. 3.1 lid 1, as far as this
year's income takes them. The position is that of the year before: `s.jaar` is 2025 for 2026. -/
@[artikel "Wet IB 2001" "3.1 lid 1, 3.150"]
def Aangifte.metVerliezen : Option Box1.Verliezen.Verliesstand → Aangifte
  | none => a
  | some s =>
    { a with teVerrekenenVerliezen := (verliesverrekeningWerkEnWoning j a s).verrekend }

/-- The return with the amounts of a business, lijfrente premiums, personal deductions and old
losses worked out and filled in, in the order of art. 3.1. Use it once; then
`verschuldigd j (a.metFeiten j f)` is what is due. Someone with home debt outside the
eigenwoningschuld applies `metSchuldEigenWoningInBox3` first, because the box 3 income counts for
the thresholds of step 3. -/
@[artikel "Wet IB 2001" "3.1"]
def Aangifte.metFeiten (f : Feiten) : Aangifte :=
  let metWinst :=
    (a.metOnderneming j f.onderneming).metTerbeschikkingstelling j f.terbeschikkingstelling
  let metPremies := metWinst.metPremies j f.premies
  let metAftrek := metPremies.metAftrekposten j f.aftrekposten
  metAftrek.metVerliezen j f.verliezen

/-! ## Helpers -/

/-- Without a business, premiums, personal deductions and old losses there is nothing to work out:
the return stays as it is. -/
lemma metFeiten_zonder_feiten : a.metFeiten j {} = a := rfl

/-- The persoonsgebonden aftrek that box 1 and box 3 leave is never negative (art. 6.2 lid 1
to 3). -/
lemma restantPersoonsgebondenAftrek_nonneg : 0 ≤ restantPersoonsgebondenAftrek j a := by
  unfold restantPersoonsgebondenAftrek persoonsgebondenAftrekSparenEnBeleggen
    belastbaarInkomenSparenEnBeleggen Box3.belastbaarInkomenSparenEnBeleggen verminderdTotNihil
  have := le_max_right 0
    (Box3.inkomenVoorPersoonsgebondenAftrek (voordeelSparenEnBeleggen j a) a.werkelijkRendement
      - (a.persoonsgebondenAftrek - persoonsgebondenAftrekBox1 j a))
  linarith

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
  have key : ∀ (jaar : ℕ) (l : List Box2.Verlies) (r : Euro),
      0 ≤ Box2.som (Box2.verrekenMetVerliezen jaar r l).1 := by
    intro jaar l
    induction l with
    | nil => intro r; simp [Box2.verrekenMetVerliezen, Box2.som]
    | cons v rest ih =>
      intro r
      have h1 := ih (r - min r v.bedrag)
      have h2 := ih r
      simp only [Box2.verrekenMetVerliezen]
      split_ifs <;> simp only [Box2.som, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, zero_add] at h1 h2 ⊢ <;> linarith
  unfold Box2.verrekenJaar Box2.Jaarverrekening.verrekend
  split_ifs
  · exact key _ _ _
  · simp [Box2.som]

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

/-! ## Consistency of the parameters that two modules both carry -/

/-- The first-bracket rate and premium percentages that the credit split uses (art. 8.1 lid 1 a
and c) are the ones of the 2026 tariff and premium regulations. -/
theorem jaar2026_consistent :
    jaar2026.kortingen.tariefEersteSchijf = jaar2026.box1.tarief.percentageEersteSchijf ∧
    jaar2026.kortingen.premieAow = jaar2026.box1.premies.aow ∧
    jaar2026.kortingen.premieAnw = jaar2026.box1.premies.anw ∧
    jaar2026.kortingen.premieWlz = jaar2026.box1.premies.wlz := by
  decide +kernel

/-- The same for 2025: the credit split uses the 2025 first-bracket rate (8,17%) and the 2025
premium percentages (art. 8.1 lid 1 a and c; Wfsv art. 11). -/
theorem jaar2025_consistent :
    jaar2025.kortingen.tariefEersteSchijf = jaar2025.box1.tarief.percentageEersteSchijf ∧
    jaar2025.kortingen.premieAow = jaar2025.box1.premies.aow ∧
    jaar2025.kortingen.premieAnw = jaar2025.box1.premies.anw ∧
    jaar2025.kortingen.premieWlz = jaar2025.box1.premies.wlz := by
  decide +kernel

/-! ## Art. 6.2 lid 3: properties -/

/-- Without box 2 income, or when box 1 and box 3 absorb the whole persoonsgebonden aftrek,
art. 6.2 lid 3 takes nothing from box 2 (art. 6.2 lid 3, 4.12). -/
theorem inkomenAanmerkelijkBelangNaAftrek_eq_of
    (h : a.inkomenAanmerkelijkBelang ≤ 0 ∨ restantPersoonsgebondenAftrek j a ≤ 0) :
    inkomenAanmerkelijkBelangNaAftrek j a = a.inkomenAanmerkelijkBelang := by
  have hb := persoonsgebondenAftrekAanmerkelijkBelang_bounds j a
  have h0 : persoonsgebondenAftrekAanmerkelijkBelang j a = 0 := by
    rcases h with h | h
    · exact le_antisymm ((min_le_right _ _).trans (max_eq_left h).le) hb.1
    · linarith
  rw [inkomenAanmerkelijkBelangNaAftrek, h0, sub_zero]

/-- Art. 6.2 lid 3 never raises the verzamelinkomen above the plain sum of the three boxes
(art. 2.18, 6.2 lid 3). -/
theorem verzamelinkomen_le :
    verzamelinkomen j a
      ≤ inkomenWerkEnWoning j a + a.inkomenAanmerkelijkBelang
        + belastbaarInkomenSparenEnBeleggen j a := by
  rw [verzamelinkomen_eq]
  linarith [(persoonsgebondenAftrekAanmerkelijkBelang_bounds j a).1]

/-- The persoonsgebonden aftrek is used at most once over the three boxes: what box 1, box 3 and
box 2 absorb together is at most the aftrek (art. 6.2 lid 1 to 3). -/
theorem persoonsgebondenAftrek_hoogstens_eenmaal :
    persoonsgebondenAftrekBox1 j a + persoonsgebondenAftrekSparenEnBeleggen j a
      + persoonsgebondenAftrekAanmerkelijkBelang j a ≤ a.persoonsgebondenAftrek := by
  have := (persoonsgebondenAftrekAanmerkelijkBelang_bounds j a).2
  unfold restantPersoonsgebondenAftrek at this
  linarith

/-- When the box 2 income is at least what box 1 and box 3 left, the whole persoonsgebonden
aftrek is used (art. 6.2 lid 1 to 3). -/
theorem persoonsgebondenAftrek_volledig_benut
    (h : restantPersoonsgebondenAftrek j a ≤ a.inkomenAanmerkelijkBelang) :
    persoonsgebondenAftrekBox1 j a + persoonsgebondenAftrekSparenEnBeleggen j a
      + persoonsgebondenAftrekAanmerkelijkBelang j a = a.persoonsgebondenAftrek := by
  have h1 : persoonsgebondenAftrekAanmerkelijkBelang j a = restantPersoonsgebondenAftrek j a :=
    min_eq_left (le_trans h (le_max_right _ _))
  rw [h1, restantPersoonsgebondenAftrek]
  ring

/-- A taxpayer with € 10.000 of box 1 income, € 100.000 of box 2 income and € 50.000 of
persoonsgebonden aftrek: box 1 absorbs € 10.000 and box 2 the other € 40.000, so the
verzamelinkomen is € 60.000 and the algemene heffingskorting € 1.178,70928. Without art. 6.2
lid 3 the verzamelinkomen would be € 100.000 and the credit nil (art. 2.18, 6.2 lid 1 and 3, 8.10
lid 2; 2026 figures). Model numbers, not an official example. -/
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

/-! ## Box 2 tax in the assessment: examples -/

/-- The Belastingdienst's 2026 example through the whole assessment: € 70.000 of dividend and
nothing else gives € 17.224,67 of box 2 tax; the page prints € 17.224, rounded down (art. 2.12,
4.1, 4.12; box2-testcases B01). -/
theorem belastingAanmerkelijkBelang_b01 :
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

/-! ## Art. 2.14 lid 3 a: properties -/

/-- Applying art. 2.14 lid 3 a a second time changes nothing: the home debt is moved once. -/
theorem metSchuldEigenWoningInBox3_idempotent :
    a.metSchuldEigenWoningInBox3.metSchuldEigenWoningInBox3 = a.metSchuldEigenWoningInBox3 := by
  simp [Aangifte.metSchuldEigenWoningInBox3, vermogenSparenEnBeleggen, schuldEigenWoningInBox3]

/-- Moving the home debt to box 3 does not touch box 1: the inkomen uit werk en woning and the
box 1 tax with premium stay the same (art. 2.14 lid 3 a). The box 3 income, and with it the
verzamelinkomen and the credits, can change. -/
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
  simp only [Box3.schuldenInAanmerking, Box3.schuldendrempelVan, voorZoverMeerDan]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]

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

/-! ## From facts to amounts: properties -/

/-- The persoonsgebonden aftrek does not change its own thresholds: the income they use is the same
before and after the aftrek is filled in, so nothing is circular (art. 6.19, 6.20, 6.39). -/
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
