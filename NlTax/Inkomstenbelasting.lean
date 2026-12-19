import NlTax.Box1.Tarief
import NlTax.Box1.EigenWoning
import NlTax.Heffingskortingen
import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs

/-!
# The whole assessment for one taxpayer (art. 2.7, 2.18, 3.1, 6.2, 8.8)

This module puts the modules together for one taxpayer who is a resident and insured for the
whole year, has no fiscal partner whose allocation matters, and is in the year 2026:

1. box 1 income (art. 3.1): other box 1 income plus the own-home balance (afdeling 3.6 and 3.6a),
   minus the persoonsgebonden aftrek as far as box 1 can absorb it (art. 6.2 lid 1), minus
   carried-forward losses;
2. box 1 tax with the correction of art. 2.10 lid 2, plus the premie volksverzekeringen (Wfsv);
3. box 3 income (art. 5.1, 5.25) after the rest of the persoonsgebonden aftrek (art. 6.2 lid 2),
   and its tax (art. 2.13);
4. the verzamelinkomen (art. 2.18);
5. the credits (hoofdstuk 8) on the verzamelinkomen and arbeidsinkomen, capped by the total
   levy (art. 8.8), and what is due (art. 2.7 with Wfsv art. 9).

Left out here: box 2 (its income and tax are inputs), the partner allocation of art. 2.17 (the
caller passes each partner's own amounts), the payout of art. 8.9, part-year residence and
insurance, double-tax relief, te conserveren inkomen and the assessment thresholds of art. 9.4.

Added later, next to the original chain so that existing results keep their meaning:
* art. 6.2 lid 3: the persoonsgebonden aftrek that box 1 and box 3 leave reduces box 2 income;
  `verzamelinkomenMetAftrekAanmerkelijkBelang` and `verschuldigdMetAftrekAanmerkelijkBelang`
  apply it (`verzamelinkomen` and `verschuldigd` do not);
* art. 2.14 lid 3 a: home debt that is not eigenwoningschuld is a box 3 debt; the optional input
  `Aangifte.schuldenEigenWoning` and `Aangifte.metSchuldEigenWoningInBox3` move it there;
* `jaar2025`, the 2025 parameter sets of every module.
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
  /-- Tax credits. -/
  kortingen : Heffingskortingen.Parameters
  /-- Box 3 percentages, threshold, heffingvrij vermogen and rate. -/
  box3 : Box3.Parameters

attribute [modelkeuze "box 1-parameters van het jaar"] Jaar.box1
attribute [modelkeuze "eigenwoningparameters van het jaar"] Jaar.eigenWoning
attribute [modelkeuze "heffingskortingparameters van het jaar"] Jaar.kortingen
attribute [modelkeuze "box 3-parameters van het jaar"] Jaar.box3

/-- 2026, with the box 3 percentages of the statute text as it applies to 2026 today
(`Box3.p2026Wettekst`: 1,37% / 6% / 2,70%). The final 2026 bank and debt percentages were not set
on 2026-12-19; use `jaar2026Voorlopig` to match the Belastingdienst's provisional figures. -/
@[modelkeuze "parameters 2026; box 3 volgens de geldende wettekst"]
def jaar2026 : Jaar where
  box1 := Box1.jaar2026
  eigenWoning := EigenWoning.p2026
  kortingen := Heffingskortingen.p2026
  box3 := Box3.p2026Wettekst

/-- 2026 with the Belastingdienst's provisional box 3 percentages (1,28% / 6% / 2,70%). -/
@[modelkeuze "parameters 2026; box 3 met de voorlopige percentages van de Belastingdienst"]
def jaar2026Voorlopig : Jaar := { jaar2026 with box3 := Box3.p2026Voorlopig }

/-- 2025, all figures law: the 2025 tables and premium percentages (`Box1.jaar2025`), the
own-home figures of the text in force on 1 January 2025 (`EigenWoning.p2025`), the 2025 credits
(`Heffingskortingen.p2025`) and the final 2025 box 3 figures (`Box3.p2025`: 1,37% / 5,88% /
2,70%, € 57.684). For comparison with 2026; the model year is 2026. -/
@[modelkeuze "parameters 2025 van alle modules; alle cijfers zijn wet"]
def jaar2025 : Jaar where
  box1 := Box1.jaar2025
  eigenWoning := EigenWoning.p2025
  kortingen := Heffingskortingen.p2025
  box3 := Box3.p2025

/-- The AOW position as the tariff module needs it (month of reaching the AOW age), from the
AOW status the credit module uses (month and day).
Model choice: month numbers outside 1..12 are clamped, as `premieplichtAowFractie` does. -/
@[modelkeuze "omzetting AOW-status (maand en dag) naar AOW-positie (maand)"]
def aowPositie : Heffingskortingen.AowStatus → Box1.AowPositie
  | .nietBereikt => .onder
  | .bereiktIn maand _ => .bereiktInMaand ⟨min maand 12 - 1, by omega⟩
  | .bereiktVoorHetJaar => .erboven

/-- What one taxpayer brings to the assessment. Amounts that other parts of the law determine
(wages, profit, WOZ value, deductible interest, box 2) are inputs. -/
@[modelkeuze "invoer van één belastingplichtige; bedragen buiten het model zijn invoer"]
structure Aangifte where
  /-- Born before 1 January 1946 (art. 2.10a, Wfsv art. 8 lid 3). -/
  geborenVoor1946 : Bool := false
  /-- AOW status in the year. -/
  aow : Heffingskortingen.AowStatus := .nietBereikt
  /-- Box 1 income other than the own home: winst, loon, resultaat uit overige werkzaamheden,
  periodieke uitkeringen and negative items, minus uitgaven voor inkomensvoorzieningen
  (art. 3.1 lid 2 a-d, f, g, i), each after its own rules. -/
  overigInkomenWerkEnWoning : Euro
  /-- Arbeidsinkomen (art. 8.1 lid 1 e and lid 2). -/
  arbeidsinkomen : Euro
  /-- The own home, if any: WOZ value and the aftrekbare kosten of art. 3.120 for the year. -/
  eigenWoning : Option (Euro × Euro) := none
  /-- Persoonsgebonden aftrek of the year, including earlier remainders (hoofdstuk 6). -/
  persoonsgebondenAftrek : Euro := 0
  /-- Te verrekenen verliezen uit werk en woning (afdeling 3.13). -/
  teVerrekenenVerliezen : Euro := 0
  /-- Ondernemersaftrek, MKB-winstvrijstelling and their condition, terbeschikkingstellings-
  vrijstelling and its condition (art. 2.10 lid 3 a-c); all zero for an employee. -/
  ondernemersaftrek : Euro := 0
  /-- MKB-winstvrijstelling (art. 3.79a). -/
  mkbWinstvrijstelling : Euro := 0
  /-- Winst na ondernemersaftrek (condition of art. 2.10 lid 3 b). -/
  winstNaOndernemersaftrek : Euro := 0
  /-- Terbeschikkingstellingsvrijstelling (art. 3.99b). -/
  terbeschikkingstellingsvrijstelling : Euro := 0
  /-- Resultaat uit werkzaamheden (condition of art. 2.10 lid 3 c). -/
  resultaatUitWerkzaamheden : Euro := 0
  /-- Inkomen uit aanmerkelijk belang (box 2), an input. -/
  inkomenAanmerkelijkBelang : Euro := 0
  /-- Tax on box 2, an input (art. 2.12 is not modelled). -/
  belastingAanmerkelijkBelang : Euro := 0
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
attribute [artikel "Wet IB 2001" "4.12"] Aangifte.inkomenAanmerkelijkBelang
attribute [artikel "Wet IB 2001" "2.12"] Aangifte.belastingAanmerkelijkBelang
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

/-- «Verzamelinkomen is het gezamenlijke bedrag van: a. het inkomen uit werk en woning; b. het
inkomen uit aanmerkelijk belang en c. het belastbare inkomen uit sparen en beleggen, verminderd
met daarin begrepen te conserveren inkomen». Te conserveren inkomen is left out (nil). -/
@[artikel "Wet IB 2001" "2.18"]
def verzamelinkomen : Euro :=
  inkomenWerkEnWoning j a + a.inkomenAanmerkelijkBelang + belastbaarInkomenSparenEnBeleggen j a

/-- The gecombineerde inkomensheffing (art. 8.1 lid 1 b): tax on the three boxes plus the premie
volksverzekeringen, before credits. -/
@[artikel "Wet IB 2001" "8.1 lid 1 b, 2.7 lid 1"]
def gecombineerdeInkomensheffing : Euro :=
  heffingBox1 j a + a.belastingAanmerkelijkBelang + belastingSparenEnBeleggen j a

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

/-! ## Art. 6.2 lid 3: the rest of the persoonsgebonden aftrek reduces box 2 income

`verzamelinkomen` above adds the box 2 input unreduced. When the persoonsgebonden aftrek is
larger than box 1 and box 3 can absorb and there is box 2 income, the rest reduces the box 2
income (art. 6.2 lid 3, and art. 4.12 «verminderd met de persoonsgebonden aftrek»), and so the
verzamelinkomen. The definitions below do that; `verzamelinkomen`, `persoon` and `verschuldigd`
are kept as they were, so use the `…MetAftrekAanmerkelijkBelang` variants for a taxpayer with box
2 income. `Aangifte.inkomenAanmerkelijkBelang` is read as the box 2 income BEFORE the aftrek
(art. 4.12 a and b). `Aangifte.belastingAanmerkelijkBelang` stays an input: the caller computes
it on `inkomenAanmerkelijkBelangNaAftrek` (art. 2.12 and 4.1 are not modelled). -/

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
The same form as `persoonsgebondenAftrekBox1` (art. 6.2 lid 1): the rest, but no more than the
box 2 income, and nothing when that income is nil or negative. Te conserveren inkomen (lid 4) is
left out. -/
@[artikel "Wet IB 2001" "6.2 lid 3"]
def persoonsgebondenAftrekAanmerkelijkBelang : Euro :=
  min (restantPersoonsgebondenAftrek j a) (max 0 a.inkomenAanmerkelijkBelang)

/-- Inkomen uit aanmerkelijk belang after the persoonsgebonden aftrek.

Art. 4.12: «Inkomen uit aanmerkelijk belang is het gezamenlijke bedrag van: a. [...] (reguliere
voordelen), verminderd met de aftrekbare kosten en b. [...] (vervreemdingsvoordelen); verminderd
met de persoonsgebonden aftrek (hoofdstuk 6).» The box 2 input, read as the income before the
aftrek (onderdelen a and b), minus the part of art. 6.2 lid 3. -/
@[artikel "Wet IB 2001" "4.12, 6.2 lid 3"]
def inkomenAanmerkelijkBelangNaAftrek : Euro :=
  a.inkomenAanmerkelijkBelang - persoonsgebondenAftrekAanmerkelijkBelang j a

/-- The verzamelinkomen with box 2 after the persoonsgebonden aftrek.

«Verzamelinkomen is het gezamenlijke bedrag van: a. het inkomen uit werk en woning; b. het inkomen
uit aanmerkelijk belang en c. het belastbare inkomen uit sparen en beleggen, verminderd met daarin
begrepen te conserveren inkomen» (art. 2.18), with onderdeel b reduced by art. 6.2 lid 3. It
equals `verzamelinkomen` minus `persoonsgebondenAftrekAanmerkelijkBelang`
(`verzamelinkomenMetAftrekAanmerkelijkBelang_eq`). Te conserveren inkomen is left out (nil). -/
@[artikel "Wet IB 2001" "2.18, 6.2 lid 3"]
def verzamelinkomenMetAftrekAanmerkelijkBelang : Euro :=
  inkomenWerkEnWoning j a + inkomenAanmerkelijkBelangNaAftrek j a
    + belastbaarInkomenSparenEnBeleggen j a

/-- The taxpayer as the credit module sees him, with the verzamelinkomen after art. 6.2 lid 3. -/
@[modelkeuze "koppeling aan hoofdstuk 8 met het verzamelinkomen na art. 6.2 lid 3"]
def persoonMetAftrekAanmerkelijkBelang : Heffingskortingen.Persoon :=
  { persoon j a with verzamelinkomen := verzamelinkomenMetAftrekAanmerkelijkBelang j a }

/-- Income tax plus premie volksverzekeringen due, after the credits capped by art. 8.8, with the
credits computed on the verzamelinkomen after art. 6.2 lid 3. The box 2 tax is still the input
`belastingAanmerkelijkBelang`, which the caller computes on `inkomenAanmerkelijkBelangNaAftrek`. -/
@[artikel "Wet IB 2001" "2.7 lid 1 en 3, 6.2 lid 3, 8.8; Wfsv 9"]
def verschuldigdMetAftrekAanmerkelijkBelang : Euro :=
  Heffingskortingen.verschuldigd j.kortingen (persoonMetAftrekAanmerkelijkBelang j a)
    (gecombineerdeInkomensheffing j a)

/-! ## Art. 2.14 lid 3 a: home debt that is not eigenwoningschuld goes to box 3 -/

/-- The part of the debts for the own home that is not eigenwoningschuld, which counts as a box 3
debt.

«In afwijking in zoverre van het eerste en tweede lid worden: a. schulden ter zake waarvan de
renten op basis van een specifieke bepaling in hoofdstuk 3 of hoofdstuk 4 van aftrek zijn
uitgesloten en schulden die zijn aangegaan in verband met een eigen woning, doch niet behoren tot
de eigenwoningschuld, bedoeld in artikel 3.119a, in aanmerking genomen bij de bepaling van het
belastbare inkomen uit sparen en beleggen;»
The home debts minus the eigenwoningschuld, both from `Aangifte.schuldenEigenWoning`; nil without
that input. Model choice: an eigenwoningschuld above the debts (impossible by art. 3.119a lid 1,
which takes the eigenwoningschuld from those debts) gives nil, not a negative debt. The first
group of lid 3 a (debts whose interest a specific rule excludes) is not covered; the caller puts
those in `vermogen.schulden`. -/
@[artikel "Wet IB 2001" "2.14 lid 3 a",
  modelkeuze "eigenwoningschuld boven de woningschulden telt als nihil"]
def schuldEigenWoningInBox3 : Euro :=
  match a.schuldenEigenWoning with
  | none => 0
  | some (schulden, eigenwoningschuld) => voorZoverMeerDan schulden eigenwoningschuld

/-- Box 3 wealth on the peildatum with the home debt of art. 2.14 lid 3 a added to the other
debts, before the threshold of art. 5.3 lid 3 f. So the excess home debt and the other debts
share one € 3.800 threshold (`schuldenInAanmerking_metSchuldEigenWoningInBox3`). -/
@[artikel "Wet IB 2001" "2.14 lid 3 a, 5.3 lid 3"]
def vermogenSparenEnBeleggen : Box3.Vermogen :=
  { a.vermogen with schulden := a.vermogen.schulden + schuldEigenWoningInBox3 a }

/-- The return with art. 2.14 lid 3 a applied: the home debt that is not eigenwoningschuld moves
into the box 3 debts (`vermogenSparenEnBeleggen`) and the input is cleared, so applying it twice
changes nothing more (`metSchuldEigenWoningInBox3_idempotent`). Every assessment function
(`verschuldigd`, `verschuldigdMetAftrekAanmerkelijkBelang`, ...) applied to the result sees the debt
in box 3. Two inputs stay as the caller gave them: the interest on the moved debt does not belong in
the aftrekbare kosten of `eigenWoning` (art. 3.120 lid 1 a), and in the tegenbewijsregeling it is a
negative regular benefit that must already be in `werkelijkRendement` (art. 5.27 lid 2 a). -/
@[artikel "Wet IB 2001" "2.14 lid 3 a"]
def Aangifte.metSchuldEigenWoningInBox3 : Aangifte :=
  { a with vermogen := vermogenSparenEnBeleggen a, schuldenEigenWoning := none }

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

/-- The persoonsgebonden aftrek that box 1 and box 3 leave is never negative, whatever the
inputs (art. 6.2 lid 1 to 3). -/
theorem restantPersoonsgebondenAftrek_nonneg : 0 ≤ restantPersoonsgebondenAftrek j a := by
  unfold restantPersoonsgebondenAftrek persoonsgebondenAftrekSparenEnBeleggen
    belastbaarInkomenSparenEnBeleggen Box3.belastbaarInkomenSparenEnBeleggen verminderdTotNihil
  have := le_max_right 0
    (Box3.inkomenVoorPersoonsgebondenAftrek (voordeelSparenEnBeleggen j a) a.werkelijkRendement
      - (a.persoonsgebondenAftrek - persoonsgebondenAftrekBox1 j a))
  linarith

/-- Box 2 absorbs a part of the persoonsgebonden aftrek between nil and what box 1 and box 3
left (art. 6.2 lid 3). -/
theorem persoonsgebondenAftrekAanmerkelijkBelang_bounds :
    0 ≤ persoonsgebondenAftrekAanmerkelijkBelang j a ∧
      persoonsgebondenAftrekAanmerkelijkBelang j a ≤ restantPersoonsgebondenAftrek j a :=
  ⟨le_min (restantPersoonsgebondenAftrek_nonneg j a) (le_max_left _ _), min_le_left _ _⟩

/-- The verzamelinkomen after art. 6.2 lid 3 is `verzamelinkomen` minus the part of the
persoonsgebonden aftrek that box 2 absorbs (art. 2.18, 6.2 lid 3). -/
theorem verzamelinkomenMetAftrekAanmerkelijkBelang_eq :
    verzamelinkomenMetAftrekAanmerkelijkBelang j a
      = verzamelinkomen j a - persoonsgebondenAftrekAanmerkelijkBelang j a := by
  unfold verzamelinkomenMetAftrekAanmerkelijkBelang verzamelinkomen
    inkomenAanmerkelijkBelangNaAftrek
  ring

/-- Applying art. 6.2 lid 3 never raises the verzamelinkomen: `verzamelinkomen` is an upper
bound (art. 2.18, 6.2 lid 3). -/
theorem verzamelinkomenMetAftrekAanmerkelijkBelang_le :
    verzamelinkomenMetAftrekAanmerkelijkBelang j a ≤ verzamelinkomen j a := by
  rw [verzamelinkomenMetAftrekAanmerkelijkBelang_eq]
  linarith [(persoonsgebondenAftrekAanmerkelijkBelang_bounds j a).1]

/-- Without box 2 income, or when box 1 and box 3 absorb the whole persoonsgebonden aftrek, the
two verzamelinkomens agree, so `verzamelinkomen` needs no correction in those cases (art. 2.18,
6.2 lid 3). `verschuldigdMetAftrekAanmerkelijkBelang_eq_of` says the same for the tax due. -/
theorem verzamelinkomenMetAftrekAanmerkelijkBelang_eq_of
    (h : a.inkomenAanmerkelijkBelang ≤ 0 ∨ restantPersoonsgebondenAftrek j a ≤ 0) :
    verzamelinkomenMetAftrekAanmerkelijkBelang j a = verzamelinkomen j a := by
  have h0 : persoonsgebondenAftrekAanmerkelijkBelang j a = 0 := by
    have hb := persoonsgebondenAftrekAanmerkelijkBelang_bounds j a
    rcases h with h | h
    · have : persoonsgebondenAftrekAanmerkelijkBelang j a ≤ max 0 a.inkomenAanmerkelijkBelang :=
        min_le_right _ _
      rw [max_eq_left h] at this
      linarith
    · linarith
  rw [verzamelinkomenMetAftrekAanmerkelijkBelang_eq, h0, sub_zero]

/-- In the same two cases the tax due is the same with and without art. 6.2 lid 3, so `verschuldigd`
needs no correction there (art. 2.7, 6.2 lid 3, 8.8). -/
theorem verschuldigdMetAftrekAanmerkelijkBelang_eq_of
    (h : a.inkomenAanmerkelijkBelang ≤ 0 ∨ restantPersoonsgebondenAftrek j a ≤ 0) :
    verschuldigdMetAftrekAanmerkelijkBelang j a = verschuldigd j a := by
  unfold verschuldigdMetAftrekAanmerkelijkBelang persoonMetAftrekAanmerkelijkBelang verschuldigd
  rw [verzamelinkomenMetAftrekAanmerkelijkBelang_eq_of j a h]
  rfl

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
  have h1 : persoonsgebondenAftrekAanmerkelijkBelang j a = restantPersoonsgebondenAftrek j a := by
    unfold persoonsgebondenAftrekAanmerkelijkBelang
    exact min_eq_left (le_trans h (le_max_right _ _))
  rw [h1]
  unfold restantPersoonsgebondenAftrek
  ring

/-- A taxpayer with € 10.000 of box 1 income, € 100.000 of box 2 income and € 50.000 of
persoonsgebonden aftrek: box 1 absorbs € 10.000 and box 2 the other € 40.000, so the
verzamelinkomen is € 60.000. `verzamelinkomen` gives € 100.000 for the same return, and with it
an algemene heffingskorting of nil instead of € 1.178,70928 (art. 2.18, 6.2 lid 1 and 3, 8.10
lid 2; 2026 figures). Model numbers, not an official example. -/
theorem verzamelinkomen_box2_voorbeeld :
    let t : Aangifte :=
      { overigInkomenWerkEnWoning := 10000, arbeidsinkomen := 0,
        persoonsgebondenAftrek := 50000, inkomenAanmerkelijkBelang := 100000 }
    persoonsgebondenAftrekBox1 jaar2026 t = 10000 ∧
      persoonsgebondenAftrekAanmerkelijkBelang jaar2026 t = 40000 ∧
      verzamelinkomenMetAftrekAanmerkelijkBelang jaar2026 t = 60000 ∧
      verzamelinkomen jaar2026 t = 100000 ∧
      Heffingskortingen.algemeneHeffingskorting jaar2026.kortingen
        (persoonMetAftrekAanmerkelijkBelang jaar2026 t).verzamelinkomen = 1178.70928 ∧
      Heffingskortingen.algemeneHeffingskorting jaar2026.kortingen
        (persoon jaar2026 t).verzamelinkomen = 0 := by
  decide +kernel

/-! ## Art. 2.14 lid 3 a: properties -/

/-- The home debt that moves to box 3 is never negative (art. 2.14 lid 3 a). -/
theorem schuldEigenWoningInBox3_nonneg : 0 ≤ schuldEigenWoningInBox3 a := by
  unfold schuldEigenWoningInBox3
  split
  · exact le_refl 0
  · exact le_max_left _ _

/-- Without the home-debt input the box 3 wealth is unchanged (art. 2.14 lid 3 a). -/
theorem metSchuldEigenWoningInBox3_zonder (h : a.schuldenEigenWoning = none) :
    a.metSchuldEigenWoningInBox3.vermogen = a.vermogen := by
  have h0 : schuldEigenWoningInBox3 a = 0 := by simp [schuldEigenWoningInBox3, h]
  simp only [Aangifte.metSchuldEigenWoningInBox3, vermogenSparenEnBeleggen, h0, add_zero]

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

/-- The home debt that is not eigenwoningschuld and the other box 3 debts share one threshold:
the debts that count are the part of their sum above € 3.800 (€ 7.600 for partners) (art. 2.14
lid 3 a, 5.3 lid 3 f). -/
theorem schuldenInAanmerking_metSchuldEigenWoningInBox3 (s : Box3.Situatie) :
    Box3.schuldenInAanmerking j.box3 s a.metSchuldEigenWoningInBox3.vermogen
      = voorZoverMeerDan (a.vermogen.schulden + schuldEigenWoningInBox3 a)
          (Box3.schuldendrempelVan j.box3 s) :=
  rfl

/-- Box 3 depends on the wealth only through the bank balances, the other assets and the debts
that count. -/
theorem voordeelUitSparenEnBeleggen_congr (p : Box3.Parameters) {v w : Box3.Vermogen}
    (hb : v.banktegoeden = w.banktegoeden) (ho : v.overigeBezittingen = w.overigeBezittingen)
    (hs : Box3.schuldenInAanmerking p .zonderPartner v
      = Box3.schuldenInAanmerking p .zonderPartner w) :
    Box3.voordeelUitSparenEnBeleggen p v = Box3.voordeelUitSparenEnBeleggen p w := by
  simp only [Box3.voordeelUitSparenEnBeleggen, Box3.effectiefRendementspercentage,
    Box3.rendement, Box3.grondslagSparenEnBeleggen, Box3.rendementsgrondslag, hb, ho, hs]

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

end NlTax.Inkomstenbelasting
