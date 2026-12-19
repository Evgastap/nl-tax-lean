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

/-! ## Consistency of the parameters that two modules both carry -/

/-- The first-bracket rate and premium percentages that the credit split uses (art. 8.1 lid 1 a
and c) are the ones of the 2026 tariff and premium regulations. -/
theorem jaar2026_consistent :
    jaar2026.kortingen.tariefEersteSchijf = jaar2026.box1.tarief.percentageEersteSchijf ∧
    jaar2026.kortingen.premieAow = jaar2026.box1.premies.aow ∧
    jaar2026.kortingen.premieAnw = jaar2026.box1.premies.anw ∧
    jaar2026.kortingen.premieWlz = jaar2026.box1.premies.wlz := by
  decide +kernel

end NlTax.Inkomstenbelasting
