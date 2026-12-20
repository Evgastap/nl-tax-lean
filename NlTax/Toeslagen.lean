import NlTax.Inkomstenbelasting
import NlTax.Toeslagen.Zorgtoeslag
import NlTax.Toeslagen.KindgebondenBudget
import NlTax.Toeslagen.Huurtoeslag
import NlTax.Toeslagen.Kinderopvangtoeslag

/-!
# Income tax and the four toeslagen together, for one household (2026)

How much a household has to spend for a year, and what one more euro of wage adds to it, once the
income tax goes up and the toeslagen go down.

In this file
* `Werknemershuishouden`: an employee with wage `x`, maybe a partner with a fixed wage, young
  children, a rent, children in childcare and savings, all the same for the whole of 2026.
* The income tax and premiums of both partners, from the whole assessment
  (`NlTax.Inkomstenbelasting.verschuldigd jaar2026`), with the IACK for the partner who earns least
  (Wet IB art. 8.14a).
* The toetsingsinkomen: the verzamelinkomen of both partners together (Awir art. 7 lid 1 and 8).
* The four toeslagen for that income, each with its wealth test: the yearly amount before rounding,
  and the award (rounded, nil below € 24, Awir art. 14).
* `besteedbaar`: both wages, minus tax and premiums, plus the awards. `overVanExtraEuro`: what one
  more euro of the claimant's wage adds to it. `besteedbaarVoorAfronding` is the same with the
  toeslagen before rounding, for statements about rates.

Left out
* Kinderbijslag (every parent gets it, whatever the income), the cost of childcare and rent
  themselves, and the contributions the employer pays (werknemersverzekeringen, Zvw).
* Changes during the year: the modules have the month rules, this file takes one situation for all
  twelve months.
* Box 3 holds only bank deposits, without debts, and partners share it half and half (Wet IB
  art. 2.17 lid 3), not in a ratio of their own choosing.
* Wet IB art. 8.11 lid 2, second sentence (the arbeidskorting is at least what the wage tax gave).
* Wet IB art. 8.9: a partner born before 1963 with little or no income can have the algemene
  heffingskorting paid out, up to € 3.115, from the tax of the other partner. Both partners here
  are under the AOW age, but a partner born in 1959 to 1962 would have more to spend than
  `besteedbaar` says.

Open legal questions: none of its own. The modules answer the ones it relies on.
-/

namespace NlTax.Toeslagen

open NlTax.Inkomstenbelasting

/-! ## The household -/

/-- A household that stays the same all of 2026. The claimant is an employee aged 21 or older and
under the AOW age, whose wage is the variable `x` of the functions below; everything else is fixed.
Wage means belastbaar loon: what is left of the gross wage after the employee's own pension
contribution.
Model choices: the partner is under the AOW age too. Both partners are insured for the Zvw and live
in the home all year. Every child is younger than 12 all year and was born before 2026, so the
kindgebonden budget has no increase for age and the IACK applies. Both parents work all year, so all
childcare hours count (Besluit kinderopvangtoeslag art. 8a). The children have no income. The
savings are bank deposits and there are no debts. -/
@[modelkeuze "huishouden dat het hele jaar gelijk blijft; loon, kinderen, huur, opvang als invoer"]
structure Werknemershuishouden where
  /-- The wage of a partner who is there all year; `none` without a partner. -/
  partner : Option Euro := none
  /-- The children younger than 12 who live in the household all year. -/
  kinderen : ℕ := 0
  /-- The rent per month (rekenhuur); 0 for a household that does not rent. -/
  huur : Euro := 0
  /-- The children in paid childcare, with their care per month (Besluit kinderopvangtoeslag). -/
  opvang : List Kinderopvangtoeslag.KindInOpvang := []
  /-- The bank deposits of the claimant and the partner together on 1 January (box 3 and the
  wealth tests). -/
  spaargeld : Euro := 0

attribute [modelkeuze "invoer: loon van de partner"] Werknemershuishouden.partner
attribute [modelkeuze "invoer: aantal kinderen jonger dan 12"] Werknemershuishouden.kinderen
attribute [artikel "Wet op de huurtoeslag" "5 lid 1"] Werknemershuishouden.huur
attribute [artikel "Besluit kinderopvangtoeslag" "2, 3"] Werknemershuishouden.opvang
attribute [artikel "Wet IB 2001" "5.2 lid 3, 5.3"] Werknemershuishouden.spaargeld

/-! ## Income tax of both partners -/

/-- The claimant's tax return for a wage `x`: the wage is all his box 1 income and his
arbeidsinkomen. The savings are in box 3: all of them without a partner, half with one. He gets the
IACK with a child and no partner, or with a partner who earns more.

Wet IB art. 2.17 lid 3: «[...] de gezamenlijke grondslag sparen en beleggen wordt geacht bij de
belastingplichtige en zijn partner voor de helft tot hun bezit te behoren [...]». With bank deposits
only, half the deposits and one heffingvrij vermogen each give each partner exactly half of the
joint grondslag of art. 5.2 lid 5.

Art. 8.14a lid 1: «De inkomensafhankelijke combinatiekorting geldt voor de belastingplichtige
indien: a. hij een arbeidsinkomen heeft dat meer bedraagt dan € 6.239; b. [...] een kind dat bij
de aanvang van het kalenderjaar de leeftijd van 12 jaar niet heeft bereikt tot hetzelfde
huishouden als de belastingplichtige behoort; en c. hij in het kalenderjaar geen partner heeft,
dan wel indien hij wel een partner heeft, hij in het kalenderjaar een lager arbeidsinkomen heeft
dan zijn partner.» Condition a needs no test here: below € 6.239 the credit is nil anyway. -/
@[artikel "Wet IB 2001" "2.17 lid 3, 3.1, 5.2 lid 5, 5.3, 8.14a lid 1"]
def aangifte (h : Werknemershuishouden) (x : Euro) : Aangifte where
  overigInkomenWerkEnWoning := x
  arbeidsinkomen := x
  vermogen := ⟨if h.partner.isSome then h.spaargeld / 2 else h.spaargeld, 0, 0⟩
  iackRecht := decide (0 < h.kinderen) &&
    (match h.partner with
     | none => true
     | some loonPartner => decide (x < loonPartner))

/-- The partner's tax return: his wage and half the savings (nothing without a partner). He gets the
IACK when he earns less than the claimant, or the same (art. 8.14a lid 1 c and lid 3).
Model choice: with equal wages the IACK goes to the partner, as if he were the elder (lid 3). -/
@[artikel "Wet IB 2001" "2.17 lid 3, 3.1, 8.14a lid 1 en 3",
  modelkeuze "bij gelijk loon geldt de partner als de oudste"]
def aangiftePartner (h : Werknemershuishouden) (x : Euro) : Aangifte where
  overigInkomenWerkEnWoning := h.partner.getD 0
  arbeidsinkomen := h.partner.getD 0
  vermogen := ⟨if h.partner.isSome then h.spaargeld / 2 else 0, 0, 0⟩
  iackRecht := decide (0 < h.kinderen) &&
    (match h.partner with
     | none => false
     | some loonPartner => decide (loonPartner ≤ x))

/-- The income tax and premie volksverzekeringen of both partners, after the credits (Wet IB
art. 2.7, 8.8). Without a partner the second term is the tax on nil, which is nil. -/
@[artikel "Wet IB 2001" "2.7, 8.8; Wfsv 9"]
def belasting (h : Werknemershuishouden) (x : Euro) : Euro :=
  verschuldigd jaar2026 (aangifte h x) + verschuldigd jaar2026 (aangiftePartner h x)

/-! ## The income and the household as the Awir sees them -/

/-- The toetsingsinkomen of the household: the verzamelinkomen of the claimant plus that of the
partner. This is `Awir.toetsingsinkomen` with an assessment and no income from abroad.

AWR art. 21 e: «indien over een kalenderjaar een aanslag [...] inkomstenbelasting is of wordt
vastgesteld: het [...] laatst bepaalde verzamelinkomen». Awir art. 7 lid 1: «[...] wordt het
toetsingsinkomen, bedoeld in artikel 8, van de belanghebbende en dat van zijn partner in
aanmerking genomen.»
Model choice: both get an assessment for 2026. Without one, AWR art. 21 e 2° takes the belastbaar
loon, which for an employee with only a wage is the same amount. -/
@[artikel "Awir" "7 lid 1, 8 lid 1; AWR 21 onderdeel e",
  modelkeuze "er is een aanslag over 2026"]
def toetsingsinkomen (h : Werknemershuishouden) (x : Euro) : Euro :=
  verzamelinkomen jaar2026 (aangifte h x)
    + if h.partner.isSome then verzamelinkomen jaar2026 (aangiftePartner h x) else 0

/-- The household in the form the Awir module takes: a partner in every month or in none, the two
incomes, and all savings as the claimant's wealth. With a partner all year the wealth tests look
only at the joint sum (Awir art. 7 lid 3), so how the savings are split does not matter. -/
@[modelkeuze "koppeling van het huishouden aan de invoer van de Awir"]
def awirHuishouden (h : Werknemershuishouden) (x : Euro) : Awir.Huishouden where
  toetsingsinkomen := verzamelinkomen jaar2026 (aangifte h x)
  toetsingsinkomenPartner := verzamelinkomen jaar2026 (aangiftePartner h x)
  partnerInMaand := fun _ => h.partner.isSome
  rendementsgrondslag := h.spaargeld

/-- The persons in the home: the claimant, the partner and the children (Wet op de huurtoeslag
art. 2 and 20 lid 2). -/
@[artikel "Wet op de huurtoeslag" "2, 20 lid 2"]
def aantalPersonen (h : Werknemershuishouden) : ℕ :=
  1 + (if h.partner.isSome then 1 else 0) + h.kinderen

/-! ## The four toeslagen for the year, before rounding -/

/-- The zorgtoeslag for the year before rounding, nil with too much wealth (Wzt art. 2 and 3). -/
@[artikel "Wet op de zorgtoeslag" "2, 3"]
def zorgtoeslagVoorAfronding (h : Werknemershuishouden) (x : Euro) : Euro :=
  if Zorgtoeslag.vermogenstoets Zorgtoeslag.p2026 (awirHuishouden h x) then
    Zorgtoeslag.zorgtoeslagJaarbedrag Zorgtoeslag.p2026 h.partner.isSome true
      (toetsingsinkomen h x)
  else 0

/-- The kindgebonden budget for the year before rounding, nil without children or with too much
wealth (Wkb art. 1 lid 4 and 2). -/
@[artikel "Wet op het kindgebonden budget" "1 lid 4, 2"]
def kindgebondenBudgetVoorAfronding (h : Werknemershuishouden) (x : Euro) : Euro :=
  if KindgebondenBudget.vermogenstoets KindgebondenBudget.p2026 (awirHuishouden h x) then
    KindgebondenBudget.kindgebondenBudgetJaarbedrag KindgebondenBudget.p2026 h.partner.isSome
      h.kinderen 0 0 (toetsingsinkomen h x)
  else 0

/-- The huurtoeslag for the year before rounding: twelve times the amount for one month, nil with
too much wealth (Awir art. 7 lid 3). The children have no income, so the rekeninkomen is the
toetsingsinkomen (Wht art. 1 i, Awir art. 7 lid 2 and 6). -/
@[artikel "Wet op de huurtoeslag" "7 lid 1, 21; Awir 7 lid 3"]
def huurtoeslagVoorAfronding (h : Werknemershuishouden) (x : Euro) : Euro :=
  if Awir.vermogenstoets Huurtoeslag.p2026.awir (awirHuishouden h x) then
    12 * Huurtoeslag.huurtoeslagInMaand Huurtoeslag.p2026 (aantalPersonen h) false h.huur
      (toetsingsinkomen h x)
  else 0

/-- The kinderopvangtoeslag for the year before rounding: the twelve months added up. There is no
wealth test. -/
@[artikel "Besluit kinderopvangtoeslag" "2, 3, 8"]
def kinderopvangtoeslagVoorAfronding (h : Werknemershuishouden) (x : Euro) : Euro :=
  Kinderopvangtoeslag.somMaandbedragen Kinderopvangtoeslag.p2026 (awirHuishouden h x)
    { kinderen := h.opvang }

/-- The four toeslagen together, before rounding. -/
@[modelkeuze "som van de vier toeslagen"]
def toeslagenVoorAfronding (h : Werknemershuishouden) (x : Euro) : Euro :=
  zorgtoeslagVoorAfronding h x + kindgebondenBudgetVoorAfronding h x + huurtoeslagVoorAfronding h x
    + kinderopvangtoeslagVoorAfronding h x

/-- The four toeslagen as awarded: each rounded to whole euros and nil below € 24 (Awir art. 14
lid 4 and 5). -/
@[artikel "Awir" "14 lid 4 en 5"]
def toeslagen (h : Werknemershuishouden) (x : Euro) : Euro :=
  Awir.tegemoetkoming (zorgtoeslagVoorAfronding h x)
    + Awir.tegemoetkoming (kindgebondenBudgetVoorAfronding h x)
    + Awir.tegemoetkoming (huurtoeslagVoorAfronding h x)
    + Awir.tegemoetkoming (kinderopvangtoeslagVoorAfronding h x)

/-! ## What is left -/

/-- What the household has to spend for the year: both wages, minus tax and premiums, plus the
toeslagen as awarded. -/
@[modelkeuze "besteedbaar inkomen: lonen min belasting plus toeslagen"]
def besteedbaar (h : Werknemershuishouden) (x : Euro) : Euro :=
  x + h.partner.getD 0 - belasting h x + toeslagen h x

/-- The same with the toeslagen before rounding, for statements about rates. -/
@[modelkeuze "besteedbaar inkomen met de toeslagen voor afronding"]
def besteedbaarVoorAfronding (h : Werknemershuishouden) (x : Euro) : Euro :=
  x + h.partner.getD 0 - belasting h x + toeslagenVoorAfronding h x

/-- What one more euro of the claimant's wage adds to what the household has to spend. -/
@[modelkeuze "het effect van één euro extra loon"]
def overVanExtraEuro (h : Werknemershuishouden) (x : Euro) : Euro :=
  besteedbaar h (x + 1) - besteedbaar h x

end NlTax.Toeslagen
