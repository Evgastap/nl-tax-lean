import NlTax.Basic

/-!
# Box 3 in 2026: the deemed return (hoofdstuk 5, afdeling 5.1, Wet IB 2001)

The voordeel uit sparen en beleggen is a deemed return: three fixed percentages applied to the
bank balances, the other assets and the debts on 1 January, scaled down by the share of wealth
above the heffingvrij vermogen (art. 5.2). The tax is 36% of it (art. 2.13).

## Which 2026 percentages

Three parameter sets exist for 2026:
* `p2026Wettekst`: the statute text that applies to 2026 today, 1,37% / 6% / 2,70%. Stcrt. 2026,
  3708 set the final percentages «voor 2025» and replaced 1,44% and 2,61% in art. 5.2 lid 2 «met
  terugwerkende kracht tot en met 1 januari 2025»; the consolidation in force since 2026-02-21
  reads 1,37% / 6% / 2,70%. The 1,37% and 2,70% are 2025 figures that stay in the text until
  art. 10.6ter lid 2 and 4 replace them with the final 2026 percentages (expected early 2027).
* `p2026WettekstPer20260101`: the same article as published on 2026-01-01, 1,44% / 6% / 2,61%
  (final 2024 percentages left in the text). Kept for history and for official examples that used it.
* `p2026Voorlopig`: what the Belastingdienst uses for the provisional 2026 assessment,
  1,28% / 6% / 2,70%. Not law; the final 2026 percentages were not yet set on 2026-12-19.
`p2025` has the final 2025 figures (1,37% / 5,88% / 2,70%, € 57.684), all law.
Only the 6% for overige bezittingen is a settled 2026 figure; the bank and debt percentages for
2026 are not known yet, so every 2026 box 3 result here depends on which set is used.

## What is left out (the caller passes values that already reflect them)
* exemptions (afdelingen 5.2 to 5.3B: green investments, cash, small life insurance, ...) and the
  defiscalisations of art. 5.4 and 5.4a: the inputs are values AFTER exemptions;
* valuation (afdeling 5.4) except the leegwaarderatio of art. 5.20 lid 3 to 5 and UB IB 2001
  art. 17a lid 1-3, 5 and 17b first sentence;
* peildatum arbitrage (art. 5.24, 2.14 lid 3): the inputs are the corrected balances;
* minor children (art. 2.15) and transparent entities (2.14a, 2.14bis): attributed values are input;
* non-residents (afdeling 7.4).

## Rounding
The law orders no rounding of any box 3 amount. All main functions are exact. The
Belastingdienst's rounding chain used in its worked examples is modelled separately
(`voordeelAfgerond`, `belastingAfgerond`) and marked as practice, not law.
-/

namespace NlTax.Box3

/-- The year-dependent figures of box 3.

Model choice: the partners' heffingvrij vermogen is not a field; it is twice
`heffingvrijVermogen` (see `heffingvrijVermogenVan`), because art. 5.2 lid 5 speaks of «het
heffingvrije vermogen van de belastingplichtige en zijn partner» and art. 5.5 gives every person
the same amount. The partners' debt threshold IS a field, because art. 5.3 lid 3 f prints it as a
separate amount (€ 7.600). -/
@[artikel "Wet IB 2001" "5.2 lid 2, 5.3 lid 3 f, 5.5, 2.13"]
structure Parameters where
  /-- The first percentage of art. 5.2 lid 2: return on banktegoeden. -/
  rendementBanktegoeden : ℚ
  /-- The second percentage of art. 5.2 lid 2: return on overige bezittingen. -/
  rendementOverigeBezittingen : ℚ
  /-- The third percentage of art. 5.2 lid 2: return on schulden. -/
  rendementSchulden : ℚ
  /-- Art. 5.3 lid 3 f, first sentence: debts count only above this amount. -/
  schuldendrempel : Euro
  /-- Art. 5.3 lid 3 f, second sentence: the threshold for full-year partners together. -/
  schuldendrempelPartners : Euro
  /-- Art. 5.5: the heffingvrij vermogen of one person. -/
  heffingvrijVermogen : Euro
  /-- Art. 2.13: the box 3 rate. -/
  tarief : ℚ

attribute [artikel "Wet IB 2001" "5.2 lid 2"] Parameters.rendementBanktegoeden
  Parameters.rendementOverigeBezittingen Parameters.rendementSchulden
attribute [artikel "Wet IB 2001" "5.3 lid 3 f"] Parameters.schuldendrempel
  Parameters.schuldendrempelPartners
attribute [artikel "Wet IB 2001" "5.5"] Parameters.heffingvrijVermogen
attribute [artikel "Wet IB 2001" "2.13"] Parameters.tarief

/-- The 2026 figures in the statute text as it applies to 2026 today.

Art. 5.2 lid 2 (consolidated text in force since 2026-02-21, Stcrt. 2026, 3708, retroactive to
2025-01-01): «Het rendement is de som van 1,37% van de waarde van de banktegoeden op de peildatum
en 6% van de waarde van de overige bezittingen op de peildatum, verminderd met 2,70% van de waarde
van de schulden op de peildatum.» Art. 5.3 lid 3 f: «... alleen in aanmerking worden genomen
voorzover de gezamenlijke waarde daarvan meer bedraagt dan € 3.800. ... voor de
belastingplichtige en zijn partner gezamenlijk op € 7.600 gesteld.» Art. 5.5: «Het heffingvrije
vermogen bedraagt € 59.357.» Art. 2.13: «... bedraagt 36%.»

Status: 1,37% and 2,70% are the final 2025 percentages. They stay in the text until the
regulation under art. 10.6ter lid 2 and 4 sets the final 2026 bank and debt percentages, with
retroactive effect, which had not happened on 2026-12-19. -/
@[artikel "Wet IB 2001" "5.2 lid 2 (Stcrt. 2026, 3708), 5.3 lid 3 f, 5.5, 2.13"]
def p2026Wettekst : Parameters where
  rendementBanktegoeden := pct 1.37
  rendementOverigeBezittingen := pct 6
  rendementSchulden := pct 2.70
  schuldendrempel := 3800
  schuldendrempelPartners := 7600
  heffingvrijVermogen := 59357
  tarief := pct 36

/-- The 2026 figures as printed in the statute text on 2026-01-01, before Stcrt. 2026, 3708.

Art. 5.2 lid 2 then read «1,44% van de waarde van de banktegoeden» and «verminderd met 2,61% van
de waarde van de schulden». These were the final 2024 percentages left in the text (Stcrt. 2025,
8295); Stcrt. 2025, 40487 only replaced 5,88% by 6%. Superseded with retroactive effect; kept so
the history is visible. -/
@[artikel "Wet IB 2001" "5.2 lid 2 (tekst per 2026-01-01, vervangen door Stcrt. 2026, 3708)"]
def p2026WettekstPer20260101 : Parameters :=
  { p2026Wettekst with
    rendementBanktegoeden := pct 1.44
    rendementSchulden := pct 2.61 }

/-- The 2026 figures the Belastingdienst uses for the provisional 2026 assessment and in its
2026 worked examples: 1,28% for banktegoeden and 2,70% for schulden; the rest as in
`p2026Wettekst`.

Belastingdienst: «Het percentage voor beleggingen en andere bezittingen staat al vast. De
percentages voor banktegoeden en schulden zijn nog voorlopig. Begin 2027 stellen we die
percentages vast.» Not law: the ministerial regulation under art. 10.6ter lid 2 and 4 for 2026 had
not been found on 2026-12-19. Use this set to reproduce the official 2026 examples. -/
@[modelkeuze "voorlopige percentages Belastingdienst 2026 voor banktegoeden en schulden; geen wettekst"]
def p2026Voorlopig : Parameters :=
  { p2026Wettekst with
    rendementBanktegoeden := pct 1.28
    rendementSchulden := pct 2.70 }

/-- The final 2025 figures, all law.

Bank and debt percentages from art. 5.2 lid 2 as amended by Stcrt. 2026, 3708 (retroactive to
2025-01-01): «1,37% van de waarde van de banktegoeden» and «2,70% van de waarde van de schulden».
The 5,88% for overige bezittingen, € 57.684 (art. 5.5), € 3.800 / € 7.600 (art. 5.3 lid 3 f) and
36% (art. 2.13) are the texts in force on 2025-01-01. -/
@[artikel "Wet IB 2001" "5.2 lid 2 (Stcrt. 2026, 3708), 5.3 lid 3 f, 5.5, 2.13 (tekst 2025)"]
def p2025 : Parameters where
  rendementBanktegoeden := pct 1.37
  rendementOverigeBezittingen := pct 5.88
  rendementSchulden := pct 2.70
  schuldendrempel := 3800
  schuldendrempelPartners := 7600
  heffingvrijVermogen := 57684
  tarief := pct 36

/-- Whether the partner rules apply.

Art. 5.2 lid 5 and 5.3 lid 3 f: «Indien de belastingplichtige het gehele kalenderjaar dezelfde
partner heeft of voor de toepassing van artikel 2.17 geacht wordt te hebben gehad, ...».
Model simplification: who is a partner (art. 1.2, 5a AWR) and the elections of art. 2.17 lid 7
and 8 are facts the caller decides. -/
@[artikel "Wet IB 2001" "5.2 lid 5, 5.3 lid 3 f"]
inductive Situatie where
  /-- No full-year partner: everyone computes alone with their own assets (art. 2.17 lid 1). -/
  | zonderPartner
  /-- A full-year partner, or deemed so under art. 2.17: one joint computation. -/
  | metPartner

/-- Wealth on the peildatum (1 January), after exemptions and valuation.

Art. 5.2 lid 2 sorts the bezittingen into banktegoeden (the exhaustive list of lid 3) and
everything else; art. 5.3 lid 3 defines schulden (and 5.2 lid 4 adds a genotsrecht on a debt whose
interest the holder pays). `schulden` is the gross amount of the debts
that art. 5.3 lid 3 a to e and lid 4 let count, BEFORE the threshold of lid 3 f.
For partners, pass the joint wealth (`Vermogen.tezamen`). -/
@[artikel "Wet IB 2001" "5.2 lid 2 en 3, 5.3"]
structure Vermogen where
  /-- Banktegoeden, art. 5.2 lid 3. -/
  banktegoeden : Euro
  /-- Overige bezittingen: every bezitting of art. 5.3 lid 2 that is not a banktegoed. -/
  overigeBezittingen : Euro
  /-- Schulden of art. 5.3 lid 3, before the threshold of lid 3 f. -/
  schulden : Euro

attribute [artikel "Wet IB 2001" "5.2 lid 3"] Vermogen.banktegoeden
attribute [artikel "Wet IB 2001" "5.2 lid 2, 5.3 lid 2"] Vermogen.overigeBezittingen
attribute [artikel "Wet IB 2001" "5.3 lid 3"] Vermogen.schulden

/-- The wealth of the taxpayer and the partner together.

Art. 5.2 lid 5, third sentence: «... wordt bij de berekening van het rendement uitgegaan van de
waarde van de banktegoeden, de waarde van de overige bezittingen en de waarde van de schulden van
de belastingplichtige en zijn partner tezamen.» -/
@[artikel "Wet IB 2001" "5.2 lid 5"]
def Vermogen.tezamen (v w : Vermogen) : Vermogen where
  banktegoeden := v.banktegoeden + w.banktegoeden
  overigeBezittingen := v.overigeBezittingen + w.overigeBezittingen
  schulden := v.schulden + w.schulden

/-- The debt threshold that applies.

Art. 5.3 lid 3 f: «verplichtingen, ... alleen in aanmerking worden genomen voorzover de
gezamenlijke waarde daarvan meer bedraagt dan € 3.800. Indien de belastingplichtige het gehele
kalenderjaar dezelfde partner heeft of voor de toepassing van artikel 2.17 geacht wordt te hebben
gehad, wordt het in de eerste volzin, onderdeel f, genoemde bedrag voor de belastingplichtige en
zijn partner gezamenlijk op € 7.600 gesteld.» -/
@[artikel "Wet IB 2001" "5.3 lid 3 f"]
def schuldendrempelVan (p : Parameters) : Situatie → Euro
  | .zonderPartner => p.schuldendrempel
  | .metPartner => p.schuldendrempelPartners

/-- The heffingvrij vermogen that applies.

Art. 5.5: «Het heffingvrije vermogen bedraagt € 59.357.» Art. 5.2 lid 5, second sentence: the
joint grondslag is the joint rendementsgrondslag «voor zover die gezamenlijke rendementsgrondslag
meer bedraagt dan het heffingvrije vermogen van de belastingplichtige en zijn partner.»
For partners this is the sum of both persons' amounts, so twice the art. 5.5 amount. -/
@[artikel "Wet IB 2001" "5.5, 5.2 lid 5"]
def heffingvrijVermogenVan (p : Parameters) : Situatie → Euro
  | .zonderPartner => p.heffingvrijVermogen
  | .metPartner => p.heffingvrijVermogen + p.heffingvrijVermogen

/-- The debts that count: the part of the debts above the threshold.

Art. 5.3 lid 3 f: debts count «alleen ... voorzover de gezamenlijke waarde daarvan meer bedraagt
dan € 3.800». The same reduced amount is used in the rendement (art. 5.2 lid 2) and in the
rendementsgrondslag (art. 5.3 lid 1), because lid 3 f limits what «schulden» are. -/
@[artikel "Wet IB 2001" "5.3 lid 3 f"]
def schuldenInAanmerking (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  voorZoverMeerDan v.schulden (schuldendrempelVan p s)

/-- The rendementsgrondslag on the peildatum.

Art. 5.3 lid 1: «De rendementsgrondslag is de waarde van de bezittingen verminderd met de waarde
van de schulden.» It can be negative. -/
@[artikel "Wet IB 2001" "5.3 lid 1"]
def rendementsgrondslag (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  v.banktegoeden + v.overigeBezittingen - schuldenInAanmerking p s v

/-- The rendement: the deemed return in euros, never negative.

Art. 5.2 lid 2, second and third sentence (text since Stcrt. 2026, 3708): «Het rendement is de som
van 1,37% van de waarde van de banktegoeden op de peildatum en 6% van de waarde van de overige
bezittingen op de peildatum, verminderd met 2,70% van de waarde van de schulden op de peildatum. Indien het ingevolge de
tweede zin berekende rendement negatief is, wordt het rendement op nihil gesteld.»
The percentages come from `p`. For partners (`metPartner`) the values are those of both together
(art. 5.2 lid 5, third sentence). -/
@[artikel "Wet IB 2001" "5.2 lid 2"]
def rendement (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  max 0 (p.rendementBanktegoeden * v.banktegoeden
      + p.rendementOverigeBezittingen * v.overigeBezittingen
      - p.rendementSchulden * schuldenInAanmerking p s v)

/-- The effective return percentage (as a fraction: 0,058 is 5,8%).

Art. 5.2 lid 2, first sentence: «Het effectieve rendementspercentage wordt gesteld op het
rendement gedeeld door de rendementsgrondslag.»
Model choice: the law does not say what this is when the rendementsgrondslag is nil or negative.
For a nil grondslag Lean's `x / 0 = 0` gives 0; for a negative grondslag the quotient is 0 or
negative. Neither matters, because then the grondslag sparen en beleggen is nil (the heffingvrij
vermogen is not negative) and so is the voordeel (`voordeelUitSparenEnBeleggen_eq_zero`). -/
@[artikel "Wet IB 2001" "5.2 lid 2"]
def effectiefRendementspercentage (p : Parameters) (s : Situatie) (v : Vermogen) : ℚ :=
  rendement p s v / rendementsgrondslag p s v

/-- The grondslag sparen en beleggen; for partners the gezamenlijke grondslag.

Art. 5.2 lid 1, second sentence: «De grondslag sparen en beleggen is de rendementsgrondslag aan het
begin van het kalenderjaar (peildatum) voor zover die rendementsgrondslag meer bedraagt dan het
heffingvrije vermogen.» Art. 5.2 lid 5, second sentence, says the same for the gezamenlijke
grondslag of partners with the heffingvrij vermogen of both. -/
@[artikel "Wet IB 2001" "5.2 lid 1, 5.2 lid 5"]
def grondslagSparenEnBeleggen (p : Parameters) (s : Situatie) (v : Vermogen) : Euro :=
  voorZoverMeerDan (rendementsgrondslag p s v) (heffingvrijVermogenVan p s)

/-- The voordeel uit sparen en beleggen of a person without a full-year partner.

Art. 5.2 lid 1, first sentence: «Het voordeel uit sparen en beleggen wordt gesteld op het product
van het effectieve rendementspercentage, bedoeld in het tweede lid, en de grondslag sparen en
beleggen.» Full year; for part-year residence apply `naarTijdsgelang`. -/
@[artikel "Wet IB 2001" "5.2 lid 1"]
def voordeelUitSparenEnBeleggen (p : Parameters) (v : Vermogen) : Euro :=
  effectiefRendementspercentage p .zonderPartner v * grondslagSparenEnBeleggen p .zonderPartner v

/-- The part of the joint grondslag a partner chose to take: `aandeel` times the joint grondslag.

Art. 2.17 lid 2: the gezamenlijke grondslag sparen en beleggen is deemed to belong to the partners
«in de onderlinge verhouding die zij daarvoor ieder jaar bij het doen van aangifte kiezen.»
`aandeel` is that ratio for this partner (between 0 and 1; the other partner has `1 - aandeel`).
Without a choice it is one half (`aandeelZonderKeuze`). -/
@[artikel "Wet IB 2001" "2.17 lid 2, 5.2 lid 5"]
def toegerekendeGrondslag (p : Parameters) (gezamenlijk : Vermogen) (aandeel : ℚ) : Euro :=
  aandeel * grondslagSparenEnBeleggen p .metPartner gezamenlijk

/-- The split when the partners chose none.

Art. 2.17 lid 3: «... de gezamenlijke grondslag sparen en beleggen wordt geacht bij de
belastingplichtige en zijn partner voor de helft tot hun bezit te behoren ... voorzover zij
daarvoor geen onderlinge verhouding hebben gekozen.» -/
@[artikel "Wet IB 2001" "2.17 lid 3"]
def aandeelZonderKeuze : ℚ := 1 / 2

/-- The voordeel uit sparen en beleggen of one full-year partner.

Art. 5.2 lid 5: «Indien de belastingplichtige het gehele kalenderjaar dezelfde partner heeft of
voor de toepassing van artikel 2.17 geacht wordt te hebben gehad, wordt bij de toepassing van het
eerste lid uitgegaan van het op grond van artikel 2.17 aan hem toegerekende gedeelte van de
gezamenlijke grondslag sparen en beleggen. ... Bij de berekening van het effectieve
rendementspercentage wordt hierbij uitgegaan van de gezamenlijke rendementsgrondslag ...»
`gezamenlijk` is the wealth of both together (`Vermogen.tezamen`); the effective percentage is
computed on it with the € 7.600 threshold and twice the heffingvrij vermogen. -/
@[artikel "Wet IB 2001" "5.2 lid 1, 5.2 lid 5"]
def voordeelUitSparenEnBeleggenPartner (p : Parameters) (gezamenlijk : Vermogen) (aandeel : ℚ) :
    Euro :=
  effectiefRendementspercentage p .metPartner gezamenlijk * toegerekendeGrondslag p gezamenlijk aandeel

/-- Proration for part-year residence.

Art. 5.2 lid 6: «Indien de belastingplichtige bij het begin van het kalenderjaar nog niet
binnenlands belastingplichtig is, of indien de binnenlandse belastingplicht gedurende het
kalenderjaar anders dan door overlijden eindigt, wordt eveneens uitgegaan van de
rendementsgrondslag aan het begin van het kalenderjaar maar wordt het voordeel uit sparen en
beleggen naar tijdsgelang herleid, waarbij gedeelten van kalendermaanden worden verwaarloosd.»
Model choice: the caller counts `heleMaanden`, the whole calendar months of tax liability; the
type `Fin 13` keeps it between 0 and 12, so the result never exceeds the full-year voordeel.
No official example for art. 5.2 lid 6 itself was found; the 2025 paper form reads the same words in
art. 7.7 lid 4 (non-residents) this way: a home sold on 23 September loses September to December,
so 8 whole months (January to August) count. Not for death: the text excludes it, so the voordeel
then counts in full. -/
@[artikel "Wet IB 2001" "5.2 lid 6"]
def naarTijdsgelang (voordeel : Euro) (heleMaanden : Fin 13) : Euro :=
  voordeel * (heleMaanden : ℕ) / 12

/-- Box 3 tax on the belastbaar inkomen uit sparen en beleggen.

Art. 2.13: «De belasting op het belastbare inkomen uit sparen en beleggen (afdeling 5.1
respectievelijk afdeling 7.4) bedraagt 36%.» The belastbaar inkomen (after the tegenbewijs choice
and the persoonsgebonden aftrek) is computed in `NlTax.Box3.belastbaarInkomenSparenEnBeleggen`. -/
@[artikel "Wet IB 2001" "2.13"]
def belastingBox3 (p : Parameters) (belastbaarInkomen : Euro) : Euro :=
  p.tarief * belastbaarInkomen

/-! ## Valuation of a let dwelling: the leegwaarderatio -/

/-- The value used when a rent of 0% or less has to be looked up in the leegwaarderatio table.

Model choice (law silent): the first row of the table of UB IB 2001 art. 17a lid 2 is for a rent of
more than 0%, so a rent of nil is in no row. We use 100%, the plain WOZ value: our reading is that a
dwelling used for no rent is not let, so that art. 5.20 lid 3 does not apply. No source confirms
this reading. -/
@[modelkeuze "huur van 0% valt in geen rij van art. 17a lid 2 UB IB 2001; gekozen: 100%, de volle WOZ-waarde"]
def leegwaarderatioZonderHuur : ℚ := 1

/-- The leegwaarderatio for a yearly rent of `huurPercentage` percent of the WOZ value
(`huurPercentage = 3.29` is 3,29%). The result is a fraction (`pct 90` is 90%).

UB IB 2001 art. 17a lid 2: «Bij een voor het enkele gebruik van de woning verschuldigde jaarlijkse
huur of pacht als percentage van de WOZ-waarde van: meer dan | maar niet meer dan | bedraagt de
leegwaarde ratio
0% | 1% | 73%
1% | 2% | 79%
2% | 3% | 84%
3% | 4% | 90%
4% | 5% | 95%
5% | – | 100%»
Rows are open on the left and closed on the right. Model choice for 0% and below:
`leegwaarderatioZonderHuur`. The table makes the value jump: one euro of rent more can raise the
value by 5% of the WOZ value. -/
@[artikel "UB IB 2001" "17a lid 2"]
def leegwaarderatio (huurPercentage : ℚ) : ℚ :=
  if huurPercentage ≤ 0 then leegwaarderatioZonderHuur
  else if huurPercentage ≤ 1 then pct 73
  else if huurPercentage ≤ 2 then pct 79
  else if huurPercentage ≤ 3 then pct 84
  else if huurPercentage ≤ 4 then pct 90
  else if huurPercentage ≤ 5 then pct 95
  else pct 100

/-- The yearly rent for the table: twelve times the monthly rent on 1 January.

UB IB 2001 art. 17a lid 3: «De jaarlijkse huur of pacht, bedoeld in het tweede lid, wordt gesteld
op twaalf maal de maandelijkse huur, onderscheidenlijk pacht, zoals die geldt aan het begin van het
kalenderjaar.» The monthly rent is the bare rent «voor het enkele gebruik van de woning» (lid 2),
without service charges. -/
@[artikel "UB IB 2001" "17a lid 3"]
def jaarhuur (maandhuur : Euro) : Euro := 12 * maandhuur

/-- The value of a ground-rent obligation: seventeen times the yearly canon.

UB IB 2001 art. 17b, first sentence: «De waarde van een erfpachtcanon als bedoeld in artikel 5.20,
vierde lid, van de wet wordt gesteld op het zeventienvoud van het jaarlijkse bedrag.»
Model simplification: the 20-fold rule of the second sentence (parts of a building under 17a lid 4)
is left out. -/
@[artikel "UB IB 2001" "17b"]
def waardeErfpachtcanon (jaarlijkseCanon : Euro) : Euro := 17 * jaarlijkseCanon

/-- The WOZ value reduced for ground rent.

Art. 5.20 lid 4: «In geval van erfpacht wordt voor de toepassing van dit artikel en de daarop
berustende bepalingen het in het eerste of tweede lid bedoelde waardegegeven verminderd met een
bij algemene maatregel van bestuur vast te stellen waarde van de erfpachtcanon.» Because the
reduction applies «voor de toepassing van dit artikel en de daarop berustende bepalingen», the
reduced value is also the WOZ value of the leegwaarderatio table (art. 17a). -/
@[artikel "Wet IB 2001" "5.20 lid 4"]
def wozNaErfpacht (woz jaarlijkseCanon : Euro) : Euro := woz - waardeErfpachtcanon jaarlijkseCanon

/-- The WOZ value of the let part of a dwelling, by floor area.

UB IB 2001 art. 17a lid 5: «Indien van een woning een gedeelte verhuurd is, wordt slechts de
WOZ-waarde van dat deel vermenigvuldigd met de leegwaarderatio. Indien de WOZ-waarde van dat deel
niet is vastgesteld, wordt deze bepaald door de totale WOZ-waarde van de woning te vermenigvuldigen
met de verhuurde vierkante meters en te delen door de totale oppervlakte van de woning.» -/
@[artikel "UB IB 2001" "17a lid 5"]
def wozVerhuurdDeel (woz verhuurdeM2 totaleM2 : ℚ) : Euro := woz * verhuurdeM2 / totaleM2

/-- The box 3 value of a dwelling let with tenant protection: WOZ value times the leegwaarderatio.

UB IB 2001 art. 17a lid 1: «De waarde, bedoeld in artikel 5.20, derde lid, van de wet, wordt
gesteld op de op grond van artikel 5.20, eerste en tweede lid, van de wet, in aanmerking te nemen
waarde (WOZ-waarde) vermenigvuldigd met de leegwaarderatio.» The rent percentage is the yearly
rent divided by 1% of the WOZ value (lid 2). Model simplification: the € 20 000 reduction of
lid 4 and the market-value cap of lid 6 are left out; pass an adjusted WOZ value if they apply. -/
@[artikel "UB IB 2001" "17a lid 1"]
def waardeVerhuurdeWoning (woz jaarhuur : Euro) : Euro :=
  woz * leegwaarderatio (jaarhuur / woz * 100)

/-- The box 3 value of a dwelling that is not an own home: the WOZ value, or WOZ times the
leegwaarderatio when it is let with tenant protection and no exception applies.

Art. 5.20 lid 3: «Indien een woning geheel of gedeeltelijk wordt verhuurd en op deze verhuur
afdeling 5 van titel 4 van Boek 7 van het Burgerlijk Wetboek van toepassing is, of ingevolge een
voor ten minste 12 jaren aangegane pachtovereenkomst wordt verpacht en op deze verpachting titel 5
van Boek 7 van het Burgerlijk Wetboek van toepassing is, wordt de waarde gesteld op een bij
algemene maatregel van bestuur vast te stellen percentage van het waardegegeven, bedoeld in het
eerste of tweede lid.» Lid 5: «Het derde lid is niet van toepassing indien sprake is van: a. een
voor bepaalde tijd aangegane huurovereenkomst als bedoeld in artikel 271 van Boek 7 van het
Burgerlijk Wetboek; of b. gelieerde partijen die een zodanige huurprijs of pachtprijs zijn
overeengekomen dat deze tussen willekeurige derden niet zou zijn overeengekomen.»
`huurbescherming` says whether the lid 3 conditions hold, `uitzondering` whether lid 5 a or b
holds; both are facts. Model simplification: this is for a dwelling let as a whole. For a partly let
dwelling («gedeeltelijk», UB IB 2001 art. 17a lid 5) the caller values the let part with
`wozVerhuurdDeel` and `waardeVerhuurdeWoning` and adds the WOZ value of the rest. -/
@[artikel "Wet IB 2001" "5.20 lid 1, 3 en 5"]
def waardeWoning (woz jaarhuur : Euro) (huurbescherming uitzondering : Bool) : Euro :=
  if huurbescherming && !uitzondering then waardeVerhuurdeWoning woz jaarhuur else woz

/-! ## Belastingdienst practice: the rounding chain of the worked examples (not law) -/

/-- Whole euros, rounded down: the Belastingdienst's rounding of income and tax «in uw voordeel».

Practice, not law: «Rond alle bedragen af op hele euro's. U mag afronden in uw voordeel.»
(toelichting C-biljet 2025). No statute orders rounding of box 3 amounts. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def euroOmlaag (x : ℚ) : ℤ := ⌊x⌋

/-- Whole euros, rounded half up («rekenkundig»), as the memoranda (MvT, MvA) print amounts.

Practice in the parliamentary examples, not law. -/
@[modelkeuze "afronding in de voorbeelden van MvT en MvA, geen wettelijke regel"]
def euroRekenkundig (x : ℚ) : ℤ := round x

/-- Cut a number off (towards minus infinity) at `decimalen` decimals.

Belastingdienst practice in the box 3 examples: the share (grondslag ÷ rendementsgrondslag × 100)
is cut off at 2 decimals (the web examples) or 3 decimals (2025 paper form: «Rond af naar beneden
op 3 cijfers achter de komma»). No statute orders this. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def afgekapt (decimalen : ℕ) (x : ℚ) : ℚ :=
  (⌊x * 10 ^ decimalen⌋ : ℚ) / 10 ^ decimalen

/-- The rendement as the Belastingdienst examples compute it: the bank and other-asset returns
each rounded down to whole euros, the debt return rounded with `schuldAfronding`.

Practice, not law. The pages are not consistent about the debt return: 2.597,40 becomes 2.598 on
the Dutch 2026 page (`Int.ceil`), 2.597 on its English version and on the 2025 page, 2.327,40
becomes 2.327 in Fiscale informatie 2026 (`Int.floor` or `round`), 2.494,80 becomes 2.495
(`Int.ceil` or `round`). So the rounding is a parameter. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def rendementAfgerond (p : Parameters) (s : Situatie) (v : Vermogen) (schuldAfronding : ℚ → ℤ) :
    ℤ :=
  max 0 (⌊p.rendementBanktegoeden * v.banktegoeden⌋
      + ⌊p.rendementOverigeBezittingen * v.overigeBezittingen⌋
      - schuldAfronding (p.rendementSchulden * schuldenInAanmerking p s v))

/-- The voordeel uit sparen en beleggen as the Belastingdienst examples compute it:
rounded rendement × (share of the grondslag / rendementsgrondslag × 100, cut off at `decimalen`
decimals) / 100, rounded down to whole euros.

Practice, not law. Algebraically the same as `voordeelUitSparenEnBeleggen` (and the partner
version) before rounding. In the official examples the rounding makes it up to € 3,40 lower; in
general the cut of the share alone can cost up to 0,01% (2 decimals) of the rendement, on top of
a few euros from the whole-euro steps. `aandeel` is 1 without a partner. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def voordeelAfgerond (p : Parameters) (s : Situatie) (v : Vermogen) (aandeel : ℚ)
    (decimalen : ℕ) (schuldAfronding : ℚ → ℤ) : ℤ :=
  ⌊(rendementAfgerond p s v schuldAfronding : ℚ)
      * afgekapt decimalen (aandeel * grondslagSparenEnBeleggen p s v / rendementsgrondslag p s v * 100)
      / 100⌋

/-- Box 3 tax on a rounded voordeel, rounded down to whole euros.

Practice, not law: the Belastingdienst rounds amounts to whole euros in the taxpayer's favour
(«Rond alle bedragen af op hele euro's. U mag afronden in uw voordeel.», toelichting C-biljet
2025). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def belastingAfgerond (p : Parameters) (voordeel : ℤ) : ℤ :=
  ⌊p.tarief * voordeel⌋

/-! ## Small facts -/

/-- If your wealth on 1 January does not exceed the heffingvrij vermogen, your deemed box 3
benefit is nil. -/
theorem voordeelUitSparenEnBeleggen_eq_zero (p : Parameters) (v : Vermogen)
    (h : rendementsgrondslag p .zonderPartner v ≤ p.heffingvrijVermogen) :
    voordeelUitSparenEnBeleggen p v = 0 := by
  have hg : grondslagSparenEnBeleggen p .zonderPartner v = 0 := by
    simp only [grondslagSparenEnBeleggen, voorZoverMeerDan, heffingvrijVermogenVan]
    exact max_eq_left (by linarith)
  simp [voordeelUitSparenEnBeleggen, hg]

/-- How partners split the joint grondslag does not change their total deemed benefit. -/
theorem voordeelPartner_som (p : Parameters) (v : Vermogen) (a : ℚ) :
    voordeelUitSparenEnBeleggenPartner p v a + voordeelUitSparenEnBeleggenPartner p v (1 - a) =
      effectiefRendementspercentage p .metPartner v * grondslagSparenEnBeleggen p .metPartner v := by
  simp only [voordeelUitSparenEnBeleggenPartner, toegerekendeGrondslag]
  ring

end NlTax.Box3
