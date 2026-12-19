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

## Exemptions, valuation and arbitrage
The main functions take a `Vermogen`: values AFTER exemptions, valuation and the peildatum
arbitrage correction. Three steps produce it from raw values:
* `naVrijstellingen` applies the exemptions with an amount: art. 5.10 a (death-cover life
  insurance, all or nothing at € 8.904 per holder), 5.10 d (cash, € 672 / € 1.344), 5.13 (green investments,
  € 26.715 / € 53.430, first off the overige bezittingen) and Invoeringswet IB 2001 onderdeel AN
  (old capital insurance, € 123.428 / € 246.856); `vrijgesteldeGroeneBeleggingen` and
  `toegerekendeGroeneVrijstelling` give the amount the korting of art. 8.19 needs (split by
  art. 2.17 lid 2);
* `waardeVerhuurdeWoningUB` values a let dwelling under UB IB 2001 art. 17a lid 1, 2, 4 and 6, with
  `waardeErfpachtcanonNietZelfstandig` for the 20-fold canon of art. 17b;
* `naPeildatumarbitrage` undoes temporary moves around 1 January (art. 5.24 lid 1 and 2).
In order: value each item, then `naVrijstellingen q s w`, then `naPeildatumarbitrage v a`, then the
main functions, e.g. `voordeelUitSparenEnBeleggen p (naPeildatumarbitrage (naVrijstellingen q s w) a)`.

## What is left out (the caller passes values that already reflect them)
* exemptions by kind (art. 5.7 to 5.9, 5.10 b, c and e, 5.16 to 5.17f) and the defiscalisations of
  art. 5.4 and 5.4a;
* valuation (afdeling 5.4) other than the WOZ rules of art. 5.20 and UB IB 2001 art. 17a and 17b;
* peildatum arbitrage between boxes (art. 2.14 lid 3);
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

/-! ## Exemptions with an amount (afdelingen 5.2 and 5.3)

The functions above take wealth after exemptions. `naVrijstellingen` turns wealth before the
exemptions with an amount into that `Vermogen`; with no exempt items it changes
nothing, so the old way of calling stays valid. -/

/-- The amounts of the box 3 exemptions that have a threshold.

Art. 5.10 a: «mits: 1°. de som van het verzekerde kapitaal uit dergelijke levensverzekeringen per
verzekerde niet meer bedraagt dan € 8.904; dan wel indien de som van het verzekerde kapitaal meer
bedraagt dan € 8.904: 2°. de som van de waarde van die rechten per persoon niet meer bedraagt dan
€ 8.904». Art. 5.10 d: «voor een bedrag van in totaal € 672 met dien verstande dat ... het genoemde
bedrag voor de belastingplichtige en zijn partner gezamenlijk op € 1.344 wordt gesteld». Art. 5.13
lid 1: «Tot de bezittingen behoren niet groene beleggingen voor een bedrag van in totaal € 26.715.
... wordt het in de eerste volzin genoemde bedrag voor de belastingplichtige en zijn partner
gezamenlijk op € 53.430 gesteld.» Art. 5.32a lid 1 and 2: «hoger is dan € 123.428» and «met dien
verstande dat daarbij een bedrag van € 246.856 wordt toegepast».
Model choice: a structure of its own next to `Parameters`, so the existing parameter sets and
everything built on them stay as they are. The partner amounts are fields because the statute
prints them. Invoeringswet IB 2001 (hoofdstuk 2, art. I, onderdeel AN) prints the same old capital
insurance amounts for the forfait: «tot een gezamenlijk bedrag van maximaal € 123 428» (lid 1) and
«gezamenlijk op € 246 856» for partners (lid 2). Neither is indexed. -/
@[artikel "Wet IB 2001" "5.10 a en d, 5.13 lid 1, 5.32a"]
structure Vrijstellingen where
  /-- Art. 5.10 a: the amount for death-cover life insurance and funeral benefits in kind. -/
  uitvaartverzekering : Euro
  /-- Art. 5.10 d, first amount: cash, chip-card money and vouchers of one person. -/
  contantGeld : Euro
  /-- Art. 5.10 d, second amount: the same for full-year partners together. -/
  contantGeldPartners : Euro
  /-- Art. 5.13 lid 1, first sentence: green investments of one person. -/
  groeneBeleggingen : Euro
  /-- Art. 5.13 lid 1, second sentence: green investments of full-year partners together. -/
  groeneBeleggingenPartners : Euro
  /-- Art. 5.32a lid 1 and Invoeringswet IB 2001 onderdeel AN lid 1: old capital insurance of one
  person. -/
  kapitaalverzekering : Euro
  /-- Art. 5.32a lid 2: the same for full-year partners together. -/
  kapitaalverzekeringPartners : Euro

attribute [artikel "Wet IB 2001" "5.10 a"] Vrijstellingen.uitvaartverzekering
attribute [artikel "Wet IB 2001" "5.10 d"] Vrijstellingen.contantGeld
  Vrijstellingen.contantGeldPartners
attribute [artikel "Wet IB 2001" "5.13 lid 1"] Vrijstellingen.groeneBeleggingen
  Vrijstellingen.groeneBeleggingenPartners
attribute [artikel "Wet IB 2001" "5.32a; Invoeringswet IB 2001 hfst. 2 art. I onderdeel AN"]
  Vrijstellingen.kapitaalverzekering
  Vrijstellingen.kapitaalverzekeringPartners

/-- The exemption amounts in the statute text in force on 2026-01-01.

Art. 5.10 a «€ 8.904», 5.10 d «€ 672» and «€ 1.344», 5.13 lid 1 «€ 26.715» and «€ 53.430»
(Stcrt. 2025, 40487), 5.32a «€ 123.428» and «€ 246.856» (Stb. 2025, 195; not indexed, and the
same as in Invoeringswet IB 2001 onderdeel AN). -/
@[artikel "Wet IB 2001" "5.10 a en d, 5.13 lid 1, 5.32a (tekst per 2026-01-01)"]
def vrijstellingen2026 : Vrijstellingen where
  uitvaartverzekering := 8904
  contantGeld := 672
  contantGeldPartners := 1344
  groeneBeleggingen := 26715
  groeneBeleggingenPartners := 53430
  kapitaalverzekering := 123428
  kapitaalverzekeringPartners := 246856

/-- The exemption amounts for 2025.

Art. 5.10 a «€ 8.769», 5.10 d «€ 661» and «€ 1.322», 5.13 lid 1 «€ 26.312» and «€ 52.624», as in
force on 2025-01-01 (Stcrt. 2024, 38492). Art. 5.32a «€ 123.428» and «€ 246.856» was added on
2025-07-19 by the Wet tegenbewijsregeling box 3 (Stb. 2025, 195), which works back to 2023-01-01;
the amounts are those of Invoeringswet IB 2001 onderdeel AN. -/
@[artikel "Wet IB 2001" "5.10 a en d, 5.13 lid 1 (tekst per 2025-01-01), 5.32a (Stb. 2025, 195)"]
def vrijstellingen2025 : Vrijstellingen where
  uitvaartverzekering := 8769
  contantGeld := 661
  contantGeldPartners := 1322
  groeneBeleggingen := 26312
  groeneBeleggingenPartners := 52624
  kapitaalverzekering := 123428
  kapitaalverzekeringPartners := 246856

/-- The cash exemption that applies.

Art. 5.10 d: «voor een bedrag van in totaal € 672 met dien verstande dat indien de
belastingplichtige gedurende het gehele kalenderjaar dezelfde partner heeft of voor de toepassing
van artikel 2.17 geacht wordt te hebben gehad, het genoemde bedrag voor de belastingplichtige en
zijn partner gezamenlijk op € 1.344 wordt gesteld». -/
@[artikel "Wet IB 2001" "5.10 d"]
def contantGeldVrijstellingVan (q : Vrijstellingen) : Situatie → Euro
  | .zonderPartner => q.contantGeld
  | .metPartner => q.contantGeldPartners

/-- The green-investment exemption that applies.

Art. 5.13 lid 1: «Indien de belastingplichtige het gehele kalenderjaar dezelfde partner heeft of
voor de toepassing van artikel 2.17 geacht wordt te hebben gehad, wordt het in de eerste volzin
genoemde bedrag voor de belastingplichtige en zijn partner gezamenlijk op € 53.430 gesteld.» -/
@[artikel "Wet IB 2001" "5.13 lid 1"]
def groeneVrijstellingVan (q : Vrijstellingen) : Situatie → Euro
  | .zonderPartner => q.groeneBeleggingen
  | .metPartner => q.groeneBeleggingenPartners

/-- The old-capital-insurance amount that applies, on the forfait side (Invoeringswet IB 2001
onderdeel AN) and in the tegenbewijsregeling (art. 5.32a).

Onderdeel AN lid 2: «... wordt het in het eerste lid genoemde bedrag voor de belastingplichtige en
zijn partner gezamenlijk op € 246 856 gesteld.» Art. 5.32a lid 2: «Ingeval de belastingplichtige
het gehele kalenderjaar dezelfde partner heeft ... wordt het eerste lid toegepast op de
gezamenlijke rechten op kapitaalsuitkeringen ... met dien verstande dat daarbij een bedrag van
€ 246.856 wordt toegepast.» -/
@[artikel "Wet IB 2001" "5.32a; Invoeringswet IB 2001 hfst. 2 art. I onderdeel AN"]
def kapitaalverzekeringVrijstellingVan (q : Vrijstellingen) : Situatie → Euro
  | .zonderPartner => q.kapitaalverzekering
  | .metPartner => q.kapitaalverzekeringPartners

/-- Rights from life insurance that pays only on death, or funeral benefits in kind, as art. 5.10 a
describes them: the insured capital and the value of the rights.

Art. 5.10 a: «rechten op kapitaalsuitkeringen of prestaties uit levensverzekering, uitsluitend
bestaande uit een kapitaalsuitkering bij overlijden van de belastingplichtige, zijn partner of een
bloed- of aanverwant, dan wel op prestaties in natura ter zake van de verzorging van een uitvaart».
One entry is the rights of one holder on one insured person: test 1° («per verzekerde») is made per
entry, test 2° («per persoon») over all entries of one holder (`uitvaartverzekeringInAanmerking`). -/
@[artikel "Wet IB 2001" "5.10 a"]
structure Uitvaartverzekering where
  /-- 1°: «de som van het verzekerde kapitaal uit dergelijke levensverzekeringen per verzekerde». -/
  verzekerdKapitaal : Euro
  /-- The value on the peildatum of the holder's rights on this insured person; 2° adds these up per
  holder. -/
  waarde : Euro

attribute [artikel "Wet IB 2001" "5.10 a, onder 1°"] Uitvaartverzekering.verzekerdKapitaal
attribute [artikel "Wet IB 2001" "5.10 a, onder 2°"] Uitvaartverzekering.waarde

/-- The value of ONE holder's death-cover insurance rights that counts as a bezitting. `houder` has
one entry per insured person.

Art. 5.10 a: «Tot de bezittingen behoren niet: a. rechten op kapitaalsuitkeringen ... mits: 1°. de
som van het verzekerde kapitaal uit dergelijke levensverzekeringen per verzekerde niet meer
bedraagt dan € 8.904; dan wel indien de som van het verzekerde kapitaal meer bedraagt dan € 8.904:
2°. de som van de waarde van die rechten per persoon niet meer bedraagt dan € 8.904».
Test 2° first: if all rights of the holder together are worth at most the amount, nothing counts.
Otherwise the rights on each insured person whose insured capital is above the amount count for
their whole value; those that meet 1° stay exempt. There is no exempt first slice, so the counted
value jumps from nil to the whole value when the total passes the amount.
Model reading: the sum of 2° covers ALL rights of the holder, also those exempt under 1°. The text
says «die rechten», and the Belastingdienst looks at the value «van al uw polissen samen» (Fiscale
informatie 2026, 13.3.5.1). Whoever reads 2° as covering only the rights that fail 1° leaves the
others out of `houder`. -/
@[artikel "Wet IB 2001" "5.10 a"]
def uitvaartverzekeringInAanmerking (q : Vrijstellingen) (houder : List Uitvaartverzekering) :
    Euro :=
  if (houder.map Uitvaartverzekering.waarde).sum ≤ q.uitvaartverzekering then 0
  else ((houder.filter (fun u => q.uitvaartverzekering < u.verzekerdKapitaal)).map
    Uitvaartverzekering.waarde).sum

/-- The part of cash, chip-card money and vouchers that counts: the part above the exemption.

Art. 5.10 d: «Tot de bezittingen behoren niet: ... d. geld, elektronisch geld in de vorm van een
chipkaart, alsmede vermogensrechten die zijn bestemd voor het doen van consumentenaankopen zoals
cadeaubonnen, voor een bedrag van in totaal € 672». For partners `contant` is the joint amount and
the exemption is € 1.344. -/
@[artikel "Wet IB 2001" "5.10 d"]
def contantGeldInAanmerking (q : Vrijstellingen) (s : Situatie) (contant : Euro) : Euro :=
  voorZoverMeerDan contant (contantGeldVrijstellingVan q s)

/-- The part of old capital insurance that counts: the part above the exemption.

Invoeringswet IB 2001, hoofdstuk 2, art. I, onderdeel AN, lid 1: «Tot de bezittingen, bedoeld in
artikel 5.3, tweede lid, van de Wet inkomstenbelasting 2001 behoren niet rechten op
kapitaalsuitkeringen uit op 14 september 1999 bestaande levensverzekeringen tot een gezamenlijk
bedrag van maximaal € 123 428.» Lid 3: «Het eerste lid is alleen van toepassing indien na 13
september 1999: a. het verzekerd kapitaal niet is verhoogd en b. de looptijd van de
levensverzekering niet is verlengd.» `waarde` is the joint value of the rights that meet lid 1 and
3 (facts); for partners together the exemption is € 246 856 (lid 2). Lid 4 ends the exemption on
14 September 2029. -/
@[artikel "Invoeringswet IB 2001" "hfst. 2 art. I onderdeel AN lid 1 tot en met 3"]
def kapitaalverzekeringInAanmerking (q : Vrijstellingen) (s : Situatie) (waarde : Euro) : Euro :=
  voorZoverMeerDan waarde (kapitaalverzekeringVrijstellingVan q s)

/-- Wealth on the peildatum BEFORE the exemptions of art. 5.10 a and d, 5.13 and Invoeringswet IB
2001 onderdeel AN, after valuation.

`banktegoeden`, `overigeBezittingen` and `schulden` are as in `Vermogen`, but without the items
listed in the other fields. For partners pass the joint wealth
(`VermogenVoorVrijstellingen.tezamen`).
Model choice for cash (art. 5.10 d): `contantGeld` holds cash, chip-card money and vouchers
together, and the part that counts is added to the banktegoeden. Art. 5.2 lid 3 c names only
«contant geld» as a banktegoed, so chip-card money and vouchers would be overige bezittingen; the
Belastingdienst counts them with cash («Ook het saldo op een chipkaart, de waarde van cadeaubonnen,
vouchers en dergelijke horen bij contant geld», Fiscale informatie 2026, 13.3.8), and the law does
not say which items the € 672 comes off first. We follow the Belastingdienst. -/
@[artikel "Wet IB 2001" "5.2 lid 2 en 3, 5.3, 5.10 a en d, 5.13"]
structure VermogenVoorVrijstellingen where
  /-- Banktegoeden (art. 5.2 lid 3) other than cash and green deposits. -/
  banktegoeden : Euro
  /-- Overige bezittingen other than the exempt kinds below. -/
  overigeBezittingen : Euro
  /-- Schulden of art. 5.3 lid 3, before the threshold of lid 3 f. -/
  schulden : Euro
  /-- Art. 5.10 d: cash, chip-card money and vouchers, all together. -/
  contantGeld : Euro := 0
  /-- Art. 5.10 a: death-cover insurance rights, one list per holder («per persoon») with one entry
  per insured person. -/
  uitvaartverzekeringen : List (List Uitvaartverzekering) := []
  /-- Invoeringswet IB 2001 onderdeel AN: old capital insurance, all together. -/
  kapitaalverzekeringen : Euro := 0
  /-- Art. 5.13 with 5.2 lid 3: green investments that are banktegoeden. -/
  groeneBanktegoeden : Euro := 0
  /-- Art. 5.13: green investments that are overige bezittingen (shares in or loans to green
  funds). -/
  groeneOverigeBezittingen : Euro := 0

attribute [artikel "Wet IB 2001" "5.2 lid 3"] VermogenVoorVrijstellingen.banktegoeden
attribute [artikel "Wet IB 2001" "5.2 lid 2, 5.3 lid 2"]
  VermogenVoorVrijstellingen.overigeBezittingen
attribute [artikel "Wet IB 2001" "5.3 lid 3"] VermogenVoorVrijstellingen.schulden
attribute [artikel "Wet IB 2001" "5.10 d"] VermogenVoorVrijstellingen.contantGeld
attribute [artikel "Wet IB 2001" "5.10 a"] VermogenVoorVrijstellingen.uitvaartverzekeringen
attribute [artikel "Invoeringswet IB 2001" "hfst. 2 art. I onderdeel AN"]
  VermogenVoorVrijstellingen.kapitaalverzekeringen
attribute [artikel "Wet IB 2001" "5.13, 5.14"] VermogenVoorVrijstellingen.groeneBanktegoeden
  VermogenVoorVrijstellingen.groeneOverigeBezittingen

/-- The wealth before exemptions of the taxpayer and the partner together.

Art. 5.2 lid 5, third sentence (the values «van de belastingplichtige en zijn partner tezamen»),
with art. 5.10 d, 5.13 lid 1 and Invoeringswet IB 2001 onderdeel AN lid 2, which apply their
partner amounts to the joint items. -/
@[artikel "Wet IB 2001" "5.2 lid 5, 5.10 d, 5.13 lid 1"]
def VermogenVoorVrijstellingen.tezamen (v w : VermogenVoorVrijstellingen) :
    VermogenVoorVrijstellingen where
  banktegoeden := v.banktegoeden + w.banktegoeden
  overigeBezittingen := v.overigeBezittingen + w.overigeBezittingen
  schulden := v.schulden + w.schulden
  contantGeld := v.contantGeld + w.contantGeld
  uitvaartverzekeringen := v.uitvaartverzekeringen ++ w.uitvaartverzekeringen
  kapitaalverzekeringen := v.kapitaalverzekeringen + w.kapitaalverzekeringen
  groeneBanktegoeden := v.groeneBanktegoeden + w.groeneBanktegoeden
  groeneOverigeBezittingen := v.groeneOverigeBezittingen + w.groeneOverigeBezittingen

/-- The exempt part of the green overige bezittingen: they take the exemption first.

Art. 5.13 lid 2: «Indien een belastingplichtige zowel groene beleggingen in de vorm van een of meer
banktegoeden als groene beleggingen in de vorm van overige bezittingen heeft, wordt het eerste lid
toegepast op die overige bezittingen en uitsluitend voor de resterende ruimte op die
banktegoeden.»
Model reading for partners: `w` is the joint wealth, so the order is applied to the couple as one.
The text speaks of «een belastingplichtige» who holds both kinds and does not say what happens when
one partner holds only green overige bezittingen and the other only green deposits. -/
@[artikel "Wet IB 2001" "5.13 lid 1 en 2"]
def groenVrijgesteldOverig (q : Vrijstellingen) (s : Situatie) (w : VermogenVoorVrijstellingen) :
    Euro :=
  min w.groeneOverigeBezittingen (groeneVrijstellingVan q s)

/-- The exempt part of the green banktegoeden: only the room the overige bezittingen left.

Art. 5.13 lid 2: «... en uitsluitend voor de resterende ruimte op die banktegoeden.» -/
@[artikel "Wet IB 2001" "5.13 lid 2"]
def groenVrijgesteldBank (q : Vrijstellingen) (s : Situatie) (w : VermogenVoorVrijstellingen) :
    Euro :=
  min w.groeneBanktegoeden (groeneVrijstellingVan q s - groenVrijgesteldOverig q s w)

/-- The amount exempted by art. 5.13 on the peildatum, the base of the korting voor groene
beleggingen.

Art. 5.13 lid 1 with lid 2; art. 8.19 lid 2: «De korting voor groene beleggingen bedraagt 0,1% van
het bedrag dat ingevolge artikel 5.13 op de peildatum is vrijgesteld.» For partners this is the
joint exempt amount (art. 8.19 lid 1, second sentence); `toegerekendeGroeneVrijstelling` splits
it. -/
@[artikel "Wet IB 2001" "5.13, 8.19 lid 2"]
def vrijgesteldeGroeneBeleggingen (q : Vrijstellingen) (s : Situatie)
    (w : VermogenVoorVrijstellingen) : Euro :=
  groenVrijgesteldOverig q s w + groenVrijgesteldBank q s w

/-- The value of the death-cover insurance rights that counts, over all holders.

Art. 5.10 a, applied per holder («per persoon»): partners each have the full amount for their own
rights, there is no joint amount as in art. 5.10 d and 5.13. -/
@[artikel "Wet IB 2001" "5.10 a"]
def uitvaartverzekeringenInAanmerking (q : Vrijstellingen) (l : List (List Uitvaartverzekering)) :
    Euro :=
  (l.map (uitvaartverzekeringInAanmerking q)).sum

/-- The wealth after the exemptions with an amount: the `Vermogen` the main functions take.

Art. 5.10 a and d, 5.13 lid 1 and 2 and Invoeringswet IB 2001 onderdeel AN say which items «behoren
niet» to the bezittingen; art. 5.2 lid 2 and 3 sort what remains into banktegoeden and overige
bezittingen. Counted cash and the green deposits left after the exemption go to the banktegoeden;
counted death-cover insurance, counted old capital insurance and the green overige bezittingen left
go to the overige bezittingen. Debts are not affected. -/
@[artikel "Wet IB 2001" "5.2 lid 2 en 3, 5.10 a en d, 5.13; Invoeringswet IB 2001 hfst. 2 art. I onderdeel AN"]
def naVrijstellingen (q : Vrijstellingen) (s : Situatie) (w : VermogenVoorVrijstellingen) :
    Vermogen where
  banktegoeden := w.banktegoeden + contantGeldInAanmerking q s w.contantGeld
    + (w.groeneBanktegoeden - groenVrijgesteldBank q s w)
  overigeBezittingen := w.overigeBezittingen
    + uitvaartverzekeringenInAanmerking q w.uitvaartverzekeringen
    + kapitaalverzekeringInAanmerking q s w.kapitaalverzekeringen
    + (w.groeneOverigeBezittingen - groenVrijgesteldOverig q s w)
  schulden := w.schulden

/-- Which partner gets which share of the joint korting voor groene beleggingen.

Art. 2.17 lid 2, second to fourth sentence: «De korting voor groene beleggingen, bedoeld in artikel
8.19, van de belastingplichtige en zijn partner wordt geacht bij hen op te komen in de verhouding
die op grond van dit artikel wordt toegepast voor de gezamenlijke grondslag sparen en beleggen.
Indien de gezamenlijke grondslag sparen en beleggen van de belastingplichtige en zijn partner nihil
bedraagt, wordt de korting in aanmerking genomen bij degene met het hoogste verzamelinkomen. Indien
het verzamelinkomen van de belastingplichtige en het verzamelinkomen van zijn partner aan elkaar
gelijk zijn en de gezamenlijke grondslag sparen en beleggen van de belastingplichtige en zijn
partner nihil bedraagt, wordt de korting in aanmerking genomen bij degene met de hoogste leeftijd.»
`aandeel` is this partner's share of the joint grondslag (the number passed to
`voordeelUitSparenEnBeleggenPartner`). `ouderDanPartner` says whether this partner is the older one
(a fact). Model simplification: the law does not say who gets the korting when both partners have
the same verzamelinkomen and the same age; then `ouderDanPartner` decides. -/
@[artikel "Wet IB 2001" "2.17 lid 2, tweede tot en met vierde volzin"]
def aandeelKortingGroeneBeleggingen (aandeel : ℚ)
    (gezamenlijkeGrondslag verzamelinkomen verzamelinkomenPartner : Euro) (ouderDanPartner : Bool) :
    ℚ :=
  if gezamenlijkeGrondslag = 0 then
    if verzamelinkomenPartner < verzamelinkomen then 1
    else if verzamelinkomen < verzamelinkomenPartner then 0
    else if ouderDanPartner then 1 else 0
  else aandeel

/-- The part of the joint exempt green amount whose korting goes to this partner: the input
`Heffingskortingen.Persoon.groeneVrijstelling` of that partner.

Art. 8.19 lid 1, second sentence: «Voor de belastingplichtige en zijn partner bij wie ingevolge
artikel 5.13 een gezamenlijke vrijstelling voor groene beleggingen in aanmerking is genomen, geldt
de korting voor de belastingplichtige en zijn partner gezamenlijk.» Art. 2.17 lid 2 splits it
(`aandeelKortingGroeneBeleggingen`). The korting is 0,1% of the amount (art. 8.19 lid 2), so
splitting the amount splits the korting in the same ratio. `gezamenlijkVrijgesteld` is
`vrijgesteldeGroeneBeleggingen q .metPartner` of the joint wealth. -/
@[artikel "Wet IB 2001" "8.19 lid 1, 2.17 lid 2"]
def toegerekendeGroeneVrijstelling (gezamenlijkVrijgesteld : Euro) (aandeel : ℚ)
    (gezamenlijkeGrondslag verzamelinkomen verzamelinkomenPartner : Euro) (ouderDanPartner : Bool) :
    Euro :=
  aandeelKortingGroeneBeleggingen aandeel gezamenlijkeGrondslag verzamelinkomen
    verzamelinkomenPartner ouderDanPartner * gezamenlijkVrijgesteld

/-! ## Peildatumarbitrage (art. 5.24) -/

/-- What the taxpayer did around the peildatum, for art. 5.24.

All values are within «een aaneengesloten periode van drie maanden die aanvangt voor en eindigt na
die peildatum». `omgezetInBanktegoeden` is the value of overige bezittingen that the taxpayer's own
acts in that period, before the peildatum, turned into banktegoeden (the sale); `aangeganeSchulden`
is the debt the taxpayer's own acts in that period, before the peildatum, added, with the money
put in the bank. `hoogsteOverigeBezittingenNa`, `laagsteBanktegoedenNa` and `laagsteSchuldenNa` are
the extreme values «op enig na die peildatum gelegen moment in die periode».
`zakelijkeOverwegingen` is true when the taxpayer «aannemelijk maakt dat aan zijn handelingen
zakelijke overwegingen ten grondslag lagen» (non-tax reasons, MvT 36204 nr. 3).
Model simplification: one answer for all the acts. If only some acts had business reasons
(«voor zover»), pass only the amounts of the other acts. -/
@[artikel "Wet IB 2001" "5.24 lid 1 en 2"]
structure Peildatumarbitrage where
  /-- Lid 1: overige bezittingen turned into banktegoeden by own acts before the peildatum. -/
  omgezetInBanktegoeden : Euro
  /-- Lid 1: the highest value of the overige bezittingen after the peildatum in the period. -/
  hoogsteOverigeBezittingenNa : Euro
  /-- Lid 1: the lowest value of the banktegoeden after the peildatum in the period. -/
  laagsteBanktegoedenNa : Euro
  /-- Lid 2: debt taken on by own acts before the peildatum, the money put in the bank. -/
  aangeganeSchulden : Euro
  /-- Lid 2: the lowest value of the schulden after the peildatum in the period. -/
  laagsteSchuldenNa : Euro
  /-- Lid 1 and 2, last sentence: the taxpayer shows business reasons. -/
  zakelijkeOverwegingen : Bool

attribute [artikel "Wet IB 2001" "5.24 lid 1"] Peildatumarbitrage.omgezetInBanktegoeden
  Peildatumarbitrage.hoogsteOverigeBezittingenNa Peildatumarbitrage.laagsteBanktegoedenNa
attribute [artikel "Wet IB 2001" "5.24 lid 2"] Peildatumarbitrage.aangeganeSchulden
  Peildatumarbitrage.laagsteSchuldenNa
attribute [artikel "Wet IB 2001" "5.24 lid 1 en 2, laatste volzin"]
  Peildatumarbitrage.zakelijkeOverwegingen

/-- The amount moved back from the banktegoeden to the overige bezittingen under art. 5.24 lid 1.

Art. 5.24 lid 1: «Indien aan het begin van het kalenderjaar (peildatum) de waarde van de overige
bezittingen ... van de belastingplichtige als gevolg van zijn handelingen lager is dan de hoogste
waarde van zijn overige bezittingen in een aaneengesloten periode van drie maanden die aanvangt
voor en eindigt na die peildatum, en tevens op die peildatum de waarde van de banktegoeden ... van
de belastingplichtige als gevolg van zijn handelingen hoger is dan de laagste waarde van zijn
banktegoeden in die periode, worden die handelingen voor de toepassing van artikel 5.2 geacht niet
te hebben plaatsgevonden, voor zover zowel de waarde van zijn overige bezittingen op enig na die
peildatum gelegen moment in die periode hoger is dan de waarde van zijn overige bezittingen op die
peildatum als de waarde van zijn banktegoeden op enig na die peildatum gelegen moment in die
periode lager is dan de waarde van zijn banktegoeden op die peildatum. De eerste zin is niet van
toepassing voor zover de belastingplichtige aannemelijk maakt dat aan zijn handelingen zakelijke
overwegingen ten grondslag lagen.»
The correction is the smallest of: what the acts moved, the rise of the overige bezittingen after
the peildatum, and the fall of the banktegoeden after the peildatum; never negative. `v` is the
wealth on the peildatum. Model reading: the cap by what the acts moved («worden die handelingen
... geacht niet te hebben plaatsgevonden») is not spelled out as a number in the text; the
Belastingdienst applies it («Verkocht u op 12 december geen € 100.000 maar € 80.000? Dan
corrigeert u beide bedragen met € 80.000», Fiscale informatie 2025, 32). The «voor zover» cap
follows the MvT example (Kamerstuk 36204 nr. 3: correction limited to € 700.000). -/
@[artikel "Wet IB 2001" "5.24 lid 1"]
def arbitrageCorrectieOverigeBezittingen (v : Vermogen) (a : Peildatumarbitrage) : Euro :=
  if a.zakelijkeOverwegingen then 0
  else max 0 (min a.omgezetInBanktegoeden
    (min (a.hoogsteOverigeBezittingenNa - v.overigeBezittingen)
      (v.banktegoeden - a.laagsteBanktegoedenNa)))

/-- The amount of debt undone under art. 5.24 lid 2.

Art. 5.24 lid 2: «Indien op de peildatum de waarde van de schulden ... van de belastingplichtige
als gevolg van zijn handelingen hoger is dan de laagste waarde van zijn schulden in een
aaneengesloten periode van drie maanden die aanvangt voor en eindigt na die peildatum, worden die
handelingen voor de toepassing van artikel 5.2 geacht niet te hebben plaatsgevonden, voor zover de
waarde van zijn schulden op enig na die peildatum gelegen moment in die periode lager is dan de
waarde van zijn schulden op die peildatum. De eerste zin is niet van toepassing voor zover de
belastingplichtige aannemelijk maakt dat aan zijn handelingen zakelijke overwegingen ten grondslag
lagen.» The correction is the smaller of the debt the acts added and the fall of the debts after
the peildatum; never negative. -/
@[artikel "Wet IB 2001" "5.24 lid 2"]
def arbitrageCorrectieSchulden (v : Vermogen) (a : Peildatumarbitrage) : Euro :=
  if a.zakelijkeOverwegingen then 0
  else max 0 (min a.aangeganeSchulden (v.schulden - a.laagsteSchuldenNa))

/-- The wealth on the peildatum as if the arbitrage acts had not taken place.

Art. 5.24 lid 1 and 2: the acts «worden ... voor de toepassing van artikel 5.2 geacht niet te
hebben plaatsgevonden». Lid 1 moves its correction from the banktegoeden back to the overige
bezittingen; lid 2 takes its correction off the schulden and off the banktegoeden.
Model reading for lid 2: the text does not say that the borrowed money leaves the banktegoeden
too. We take it out, because the act that is undone is the borrowing that put the money there: the
MvT (Kamerstuk 36204 nr. 3: «meer schulden worden aangegaan waardoor de waarde van de banktegoeden
navenant wordt verhoogd») and the Belastingdienst («vult u uw bezittingen en schulden in alsof de
transacties van vlak voor en vlak na 1 januari niet hebben plaatsgevonden», Fiscale informatie
2025, 32) describe this case. If the money went elsewhere, the caller adjusts.
Model simplification for partners: the text compares the values «van de belastingplichtige», each
partner's own. With joint wealth in `v` and `a` the couple is tested as one, which can differ when
one partner's own moves are hidden by the other's.
`v` is the wealth after exemptions (art. 5.24 speaks of the values «bedoeld in artikel 5.2, tweede lid»), and the
period values in `a` must be on the same basis. -/
@[artikel "Wet IB 2001" "5.24 lid 1 en 2"]
def naPeildatumarbitrage (v : Vermogen) (a : Peildatumarbitrage) : Vermogen where
  banktegoeden := v.banktegoeden - arbitrageCorrectieOverigeBezittingen v a
    - arbitrageCorrectieSchulden v a
  overigeBezittingen := v.overigeBezittingen + arbitrageCorrectieOverigeBezittingen v a
  schulden := v.schulden - arbitrageCorrectieSchulden v a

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
The 20-fold rule of the second and third sentence (let parts of a building under 17a lid 4) is
`waardeErfpachtcanonNietZelfstandig`. -/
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
rent divided by 1% of the WOZ value (lid 2). This function is lid 1 and 2 only; the € 20 000
reduction of lid 4 and the market-value cap of lid 6 are in `waardeVerhuurdeWoningUB`. -/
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

/-- The reduction of the WOZ value of a let dwelling that is part of a building and cannot be sold
on its own: € 20 000.

UB IB 2001 art. 17a lid 4: «Indien de woning een gedeelte van een gebouwd eigendom is als bedoeld
in artikel 16, onderdeel c, van de Wet waardering onroerende zaken, en niet als een afzonderlijke
zaak vervreemd kan worden, wordt voor de toepassing van het eerste en het tweede lid de WOZ-waarde
van die woning verlaagd met een bedrag van € 20 000.» -/
@[artikel "UB IB 2001" "17a lid 4"]
def verlagingNietZelfstandigeWoning : Euro := 20000

/-- The WOZ value used in the leegwaarderatio rules: lowered by € 20 000 when the dwelling is part
of a building and cannot be sold on its own.

UB IB 2001 art. 17a lid 4 (see `verlagingNietZelfstandigeWoning`). The lowered value is used both
for the rent percentage of lid 2 and as the value multiplied by the ratio in lid 1.
`nietZelfstandigVervreemdbaar` says whether the conditions of lid 4 hold (a fact). -/
@[artikel "UB IB 2001" "17a lid 4"]
def wozVoorLeegwaarderatio (woz : Euro) (nietZelfstandigVervreemdbaar : Bool) : Euro :=
  if nietZelfstandigVervreemdbaar then woz - verlagingNietZelfstandigeWoning else woz

/-- The market-value cap: when the table value is at least 10% above the market value in let state,
the market value counts.

UB IB 2001 art. 17a lid 6: «Indien de waarde, bedoeld in het eerste lid, ten minste 10% hoger is
dan de waarde in het economische verkeer van de woning in verhuurde of verpachte staat op de
waardepeildatum, bedoeld in artikel 18 van de Wet waardering onroerende zaken, wordt, in afwijking
van het eerste lid, voor de toepassing van artikel 5.20, derde lid, van de wet uitgegaan van die
waarde in het economische verkeer.»
`waarde` is the value of lid 1 (WOZ value times the leegwaarderatio). `waardeInVerhuurdeStaat` is
`some m` when the taxpayer shows the market value `m` in let state on the waardepeildatum, `none`
otherwise. «ten minste 10% hoger» is `waarde ≥ m + 10% · m`. The rule is a cliff: just above the
boundary the table value counts in full, at the boundary the market value, which is 10/11 of it.
The Belastingdienst words the test differently («10% of meer lager is dan de berekening volgens
bovenstaande tabel», Fiscale informatie 2026, 13.3.2.5), which is `m ≤ 90% · waarde`; that is
stricter than the statute for `90% · waarde < m ≤ waarde / 1,1`. We follow the statute. -/
@[artikel "UB IB 2001" "17a lid 6"]
def marktwaardeplafond (waarde : Euro) (waardeInVerhuurdeStaat : Option Euro) : Euro :=
  match waardeInVerhuurdeStaat with
  | none => waarde
  | some m => if m + pct 10 * m ≤ waarde then m else waarde

/-- The box 3 value of a dwelling let with tenant protection, under all of UB IB 2001 art. 17a
except lid 5.

Art. 17a lid 1 and 2 (`waardeVerhuurdeWoning`) on the WOZ value lowered under lid 4
(`wozVoorLeegwaarderatio`), then the cap of lid 6 (`marktwaardeplafond`). `woz` is the WOZ value
after any ground-rent reduction (art. 5.20 lid 4: `wozNaErfpacht`, or with
`waardeErfpachtcanonNietZelfstandig` for a dwelling under lid 4). For a partly let dwelling (lid 5)
pass the WOZ value of the let part (`wozVerhuurdDeel`). Use it where `waardeWoning` would use
`waardeVerhuurdeWoning`, that is, when art. 5.20 lid 3 applies and lid 5 does not. -/
@[artikel "UB IB 2001" "17a lid 1, 2, 4 en 6"]
def waardeVerhuurdeWoningUB (woz jaarhuur : Euro) (nietZelfstandigVervreemdbaar : Bool)
    (waardeInVerhuurdeStaat : Option Euro) : Euro :=
  marktwaardeplafond
    (waardeVerhuurdeWoning (wozVoorLeegwaarderatio woz nietZelfstandigVervreemdbaar) jaarhuur)
    waardeInVerhuurdeStaat

/-- The value of the part of a ground rent that belongs to a let dwelling under art. 17a lid 4:
twenty times its yearly amount.

UB IB 2001 art. 17b, second and third sentence: «In afwijking van de eerste volzin wordt het deel
van een erfpachtcanon dat kan worden toegerekend aan een verhuurde woning als bedoeld in artikel
17a, vierde lid, gesteld op het twintigvoud van het jaarlijkse bedrag. De toerekening van de
erfpachtcanon, bedoeld in de vorige volzin, geschiedt naar rato van de, met inachtneming van
artikel 17a, vierde lid, berekende, WOZ-waarden van de te onderscheiden zelfstandige onderdelen
van het gebouwd eigendom waarop de erfpachtcanon betrekking heeft.»
`jaarlijkseCanon` is the canon of the whole building; `wozWoning` the WOZ value of this dwelling
and `wozOnderdelen` the sum of the WOZ values of all independent parts of the building (this one
included), each already lowered under art. 17a lid 4 where that applies. The result is subtracted
from the WOZ value as art. 5.20 lid 4 says. -/
@[artikel "UB IB 2001" "17b, tweede en derde volzin"]
def waardeErfpachtcanonNietZelfstandig (jaarlijkseCanon wozWoning wozOnderdelen : Euro) : Euro :=
  20 * (jaarlijkseCanon * wozWoning / wozOnderdelen)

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
