import NlTax.Box3.Forfaitair

/-!
# Box 3 in 2026 and 2027: the actual return (tegenbewijsregeling, art. 5.25 to 5.34 Wet IB 2001)

A taxpayer who shows that the actual return on all box 3 assets and debts was lower than the deemed
return pays tax on the actual return instead, floored at nil (art. 5.25 lid 1 and 2). The actual
return is income (interest, rent, dividend, own use of real estate) minus interest paid, plus the
change in net wealth corrected for money put in and taken out (art. 5.26 to 5.30). There is no
heffingvrij vermogen and no debt threshold on this side (art. 5.26 lid 3; HR 6 June 2024,
ECLI:NL:HR:2024:704).

In this file
1. `werkelijkRendement`: the actual return from the totals of the year (art. 5.26 to 5.28).
2. `belastbaarInkomenSparenEnBeleggen`: the comparison with the forfait, and the persoonsgebonden
   aftrek (art. 5.1, 5.25).
3. The partner split (art. 5.25 lid 4 and 5).
4. Own use of real estate (art. 5.27a) and the value of a dwelling during the year (art. 5.31
   lid 2).
5. `werkelijkRendementMetVrijstellingen`: the exemptions with an amount on this side (art. 5.31a to
   5.32a).

Left out
* Costs. No costs are deductible, only interest paid. Stb. 2026, 489, art. II onderdeel C, adds
  costs for real estate (art. 5.25a and 5.25b), but from a date set by royal decree (art. VII lid
  3). No decree was published on 24 December 2026.

Left out (the caller passes values that already reflect them)
* which items are regular benefits, stortingen and onttrekkingen, and their values (art. 5.27 lid 3,
  5.29, 5.30, 5.31 lid 1 and 3 to 5, 5.34);
* minor children (art. 5.25 lid 3): the child's actual return is added to the parent's totals;
* part-year residence (art. 5.33), which changes only the begin and end dates of the totals;
* the penalties of art. 5.35 and 5.36 and the procedure of art. 5.25 lid 6 to 8.

Open legal questions (the docstring named gives the choice made)
* Art. 5.31a onder b: whether the sum covers all rights of the holder, read as for art. 5.10 a
  (`werkelijkRendementUitvaartverzekering`).
* Art. 5.31b, 5.32, 5.32a: whether a loss is left out pro rata too; the text has no sign condition
  (`werkelijkRendementNaarRato`).
* Art. 5.31a to 5.32a test the value at the start of the calendar year and art. 5.33 uses the start
  of residence. The model has one `saldoBegin`, so the two differ for someone who arrives during the
  year.
* The economische huurwaarde of 5,06% of the WOZ value is a Belastingdienst approval, not law
  (`economischeHuurwaardeForfaitair`).
-/

namespace NlTax.Box3

/-! ## 1. The actual return -/

/-- The totals of the year from which the actual return follows, for one person or for both partners
together. A field that is left out is nil.

Values follow art. 5.31, without the debt threshold (art. 5.26 lid 3). For a part-year resident the
start and end are those of residence (art. 5.33). -/
@[artikel "Wet IB 2001" "5.26, 5.27, 5.28"]
structure WerkelijkRendementInvoer where
  /-- Regular benefits received in the year (art. 5.27 lid 1, timing 5.34 lid 1), including own use
  of real estate (art. 5.27 lid 1 i, `voordeelEigenGebruik`). -/
  reguliereVoordelen : Euro := 0
  /-- Interest owed and paid in the year, as a positive amount (art. 5.27 lid 2, timing 5.34 lid 2).
  Costs are not deductible (see the header). -/
  negatieveReguliereVoordelen : Euro := 0
  /-- Value of bezittingen minus schulden at the start of the year (art. 5.28 lid 1). -/
  saldoBegin : Euro := 0
  /-- Value of bezittingen minus schulden at the end of the year (art. 5.28 lid 1). -/
  saldoEinde : Euro := 0
  /-- Total stortingen at their value at that moment (art. 5.29). -/
  stortingen : Euro := 0
  /-- Total onttrekkingen at their value at that moment (art. 5.30). -/
  onttrekkingen : Euro := 0

attribute [artikel "Wet IB 2001" "5.27 lid 1, 5.34 lid 1"]
  WerkelijkRendementInvoer.reguliereVoordelen
attribute [artikel "Wet IB 2001" "5.27 lid 2, 5.34 lid 2"]
  WerkelijkRendementInvoer.negatieveReguliereVoordelen
attribute [artikel "Wet IB 2001" "5.28 lid 1"] WerkelijkRendementInvoer.saldoBegin
  WerkelijkRendementInvoer.saldoEinde
attribute [artikel "Wet IB 2001" "5.29"] WerkelijkRendementInvoer.stortingen
attribute [artikel "Wet IB 2001" "5.30"] WerkelijkRendementInvoer.onttrekkingen

/-- The vermogensaanwas: how much the net wealth grew in the year, apart from money put in
(stortingen) and taken out (onttrekkingen).

Art. 5.28 lid 1: «De vermogensaanwas van bezittingen en schulden bestaat uit het verschil tussen de
waarde aan het einde van het kalenderjaar van het saldo van bezittingen en schulden en de waarde aan
het begin van het kalenderjaar van het saldo van bezittingen en schulden, verminderd met de
stortingen en vermeerderd met de onttrekkingen.» Lid 2, on a negative saldo, holds because the saldi
are signed (`vermogensaanwas_lid2`). -/
@[artikel "Wet IB 2001" "5.28"]
def vermogensaanwas (i : WerkelijkRendementInvoer) : Euro :=
  (i.saldoEinde - i.saldoBegin) - i.stortingen + i.onttrekkingen

/-- The actual return (werkelijk rendement): regular benefits minus interest paid, plus the
vermogensaanwas. It can be negative.

Art. 5.26 lid 1 and 2: «Het werkelijke rendement van bezittingen en schulden is het gezamenlijke
bedrag van alle voordelen die worden behaald met bezittingen en schulden.» «De voordelen bestaan
uit: a. de reguliere voordelen die worden getrokken uit bezittingen en schulden; en b. de
vermogensaanwas van bezittingen en schulden.» Art. 5.27 lid 2: «Negatieve reguliere voordelen zijn
door de belastingplichtige verschuldigde renten». -/
@[artikel "Wet IB 2001" "5.26 lid 1 en 2, 5.27 lid 2"]
def werkelijkRendement (i : WerkelijkRendementInvoer) : Euro :=
  i.reguliereVoordelen - i.negatieveReguliereVoordelen + vermogensaanwas i

/-! ## 2. The comparison with the forfait -/

/-- The actual return used in the comparison: at least nil.

Art. 5.25 lid 2: «Voor de toepassing van het eerste lid wordt het werkelijke rendement van
bezittingen en schulden ten minste op nihil gesteld.» -/
@[artikel "Wet IB 2001" "5.25 lid 2"]
def werkelijkRendementTenMinsteNihil (werkelijk : Euro) : Euro := max 0 werkelijk

/-- Box 3 income before the persoonsgebonden aftrek: the deemed return, or the actual return when
the taxpayer shows that it is lower.

Art. 5.25 lid 1: «Indien de belastingplichtige aannemelijk maakt dat het werkelijke rendement van
bezittingen en schulden lager is dan het voordeel uit sparen en beleggen, wordt het belastbare
inkomen uit sparen en beleggen in afwijking van artikel 5.1 gesteld op het werkelijke rendement van
bezittingen en schulden, verminderd met de persoonsgebonden aftrek (hoofdstuk 6).»

`werkelijk = none` means no claim; `some w` means the taxpayer shows the actual return `w` (for a
partner, their own part: `toegerekendWerkelijkRendement`). It is compared, floored at nil, with the
`voordeel` after the heffingvrij vermogen and any proration. Model simplification: the burden of
proof («aannemelijk maakt») is whether the caller passes `some w`. -/
@[artikel "Wet IB 2001" "5.1, 5.25 lid 1 en 2"]
def inkomenVoorPersoonsgebondenAftrek (voordeel : Euro) (werkelijk : Option Euro) : Euro :=
  match werkelijk with
  | none => voordeel
  | some w =>
    if werkelijkRendementTenMinsteNihil w < voordeel then werkelijkRendementTenMinsteNihil w
    else voordeel

/-- The belastbaar inkomen uit sparen en beleggen: box 3 income minus the persoonsgebonden aftrek
that box 1 could not absorb, not below nil.

Art. 5.1: «Belastbaar inkomen uit sparen en beleggen is het voordeel uit sparen en beleggen
verminderd met de persoonsgebonden aftrek (hoofdstuk 6).» Art. 6.2 lid 2: «Voorzover de
persoonsgebonden aftrek het inkomen uit werk en woning van het kalenderjaar niet vermindert,
vermindert de aftrek het belastbaar inkomen uit sparen en beleggen van het jaar, maar niet verder
dan tot nihil.» Art. 5.25 lid 1 takes the same aftrek off the actual return. -/
@[artikel "Wet IB 2001" "5.1, 5.25 lid 1, 6.2 lid 2"]
def belastbaarInkomenSparenEnBeleggen (voordeel : Euro) (werkelijk : Option Euro)
    (pgaNaBox1 : Euro) : Euro :=
  verminderdTotNihil (inkomenVoorPersoonsgebondenAftrek voordeel werkelijk) pgaNaBox1

/-! ## 3. Partners -/

/-- The joint actual return of two full-year partners: the sum of both.

Art. 5.25 lid 5: «Het gezamenlijke werkelijke rendement van bezittingen en schulden is het
werkelijke rendement van bezittingen en schulden van de belastingplichtige en zijn partner tezamen.»
-/
@[artikel "Wet IB 2001" "5.25 lid 5"]
def gezamenlijkWerkelijkRendement (eigen partner : Euro) : Euro := eigen + partner

/-- The part of the joint actual return that counts for one partner, in the same ratio as the joint
grondslag.

Art. 5.25 lid 4: «Deze toerekening geschiedt naar rato van de voor de bepaling van het voordeel uit
sparen en beleggen toegepaste toerekening van de gezamenlijke grondslag sparen en beleggen.» So
`aandeel` must be the number passed to `voordeelUitSparenEnBeleggenPartner`. The floor at nil
(lid 2) comes afterwards, per partner. -/
@[artikel "Wet IB 2001" "5.25 lid 4"]
def toegerekendWerkelijkRendement (aandeel : ℚ) (gezamenlijk : Euro) : Euro :=
  aandeel * gezamenlijk

/-! ## 4. Own use of real estate and the value during the year -/

/-- The benefit of having real estate, such as a holiday home, available for your own use: its
yearly rental value times the share of the days it was available.

Art. 5.27a lid 1: «Het voordeel uit het voor eigen gebruik ter beschikking staan van een onroerende
zaak of een deel daarvan wordt gesteld op de economische huurwaarde per jaar». Lid 2: for part of
the year that value is «gedeeld door het totale aantal dagen in het kalenderjaar en vermenigvuldigd
met het aantal dagen in het kalenderjaar dat die onroerende zaak, onderscheidenlijk dat deel van die
onroerende zaak, de gehele dag voor eigen gebruik ter beschikking staat.» -/
@[artikel "Wet IB 2001" "5.27a lid 1 en 2"]
def voordeelEigenGebruik (economischeHuurwaarde : Euro) (dagen dagenInJaar : ℕ) : Euro :=
  economischeHuurwaarde / dagenInJaar * dagen

/-- The economische huurwaarde taken as 5,06% of the WOZ value.

Belastingdienst practice, not law: the taxpayer may use 5,06% instead of proving a market rent
(Belastingdienst, Wat is mijn werkelijk rendement?). Kamerstuk 36706 nr. 3 mentions 5,06% as an
average found in research. -/
@[modelkeuze "goedkeuring Belastingdienst: 5,06% van de WOZ-waarde; niet in de wet"]
def economischeHuurwaardeForfaitair (woz : Euro) : Euro := pct 5.06 * woz

/-- The value of a dwelling on a day during the year, for stortingen and onttrekkingen: on the
straight line between the WOZ value of this year and that of the next.

Art. 5.31 lid 2 c: the value at the start «vermeerderd met een tijdsevenredige waardemutatie die
wordt berekend door het verschil tussen de waarde, bedoeld in onderdeel b, en de waarde, bedoeld in
onderdeel a, te delen door het totale aantal dagen van het kalenderjaar en te vermenigvuldigen met
het aantal dagen dat op dat tijdstip is verstreken sinds het begin van het kalenderjaar.» The caller
applies the leegwaarderatio (lid 4), ground rent (lid 5) and lid 3 (improvements). -/
@[artikel "Wet IB 2001" "5.31 lid 2"]
def waardeWoningOpTijdstip (waardeBegin waardeEinde : Euro) (dagenVerstreken dagenInJaar : ℕ) :
    Euro :=
  waardeBegin + (waardeEinde - waardeBegin) / dagenInJaar * dagenVerstreken

/-! ## 5. Exemptions with an amount (art. 5.31a to 5.32a)

Art. 5.26 lid 3 switches the exemptions of the forfait off. Art. 5.31a to 5.32a bring them back in
another form: small death-cover insurance stays out entirely, and of cash, green investments and old
capital insurance above the amount a share of the actual return stays out. Each category has its own
totals, and its `saldoBegin` is its value at the start of the year. -/

/-- The actual return on one holder's death-cover insurance that counts: nothing when the holder's
rights together were worth at most € 8.904 at the start of the year, otherwise the whole return on
every insured person whose insured capital is above € 8.904.

Art. 5.31a: the rights belong «uitsluitend tot de bezittingen, indien: a. de som van het verzekerde
kapitaal uit dergelijke levensverzekeringen aan het begin van het kalenderjaar per verzekerde meer
bedraagt dan het in artikel 5.10, onderdeel a, vermelde bedrag; en b. de som van de waarde van die
rechten aan het begin van het kalenderjaar per persoon meer bedraagt dan het in artikel 5.10,
onderdeel a, vermelde bedrag.»

`houder` has one entry per insured person: the insured capital and the totals of those rights. Model
choice: test b is made on all rights of the holder, as for art. 5.10 a
(`uitvaartverzekeringInAanmerking`). -/
@[artikel "Wet IB 2001" "5.31a"]
def werkelijkRendementUitvaartverzekering (q : Vrijstellingen)
    (houder : List (Euro × WerkelijkRendementInvoer)) : Euro :=
  if (houder.map (fun u => u.2.saldoBegin)).sum ≤ q.uitvaartverzekering then 0
  else ((houder.filter (fun u => q.uitvaartverzekering < u.1)).map
    (fun u => werkelijkRendement u.2)).sum

/-- The part of a category's actual return that counts when an amount is exempt: nil when the value
at the start of the year was at most that amount, otherwise the return less the exempt share, amount
divided by value.

Art. 5.32 lid 1 (5.31b lid 1 and 5.32a lid 1 have the same words): «In dat geval wordt een deel van
het werkelijke rendement van die groene beleggingen niet in aanmerking genomen. Dit deel wordt
berekend door het werkelijke rendement van de groene beleggingen te vermenigvuldigen met het
quotiënt van het in artikel 5.13, eerste lid, eerstvermelde bedrag en de waarde van de groene
beleggingen aan het begin van het kalenderjaar.» Model choice: the text has no sign condition, so
the same share of a loss is left out too. -/
@[artikel "Wet IB 2001" "5.31b lid 1, 5.32 lid 1, 5.32a lid 1"]
def werkelijkRendementNaarRato (grens waardeBegin werkelijk : Euro) : Euro :=
  if waardeBegin ≤ grens then 0 else werkelijk - werkelijk * (grens / waardeBegin)

/-- The actual return on cash, chip-card money and vouchers that counts.

Art. 5.31b lid 1: these belong «uitsluitend tot de bezittingen, indien het totale bedrag van die
vermogensbestanddelen aan het begin van het kalenderjaar hoger is dan het in artikel 5.10, onderdeel
d, eerstvermelde bedrag», and then pro rata (`werkelijkRendementNaarRato`). Lid 2: partners use the
joint items and the second amount of art. 5.10 d. -/
@[artikel "Wet IB 2001" "5.31b"]
def werkelijkRendementContantGeld (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) : Euro :=
  werkelijkRendementNaarRato (contantGeldVrijstellingVan q s) i.saldoBegin (werkelijkRendement i)

/-- The actual return on green investments that counts.

Art. 5.32 lid 1 (quoted at `werkelijkRendementNaarRato`) with the amount of art. 5.13 lid 1. Lid 2:
for partners «wordt het eerste lid toegepast op de gezamenlijke groene beleggingen van de
belastingplichtige en zijn partner», with the second amount of art. 5.13 lid 1. -/
@[artikel "Wet IB 2001" "5.32"]
def werkelijkRendementGroeneBeleggingen (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) : Euro :=
  werkelijkRendementNaarRato (groeneVrijstellingVan q s) i.saldoBegin (werkelijkRendement i)

/-- The actual return on old capital insurance that counts.

Art. 5.32a lid 1: the rights belong «uitsluitend tot de bezittingen, indien de waarde van die
rechten aan het begin van het kalenderjaar hoger is dan € 123.428», and then pro rata
(`werkelijkRendementNaarRato`). Lid 2: partners together, € 246.856. -/
@[artikel "Wet IB 2001" "5.32a"]
def werkelijkRendementKapitaalverzekering (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) : Euro :=
  werkelijkRendementNaarRato (kapitaalverzekeringVrijstellingVan q s) i.saldoBegin
    (werkelijkRendement i)

/-- The totals of the year, split into the categories that art. 5.31a to 5.32a treat apart. For
partners every field holds the joint items. -/
@[artikel "Wet IB 2001" "5.26, 5.31a, 5.31b, 5.32, 5.32a"]
structure WerkelijkRendementMetVrijstellingen where
  /-- Everything not in the fields below. -/
  overig : WerkelijkRendementInvoer
  /-- Art. 5.31b: cash, chip-card money and vouchers. -/
  contantGeld : WerkelijkRendementInvoer := {}
  /-- Art. 5.32: green investments. -/
  groeneBeleggingen : WerkelijkRendementInvoer := {}
  /-- Art. 5.32a: old capital insurance. -/
  kapitaalverzekeringen : WerkelijkRendementInvoer := {}
  /-- Art. 5.31a: death-cover insurance, one list per holder («per persoon») with one entry (insured
  capital, totals) per insured person. -/
  uitvaartverzekeringen : List (List (Euro × WerkelijkRendementInvoer)) := []

attribute [artikel "Wet IB 2001" "5.26"] WerkelijkRendementMetVrijstellingen.overig
attribute [artikel "Wet IB 2001" "5.31b"] WerkelijkRendementMetVrijstellingen.contantGeld
attribute [artikel "Wet IB 2001" "5.32"] WerkelijkRendementMetVrijstellingen.groeneBeleggingen
attribute [artikel "Wet IB 2001" "5.32a"] WerkelijkRendementMetVrijstellingen.kapitaalverzekeringen
attribute [artikel "Wet IB 2001" "5.31a"] WerkelijkRendementMetVrijstellingen.uitvaartverzekeringen

/-- The actual return after the exemptions of art. 5.31a to 5.32a: the return on all other items
plus the part of each exempt category that counts.

The result is what `inkomenVoorPersoonsgebondenAftrek` compares with the deemed return (art. 5.25
lid 1); partners first split it with `toegerekendWerkelijkRendement`. -/
@[artikel "Wet IB 2001" "5.26 lid 1, 5.31a, 5.31b, 5.32, 5.32a"]
def werkelijkRendementMetVrijstellingen (q : Vrijstellingen) (s : Situatie)
    (x : WerkelijkRendementMetVrijstellingen) : Euro :=
  werkelijkRendement x.overig + werkelijkRendementContantGeld q s x.contantGeld
    + werkelijkRendementGroeneBeleggingen q s x.groeneBeleggingen
    + werkelijkRendementKapitaalverzekering q s x.kapitaalverzekeringen
    + (x.uitvaartverzekeringen.map (werkelijkRendementUitvaartverzekering q)).sum

/-! ## Facts -/

/-- With the tegenbewijsregeling, box 3 income is the lower of the deemed return and the actual
return floored at nil. -/
lemma inkomenVoorPersoonsgebondenAftrek_some (voordeel w : Euro) :
    inkomenVoorPersoonsgebondenAftrek voordeel (some w) = min voordeel (max 0 w) := by
  simp only [inkomenVoorPersoonsgebondenAftrek]
  split_ifs with h <;> simp only [werkelijkRendementTenMinsteNihil] at h ⊢
  · exact (min_eq_right h.le).symm
  · exact (min_eq_left (not_lt.mp h)).symm

/-- Invoking the tegenbewijsregeling can never raise your box 3 income. Exact claim:
`inkomenVoorPersoonsgebondenAftrek voordeel werkelijk ≤ voordeel` for every claim (art. 5.25 lid 1).
-/
theorem inkomenVoorPersoonsgebondenAftrek_le (voordeel : Euro) (werkelijk : Option Euro) :
    inkomenVoorPersoonsgebondenAftrek voordeel werkelijk ≤ voordeel := by
  cases werkelijk with
  | none => exact le_rfl
  | some w => rw [inkomenVoorPersoonsgebondenAftrek_some]; exact min_le_left _ _

/-- When a negative net wealth shrinks and no money was put in or taken out, that counts as a gain,
and when it grows, as a loss. Exact claim: without stortingen and onttrekkingen, `vermogensaanwas >
0` when `saldoBegin < saldoEinde`, and `< 0` when `saldoEinde < saldoBegin`. So art. 5.28 lid 2
needs no rule of its own in the model. -/
theorem vermogensaanwas_lid2 (i : WerkelijkRendementInvoer) (hs : i.stortingen = 0)
    (ho : i.onttrekkingen = 0) :
    (i.saldoBegin < i.saldoEinde → 0 < vermogensaanwas i) ∧
      (i.saldoEinde < i.saldoBegin → vermogensaanwas i < 0) := by
  simp only [vermogensaanwas, hs, ho]
  constructor <;> intro h <;> linarith

end NlTax.Box3
