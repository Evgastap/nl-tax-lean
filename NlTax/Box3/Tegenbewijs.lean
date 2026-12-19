import NlTax.Box3.Forfaitair

/-!
# Box 3 in 2026: the tegenbewijsregeling (afdeling 5.6, art. 5.25 to 5.34 Wet IB 2001)

A taxpayer who shows that the actual return (werkelijk rendement) on all box 3 assets and debts
was lower than the deemed voordeel uit sparen en beleggen is taxed on the actual return instead,
floored at nil (art. 5.25 lid 1 and 2). The actual return is regular income (interest, rent,
dividend, own use of real estate) minus interest paid, plus the change in net wealth corrected for
money put in and taken out (art. 5.26 to 5.30). There is no heffingvrij vermogen and no debt
threshold on this side (art. 5.26 lid 3; HR 6 June 2024, ECLI:NL:HR:2024:704).

## In this file
* `werkelijkRendement` (art. 5.26 to 5.28) on the yearly totals `WerkelijkRendementInvoer`;
* the comparison with the forfait and the persoonsgebonden aftrek
  (`inkomenVoorPersoonsgebondenAftrek`, `belastbaarInkomenSparenEnBeleggen`, art. 5.1 and 5.25);
* the partner split (art. 5.25 lid 4 and 5), own use of real estate (art. 5.27a) and the value of
  a dwelling during the year (art. 5.31 lid 2);
* the exemptions with an amount on this side (art. 5.31a to 5.32a,
  `werkelijkRendementMetVrijstellingen`).

## Left out (the caller passes values that already reflect them)
* which items are regular benefits, stortingen and onttrekkingen, and their values (art. 5.27 lid
  3, 5.29, 5.30, 5.31 lid 1, 3 to 5, 5.34): these are facts; the inputs are the totals;
* the penalties of art. 5.35 and 5.36;
* minor children (art. 5.25 lid 3): the child's actual return is added to the parent's inputs;
* part-year residence (art. 5.33): it changes only which begin and end dates the inputs use;
* the procedure of art. 5.25 lid 6 to 8.

## Open legal questions (the docstring named gives the choice made)
* Art. 5.31a onder b: whether the sum covers all rights of the holder, read as for art. 5.10 a
  (`werkelijkRendementUitvaartverzekering`).
* Art. 5.31b, 5.32, 5.32a: a loss is left out pro rata too, as the text has no sign condition
  (`werkelijkRendementNaarRato`).
* Art. 5.31a to 5.32a test the value at the start of the calendar year, art. 5.33 uses the start of
  residence; the model uses one `saldoBegin` (section "Exemptions with an amount" below).
* The economische huurwaarde of 5,06% of the WOZ value is a Belastingdienst approval, not law
  (`economischeHuurwaardeForfaitair`).
-/

namespace NlTax.Box3

/-- The totals needed for the actual return of one person (or of both partners together) over
the calendar year. Values are under art. 5.31 and without the debt threshold (art. 5.26 lid 3);
for a part-year resident the start and end are those of residence (art. 5.33). -/
@[artikel "Wet IB 2001" "5.26, 5.27, 5.28"]
structure WerkelijkRendementInvoer where
  /-- Regular benefits received in the year (art. 5.27 lid 1, timing 5.34 lid 1), including own use
  of real estate (art. 5.27 lid 1 i, `voordeelEigenGebruik`). -/
  reguliereVoordelen : Euro
  /-- Interest owed and paid in the year, as a positive amount (art. 5.27 lid 2, timing 5.34 lid 2).
  Costs are not deductible. -/
  negatieveReguliereVoordelen : Euro
  /-- Value of bezittingen minus schulden at the start of the year (art. 5.28 lid 1). -/
  saldoBegin : Euro
  /-- Value of bezittingen minus schulden at the end of the year (art. 5.28 lid 1). -/
  saldoEinde : Euro
  /-- Total stortingen at their value at that moment (art. 5.29). -/
  stortingen : Euro
  /-- Total onttrekkingen at their value at that moment (art. 5.30). -/
  onttrekkingen : Euro

attribute [artikel "Wet IB 2001" "5.27 lid 1, 5.34 lid 1"] WerkelijkRendementInvoer.reguliereVoordelen
attribute [artikel "Wet IB 2001" "5.27 lid 2, 5.34 lid 2"]
  WerkelijkRendementInvoer.negatieveReguliereVoordelen
attribute [artikel "Wet IB 2001" "5.28 lid 1"] WerkelijkRendementInvoer.saldoBegin
  WerkelijkRendementInvoer.saldoEinde
attribute [artikel "Wet IB 2001" "5.29"] WerkelijkRendementInvoer.stortingen
attribute [artikel "Wet IB 2001" "5.30"] WerkelijkRendementInvoer.onttrekkingen

/-- The vermogensaanwas: end saldo minus begin saldo, minus stortingen, plus onttrekkingen.

Art. 5.28 lid 1: «De vermogensaanwas van bezittingen en schulden bestaat uit het verschil tussen
de waarde aan het einde van het kalenderjaar van het saldo van bezittingen en schulden en de
waarde aan het begin van het kalenderjaar van het saldo van bezittingen en schulden, verminderd
met de stortingen en vermeerderd met de onttrekkingen.» Lid 2 («een afname van een negatief saldo
... als een positieve vermogensaanwas»; «een toename van een negatief saldo ... als een negatieve
vermogensaanwas») holds by construction, because the saldi are signed (`vermogensaanwas_lid2`). -/
@[artikel "Wet IB 2001" "5.28"]
def vermogensaanwas (i : WerkelijkRendementInvoer) : Euro :=
  (i.saldoEinde - i.saldoBegin) - i.stortingen + i.onttrekkingen

/-- The werkelijk rendement van bezittingen en schulden: regular benefits minus interest paid
plus the vermogensaanwas. It can be negative.

Art. 5.26 lid 1 and 2: «Het werkelijke rendement van bezittingen en schulden is het gezamenlijke
bedrag van alle voordelen die worden behaald met bezittingen en schulden.» «De voordelen bestaan
uit: a. de reguliere voordelen die worden getrokken uit bezittingen en schulden; en b. de
vermogensaanwas van bezittingen en schulden.» Art. 5.27 lid 2: «Negatieve reguliere voordelen zijn
door de belastingplichtige verschuldigde renten ter zake van: a. een door hem aangegane schuld; b.
een banktegoed ... of een door hem verstrekte geldlening.» -/
@[artikel "Wet IB 2001" "5.26 lid 1 en 2, 5.27 lid 2"]
def werkelijkRendement (i : WerkelijkRendementInvoer) : Euro :=
  i.reguliereVoordelen - i.negatieveReguliereVoordelen + vermogensaanwas i

/-- The actual return used in the comparison: at least nil.

Art. 5.25 lid 2: «Voor de toepassing van het eerste lid wordt het werkelijke rendement van
bezittingen en schulden ten minste op nihil gesteld.» -/
@[artikel "Wet IB 2001" "5.25 lid 2"]
def werkelijkRendementTenMinsteNihil (werkelijk : Euro) : Euro := max 0 werkelijk

/-- Box 3 income before the persoonsgebonden aftrek: the deemed voordeel, or the actual return
when the taxpayer invokes the tegenbewijsregeling and that return is lower.

Art. 5.25 lid 1: «Indien de belastingplichtige aannemelijk maakt dat het werkelijke rendement van
bezittingen en schulden lager is dan het voordeel uit sparen en beleggen, wordt het belastbare
inkomen uit sparen en beleggen in afwijking van artikel 5.1 gesteld op het werkelijke rendement van
bezittingen en schulden, verminderd met de persoonsgebonden aftrek (hoofdstuk 6).»
`werkelijk = none`: no claim (or not shown), so art. 5.1 applies. `werkelijk = some w`: the
taxpayer shows actual return `w` (for a partner, their attributed part, `toegerekendWerkelijkRendement`).
The comparison uses `w` floored at nil (lid 2) against `voordeel`, which is already after the
heffingvrij vermogen and any proration. Model simplification: «aannemelijk maakt» (burden of
proof) is reduced to whether the caller passes `some w`. -/
@[artikel "Wet IB 2001" "5.1, 5.25 lid 1 en 2"]
def inkomenVoorPersoonsgebondenAftrek (voordeel : Euro) (werkelijk : Option Euro) : Euro :=
  match werkelijk with
  | none => voordeel
  | some w =>
    if werkelijkRendementTenMinsteNihil w < voordeel then werkelijkRendementTenMinsteNihil w
    else voordeel

/-- The belastbaar inkomen uit sparen en beleggen: box 3 income minus the persoonsgebonden aftrek
left after box 1, not below nil.

Art. 5.1: «Belastbaar inkomen uit sparen en beleggen is het voordeel uit sparen en beleggen
verminderd met de persoonsgebonden aftrek (hoofdstuk 6).» Art. 6.2 lid 2: «Voorzover de
persoonsgebonden aftrek het inkomen uit werk en woning van het kalenderjaar niet vermindert,
vermindert de aftrek het belastbaar inkomen uit sparen en beleggen van het jaar, maar niet verder
dan tot nihil.» Art. 5.25 lid 1 subtracts the same aftrek from the actual return.
`pgaNaBox1` is the part of the persoonsgebonden aftrek that box 1 income could not absorb. -/
@[artikel "Wet IB 2001" "5.1, 5.25 lid 1, 6.2 lid 2"]
def belastbaarInkomenSparenEnBeleggen (voordeel : Euro) (werkelijk : Option Euro)
    (pgaNaBox1 : Euro) : Euro :=
  verminderdTotNihil (inkomenVoorPersoonsgebondenAftrek voordeel werkelijk) pgaNaBox1

/-- The joint actual return of two full-year partners.

Art. 5.25 lid 5: «Het gezamenlijke werkelijke rendement van bezittingen en schulden is het
werkelijke rendement van bezittingen en schulden van de belastingplichtige en zijn partner
tezamen.» -/
@[artikel "Wet IB 2001" "5.25 lid 5"]
def gezamenlijkWerkelijkRendement (eigen partner : Euro) : Euro := eigen + partner

/-- The part of the joint actual return attributed to one partner: the same ratio as the split of
the gezamenlijke grondslag sparen en beleggen.

Art. 5.25 lid 4: «Indien de belastingplichtige het gehele kalenderjaar dezelfde partner heeft of
voor de toepassing van artikel 2.17 geacht wordt te hebben gehad, wordt het aan hem toegerekende
gedeelte van het gezamenlijke werkelijke rendement van bezittingen en schulden bij hem in
aanmerking genomen als het werkelijke rendement van bezittingen en schulden. Deze toerekening
geschiedt naar rato van de voor de bepaling van het voordeel uit sparen en beleggen toegepaste
toerekening van de gezamenlijke grondslag sparen en beleggen.»
`aandeel` must be the same number passed to `voordeelUitSparenEnBeleggenPartner`. The floor at nil
(lid 2) is applied afterwards, per partner, in `inkomenVoorPersoonsgebondenAftrek`. -/
@[artikel "Wet IB 2001" "5.25 lid 4"]
def toegerekendWerkelijkRendement (aandeel : ℚ) (gezamenlijk : Euro) : Euro :=
  aandeel * gezamenlijk

/-- The benefit of having real estate available for own use, for part of the year by days.

Art. 5.27a lid 1: «Het voordeel uit het voor eigen gebruik ter beschikking staan van een
onroerende zaak of een deel daarvan wordt gesteld op de economische huurwaarde per jaar van die
onroerende zaak, onderscheidenlijk van dat deel van die onroerende zaak.» Lid 2: «... gedeeld door
het totale aantal dagen in het kalenderjaar en vermenigvuldigd met het aantal dagen in het
kalenderjaar dat die onroerende zaak, onderscheidenlijk dat deel van die onroerende zaak, de
gehele dag voor eigen gebruik ter beschikking staat.»
With `dagen = dagenInJaar` this is lid 1. The economische huurwaarde is a fact (input). -/
@[artikel "Wet IB 2001" "5.27a lid 1 en 2"]
def voordeelEigenGebruik (economischeHuurwaarde : Euro) (dagen dagenInJaar : ℕ) : Euro :=
  economischeHuurwaarde / dagenInJaar * dagen

/-- The economische huurwaarde as 5,06% of the WOZ value.

Belastingdienst practice, not in the statute: the taxpayer may use a fixed 5,06% of the WOZ value
for the year instead of a proven market rent (page Wat is mijn werkelijk rendement?). The MvT
(Kamerstuk 36706 nr. 3) mentions 5,06% as the average found in SEO research, as a guide.
The statute (art. 5.27a) says economische huurwaarde, which the taxpayer may prove otherwise. -/
@[modelkeuze "goedkeuring Belastingdienst: economische huurwaarde 5,06% van de WOZ-waarde; niet in de wet"]
def economischeHuurwaardeForfaitair (woz : Euro) : Euro := pct 5.06 * woz

/-- The value of a dwelling on a day during the year, for stortingen and onttrekkingen.

Art. 5.31 lid 2 c: «op een ander tijdstip in het kalenderjaar: wordt gesteld op de waarde, bedoeld
in onderdeel a, vermeerderd met een tijdsevenredige waardemutatie die wordt berekend door het
verschil tussen de waarde, bedoeld in onderdeel b, en de waarde, bedoeld in onderdeel a, te delen
door het totale aantal dagen van het kalenderjaar en te vermenigvuldigen met het aantal dagen dat
op dat tijdstip is verstreken sinds het begin van het kalenderjaar.»
`waardeBegin` is the WOZ value for the year (lid 2 a), `waardeEinde` the WOZ value for the next
year (lid 2 b, after lid 3). The leegwaarderatio (lid 4) and ground rent (lid 5) are applied by
the caller. -/
@[artikel "Wet IB 2001" "5.31 lid 2"]
def waardeWoningOpTijdstip (waardeBegin waardeEinde : Euro) (dagenVerstreken dagenInJaar : ℕ) :
    Euro :=
  waardeBegin + (waardeEinde - waardeBegin) / dagenInJaar * dagenVerstreken

/-! ## Exemptions with an amount in the tegenbewijsregeling (art. 5.31a to 5.32a)

Art. 5.26 lid 3 switches the forfait exemptions off: «Bij het bepalen van het werkelijke rendement
van bezittingen en schulden zijn de artikelen 5.3, derde lid, onderdeel f, 5.10, onderdelen a en
d, en 5.13 niet van toepassing, evenmin als hoofdstuk 2, artikel I, onderdeel AN, van de
Invoeringswet Wet inkomstenbelasting 2001.» Art. 5.31a to 5.32a bring them back in another form:
the small death-cover insurance stays out entirely, and of cash, green investments and old capital
insurance above the amount a share of the actual return stays out. Each category's actual return
is computed with `werkelijkRendement` on that category's own inputs («met overeenkomstige
toepassing van de artikelen 5.26 tot en met 5.31, 5.33 en 5.34»), and its `saldoBegin` is its value
at the start of the year. Model simplification: for a part-year resident `saldoBegin` is the value
at the start of residence (art. 5.33), while art. 5.31a to 5.32a test the value «aan het begin van
het kalenderjaar»; the two differ only for immigrants. -/

/-- The actual return of ONE holder's death-cover insurance rights that counts: of the rights on
each insured person whose insured capital exceeds the amount of art. 5.10 a, all of it, but nothing
at all when the holder's rights together are worth at most that amount at the start of the year.

Art. 5.31a: «Voor de toepassing van deze afdeling behoren rechten op kapitaalsuitkeringen of
prestaties uit levensverzekering, uitsluitend bestaande uit een kapitaalsuitkering bij overlijden
van de belastingplichtige, zijn partner of een bloed- of aanverwant, dan wel op prestaties in natura
ter zake van de verzorging van een uitvaart, uitsluitend tot de bezittingen, indien: a. de som van
het verzekerde kapitaal uit dergelijke levensverzekeringen aan het begin van het kalenderjaar per
verzekerde meer bedraagt dan het in artikel 5.10, onderdeel a, vermelde bedrag; en b. de som van de
waarde van die rechten aan het begin van het kalenderjaar per persoon meer bedraagt dan het in
artikel 5.10, onderdeel a, vermelde bedrag.»
`houder` has one entry per insured person: the sum insured at the start of the year, and the rights'
own values and flows, with `saldoBegin` their value at the start of the year. Test a is made per
entry, test b on the sum over the holder, the same way as `uitvaartverzekeringInAanmerking` reads
art. 5.10 a. All or nothing: no share is left out above the amount. -/
@[artikel "Wet IB 2001" "5.31a"]
def werkelijkRendementUitvaartverzekering (q : Vrijstellingen)
    (houder : List (Euro × WerkelijkRendementInvoer)) : Euro :=
  if (houder.map (fun u => u.2.saldoBegin)).sum ≤ q.uitvaartverzekering then 0
  else ((houder.filter (fun u => q.uitvaartverzekering < u.1)).map
    (fun u => werkelijkRendement u.2)).sum

/-- The part of a category's actual return that counts when an amount is exempt pro rata: nil when
the value at the start of the year is at most the amount, otherwise the return minus the return
times amount / value.

Art. 5.32 lid 1 (and in the same words 5.31b lid 1 and 5.32a lid 1): «Voor de toepassing van deze
afdeling behoren groene beleggingen uitsluitend tot de bezittingen, indien de waarde van de groene
beleggingen aan het begin van het kalenderjaar hoger is dan het in artikel 5.13, eerste lid,
eerstvermelde bedrag. In dat geval wordt een deel van het werkelijke rendement van die groene
beleggingen niet in aanmerking genomen. Dit deel wordt berekend door het werkelijke rendement van
de groene beleggingen te vermenigvuldigen met het quotiënt van het in artikel 5.13, eerste lid,
eerstvermelde bedrag en de waarde van de groene beleggingen aan het begin van het kalenderjaar.»
The text applies the share to «het werkelijke rendement» without a sign condition, so a loss is
also left out for the same share. -/
@[artikel "Wet IB 2001" "5.31b lid 1, 5.32 lid 1, 5.32a lid 1"]
def werkelijkRendementNaarRato (grens waardeBegin werkelijk : Euro) : Euro :=
  if waardeBegin ≤ grens then 0 else werkelijk - werkelijk * (grens / waardeBegin)

/-- The actual return on cash, chip-card money and vouchers that counts.

Art. 5.31b lid 1: «... behoren geld, elektronisch geld in de vorm van een chipkaart, alsmede
vermogensrechten die zijn bestemd voor het doen van consumentenaankopen, zoals cadeaubonnen,
uitsluitend tot de bezittingen, indien het totale bedrag van die vermogensbestanddelen aan het
begin van het kalenderjaar hoger is dan het in artikel 5.10, onderdeel d, eerstvermelde bedrag. In
dat geval wordt een deel van het werkelijke rendement van die vermogensbestanddelen niet in
aanmerking genomen. Dit deel wordt berekend door het werkelijke rendement van die
vermogensbestanddelen te vermenigvuldigen met het quotiënt van het in artikel 5.10, onderdeel d,
eerstvermelde bedrag en het totale bedrag van die vermogensbestanddelen aan het begin van het
kalenderjaar.» Lid 2: for full-year partners the joint items and «het in artikel 5.10, onderdeel
d, als tweede vermelde bedrag». -/
@[artikel "Wet IB 2001" "5.31b"]
def werkelijkRendementContantGeld (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) : Euro :=
  werkelijkRendementNaarRato (contantGeldVrijstellingVan q s) i.saldoBegin (werkelijkRendement i)

/-- The actual return on green investments that counts.

Art. 5.32 lid 1 (quoted at `werkelijkRendementNaarRato`) and lid 2: «Ingeval de belastingplichtige
het gehele kalenderjaar dezelfde partner heeft ... wordt het eerste lid toegepast op de
gezamenlijke groene beleggingen van de belastingplichtige en zijn partner, met dien verstande dat
daarbij het in artikel 5.13, eerste lid, als tweede vermelde bedrag wordt toegepast.» -/
@[artikel "Wet IB 2001" "5.32"]
def werkelijkRendementGroeneBeleggingen (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) : Euro :=
  werkelijkRendementNaarRato (groeneVrijstellingVan q s) i.saldoBegin (werkelijkRendement i)

/-- The actual return on old capital insurance (Invoeringswet IB 2001, hoofdstuk 2, art. I,
onderdeel AN) that counts.

Art. 5.32a lid 1: «... uitsluitend tot de bezittingen, indien de waarde van die rechten aan het
begin van het kalenderjaar hoger is dan € 123.428. In dat geval wordt een deel van het werkelijke
rendement van die rechten niet in aanmerking genomen. Dit deel wordt berekend door het werkelijke
rendement van die rechten te vermenigvuldigen met het quotiënt van € 123.428 en de waarde van die
rechten aan het begin van het kalenderjaar.» Lid 2: partners together, € 246.856. -/
@[artikel "Wet IB 2001" "5.32a"]
def werkelijkRendementKapitaalverzekering (q : Vrijstellingen) (s : Situatie)
    (i : WerkelijkRendementInvoer) : Euro :=
  werkelijkRendementNaarRato (kapitaalverzekeringVrijstellingVan q s) i.saldoBegin
    (werkelijkRendement i)

/-- The inputs of the actual return split into the categories that art. 5.31a to 5.32a treat
apart. `overig` holds all other assets and debts. For partners every field holds the joint items
(art. 5.25 lid 5, 5.31b lid 2, 5.32 lid 2, 5.32a lid 2). -/
@[artikel "Wet IB 2001" "5.26, 5.31a, 5.31b, 5.32, 5.32a"]
structure WerkelijkRendementMetVrijstellingen where
  /-- Everything not in the fields below. -/
  overig : WerkelijkRendementInvoer
  /-- Art. 5.31b: cash, chip-card money and vouchers. -/
  contantGeld : WerkelijkRendementInvoer := ⟨0, 0, 0, 0, 0, 0⟩
  /-- Art. 5.32: green investments. -/
  groeneBeleggingen : WerkelijkRendementInvoer := ⟨0, 0, 0, 0, 0, 0⟩
  /-- Art. 5.32a: old capital insurance. -/
  kapitaalverzekeringen : WerkelijkRendementInvoer := ⟨0, 0, 0, 0, 0, 0⟩
  /-- Art. 5.31a: death-cover insurance, one list per holder («per persoon») with one entry (sum
  insured, inputs) per insured person. -/
  uitvaartverzekeringen : List (List (Euro × WerkelijkRendementInvoer)) := []

attribute [artikel "Wet IB 2001" "5.26"] WerkelijkRendementMetVrijstellingen.overig
attribute [artikel "Wet IB 2001" "5.31b"] WerkelijkRendementMetVrijstellingen.contantGeld
attribute [artikel "Wet IB 2001" "5.32"] WerkelijkRendementMetVrijstellingen.groeneBeleggingen
attribute [artikel "Wet IB 2001" "5.32a"] WerkelijkRendementMetVrijstellingen.kapitaalverzekeringen
attribute [artikel "Wet IB 2001" "5.31a"] WerkelijkRendementMetVrijstellingen.uitvaartverzekeringen

/-- The werkelijk rendement van bezittingen en schulden with the exemptions of art. 5.31a to 5.32a:
the actual return of all other items plus the counted part of each exempt category.

Art. 5.26 lid 1: «Het werkelijke rendement van bezittingen en schulden is het gezamenlijke bedrag
van alle voordelen die worden behaald met bezittingen en schulden.» The items of 5.31a to 5.32a
count only as those articles say. The result is what `inkomenVoorPersoonsgebondenAftrek` compares
(for partners first split with `toegerekendWerkelijkRendement`). -/
@[artikel "Wet IB 2001" "5.26 lid 1, 5.31a, 5.31b, 5.32, 5.32a"]
def werkelijkRendementMetVrijstellingen (q : Vrijstellingen) (s : Situatie)
    (x : WerkelijkRendementMetVrijstellingen) : Euro :=
  werkelijkRendement x.overig + werkelijkRendementContantGeld q s x.contantGeld
    + werkelijkRendementGroeneBeleggingen q s x.groeneBeleggingen
    + werkelijkRendementKapitaalverzekering q s x.kapitaalverzekeringen
    + (x.uitvaartverzekeringen.map (werkelijkRendementUitvaartverzekering q)).sum

/-! ## Facts -/

/-- With the tegenbewijsregeling your box 3 income is the lower of the deemed benefit and your
actual return floored at nil. -/
lemma inkomenVoorPersoonsgebondenAftrek_some (voordeel w : Euro) :
    inkomenVoorPersoonsgebondenAftrek voordeel (some w) = min voordeel (max 0 w) := by
  simp only [inkomenVoorPersoonsgebondenAftrek]
  split_ifs with h <;> simp only [werkelijkRendementTenMinsteNihil] at h ⊢
  · exact (min_eq_right h.le).symm
  · exact (min_eq_left (not_lt.mp h)).symm

/-- Invoking the tegenbewijsregeling can never raise your box 3 income. -/
theorem inkomenVoorPersoonsgebondenAftrek_le (voordeel : Euro) (werkelijk : Option Euro) :
    inkomenVoorPersoonsgebondenAftrek voordeel werkelijk ≤ voordeel := by
  cases werkelijk with
  | none => exact le_rfl
  | some w => rw [inkomenVoorPersoonsgebondenAftrek_some]; exact min_le_left _ _

/-- Art. 5.28 lid 2 holds by construction: when a negative net wealth shrinks with no money put
in or taken out, the vermogensaanwas is positive, and when it grows it is negative. -/
theorem vermogensaanwas_lid2 (i : WerkelijkRendementInvoer) (hs : i.stortingen = 0)
    (ho : i.onttrekkingen = 0) :
    (i.saldoBegin < i.saldoEinde → 0 < vermogensaanwas i) ∧
      (i.saldoEinde < i.saldoBegin → vermogensaanwas i < 0) := by
  simp only [vermogensaanwas, hs, ho]
  constructor <;> intro h <;> linarith

end NlTax.Box3
