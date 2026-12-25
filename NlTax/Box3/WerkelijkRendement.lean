import NlTax.Basic

/-!
# The future box 3: Wet werkelijk rendement box 3 (published, NOT in force)

This law taxes the actual return instead of a deemed one. Do not use this file for 2026 or 2027.

Status on 24 December 2026: in the Staatsblad since 21 December 2026, not in force. A royal decree
sets the start (art. IX), and none was published yet; the government intends 1 January 2029. The law
prints "2028", and art. VII puts the real start year in its place.

The texts, with the article numbers the Wet IB 2001 will have
* Stb. 2026, 488 (Kamerstuk 36 748), the Wet werkelijk rendement box 3.
* Stb. 2026, 489 (Kamerstuk 37 053), art. I, the novelle: financial instruments are taxed on
  realised gains. It starts together with the law it changes (art. VII lid 2).
* Stb. 2026, 484 (Kamerstuk 37 022), Belastingplan 2027, art. LXIA: the rate is 35,5% up to € 60.000
  and 38,5% above, instead of a flat 36%. Art. III onderdeel Aa of the same act puts this table in
  the art. 2.13 of today on 1 January 2029, also if this law starts later.

In this file, per person and calendar year
1. The figures (`Parameters`) and the losses carried to the next year (`Jaarstaat`).
2. The result on savings, debts and other assets, taxed on their yearly growth (5.6 to 5.14).
3. The result on real estate: rent or the vastgoedbijtelling, plus the gain on a sale (5.15 to
   5.25).
4. The result on financial instruments: income plus the gain on a sale at average cost (5.16, 5.26).
5. From result to tax: costs, heffingsvrij resultaat, losses and rate (`resultaat`, `inkomen`,
   `nieuwVerlies`, `belastbaarInkomen`, `belasting`).
6. Years in a row (`jaar`, `overJaren`) and partners (`jaarPartners`).
7. Special cases: small cash holdings (5.56 d), deemed disposals (5.31, 5.32, 5.37), options and
   forwards (5.29 to 5.30b), the loss of a deceased partner (5.67 lid 3) and the verzamelinkomen
   (2.18).

Left out (inputs or not modelled)
* valuation and classification, for example whether something is a financial instrument, or a cost
  an improvement or maintenance;
* usufruct and bare ownership (5.27, 5.28), the year in which an amount counts (5.62 to 5.64), loans
  between natural persons (5.57, 10a.30), cash settlement of options, mergers and liquidations (5.33
  to 5.36);
* emigration (5.37 lid 2), non-residents and part-year residents (5.12, 7.7), conserved income (2.8,
  5.66), minor children (2.15), the add-back of costs of crimes (5.39 lid 4);
* indexation after the start year (10.1) and the exempt assets of afdeling 5.4 other than small
  cash, such as inheritance claims (5.41), net annuities and net pensions (5.43 to 5.53);
* rounding: the published texts have no rule for it, so everything here is exact.

Open legal questions (the docstring named gives the choice made)
* Tax on a negative taxable income: art. LXIA dropped the floor at nil of 2.13 lid 2 (`belasting`
  keeps it, `tabel` does not).
* Whether set-off of carried losses stops at nil (`verrekendVerlies`).
* How much letting is «nagenoeg gehele periode» (`nagenoegGeheelVerhuurd`, the 90% of the
  explanation).
* Average acquisition price per taxpayer or per institution (`Positie.gemiddeldeVerkrijgingsprijs`).
* Whether an exercised option is also a deemed disposal (`Positie.verkrijgDoorUitoefening`: it is
  not).
* The cash amounts in the start year (`contantGeldBedragenArtVI2026`).
* Whether a deceased partner's loss can be set off in the year of death
  (`Jaarstaat.naOverlijdenPartner`).
-/

namespace NlTax.WerkelijkRendement

/-! ## 1. The figures, and the losses carried to the next year -/

/-- The rate table of art. 2.13, with the amounts as printed (Belastingplan 2027, art. LXIA).

«De belasting op het belastbare inkomen uit sparen en beleggen (afdeling 5.1 en afdeling 7.4) wordt
bepaald aan de hand van de volgende tabel.» Its rows are «– | € 60.000 | – | 35,5%» and «€ 60.000 |
– | € 21.300 | 38,5%». -/
@[artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA)"]
structure Tarieftabel where
  /-- Kolom II of the first row and kolom I of the second row (€ 60.000). -/
  schijfgrens : Euro
  /-- Kolom III of the second row, as printed (€ 21.300). -/
  bedragKolomIII : Euro
  /-- Kolom IV of the first row (35,5%). -/
  tarief1 : ℚ
  /-- Kolom IV of the second row (38,5%). -/
  tarief2 : ℚ

attribute [artikel "Wet werkelijk rendement box 3" "2.13 (BP 2027, art. LXIA), kolom I en II"]
  Tarieftabel.schijfgrens
attribute [artikel "Wet werkelijk rendement box 3" "2.13 (BP 2027, art. LXIA), kolom III"]
  Tarieftabel.bedragKolomIII
attribute [artikel "Wet werkelijk rendement box 3" "2.13 (BP 2027, art. LXIA), kolom IV"]
  Tarieftabel.tarief1 Tarieftabel.tarief2

/-- The adopted rates: 35,5% up to € 60.000, and above that € 21.300 plus 38,5% of the rest.

Belastingplan 2027 (Stb. 2026, 484), art. LXIA. € 21.300 is 35,5% of € 60.000, so the tax has no
jump there. Neither amount is in the indexation list of art. 10.1 as amended. -/
@[artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA)"]
def tariefAangenomen : Tarieftabel where
  schijfgrens := 60000
  bedragKolomIII := 21300
  tarief1 := pct 35.5
  tarief2 := pct 38.5

/-- Not the rate that will apply: the flat 36% that Belastingplan 2027 art. LXIA replaces, kept to
recompute the official examples that use it.

Stb. 2026, 488, art. 2.13 lid 1: «De belasting op het belastbare inkomen uit sparen en beleggen
(afdeling 5.1 en afdeling 7.4) bedraagt 36%.» It is written as two rows with the same rate; the
split at € 60.000 and the € 21.600 (36% of it) are this model's device. -/
@[modelkeuze "vervangen tarief (Stb. 2026, 488, art. 2.13); voor officiële voorbeelden met 36%"]
def tariefVlak36 : Tarieftabel where
  schijfgrens := 60000
  bedragKolomIII := 21600
  tarief1 := pct 36
  tarief2 := pct 36

/-- The figures of the new box 3 that a year's calculation needs. -/
@[artikel "Wet werkelijk rendement box 3" "2.13, 5.19, 5.40, 5.65"]
structure Parameters where
  /-- Art. 5.40: «Het heffingsvrije resultaat bedraagt € 1.800.» Per person; partners together get
  twice this (5.2 lid 3). Indexed from the year after the start year (art. VI, 10.1). -/
  heffingsvrijResultaat : Euro
  /-- Art. 5.65: the first € 500 of a negative income, which never becomes a loss. Per person.
  Indexed from the year after the start year. -/
  verliesdrempel : Euro
  /-- Art. 5.19 lid 1: «De vastgoedbijtelling wordt gesteld op 3,35% van de waarde van de
  onroerende zaak.» -/
  vastgoedbijtellingPercentage : ℚ
  /-- Art. 2.13: the rate table. -/
  tarief : Tarieftabel

attribute [artikel "Wet werkelijk rendement box 3" "5.40"] Parameters.heffingsvrijResultaat
attribute [artikel "Wet werkelijk rendement box 3" "5.65"] Parameters.verliesdrempel
attribute [artikel "Wet werkelijk rendement box 3" "5.19 lid 1"]
  Parameters.vastgoedbijtellingPercentage
attribute [artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA)"]
  Parameters.tarief

/-- The adopted figures for the start year: heffingsvrij resultaat € 1.800 (5.40), loss threshold
€ 500 (5.65), vastgoedbijtelling 3,35% (5.19) and the adopted rates (2.13).

Model simplification: calculations over several years use these figures in every year. The law
indexes the € 1.800 and the € 500 from the year after the start year, by amounts not yet known. -/
@[artikel "Wet werkelijk rendement box 3" "5.40, 5.65, 5.19, 2.13 (BP 2027 art. LXIA)"]
def pAangenomen : Parameters where
  heffingsvrijResultaat := 1800
  verliesdrempel := 500
  vastgoedbijtellingPercentage := pct 3.35
  tarief := tariefAangenomen

/-- Not the figures that will apply: those of the official examples in the explanation of the bill,
which use a flat 36%.

Kamerstuk 36 748 nr. 3, par. 8.1: «een vlak belastingtarief van 36%, een vastgoedbijtelling van
3,35%, een heffingsvrij resultaat van € 1.800 en een verliesdrempel van € 500». -/
@[modelkeuze "cijfers van de officiële voorbeelden (36 748 nr. 3): 36%, niet het aangenomen tarief"]
def pMvT : Parameters where
  heffingsvrijResultaat := 1800
  verliesdrempel := 500
  vastgoedbijtellingPercentage := pct 3.35
  tarief := tariefVlak36

/-- What one year passes on to the next: the losses still to be set off.

Art. 5.1: «de te verrekenen verliezen uit sparen en beleggen (afdeling 5.7)». Losses are personal,
are not indexed and do not expire. -/
@[artikel "Wet werkelijk rendement box 3" "5.1, 5.67 lid 1"]
structure Jaarstaat where
  /-- Losses of earlier years (5.65) not yet set off. -/
  teVerrekenenVerliezen : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.1, 5.67 lid 1"]
  Jaarstaat.teVerrekenenVerliezen

/-! ## 2. Savings, debts and other assets: yearly growth (5.6 to 5.14) -/

/-- The year's totals for everything taxed on yearly growth: savings, crypto held directly, claims
and all debts, including a mortgage on box 3 real estate. A field that is left out is nil.

Art. 5.6 lid 3: «Voor de toepassing van deze paragraaf worden onder bezittingen en schulden niet
verstaan: a. onroerende zaken [...]; b. financiële instrumenten.» Values are market values, and the
saldo may be negative. Benefits from own use of movables do not count (5.13). -/
@[artikel "Wet werkelijk rendement box 3" "5.6, 5.7, 5.8"]
structure BezittingenEnSchulden where
  /-- Market value of the saldo of assets and debts at the start of the year (5.8 lid 1). -/
  saldoBegin : Euro := 0
  /-- Market value of the saldo at the end of the year (5.8 lid 1). -/
  saldoEinde : Euro := 0
  /-- Deposits (5.9, 5.10), at market value; include purchase, improvement, selling and loan
  costs (5.10 lid 1), not maintenance (5.10 lid 2). -/
  stortingen : Euro := 0
  /-- Withdrawals (5.11), at market value. -/
  onttrekkingen : Euro := 0
  /-- Regular benefits received (5.7 lid 1: rente, dividend, winstuitkering, ...). -/
  reguliereVoordelen : Euro := 0
  /-- Interest due on debts, as a positive amount (5.7 lid 2: a negative regular benefit). -/
  verschuldigdeRente : Euro := 0

attribute [artikel "Wet werkelijk rendement box 3" "5.8 lid 1"]
  BezittingenEnSchulden.saldoBegin BezittingenEnSchulden.saldoEinde
attribute [artikel "Wet werkelijk rendement box 3" "5.9, 5.10"] BezittingenEnSchulden.stortingen
attribute [artikel "Wet werkelijk rendement box 3" "5.11"] BezittingenEnSchulden.onttrekkingen
attribute [artikel "Wet werkelijk rendement box 3" "5.7 lid 1"]
  BezittingenEnSchulden.reguliereVoordelen
attribute [artikel "Wet werkelijk rendement box 3" "5.7 lid 2"]
  BezittingenEnSchulden.verschuldigdeRente

/-- The vermogensaanwas: how much the net value grew in the year, apart from deposits and
withdrawals.

Art. 5.8 lid 1: «De vermogensaanwas van bezittingen en schulden bestaat uit het verschil tussen de
waarde in het economische verkeer aan het einde van het kalenderjaar van het saldo van bezittingen
en schulden en de waarde in het economische verkeer aan het begin van het kalenderjaar van het saldo
van bezittingen en schulden, verminderd met de stortingen en vermeerderd met de onttrekkingen.» Lid
2, on a negative saldo, holds because the saldo is signed. -/
@[artikel "Wet werkelijk rendement box 3" "5.8"]
def vermogensaanwas (b : BezittingenEnSchulden) : Euro :=
  b.saldoEinde - b.saldoBegin - b.stortingen + b.onttrekkingen

/-- The result on savings, debts and other assets: income received, minus interest due, plus the
vermogensaanwas.

Art. 5.6 lid 2: «De voordelen bestaan uit: a. de reguliere voordelen die worden getrokken uit
bezittingen en schulden; en b. de vermogensaanwas van het saldo van bezittingen en schulden.» Art.
5.7 lid 2: «Over schulden verschuldigde rente wordt aangemerkt als negatief regulier voordeel.» The
exemption for forgiven debt (5.14) is separate: `kwijtscheldingsvoordeelvrijstelling`. -/
@[artikel "Wet werkelijk rendement box 3" "5.6 lid 1-2, 5.7 lid 2"]
def resultaatBezittingenEnSchulden (b : BezittingenEnSchulden) : Euro :=
  b.reguliereVoordelen - b.verschuldigdeRente + vermogensaanwas b

/-- The exempt part of the benefit when creditors forgive a debt that cannot be collected: what is
above the heffingsvrij resultaat, the carried losses and this year's negative result together.

Art. 5.14 lid 1: such a benefit does not count «voor zover de voordelen groter zijn dan het
gezamenlijke bedrag van het heffingsvrije resultaat, de volgens afdeling 5.7 te verrekenen verliezen
en het bedrag in absolute zin dat aan negatief resultaat uit sparen en beleggen zou zijn behaald
zonder het prijsgeven.» `voordeel` is the benefit and `resultaatZonderPrijsgeven` the year's result
after costs without it. Subtract the exempt part from `resultaatBezittingenEnSchulden`. -/
@[artikel "Wet werkelijk rendement box 3" "5.14 lid 1"]
def kwijtscheldingsvoordeelvrijstelling (p : Parameters) (s : Jaarstaat)
    (voordeel resultaatZonderPrijsgeven : Euro) : Euro :=
  voorZoverMeerDan voordeel
    (p.heffingsvrijResultaat + s.teVerrekenenVerliezen + max 0 (-resultaatZonderPrijsgeven))

/-- The same exemption for a full-year partner, with both heffingsvrije resultaten and the joint
negative result.

Art. 5.14 lid 3: «wordt bij de toepassing van het eerste lid voor het heffingsvrije resultaat
gelezen: het heffingsvrije resultaat van de belastingplichtige en zijn partner», and the negative
result becomes the «negatief gezamenlijk resultaat uit sparen en beleggen». Model choice: lid 3 does
not mention carried losses, so the taxpayer's own (`s`) are used. -/
@[artikel "Wet werkelijk rendement box 3" "5.14 lid 3"]
def kwijtscheldingsvoordeelvrijstellingPartners (p : Parameters) (s : Jaarstaat)
    (voordeel gezamenlijkResultaatZonderPrijsgeven : Euro) : Euro :=
  voorZoverMeerDan voordeel
    (2 * p.heffingsvrijResultaat + s.teVerrekenenVerliezen
      + max 0 (-gezamenlijkResultaatZonderPrijsgeven))

/-! ## 3. Real estate (5.15 to 5.25) -/

/-- One property in one calendar year.

Rent, letting and gain are nil or "no" when left out. Model simplification: the value, the letting
status and the gain on a sale are inputs. `nagenoegGeheelVerhuurd` gives the 90% test for the
letting status, `vervreemdingsvoordeel` the gain. -/
@[artikel "Wet werkelijk rendement box 3" "5.15, 5.19, 5.20"]
structure OnroerendeZaak where
  /-- The value of art. 5.20: the WOZ value for a home, otherwise the market value at the start of
  the year. -/
  waarde : Euro
  /-- Days in the calendar year (365 or 366). -/
  dagenInJaar : ℕ
  /-- Days of the year the object belongs to the assets and is not under construction. -/
  dagenInBezitNietInAanbouw : ℕ
  /-- Gross regular benefits of the year (5.18 lid 1: rent, lease, use fees, ...), at
  arm's-length terms (5.18 lid 3); own use is not a regular benefit (5.15 lid 6). -/
  reguliereVoordelen : Euro := 0
  /-- 5.15 lid 2 a: let or leased «gedurende de gehele of nagenoeg gehele periode in het
  kalenderjaar waarin de onroerende zaak tot de bezittingen behoort en niet in aanbouw is». -/
  verhuurdNagenoegGeheel : Bool := false
  /-- The gain on a sale or deemed disposal in the year (5.15 lid 1 b, 5.21); may be negative. -/
  vervreemdingsvoordeel : Euro := 0

attribute [artikel "Wet werkelijk rendement box 3" "5.20"] OnroerendeZaak.waarde
attribute [artikel "Wet werkelijk rendement box 3" "5.19 lid 2"]
  OnroerendeZaak.dagenInJaar OnroerendeZaak.dagenInBezitNietInAanbouw
attribute [artikel "Wet werkelijk rendement box 3" "5.18 lid 1"] OnroerendeZaak.reguliereVoordelen
attribute [artikel "Wet werkelijk rendement box 3" "5.15 lid 2 onderdeel a, lid 4"]
  OnroerendeZaak.verhuurdNagenoegGeheel
attribute [artikel "Wet werkelijk rendement box 3" "5.15 lid 1 onderdeel b, 5.21"]
  OnroerendeZaak.vervreemdingsvoordeel

/-- Whether a property counts as let for (nearly) all the time: at least 90% of the days.

The law only says «nagenoeg gehele periode» (5.15 lid 2 a). The 90% is in the explanation (Kamerstuk
36 748 nr. 3). For a whole year: «In een regulier kalenderjaar wordt uitgegaan van 328 dagen (90%
van 365 dagen), in een schrikkeljaar 329 dagen (90% van 366 dagen).» For a shorter period:
«gedurende ten minste 90% van de periode in het kalenderjaar waarin die onroerende zaak tot de
bezittingen behoort en niet in aanbouw is».

`periode` is the number of days owned and not under construction. Model choice: 90% is rounded down
for a whole year, as in the explanation, and not rounded for a shorter period. Rounding down there
would let a property held for one day and never let count as let. -/
@[modelkeuze "de 90% uit de toelichting; de wet zegt alleen 'nagenoeg gehele periode'"]
def nagenoegGeheelVerhuurd (verhuurdeDagen periode dagenInJaar : ℕ) : Bool :=
  if periode = dagenInJaar then decide (9 * periode / 10 ≤ verhuurdeDagen)
  else decide (9 * periode ≤ 10 * verhuurdeDagen)

/-- The vastgoedbijtelling: 3,35% of the value of a property, by days when it was owned or finished
for only part of the year.

Art. 5.19: «1. De vastgoedbijtelling wordt gesteld op 3,35% van de waarde van de onroerende zaak. 2.
Indien een onroerende zaak een gedeelte van het kalenderjaar tot de bezittingen behoort of een
gedeelte van het kalenderjaar in aanbouw is, wordt de vastgoedbijtelling gesteld op 3,35% van de
waarde van die onroerende zaak, gedeeld door het totale aantal dagen in het kalenderjaar en
vermenigvuldigd met het aantal dagen in het kalenderjaar dat de onroerende zaak tot de bezittingen
behoort en niet in aanbouw is.» Under construction all year is 0 days, so nil. -/
@[artikel "Wet werkelijk rendement box 3" "5.19"]
def vastgoedbijtelling (p : Parameters) (o : OnroerendeZaak) : Euro :=
  if o.dagenInBezitNietInAanbouw = o.dagenInJaar then
    p.vastgoedbijtellingPercentage * o.waarde
  else
    p.vastgoedbijtellingPercentage * o.waarde / (o.dagenInJaar : ℚ)
      * (o.dagenInBezitNietInAanbouw : ℚ)

/-- What a property adds each year: the rent when it was let (nearly) all the time or when the rent
is higher than the vastgoedbijtelling, and otherwise the vastgoedbijtelling.

Art. 5.15 lid 2: «De reguliere voordelen worden in aanmerking genomen indien: a. de onroerende zaak
is verhuurd of verpacht gedurende de gehele of nagenoeg gehele periode [...]; of b. het bedrag van
de reguliere voordelen ter zake van de onroerende zaak in het kalenderjaar hoger is dan het bedrag
van de vastgoedbijtelling.» The test is on the rent before costs; costs come off later (5.38), also
from the vastgoedbijtelling. -/
@[artikel "Wet werkelijk rendement box 3" "5.15 lid 1 onderdeel a, lid 2"]
def reguliereVoordelenDanWelVastgoedbijtelling (p : Parameters) (o : OnroerendeZaak) : Euro :=
  if o.verhuurdNagenoegGeheel = true ∨ vastgoedbijtelling p o < o.reguliereVoordelen then
    o.reguliereVoordelen
  else
    vastgoedbijtelling p o

/-- The result on a property: its yearly amount plus the gain on a sale.

Art. 5.15 lid 1: «Het resultaat dat wordt behaald met een onroerende zaak is het gezamenlijke bedrag
van: a. de voordelen die worden getrokken uit een onroerende zaak (reguliere voordelen) dan wel de
vastgoedbijtelling, bedoeld in artikel 5.19; en b. het voordeel dat wordt behaald bij de
vervreemding van een onroerende zaak (vervreemdingsvoordeel).» -/
@[artikel "Wet werkelijk rendement box 3" "5.15 lid 1"]
def resultaatOnroerendeZaak (p : Parameters) (o : OnroerendeZaak) : Euro :=
  reguliereVoordelenDanWelVastgoedbijtelling p o + o.vervreemdingsvoordeel

/-- The selling price after the seller's costs.

Art. 5.22 lid 1: «Onder overdrachtsprijs wordt verstaan: de tegenprestatie bij de vervreemding,
verminderd met de ten laste van de vervreemder komende kosten ter zake van de vervreemding.» For a
gift or a price others would not have agreed, the caller passes the market value (lid 2). -/
@[artikel "Wet werkelijk rendement box 3" "5.22 lid 1"]
def overdrachtsprijs (tegenprestatie kosten : Euro) : Euro :=
  tegenprestatie - kosten

/-- The acquisition price, including the buyer's costs.

Art. 5.23 lid 1: «Onder verkrijgingsprijs wordt verstaan: de tegenprestatie bij de verkrijging,
vermeerderd met de ten laste van de verkrijger gekomen kosten ter zake van de verkrijging.» Lid 2
(market value) is the caller's, as for `overdrachtsprijs`. -/
@[artikel "Wet werkelijk rendement box 3" "5.23 lid 1"]
def verkrijgingsprijs (tegenprestatie kosten : Euro) : Euro :=
  tegenprestatie + kosten

/-- The acquisition price after an improvement to a property: the cost of the improvement is added.

Art. 5.25 lid 2: «Indien op enig tijdstip na de vaststelling van de verkrijgingsprijs verbeteringen
worden aangebracht aan een onroerende zaak, wordt de verkrijgingsprijs verhoogd met het bedrag van
de kosten die zijn gemaakt ten behoeve van die verbeteringen.» -/
@[artikel "Wet werkelijk rendement box 3" "5.25 lid 2"]
def verkrijgingsprijsNaVerbetering (vp verbeteringskosten : Euro) : Euro :=
  vp + verbeteringskosten

/-- The gain on a sale: selling price minus acquisition price.

Art. 5.21: «De vervreemdingsvoordelen worden gesteld op de overdrachtsprijs, verminderd met de
verkrijgingsprijs.» -/
@[artikel "Wet werkelijk rendement box 3" "5.21"]
def vervreemdingsvoordeel (op vp : Euro) : Euro :=
  op - vp

/-! ## 4. Financial instruments (5.16, 5.18, 5.26) -/

/-- A holding of financial instruments of one kind, for the average-cost rule of art. 5.26: the
number of units and their total acquisition price. -/
@[artikel "Wet werkelijk rendement box 3" "5.26 (Stb. 2026, 489, onderdeel H)"]
structure Positie where
  /-- Number of units held. -/
  aantal : ℚ
  /-- Total acquisition price of the units held (5.23). -/
  verkrijgingsprijs : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.26 lid 1 (Stb. 2026, 489, onderdeel H)"]
  Positie.aantal
attribute [artikel "Wet werkelijk rendement box 3" "5.23, 5.26 (Stb. 2026, 489, onderdeel H)"]
  Positie.verkrijgingsprijs

/-- A holding that exists when the regime starts: its market value at that moment is its acquisition
price, whether higher or lower than what was paid.

Art. 10a.31 lid 1 (novelle, onderdeel Q): for real estate and financial instruments «die bij aanvang
van het kalenderjaar 2028 reeds tot de bezittingen, bedoeld in artikel 5.4, behoren, wordt de
verkrijgingsprijs gesteld op de waarde in het economische verkeer van die bezittingen aan het begin
van het kalenderjaar 2028.» Art. VII lid 3 puts the real start year in place of 2028. -/
@[artikel "Wet werkelijk rendement box 3" "10a.31 lid 1 (Stb. 2026, 489, onderdeel Q)"]
def Positie.bijAanvang (aantal : ℚ) (waardeBeginStartjaar : Euro) : Positie :=
  ⟨aantal, waardeBeginStartjaar⟩

/-- The average acquisition price per unit.

Art. 5.26 lid 1 (novelle, onderdeel H): «Indien de belastingplichtige aandelen of winstbewijzen van
eenzelfde soort heeft met een verschillende verkrijgingsprijs, wordt de verkrijgingsprijs van die
aandelen, onderscheidenlijk winstbewijzen, gesteld op de gemiddelde verkrijgingsprijs van die
aandelen, onderscheidenlijk winstbewijzen. De eerste zin is van overeenkomstige toepassing op andere
financiële instrumenten.» Model choice: one average per taxpayer and kind, as the text reads.
Whether it is per institution is an open question in parliament. -/
@[artikel "Wet werkelijk rendement box 3" "5.26 lid 1 (Stb. 2026, 489, onderdeel H)"]
def Positie.gemiddeldeVerkrijgingsprijs (q : Positie) : Euro :=
  q.verkrijgingsprijs / q.aantal

/-- The holding after buying `n` more units for the acquisition price `vp` (5.23 lid 1). Both are
added to the totals, which gives the average of 5.26 lid 1. -/
@[artikel "Wet werkelijk rendement box 3" "5.23 lid 1, 5.26 lid 1"]
def Positie.verkrijg (q : Positie) (n : ℚ) (vp : Euro) : Positie :=
  ⟨q.aantal + n, q.verkrijgingsprijs + vp⟩

/-- Selling `n` units for the transfer price `op`: the gain at average cost, and the holding that is
left, which keeps that average.

Art. 5.26 lid 2: «Indien bij een vervreemding een verkrijgingsprijs in aanmerking is genomen met
toepassing van het eerste lid, wordt bij de berekening van de verkrijgingsprijs van de
niet-vervreemde aandelen, winstbewijzen, onderscheidenlijk andere financiële instrumenten, uitgegaan
van de bij die vervreemding in aanmerking genomen verkrijgingsprijs.» Assumes `0 < n ≤ q.aantal`. -/
@[artikel "Wet werkelijk rendement box 3" "5.21, 5.26 lid 1-2 (Stb. 2026, 489, onderdeel H)"]
def Positie.vervreemd (q : Positie) (n : ℚ) (op : Euro) : Euro × Positie :=
  (vervreemdingsvoordeel op (n * q.gemiddeldeVerkrijgingsprijs),
    ⟨q.aantal - n, q.verkrijgingsprijs - n * q.gemiddeldeVerkrijgingsprijs⟩)

/-- The year's totals for financial instruments, such as shares and investment funds (5.16 lid 2).
The gains come from `Positie.vervreemd`. A field that is left out is nil. -/
@[artikel "Wet werkelijk rendement box 3" "5.16, 5.18 (Stb. 2026, 489, onderdelen D en F)"]
structure FinancieleInstrumenten where
  /-- Regular benefits (5.18 lid 1: rente, dividend, winstuitkering, ...). -/
  reguliereVoordelen : Euro := 0
  /-- Interest due on financial instruments, as a positive amount (5.18 lid 2). -/
  verschuldigdeRente : Euro := 0
  /-- Sum of the disposal gains of the year (5.16 lid 1 b); may be negative. -/
  vervreemdingsvoordelen : Euro := 0

attribute [artikel "Wet werkelijk rendement box 3" "5.16 lid 1 a, 5.18 lid 1 (Stb. 2026, 489)"]
  FinancieleInstrumenten.reguliereVoordelen
attribute [artikel "Wet werkelijk rendement box 3" "5.18 lid 2 (Stb. 2026, 489, onderdeel F)"]
  FinancieleInstrumenten.verschuldigdeRente
attribute [artikel "Wet werkelijk rendement box 3" "5.16 lid 1 onderdeel b, 5.21, 5.26"]
  FinancieleInstrumenten.vervreemdingsvoordelen

/-- The result on financial instruments: income minus interest due, plus the gains on sales.

Art. 5.16 lid 1 (novelle, onderdeel D): «Het resultaat dat wordt behaald met financiële instrumenten
is het gezamenlijke bedrag van: a. de voordelen die worden getrokken uit financiële instrumenten
(reguliere voordelen); en b. de voordelen die worden behaald bij de vervreemding van financiële
instrumenten (vervreemdingsvoordelen).» Art. 5.18 lid 2: «Over financiële instrumenten verschuldigde
rente wordt aangemerkt als negatief regulier voordeel.» -/
@[artikel "Wet werkelijk rendement box 3" "5.16 lid 1, 5.18 lid 2 (Stb. 2026, 489)"]
def resultaatFinancieleInstrumenten (f : FinancieleInstrumenten) : Euro :=
  f.reguliereVoordelen - f.verschuldigdeRente + f.vervreemdingsvoordelen

/-! ## 5. From result to tax -/

/-- The result of the year: the three results together, less costs. It may be negative.

Art. 5.3: «Resultaat uit sparen en beleggen is het gezamenlijke bedrag van: a. het resultaat dat
wordt behaald met bezittingen en schulden (paragraaf 5.3.1); en b. het resultaat dat wordt behaald
met onroerende zaken of financiële instrumenten (paragraaf 5.3.2); verminderd met de aftrekbare
kosten (paragraaf 5.3.3).» `onroerendeZaken` is the sum over all properties. `aftrekbareKosten` are
the costs of 5.38 lid 1, after the exclusions of 5.39. Interest is never a cost here (5.39 lid 1).
-/
@[artikel "Wet werkelijk rendement box 3" "5.3"]
def resultaat
    (bezittingenEnSchulden onroerendeZaken financieleInstrumenten aftrekbareKosten : Euro) : Euro :=
  bezittingenEnSchulden + onroerendeZaken + financieleInstrumenten - aftrekbareKosten

/-- The part of the persoonsgebonden aftrek that reduces box 3 income: what box 1 left, at most the
positive income. It never creates or increases a loss.

Art. 6.2 lid 2, as changed by Stb. 2026, 488, art. I onderdeel S: «Voorzover de persoonsgebonden
aftrek het inkomen uit werk en woning van het kalenderjaar niet vermindert, vermindert de aftrek het
inkomen uit sparen en beleggen van het kalenderjaar, maar niet verder dan tot nihil.» `restant` is
what box 1 left, and `inkomenVoorAftrek` is `inkomen p r 0`. -/
@[artikel "Wet werkelijk rendement box 3" "6.2 lid 2 (art. I onderdeel S)"]
def persoonsgebondenAftrekSparenEnBeleggen (restant inkomenVoorAftrek : Euro) : Euro :=
  min restant (max 0 inkomenVoorAftrek)

/-- Box 3 income of the year: a positive result less the heffingsvrij resultaat (not below nil),
less the personal deduction. A negative result gets no heffingsvrij resultaat.

Art. 5.2 lid 1: «Inkomen uit sparen en beleggen is het resultaat uit sparen en beleggen, verminderd,
voor zover dit resultaat positief is, met het heffingsvrije resultaat en verminderd met de
persoonsgebonden aftrek.» `r` is the result and `pga` the personal deduction for box 3
(`persoonsgebondenAftrekSparenEnBeleggen`). -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 1"]
def inkomen (p : Parameters) (r pga : Euro) : Euro :=
  (if 0 < r then verminderdTotNihil r p.heffingsvrijResultaat else r) - pga

/-- The joint income of full-year partners before the personal deduction: a positive joint result
less twice the heffingsvrij resultaat (not below nil), or the whole negative result.

Art. 5.2 lid 3: «Het gezamenlijke inkomen uit sparen en beleggen is het gezamenlijke resultaat uit
sparen en beleggen van de belastingplichtige en zijn partner, verminderd, voor zover dit
gezamenlijke resultaat positief is, met het heffingsvrije resultaat van de belastingplichtige en
zijn partner [...]». -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 3"]
def gezamenlijkInkomenVoorAftrek (p : Parameters)
    (resultaatBelastingplichtige resultaatPartner : Euro) : Euro :=
  let r := resultaatBelastingplichtige + resultaatPartner
  if 0 < r then verminderdTotNihil r (2 * p.heffingsvrijResultaat) else r

/-- The income of one full-year partner: their share of the joint income, less their part of the
personal deduction.

Art. 5.2 lid 2: «het op grond van artikel 2.17 aan hem toegerekende gedeelte van het gezamenlijke
inkomen uit sparen en beleggen vóór vermindering met de persoonsgebonden aftrek, verminderd met het
op grond van artikel 2.17 aan hem toegerekende gedeelte van de persoonsgebonden aftrek.» The
partners choose `aandeel` every year (2.17 lid 2). The law does not say that it lies between 0 and
1, so that is left to the caller. -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 2, 2.17 lid 2"]
def inkomenPartner (gezamenlijk : Euro) (aandeel : ℚ) (pgaAandeel : Euro) : Euro :=
  aandeel * gezamenlijk - pgaAandeel

/-- The split when the partners chose none: half each.

Art. 2.17 lid 3, as changed by Stb. 2026, 488, art. I onderdeel G: «Een gemeenschappelijk
inkomensbestanddeel wordt geacht bij de belastingplichtige en zijn partner voor de helft op te komen
[...] voorzover zij daarvoor geen onderlinge verhouding hebben gekozen.» -/
@[artikel "Wet werkelijk rendement box 3" "2.17 lid 3 (art. I onderdeel G)"]
def aandeelZonderKeuze : ℚ := 1 / 2

/-- The loss of the year: the part of a negative income above € 500. The first € 500 is lost in
every loss year.

Art. 5.65: «Indien de berekening van het inkomen uit sparen en beleggen leidt tot een negatief
bedrag, dan wordt dit aangemerkt als een verlies uit sparen en beleggen voor zover dit bedrag in
absolute zin hoger is dan € 500.» For partners the threshold applies per person, after the split. -/
@[artikel "Wet werkelijk rendement box 3" "5.65"]
def nieuwVerlies (p : Parameters) (i : Euro) : Euro :=
  if i < 0 then voorZoverMeerDan (-i) p.verliesdrempel else 0

/-- How much of the carried losses `c` is set off against this year's income `i`: as much as
possible, but not below an income of nil.

Art. 5.67 lid 1: «Het verlies uit sparen en beleggen wordt verrekend met de inkomens uit sparen en
beleggen van de volgende kalenderjaren.» So set-off is not optional, only goes forward and has no
time limit. Model choice: the law does not say that it stops at nil, nor which year's loss goes
first. The order changes no amount, because losses do not expire. -/
@[modelkeuze "verrekening niet verder dan tot nihil; de wet zwijgt daarover (5.1, 5.67 lid 1)"]
def verrekendVerlies (i c : Euro) : Euro :=
  min (max 0 i) c

/-- The taxable income: income less the losses set off. A negative income stays negative here;
`belasting` deals with it.

Art. 5.1: «Belastbaar inkomen uit sparen en beleggen is het inkomen uit sparen en beleggen,
verminderd met de te verrekenen verliezen uit sparen en beleggen (afdeling 5.7).» -/
@[artikel "Wet werkelijk rendement box 3" "5.1"]
def belastbaarInkomen (i c : Euro) : Euro :=
  i - verrekendVerlies i c

/-- The rate table of art. 2.13 applied literally; for a negative income it gives a negative amount.

«... bedraagt de belasting het in kolom III vermelde bedrag, vermeerderd met het bedrag dat wordt
berekend door het in kolom IV vermelde percentage te nemen van het gedeelte van het belastbare
inkomen uit sparen en beleggen dat het in kolom I vermelde bedrag te boven gaat» (Belastingplan
2027, art. LXIA). The first row has no amount in kolom I and III. -/
@[artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA)"]
def tabel (t : Tarieftabel) (x : Euro) : Euro :=
  if x ≤ t.schijfgrens then t.tarief1 * x
  else t.bedragKolomIII + t.tarief2 * (x - t.schijfgrens)

/-- The box 3 tax: the rate table, with no tax on a negative taxable income.

Model choice: art. 2.13 in Stb. 2026, 488 has a lid 2 for this («Indien het belastbare inkomen uit
sparen en beleggen negatief is, wordt het voor de toepassing van het eerste lid gesteld op nihil.»).
Belastingplan 2027 art. LXIA replaces the article without it, and no official comment on that was
found. We keep the floor: the explanation says that the tax «kan echter niet lager dan nihil worden»
(Kamerstuk 36 748 nr. 3, par. 3.5). -/
@[modelkeuze "geen belasting bij een negatief belastbaar inkomen; art. 2.13 zwijgt daarover"]
def belasting (p : Parameters) (bi : Euro) : Euro :=
  tabel p.tarief (max 0 bi)

/-! ## 6. Years in a row, and partners -/

/-- One year from its income `i`: the tax after set-off of carried losses, and the losses to carry
into the next year.

The carried losses go down by the set-off and up by this year's loss (5.1, 5.65, 5.67 lid 1, 2.13).
-/
@[artikel "Wet werkelijk rendement box 3" "5.1, 5.65, 5.67 lid 1, 2.13"]
def jaarInkomen (p : Parameters) (s : Jaarstaat) (i : Euro) : Euro × Jaarstaat :=
  (belasting p (belastbaarInkomen i s.teVerrekenenVerliezen),
    ⟨s.teVerrekenenVerliezen - verrekendVerlies i s.teVerrekenenVerliezen + nieuwVerlies p i⟩)

/-- One year of a single person from the result `r` of art. 5.3, without personal deduction: the
tax, and the losses to carry on. -/
@[artikel "Wet werkelijk rendement box 3" "5.1, 5.2 lid 1, 5.65, 5.67 lid 1, 2.13"]
def jaar (p : Parameters) (s : Jaarstaat) (r : Euro) : Euro × Jaarstaat :=
  jaarInkomen p s (inkomen p r 0)

/-- Several years in a row for a single person, from the losses `s` and the result of each year: the
total tax, and the losses to carry on. Losses only go forward (5.67 lid 1: «van de volgende
kalenderjaren»). -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 1"]
def overJaren (p : Parameters) : Jaarstaat → List Euro → Euro × Jaarstaat
  | s, [] => (0, s)
  | s, r :: rs =>
    let dit := jaar p s r
    let rest := overJaren p dit.2 rs
    (dit.1 + rest.1, rest.2)

/-- The total tax over the years from the start of the regime, when no losses exist yet. -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 1"]
def belastingOverJaren (p : Parameters) (resultaten : List Euro) : Euro :=
  (overJaren p ⟨0⟩ resultaten).1

/-- One year of full-year partners, without personal deduction: the tax and the losses to carry on,
first for the taxpayer and then for the partner.

The joint income is split with `aandeel` for the taxpayer and `1 - aandeel` for the partner. Each
partner then has an own loss threshold, own carried losses and an own € 60.000 bracket. -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 2-3, 2.17 lid 2, 5.65, 5.67"]
def jaarPartners (p : Parameters) (sB sP : Jaarstaat) (rB rP : Euro) (aandeel : ℚ) :
    (Euro × Jaarstaat) × (Euro × Jaarstaat) :=
  let g := gezamenlijkInkomenVoorAftrek p rB rP
  (jaarInkomen p sB (inkomenPartner g aandeel 0),
    jaarInkomen p sP (inkomenPartner g (1 - aandeel) 0))

/-! ## 7. Special cases

### Small cash holdings (5.56 onderdeel d, art. VI lid 2) -/

/-- The exempt amounts for money, chip money and vouchers, per taxpayer and for full-year partners
together (5.56 onderdeel d). Indexed yearly (10.1 lid 1). -/
@[artikel "Wet werkelijk rendement box 3" "5.56 onderdeel d"]
structure ContantGeldBedragen where
  /-- «voor een bedrag van in totaal € 661» (as printed in the law). -/
  bedrag : Euro
  /-- «voor de belastingplichtige en zijn partner gezamenlijk op € 1.322» (as printed). -/
  bedragPartners : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.56 onderdeel d"]
  ContantGeldBedragen.bedrag ContantGeldBedragen.bedragPartners

/-- The cash amounts as printed in the law, € 661 and € 1.322 (Stb. 2026, 488, art. 5.56 d). They
are those of 2025: «De vrijstelling geldt tot een bedrag van € 661 (bedrag 2025).» (Kamerstuk
36 748, nr. 6). They never apply: art. VI lid 2 replaces them at the start
(`contantGeldBedragenArtVI2026`). -/
@[artikel "Wet werkelijk rendement box 3" "5.56 onderdeel d (bedragen als in Stb. 2026, 488)"]
def contantGeldBedragenStaatsblad : ContantGeldBedragen where
  bedrag := 661
  bedragPartners := 1322

/-- The cash amounts of 2026, € 672 and € 1.344, standing in for those of the start year.

Art. VI lid 2 (Stb. 2026, 488) replaces the printed amounts «door de bedragen die zijn vermeld in
artikel 5.10, onderdeel d, van die wet zoals dat luidde op 31 december 2027», read as the day before
the real start (art. VII lid 6), and then indexes them once more.

Model simplification: this uses the amounts of art. 5.10 onderdeel d on 1 January 2026, so the real
ones will be higher if prices rise. In 2027 they are already € 683 and € 1.366 (Stcrt. 2026, 43889,
art. I onderdeel X; `vrijstellingen2027`). -/
@[artikel "Wet werkelijk rendement box 3"
  "art. VI lid 2 a, 5.56 onderdeel d; bedragen Wet IB 2001 art. 5.10 onderdeel d (2026)"]
def contantGeldBedragenArtVI2026 : ContantGeldBedragen where
  bedrag := 672
  bedragPartners := 1344

/-- The exempt amount that applies: the joint amount for full-year partners, otherwise the amount
per taxpayer.

Art. 5.56 onderdeel d: «geld, elektronisch geld in de vorm van een chipkaart, alsmede
vermogensrechten die zijn bestemd voor het doen van consumentenaankopen zoals cadeaubonnen, voor een
bedrag van in totaal € 661, met dien verstande dat indien de belastingplichtige gedurende het gehele
kalenderjaar dezelfde partner heeft of voor de toepassing van artikel 2.17 geacht wordt te hebben
gehad, het genoemde bedrag voor de belastingplichtige en zijn partner gezamenlijk op € 1.322 wordt
gesteld». -/
@[artikel "Wet werkelijk rendement box 3" "5.56 aanhef en onderdeel d"]
def contantGeldDrempel (v : ContantGeldBedragen) (partnerHeleJaar : Bool) : Euro :=
  if partnerHeleJaar then v.bedragPartners else v.bedrag

/-- The part of cash, chip money and vouchers that counts as an asset: what is above the exempt
amount («Tot de bezittingen behoren niet: [...] voor een bedrag van in totaal € 661»).

For full-year partners `bedrag` is the joint amount. How the part that counts is split over the
partners is not in the text and is left to the caller. -/
@[artikel "Wet werkelijk rendement box 3" "5.56 aanhef en onderdeel d"]
def contantGeldBezitting (v : ContantGeldBedragen) (partnerHeleJaar : Bool) (bedrag : Euro) :
    Euro :=
  voorZoverMeerDan bedrag (contantGeldDrempel v partnerHeleJaar)

/-- The year's totals with cash added at the start and the end of the year, each time only the part
above the exempt amount (5.56 onderdeel d, 5.8 lid 1).

Model simplification: money that moves into or out of the exempt part during the year is a deposit
or withdrawal that the caller books in `b`. -/
@[artikel "Wet werkelijk rendement box 3" "5.56 aanhef en onderdeel d, 5.8 lid 1"]
def BezittingenEnSchulden.metContantGeld (b : BezittingenEnSchulden) (v : ContantGeldBedragen)
    (partnerHeleJaar : Bool) (bedragBegin bedragEinde : Euro) : BezittingenEnSchulden :=
  { b with
    saldoBegin := b.saldoBegin + contantGeldBezitting v partnerHeleJaar bedragBegin
    saldoEinde := b.saldoEinde + contantGeldBezitting v partnerHeleJaar bedragEinde }

/-! ### Deemed disposals at market value (5.31, 5.32, 5.37 lid 1) -/

/-- The gain of a deemed disposal at market value: market value less acquisition price, without
selling costs.

Art. 5.31: «Indien een onroerende zaak of een deel daarvan op enig tijdstip niet meer tot de
bezittingen behoort, wordt die onroerende zaak, onderscheidenlijk dat deel daarvan, op het
onmiddellijk daaraan voorafgaande tijdstip geacht te zijn vervreemd tegen de waarde in het
economische verkeer op dat tijdstip». Art. 5.32 says the same for financial instruments and
art. 5.37 lid 1 for a death. -/
@[artikel "Wet werkelijk rendement box 3" "5.31, 5.32, 5.37 lid 1, 5.21, 5.22 lid 1"]
def fictiefVervreemdingsvoordeel (waardeEconomischVerkeer verkrijgingsprijs : Euro) : Euro :=
  vervreemdingsvoordeel (overdrachtsprijs waardeEconomischVerkeer 0) verkrijgingsprijs

/-- A property in the year it leaves box 3 without a sale, for example a let home that becomes the
own home, or on a death: the gain at market value `waarde` against acquisition price `vp` is added
to the year's gain (5.31, 5.37 lid 1).

A gift is a real disposal at market value (5.22 lid 2), with the same gain. The caller sets the days
of ownership (5.19 lid 2). -/
@[artikel "Wet werkelijk rendement box 3" "5.31, 5.37 lid 1, 5.15 lid 1 onderdeel b"]
def OnroerendeZaak.metFictieveVervreemding (o : OnroerendeZaak) (waarde vp : Euro) :
    OnroerendeZaak :=
  { o with
    vervreemdingsvoordeel := o.vervreemdingsvoordeel + fictiefVervreemdingsvoordeel waarde vp }

/-- Units that leave the holding without a sale: the gain at their market value `waarde` (of the `n`
units together), at average cost like a sale.

Art. 5.32 (novelle, onderdeel L): «Indien een financieel instrument of een deel daarvan op enig
tijdstip niet meer tot de bezittingen en schulden behoort, wordt dat financiële instrument,
onderscheidenlijk dat deel daarvan, op het onmiddellijk daaraan voorafgaande tijdstip geacht te zijn
vervreemd tegen de waarde in het economische verkeer op dat tijdstip». An option that expires
unexercised leaves at value nil. Assumes `0 < n ≤ q.aantal`. -/
@[artikel "Wet werkelijk rendement box 3" "5.32 (Stb. 2026, 489, onderdeel L), 5.21, 5.26"]
def Positie.fictiefVervreemd (q : Positie) (n : ℚ) (waarde : Euro) : Euro × Positie :=
  q.vervreemd n (overdrachtsprijs waarde 0)

/-- The gains taxed in the year of death, first for real estate and then for financial instruments,
as if all of it had been sold at market value.

Art. 5.37 lid 1 (novelle, onderdeel P): «Indien de belastingplichtige door overlijden ophoudt
binnenlands belastingplichtig te zijn, worden de onroerende zaken of financiële instrumenten op het
onmiddellijk daaraan voorafgaande tijdstip geacht te zijn vervreemd tegen de waarde in het
economische verkeer op dat tijdstip». Each property is (market value, acquisition price) and each
holding comes with its market value. Other assets need no such rule: 5.12 lid 2 values them at the
end of the tax liability. -/
@[artikel "Wet werkelijk rendement box 3" "5.37 lid 1 (Stb. 2026, 489, onderdeel P), 5.21, 5.26"]
def vervreemdingsvoordelenBijOverlijden (onroerendeZaken : List (Euro × Euro))
    (posities : List (Positie × Euro)) : Euro × Euro :=
  ((onroerendeZaken.map fun z => fictiefVervreemdingsvoordeel z.1 z.2).sum,
    (posities.map fun q => fictiefVervreemdingsvoordeel q.2 q.1.verkrijgingsprijs).sum)

/-! ### Options and forwards (5.29 to 5.30b) -/

/-- Buying `n` units by exercising a call option or a forward: the price paid for the right
(`vpRecht`) is part of the units' acquisition price.

Art. 5.29 lid 1 (Stb. 2026, 488, as changed by the novelle): «Indien een koopoptie op een of meer
financiële instrumenten wordt uitgeoefend, wordt de verkrijgingsprijs van de koopoptie gerekend tot
de verkrijgingsprijs van het verworven financiële instrument». Art. 5.30a lid 1 says the same
for a forward. `vpInstrumenten` is the strike plus purchase costs.

Model choice: the exercised right has no gain or loss of its own under 5.32, because its price would
then count twice. The text does not say so in so many words. The caller removes the right from its
own holding. -/
@[artikel "Wet werkelijk rendement box 3" "5.29 lid 1, 5.30a lid 1 (Stb. 2026, 489, I en K)"]
def Positie.verkrijgDoorUitoefening (q : Positie) (n : ℚ) (vpInstrumenten vpRecht : Euro) :
    Positie :=
  q.verkrijg n (vpInstrumenten + vpRecht)

/-- Selling `n` units by exercising a put option or a forward: the price paid for the right
(`vpRecht`) is a selling cost, so it lowers the gain.

Art. 5.30 lid 1 (Stb. 2026, 488, as changed by the novelle): «Indien de belastingplichtige een
recht uitoefent om een of meer financiële instrumenten te vervreemden, wordt de verkrijgingsprijs
van dat recht aangemerkt als kosten ter zake van die vervreemding.» Art. 5.30b lid 1 says the same
for a forward. `tegenprestatie` is the strike. Model choice as in `Positie.verkrijgDoorUitoefening`.
Assumes `0 < n ≤ q.aantal`. -/
@[artikel "Wet werkelijk rendement box 3"
  "5.30 lid 1, 5.30b lid 1 (Stb. 2026, 489, onderdelen J en K), 5.22 lid 1"]
def Positie.vervreemdDoorUitoefening (q : Positie) (n : ℚ) (tegenprestatie kosten vpRecht : Euro) :
    Euro × Positie :=
  q.vervreemd n (overdrachtsprijs tegenprestatie (kosten + vpRecht))

/-- The gain of someone who writes an option, or is paid for concluding a forward: the whole premium
less costs, in the year it is written.

Art. 5.29 lid 2 (Stb. 2026, 488, as changed by the novelle): «Het vervreemdingsvoordeel ter
zake van het door de belastingplichtige verlenen van een koopoptie op een of meer financiële
instrumenten wordt gesteld op het bedrag van de overdrachtsprijs. Het voordeel wordt geacht te zijn
genoten op het tijdstip waarop de koopoptie is verleend.» Art. 5.30 lid 2, 5.30a lid 2 and 5.30b
lid 2 say the same for a put and a forward. -/
@[artikel "Wet werkelijk rendement box 3"
  "5.29 lid 2, 5.30 lid 2, 5.30a lid 2, 5.30b lid 2 (Stb. 2026, 489, onderdelen I, J en K)"]
def vervreemdingsvoordeelVerleendRecht (tegenprestatie kosten : Euro) : Euro :=
  overdrachtsprijs tegenprestatie kosten

/-! ### The loss of a deceased partner (5.67 lid 3) -/

/-- The loss that passes to the surviving partner: the part of the deceased's unused losses that
came from the partner split, and nothing unless both were resident or qualifying non-resident
taxpayers.

Art. 5.67 lid 3: «Het verlies uit sparen en beleggen voor zover dit is voortgevloeid uit de
toerekening van gemeenschappelijke inkomensbestanddelen aan de belastingplichtige en niet kan worden
verrekend [...], wordt ingeval het partnerschap door het overlijden van de belastingplichtige
eindigt aangemerkt als verlies uit sparen en beleggen van de partner mits zowel de
belastingplichtige als zijn partner op het tijdstip van beëindiging binnenlandse belastingplichtige
of kwalificerende buitenlandse belastingplichtige als bedoeld in artikel 7.8 was.»

`overledene` is the deceased's state after the year of death. The law does not say in which order
losses of different origin were used, so the caller gives `verliesUitToerekening`. -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 3"]
def verliesOvergangBijOverlijden (overledene : Jaarstaat) (verliesUitToerekening : Euro)
    (beidenBinnenlands : Bool) : Euro :=
  if beidenBinnenlands then min verliesUitToerekening overledene.teVerrekenenVerliezen else 0

/-- The surviving partner's losses after the death, with the loss that passes added (5.67 lid 3).

Model choice: it is added after the year of death, so it is first used in the next year. The text
does not settle whether it may also be used in the year of death. -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 3"]
def Jaarstaat.naOverlijdenPartner (overblijvende overledene : Jaarstaat)
    (verliesUitToerekening : Euro) (beidenBinnenlands : Bool) : Jaarstaat :=
  ⟨overblijvende.teVerrekenenVerliezen +
    verliesOvergangBijOverlijden overledene verliesUitToerekening beidenBinnenlands⟩

/-! ### Verzamelinkomen (2.18) -/

/-- The verzamelinkomen under the new law: the income of the three boxes, with box 3 income before
set-off of carried losses.

Art. 2.18 (Stb. 2026, 488, art. I onderdeel H): «Verzamelinkomen is het gezamenlijke bedrag van: a.
het inkomen uit werk en woning; b. het inkomen uit aanmerkelijk belang; en c. het inkomen uit sparen
en beleggen; verminderd met daarin begrepen te conserveren inkomen.» Pass `inkomen` or
`inkomenPartner` for box 3. A negative box 3 income lowers the verzamelinkomen in full, also the
first € 500 (Kamerstuk 36 748 nr. 6). -/
@[artikel "Wet werkelijk rendement box 3" "2.18 (art. I onderdeel H)"]
def verzamelinkomen (inkomenWerkEnWoning inkomenAanmerkelijkBelang inkomenSparenEnBeleggen
    teConserverenInkomen : Euro) : Euro :=
  inkomenWerkEnWoning + inkomenAanmerkelijkBelang + inkomenSparenEnBeleggen - teConserverenInkomen

end NlTax.WerkelijkRendement
