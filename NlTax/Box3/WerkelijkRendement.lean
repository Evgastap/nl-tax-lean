import NlTax.Basic

/-!
# Wet werkelijk rendement box 3: the future box 3 (adopted, NOT law in force)

**Status on 19 December 2026.** This module encodes a bill that both Chambers have adopted but
that is not yet law in force. It must never be mixed into a 2026 calculation.

* Base text: *Wet werkelijk rendement box 3*, Kamerstuk 36 748, A (gewijzigd voorstel van wet,
  12 February 2026). Tweede Kamer adopted it on 12 February 2026, the Eerste Kamer on
  15 December 2026.
* *Novelle uitbreiding vermogenswinstbelasting box 3*, Kamerstuk 37 053, A (12 November 2026),
  adopted by the Eerste Kamer on 15 December 2026. It replaces the "startende onderneming" rules
  by realisation taxation of all financial instruments.
* *Belastingplan 2027*, Kamerstuk 37 022, A, art. LXIA (adopted by the Eerste Kamer on
  15 December 2026): replaces the flat 36% of art. 2.13 by a table of 35,5% up to € 60.000 and
  38,5% above (€ 21.300 in kolom III).
* Staatsblad: NOT FOUND for any of the three on 19 December 2026.
* Commencement: by royal decree (36 748 art. IX). The intended start is 1 January 2029 (MvT
  novelle, 37 053 nr. 3, par. 1). The text still prints "2028"; art. VII replaces it by the real
  start year (lid 3 in arts. 10a.30 and 10a.31, lid 6 in art. VI). The start year `y0` is
  therefore a parameter (`Parameters.startjaar`), not a constant of the code.

Article numbers below are those of the Wet IB 2001 as the adopted texts renumber it (36 748 A
art. I, with the replacements of 37 053 A art. I and the 2.13 text of 37 022 A art. LXIA). They
are cited with the law name "Wet werkelijk rendement box 3".

**What the module computes, per person and calendar year.**
`resultaat` (5.3) = result on assets and debts by yearly accrual (par. 5.3.1, 5.6–5.8) + result on
real estate (5.15: regular benefits or the vastgoedbijtelling, plus realised gains) + result on
financial instruments (5.16: regular benefits plus realised gains on average cost, 5.26) − costs
(5.38). Then `inkomen` (5.2 lid 1: heffingsvrij resultaat only where the result is positive),
the year's loss (`nieuwVerlies`, 5.65: only the part above € 500), set-off of earlier losses
(`belastbaarInkomen`, 5.1 and 5.67) and the tax (`belasting`, 2.13). `jaar` and `overJaren` run
this over several years.

**Rounding.** The adopted texts contain no rounding rule for the result, income, losses,
taxable income or tax. Everything here is exact; `belastingAfgerond` reproduces the whole-euro
figures of the official examples and is marked as practice, not law.

**Left out** (inputs or not modelled; see each docstring): valuation (market value, WOZ value),
classification (financial instrument or not, improvement or maintenance, business-like
conditions, "uitsluitend" costs), usufruct and bare ownership (5.27, 5.28), timing rules
(5.62–5.64: amounts are taken as already assigned to the year), valuation of loans between natural
persons (5.57, 10a.30), cash settlement of options and forwards outside 5.29–5.30b,
mergers and liquidations (5.33–5.36), emigration (5.37 lid 2), non-residents and part-year
residents (5.12, 7.7), conserved income (2.8, 5.66), the result of minor
children (2.15), the crime-costs add-back (5.39 lid 4), indexation after the start year (10.1), and
the exempt assets and debts of afdeling 5.4 other than small cash holdings (among them inheritance
claims, 5.41, and net annuities and net pensions, 5.43–5.53).

**At the end of the file**: small cash holdings (5.56 d with the art. VI lid 2
replacement), deemed disposals at market value (5.31, 5.32, 5.37 lid 1), written and exercised
options and forwards (5.29–5.30b), the passing of a deceased partner's unused loss to the survivor
(5.67 lid 3) and the verzamelinkomen of 2.18 as amended.
-/

namespace NlTax.WerkelijkRendement

/-! ## Parameters -/

/-- The table of art. 2.13 (text of Belastingplan 2027, art. LXIA):
«De belasting op het belastbare inkomen uit sparen en beleggen (afdeling 5.1 en afdeling 7.4)
wordt bepaald aan de hand van de volgende tabel.» Two rows: «– | € 60.000 | – | 35,5%» and
«€ 60.000 | – | € 21.300 | 38,5%». The fields hold the printed amounts. -/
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

attribute [artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA), kolom II/I"]
  Tarieftabel.schijfgrens
attribute [artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA), kolom III"]
  Tarieftabel.bedragKolomIII
attribute [artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA), kolom IV"]
  Tarieftabel.tarief1 Tarieftabel.tarief2

/-- The adopted table of art. 2.13 (Belastingplan 2027, Kamerstuk 37 022 A, art. LXIA, adopted
15 December 2026, not in the Staatsblad): 35,5% up to € 60.000, then € 21.300 plus 38,5% of the
part above € 60.000. 21.300 = 35,5% × 60.000, so the table is continuous. Neither € 60.000 nor
€ 21.300 is in the indexation list of art. 10.1 as amended. -/
@[artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA)"]
def tariefAangenomen : Tarieftabel where
  schijfgrens := 60000
  bedragKolomIII := 21300
  tarief1 := pct 35.5
  tarief2 := pct 38.5

/-- NOT the adopted law. The flat rate of the bill as the Tweede Kamer adopted it (36 748 A,
art. I onderdeel C, art. 2.13 lid 1: «De belasting op het belastbare inkomen uit sparen en
beleggen (afdeling 5.1 en afdeling 7.4) bedraagt 36%.»), which Belastingplan 2027 art. LXIA
replaced. Kept only to recompute the worked examples of the memorie van toelichting (36 748
nr. 3), which use 36%. The flat rate is written in the two-row form with both rates 36%; the
split point € 60.000 and the kolom III amount € 21.600 (= 36% × 60.000) are this model's device
and appear in no text. -/
@[modelkeuze "vlak tarief 36% van 36 748 A art. 2.13 lid 1 (vervangen door BP 2027 LXIA), alleen om MvT-voorbeelden na te rekenen"]
def tariefVlak36 : Tarieftabel where
  schijfgrens := 60000
  bedragKolomIII := 21600
  tarief1 := pct 36
  tarief2 := pct 36

/-- The figures of the new box 3 that a year's calculation needs. -/
@[artikel "Wet werkelijk rendement box 3" "2.13, 5.19, 5.40, 5.65"]
structure Parameters where
  /-- Art. 5.40: «Het heffingsvrije resultaat bedraagt € 1.800.» Per person; partners get the
  sum of both (5.2 lid 3). Indexed from the year after the start year (art. VI, 10.1). -/
  heffingsvrijResultaat : Euro
  /-- Art. 5.65: the € 500 of a negative income that never becomes a loss (only the part above it
  does). Per person. Indexed from the year after the start year. -/
  verliesdrempel : Euro
  /-- Art. 5.19 lid 1: «De vastgoedbijtelling wordt gesteld op 3,35% van de waarde van de
  onroerende zaak.» -/
  vastgoedbijtellingPercentage : ℚ
  /-- Art. 2.13: the rate table. -/
  tarief : Tarieftabel
  /-- The first calendar year of the regime, set by royal decree (36 748 art. IX, VII lid 3).
  No losses from before it exist; `belastingOverJaren` starts in this year. No calculation reads
  this field. -/
  startjaar : ℕ

attribute [artikel "Wet werkelijk rendement box 3" "5.40"] Parameters.heffingsvrijResultaat
attribute [artikel "Wet werkelijk rendement box 3" "5.65"] Parameters.verliesdrempel
attribute [artikel "Wet werkelijk rendement box 3" "5.19 lid 1"] Parameters.vastgoedbijtellingPercentage
attribute [artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA)"]
  Parameters.tarief
attribute [artikel "Wet werkelijk rendement box 3" "art. IX, art. VII lid 3 (inwerkingtreding bij KB)"]
  Parameters.startjaar

/-- The adopted parameters for the start year: heffingsvrij resultaat € 1.800 (5.40), loss
threshold € 500 (5.65), vastgoedbijtelling 3,35% (5.19), rate table of Belastingplan 2027
art. LXIA (2.13). `startjaar := 2029` is the intended year (MvT novelle 37 053 nr. 3, par. 1:
«met ingang van 1 januari 2029»); the law leaves it to royal decree, so it is a choice of this
instance, not law. Model simplification: the multi-year functions use these figures for every
year, while the law indexes € 1.800 and € 500 from the year after the start year (the indexed
amounts are not known). -/
@[artikel "Wet werkelijk rendement box 3" "5.40, 5.65, 5.19, 2.13 (BP 2027 art. LXIA)"]
def pAangenomen : Parameters where
  heffingsvrijResultaat := 1800
  verliesdrempel := 500
  vastgoedbijtellingPercentage := pct 3.35
  tarief := tariefAangenomen
  startjaar := 2029

/-- NOT the adopted law: the parameters of the worked examples in the memorie van toelichting
(36 748 nr. 3, par. 8.1: «een vlak belastingtarief van 36%, een vastgoedbijtelling van 3,35%,
een heffingsvrij resultaat van € 1.800 en een verliesdrempel van € 500»), with the start year
2028 that the MvT assumed. Only the rate and the start year differ from `pAangenomen`. -/
@[modelkeuze "parameters van de MvT-voorbeelden (36 748 nr. 3): tarief 36%, startjaar 2028; niet het aangenomen tarief"]
def pMvT : Parameters where
  heffingsvrijResultaat := 1800
  verliesdrempel := 500
  vastgoedbijtellingPercentage := pct 3.35
  tarief := tariefVlak36
  startjaar := 2028

/-- What one year passes to the next: the losses still to be set off (art. 5.1: «de te
verrekenen verliezen uit sparen en beleggen (afdeling 5.7)»). Losses are personal, are not
indexed and do not expire (5.67 lid 1 has no time limit). -/
@[artikel "Wet werkelijk rendement box 3" "5.1, 5.67 lid 1"]
structure Jaarstaat where
  /-- Losses of earlier years (5.65) not yet set off. -/
  teVerrekenenVerliezen : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.1, 5.67 lid 1"] Jaarstaat.teVerrekenenVerliezen

/-! ## Result on assets and debts: yearly accrual (paragraaf 5.3.1) -/

/-- The inputs for the pool of assets and debts taxed by yearly accrual: everything in box 3
except real estate and financial instruments (5.6 lid 3: «Voor de toepassing van deze paragraaf
worden onder bezittingen en schulden niet verstaan: a. onroerende zaken [...]; b. financiële
instrumenten.»). Savings, crypto held directly, claims and all debts (including a mortgage on
box 3 real estate) are here. Values are market values (the saldo may be negative). Model
simplification: classification and valuation are inputs; benefits from own use of movables are
assumed already left out (5.13). -/
@[artikel "Wet werkelijk rendement box 3" "5.6, 5.7, 5.8"]
structure BezittingenEnSchulden where
  /-- Market value of the saldo of assets and debts at the start of the year (5.8 lid 1). -/
  saldoBegin : Euro
  /-- Market value of the saldo at the end of the year (5.8 lid 1). -/
  saldoEinde : Euro
  /-- Deposits (5.9, 5.10), at market value; include purchase, improvement, selling and loan
  costs (5.10 lid 1), not maintenance (5.10 lid 2). -/
  stortingen : Euro
  /-- Withdrawals (5.11), at market value. -/
  onttrekkingen : Euro
  /-- Regular benefits received (5.7 lid 1: rente, dividend, winstuitkering, ...). -/
  reguliereVoordelen : Euro
  /-- Interest due on debts, as a positive amount (5.7 lid 2: a negative regular benefit). -/
  verschuldigdeRente : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.8 lid 1"]
  BezittingenEnSchulden.saldoBegin BezittingenEnSchulden.saldoEinde
attribute [artikel "Wet werkelijk rendement box 3" "5.9, 5.10"] BezittingenEnSchulden.stortingen
attribute [artikel "Wet werkelijk rendement box 3" "5.11"] BezittingenEnSchulden.onttrekkingen
attribute [artikel "Wet werkelijk rendement box 3" "5.7 lid 1"] BezittingenEnSchulden.reguliereVoordelen
attribute [artikel "Wet werkelijk rendement box 3" "5.7 lid 2"] BezittingenEnSchulden.verschuldigdeRente

/-- Art. 5.8 lid 1: «De vermogensaanwas van bezittingen en schulden bestaat uit het verschil
tussen de waarde in het economische verkeer aan het einde van het kalenderjaar van het saldo van
bezittingen en schulden en de waarde in het economische verkeer aan het begin van het
kalenderjaar van het saldo van bezittingen en schulden, verminderd met de stortingen en
vermeerderd met de onttrekkingen.» Lid 2 (a fall of a negative saldo counts as a positive
accrual, a rise as a negative one) holds by construction because the saldo is signed. -/
@[artikel "Wet werkelijk rendement box 3" "5.8"]
def vermogensaanwas (b : BezittingenEnSchulden) : Euro :=
  b.saldoEinde - b.saldoBegin - b.stortingen + b.onttrekkingen

/-- Art. 5.6 lid 1-2: «Het resultaat dat wordt behaald met bezittingen en schulden is het
gezamenlijke bedrag van alle voordelen die worden behaald met bezittingen en schulden.» «De
voordelen bestaan uit: a. de reguliere voordelen die worden getrokken uit bezittingen en
schulden; en b. de vermogensaanwas van het saldo van bezittingen en schulden.» With 5.7 lid 2:
«Over schulden verschuldigde rente wordt aangemerkt als negatief regulier voordeel.» Model
simplification: the 5.14 exemption for forgiven debt is applied separately
(`kwijtscheldingsvoordeelvrijstelling`). -/
@[artikel "Wet werkelijk rendement box 3" "5.6 lid 1-2, 5.7 lid 2"]
def resultaatBezittingenEnSchulden (b : BezittingenEnSchulden) : Euro :=
  b.reguliereVoordelen - b.verschuldigdeRente + vermogensaanwas b

/-- Art. 5.14 lid 1: «Tot het resultaat dat wordt behaald met bezittingen en schulden behoren
niet voordelen die worden verkregen door het door schuldeisers prijsgeven van niet voor
verwezenlijking vatbare rechten, voor zover de voordelen groter zijn dan het gezamenlijke bedrag
van het heffingsvrije resultaat, de volgens afdeling 5.7 te verrekenen verliezen en het bedrag in
absolute zin dat aan negatief resultaat uit sparen en beleggen zou zijn behaald zonder het
prijsgeven.» `voordeel` is the forgiveness benefit, `resultaatZonderPrijsgeven` the result of the
year (all paragraphs, after costs) as it would have been without the forgiveness. The returned
amount is subtracted from the result on assets and debts (par. 5.3.1), the result that lid 1
names. Single person; see the partner variant below. -/
@[artikel "Wet werkelijk rendement box 3" "5.14 lid 1"]
def kwijtscheldingsvoordeelvrijstelling (p : Parameters) (s : Jaarstaat)
    (voordeel resultaatZonderPrijsgeven : Euro) : Euro :=
  voorZoverMeerDan voordeel
    (p.heffingsvrijResultaat + s.teVerrekenenVerliezen + max 0 (-resultaatZonderPrijsgeven))

/-- Art. 5.14 lid 3: for a full-year partner «wordt bij de toepassing van het eerste lid voor het
heffingsvrije resultaat gelezen: het heffingsvrije resultaat van de belastingplichtige en zijn
partner. Tevens wordt in dat geval [...] voor negatief resultaat uit sparen en beleggen gelezen:
negatief gezamenlijk resultaat uit sparen en beleggen van de belastingplichtige en zijn
partner.» Model choice: lid 3 does not change «de volgens afdeling 5.7 te verrekenen
verliezen», so the taxpayer's own carried losses `s` are used. -/
@[artikel "Wet werkelijk rendement box 3" "5.14 lid 3"]
def kwijtscheldingsvoordeelvrijstellingPartners (p : Parameters) (s : Jaarstaat)
    (voordeel gezamenlijkResultaatZonderPrijsgeven : Euro) : Euro :=
  voorZoverMeerDan voordeel
    (2 * p.heffingsvrijResultaat + s.teVerrekenenVerliezen
      + max 0 (-gezamenlijkResultaatZonderPrijsgeven))

/-! ## Result on real estate (paragraaf 5.3.2, art. 5.15–5.25) -/

/-- One real estate object (or right on it, 5.15 lid 3) in one calendar year. Model
simplification: `waarde` is the value of art. 5.20 as an input (the WOZ value for the year for a
home, market value at the start of the year otherwise), and `verhuurdNagenoegGeheel` is the
judgement of 5.15 lid 2 a as an input (see `nagenoegGeheelVerhuurd` for the MvT's 90% test; a
usufruct that blocks the owner's use counts as letting, 5.15 lid 4). -/
@[artikel "Wet werkelijk rendement box 3" "5.15, 5.19, 5.20"]
structure OnroerendeZaak where
  /-- The value of art. 5.20. -/
  waarde : Euro
  /-- Days in the calendar year (365 or 366). -/
  dagenInJaar : ℕ
  /-- Days of the year the object belongs to the assets and is not under construction. -/
  dagenInBezitNietInAanbouw : ℕ
  /-- Gross regular benefits of the year (5.18 lid 1: rent, lease, use fees, ...), at
  arm's-length terms (5.18 lid 3); own use is not a regular benefit (5.15 lid 6). -/
  reguliereVoordelen : Euro
  /-- 5.15 lid 2 a: let or leased «gedurende de gehele of nagenoeg gehele periode in het
  kalenderjaar waarin de onroerende zaak tot de bezittingen behoort en niet in aanbouw is». -/
  verhuurdNagenoegGeheel : Bool
  /-- The disposal gain of the year (5.15 lid 1 b, 5.21), zero in a year without a (deemed)
  disposal; may be negative. -/
  vervreemdingsvoordeel : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.20"] OnroerendeZaak.waarde
attribute [artikel "Wet werkelijk rendement box 3" "5.19 lid 2"]
  OnroerendeZaak.dagenInJaar OnroerendeZaak.dagenInBezitNietInAanbouw
attribute [artikel "Wet werkelijk rendement box 3" "5.18 lid 1"] OnroerendeZaak.reguliereVoordelen
attribute [artikel "Wet werkelijk rendement box 3" "5.15 lid 2 onderdeel a, lid 4"]
  OnroerendeZaak.verhuurdNagenoegGeheel
attribute [artikel "Wet werkelijk rendement box 3" "5.15 lid 1 onderdeel b, 5.21"]
  OnroerendeZaak.vervreemdingsvoordeel

/-- The 90% test for «nagenoeg gehele periode» (5.15 lid 2 a). The statute gives no number. The
MvT (36 748 nr. 3) gives two statements. Par. 3.7.1, for a whole calendar year: «voor ten minste
90% van het kalenderjaar feitelijk is gebruikt voor verhuur. In een regulier kalenderjaar wordt
uitgegaan van 328 dagen (90% van 365 dagen), in een schrikkeljaar 329 dagen (90% van 366
dagen).» The note on art. 5.15, for the period the statute names: «gedurende ten minste 90% van
de periode in het kalenderjaar waarin die onroerende zaak tot de bezittingen behoort en niet in
aanbouw is». `periode` is the days of ownership outside construction, `dagenInJaar` 365 or 366.
For a whole year this helper uses the MvT's day counts (90% rounded down: 328,5 to 328 and 329,4
to 329, `⌊9 × periode / 10⌋ ≤ verhuurd`); for a shorter period it uses «ten minste 90%» without
rounding (`9 × periode ≤ 10 × verhuurd`), because no rounding for part years was found. Rounding
down there would let a property held for one day and never let count as let. -/
@[modelkeuze "90%-norm uit de MvT: 328/329 dagen voor een heel jaar, ten minste 90% van een kortere bezitsperiode; de wet zegt alleen 'nagenoeg gehele periode'"]
def nagenoegGeheelVerhuurd (verhuurdeDagen periode dagenInJaar : ℕ) : Bool :=
  if periode = dagenInJaar then decide (9 * periode / 10 ≤ verhuurdeDagen)
  else decide (9 * periode ≤ 10 * verhuurdeDagen)

/-- Art. 5.19: «1. De vastgoedbijtelling wordt gesteld op 3,35% van de waarde van de onroerende
zaak. 2. Indien een onroerende zaak een gedeelte van het kalenderjaar tot de bezittingen behoort
of een gedeelte van het kalenderjaar in aanbouw is, wordt de vastgoedbijtelling gesteld op 3,35%
van de waarde van die onroerende zaak, gedeeld door het totale aantal dagen in het kalenderjaar en
vermenigvuldigd met het aantal dagen in het kalenderjaar dat de onroerende zaak tot de bezittingen
behoort en niet in aanbouw is. Indien een onroerende zaak het gehele kalenderjaar in aanbouw is,
wordt de vastgoedbijtelling gesteld op nihil.» The full-year case is lid 1; otherwise lid 2, which
gives nil when the object is under construction all year (0 days). -/
@[artikel "Wet werkelijk rendement box 3" "5.19"]
def vastgoedbijtelling (p : Parameters) (o : OnroerendeZaak) : Euro :=
  if o.dagenInBezitNietInAanbouw = o.dagenInJaar then
    p.vastgoedbijtellingPercentage * o.waarde
  else
    p.vastgoedbijtellingPercentage * o.waarde / (o.dagenInJaar : ℚ)
      * (o.dagenInBezitNietInAanbouw : ℚ)

/-- Art. 5.15 lid 1 a with lid 2: «de voordelen die worden getrokken uit een onroerende zaak
(reguliere voordelen) dan wel de vastgoedbijtelling, bedoeld in artikel 5.19» and «De reguliere
voordelen worden in aanmerking genomen indien: a. de onroerende zaak is verhuurd of verpacht
gedurende de gehele of nagenoeg gehele periode [...]; of b. het bedrag van de reguliere voordelen
ter zake van de onroerende zaak in het kalenderjaar hoger is dan het bedrag van de
vastgoedbijtelling.» So: rent when let (nearly) all the period or when rent exceeds the
vastgoedbijtelling, otherwise the vastgoedbijtelling. The comparison is on gross rent, strict
(at equality both give the same amount). Costs are deducted separately (5.38), also when the
vastgoedbijtelling applies. -/
@[artikel "Wet werkelijk rendement box 3" "5.15 lid 1 onderdeel a, lid 2"]
def reguliereVoordelenDanWelVastgoedbijtelling (p : Parameters) (o : OnroerendeZaak) : Euro :=
  if o.verhuurdNagenoegGeheel = true ∨ vastgoedbijtelling p o < o.reguliereVoordelen then
    o.reguliereVoordelen
  else
    vastgoedbijtelling p o

/-- Art. 5.15 lid 1: «Het resultaat dat wordt behaald met een onroerende zaak is het gezamenlijke
bedrag van: a. de voordelen die worden getrokken uit een onroerende zaak (reguliere voordelen) dan
wel de vastgoedbijtelling, bedoeld in artikel 5.19; en b. het voordeel dat wordt behaald bij de
vervreemding van een onroerende zaak (vervreemdingsvoordeel).» -/
@[artikel "Wet werkelijk rendement box 3" "5.15 lid 1"]
def resultaatOnroerendeZaak (p : Parameters) (o : OnroerendeZaak) : Euro :=
  reguliereVoordelenDanWelVastgoedbijtelling p o + o.vervreemdingsvoordeel

/-- Art. 5.22 lid 1: «Onder overdrachtsprijs wordt verstaan: de tegenprestatie bij de
vervreemding, verminderd met de ten laste van de vervreemder komende kosten ter zake van de
vervreemding.» Model simplification: a missing or non-business consideration is replaced by the
market value (lid 2) before calling this. -/
@[artikel "Wet werkelijk rendement box 3" "5.22 lid 1"]
def overdrachtsprijs (tegenprestatie kosten : Euro) : Euro :=
  tegenprestatie - kosten

/-- Art. 5.23 lid 1: «Onder verkrijgingsprijs wordt verstaan: de tegenprestatie bij de
verkrijging, vermeerderd met de ten laste van de verkrijger gekomen kosten ter zake van de
verkrijging.» Model simplification: lid 2 (market value for a missing or non-business
consideration) is applied by the caller. -/
@[artikel "Wet werkelijk rendement box 3" "5.23 lid 1"]
def verkrijgingsprijs (tegenprestatie kosten : Euro) : Euro :=
  tegenprestatie + kosten

/-- Art. 5.25 lid 2: «Indien op enig tijdstip na de vaststelling van de verkrijgingsprijs
verbeteringen worden aangebracht aan een onroerende zaak, wordt de verkrijgingsprijs verhoogd met
het bedrag van de kosten die zijn gemaakt ten behoeve van die verbeteringen.» -/
@[artikel "Wet werkelijk rendement box 3" "5.25 lid 2"]
def verkrijgingsprijsNaVerbetering (vp verbeteringskosten : Euro) : Euro :=
  vp + verbeteringskosten

/-- Art. 5.21: «De vervreemdingsvoordelen worden gesteld op de overdrachtsprijs, verminderd met de
verkrijgingsprijs.» -/
@[artikel "Wet werkelijk rendement box 3" "5.21"]
def vervreemdingsvoordeel (op vp : Euro) : Euro :=
  op - vp

/-! ## Result on financial instruments (paragraaf 5.3.2, art. 5.16, 5.18, 5.26) -/

/-- The holding of financial instruments of one kind (5.26 lid 1: «van eenzelfde soort»): the
number of units and their total acquisition price. Used to apply the average-cost rule. -/
@[artikel "Wet werkelijk rendement box 3" "5.26 (novelle 37 053 A, onderdeel H)"]
structure Positie where
  /-- Number of units held. -/
  aantal : ℚ
  /-- Total acquisition price of the units held (5.23). -/
  verkrijgingsprijs : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.26 lid 1 (novelle 37 053 A, onderdeel H)"]
  Positie.aantal
attribute [artikel "Wet werkelijk rendement box 3" "5.23, 5.26 (novelle 37 053 A, onderdeel H)"]
  Positie.verkrijgingsprijs

/-- Art. 10a.31 lid 1 (as amended by the novelle, onderdeel Q; "2028" becomes the start year by
art. VII lid 3): «Voor onroerende zaken als bedoeld in artikel 5.15 en voor financiële
instrumenten als bedoeld in artikel 5.16 die bij aanvang van het kalenderjaar 2028 reeds tot de
bezittingen, bedoeld in artikel 5.4, behoren, wordt de verkrijgingsprijs gesteld op de waarde in
het economische verkeer van die bezittingen aan het begin van het kalenderjaar 2028.» The holding
at the start of the regime gets its market value as acquisition price, up or down. -/
@[artikel "Wet werkelijk rendement box 3" "10a.31 lid 1 (novelle 37 053 A, onderdeel Q)"]
def Positie.bijAanvang (aantal : ℚ) (waardeBeginStartjaar : Euro) : Positie :=
  ⟨aantal, waardeBeginStartjaar⟩

/-- Art. 5.26 lid 1 (novelle, onderdeel H): «Indien de belastingplichtige aandelen of
winstbewijzen van eenzelfde soort heeft met een verschillende verkrijgingsprijs, wordt de
verkrijgingsprijs van die aandelen, onderscheidenlijk winstbewijzen, gesteld op de gemiddelde
verkrijgingsprijs van die aandelen, onderscheidenlijk winstbewijzen. De eerste zin is van
overeenkomstige toepassing op andere financiële instrumenten.» Model choice: the average is per
taxpayer and kind, as the text reads (whether per institution is an open parliamentary
question). -/
@[artikel "Wet werkelijk rendement box 3" "5.26 lid 1 (novelle 37 053 A, onderdeel H)"]
def Positie.gemiddeldeVerkrijgingsprijs (q : Positie) : Euro :=
  q.verkrijgingsprijs / q.aantal

/-- Acquiring `n` more units for acquisition price `vp` (5.23 lid 1: consideration plus purchase
costs) adds both to the holding; the average of 5.26 lid 1 follows from the totals. -/
@[artikel "Wet werkelijk rendement box 3" "5.23 lid 1, 5.26 lid 1"]
def Positie.verkrijg (q : Positie) (n : ℚ) (vp : Euro) : Positie :=
  ⟨q.aantal + n, q.verkrijgingsprijs + vp⟩

/-- Disposing of `n` units for transfer price `op` (5.22). The gain is «de overdrachtsprijs,
verminderd met de verkrijgingsprijs» (5.21), with the average acquisition price of 5.26 lid 1;
5.26 lid 2: «Indien bij een vervreemding een verkrijgingsprijs in aanmerking is genomen met
toepassing van het eerste lid, wordt bij de berekening van de verkrijgingsprijs van de
niet-vervreemde aandelen, winstbewijzen, onderscheidenlijk andere financiële instrumenten,
uitgegaan van de bij die vervreemding in aanmerking genomen verkrijgingsprijs.» Returns the gain
and the remaining holding (which keeps that average). Assumes `0 < n ≤ q.aantal`. -/
@[artikel "Wet werkelijk rendement box 3" "5.21, 5.26 lid 1-2 (novelle 37 053 A, onderdeel H)"]
def Positie.vervreemd (q : Positie) (n : ℚ) (op : Euro) : Euro × Positie :=
  (vervreemdingsvoordeel op (n * q.gemiddeldeVerkrijgingsprijs),
    ⟨q.aantal - n, q.verkrijgingsprijs - n * q.gemiddeldeVerkrijgingsprijs⟩)

/-- The year's amounts for financial instruments (5.16 lid 2, novelle onderdeel D: Wft art. 1:1
instruments and other shares and profit-sharing certificates). Model simplification:
classification is an input; the gains come from `Positie.vervreemd`. -/
@[artikel "Wet werkelijk rendement box 3" "5.16, 5.18 (novelle 37 053 A, onderdelen D en F)"]
structure FinancieleInstrumenten where
  /-- Regular benefits (5.18 lid 1: rente, dividend, winstuitkering, ...). -/
  reguliereVoordelen : Euro
  /-- Interest due on financial instruments, as a positive amount (5.18 lid 2). -/
  verschuldigdeRente : Euro
  /-- Sum of the disposal gains of the year (5.16 lid 1 b); may be negative. -/
  vervreemdingsvoordelen : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.16 lid 1 onderdeel a, 5.18 lid 1 (novelle 37 053 A)"]
  FinancieleInstrumenten.reguliereVoordelen
attribute [artikel "Wet werkelijk rendement box 3" "5.18 lid 2 (novelle 37 053 A, onderdeel F)"]
  FinancieleInstrumenten.verschuldigdeRente
attribute [artikel "Wet werkelijk rendement box 3" "5.16 lid 1 onderdeel b, 5.21, 5.26"]
  FinancieleInstrumenten.vervreemdingsvoordelen

/-- Art. 5.16 lid 1 (novelle): «Het resultaat dat wordt behaald met financiële instrumenten is het
gezamenlijke bedrag van: a. de voordelen die worden getrokken uit financiële instrumenten
(reguliere voordelen); en b. de voordelen die worden behaald bij de vervreemding van financiële
instrumenten (vervreemdingsvoordelen).» With 5.18 lid 2: «Over financiële instrumenten
verschuldigde rente wordt aangemerkt als negatief regulier voordeel.» -/
@[artikel "Wet werkelijk rendement box 3" "5.16 lid 1, 5.18 lid 2 (novelle 37 053 A)"]
def resultaatFinancieleInstrumenten (f : FinancieleInstrumenten) : Euro :=
  f.reguliereVoordelen - f.verschuldigdeRente + f.vervreemdingsvoordelen

/-! ## From result to tax -/

/-- Art. 5.3: «Resultaat uit sparen en beleggen is het gezamenlijke bedrag van: a. het resultaat
dat wordt behaald met bezittingen en schulden (paragraaf 5.3.1); en b. het resultaat dat wordt
behaald met onroerende zaken of financiële instrumenten (paragraaf 5.3.2); verminderd met de
aftrekbare kosten (paragraaf 5.3.3).» `onroerendeZaken` is the sum of `resultaatOnroerendeZaak`
over all objects. `aftrekbareKosten` are the costs of 5.38 lid 1 («die uitsluitend zijn gemaakt
ter verwerving, inning of behoud van de reguliere voordelen»), net of the exclusions of 5.39, as
an input; interest is never a cost here (5.39 lid 1). The result may be negative. -/
@[artikel "Wet werkelijk rendement box 3" "5.3"]
def resultaat (bezittingenEnSchulden onroerendeZaken financieleInstrumenten aftrekbareKosten : Euro) :
    Euro :=
  bezittingenEnSchulden + onroerendeZaken + financieleInstrumenten - aftrekbareKosten

/-- Art. 6.2 lid 2 as amended by 36 748 A art. I onderdeel S (unofficial consolidation):
«Voorzover de persoonsgebonden aftrek het inkomen uit werk en woning van het kalenderjaar niet
vermindert, vermindert de aftrek het inkomen uit sparen en beleggen van het kalenderjaar, maar niet
verder dan tot nihil.» `restant` is the personal deduction left after box 1, `inkomenVoorAftrek`
the box 3 income before it (`inkomen p r 0`). The result is the part that reduces box 3 income; it
can never create or increase a box 3 loss. -/
@[artikel "Wet werkelijk rendement box 3" "6.2 lid 2 (art. I onderdeel S)"]
def persoonsgebondenAftrekSparenEnBeleggen (restant inkomenVoorAftrek : Euro) : Euro :=
  min restant (max 0 inkomenVoorAftrek)

/-- Art. 5.2 lid 1: «Inkomen uit sparen en beleggen is het resultaat uit sparen en beleggen,
verminderd, voor zover dit resultaat positief is, met het heffingsvrije resultaat en verminderd met
de persoonsgebonden aftrek.» A positive result is reduced by the heffingsvrij resultaat, but not
below nil; a result of nil or less gets no reduction at all (MvT: «Dit houdt tevens in dat als het
resultaat uit sparen en beleggen negatief is, het heffingsvrije resultaat in zijn geheel niet in
mindering kan worden gebracht.»). `pga` is the personal deduction that art. 6.2 assigns to box 3
(`persoonsgebondenAftrekSparenEnBeleggen`). This income, not the taxable income, is the box 3 part
of the verzamelinkomen (2.18 c as amended). -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 1"]
def inkomen (p : Parameters) (r pga : Euro) : Euro :=
  (if 0 < r then verminderdTotNihil r p.heffingsvrijResultaat else r) - pga

/-- Art. 5.2 lid 3: «Het gezamenlijke inkomen uit sparen en beleggen is het gezamenlijke resultaat
uit sparen en beleggen van de belastingplichtige en zijn partner, verminderd, voor zover dit
gezamenlijke resultaat positief is, met het heffingsvrije resultaat van de belastingplichtige en
zijn partner en verminderd met de persoonsgebonden aftrek van de belastingplichtige en zijn
partner.» This returns the amount «vóór vermindering met de persoonsgebonden aftrek» that lid 2
and 2.17 lid 5 c split between the partners: the joint result less twice the heffingsvrij
resultaat (€ 3.600), only as far as the joint result is positive. For partners the whole year (or
treated so under 2.17 lid 7). -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 3"]
def gezamenlijkInkomenVoorAftrek (p : Parameters) (resultaatBelastingplichtige resultaatPartner : Euro) :
    Euro :=
  let r := resultaatBelastingplichtige + resultaatPartner
  if 0 < r then verminderdTotNihil r (2 * p.heffingsvrijResultaat) else r

/-- Art. 5.2 lid 2: for a taxpayer with the same partner all year «is het inkomen uit sparen en
beleggen het op grond van artikel 2.17 aan hem toegerekende gedeelte van het gezamenlijke inkomen
uit sparen en beleggen vóór vermindering met de persoonsgebonden aftrek, verminderd met het op
grond van artikel 2.17 aan hem toegerekende gedeelte van de persoonsgebonden aftrek.» `aandeel` is the share chosen yearly in the return (2.17 lid 2);
the statute only says «onderlinge verhouding», so restricting it to [0, 1] is left to the caller.
`pgaAandeel` is this partner's part of the personal deduction after art. 6.2. -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 2, 2.17 lid 2"]
def inkomenPartner (gezamenlijk : Euro) (aandeel : ℚ) (pgaAandeel : Euro) : Euro :=
  aandeel * gezamenlijk - pgaAandeel

/-- Art. 2.17 lid 3 after 36 748 A art. I onderdeel G.4 (unofficial consolidation): «Een
gemeenschappelijk inkomensbestanddeel wordt geacht bij de belastingplichtige en zijn partner voor
de helft op te komen [...] voorzover zij daarvoor geen onderlinge verhouding hebben gekozen.» The
default share without a choice. -/
@[artikel "Wet werkelijk rendement box 3" "2.17 lid 3 (art. I onderdeel G)"]
def standaardAandeel : ℚ := 1 / 2

/-- Art. 5.65: «Indien de berekening van het inkomen uit sparen en beleggen leidt tot een negatief
bedrag, dan wordt dit aangemerkt als een verlies uit sparen en beleggen voor zover dit bedrag in
absolute zin hoger is dan € 500.» «Voor zover» makes the threshold a franchise: only the part of
the negative income above € 500 becomes a loss (MvT example 12: «€ 18.590 (= € 19.090 [minus]
€ 500)», [minus] standing for the MvT's minus sign), so € 500 disappears in every loss year and
there is no cliff. For partners the threshold applies per person to the income after the split
(MvT on 5.65). -/
@[artikel "Wet werkelijk rendement box 3" "5.65"]
def nieuwVerlies (p : Parameters) (i : Euro) : Euro :=
  if i < 0 then voorZoverMeerDan (-i) p.verliesdrempel else 0

/-- How much of the carried losses `c` is set off against this year's income `i` (5.67 lid 1:
«Het verlies uit sparen en beleggen wordt verrekend met de inkomens uit sparen en beleggen van de
volgende kalenderjaren.»). The set-off is not optional, has no time limit and goes forward only.
The statute does not say that set-off stops at nil, nor in which order losses of different years
are used; this model sets off at most the positive income (`min (max 0 i) c`). The order has no
effect on amounts because losses do not expire. -/
@[modelkeuze "verrekening tot ten hoogste het positieve inkomen; de wet zwijgt over 'niet verder dan tot nihil' (5.1, 5.67 lid 1)"]
def verrekendVerlies (i c : Euro) : Euro :=
  min (max 0 i) c

/-- Art. 5.1: «Belastbaar inkomen uit sparen en beleggen is het inkomen uit sparen en beleggen,
verminderd met de te verrekenen verliezen uit sparen en beleggen (afdeling 5.7).» With the set-off
of `verrekendVerlies`, so a carried loss never makes a positive income negative. A negative income
stays negative here (the tax function handles it). -/
@[artikel "Wet werkelijk rendement box 3" "5.1"]
def belastbaarInkomen (i c : Euro) : Euro :=
  i - verrekendVerlies i c

/-- The table of art. 2.13 (Belastingplan 2027, art. LXIA) applied literally: «bedraagt de
belasting het in kolom III vermelde bedrag, vermeerderd met het bedrag dat wordt berekend door het
in kolom IV vermelde percentage te nemen van het gedeelte van het belastbare inkomen uit sparen en
beleggen dat het in kolom I vermelde bedrag te boven gaat». Row 1 has no kolom I or III amount
(«–»). For a negative argument this literal formula gives a negative amount (reading 1 of open
question 11 in the notes); `belasting` adds the floor. -/
@[artikel "Wet werkelijk rendement box 3" "2.13 (tekst Belastingplan 2027, art. LXIA)"]
def tabel (t : Tarieftabel) (x : Euro) : Euro :=
  if x ≤ t.schijfgrens then t.tarief1 * x
  else t.bedragKolomIII + t.tarief2 * (x - t.schijfgrens)

/-- The box 3 tax on taxable income `bi`: the table of 2.13 applied to `max 0 bi`. Model choice:
36 748 A had a lid 2 («Indien het belastbare inkomen uit sparen en beleggen negatief is, wordt het
voor de toepassing van het eerste lid gesteld op nihil.»), but Belastingplan 2027 art. LXIA
replaced art. 2.13 by a text without it, while taxable income can be negative (a loss year). This
model keeps the floor: a negative taxable income has no part above the kolom I amount (reading 2),
the MvT (par. 3.5) says the tax «kan echter niet lager dan nihil worden», and box 1 and 2 use the
same table form without an explicit floor. No official comment on the dropped paragraph was found.
`tabel` gives the other reading. -/
@[modelkeuze "negatief belastbaar inkomen geeft nihil belasting: lezing 2 van art. 2.13 (BP 2027 LXIA), lid 2 van 36 748 A vervallen; open vraag"]
def belasting (p : Parameters) (bi : Euro) : Euro :=
  tabel p.tarief (max 0 bi)

/-- The tax cut down to whole euros, as in the MvT examples («€ 784 (= € 2.180 x 36%)» for
784,80). The adopted texts have no rounding rule; this is illustration practice, used only in
tests that reproduce rounded official figures. -/
@[modelkeuze "afronding naar beneden op hele euro's zoals in de MvT-voorbeelden; geen wettelijke regel"]
def belastingAfgerond (p : Parameters) (bi : Euro) : ℤ :=
  ⌊belasting p bi⌋

/-! ## Years in sequence -/

/-- One year from income `i` (after heffingsvrij resultaat and personal deduction): the tax on the
taxable income after set-off (5.1, 2.13) and the losses to carry into the next year, «verminderd»
by the set-off and increased by this year's loss (5.65, 5.67 lid 1). -/
@[artikel "Wet werkelijk rendement box 3" "5.1, 5.65, 5.67 lid 1, 2.13"]
def jaarInkomen (p : Parameters) (s : Jaarstaat) (i : Euro) : Euro × Jaarstaat :=
  (belasting p (belastbaarInkomen i s.teVerrekenenVerliezen),
    ⟨s.teVerrekenenVerliezen - verrekendVerlies i s.teVerrekenenVerliezen + nieuwVerlies p i⟩)

/-- One year for a single person from the result `r` of art. 5.3, without personal deduction:
tax of the year and the state for the next year. -/
@[artikel "Wet werkelijk rendement box 3" "5.1, 5.2 lid 1, 5.65, 5.67 lid 1, 2.13"]
def jaar (p : Parameters) (s : Jaarstaat) (r : Euro) : Euro × Jaarstaat :=
  jaarInkomen p s (inkomen p r 0)

/-- Several consecutive years for a single person, from state `s` and the results of each year in
order: total tax and the final state. Losses go forward only (5.67 lid 1: «van de volgende
kalenderjaren»), never back. -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 1"]
def overJaren (p : Parameters) : Jaarstaat → List Euro → Euro × Jaarstaat
  | s, [] => (0, s)
  | s, r :: rs =>
    let dit := jaar p s r
    let rest := overJaren p dit.2 rs
    (dit.1 + rest.1, rest.2)

/-- Total tax over consecutive years starting in the start year of the regime, when no losses
exist yet (MvT 36 748 nr. 3: «Verliezen verrekenen met winsten in het eerste jaar is zelfs helemaal
niet mogelijk»). -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 1"]
def belastingOverJaren (p : Parameters) (resultaten : List Euro) : Euro :=
  (overJaren p ⟨0⟩ resultaten).1

/-- One year for partners the whole year, without personal deduction: the joint income of 5.2
lid 3 is split with share `aandeel` for the taxpayer and `1 - aandeel` for the partner (2.17 lid 2),
then each partner has an own loss threshold, own carried losses and an own € 60.000 bracket.
Returns (tax, next state) for the taxpayer and for the partner. -/
@[artikel "Wet werkelijk rendement box 3" "5.2 lid 2-3, 2.17 lid 2, 5.65, 5.67"]
def jaarPartners (p : Parameters) (sB sP : Jaarstaat) (rB rP : Euro) (aandeel : ℚ) :
    (Euro × Jaarstaat) × (Euro × Jaarstaat) :=
  let g := gezamenlijkInkomenVoorAftrek p rB rP
  (jaarInkomen p sB (inkomenPartner g aandeel 0), jaarInkomen p sP (inkomenPartner g (1 - aandeel) 0))

/-! ## Small cash holdings (art. 5.56 onderdeel d, art. VI lid 2) -/

/-- The two amounts of art. 5.56 onderdeel d: the exempt amount per taxpayer and the joint amount
for partners the whole year. Indexed yearly (art. 10.1 lid 1 as amended names 5.56). -/
@[artikel "Wet werkelijk rendement box 3" "5.56 onderdeel d"]
structure ContantGeldBedragen where
  /-- «voor een bedrag van in totaal € 661» (as printed in the bill). -/
  bedrag : Euro
  /-- «voor de belastingplichtige en zijn partner gezamenlijk op € 1.322» (as printed). -/
  bedragPartners : Euro

attribute [artikel "Wet werkelijk rendement box 3" "5.56 onderdeel d"]
  ContantGeldBedragen.bedrag ContantGeldBedragen.bedragPartners

/-- The amounts as printed in the bill (36 748 A, art. I onderdeel R, art. 5.56 onderdeel d):
«voor een bedrag van in totaal € 661, met dien verstande dat indien de belastingplichtige gedurende
het gehele kalenderjaar dezelfde partner heeft of voor de toepassing van artikel 2.17 geacht wordt
te hebben gehad, het genoemde bedrag voor de belastingplichtige en zijn partner gezamenlijk op
€ 1.322 wordt gesteld». These amounts never apply: art. VI lid 2 replaces them at the start (see
`contantGeldBedragenArtVI2026`). Kept to show what the bill prints. -/
@[artikel "Wet werkelijk rendement box 3" "5.56 onderdeel d (bedragen zoals gedrukt in 36 748 A)"]
def contantGeldBedragenWetsvoorstel : ContantGeldBedragen where
  bedrag := 661
  bedragPartners := 1322

/-- Art. VI lid 2 (36 748 A): «Bij het begin van het kalenderjaar 2028 worden, voorafgaand aan de
toepassing van artikel 10.1 van de Wet inkomstenbelasting 2001, bij ministeriële regeling: a. de in
artikel 5.56, onderdeel d, van de Wet inkomstenbelasting 2001 vermelde bedragen vervangen door de
bedragen die zijn vermeld in artikel 5.10, onderdeel d, van die wet zoals dat luidde op
31 december 2027;» (art. VII lid 6 puts the start year for 2028 and the day before the start for
31 december 2027). This instance uses the amounts of art. 5.10 onderdeel d of the Wet IB 2001 as
in force on 1 January 2026: «voor een bedrag van in totaal € 672 met dien verstande dat indien de
belastingplichtige gedurende het gehele kalenderjaar dezelfde partner heeft of voor de toepassing
van artikel 2.17 geacht wordt te hebben gehad, het genoemde bedrag voor de belastingplichtige en
zijn partner gezamenlijk op € 1.344 wordt gesteld». Model simplification: the law takes the 5.10 d
amounts of the day before the start (so after the indexations of 2027 and, with start year 2029,
2028) and then indexes them once more under art. 10.1 at the start (art. VI lid 1 exempts only
5.40, 5.65 and 7.7 from that). The start-year amounts are therefore not these; with positive
indexation they are higher. For 2027 the Belastingdienst already prints € 683 and € 1.366 (Fiscale
informatie 2027, par. 13.3.8.1); the ministerial regulation behind them was not found, so this
instance keeps the amounts of the statute text in force. -/
@[artikel "Wet werkelijk rendement box 3" "art. VI lid 2 onderdeel a, 5.56 onderdeel d; bedragen Wet IB 2001 art. 5.10 onderdeel d (2026)"]
def contantGeldBedragenArtVI2026 : ContantGeldBedragen where
  bedrag := 672
  bedragPartners := 1344

/-- Art. 5.56 aanhef and onderdeel d: «Tot de bezittingen behoren niet:» «d. geld, elektronisch geld
in de vorm van een chipkaart, alsmede vermogensrechten die zijn bestemd voor het doen van
consumentenaankopen zoals cadeaubonnen, voor een bedrag van in totaal € 661, met dien verstande dat
indien de belastingplichtige gedurende het gehele kalenderjaar dezelfde partner heeft of voor de
toepassing van artikel 2.17 geacht wordt te hebben gehad, het genoemde bedrag voor de
belastingplichtige en zijn partner gezamenlijk op € 1.322 wordt gesteld;» The exempt amount: the
joint amount for a taxpayer with the same partner the whole year, otherwise the amount per
taxpayer. -/
@[artikel "Wet werkelijk rendement box 3" "5.56 aanhef en onderdeel d"]
def contantGeldDrempel (v : ContantGeldBedragen) (partnerHeleJaar : Bool) : Euro :=
  if partnerHeleJaar then v.bedragPartners else v.bedrag

/-- The part of the money, chip money and vouchers of art. 5.56 onderdeel d that does belong to the
assets: the amount above the exempt amount, nil below it (art. 5.56 aanhef: «Tot de bezittingen
behoren niet: [...] d. [...] voor een bedrag van in totaal € 661»). For partners the whole year
`bedrag` is the joint amount of both. Model simplification: how the joint non-exempt part is split
over the two partners' pools is not in the text and is left to the caller. -/
@[artikel "Wet werkelijk rendement box 3" "5.56 aanhef en onderdeel d"]
def contantGeldBezitting (v : ContantGeldBedragen) (partnerHeleJaar : Bool) (bedrag : Euro) :
    Euro :=
  voorZoverMeerDan bedrag (contantGeldDrempel v partnerHeleJaar)

/-- The pool of yearly accrual with the money of art. 5.56 onderdeel d added at its two valuation
moments (5.8 lid 1: «de waarde in het economische verkeer aan het einde van het kalenderjaar van
het saldo van bezittingen en schulden en de waarde in het economische verkeer aan het begin van het
kalenderjaar»): only the part above the exempt amount is an asset. `bedragBegin` and `bedragEinde`
are the amounts of money, chip money and vouchers at the start and the end of the year. Model
simplification: money that moves into or out of the exempt part during the year is a storting or
onttrekking (5.9, 5.11) that the caller books in `b`. -/
@[artikel "Wet werkelijk rendement box 3" "5.56 aanhef en onderdeel d, 5.8 lid 1"]
def BezittingenEnSchulden.metContantGeld (b : BezittingenEnSchulden) (v : ContantGeldBedragen)
    (partnerHeleJaar : Bool) (bedragBegin bedragEinde : Euro) : BezittingenEnSchulden :=
  { b with
    saldoBegin := b.saldoBegin + contantGeldBezitting v partnerHeleJaar bedragBegin
    saldoEinde := b.saldoEinde + contantGeldBezitting v partnerHeleJaar bedragEinde }

/-! ## Deemed disposals at market value (art. 5.31, 5.32, 5.37 lid 1) -/

/-- The gain of a deemed disposal at market value. Art. 5.31: «Indien een onroerende zaak of een
deel daarvan op enig tijdstip niet meer tot de bezittingen behoort, wordt die onroerende zaak,
onderscheidenlijk dat deel daarvan, op het onmiddellijk daaraan voorafgaande tijdstip geacht te zijn
vervreemd tegen de waarde in het economische verkeer op dat tijdstip van die onroerende zaak,
onderscheidenlijk dat deel daarvan.» Art. 5.32 (novelle 37 053 A, onderdeel L) says the same for
«een financieel instrument of een deel daarvan» that no longer belongs to «de bezittingen en
schulden», and art. 5.37 lid 1 for all real estate and financial instruments when the taxpayer dies.
With 5.21 («de overdrachtsprijs, verminderd met de verkrijgingsprijs») and 5.22 lid 1 the transfer
price is the market value. Model simplification: a deemed disposal has no costs of disposal (no
transaction takes place), so the costs of 5.22 lid 1 are nil; `verkrijgingsprijs` is that of the
object or the part (5.23, 5.25, 10a.31; for instruments the average of 5.26). -/
@[artikel "Wet werkelijk rendement box 3" "5.31, 5.32, 5.37 lid 1, 5.21, 5.22 lid 1"]
def fictiefVervreemdingsvoordeel (waardeEconomischVerkeer verkrijgingsprijs : Euro) : Euro :=
  vervreemdingsvoordeel (overdrachtsprijs waardeEconomischVerkeer 0) verkrijgingsprijs

/-- A real estate object in the year it leaves the assets without a sale (5.31: for example a let
home that becomes the own home and moves to box 1; 5.37 lid 1: death): the deemed-disposal gain at
market value `waarde` against acquisition price `vp` is added to the year's disposal gain (5.15
lid 1 onderdeel b). A gift is not a deemed disposal but a disposal whose missing consideration
5.22 lid 2 replaces by the market value; without costs the gain is the same. Model simplification:
the days of ownership (`dagenInBezitNietInAanbouw`, 5.19 lid 2) stay the caller's. -/
@[artikel "Wet werkelijk rendement box 3" "5.31, 5.37 lid 1, 5.15 lid 1 onderdeel b"]
def OnroerendeZaak.metFictieveVervreemding (o : OnroerendeZaak) (waarde vp : Euro) :
    OnroerendeZaak :=
  { o with vervreemdingsvoordeel := o.vervreemdingsvoordeel + fictiefVervreemdingsvoordeel waarde vp }

/-- Art. 5.32 (novelle 37 053 A, onderdeel L): «Indien een financieel instrument of een deel daarvan
op enig tijdstip niet meer tot de bezittingen en schulden behoort, wordt dat financiële instrument,
onderscheidenlijk dat deel daarvan, op het onmiddellijk daaraan voorafgaande tijdstip geacht te zijn
vervreemd tegen de waarde in het economische verkeer op dat tijdstip van dat financiële instrument,
onderscheidenlijk dat deel daarvan.» `n` units leave the holding at market value `waarde` (of the
`n` units together); the gain uses the average acquisition price of 5.26 like a sale. An option that
expires unexercised leaves at value nil. Assumes `0 < n ≤ q.aantal`. -/
@[artikel "Wet werkelijk rendement box 3" "5.32 (novelle 37 053 A, onderdeel L), 5.21, 5.26"]
def Positie.fictiefVervreemd (q : Positie) (n : ℚ) (waarde : Euro) : Euro × Positie :=
  q.vervreemd n (overdrachtsprijs waarde 0)

/-- Art. 5.37 lid 1 (novelle 37 053 A, onderdeel P): «Indien de belastingplichtige door overlijden
ophoudt binnenlands belastingplichtig te zijn, worden de onroerende zaken of financiële instrumenten
op het onmiddellijk daaraan voorafgaande tijdstip geacht te zijn vervreemd tegen de waarde in het
economische verkeer op dat tijdstip van die onroerende zaken, onderscheidenlijk financiële
instrumenten.» Returns the deemed-disposal gains of the year of death, first for the real estate
(each object as (market value, acquisition price)), then for the financial instruments (each
holding with the market value of the whole holding; the gain is that value less the holding's total
acquisition price, which is the average of 5.26 times the units). The first goes into
`OnroerendeZaak.vervreemdingsvoordeel`, the second into `FinancieleInstrumenten.vervreemdingsvoordelen`.
Assets under yearly accrual need no deemed disposal: 5.12 lid 2 values them at the end of the tax
liability. -/
@[artikel "Wet werkelijk rendement box 3" "5.37 lid 1 (novelle 37 053 A, onderdeel P), 5.21, 5.26"]
def vervreemdingsvoordelenBijOverlijden (onroerendeZaken : List (Euro × Euro))
    (posities : List (Positie × Euro)) : Euro × Euro :=
  ((onroerendeZaken.map fun z => fictiefVervreemdingsvoordeel z.1 z.2).sum,
    (posities.map fun q => fictiefVervreemdingsvoordeel q.2 q.1.verkrijgingsprijs).sum)

/-! ## Options and forwards (art. 5.29, 5.30, 5.30a, 5.30b) -/

/-- Art. 5.29 lid 1 (36 748 A text with the replacements of novelle 37 053 A, onderdeel I,
applied; unofficial consolidation): «Indien een koopoptie op een of meer financiële
instrumenten wordt uitgeoefend, wordt de verkrijgingsprijs van de koopoptie gerekend tot de
verkrijgingsprijs van het verworven financiële instrument, onderscheidenlijk de verworven financiële
instrumenten.» Art. 5.30a lid 1 (onderdeel K): «Indien de belastingplichtige tegen betaling een
termijncontract verwerft om een of meer financiële instrumenten te verwerven en dat termijncontract
wordt uitgeoefend, wordt de verkrijgingsprijs van dat termijncontract gerekend tot de
verkrijgingsprijs van het verworven financiële instrument, onderscheidenlijk de verworven financiële
instrumenten.» Exercise buys `n` units at `vpInstrumenten` (strike plus purchase costs, 5.23 lid 1);
the acquisition price `vpRecht` of the option or forward (the average of 5.26 for a holding of
several) is added. Model choice: the exercised right also stops belonging to the assets, but 5.29
lid 1 and 5.30a lid 1 are read as going before the deemed disposal of 5.32, so the right gives no
gain or loss of its own (otherwise its price would count twice); the text does not say this in so
many words. Removing the right from its own holding is the caller's. -/
@[artikel "Wet werkelijk rendement box 3" "5.29 lid 1, 5.30a lid 1 (novelle 37 053 A, onderdelen I en K)"]
def Positie.verkrijgDoorUitoefening (q : Positie) (n : ℚ) (vpInstrumenten vpRecht : Euro) :
    Positie :=
  q.verkrijg n (vpInstrumenten + vpRecht)

/-- Art. 5.30 lid 1 (36 748 A text with the replacements of novelle 37 053 A, onderdeel J,
applied; unofficial consolidation): «Indien de belastingplichtige een recht
uitoefent om een of meer financiële instrumenten te vervreemden, wordt de verkrijgingsprijs van dat
recht aangemerkt als kosten ter zake van die vervreemding.» Art. 5.30b lid 1 (onderdeel K): the same
for «een termijncontract [...] om een of meer financiële instrumenten te vervreemden» acquired
«tegen betaling». Exercise sells `n` units for `tegenprestatie` (the strike); the acquisition price
`vpRecht` of the put or forward is added to the selling costs `kosten`, so it lowers the transfer
price of 5.22 lid 1. As in `Positie.verkrijgDoorUitoefening`, the exercised right itself gives no
separate deemed disposal (model choice). Assumes `0 < n ≤ q.aantal`. -/
@[artikel "Wet werkelijk rendement box 3" "5.30 lid 1, 5.30b lid 1 (novelle 37 053 A, onderdelen J en K), 5.22 lid 1"]
def Positie.vervreemdDoorUitoefening (q : Positie) (n : ℚ) (tegenprestatie kosten vpRecht : Euro) :
    Euro × Positie :=
  q.vervreemd n (overdrachtsprijs tegenprestatie (kosten + vpRecht))

/-- Writing an option or receiving a consideration for a forward. Art. 5.29 lid 2 (unofficial
consolidation with novelle onderdeel I): «Het vervreemdingsvoordeel ter zake van het door de
belastingplichtige verlenen van een koopoptie op een of meer financiële instrumenten wordt gesteld
op het bedrag van de overdrachtsprijs. Het voordeel wordt geacht te zijn genoten op het tijdstip
waarop de koopoptie is verleend.» Art. 5.30 lid 2 (consolidated with onderdeel J) says the same for
«het door de belastingplichtige verlenen van een recht om een of meer financiële instrumenten aan
hem te vervreemden», and 5.30a lid 2 and 5.30b lid 2 (onderdeel K) for a consideration received
«ter zake van het sluiten van een termijncontract». The gain is the premium less the costs
(5.22 lid 1), in full, in the year the option is written or the forward concluded; the acquisition
price of the underlying plays no role (MvT 36 748 nr. 3 on 5.29), and a writer who has to buy under
an exercised put does not set the premium off against the acquisition price of what he buys (MvT on
5.30 lid 2). -/
@[artikel "Wet werkelijk rendement box 3" "5.29 lid 2, 5.30 lid 2, 5.30a lid 2, 5.30b lid 2 (novelle 37 053 A, onderdelen I, J en K)"]
def vervreemdingsvoordeelVerleendRecht (tegenprestatie kosten : Euro) : Euro :=
  overdrachtsprijs tegenprestatie kosten

/-! ## Loss of a deceased partner (art. 5.67 lid 3) -/

/-- Art. 5.67 lid 3: «Het verlies uit sparen en beleggen voor zover dit is voortgevloeid uit de
toerekening van gemeenschappelijke inkomensbestanddelen aan de belastingplichtige en niet kan worden
verrekend met inkomens uit sparen en beleggen van de jaren waarin de belastingplichtige een partner
heeft, wordt ingeval het partnerschap door het overlijden van de belastingplichtige eindigt
aangemerkt als verlies uit sparen en beleggen van de partner mits zowel de belastingplichtige als
zijn partner op het tijdstip van beëindiging binnenlandse belastingplichtige of kwalificerende
buitenlandse belastingplichtige als bedoeld in artikel 7.8 was.» The amount that passes: the part
`verliesUitToerekening` (≥ 0) of the deceased's losses that came from the partner split (for
full-year partners the whole box 3 income is such a component, 2.17 lid 5 c), capped by what is
still unused in `overledene`, the deceased's state after the year of death; nil unless both were
resident or qualifying non-resident taxpayers. Model simplification: the statute does not say in
which order losses of different origin were set off, so the split of the remaining loss by origin
is the caller's. -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 3"]
def verliesOvergangBijOverlijden (overledene : Jaarstaat) (verliesUitToerekening : Euro)
    (beidenBinnenlands : Bool) : Euro :=
  if beidenBinnenlands then min verliesUitToerekening overledene.teVerrekenenVerliezen else 0

/-- The surviving partner's state after the death of the partner (5.67 lid 3): the passed loss is
added to the survivor's own carried losses. Model choice: it is added to the state the survivor
carries out of the year of death, so it is first set off in the next year; whether it may also be
set off against the survivor's income of the year of death the text does not settle. -/
@[artikel "Wet werkelijk rendement box 3" "5.67 lid 3"]
def Jaarstaat.naOverlijdenPartner (overblijvende overledene : Jaarstaat)
    (verliesUitToerekening : Euro) (beidenBinnenlands : Bool) : Jaarstaat :=
  ⟨overblijvende.teVerrekenenVerliezen +
    verliesOvergangBijOverlijden overledene verliesUitToerekening beidenBinnenlands⟩

/-! ## Verzamelinkomen (art. 2.18 as amended) -/

/-- Art. 2.18 as 36 748 A art. I onderdeel H reads: «Verzamelinkomen is het gezamenlijke bedrag van:
a. het inkomen uit werk en woning; b. het inkomen uit aanmerkelijk belang; en c. het inkomen uit
sparen en beleggen; verminderd met daarin begrepen te conserveren inkomen.» The box 3 part is the
income (`inkomen`, or `inkomenPartner` for partners), after the heffingsvrij resultaat and the
personal deduction but before set-off of carried losses (MvT 36 748 nr. 3: «Omdat bij het bepalen
van het verzamelinkomen geen rekening dient te worden gehouden met de te verrekenen verliezen»). A
negative box 3 income lowers the verzamelinkomen in full, also the € 500 that never becomes a loss
under 5.65 (nota 36 748 nr. 6: «Bij het bepalen van het verzamelinkomen wordt het negatieve box
3-inkomen uit het betreffende kalenderjaar meegerekend en in voorkomend geval gesaldeerd met
eventuele positieve inkomens uit box 1 of box 2.»). -/
@[artikel "Wet werkelijk rendement box 3" "2.18 (art. I onderdeel H)"]
def verzamelinkomen (inkomenWerkEnWoning inkomenAanmerkelijkBelang inkomenSparenEnBeleggen
    teConserverenInkomen : Euro) : Euro :=
  inkomenWerkEnWoning + inkomenAanmerkelijkBelang + inkomenSparenEnBeleggen - teConserverenInkomen

end NlTax.WerkelijkRendement
