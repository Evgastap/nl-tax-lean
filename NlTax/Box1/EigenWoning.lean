import NlTax.Basic

/-!
# Eigen woning: Wet IB 2001 afdeling 3.6 and 3.6a (tax year 2026)

What the own home adds to box 1, in the order of the statute:

* `voordelenArt3112` is the benefit that art. 3.112 sets (the forfait table of lid 1, nil for an
  empty home under lid 4, 0,55% during temporary absence under lid 5). `tijdelijkeVerhuur` adds 70%
  of income from temporary letting (art. 3.113). `voordelenUitEigenWoning` is their sum.
* `belastbareInkomsten` is art. 3.110: benefits minus the deductible costs of art. 3.120. It may be
  negative, which is the normal case with a mortgage; nothing floors it.
* `aftrekGeenOfGeringeEigenwoningschuld` ("Hillen", art. 3.123a) is a separate deduction from
  inkomen uit werk en woning (art. 3.1 lid 2 onderdeel h). It is not part of the belastbare
  inkomsten uit eigen woning, and it is not an item of art. 2.10 lid 3.
* `saldoEigenWoning` is what one owner's main home adds to inkomen uit werk en woning in a full
  year: art. 3.1 lid 2 onderdeel e minus onderdeel h.
* `aftrekbareKostenVoorTariefsaanpassing` is the item of art. 2.10 lid 3 onderdeel d: the gross
  costs, not the net home result.

The repayment test of art. 3.119c is `maximaleEigenwoningschuld` and `voldoetAanAflossingseis`.
Of the eigenwoningschuld (art. 3.119a) and the eigenwoningreserve (art. 3.119aa) only the
arithmetic is modelled: the conditions that turn on facts (what a debt was used for, who the lender
is, the information duty) are left to the caller.

The eigenwoningschuld over the years is in the sections from "Debts in connection with the home"
(art. 3.119a lid 2 onderdeel c and lid 10) on:
* loan costs (art. 3.119a lid 2 c), the joint debt with the partner (lid 10), the decreases of the
  eigenwoningreserve and its three-year expiry by layers (art. 3.119aa lid 2 to 6),
* co-owners who are not partners (art. 3.121) and the allocation of costs to years (art. 3.123a
  lid 4),
* `nieuweEigenwoningschuld`: the repayment schedules of a new debt after a rate change, a
  refinancing or a move, and the aflossingsstand (art. 3.119c lid 2 to 6 and 3.119d),
* `aflossingstoetsEindeJaar`: the yearly 31 December test with its grace year and excuses (art.
  3.119e lid 1 to 4), with the factual excuses as Bool inputs.
Statements about them are in `NlTax.Theorems.Eigenwoningschuld`.

All amounts are exact rationals. The statute has no rounding rule for any amount in this module.
The `…Afgerond` helpers at the end are Belastingdienst practice, used only to reproduce rounded
official figures in `NlTax.Tests.EigenWoning`.

The text in force from 2026-02-21 is word for word the same for every article used here (checked
in the research notes), so one parameter set covers all of 2026.
-/

namespace NlTax.EigenWoning

/-! ## Parameters -/

/-- The figures of afdeling 3.6 and 3.6a that change by year. Each field holds a figure as printed
in the statute for that year; the field docstrings name the provision. -/
@[modelkeuze "parameterstructuur voor de jaarafhankelijke bedragen en percentages van afdeling 3.6 en 3.6a"]
structure Parameters where
  /-- Art. 3.112 lid 1, first row: up to this eigenwoningwaarde the benefit is nil (€ 12.500). -/
  forfaitGrens1 : Euro
  /-- Art. 3.112 lid 1: upper bound ("maar niet meer dan") of the 0,10% row (€ 25.000). -/
  forfaitGrens2 : Euro
  /-- Art. 3.112 lid 1: upper bound of the 0,20% row (€ 50.000). -/
  forfaitGrens3 : Euro
  /-- Art. 3.112 lid 1: upper bound of the 0,25% row (€ 75.000). -/
  forfaitGrens4 : Euro
  /-- Art. 3.112 lid 1: upper bound of the 0,35% row and start of the top row (2026: € 1.350.000). -/
  forfaitGrens5 : Euro
  /-- Art. 3.112 lid 1: percentage of the second row, of the whole value (0,10%). -/
  forfaitPct1 : ℚ
  /-- Art. 3.112 lid 1: percentage of the third row (0,20%). -/
  forfaitPct2 : ℚ
  /-- Art. 3.112 lid 1: percentage of the fourth row (0,25%). -/
  forfaitPct3 : ℚ
  /-- Art. 3.112 lid 1: percentage of the fifth row (0,35%). -/
  forfaitPct4 : ℚ
  /-- Art. 3.112 lid 1, top row: the fixed amount (2026: € 4.725). -/
  forfaitVastBedrag : Euro
  /-- Art. 3.112 lid 1, top row: percentage of the value above `forfaitGrens5` (2,35%). -/
  forfaitPctBoven : ℚ
  /-- Art. 3.112 lid 5: percentage during temporary absence, of the whole value (0,55%). -/
  uitzendingPct : ℚ
  /-- Art. 3.112 lid 5, second sentence: threshold (2026: € 1.350.000, printed again in lid 5). -/
  uitzendingGrens : Euro
  /-- Art. 3.112 lid 5, second sentence: fixed amount (2026: € 7.425). -/
  uitzendingVastBedrag : Euro
  /-- Art. 3.112 lid 5, second sentence: percentage of the value above the threshold (2,35%). -/
  uitzendingPctBoven : ℚ
  /-- Art. 3.113: share of the letting benefits added to the benefit (70 percent). -/
  tijdelijkeVerhuurPct : ℚ
  /-- Art. 3.114 lid 1: room-letting proceeds up to this amount per year are exempt (2026: € 6.633). -/
  kamerverhuurGrens : Euro
  /-- Art. 3.120 lid 5: closing commission is not prepaid cost up to this share of the debts (1,5%). -/
  afsluitprovisiePct : ℚ
  /-- Art. 3.120 lid 5: and up to this amount in total (€ 3630). -/
  afsluitprovisieMax : Euro
  /-- Art. 3.123a lid 2: the "Hillen" percentage (2026: 71,867%). -/
  hillenPct : ℚ

attribute [artikel "Wet IB 2001" "3.112 lid 1"] Parameters.forfaitGrens1 Parameters.forfaitGrens2
  Parameters.forfaitGrens3 Parameters.forfaitGrens4 Parameters.forfaitGrens5 Parameters.forfaitPct1
  Parameters.forfaitPct2 Parameters.forfaitPct3 Parameters.forfaitPct4 Parameters.forfaitVastBedrag
  Parameters.forfaitPctBoven
attribute [artikel "Wet IB 2001" "3.112 lid 5"] Parameters.uitzendingPct Parameters.uitzendingGrens
  Parameters.uitzendingVastBedrag Parameters.uitzendingPctBoven
attribute [artikel "Wet IB 2001" "3.113"] Parameters.tijdelijkeVerhuurPct
attribute [artikel "Wet IB 2001" "3.114 lid 1"] Parameters.kamerverhuurGrens
attribute [artikel "Wet IB 2001" "3.120 lid 5"] Parameters.afsluitprovisiePct
  Parameters.afsluitprovisieMax
attribute [artikel "Wet IB 2001" "3.123a lid 2"] Parameters.hillenPct

/-- The figures of the text in force on 1 January 2026 (the amounts of 3.112 and 3.114 and the
percentage of 3.123a as set for 2026 by Stcrt. 2025, 40487).

Art. 3.112 lid 1: «€ 75.000 | € 1.350.000 | 0,35% van deze waarde» and «€ 4.725 vermeerderd met
2,35% van de eigenwoningwaarde voor zover deze uitgaat boven € 1.350.000»; lid 5: «0,55% van de
eigenwoningwaarde» and «€ 7.425 vermeerderd met 2,35%»; art. 3.113: «70 percent»; art. 3.114:
«€ 6.633 per jaar»; art. 3.120 lid 5: «1,5% van het bedrag van de aangegane schulden en tevens
gezamenlijk een bedrag van € 3630»; art. 3.123a lid 2: «71,867%». -/
@[artikel "Wet IB 2001" "3.112 lid 1 en 5, 3.113, 3.114 lid 1, 3.120 lid 5, 3.123a lid 2 (tekst 1-1-2026)"]
def p2026 : Parameters where
  forfaitGrens1 := 12500
  forfaitGrens2 := 25000
  forfaitGrens3 := 50000
  forfaitGrens4 := 75000
  forfaitGrens5 := 1350000
  forfaitPct1 := pct 0.10
  forfaitPct2 := pct 0.20
  forfaitPct3 := pct 0.25
  forfaitPct4 := pct 0.35
  forfaitVastBedrag := 4725
  forfaitPctBoven := pct 2.35
  uitzendingPct := pct 0.55
  uitzendingGrens := 1350000
  uitzendingVastBedrag := 7425
  uitzendingPctBoven := pct 2.35
  tijdelijkeVerhuurPct := pct 70
  kamerverhuurGrens := 6633
  afsluitprovisiePct := pct 1.5
  afsluitprovisieMax := 3630
  hillenPct := pct 71.867

/-- The figures of the text in force on 1 January 2025 (statute file wetib2001-2025-01-01). Different
from 2026: «€ 1.330.000», «€ 4.655», «€ 7.315», «€ 6.324» and the Hillen percentage «76 2/3%». All
other figures (the low rows, 2,35%, 0,55%, 70 percent, 1,5% and € 3630) are the same. -/
@[artikel "Wet IB 2001" "3.112 lid 1 en 5, 3.113, 3.114 lid 1, 3.120 lid 5, 3.123a lid 2 (tekst 1-1-2025)"]
def p2025 : Parameters where
  forfaitGrens1 := 12500
  forfaitGrens2 := 25000
  forfaitGrens3 := 50000
  forfaitGrens4 := 75000
  forfaitGrens5 := 1330000
  forfaitPct1 := pct 0.10
  forfaitPct2 := pct 0.20
  forfaitPct3 := pct 0.25
  forfaitPct4 := pct 0.35
  forfaitVastBedrag := 4655
  forfaitPctBoven := pct 2.35
  uitzendingPct := pct 0.55
  uitzendingGrens := 1330000
  uitzendingVastBedrag := 7315
  uitzendingPctBoven := pct 2.35
  tijdelijkeVerhuurPct := pct 70
  kamerverhuurGrens := 6324
  afsluitprovisiePct := pct 1.5
  afsluitprovisieMax := 3630
  hillenPct := pct (76 + 2 / 3)

/-- The Hillen percentage of art. 3.123a lid 2 in calendar year `2026 + k`, as current law fixes
it.

Art. 10.6bis: «Bij het begin van het kalenderjaar wordt het in artikel 3.123a, tweede lid,
vermelde percentage bij ministeriële regeling vervangen door een ander percentage. Dit percentage
wordt berekend door het te vervangen percentage te verlagen met 4,8%-punt.» Stb. 2017, 523
art. III (as amended by Stb. 2025, 444 art. XXXVIIIBIS, «2048» becomes «2041»): from 1 January 2041
«Afdeling 3.6a vervalt».

So the percentage is 71,867 − 4,8 × k for k = 0 … 14 (2026 … 2040, ending at 4,667) and 0 from
2041, when the deduction no longer exists. Each step starts from the printed percentage, so no
rounding arises (71,867 is itself the rounded result of 76 2/3 − 4,8, but that rounding happened in
the regulation for 2026 and is now statute text). Model note: these are figures of current law;
a later act can change them, and a ministerial regulation writes each year's figure into
art. 3.123a (the one for 2027 was not yet published on 2026-12-19). -/
@[artikel "Wet IB 2001" "10.6bis; Stb. 2017, 523 art. III zoals gewijzigd bij Stb. 2025, 444"]
def hillenpercentage (k : ℕ) : ℚ :=
  if k ≤ 14 then pct 71.867 - k * pct 4.8 else 0

/-! ## Benefits: art. 3.112, 3.113, 3.114, 3.115 -/

/-- Eigenwoningforfait, art. 3.112 lid 1.

«De voordelen uit eigen woning worden bij een eigenwoningwaarde van:», with the table
* «meer dan | maar niet meer dan | op jaarbasis»
* «– | € 12.500 | nihil»
* «€ 12.500 | € 25.000 | 0,10% van deze waarde»
* «€ 25.000 | € 50.000 | 0,20% van deze waarde»
* «€ 50.000 | € 75.000 | 0,25% van deze waarde»
* «€ 75.000 | € 1.350.000 | 0,35% van deze waarde»
* «€ 1.350.000 | | € 4.725 vermeerderd met 2,35% van de eigenwoningwaarde voor zover deze uitgaat
  boven € 1.350.000»

Each row is open below and closed above ("meer dan … maar niet meer dan"). The percentage of a row
applies to the whole value ("van deze waarde"), so the amount jumps at 12.500, 25.000, 50.000 and
75.000, and is continuous at 1.350.000. The amount is per full year ("op jaarbasis"): part years
are `voordelenDeelVanJaar`, co-owners `voordelenMedeEigenaar`. Model simplification: the
eigenwoningwaarde (lid 2 and 3, the WOZ value) is an input; a value of 0 or less gives nil. -/
@[artikel "Wet IB 2001" "3.112 lid 1"]
def eigenwoningforfait (p : Parameters) (woz : Euro) : Euro :=
  if woz ≤ p.forfaitGrens1 then 0
  else if woz ≤ p.forfaitGrens2 then p.forfaitPct1 * woz
  else if woz ≤ p.forfaitGrens3 then p.forfaitPct2 * woz
  else if woz ≤ p.forfaitGrens4 then p.forfaitPct3 * woz
  else if woz ≤ p.forfaitGrens5 then p.forfaitPct4 * woz
  else p.forfaitVastBedrag + p.forfaitPctBoven * voorZoverMeerDan woz p.forfaitGrens5

/-- Benefit during temporary absence (uitzending), art. 3.112 lid 5.

«De voordelen uit een eigen woning als bedoeld in artikel 3.111, zesde lid, worden gesteld op
0,55% van de eigenwoningwaarde. In afwijking van de eerste volzin, worden bij een
eigenwoningwaarde van meer dan € 1.350.000 de voordelen gesteld op € 7.425 vermeerderd met 2,35%
van de eigenwoningwaarde voor zover deze uitgaat boven € 1.350.000.»

There are no low rows: 0,55% applies from the first euro. The amount is continuous at the
threshold (0,55% × 1.350.000 = 7.425). Model note: the WOZ value is assumed to be ≥ 0; a negative
input would give a negative benefit. -/
@[artikel "Wet IB 2001" "3.112 lid 5"]
def forfaitUitzending (p : Parameters) (woz : Euro) : Euro :=
  if woz ≤ p.uitzendingGrens then p.uitzendingPct * woz
  else p.uitzendingVastBedrag + p.uitzendingPctBoven * voorZoverMeerDan woz p.uitzendingGrens

/-- Which rule of art. 3.112 sets the benefit, given the case of art. 3.111 the home falls under.

Whether a building is an eigen woning at all, and under which lid of art. 3.111, depends on facts
(main residence "anders dan tijdelijk", the 50% share in value changes, the time limits of lid 2 to
6, the joint choice of lid 9 and 10). Those facts are not modelled: the caller picks the case. -/
@[artikel "Wet IB 2001" "3.111 lid 1 tot en met 6, voor zover zij bepalen welk lid van 3.112 geldt"]
inductive Woningsoort where
  /-- Art. 3.111 lid 1 (main home), lid 4 (left to the former partner) or lid 5 (after admission
  to a care home): the table of art. 3.112 lid 1. -/
  | hoofdverblijf
  /-- Art. 3.111 lid 2 (old home, empty and meant for sale) or lid 3 (new home, empty or being
  built): art. 3.112 lid 4, «worden gesteld op nihil». -/
  | leegstaandOfInAanbouw
  /-- Art. 3.111 lid 6 (temporary absence, on request): art. 3.112 lid 5, 0,55%. -/
  | tijdelijkAfwezig

/-- The benefit of one home as art. 3.112 sets it, per full year.

Art. 3.112 lid 4: «De voordelen uit een eigen woning als bedoeld in artikel 3.111, tweede en derde
lid, worden gesteld op nihil.» The other two cases are lid 1 (`eigenwoningforfait`) and lid 5
(`forfaitUitzending`). This is the amount art. 3.123a calls «de voordelen uit eigen woning,
bedoeld in artikel 3.112». -/
@[artikel "Wet IB 2001" "3.112 lid 1, 4 en 5"]
def voordelenArt3112 (p : Parameters) (soort : Woningsoort) (woz : Euro) : Euro :=
  match soort with
  | .hoofdverblijf => eigenwoningforfait p woz
  | .leegstaandOfInAanbouw => 0
  | .tijdelijkAfwezig => forfaitUitzending p woz

/-- The benefit for the part of the year in which the home was an eigen woning.

Art. 3.112 lid 6 fixes only the dates: «wordt de aanvangsdatum, onderscheidenlijk de einddatum van
de periode waarover de voordelen uit die eigen woning in aanmerking worden genomen gesteld op de
aanvangsdatum, onderscheidenlijk de einddatum waarop het adres van de desbetreffende eigen woning
als woonadres van de belastingplichtige is opgenomen in de basisregistratie personen.» The law
gives no formula for the fraction of the year. Model choice: calendar days / 365, as the
Belastingdienst does ("Deel van het jaar eigen woning": «€ 966 : 365 x 107»). The row of the table
is chosen on the full-year value first. 2026 has 365 days. The day count (including which
registration day counts for which home) is an input. -/
@[modelkeuze "deel van het jaar: dagen/365 zoals de Belastingdienst; de wet geeft alleen 'op jaarbasis' en de data (3.112 lid 6)"]
def voordelenDeelVanJaar (voordelenOpJaarbasis : Euro) (dagen : ℕ) : Euro :=
  voordelenOpJaarbasis * dagen / 365

/-- Co-owners who are not each other's partner, art. 3.115.

«De voordelen uit een woning die voor twee of meer belastingplichtigen die geen partner van elkaar
zijn samen een eigen woning is, worden voor elk van hen in aanmerking genomen naar de mate waarin
zij op grond van artikel 3.111, eerste lid, tot de woning gerechtigd zijn.»

The row of the table is chosen on the value of the whole home; then the share is taken. The share
(`0 ≤ aandeel ≤ 1`) is an input. -/
@[artikel "Wet IB 2001" "3.115"]
def voordelenMedeEigenaar (voordelen : Euro) (aandeel : ℚ) : Euro :=
  aandeel * voordelen

/-- Temporary letting of the whole home, art. 3.113.

«Met betrekking tot de eigen woning die tijdelijk ter beschikking is gesteld aan derden wordt het
ingevolge artikel 3.112 als voordelen uit eigen woning in aanmerking te nemen bedrag vermeerderd met
70 percent van de voordelen ter zake van het ter beschikking stellen.»

Returns the increase. Model simplification: the letting benefits (rent minus the costs the letting
itself causes) are an input. -/
@[artikel "Wet IB 2001" "3.113"]
def tijdelijkeVerhuur (p : Parameters) (verhuurvoordelen : Euro) : Euro :=
  p.tijdelijkeVerhuurPct * verhuurvoordelen

/-- The amount test of the room-letting exemption, art. 3.114 lid 1.

«Indien de opbrengsten uit het anders dan voor korte duur ter beschikking stellen van al dan niet
gestoffeerde of gemeubileerde woonruimte die geen zelfstandige woning vormt en deel uitmaakt van de
woning die de belastingplichtige anders dan tijdelijk als hoofdverblijf ter beschikking staat, niet
meer bedragen dan € 6.633 per jaar, wordt die woonruimte aangemerkt als onderdeel van de eigen
woning en worden de voordelen, andere dan bedoeld in artikel 3.112, eerste lid, niet in aanmerking
genomen.»

A cliff: at 6.633 the whole proceeds are exempt, at 6.633,01 none are. Model simplification: only
the amount is tested; the other conditions (not short-term, not an independent dwelling, both
registered at the address, lid 2) are facts for the caller. -/
@[artikel "Wet IB 2001" "3.114 lid 1"]
abbrev kamerverhuurvrijstelling (p : Parameters) (opbrengsten : Euro) : Prop :=
  opbrengsten ≤ p.kamerverhuurGrens

/-- The voordelen uit eigen woning of one home: the art. 3.112 benefit plus the art. 3.113
increase. This is the first term of art. 3.110. The taxable part of a KEW/SEW/BEW payout
(art. 10bis.3) is not included; it is left out of this model. -/
@[artikel "Wet IB 2001" "3.112 en 3.113"]
def voordelenUitEigenWoning (p : Parameters) (soort : Woningsoort) (woz verhuurvoordelen : Euro) :
    Euro :=
  voordelenArt3112 p soort woz + tijdelijkeVerhuur p verhuurvoordelen

/-! ## Taxable income from the home: art. 3.110 and 3.120 -/

/-- Belastbare inkomsten uit eigen woning, art. 3.110.

«Belastbare inkomsten uit eigen woning zijn de voordelen uit eigen woning verminderd met de op die
voordelen drukkende aftrekbare kosten (artikel 3.120).»

No floor: a result below zero lowers other box 1 income. `aftrekbareKosten` are the costs of
art. 3.120 taken into account in the year (cash basis, art. 3.147, after the prepayment rules of
art. 3.120 lid 3 and 4). -/
@[artikel "Wet IB 2001" "3.110"]
def belastbareInkomsten (voordelen aftrekbareKosten : Euro) : Euro :=
  voordelen - aftrekbareKosten

/-- Belastbare inkomsten uit eigen woning for one owner of one main home for the full year, with
no letting: art. 3.110 with the forfait of art. 3.112 lid 1 and the costs of art. 3.120. -/
@[artikel "Wet IB 2001" "3.110 met 3.112 lid 1 en 3.120"]
def belastbareInkomstenEigenWoning (p : Parameters) (woz kosten : Euro) : Euro :=
  belastbareInkomsten (eigenwoningforfait p woz) kosten

/-- The interest on a loan that is only partly eigenwoningschuld.

Art. 3.120 lid 1 onderdeel a: «de renten van schulden die behoren tot de eigenwoningschuld». When
only part of a loan belongs to the eigenwoningschuld, the law does not say how its interest is
split. Model choice: in proportion to the debt, as the Belastingdienst does («rente x (maximale
eigenwoningschuld / totale hypotheek of lening) = aftrekbare rente»). With `totaleSchuld = 0` the
result is 0. -/
@[modelkeuze "rente naar evenredigheid van de eigenwoningschuld (Belastingdienst); 3.120 lid 1 a zegt niet hoe te splitsen"]
def renteEigenwoningschuld (rente totaleSchuld eigenwoningschuld : Euro) : Euro :=
  rente * (eigenwoningschuld / totaleSchuld)

/-- Negative interest received on the same home debt is set off against the interest paid.

The statute has no sentence on negative interest. The Belastingdienst sets the two off («Dan moet u
uw rente die u in dat kalenderjaar betaalde, salderen met de ontvangen (hypotheek)rente») and a net
receipt is not reported, so the result is never below 0. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst: negatieve rente salderen, per saldo ontvangen rente niet belast; geen wettekst"]
def renteNaSaldering (betaald ontvangen : Euro) : Euro :=
  verminderdTotNihil betaald ontvangen

/-- Prepaid interest taken into account in the year of payment, art. 3.120 lid 3 onderdeel a.

«De in een kalenderjaar bij wijze van vooruitbetaling voldane renten van schulden en kosten van
geldleningen worden niet in aanmerking genomen: a. indien zij betrekking hebben op tijdvakken die
eindigen later dan zes maanden na afloop van het kalenderjaar waarin zij zijn voldaan doch slechts
voor zover zij betrekking hebben op de periode die aanvangt na afloop van het kalenderjaar, waarbij
die renten naar evenredigheid worden toegerekend aan kalendermaanden en gedeelten van
kalendermaanden als kalendermaand worden aangemerkt»

If the period ends at most six months after the year, the whole amount counts now. Otherwise only
the share of the calendar months in the year counts. Model simplification: whether the period ends
later than six months after the year, and both month counts, are inputs (the statute counts part
months as whole months; the Belastingdienst example divides by 24 where a literal count of touched
calendar months gives 25, see the tests). Lid 3 onderdeel b (end of domestic tax liability) is
left out. -/
@[artikel "Wet IB 2001" "3.120 lid 3 onderdeel a"]
def vooruitbetaaldeRenteInJaar (bedrag : Euro) (eindigtLaterDanZesMaandenNaJaar : Bool)
    (maandenInJaar maandenTotaal : ℕ) : Euro :=
  if eindigtLaterDanZesMaandenNaJaar then bedrag * maandenInJaar / maandenTotaal else bedrag

/-- The deferred part of prepaid interest, per later year, art. 3.120 lid 4.

«Vooruitbetaalde renten en kosten van geldleningen die op grond van het derde lid, onderdeel a,
niet in aanmerking zijn genomen, worden […] geacht in gelijke delen te zijn voldaan in elk van de op
het in het derde lid bedoelde kalenderjaar volgende kalenderjaren waarop de renten of kosten van
geldleningen betrekking hebben, waarbij gedeelten van kalenderjaren als kalenderjaren worden
aangemerkt.»

`latereJaren` is the number of later calendar years the payment relates to (part years count as
whole). Left out: the end of domestic tax liability, and the year of death (the rest counts at
once). With `latereJaren = 0` the result is 0. -/
@[artikel "Wet IB 2001" "3.120 lid 4"]
def vooruitbetaaldeRentePerLaterJaar (bedrag inJaar : Euro) (latereJaren : ℕ) : Euro :=
  (bedrag - inJaar) / latereJaren

/-- The part of a closing commission that is not treated as prepaid, art. 3.120 lid 5.

«Afsluitprovisies die zijn voldaan ter zake van schulden die behoren tot de eigenwoningschuld
worden niet gerekend tot de bij wijze van vooruitbetaling voldane renten van schulden en kosten van
geldleningen, mits de woning in het kalenderjaar of in de daaropvolgende twee jaren de
belastingplichtige als hoofdverblijf ter beschikking staat, een en ander voor zover zij niet meer
belopen dan 1,5% van het bedrag van de aangegane schulden en tevens gezamenlijk een bedrag van
€ 3630 niet te boven gaan.»

The rest of the commission falls under the prepayment rules (`vooruitbetaaldeRenteInJaar`). Model
simplification: the main-residence condition is a fact for the caller. -/
@[artikel "Wet IB 2001" "3.120 lid 5"]
def afsluitprovisieNietVooruitbetaald (p : Parameters) (afsluitprovisie aangeganeSchulden : Euro) :
    Euro :=
  min afsluitprovisie (min (p.afsluitprovisiePct * aangeganeSchulden) p.afsluitprovisieMax)

/-! ## The deduction for no or a small home debt: art. 3.123a -/

/-- Aftrek wegens geen of geringe eigenwoningschuld ("Hillen"), art. 3.123a lid 1 and 2.

Lid 1: «Indien de voordelen uit eigen woning, bedoeld in artikel 3.112, meer bedragen dan de op
deze voordelen drukkende aftrekbare kosten, komt de belastingplichtige in aanmerking voor de aftrek
wegens geen of geringe eigenwoningschuld.» Lid 2: «De aftrek wegens geen of geringe
eigenwoningschuld is gelijk aan 71,867% van het verschil tussen de voordelen uit eigen woning,
bedoeld in artikel 3.112, en de op deze voordelen drukkende aftrekbare kosten.»

`voordelen` are the benefits of art. 3.112 only (`voordelenArt3112`, summed over the homes).
Model choice on an open point: the 70% letting increase of art. 3.113 is left out of the
difference, following the literal "bedoeld in artikel 3.112" (the other reading is arguable,
because 3.113 is worded as an increase of the 3.112 amount; no official text settles it).
`kosten` are the costs allocated to the year under lid 4 («naar evenredigheid toegerekend aan de
tijdvakken waarop deze kosten betrekking hebben»), which can differ from the costs paid in the
year; closing commission up to the maximum of art. 3.120 lid 5 is not allocated but counts in the
year paid (lid 4, second sentence). The caller does both. The deduction is continuous where the
benefits equal the costs. -/
@[artikel "Wet IB 2001" "3.123a lid 1 en 2"]
def aftrekGeenOfGeringeEigenwoningschuld (p : Parameters) (voordelen kosten : Euro) : Euro :=
  p.hillenPct * voorZoverMeerDan voordelen kosten

/-- The share of each partner in the Hillen deduction, art. 3.123a lid 3, second sentence.

«De aftrek wegens geen of geringe eigenwoningschuld wordt in dat geval gesteld op een evenredig
gedeelte van de in het tweede lid berekende aftrek, bepaald naar de verhouding waarin de belastbare
inkomsten uit eigen woning die worden geacht bij de belastingplichtige op te komen, staan tot de
gezamenlijke belastbare inkomsten uit eigen woning van hem en zijn partner.»

Model choice where the law is silent: when the joint belastbare inkomsten are exactly 0 (possible,
because they are on a cash basis while the deduction uses allocated costs) the ratio is 0/0; this
model then gives each partner half, as art. 2.17 lid 3 does for a joint item without a chosen
split. The literal ratio can lie outside [0, 1] when one partner's figure is negative; that is
kept. The Belastingdienst worksheet (toelichting C-biljet 2025, question 45) computes the share the
same way, own saldo over joint saldo: «Deel I door J en vermenigvuldig dit met H.» -/
@[artikel "Wet IB 2001" "3.123a lid 3, tweede volzin"]
def hillenVerhouding (biewEigen biewPartner : Euro) : ℚ :=
  if biewEigen + biewPartner = 0 then 1 / 2 else biewEigen / (biewEigen + biewPartner)

/-- The Hillen deduction of one partner, art. 3.123a lid 3.

«Indien de belastingplichtige een partner heeft, worden voor de toepassing van dit artikel de
voordelen van de belastingplichtige en zijn partner en de op deze voordelen drukkende aftrekbare
kosten samengevoegd.» The deduction on the pooled figures is then split by `hillenVerhouding`. -/
@[artikel "Wet IB 2001" "3.123a lid 3"]
def aftrekGeenOfGeringeEigenwoningschuldPartner (p : Parameters)
    (voordelenSamen kostenSamen biewEigen biewPartner : Euro) : Euro :=
  hillenVerhouding biewEigen biewPartner * aftrekGeenOfGeringeEigenwoningschuld p voordelenSamen kostenSamen

/-- What one owner's main home adds to inkomen uit werk en woning in a full year, with no letting
and with the costs paid equal to the costs allocated to the year.

Art. 3.1 lid 2: «Inkomen uit werk en woning is het gezamenlijke bedrag van: […] e. de belastbare
inkomsten uit eigen woning (afdeling 3.6); […] verminderd met: h. de aftrek wegens geen of geringe
eigenwoningschuld (afdeling 3.6a)». So this is `belastbareInkomstenEigenWoning` minus the Hillen
deduction. Model simplification: one person, one home, no partner; for the general case combine
`belastbareInkomsten`, `aftrekGeenOfGeringeEigenwoningschuld` (with allocated costs) and the
partner functions. -/
@[artikel "Wet IB 2001" "3.1 lid 2 onderdelen e en h"]
def saldoEigenWoning (p : Parameters) (woz kosten : Euro) : Euro :=
  belastbareInkomstenEigenWoning p woz kosten -
    aftrekGeenOfGeringeEigenwoningschuld p (eigenwoningforfait p woz) kosten

/-! ## Partners and the rate cap: art. 2.17 and 2.10 lid 3 -/

/-- The part of a joint income item attributed to one partner, art. 2.17 lid 2, 3 and 5 a.

Lid 5: «Indien de belastingplichtige gedurende het gehele kalenderjaar dezelfde partner heeft,
zijn gemeenschappelijke inkomensbestanddelen: a. belastbare inkomsten uit eigen woning; […]».
Lid 2: they count «in de onderlinge verhouding die zij daarvoor ieder jaar bij het doen van aangifte
kiezen»; lid 3: «voor de helft […] voorzover zij daarvoor geen onderlinge verhouding hebben
gekozen». Only the net belastbare inkomsten are split, not the forfait and the costs separately.
Model simplification: the chosen share is an input (`1/2` without a choice); whether a share outside
[0, 1] is allowed is not settled by the text. -/
@[artikel "Wet IB 2001" "2.17 lid 2, 3 en 5 onderdeel a"]
def toegerekendAanPartner (aandeel : ℚ) (gemeenschappelijk : Euro) : Euro :=
  aandeel * gemeenschappelijk

/-- The own-home item of the rate cap, art. 2.10 lid 3 onderdeel d.

«De grondslagverminderende posten, bedoeld in het tweede lid, zijn: […] d. de aftrekbare kosten met
betrekking tot een eigen woning, bedoeld in artikel 3.120;»

The item is the gross costs of art. 3.120 (including residual-debt interest, which art. 3.120a
lid 1 counts «Als aftrekbare kosten met betrekking tot een eigen woning als bedoeld in artikel
3.120»), not costs minus forfait, and not the Hillen deduction,
which lid 3 does not list. Model choice: floored at 0, which matters only if net negative interest
were passed in as a negative cost. For partners pass the attributed share of the costs. -/
@[artikel "Wet IB 2001" "2.10 lid 3 onderdeel d"]
def aftrekbareKostenVoorTariefsaanpassing (kosten : Euro) : Euro :=
  max 0 kosten

/-! ## Eigenwoningschuld and eigenwoningreserve: the arithmetic of art. 3.119a and 3.119aa -/

/-- The debts that can count as entered into in connection with the home, art. 3.119a lid 2
onderdelen a and b, with the reduction of lid 3.

Lid 2: «a. ter verwerving van de eigen woning, doch ten hoogste tot een gezamenlijk bedrag gelijk
aan de kosten ter verwerving van de woning; b. voor verbetering of onderhoud van de woning […],
doch ten hoogste tot een gezamenlijk bedrag gelijk aan de kosten van verbetering of onderhoud
[…]». Lid 3: «wordt de som van het bedrag van de kosten ter verwerving van de woning […] en het
bedrag van de kosten van verbetering, het onderhoud of de afkoop […] verminderd met de som van:
a. het positieve bedrag van de eigenwoningreserve […]; b. hetgeen ter zake van die verwerving, die
verbetering, dat onderhoud of die afkoop aan verhoogde vrijstelling van schenkbelasting is
genoten.»

Model simplifications: the reduced sum of costs caps the sum of both debts (lid 3 does not say how
the reduction is divided between a and b); the floor at 0 is a model choice (a "gezamenlijk
bedrag" of debts cannot be negative); one reserve figure is used, which is exact only when
acquisition and improvement happen at once or the reserve is 0. Left out: onderdeel c (debts for
the costs of obtaining these debts, see `schuldVoorKostenVanDeSchulden`), and the conditions of lid
1 b to d, lid 4 to 10 (lid 4 and 10 have their own definitions). -/
@[artikel "Wet IB 2001" "3.119a lid 2 onderdelen a en b, lid 3"]
def schuldInVerbandMetEigenWoning
    (schuldVerwerving kostenVerwerving schuldVerbetering kostenVerbetering
      eigenwoningreserve schenkingsvrijstelling : Euro) : Euro :=
  min (min schuldVerwerving kostenVerwerving + min schuldVerbetering kostenVerbetering)
    (verminderdTotNihil (kostenVerwerving + kostenVerbetering)
      (max 0 eigenwoningreserve + schenkingsvrijstelling))

/-- The eigenwoningschuld after the partner's reserve, art. 3.119a lid 4.

«[…] wordt […] de op grond van het eerste lid berekende eigenwoningschuld van de belastingplichtige
verlaagd, doch niet verder dan tot nihil, met de eigenwoningreserve, bedoeld in artikel 3.119aa,
van de partner […]»

Model choice: a negative partner reserve does not raise the debt (it is floored at 0; the lid
applies only when the partner «een vervreemdingssaldo eigen woning heeft behaald»). The conditions
(a joint earlier main home, the partner's disposal balance, the end of the reduction) are facts for
the caller. -/
@[artikel "Wet IB 2001" "3.119a lid 4"]
def eigenwoningschuldNaPartnerreserve (eigenwoningschuld partnerreserve : Euro) : Euro :=
  verminderdTotNihil eigenwoningschuld (max 0 partnerreserve)

/-- Vervreemdingssaldo eigen woning, art. 3.119aa lid 1, second sentence.

«Onder vervreemdingssaldo eigen woning wordt verstaan de waarde van de tegenprestatie bij de
vervreemding van een eigen woning, verminderd met de kosten ter zake van die vervreemding en
verminderd met de eigenwoningschuld voor de woning.»

It may be negative. Model simplification: `eigenwoningschuld` must already include the amounts the
third sentence adds (the lid 4 reduction and the lid 6 b exclusion of art. 3.119a), and be cut to
the repayment curve at the moment of sale (`eigenwoningschuldOpToetsmomentBTotD`). -/
@[artikel "Wet IB 2001" "3.119aa lid 1, tweede volzin"]
def vervreemdingssaldo (tegenprestatie kosten eigenwoningschuld : Euro) : Euro :=
  tegenprestatie - kosten - eigenwoningschuld

/-- The reserve after a disposal, art. 3.119aa lid 1, first sentence: «Bij de vervreemding van een
eigen woning wordt het vervreemdingssaldo eigen woning toegevoegd aan de eigenwoningreserve.» A
negative balance lowers the reserve. Model simplification: the reserve is one number; its layers
and their expiry after three years (lid 3) are in `reservelagenNaVerval`. -/
@[artikel "Wet IB 2001" "3.119aa lid 1, eerste volzin"]
def eigenwoningreserveNaVervreemding (eigenwoningreserve saldo : Euro) : Euro :=
  eigenwoningreserve + saldo

/-- The reserve after acquiring a new home, art. 3.119aa lid 2 onderdeel a.

«De eigenwoningreserve neemt af, doch niet verder dan tot nihil, met: a. een bedrag gelijk aan de
kosten ter verwerving van een eigen woning verminderd met het bedrag dat ingevolge artikel 3.119a,
eerste lid, als eigenwoningschuld voor die woning in aanmerking wordt genomen;»

A positive reserve falls by the decrease and stops at 0. A reserve of 0 or less stays as it is: the
reserve can be negative (a negative vervreemdingssaldo is added to it, which is why art. 3.119a
lid 3 a speaks of «het positieve bedrag van de eigenwoningreserve»; the Belastingdienst: «Een
negatieve overwaarde kan leiden tot een negatieve eigenwoningreserve.»), and a decrease that stops
at nil cannot raise it. Model note: the decrease is floored at 0 (the debt cannot exceed the costs
under 3.119a lid 2 a). Lid 2 b and c are `eigenwoningreserveNaPartnerverlaging` and
`eigenwoningreserveNaVerbetering`; the layers of lid 3 are `reservelagenNeemtAf` and
`reservelagenNaVerval`. -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel a"]
def eigenwoningreserveNaVerwerving (eigenwoningreserve kostenVerwerving eigenwoningschuld : Euro) :
    Euro :=
  min eigenwoningreserve
    (verminderdTotNihil eigenwoningreserve (voorZoverMeerDan kostenVerwerving eigenwoningschuld))

/-! ## The repayment test: art. 3.119c and 3.119e -/

/-- The maximum term in months, art. 3.119c lid 1 («n: de maximale looptijd van 360 maanden»); also
art. 3.119a lid 1 onderdeel b and lid 6 onderdeel e. Fixed in the law, not indexed. -/
@[artikel "Wet IB 2001" "3.119c lid 1 (n); 3.119a lid 1 onderdeel b en lid 6 onderdeel e"]
def maximaleLooptijd : ℕ := 360

/-- The maximum debt at the test moment, B_x of art. 3.119c lid 1.

«Aan de aflossingseis wordt voldaan indien een tot de eigenwoningschuld behorende schuld op het
toetsmoment niet meer bedraagt dan het bedrag dat per schuld volgt uit de formule:»

  B_x = B_0 × [1 − ((1 + i_m)^x − 1) / ((1 + i_m)^n − 1)]

«waarbij wordt verstaan onder: Bx: de maximale schuld op het toetsmoment; B0: het startbedrag van de
schuld; im: de maandelijkse rentevoet; x: het aantal verstreken gehele kalendermaanden van de
looptijd; n: de maximale looptijd van 360 maanden.»

The formula is an image in the official text (251526.png), transcribed by eye. For `i ≠ 0` the
definition is that formula.

Model choice for `i = 0`: the printed formula is 0/0 there and the law is silent (no official
statement found). This definition sets B_x = B_0 × (1 − x/n), the linear schedule. That is the limit
of the formula as i → 0, and it is also what an annuity at 0% is (n equal payments of B_0/n that are
pure repayment), so it fits the "ten minste annuïtair" of art. 3.119a lid 1 b. Neither Lean
rendering of the printed formula is used at 0, because Lean's `a / 0 = 0` makes them disagree: the
printed form gives B_0 (no repayment needed) and the equal-looking form
B_0 (q^n − q^x) / (q^n − 1) gives 0 (full repayment at once); see `maximaleEigenwoningschuld_eq`.

Inputs: `b0` the starting amount, `i` the monthly rate as a fraction (`maandelijkseRentevoet` turns
an annual rate into it), `n` the maximum term in months (360 for a new loan; the remaining term
after a rate change or refinancing, art. 3.119c lid 2 to 6, and 3.119e lid 2 and 3, which reuse
this formula with other B0, i, x and n), `x` the elapsed whole calendar months. Assumed: `n ≥ 1`,
`x ≤ n` (for x > n the bound is negative; the debt has by then left under art. 3.119a lid 6 e),
`i > −1`. Negative rates are allowed by the formula; the curve then lies below the linear schedule. -/
@[artikel "Wet IB 2001" "3.119c lid 1"]
def maximaleEigenwoningschuld (b0 i : ℚ) (n x : ℕ) : Euro :=
  if i = 0 then b0 * (1 - (x : ℚ) / n)
  else b0 * (1 - ((1 + i) ^ x - 1) / ((1 + i) ^ n - 1))

/-- The repayment test of art. 3.119c lid 1: the debt at the test moment is «niet meer […] dan»
B_x, so equality passes. The test limits the balance, not each payment: any schedule on or below the
curve passes. -/
@[artikel "Wet IB 2001" "3.119c lid 1"]
abbrev voldoetAanAflossingseis (schuld b0 i : ℚ) (n x : ℕ) : Prop :=
  schuld ≤ maximaleEigenwoningschuld b0 i n x

/-- The monthly rate from a nominal annual rate: `jaarrente / 12`.

Art. 3.119c lid 1 says only «im: de maandelijkse rentevoet» and does not say how an annual rate is
converted. Model choice: the nominal annual rate divided by 12. It reproduces the examples of the
decree of 24 January 2025 (BWBR0050717: 305.227 and 313.483 after 33 months, and the 2020 interest
11.929 and 23.940); the effective conversion (1 + r)^(1/12) − 1 does not, and is not rational. -/
@[modelkeuze "maandelijkse rentevoet = nominale jaarrente / 12; reproduceert het besluit van 24 januari 2025"]
def maandelijkseRentevoet (jaarrente : ℚ) : ℚ :=
  jaarrente / 12

/-- x of art. 3.119c lid 1: «het aantal verstreken gehele kalendermaanden van de looptijd».

Model reading (a literal reading consistent with every official example found): the first month
counted is the month the debt was entered into if that was on the 1st, otherwise the next month
(MvT 33 405 nr. 3: «Bij aangaan van de schuld op bijvoorbeeld 18 september gaat het
aflossingsschema en ook de fiscale aflossingseis dus lopen per 1 oktober van dat jaar»); the last
month counted is the month of the test moment if the test is on its last day (31 December, the test
moment of lid 7 onderdeel a), otherwise the month before. MvT: a debt of 1 February 2013 has «elf maanden» elapsed on
31 December 2013; decree BWBR0050717: 1 March 2020 to 30 November 2022 gives 33. Dates are given as
year and month numbers; whether the test day is the last day of its month is an input, so no
calendar is needed. -/
@[artikel "Wet IB 2001" "3.119c lid 1 (x)"]
def verstrekenGeheleKalendermaanden (jaarAangaan maandAangaan dagAangaan jaarToets maandToets : ℕ)
    (toetsOpLaatsteDagVanMaand : Bool) : ℕ :=
  let eersteMaand := 12 * jaarAangaan + maandAangaan + (if dagAangaan = 1 then 0 else 1)
  let laatsteMaand := 12 * jaarToets + maandToets
  (if toetsOpLaatsteDagVanMaand then laatsteMaand + 1 else laatsteMaand) - eersteMaand

/-- The eigenwoningschuld at a test moment other than 31 December (sale, rate change,
refinancing), art. 3.119e lid 5.

«Voor zover een tot de eigenwoningschuld behorende schuld van de belastingplichtige op een
toetsmoment als bedoeld in artikel 3.119c, zevende lid, onderdelen b tot en met d, meer bedraagt dan
het bedrag dat volgt uit artikel 3.119a, eerste lid, onderdeel c, behoort die schuld voor de
toepassing van artikel 3.119a op het moment direct voorafgaand aan het toetsmoment niet meer tot de
eigenwoningschuld.»

Only the excess leaves; no cliff. Left out: the exception in the second sentence (lid 3 applies and
the home is sold before the fourth year), and the 31 December rules of lid 1 to 4 (all or nothing,
after a grace year), which are `aflossingstoetsEindeJaar`. -/
@[artikel "Wet IB 2001" "3.119e lid 5"]
def eigenwoningschuldOpToetsmomentBTotD (schuld maximaleSchuld : Euro) : Euro :=
  min schuld maximaleSchuld

/-! ## Small facts about the repayment formula -/

/-- For a non-zero rate the definition equals the rewritten form B_0 (q^n − q^x) / (q^n − 1).
This is why the case i = 0 needs its own definition: the two forms agree everywhere else. -/
theorem maximaleEigenwoningschuld_eq (b0 i : ℚ) (n x : ℕ) (hi : i ≠ 0) (hq : (1 + i) ^ n ≠ 1) :
    maximaleEigenwoningschuld b0 i n x = b0 * ((1 + i) ^ n - (1 + i) ^ x) / ((1 + i) ^ n - 1) := by
  unfold maximaleEigenwoningschuld
  have : (1 + i) ^ n - 1 ≠ 0 := sub_ne_zero.mpr hq
  split_ifs with h
  · exact absurd h hi
  · field_simp
    ring

/-- At a zero rate the maximum debt falls in a straight line: B_x = B_0 (n − x) / n. -/
theorem maximaleEigenwoningschuld_nul_rente (b0 : ℚ) (n x : ℕ) (hn : n ≠ 0) :
    maximaleEigenwoningschuld b0 0 n x = b0 * (n - x) / n := by
  unfold maximaleEigenwoningschuld
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  split_ifs with h
  · field_simp
  · exact absurd rfl h

/-- At the start no repayment is required: B_0 is the starting amount, at any rate. -/
theorem maximaleEigenwoningschuld_start (b0 i : ℚ) (n : ℕ) :
    maximaleEigenwoningschuld b0 i n 0 = b0 := by
  unfold maximaleEigenwoningschuld
  split_ifs <;> simp

/-- At the end of the maximum term the debt must be fully repaid, for any rate ≥ 0. -/
theorem maximaleEigenwoningschuld_einde (b0 i : ℚ) (n : ℕ) (hi : 0 ≤ i) (hn : n ≠ 0) :
    maximaleEigenwoningschuld b0 i n n = 0 := by
  unfold maximaleEigenwoningschuld
  split_ifs with h
  · have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring
  · have hpos : 0 < i := lt_of_le_of_ne hi (Ne.symm h)
    have : 1 < (1 + i) ^ n := one_lt_pow₀ (by linarith) hn
    have : (1 + i) ^ n - 1 ≠ 0 := by linarith
    field_simp
    ring

/-! ## Debts in connection with the home: art. 3.119a lid 2 onderdeel c and lid 10 -/

/-- Debts taken on to pay the costs of obtaining the home debts, art. 3.119a lid 2 onderdeel c.

«Onder schulden die zijn aangegaan in verband met een eigen woning worden verstaan de schulden die
zijn aangegaan: […] c. ter betaling van de kosten ter verkrijging van de schulden, bedoeld in de
onderdelen a en b, waarbij afsluitprovisies in aanmerking worden genomen tot het maximum, bedoeld in
artikel 3.120, vijfde lid.»

The debt counts up to the costs it paid: the closing commission only up to the maximum of art. 3.120
lid 5 (`afsluitprovisieNietVooruitbetaald`: at most 1,5% of the debts entered into and at most
€ 3630), the other costs of obtaining the debts (advice, valuation, the notary's mortgage deed) in
full. Lid 3 does not reduce this amount: it reduces only the costs of onderdeel a and b. Model
readings: "aangegaan ter betaling van" is read as "up to the costs paid with it", the same cap that
onderdeel a and b write out; `aangeganeSchulden` is the amount of the debts under a and b on which
the 1,5% is taken (art. 3.120 lid 5 says «het bedrag van de aangegane schulden»). The result adds to
`schuldInVerbandMetEigenWoning`, so the caller must not also count these financing costs in the
`kostenVerwerving` or `kostenVerbetering` passed there. -/
@[artikel "Wet IB 2001" "3.119a lid 2 onderdeel c"]
def schuldVoorKostenVanDeSchulden (p : Parameters)
    (schuld afsluitprovisie overigeKosten aangeganeSchulden : Euro) : Euro :=
  min schuld (afsluitprovisieNietVooruitbetaald p afsluitprovisie aangeganeSchulden + overigeKosten)

/-- What the taxpayer and the partner together could have as eigenwoningschuld for the home they
bought jointly, the first amount compared in art. 3.119a lid 10.

Lid 10: «[…] voor zover hetgeen bij de belastingplichtige en zijn partner met inachtneming van de
vermindering, bedoeld in het derde lid, aanhef en onderdeel a, en de verlaging, bedoeld in het
vierde lid, tot de eigenwoningschuld zou kunnen behoren […]».

The couple's debts and costs are pooled and their positive reserves added (lid 3 a, «het positieve
bedrag van de eigenwoningreserve», for each of them); then `schuldInVerbandMetEigenWoning` applies
and the lowering of lid 4 is subtracted, not below nil. All amounts are the couple's totals. Model
reading: the law does not spell out this pooled computation; this is the natural one and it matches
the Belastingdienst example (Fiscale informatie 2026, chapter 12: costs 250.000, partner's reserve
50.000, joint debt 200.000, so 200.000). Model simplification: when lid 4 applies, its lowering is
already the other partner's reserve, so the caller must not count that reserve twice. -/
@[artikel "Wet IB 2001" "3.119a lid 10, met lid 2, 3 onderdeel a en 4"]
def kanSamenTotEigenwoningschuldBehoren
    (schuldVerwerving kostenVerwerving schuldVerbetering kostenVerbetering
      reserveEigen reservePartner schenkingsvrijstelling verlagingLid4 : Euro) : Euro :=
  verminderdTotNihil
    (schuldInVerbandMetEigenWoning schuldVerwerving kostenVerwerving schuldVerbetering
      kostenVerbetering (max 0 reserveEigen + max 0 reservePartner) schenkingsvrijstelling)
    verlagingLid4

/-- The eigenwoningschuld of one partner after art. 3.119a lid 10 (a debt entered into jointly).

«Indien een schuld van de belastingplichtige uitsluitend niet tot de eigenwoningschuld behoort
vanwege een vermindering als bedoeld in het derde lid, aanhef en onderdeel a, en de
belastingplichtige deze schuld samen met zijn partner is aangegaan wordt deze schuld mede als
eigenwoningschuld aangemerkt voor zover hetgeen bij de belastingplichtige en zijn partner met
inachtneming van de vermindering, bedoeld in het derde lid, aanhef en onderdeel a, en de verlaging,
bedoeld in het vierde lid, tot de eigenwoningschuld zou kunnen behoren hoger is dan hetgeen bij de
belastingplichtige en zijn partner vóór toepassing van dit lid tot de eigenwoningschuld behoort.»

`eigenwoningschuld` is this partner's eigenwoningschuld before lid 10; `buitenDoorReserve` is the
part of his share of the joint debt that falls outside only because of his own reserve (lid 3 a);
`kanSamenBehoren` is `kanSamenTotEigenwoningschuldBehoren`; `behoortSamen` is the couple's
eigenwoningschuld before lid 10. The part re-qualifies up to the couple's unused room. Law
ambiguity: when both partners have such a part, the text lets each of them use the whole unused
room; it does not say how to share it. The caller must not apply this to both beyond the room. -/
@[artikel "Wet IB 2001" "3.119a lid 10"]
def eigenwoningschuldMetGezamenlijkeSchuld
    (eigenwoningschuld buitenDoorReserve kanSamenBehoren behoortSamen : Euro) : Euro :=
  eigenwoningschuld + min (max 0 buitenDoorReserve) (voorZoverMeerDan kanSamenBehoren behoortSamen)

/-! ## The eigenwoningreserve: art. 3.119aa lid 2 to 6 -/

/-- The common rule of the decreases of the eigenwoningreserve, art. 3.119aa lid 2, aanhef:
«De eigenwoningreserve neemt af, doch niet verder dan tot nihil, met:».

A positive reserve falls by `afname` and stops at 0; a reserve of 0 or less stays as it is (a
decrease that stops at nil cannot raise a negative reserve); a negative `afname` changes nothing.
`eigenwoningreserveNaVerwerving` (onderdeel a) is this rule applied to the costs minus the debt
(`eigenwoningreserveNaVerwerving_eq_neemtAf` in `NlTax.Theorems.Eigenwoningschuld`). -/
@[artikel "Wet IB 2001" "3.119aa lid 2, aanhef"]
def eigenwoningreserveNeemtAf (eigenwoningreserve afname : Euro) : Euro :=
  min eigenwoningreserve (verminderdTotNihil eigenwoningreserve afname)

/-- The reserve after the partner's eigenwoningschuld was lowered by it, art. 3.119aa lid 2
onderdeel b, first part.

«b. een bedrag gelijk aan het bedrag waarmee de eigenwoningschuld van de partner op grond van
artikel 3.119a, vierde lid, is verlaagd, met dien verstande dat dit bedrag weer aan de
eigenwoningreserve wordt toegevoegd ingeval artikel 3.119a, vierde lid, niet meer van toepassing is
op de eigenwoningschuld van de partner;»

`eigenwoningschuldPartner` is the partner's eigenwoningschuld before the lowering of art. 3.119a
lid 4; the lowering is computed with `eigenwoningschuldNaPartnerreserve` from this reserve, so the
two articles use one figure. The add-back is `eigenwoningreserveNaEindePartnerverlaging`. -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel b"]
def eigenwoningreserveNaPartnerverlaging (eigenwoningreserve eigenwoningschuldPartner : Euro) :
    Euro :=
  eigenwoningreserveNeemtAf eigenwoningreserve
    (eigenwoningschuldPartner -
      eigenwoningschuldNaPartnerreserve eigenwoningschuldPartner eigenwoningreserve)

/-- The add-back of art. 3.119aa lid 2 onderdeel b, second part: «met dien verstande dat dit bedrag
weer aan de eigenwoningreserve wordt toegevoegd ingeval artikel 3.119a, vierde lid, niet meer van
toepassing is op de eigenwoningschuld van de partner». `verlaging` is the amount by which the
partner's debt was lowered. Model note: whether the added-back amount keeps the date of its
original layer for the three-year expiry of lid 3 is not said; the caller decides. -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel b"]
def eigenwoningreserveNaEindePartnerverlaging (eigenwoningreserve verlaging : Euro) : Euro :=
  eigenwoningreserve + verlaging

/-- The reserve after improvement or maintenance of the year, art. 3.119aa lid 2 onderdeel c.

«c. een bedrag gelijk aan de in een kalenderjaar gemaakte kosten voor verbetering of onderhoud van
de woning of ter afkoop van de rechten van erfpacht, opstal of beklemming met betrekking tot de
woning.»

The whole costs count, also when part of them was borrowed: art. 3.119a lid 3 has already reduced
the qualifying improvement debt by the reserve just before the improvement. -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel c"]
def eigenwoningreserveNaVerbetering (eigenwoningreserve kostenVerbetering : Euro) : Euro :=
  eigenwoningreserveNeemtAf eigenwoningreserve kostenVerbetering

/-- The share of a disposal balance that each owner adds to his reserve, art. 3.119aa lid 5.

«De eigenwoningreserve die ontstaat door de vervreemding van een eigen woning waartoe meer dan een
belastingplichtige gerechtigd is, wordt aan elk van hen toegerekend naar de mate waarin zij
gerechtigd zijn tot het vervreemdingssaldo eigen woning.»

`aandeel` (between 0 and 1) is the owner's entitlement to the vervreemdingssaldo, an input. -/
@[artikel "Wet IB 2001" "3.119aa lid 5"]
def eigenwoningreserveGerechtigde (aandeel : ℚ) (vervreemdingssaldo : Euro) : Euro :=
  aandeel * vervreemdingssaldo

/-- Each partner's reserve after community of property arises, art. 3.119aa lid 6.

«De eigenwoningreserve die is ontstaan voordat boedelmenging heeft plaatsgevonden door: a.
voltrekking van een huwelijk in algehele gemeenschap van goederen; of b. wijziging van huwelijkse
voorwaarden waardoor een gemeenschap als bedoeld in onderdeel a ontstaat; wordt bij die
boedelmenging bij helfte toegerekend aan elk van de partners.»

Each partner's reserve is split in halves, so each ends with half of the sum. -/
@[artikel "Wet IB 2001" "3.119aa lid 6"]
def eigenwoningreserveNaBoedelmenging (reserveEigen reservePartner : Euro) : Euro :=
  reserveEigen / 2 + reservePartner / 2

/-! ### Reserve layers and their expiry: art. 3.119aa lid 1 and 3 -/

/-- A calendar date. Only the order of dates matters here, and the date three years later. -/
@[modelkeuze "kalenderdatum als jaar, maand en dag; alleen de volgorde en 'drie jaar later' tellen"]
structure Kalenderdatum where
  /-- The year. -/
  jaar : ℕ
  /-- The month, 1 to 12. -/
  maand : ℕ
  /-- The day of the month, 1 to 31. -/
  dag : ℕ

attribute [modelkeuze "kalenderdatum: jaar"] Kalenderdatum.jaar
attribute [modelkeuze "kalenderdatum: maand"] Kalenderdatum.maand
attribute [modelkeuze "kalenderdatum: dag"] Kalenderdatum.dag

/-- A number that orders valid dates as the calendar does: 10000 × year + 100 × month + day. Adding
30000 gives the same day and month three years later. -/
@[modelkeuze "volgnummer jjjjmmdd dat kalendervolgorde geeft"]
def Kalenderdatum.volgnummer (d : Kalenderdatum) : ℕ := 10000 * d.jaar + 100 * d.maand + d.dag

/-- One addition to the eigenwoningreserve: a vervreemdingssaldo eigen woning and the date it was
added (art. 3.119aa lid 1: «Bij de vervreemding van een eigen woning wordt het vervreemdingssaldo
eigen woning toegevoegd aan de eigenwoningreserve.»). The reserve is the list of its layers. -/
@[artikel "Wet IB 2001" "3.119aa lid 1 en 3"]
structure Reservelaag where
  /-- The date the vervreemdingssaldo was added: the date of disposal. -/
  toegevoegdOp : Kalenderdatum
  /-- What is left of that saldo in the reserve; may be negative (a negative saldo). -/
  bedrag : Euro

attribute [artikel "Wet IB 2001" "3.119aa lid 3"] Reservelaag.toegevoegdOp
attribute [artikel "Wet IB 2001" "3.119aa lid 1"] Reservelaag.bedrag

/-- The eigenwoningreserve held as layers: their sum. -/
@[modelkeuze "de eigenwoningreserve is de som van haar lagen"]
def reservelagenTotaal (lagen : List Reservelaag) : Euro :=
  (lagen.map Reservelaag.bedrag).sum

/-- Adding a disposal balance as a new layer, art. 3.119aa lid 1, first sentence: «Bij de
vervreemding van een eigen woning wordt het vervreemdingssaldo eigen woning toegevoegd aan de
eigenwoningreserve.» -/
@[artikel "Wet IB 2001" "3.119aa lid 1, eerste volzin"]
def reservelagenNaVervreemding (lagen : List Reservelaag) (datum : Kalenderdatum)
    (vervreemdingssaldo : Euro) : List Reservelaag :=
  lagen ++ [⟨datum, vervreemdingssaldo⟩]

/-- The expiry of reserve layers, art. 3.119aa lid 3.

«De eigenwoningreserve vervalt voor zover die is toe te rekenen aan een vervreemdingssaldo eigen
woning dat drie jaar geleden is toegevoegd.»

On `peildatum` every layer added on or before the same day and month three years earlier has lapsed.
Model readings: the layer lapses on the third anniversary itself («drie jaar geleden»; a 29 February
layer lapses on 1 March); a negative layer lapses too (the text speaks of the reserve "toe te
rekenen aan" any saldo). The Belastingdienst example (Fiscale informatie 2026, chapter 12: 20.000,
two years later 10.000, one year after that 10.000 left) follows. Which layer a decrease of lid 2
uses first is not in the law; see `reservelagenNeemtAf`.

Consequence of keeping a negative saldo as its own layer (open point): when an older negative layer
lapses, the reserve goes up (layers −20.000 and then +50.000 give 30.000, and 50.000 once the
negative layer is three years old). The Belastingdienst describes a negative saldo as lowering the
reserve («Ook deze negatieve overwaarde telt mee voor uw eigenwoningreserve, waardoor uw
eigenwoningreserve dus afneemt»); if it lowers the existing positive layers instead, nothing comes
back. The law does not say. `peildatum` must not lie before the date of any layer passed in: a
layer added later is not filtered out. -/
@[artikel "Wet IB 2001" "3.119aa lid 3"]
def reservelagenNaVerval (peildatum : Kalenderdatum) (lagen : List Reservelaag) :
    List Reservelaag :=
  lagen.filter (fun l => decide (peildatum.volgnummer < l.toegevoegdOp.volgnummer + 30000))

/-- Lowering layers in list order (oldest first), each positive layer as far as it reaches. A helper
of `reservelagenNeemtAf`. -/
@[modelkeuze "afboeken van lagen in lijstvolgorde: elke positieve laag zo ver als zij reikt"]
def reservelagenAfboeken : List Reservelaag → Euro → List Reservelaag
  | [], _ => []
  | l :: rest, afname =>
    let deel := min (max 0 afname) (max 0 l.bedrag)
    ⟨l.toegevoegdOp, l.bedrag - deel⟩ :: reservelagenAfboeken rest (afname - deel)

/-- A decrease of art. 3.119aa lid 2 applied to the reserve held as layers.

Lid 2, aanhef: «De eigenwoningreserve neemt af, doch niet verder dan tot nihil, met:». The total
falls exactly as `eigenwoningreserveNeemtAf` says (`reservelagenNeemtAf_totaal`): by the decrease,
but not below nil, and not at all when the reserve is 0 or less.

Model choice where the law is silent: the decrease is taken from the positive layers oldest first
(the order of the list). The law does not say which layer a decrease uses (open question 7 in the
research notes; not in the bijleenregeling decree either). The choice matters only for the later
expiry of lid 3: taking the newest layer first would leave older layers that lapse sooner. -/
@[artikel "Wet IB 2001" "3.119aa lid 2, aanhef, met lid 3"]
def reservelagenNeemtAf (lagen : List Reservelaag) (afname : Euro) : List Reservelaag :=
  reservelagenAfboeken lagen (min (max 0 afname) (max 0 (reservelagenTotaal lagen)))

/-! ## Co-owners and allocated costs: art. 3.121 and 3.123a lid 4 -/

/-- The deductible costs of one co-owner who is not the partner of the other owners, art. 3.121.

«De aftrekbare kosten met betrekking tot een woning die voor twee of meer belastingplichtigen die
geen partner van elkaar zijn samen een eigen woning is, worden voor elk van hen bepaald door hun
aandeel in de schulden die zij zijn aangegaan ter verwerving van de woning en door de periodieke
betalingen voor zover die op hen drukken.»

`renteEnKosten` are the interest and loan costs of art. 3.120 lid 1 a and b on the owners' home
debts together, improvement debts included; each owner gets the part in proportion to his share of
the acquisition debts (the text names only the debts «ter verwerving van de woning»)
(`aandeelSchulden / totaleSchulden`). `periodiekeBetalingen` are the ground-rent payments of 3.120
lid 1 c that this owner bears. With `totaleSchulden = 0` the first term is 0. Model simplification:
the share of a debt the owners entered into jointly is the share each bears internally, an input. -/
@[artikel "Wet IB 2001" "3.121"]
def aftrekbareKostenMedeEigenaar
    (renteEnKosten aandeelSchulden totaleSchulden periodiekeBetalingen : Euro) : Euro :=
  renteEnKosten * (aandeelSchulden / totaleSchulden) + periodiekeBetalingen

/-- One payment of deductible costs, with the period it relates to, for the allocation of art.
3.123a lid 4. Periods are counted in whole units of the caller's choice (days or months). -/
@[artikel "Wet IB 2001" "3.123a lid 4"]
structure Kostenpost where
  /-- The amount paid. -/
  bedrag : Euro
  /-- Whether it was paid in the calendar year concerned (used only for closing commission within
  the maximum, which is not allocated). -/
  betaaldInJaar : Bool
  /-- The units of the period it relates to that fall in the calendar year concerned. -/
  tijdvakInJaar : ℕ
  /-- All units of the period it relates to. -/
  tijdvakTotaal : ℕ
  /-- Whether it is closing commission not above the maximum of art. 3.120 lid 5. -/
  afsluitprovisieBinnenMaximum : Bool

attribute [artikel "Wet IB 2001" "3.123a lid 4"] Kostenpost.bedrag Kostenpost.betaaldInJaar
  Kostenpost.tijdvakInJaar Kostenpost.tijdvakTotaal
attribute [artikel "Wet IB 2001" "3.123a lid 4, tweede volzin"]
  Kostenpost.afsluitprovisieBinnenMaximum

/-- The part of one payment allocated to the calendar year, art. 3.123a lid 4.

«Voor de toepassing van de vorige leden worden de in een kalenderjaar op de voordelen uit eigen
woning drukkende aftrekbare kosten naar evenredigheid toegerekend aan de tijdvakken waarop deze
kosten betrekking hebben. De eerste volzin is niet van toepassing op afsluitprovisies die niet meer
belopen dan het maximum, bedoeld in artikel 3.120, vijfde lid.»

In proportion to time: `bedrag × tijdvakInJaar / tijdvakTotaal`, whatever year it was paid in.
Closing commission within the maximum is not allocated: it counts in the year it was paid. Model
readings: time units are the caller's (the law says only «naar evenredigheid»); a commission above
the maximum is passed as two payments, the part up to the maximum
(`afsluitprovisieNietVooruitbetaald`) flagged and the rest allocated (the text «afsluitprovisies die
niet meer belopen dan» could also be read as excluding a commission above the maximum
altogether). -/
@[artikel "Wet IB 2001" "3.123a lid 4"]
def kostenToegerekendAanJaar (k : Kostenpost) : Euro :=
  if k.afsluitprovisieBinnenMaximum then (if k.betaaldInJaar then k.bedrag else 0)
  else k.bedrag * k.tijdvakInJaar / k.tijdvakTotaal

/-- The costs allocated to the calendar year, art. 3.123a lid 4: the sum over the payments. This is
the `kosten` argument of `aftrekGeenOfGeringeEigenwoningschuld`, which can differ from the costs
paid in the year that art. 3.110 uses. -/
@[artikel "Wet IB 2001" "3.123a lid 4"]
def toegerekendeKosten (posten : List Kostenpost) : Euro :=
  (posten.map kostenToegerekendAanJaar).sum

/-! ## Repayment schedules over time: art. 3.119c lid 2 to 6 and 3.119d -/

/-- The figures of the formula of art. 3.119c lid 1 that a debt (or a part of it) is tested
against: B0, i_m and n. The elapsed months x are counted from the start of this schedule. A rate
change, a refinancing, a new schedule after payment problems or the reuse of an aflossingsstand
each start a new `Aflossingsschema`. -/
@[artikel "Wet IB 2001" "3.119c lid 1 (B0, im, n)"]
structure Aflossingsschema where
  /-- «B0: het startbedrag van de schuld». -/
  startbedrag : Euro
  /-- «im: de maandelijkse rentevoet». -/
  rentevoet : ℚ
  /-- n: the maximum term in months from the start of this schedule (360 for a new debt, the
  remaining months after a rate change or refinancing). -/
  looptijd : ℕ
  deriving DecidableEq

attribute [artikel "Wet IB 2001" "3.119c lid 1 (B0)"] Aflossingsschema.startbedrag
attribute [artikel "Wet IB 2001" "3.119c lid 1 (im)"] Aflossingsschema.rentevoet
attribute [artikel "Wet IB 2001" "3.119c lid 1 (n)"] Aflossingsschema.looptijd
attribute [modelkeuze "afgeleide gelijkheidstoets, nodig voor de rekentests"]
  instDecidableEqAflossingsschema instDecidableEqAflossingsschema.decEq

/-- B_x of a schedule after `x` elapsed whole calendar months, art. 3.119c lid 1
(`maximaleEigenwoningschuld`). -/
@[artikel "Wet IB 2001" "3.119c lid 1"]
def Aflossingsschema.maximaleSchuld (s : Aflossingsschema) (x : ℕ) : Euro :=
  maximaleEigenwoningschuld s.startbedrag s.rentevoet s.looptijd x

/-- The schedule after a change of the monthly rate, art. 3.119c lid 2, with the test at that
moment (lid 7 onderdeel c) and the cut of art. 3.119e lid 5.

Lid 2: «Na een wijziging van de maandelijkse rentevoet wordt de formule in het eerste lid als volgt
toegepast: a. onder B0 wordt verstaan: de omvang van de schuld op het moment direct voorafgaand aan
de wijziging van de maandelijkse rentevoet; b. onder im wordt verstaan: de nieuwe maandelijkse
rentevoet; c. onder x wordt verstaan: het aantal verstreken gehele kalendermaanden van de looptijd
vanaf het moment direct voorafgaand aan de wijziging van de maandelijkse rentevoet, en d. onder n
wordt verstaan: de nog resterende maximale looptijd van de oorspronkelijke looptijd van de schuld in
gehele kalendermaanden op het moment direct voorafgaand aan de wijziging van de maandelijkse
rentevoet.»

`x` is the number of whole months of `s` elapsed just before the change, `schuld` the debt then.
B0 is the part of that debt that is still eigenwoningschuld: by art. 3.119e lid 5 any excess above
`s.maximaleSchuld x` left the eigenwoningschuld just before this test moment. n is `s.looptijd − x`.
Model simplification: a change in the middle of a month is counted in whole months as for x. -/
@[artikel "Wet IB 2001" "3.119c lid 2, met lid 7 onderdeel c en 3.119e lid 5"]
def aflossingsschemaNaRentewijziging (s : Aflossingsschema) (x : ℕ) (schuld : Euro)
    (nieuweRentevoet : ℚ) : Aflossingsschema :=
  ⟨eigenwoningschuldOpToetsmomentBTotD schuld (s.maximaleSchuld x), nieuweRentevoet, s.looptijd - x⟩

/-- The new schedule agreed after payment problems, art. 3.119e lid 2 onderdeel a (B0 = the debt on
31 December of the year after the arrears arose, x from then, n the remaining months of the
original term then) and lid 3 (B0 = the debt just before the new schedule is agreed, x and n from
that moment).

Lid 2 a: «B0: de hoogte van de schuld ter zake waarvan sprake is van onvoldoende
betalingscapaciteit, op 31 december van het kalenderjaar volgend op het kalenderjaar waarin de
aflossingsachterstand is ontstaan; im: de nieuwe maandelijkse rentevoet; x: het aantal verstreken
gehele kalendermaanden van de looptijd vanaf 31 december van het kalenderjaar volgend op het
kalenderjaar waarin de aflossingsachterstand is ontstaan, en n: de nog resterende maximale looptijd
van de oorspronkelijke looptijd van de schuld in gehele kalendermaanden op 31 december […]».

Unlike a rate change, B0 is the whole debt, above the old curve: the arrears are spread over the
remaining term. `x` is the months of `s` elapsed at that moment. -/
@[artikel "Wet IB 2001" "3.119e lid 2 onderdeel a en lid 3"]
def aflossingsschemaNaBetalingsproblemen (s : Aflossingsschema) (x : ℕ) (schuld : Euro)
    (nieuweRentevoet : ℚ) : Aflossingsschema :=
  ⟨schuld, nieuweRentevoet, s.looptijd - x⟩

/-- A debt or a part of one, as it stands at a test moment: the amount that counts and the
remaining maximum term in whole months. Used for the debts that last existed (art. 3.119c lid 3 and
5) and for the parts of an aflossingsstand (art. 3.119d). -/
@[modelkeuze "een schuld of schulddeel: het bedrag dat telt en de resterende maximale looptijd"]
structure Schulddeel where
  /-- The amount. -/
  bedrag : Euro
  /-- The remaining maximum term in whole months. -/
  resterendeLooptijd : ℕ
  deriving DecidableEq

attribute [modelkeuze "schulddeel: bedrag"] Schulddeel.bedrag
attribute [modelkeuze "schulddeel: resterende maximale looptijd"] Schulddeel.resterendeLooptijd
attribute [modelkeuze "afgeleide gelijkheidstoets, nodig voor de rekentests"]
  instDecidableEqSchulddeel instDecidableEqSchulddeel.decEq

/-- A debt on schedule `s` at a test moment after `x` elapsed months (sale, art. 3.119c lid 7 b;
the last moment before refinancing, lid 7 d): the amount that is still eigenwoningschuld (art.
3.119e lid 5 cuts the excess above the curve) and the remaining months `s.looptijd − x`.

Art. 3.119c lid 3 a and d: «onder B0 wordt verstaan: de laatste omvang van de voorgaande schuld
[…]» and «onder n wordt verstaan: de nog resterende maximale looptijd van de oorspronkelijke
maximale looptijd van 360 maanden van de voorgaande schuld in maanden op het laatste moment dat deze
schuld bestond»; art. 3.119d lid 1: «het bedrag en de stand van de resterende looptijd in maanden».
Model note: the second sentence of art. 3.119e lid 5 (no cut when lid 3 applies and the home is
sold before the end of the fourth year after the arrears arose) is left out. -/
@[artikel "Wet IB 2001" "3.119c lid 3 a en d, lid 7 b en d; 3.119d lid 1; 3.119e lid 5"]
def schulddeelOpToetsmoment (s : Aflossingsschema) (x : ℕ) (schuld : Euro) : Schulddeel :=
  ⟨eigenwoningschuldOpToetsmomentBTotD schuld (s.maximaleSchuld x), s.looptijd - x⟩

/-- The aflossingsstand of art. 3.119d lid 1: «het bedrag en de stand van de resterende looptijd in
maanden (de aflossingsstand)». Held as a list of parts, because the debts behind it can have
different remaining terms. The remaining term of a part does not run on while it is kept. -/
@[artikel "Wet IB 2001" "3.119d lid 1"]
abbrev Aflossingsstand := List Schulddeel

/-- The total amount of a list of debt parts. -/
@[modelkeuze "som van de bedragen van schulddelen"]
def schulddelenTotaal (delen : List Schulddeel) : Euro :=
  (delen.map Schulddeel.bedrag).sum

/-- The order of art. 3.119c lid 5: «wordt voor de toepassing van het derde lid van die meerdere
schulden die laatstelijk hebben bestaan eerst de schuld met de kortste resterende maximale looptijd
in aanmerking genomen.» A stable sort on the remaining term, shortest first. -/
@[artikel "Wet IB 2001" "3.119c lid 5"]
def kortsteLooptijdEerst (delen : List Schulddeel) : List Schulddeel :=
  delen.insertionSort (fun a b => a.resterendeLooptijd ≤ b.resterendeLooptijd)

/-- Matching an amount against debt parts in list order: each part takes as much as it can.
Returns the parts used (amount taken, same remaining term) and the parts left (the rest of each
part). A helper of `nieuweEigenwoningschuld`. -/
@[modelkeuze "toerekening van een bedrag aan schulddelen in lijstvolgorde"]
def schuldToerekenen : List Schulddeel → Euro → List Schulddeel × List Schulddeel
  | [], _ => ([], [])
  | d :: ds, bedrag =>
    let deel := min (max 0 bedrag) d.bedrag
    let rest := schuldToerekenen ds (bedrag - deel)
    (⟨deel, d.resterendeLooptijd⟩ :: rest.1, ⟨d.bedrag - deel, d.resterendeLooptijd⟩ :: rest.2)

/-- The schedules of a new eigenwoningschuld, and the aflossingsstand left afterwards (art. 3.119c
lid 3, 5 and 6, art. 3.119d lid 1 to 3).

Art. 3.119c lid 3: «Voor zover een of meerdere schulden die behoorden tot de eigenwoningschuld
laatstelijk hebben bestaan en voor een bedrag overeenstemmend met of lager dan de laatste omvang van
die schuld, onderscheidenlijk schulden, een of meer nieuwe schulden als bedoeld in artikel 3.119a,
eerste lid, worden aangegaan, wordt de formule in het eerste lid per schuld als volgt toegepast: a.
onder B0 wordt verstaan: de laatste omvang van de voorgaande schuld, dan wel indien het bedrag van
de nieuwe schuld lager is, dit lagere bedrag; b. onder im wordt verstaan: de maandelijkse rentevoet
op het moment van aangaan van de nieuwe schuld; c. […] d. onder n wordt verstaan: de nog resterende
maximale looptijd […] van de voorgaande schuld […]». Lid 5: the shortest remaining term first
(`kortsteLooptijdEerst`). Art. 3.119d lid 2: «Indien de belastingplichtige de eigenwoningschuld op
enig moment verhoogt of indien na een periode zonder eigenwoningschuld opnieuw een eigenwoningschuld
ontstaat, en er op dat moment een aflossingsstand bestaat, wordt de formule […] voor de verhoging
[…] als volgt toegepast: a. onder B0 wordt verstaan: het bedrag van de aflossingsstand, dan wel
indien het bedrag van de nieuwe schuld lager is, dit lagere bedrag, en b. onder n wordt verstaan: de
resterende looptijd in maanden van de aflossingsstand.» Art. 3.119c lid 6: «Voor zover de nieuwe
eigenwoningschuld, verminderd met de eigenwoningschuld waarop de aflossingsstand […] is toegepast,
de laatste omvang van de voorgaande eigenwoningschuld […] overtreft, geldt […] de formule van het
eerste lid, waarbij onder n wordt verstaan: de maximale looptijd van 360 maanden.» Art. 3.119d lid 1
(on a disposal the excess of the old eigenwoningschuld over the new keeps its amount and remaining
term) and lid 3 («Indien er sprake is van een gedeeltelijke toepassing van het bedrag van de
aflossingsstand, blijft de aflossingsstand behouden voor het resterende bedrag»).

So the new debt `schuld` (at the monthly rate `rentevoet`) is matched first against the debts that
last existed (`voorgaand`, shortest remaining term first, each part keeping its remaining term),
then against the aflossingsstand (each part keeping its remaining term), and the rest gets a fresh
360-month schedule. The new aflossingsstand is what is left of the old one plus, on a disposal
(`vervreemding`), what is left of the old debts. Schedules and parts of amount 0 are dropped (a
fully used stand lapses, 3.119d lid 3).

Inputs: `schuld` is the new eigenwoningschuld, the part of the new debt that qualifies under art.
3.119a lid 2 to 4; `voorgaand` are the eigenwoningschuld parts that existed until the new debt was
entered into, each as `schulddeelOpToetsmoment` gives it; after a period without eigenwoningschuld
it is empty and the aflossingsstand carries the old debts. Model simplifications: one new debt at
one rate (lid 3 works "per schuld"); amounts ≥ 0; the parts of the aflossingsstand are used shortest
remaining term first, by analogy with lid 5 (art. 3.119d is silent; art. 3.119a lid 7 applies lid 5
by analogy in a similar case); which old debts form "dat meerdere" of art. 3.119d lid 1 follows lid 5 (the new
debt takes the shortest terms, the stand keeps the rest); art. 3.119c lid 4 (debts from before
2013), art. 3.119d lid 4 (joint debt with the partner) and art. 3.119f (two homes) are left out. -/
@[artikel "Wet IB 2001" "3.119c lid 3, 5 en 6; 3.119d lid 1 tot en met 3"]
def nieuweEigenwoningschuld (voorgaand : List Schulddeel) (stand : Aflossingsstand)
    (vervreemding : Bool) (schuld : Euro) (rentevoet : ℚ) :
    List Aflossingsschema × Aflossingsstand :=
  let uitVoorgaand := schuldToerekenen (kortsteLooptijdEerst voorgaand) schuld
  let verhoging := schuld - schulddelenTotaal uitVoorgaand.1
  let uitStand := schuldToerekenen (kortsteLooptijdEerst stand) verhoging
  let nieuw := verhoging - schulddelenTotaal uitStand.1
  (((uitVoorgaand.1 ++ uitStand.1).map
        (fun d => (⟨d.bedrag, rentevoet, d.resterendeLooptijd⟩ : Aflossingsschema)) ++
      [(⟨nieuw, rentevoet, maximaleLooptijd⟩ : Aflossingsschema)]).filter
        (fun s => s.startbedrag ≠ 0),
    (uitStand.2 ++ (if vervreemding then uitVoorgaand.2 else [])).filter (fun d => d.bedrag ≠ 0))

/-! ## The yearly test on 31 December: art. 3.119e lid 1 to 4 -/

/-- Where a debt stands in the arrears rules of art. 3.119e at the start of a calendar year. -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 4"]
inductive Aflossingsstatus where
  /-- No arrears outstanding: on or below the curve on the last 31 December, or a new schedule was
  agreed. -/
  | opSchema
  /-- Arrears arose on 31 December of last year (year Y): this is the grace year Y+1 of lid 1. -/
  | inhaaljaar
  /-- Still above the curve on 31 December Y+1 by an unintended error (lid 2 b): this is year Y+2,
  at whose end the debt must be back on the curve. -/
  | herstelFout
  /-- Postponement of payment with the lender's consent (lid 3): this is year Y+`jaar` (2, 3 or 4);
  a new schedule must be agreed by 31 December Y+4. -/
  | betalingsuitstel (jaar : ℕ)
  /-- The debt has left the eigenwoningschuld (lid 4, or lid 1 second sentence). -/
  | geenEigenwoningschuld

/-- What is known about one debt on 31 December of a year: the debt, the curve amount for that
moment (art. 3.119a lid 1 c, from the schedule in force), and the facts the excuses of art. 3.119e
turn on, as Bool inputs (default `false`). -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 3"]
structure Eindejaarstoets where
  /-- The debt on 31 December. -/
  schuld : Euro
  /-- The maximum debt for that moment under art. 3.119c (the schedule in force). -/
  maximaleSchuld : Euro
  /-- Lid 1, second sentence: the arrears occur «vaker dan incidenteel». -/
  vakerDanIncidenteel : Bool := false
  /-- Lid 2 a: insufficient ability to pay made plausible, and a new schedule agreed per 1 January
  of the second year after the arrears arose. -/
  betalingscapaciteitNieuwSchema : Bool := false
  /-- Lid 2 b: the arrears in the year after they first arose made plausible as an unintended error
  in the payment or calculation. -/
  onbedoeldeFout : Bool := false
  /-- Lid 3, first sentence: payment problems so serious that a lid 2 a schedule cannot be met
  either, made plausible, and the lender consents to postponement. -/
  betalingsuitstel : Bool := false
  /-- Lid 3, second sentence: in a postponement year, a new schedule is agreed by 31 December of
  this year. -/
  nieuwSchemaNaUitstel : Bool := false

attribute [artikel "Wet IB 2001" "3.119e lid 1, eerste volzin"] Eindejaarstoets.schuld
  Eindejaarstoets.maximaleSchuld
attribute [artikel "Wet IB 2001" "3.119e lid 1, tweede volzin"] Eindejaarstoets.vakerDanIncidenteel
attribute [artikel "Wet IB 2001" "3.119e lid 2 onderdeel a"]
  Eindejaarstoets.betalingscapaciteitNieuwSchema
attribute [artikel "Wet IB 2001" "3.119e lid 2 onderdeel b"] Eindejaarstoets.onbedoeldeFout
attribute [artikel "Wet IB 2001" "3.119e lid 3, eerste volzin"] Eindejaarstoets.betalingsuitstel
attribute [artikel "Wet IB 2001" "3.119e lid 3, tweede volzin"] Eindejaarstoets.nieuwSchemaNaUitstel

/-- One year of the arrears rules of art. 3.119e lid 1 to 4: from the status at the start of the
year and the facts on 31 December, whether the debt belongs to the eigenwoningschuld during this
year, and the status at the start of the next year.

Lid 1: «Indien een tot de eigenwoningschuld behorende schuld van de belastingplichtige in een
kalenderjaar op het toetsmoment, bedoeld in artikel 3.119c, zevende lid, onderdeel a, meer bedraagt
dan het bedrag dat volgt uit artikel 3.119a, eerste lid, onderdeel c, (de aflossingsachterstand)
blijft die schuld behoren tot de eigenwoningschuld, indien die schuld op 31 december van het
daaropvolgende kalenderjaar niet meer bedraagt dan het bedrag dat volgt uit artikel 3.119a, eerste
lid, onderdeel c, voor dat moment. De eerste volzin geldt niet indien de aflossingsachterstand vaker
dan incidenteel voorkomt.» Lid 2 (still above on 31 December Y+1: a. insufficient ability to pay and
a new schedule per 1 January Y+2; b. an unintended error and back on the curve on 31 December Y+2),
lid 3 (postponement, new schedule by 31 December Y+4). Lid 4: «Indien het tweede lid of het derde
lid er niet toe leidt dat de schuld waarvoor een aflossingsachterstand is ontstaan toch tot de
eigenwoningschuld blijft behoren, behoort die schuld per 1 januari van het tweede kalenderjaar
volgend op het kalenderjaar waarin de aflossingsachterstand is ontstaan, onderscheidenlijk per 1
januari van het vierde kalenderjaar volgend op het kalenderjaar waarin aflossingsachterstand is
ontstaan, niet tot de eigenwoningschuld.»

All or nothing: the whole debt stays or leaves, however small the excess. Years Y and Y+1 always
count. Under lid 2 b and lid 3 the outcome at the end of Y+2, resp. Y+4, decides that year itself
(lid 4 dates the exit at 1 January of that year).

Lid 3 is applied at the end of Y+1 in place of lid 2 a: the MvT reads the lid 2 a schedule in it as
hypothetical («dat ook bij vaststelling van een nieuw ten minste annuïtair aflossingsschema […]
niet aan de aflossingsverplichtingen zou kunnen worden voldaan»).

Model choices: arrears «vaker dan incidenteel» end the eigenwoningschuld from 1 January after the
31 December test that found them (the MvT: the debt loses the predicate «vanaf dat moment»; the
statute gives no date); when several excuses hold on 31 December Y+1, lid 2 a goes first, then lid
3, then lid 2 b; in a postponement year the new schedule is taken as agreed per 31 December, so the
old curve is not tested then. The caller supplies the curve amount from the schedule in force,
switching to `aflossingsschemaNaBetalingsproblemen` after lid 2 a or lid 3. A debt that has left
can qualify again only as a new debt (art. 3.119c lid 8); this function keeps it out for good, which
is a model choice: the Belastingdienst lets it count again once it meets the conditions again
(Fiscale informatie 2026, par. 10.5.3: «Als u weer voldoet aan de aflossingsvoorwaarden dan kan u
de hypotheekschuld weer als eigenwoningschuld aanmerken»), and the law does not say from when or on
which schedule. So outcomes after the exit year are model output, not law. -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 4"]
def aflossingstoetsEindeJaar (status : Aflossingsstatus) (t : Eindejaarstoets) :
    Bool × Aflossingsstatus :=
  match status with
  | .opSchema =>
    if t.schuld ≤ t.maximaleSchuld then (true, .opSchema)
    else if t.vakerDanIncidenteel then (true, .geenEigenwoningschuld)
    else (true, .inhaaljaar)
  | .inhaaljaar =>
    if t.schuld ≤ t.maximaleSchuld then (true, .opSchema)
    else if t.betalingscapaciteitNieuwSchema then (true, .opSchema)
    else if t.betalingsuitstel then (true, .betalingsuitstel 2)
    else if t.onbedoeldeFout then (true, .herstelFout)
    else (true, .geenEigenwoningschuld)
  | .herstelFout =>
    if t.schuld ≤ t.maximaleSchuld then (true, .opSchema) else (false, .geenEigenwoningschuld)
  | .betalingsuitstel k =>
    if t.nieuwSchemaNaUitstel then (true, .opSchema)
    else if k < 4 then (true, .betalingsuitstel (k + 1))
    else (false, .geenEigenwoningschuld)
  | .geenEigenwoningschuld => (false, .geenEigenwoningschuld)

/-- Year by year, whether the debt belongs to the eigenwoningschuld (art. 3.119e lid 1 to 4),
starting from `status` and running through the 31 December facts of consecutive years. -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 4"]
def behoortTotEigenwoningschuldPerJaar : Aflossingsstatus → List Eindejaarstoets → List Bool
  | _, [] => []
  | status, t :: ts =>
    (aflossingstoetsEindeJaar status t).1 ::
      behoortTotEigenwoningschuldPerJaar (aflossingstoetsEindeJaar status t).2 ts

/-- Year by year, the deductible interest on one debt: the interest of the year when the debt
belongs to the eigenwoningschuld that year, else 0 (art. 3.120 lid 1 onderdeel a: «de renten van
schulden die behoren tot de eigenwoningschuld»; the debt then falls in box 3). Each year pairs the
31 December facts with the interest on this debt taken into account in that year. -/
@[artikel "Wet IB 2001" "3.120 lid 1 onderdeel a, met 3.119e lid 1 tot en met 4"]
def aftrekbareRentePerJaar : Aflossingsstatus → List (Eindejaarstoets × Euro) → List Euro
  | _, [] => []
  | status, (t, rente) :: rest =>
    (if (aflossingstoetsEindeJaar status t).1 then rente else 0) ::
      aftrekbareRentePerJaar (aflossingstoetsEindeJaar status t).2 rest

/-! ## Belastingdienst rounding (practice, not law) -/

/-- Rounding up to whole euros. Not a rule of law: the Wet IB 2001 has no rounding rule for these
amounts. Used only in tests that reproduce official figures (the Hillen deduction on the
Belastingdienst pages for 2026 and 2027, and the decree's annuity figures). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def naarBovenAfgerond (x : Euro) : ℤ := ⌈x⌉

/-- Rounding down to whole euros. Not a rule of law; used only in tests (the part-year forfait
examples of the Belastingdienst). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def naarBenedenAfgerond (x : Euro) : ℤ := ⌊x⌋

/-- Rounding to the nearest whole euro, half up. Not a rule of law; used only in tests (the
Belastingdienst annuity example, and one Hillen example for 2027 that is not rounded up). -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst, geen wettelijke regel"]
def rekenkundigAfgerond (x : Euro) : ℤ := ⌊x + 1 / 2⌋

end NlTax.EigenWoning
