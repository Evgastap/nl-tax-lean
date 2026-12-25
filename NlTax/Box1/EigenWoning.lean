import NlTax.Basic

/-!
# The own home: Wet IB 2001 afdeling 3.6 and 3.6a

What an own home adds to or takes from box 1 income, and which part of the mortgage counts as
eigenwoningschuld (the home debt whose interest is deductible).

In this file, in this order:
* the yearly figures (`Parameters`, `p2027`, `p2026`, `p2025`);
* the benefit of the home (art. 3.112 to 3.115): `eigenwoningforfait` and its variants;
* the taxable income from the home after costs (art. 3.110, 3.120, 3.121), often negative;
* the deduction for no or a small home debt, "Hillen" (art. 3.123a), and the net result
  `saldoEigenWoning`;
* partners (art. 2.17) and the costs that count for the rate cap (art. 2.10 lid 3 d);
* how much debt counts as eigenwoningschuld (art. 3.119a);
* the eigenwoningreserve, the gain on an old home that lowers the next debt (art. 3.119aa);
* the repayment curve (art. 3.119c), the schedules after a rate change, refinancing or move
  (art. 3.119c, 3.119d) and the yearly test on 31 December (art. 3.119e).

Left out:
* facts the caller decides: whether a home or a debt qualifies (art. 3.111, what the debt paid for,
  the lender, the information duty) and whether an excuse of art. 3.119e applies (Bool inputs);
* debts from before 2013 (art. 3.119c lid 4, chapter 10bis), with the payout of old savings and
  insurance products tied to a mortgage (art. 10bis.3);
* two homes at once (art. 3.119f), an aflossingsstand used by the partner (art. 3.119d lid 4), and
  prepaid interest when residence in the Netherlands ends (art. 3.120 lid 3 b);
* a home sold while payment is postponed (art. 3.119e lid 5, second sentence): the model still cuts
  the debt to the curve there;
* a debt that left the eigenwoningschuld through arrears and later meets the conditions again. The
  law then treats it as a new debt (art. 3.119c lid 8). Here it stays out;
* rounding: the law has no rounding rule for any amount here.

Open legal questions (the model's choice in brackets):
* does the 70% letting increase of art. 3.113 count for the Hillen deduction (no);
* how partners split the Hillen deduction when their joint income from the home is exactly 0 (half
  each);
* the monthly rate in art. 3.119c (annual rate / 12) and the formula at a zero rate (linear);
* which part of the eigenwoningreserve a decrease uses first (the oldest), and whether a loss on a
  sale lapses after three years like a gain (yes);
* how two partners share the unused room of art. 3.119a lid 10 (left to the caller);
* whether the 2,35% row of art. 3.112 breaches the ECHR (the statute is followed). Cases were before
  the Hoge Raad in December 2026 (conclusions ECLI:NL:PHR:2026:1157 and 1158).

Quotes and amounts in the docstrings are those of 2026, unless another year is named. The text in
force from 21 February 2026 is the same for every article used here, so one set of figures covers
all of 2026. For 2027 only the amounts of `p2027` change. Theorems are in
`NlTax.Theorems.EigenWoning` and `NlTax.Theorems.Eigenwoningschuld`.
-/

namespace NlTax.EigenWoning

/-! ## The yearly figures -/

/-- The figures of afdeling 3.6 and 3.6a that can change by year, as printed in the statute. -/
@[modelkeuze "parameterstructuur voor de jaarafhankelijke bedragen en percentages van \
  afdeling 3.6 en 3.6a"]
structure Parameters where
  /-- Art. 3.112 lid 1: up to this home value the benefit is nil (€ 12.500). -/
  forfaitGrens1 : Euro
  /-- Art. 3.112 lid 1: last home value of the 0,10% row (€ 25.000). -/
  forfaitGrens2 : Euro
  /-- Art. 3.112 lid 1: last home value of the 0,20% row (€ 50.000). -/
  forfaitGrens3 : Euro
  /-- Art. 3.112 lid 1: last home value of the 0,25% row (€ 75.000). -/
  forfaitGrens4 : Euro
  /-- Art. 3.112 lid 1: last home value of the 0,35% row, start of the top row (2026: € 1.350.000).
  -/
  forfaitGrens5 : Euro
  /-- Art. 3.112 lid 1: percentage of the second row (0,10%). -/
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
  /-- Art. 3.112 lid 5: percentage during temporary absence (0,55%). -/
  uitzendingPct : ℚ
  /-- Art. 3.112 lid 5, second sentence: threshold (2026: € 1.350.000, printed again in lid 5). -/
  uitzendingGrens : Euro
  /-- Art. 3.112 lid 5, second sentence: fixed amount (2026: € 7.425). -/
  uitzendingVastBedrag : Euro
  /-- Art. 3.112 lid 5, second sentence: percentage of the value above the threshold (2,35%). -/
  uitzendingPctBoven : ℚ
  /-- Art. 3.113: share of the letting income that is taxed (70 percent). -/
  tijdelijkeVerhuurPct : ℚ
  /-- Art. 3.114 lid 1: room rent up to this amount a year is exempt (2026: € 6.633). -/
  kamerverhuurGrens : Euro
  /-- Art. 3.120 lid 5: the closing commission is deductible at once up to this share of the debts
  (1,5%). -/
  afsluitprovisiePct : ℚ
  /-- Art. 3.120 lid 5: and up to this amount in total (€ 3630). -/
  afsluitprovisieMax : Euro
  /-- Art. 3.123a lid 2: the Hillen percentage (2026: 71,867%). -/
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

/-- The 2026 figures: the text in force on 1 January 2026, with the amounts and the Hillen
percentage set for 2026 by Stcrt. 2025, 40487. -/
@[artikel "Wet IB 2001" "3.112 lid 1 en 5, 3.113, 3.114 lid 1, 3.120 lid 5, 3.123a lid 2 \
  (tekst 1-1-2026)"]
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

/-- The 2025 figures: the text in force on 1 January 2025. Only five amounts and the Hillen
percentage («76 2/3%») differ from 2026. -/
@[artikel "Wet IB 2001" "3.112 lid 1 en 5, 3.113, 3.114 lid 1, 3.120 lid 5, 3.123a lid 2 \
  (tekst 1-1-2025)"]
def p2025 : Parameters :=
  { p2026 with
    forfaitGrens5 := 1330000
    forfaitVastBedrag := 4655
    uitzendingGrens := 1330000
    uitzendingVastBedrag := 7315
    kamerverhuurGrens := 6324
    hillenPct := pct (76 + 2 / 3) }

/-- The 2027 figures: those of 2026, except the ones the Bijstellingsregeling (Stcrt. 2026, 43889,
art. I onderdelen K tot en met M) replaces.

Art. 3.112 lid 1, last row: «€ 4.795 vermeerderd met 2,35% van de eigenwoningwaarde voor zover deze
uitgaat boven € 1.370.000». Lid 5: «wordt ‘€ 7.425’ vervangen door ‘€ 7.535’». Art. 3.114 lid 1:
«wordt ‘€ 6.633’ vervangen door ‘€ 6.927’». Art. 3.123a lid 2: «wordt ‘71,867%’ vervangen door
‘67,067%’». -/
@[artikel "Wet IB 2001" "3.112 lid 1 en 5, 3.113, 3.114 lid 1, 3.120 lid 5, 3.123a lid 2 \
  (tekst 1-1-2027)"]
def p2027 : Parameters :=
  { p2026 with
    forfaitGrens5 := 1370000
    forfaitVastBedrag := 4795
    uitzendingGrens := 1370000
    uitzendingVastBedrag := 7535
    kamerverhuurGrens := 6927
    hillenPct := pct 67.067 }

/-- The Hillen percentage in calendar year `2026 + k` under current law: 4,8 points less each year,
and nothing from 2041.

Art. 10.6bis: «Dit percentage wordt berekend door het te vervangen percentage te verlagen met
4,8%-punt.» Stb. 2017, 523 art. III, as amended by Stb. 2025, 444 art. XXXVIIIBIS: from 1 January
2041 «Afdeling 3.6a vervalt».

So 71,867 − 4,8 × k for 2026 to 2040 (which ends at 4,667), then 0. Each year's figure is written
into art. 3.123a by ministerial regulation; the one for 2027 is the 67,067% of `p2027`. -/
@[artikel "Wet IB 2001" "10.6bis; Stb. 2017, 523 art. III zoals gewijzigd bij Stb. 2025, 444"]
def hillenpercentage (k : ℕ) : ℚ :=
  if k ≤ 14 then pct 71.867 - k * pct 4.8 else 0

/-! ## The benefit of the home: art. 3.112 to 3.115 -/

/-- Eigenwoningforfait: the amount a year that counts as income from living in your own home, a
percentage of its WOZ value (art. 3.112 lid 1).

«De voordelen uit eigen woning worden bij een eigenwoningwaarde van:»
* «meer dan | maar niet meer dan | op jaarbasis»
* «– | € 12.500 | nihil»
* «€ 12.500 | € 25.000 | 0,10% van deze waarde»
* «€ 25.000 | € 50.000 | 0,20% van deze waarde»
* «€ 50.000 | € 75.000 | 0,25% van deze waarde»
* «€ 75.000 | € 1.350.000 | 0,35% van deze waarde»
* «€ 1.350.000 | | € 4.725 vermeerderd met 2,35% van de eigenwoningwaarde voor zover deze uitgaat
  boven € 1.350.000»

A row's percentage applies to the whole value, so the amount jumps where a new row starts, except
at € 1.350.000. This is for a full year and the whole home: see `voordelenDeelVanJaar` and
`voordelenMedeEigenaar`. The home value (lid 2 and 3) is an input. -/
@[artikel "Wet IB 2001" "3.112 lid 1"]
def eigenwoningforfait (p : Parameters) (woz : Euro) : Euro :=
  if woz ≤ p.forfaitGrens1 then 0
  else if woz ≤ p.forfaitGrens2 then p.forfaitPct1 * woz
  else if woz ≤ p.forfaitGrens3 then p.forfaitPct2 * woz
  else if woz ≤ p.forfaitGrens4 then p.forfaitPct3 * woz
  else if woz ≤ p.forfaitGrens5 then p.forfaitPct4 * woz
  else p.forfaitVastBedrag + p.forfaitPctBoven * voorZoverMeerDan woz p.forfaitGrens5

/-- The benefit while the owner is temporarily away and has asked to keep the home as own home
(art. 3.112 lid 5).

«De voordelen uit een eigen woning als bedoeld in artikel 3.111, zesde lid, worden gesteld op
0,55% van de eigenwoningwaarde. In afwijking van de eerste volzin, worden bij een
eigenwoningwaarde van meer dan € 1.350.000 de voordelen gesteld op € 7.425 vermeerderd met 2,35%
van de eigenwoningwaarde voor zover deze uitgaat boven € 1.350.000.»

There are no low rows: 0,55% applies from the first euro. Assumes a WOZ value of 0 or more. -/
@[artikel "Wet IB 2001" "3.112 lid 5"]
def forfaitUitzending (p : Parameters) (woz : Euro) : Euro :=
  if woz ≤ p.uitzendingGrens then p.uitzendingPct * woz
  else p.uitzendingVastBedrag + p.uitzendingPctBoven * voorZoverMeerDan woz p.uitzendingGrens

/-- The kinds of own home that art. 3.112 treats differently. The caller picks the kind: whether a
building is an own home, and under which lid of art. 3.111, depends on facts. -/
@[artikel "Wet IB 2001" "3.111 lid 1 tot en met 6, voor zover zij bepalen welk lid van 3.112 geldt"]
inductive Woningsoort where
  /-- The main home (art. 3.111 lid 1), one left to the former partner (lid 4) or left for a care
  home (lid 5): the table of art. 3.112 lid 1. -/
  | hoofdverblijf
  /-- An old home that is empty and for sale (art. 3.111 lid 2), or a new one that is empty or being
  built (lid 3): nil under art. 3.112 lid 4. -/
  | leegstaandOfInAanbouw
  /-- A home kept during temporary absence (art. 3.111 lid 6): art. 3.112 lid 5. -/
  | tijdelijkAfwezig

/-- The benefit of one home for a full year, by kind of home (art. 3.112).

Lid 4: «De voordelen uit een eigen woning als bedoeld in artikel 3.111, tweede en derde lid, worden
gesteld op nihil.» Lid 1 is `eigenwoningforfait`, lid 5 is `forfaitUitzending`. -/
@[artikel "Wet IB 2001" "3.112 lid 1, 4 en 5"]
def voordelenArt3112 (p : Parameters) (soort : Woningsoort) (woz : Euro) : Euro :=
  match soort with
  | .hoofdverblijf => eigenwoningforfait p woz
  | .leegstaandOfInAanbouw => 0
  | .tijdelijkAfwezig => forfaitUitzending p woz

/-- The benefit for the part of the year in which the home was the owner's own home.

Art. 3.112 lid 6 sets only the dates: the first and last day «waarop het adres van de desbetreffende
eigen woning als woonadres van de belastingplichtige is opgenomen in de basisregistratie personen».

Model choice: the fraction of the year is days / 365, as the Belastingdienst does («€ 966 : 365 x
107»), with the table row chosen on the full-year value. -/
@[modelkeuze "deel van het jaar: dagen/365 zoals de Belastingdienst; de wet geeft alleen \
  'op jaarbasis' en de data (3.112 lid 6)"]
def voordelenDeelVanJaar (voordelenOpJaarbasis : Euro) (dagen : ℕ) : Euro :=
  voordelenOpJaarbasis * dagen / 365

/-- The benefit for one of several owners who are not each other's partner: his share of the benefit
of the whole home (art. 3.115).

«De voordelen uit een woning die voor twee of meer belastingplichtigen die geen partner van elkaar
zijn samen een eigen woning is, worden voor elk van hen in aanmerking genomen naar de mate waarin
zij op grond van artikel 3.111, eerste lid, tot de woning gerechtigd zijn.»

`aandeel` is that share, between 0 and 1. -/
@[artikel "Wet IB 2001" "3.115"]
def voordelenMedeEigenaar (voordelen : Euro) (aandeel : ℚ) : Euro :=
  aandeel * voordelen

/-- What temporary letting of the home adds to the benefit: 70% of the letting income (art. 3.113).

«Met betrekking tot de eigen woning die tijdelijk ter beschikking is gesteld aan derden wordt het
ingevolge artikel 3.112 als voordelen uit eigen woning in aanmerking te nemen bedrag vermeerderd met
70 percent van de voordelen ter zake van het ter beschikking stellen.»

`verhuurvoordelen` is the rent minus the costs caused by the letting. -/
@[artikel "Wet IB 2001" "3.113"]
def tijdelijkeVerhuur (p : Parameters) (verhuurvoordelen : Euro) : Euro :=
  p.tijdelijkeVerhuurPct * verhuurvoordelen

/-- The amount test for renting out a room in your own home: rent up to € 6.633 a year (2027: €
6.927) can be exempt (art. 3.114 lid 1).

«Indien de opbrengsten uit het […] ter beschikking stellen van […] woonruimte […] niet meer bedragen
dan € 6.633 per jaar, wordt die woonruimte aangemerkt als onderdeel van de eigen woning en worden de
voordelen, andere dan bedoeld in artikel 3.112, eerste lid, niet in aanmerking genomen.»

One cent above the limit, none of the rent is exempt. Only the amount is tested: that the letting is
not short-term, that the room is not a separate dwelling and that both are registered at the address
(lid 2) are facts for the caller. -/
@[artikel "Wet IB 2001" "3.114 lid 1"]
abbrev kamerverhuurvrijstelling (p : Parameters) (opbrengsten : Euro) : Prop :=
  opbrengsten ≤ p.kamerverhuurGrens

/-- All benefits from one home: the amount of art. 3.112 plus the letting increase of art. 3.113. -/
@[artikel "Wet IB 2001" "3.112 en 3.113"]
def voordelenUitEigenWoning (p : Parameters) (soort : Woningsoort) (woz verhuurvoordelen : Euro) :
    Euro :=
  voordelenArt3112 p soort woz + tijdelijkeVerhuur p verhuurvoordelen

/-! ## Taxable income from the home: art. 3.110, 3.120 and 3.121 -/

/-- The taxable income from the home: the benefits minus the deductible costs, mostly mortgage
interest (art. 3.110).

«Belastbare inkomsten uit eigen woning zijn de voordelen uit eigen woning verminderd met de op die
voordelen drukkende aftrekbare kosten (artikel 3.120).»

There is no floor: a negative result lowers other box 1 income. `aftrekbareKosten` are the costs
paid in the year, after the rules for prepaid interest below. -/
@[artikel "Wet IB 2001" "3.110"]
def belastbareInkomsten (voordelen aftrekbareKosten : Euro) : Euro :=
  voordelen - aftrekbareKosten

/-- The taxable income from a main home that one person owns the whole year and does not let. -/
@[artikel "Wet IB 2001" "3.110 met 3.112 lid 1 en 3.120"]
def belastbareInkomstenEigenWoning (p : Parameters) (woz kosten : Euro) : Euro :=
  belastbareInkomsten (eigenwoningforfait p woz) kosten

/-- The deductible part of the interest on a loan that is only partly eigenwoningschuld.

Only «de renten van schulden die behoren tot de eigenwoningschuld» are deductible (art. 3.120 lid 1
a); the law does not say how to split the interest of a mixed loan. Model choice: in proportion to
the debt, as the Belastingdienst does («rente x (maximale eigenwoningschuld / totale hypotheek of
lening) = aftrekbare rente»). Without any debt the result is 0. -/
@[modelkeuze "rente naar evenredigheid van de eigenwoningschuld (Belastingdienst); 3.120 lid 1 a \
  zegt niet hoe te splitsen"]
def renteEigenwoningschuld (rente totaleSchuld eigenwoningschuld : Euro) : Euro :=
  rente * (eigenwoningschuld / totaleSchuld)

/-- The interest paid minus any negative interest received on the same home debt, never below 0.

The statute does not mention negative interest. The Belastingdienst sets the two off («Dan moet u
uw rente die u in dat kalenderjaar betaalde, salderen met de ontvangen (hypotheek)rente») and does
not ask for a net receipt to be reported. -/
@[modelkeuze "uitvoeringspraktijk Belastingdienst: negatieve rente salderen, per saldo ontvangen \
  rente niet belast; geen wettekst"]
def renteNaSaldering (betaald ontvangen : Euro) : Euro :=
  verminderdTotNihil betaald ontvangen

/-- The part of prepaid interest that is deductible in the year it is paid (art. 3.120 lid 3 a).

«De in een kalenderjaar bij wijze van vooruitbetaling voldane renten van schulden en kosten van
geldleningen worden niet in aanmerking genomen: a. indien zij betrekking hebben op tijdvakken die
eindigen later dan zes maanden na afloop van het kalenderjaar waarin zij zijn voldaan doch slechts
voor zover zij betrekking hebben op de periode die aanvangt na afloop van het kalenderjaar, waarbij
die renten naar evenredigheid worden toegerekend aan kalendermaanden en gedeelten van
kalendermaanden als kalendermaand worden aangemerkt»

If the period ends within six months after the year, the whole amount counts now. Otherwise only the
share of the calendar months in this year counts. The caller counts the months, part months as whole
ones. -/
@[artikel "Wet IB 2001" "3.120 lid 3 onderdeel a"]
def vooruitbetaaldeRenteInJaar (bedrag : Euro) (eindigtLaterDanZesMaandenNaJaar : Bool)
    (maandenInJaar maandenTotaal : ℕ) : Euro :=
  if eindigtLaterDanZesMaandenNaJaar then bedrag * maandenInJaar / maandenTotaal else bedrag

/-- The rest of prepaid interest, spread in equal parts over the later years it is for (art. 3.120
lid 4).

«Vooruitbetaalde renten en kosten van geldleningen die op grond van het derde lid, onderdeel a,
niet in aanmerking zijn genomen, worden […] geacht in gelijke delen te zijn voldaan in elk van de op
het in het derde lid bedoelde kalenderjaar volgende kalenderjaren waarop de renten of kosten van
geldleningen betrekking hebben, waarbij gedeelten van kalenderjaren als kalenderjaren worden
aangemerkt.»

`latereJaren` is the number of later years, part years counted as whole. Left out: when tax
liability in the Netherlands ends or the owner dies, the whole rest counts at once. -/
@[artikel "Wet IB 2001" "3.120 lid 4"]
def vooruitbetaaldeRentePerLaterJaar (bedrag inJaar : Euro) (latereJaren : ℕ) : Euro :=
  (bedrag - inJaar) / latereJaren

/-- The part of a closing commission that is deductible at once: up to 1,5% of the debts and at most
€ 3.630 (art. 3.120 lid 5).

«Afsluitprovisies […] worden niet gerekend tot de bij wijze van vooruitbetaling voldane renten van
schulden en kosten van geldleningen, mits de woning in het kalenderjaar of in de daaropvolgende twee
jaren de belastingplichtige als hoofdverblijf ter beschikking staat, een en ander voor zover zij
niet meer belopen dan 1,5% van het bedrag van de aangegane schulden en tevens gezamenlijk een bedrag
van € 3630 niet te boven gaan.»

The rest is prepaid cost (`vooruitbetaaldeRenteInJaar`). The main-home condition is left to the
caller. -/
@[artikel "Wet IB 2001" "3.120 lid 5"]
def afsluitprovisieNietVooruitbetaald (p : Parameters) (afsluitprovisie aangeganeSchulden : Euro) :
    Euro :=
  min afsluitprovisie (min (p.afsluitprovisiePct * aangeganeSchulden) p.afsluitprovisieMax)

/-- The deductible costs of one of several owners who are not each other's partner (art. 3.121).

«De aftrekbare kosten […] worden voor elk van hen bepaald door hun aandeel in de schulden die zij
zijn aangegaan ter verwerving van de woning en door de periodieke betalingen voor zover die op hen
drukken.»

`renteEnKosten` is the interest and loan cost of all owners together; each takes the part that fits
his share in the purchase debts (0 without purchase debts). `periodiekeBetalingen` is the ground
rent this owner pays. -/
@[artikel "Wet IB 2001" "3.121"]
def aftrekbareKostenMedeEigenaar
    (renteEnKosten aandeelSchulden totaleSchulden periodiekeBetalingen : Euro) : Euro :=
  renteEnKosten * (aandeelSchulden / totaleSchulden) + periodiekeBetalingen

/-! ## The deduction for no or a small home debt ("Hillen"): art. 3.123a -/

/-- The Hillen deduction: when the benefit of the home is more than its costs, 71,867% of the
difference is not taxed in 2026, and 67,067% in 2027 (art. 3.123a lid 1 and 2).

Lid 1: «Indien de voordelen uit eigen woning, bedoeld in artikel 3.112, meer bedragen dan de op
deze voordelen drukkende aftrekbare kosten, komt de belastingplichtige in aanmerking voor de aftrek
wegens geen of geringe eigenwoningschuld.» Lid 2: «De aftrek […] is gelijk aan 71,867% van het
verschil tussen de voordelen uit eigen woning, bedoeld in artikel 3.112, en de op deze voordelen
drukkende aftrekbare kosten.»

`kosten` are the costs that belong to the year (`toegerekendeKosten`), which can differ from the
costs paid in it. Model choice on an open point: the letting increase of art. 3.113 is not part of
`voordelen`, because lid 1 and 2 name only art. 3.112. -/
@[artikel "Wet IB 2001" "3.123a lid 1 en 2"]
def aftrekGeenOfGeringeEigenwoningschuld (p : Parameters) (voordelen kosten : Euro) : Euro :=
  p.hillenPct * voorZoverMeerDan voordelen kosten

/-- The share of one partner in the Hillen deduction: the same share as in the joint taxable income
from the home (art. 3.123a lid 3, second sentence).

«De aftrek […] wordt in dat geval gesteld op een evenredig gedeelte van de in het tweede lid
berekende aftrek, bepaald naar de verhouding waarin de belastbare inkomsten uit eigen woning die
worden geacht bij de belastingplichtige op te komen, staan tot de gezamenlijke belastbare inkomsten
uit eigen woning van hem en zijn partner.»

The ratio is used as it is, also below 0 or above 1, as on the Belastingdienst worksheet
(toelichting C-biljet 2025, question 45). Model choice: half each when the joint income is exactly
0, where the law is silent. -/
@[artikel "Wet IB 2001" "3.123a lid 3, tweede volzin"]
def hillenVerhouding (inkomstenEigen inkomstenPartner : Euro) : ℚ :=
  if inkomstenEigen + inkomstenPartner = 0 then 1 / 2
  else inkomstenEigen / (inkomstenEigen + inkomstenPartner)

/-- The Hillen deduction of one partner: computed on the figures of both together, then split by
`hillenVerhouding` (art. 3.123a lid 3).

«Indien de belastingplichtige een partner heeft, worden voor de toepassing van dit artikel de
voordelen van de belastingplichtige en zijn partner en de op deze voordelen drukkende aftrekbare
kosten samengevoegd.» -/
@[artikel "Wet IB 2001" "3.123a lid 3"]
def aftrekGeenOfGeringeEigenwoningschuldPartner (p : Parameters)
    (voordelenSamen kostenSamen inkomstenEigen inkomstenPartner : Euro) : Euro :=
  hillenVerhouding inkomstenEigen inkomstenPartner *
    aftrekGeenOfGeringeEigenwoningschuld p voordelenSamen kostenSamen

/-- One payment of deductible costs and the period it is for. Periods are counted in days or months,
as the caller likes. -/
@[artikel "Wet IB 2001" "3.123a lid 4"]
structure Kostenpost where
  /-- The amount paid. -/
  bedrag : Euro
  /-- Whether it was paid in this calendar year (matters only for a closing commission). -/
  betaaldInJaar : Bool
  /-- The part of the period that falls in this calendar year. -/
  tijdvakInJaar : ℕ
  /-- The whole period. -/
  tijdvakTotaal : ℕ
  /-- Whether it is closing commission within the maximum of art. 3.120 lid 5. -/
  afsluitprovisieBinnenMaximum : Bool

attribute [artikel "Wet IB 2001" "3.123a lid 4"] Kostenpost.bedrag Kostenpost.betaaldInJaar
  Kostenpost.tijdvakInJaar Kostenpost.tijdvakTotaal
attribute [artikel "Wet IB 2001" "3.123a lid 4, tweede volzin"]
  Kostenpost.afsluitprovisieBinnenMaximum

/-- The part of one payment that belongs to this calendar year for the Hillen deduction: by time,
whatever year it was paid in (art. 3.123a lid 4).

«Voor de toepassing van de vorige leden worden de […] aftrekbare kosten naar evenredigheid
toegerekend aan de tijdvakken waarop deze kosten betrekking hebben. De eerste volzin is niet van
toepassing op afsluitprovisies die niet meer belopen dan het maximum, bedoeld in artikel 3.120,
vijfde lid.»

A closing commission within the maximum counts in the year it is paid. Pass a higher commission as
two payments, the part within the maximum and the rest; the text could also be read as giving a
higher commission no exception at all. -/
@[artikel "Wet IB 2001" "3.123a lid 4"]
def kostenToegerekendAanJaar (k : Kostenpost) : Euro :=
  if k.afsluitprovisieBinnenMaximum then (if k.betaaldInJaar then k.bedrag else 0)
  else k.bedrag * k.tijdvakInJaar / k.tijdvakTotaal

/-- The costs that belong to this calendar year for the Hillen deduction: the sum over the payments
(art. 3.123a lid 4). -/
@[artikel "Wet IB 2001" "3.123a lid 4"]
def toegerekendeKosten (posten : List Kostenpost) : Euro :=
  (posten.map kostenToegerekendAanJaar).sum

/-- What an own home adds to box 1 income in a year: the taxable income from the home minus the
Hillen deduction, so a negative amount when the costs are high.

Art. 3.1 lid 2: «Inkomen uit werk en woning is het gezamenlijke bedrag van: […] e. de belastbare
inkomsten uit eigen woning (afdeling 3.6); […] verminderd met: h. de aftrek wegens geen of geringe
eigenwoningschuld (afdeling 3.6a)».

For one owner of one main home, the whole year, without a partner or letting, whose costs are paid
in the year they belong to. For other cases combine the functions above. -/
@[artikel "Wet IB 2001" "3.1 lid 2 onderdelen e en h"]
def saldoEigenWoning (p : Parameters) (woz kosten : Euro) : Euro :=
  belastbareInkomstenEigenWoning p woz kosten -
    aftrekGeenOfGeringeEigenwoningschuld p (eigenwoningforfait p woz) kosten

/-! ## Partners and the rate cap: art. 2.17 and 2.10 lid 3 -/

/-- The part of the joint income from the home that one partner reports: the share the couple
chooses, or half if they choose nothing (art. 2.17).

Lid 5 a makes «belastbare inkomsten uit eigen woning» a joint item. Lid 2: «in de onderlinge
verhouding die zij daarvoor ieder jaar bij het doen van aangifte kiezen»; lid 3: «voor de helft […]
voorzover zij daarvoor geen onderlinge verhouding hebben gekozen». The share is an input. -/
@[artikel "Wet IB 2001" "2.17 lid 2, 3 en 5 onderdeel a"]
def toegerekendAanPartner (aandeel : ℚ) (gemeenschappelijk : Euro) : Euro :=
  aandeel * gemeenschappelijk

/-- The home costs whose benefit is capped in the top bracket: the gross costs, not the costs minus
the forfait and not the Hillen deduction (art. 2.10 lid 3 d).

«De grondslagverminderende posten, bedoeld in het tweede lid, zijn: […] d. de aftrekbare kosten met
betrekking tot een eigen woning, bedoeld in artikel 3.120;»

Interest on a debt left over from an old home counts too (art. 3.120a lid 1). Model choice: not
below 0. For partners pass the share of this partner. -/
@[artikel "Wet IB 2001" "2.10 lid 3 onderdeel d"]
def aftrekbareKostenVoorTariefsaanpassing (kosten : Euro) : Euro :=
  max 0 kosten

/-! ## How much debt is eigenwoningschuld: art. 3.119a -/

/-- How much of the loans for buying and improving a home can count as eigenwoningschuld: no more
than the home and the work cost, minus the gain on an earlier home (art. 3.119a lid 2 a and b,
lid 3).

Lid 2: «a. ter verwerving van de eigen woning, doch ten hoogste tot een gezamenlijk bedrag gelijk
aan de kosten ter verwerving van de woning; b. voor verbetering of onderhoud van de woning […],
doch ten hoogste tot een gezamenlijk bedrag gelijk aan de kosten van verbetering of onderhoud
[…]». Lid 3: «wordt de som van […] verminderd met de som van: a. het positieve bedrag van de
eigenwoningreserve […]; b. hetgeen ter zake van die verwerving […] aan verhoogde vrijstelling van
schenkbelasting is genoten.»

Model simplifications: the reduced sum of costs caps both debts together, because lid 3 does not say
how the reduction is divided over a and b; and there is one reserve figure, which is exact when the
purchase and the work happen at once or the reserve is 0. Loans for the costs of the loan itself are
`schuldVoorKostenVanDeSchulden`. -/
@[artikel "Wet IB 2001" "3.119a lid 2 onderdelen a en b, lid 3"]
def schuldInVerbandMetEigenWoning
    (schuldVerwerving kostenVerwerving schuldVerbetering kostenVerbetering
      eigenwoningreserve schenkingsvrijstelling : Euro) : Euro :=
  min (min schuldVerwerving kostenVerwerving + min schuldVerbetering kostenVerbetering)
    (verminderdTotNihil (kostenVerwerving + kostenVerbetering)
      (max 0 eigenwoningreserve + schenkingsvrijstelling))

/-- How much of a loan for the costs of getting the mortgage counts as eigenwoningschuld, on top of
`schuldInVerbandMetEigenWoning` (art. 3.119a lid 2 c).

«c. ter betaling van de kosten ter verkrijging van de schulden, bedoeld in de onderdelen a en b,
waarbij afsluitprovisies in aanmerking worden genomen tot het maximum, bedoeld in artikel 3.120,
vijfde lid.»

It counts up to the costs it paid: the closing commission up to its maximum, other costs (advice,
valuation, the mortgage deed) in full. `aangeganeSchulden` is the debt under a and b, on which the
1,5% is taken. The caller must not count these costs again in the costs of the home. -/
@[artikel "Wet IB 2001" "3.119a lid 2 onderdeel c"]
def schuldVoorKostenVanDeSchulden (p : Parameters)
    (schuld afsluitprovisie overigeKosten aangeganeSchulden : Euro) : Euro :=
  min schuld (afsluitprovisieNietVooruitbetaald p afsluitprovisie aangeganeSchulden + overigeKosten)

/-- The eigenwoningschuld of someone who buys a home to live in with a partner who made a gain on
their earlier home: the partner's reserve is taken off (art. 3.119a lid 4).

«[…] de op grond van het eerste lid berekende eigenwoningschuld van de belastingplichtige verlaagd,
doch niet verder dan tot nihil, met de eigenwoningreserve, bedoeld in artikel 3.119aa, van de
partner […]»

Model choice: a negative reserve of the partner does not raise the debt. The conditions are facts
for the caller. -/
@[artikel "Wet IB 2001" "3.119a lid 4"]
def eigenwoningschuldNaPartnerreserve (eigenwoningschuld partnerreserve : Euro) : Euro :=
  verminderdTotNihil eigenwoningschuld (max 0 partnerreserve)

/-- What a couple could have as eigenwoningschuld for the home they bought together, if their debts,
costs and reserves are added up: the first amount that art. 3.119a lid 10 compares.

«hetgeen bij de belastingplichtige en zijn partner met inachtneming van de vermindering, bedoeld in
het derde lid, aanhef en onderdeel a, en de verlaging, bedoeld in het vierde lid, tot de
eigenwoningschuld zou kunnen behoren»

Example of the Belastingdienst: a home of 250.000, one partner with a reserve of 50.000, a joint
debt of 200.000. Together 200.000 can count. Model reading: the law does not spell out this sum. If
lid 4 applies, `verlagingLid4` is already the other partner's reserve: do not count it twice. -/
@[artikel "Wet IB 2001" "3.119a lid 10, met lid 2, 3 onderdeel a en 4"]
def kanSamenTotEigenwoningschuldBehoren
    (schuldVerwerving kostenVerwerving schuldVerbetering kostenVerbetering
      reserveEigen reservePartner schenkingsvrijstelling verlagingLid4 : Euro) : Euro :=
  verminderdTotNihil
    (schuldInVerbandMetEigenWoning schuldVerwerving kostenVerwerving schuldVerbetering
      kostenVerbetering (max 0 reserveEigen + max 0 reservePartner) schenkingsvrijstelling)
    verlagingLid4

/-- The eigenwoningschuld of a partner whose own reserve pushed part of a joint debt out: that part
counts after all, as far as the couple together has room (art. 3.119a lid 10).

«Indien een schuld van de belastingplichtige uitsluitend niet tot de eigenwoningschuld behoort
vanwege een vermindering als bedoeld in het derde lid, aanhef en onderdeel a, en de
belastingplichtige deze schuld samen met zijn partner is aangegaan wordt deze schuld mede als
eigenwoningschuld aangemerkt voor zover hetgeen bij de belastingplichtige en zijn partner […] tot de
eigenwoningschuld zou kunnen behoren hoger is dan hetgeen bij de belastingplichtige en zijn partner
vóór toepassing van dit lid tot de eigenwoningschuld behoort.»

In the same example each partner owes 100.000. The one with the reserve has 75.000 of
eigenwoningschuld, and 25.000 is out. Together they could have 200.000 (`kanSamenBehoren`) and have
175.000 (`behoortSamen`), so the 25.000 counts again: 100.000. Open point: when both partners have a
part that is out, the text gives each the whole room; the caller must not use it twice. -/
@[artikel "Wet IB 2001" "3.119a lid 10"]
def eigenwoningschuldMetGezamenlijkeSchuld
    (eigenwoningschuld buitenDoorReserve kanSamenBehoren behoortSamen : Euro) : Euro :=
  eigenwoningschuld + min (max 0 buitenDoorReserve) (voorZoverMeerDan kanSamenBehoren behoortSamen)

/-! ## The eigenwoningreserve: art. 3.119aa -/

/-- The gain on a home that is sold: the price minus the selling costs and the eigenwoningschuld;
negative when the home is sold at a loss (art. 3.119aa lid 1, second sentence).

«Onder vervreemdingssaldo eigen woning wordt verstaan de waarde van de tegenprestatie bij de
vervreemding van een eigen woning, verminderd met de kosten ter zake van die vervreemding en
verminderd met de eigenwoningschuld voor de woning.»

Pass the eigenwoningschuld at the moment of sale, no higher than the repayment curve
(`eigenwoningschuldTotDeCurve`), with the two amounts the third sentence adds: the lowering of
art. 3.119a lid 4 and what art. 3.119a lid 6 b leaves out. -/
@[artikel "Wet IB 2001" "3.119aa lid 1, tweede volzin"]
def vervreemdingssaldo (tegenprestatie kosten eigenwoningschuld : Euro) : Euro :=
  tegenprestatie - kosten - eigenwoningschuld

/-- The eigenwoningreserve after a sale: the gain is added, a loss lowers it (art. 3.119aa lid 1:
«Bij de vervreemding van een eigen woning wordt het vervreemdingssaldo eigen woning toegevoegd aan
de eigenwoningreserve.»). `reservelagenNaVervreemding` does the same with dates. -/
@[artikel "Wet IB 2001" "3.119aa lid 1, eerste volzin"]
def eigenwoningreserveNaVervreemding (eigenwoningreserve saldo : Euro) : Euro :=
  eigenwoningreserve + saldo

/-- How every decrease of the eigenwoningreserve works: a positive reserve falls and stops at 0; a
reserve of 0 or less stays as it is (art. 3.119aa lid 2: «De eigenwoningreserve neemt af, doch niet
verder dan tot nihil, met:»).

The reserve can be negative after a loss (the Belastingdienst: «Een negatieve overwaarde kan leiden
tot een negatieve eigenwoningreserve.»). A negative `afname` changes nothing. -/
@[artikel "Wet IB 2001" "3.119aa lid 2, aanhef"]
def eigenwoningreserveNeemtAf (eigenwoningreserve afname : Euro) : Euro :=
  if eigenwoningreserve ≤ 0 then eigenwoningreserve
  else verminderdTotNihil eigenwoningreserve (max 0 afname)

/-- The eigenwoningreserve after buying a new home: it falls by the part of the price that was not
financed with eigenwoningschuld (art. 3.119aa lid 2 a).

«a. een bedrag gelijk aan de kosten ter verwerving van een eigen woning verminderd met het bedrag
dat ingevolge artikel 3.119a, eerste lid, als eigenwoningschuld voor die woning in aanmerking wordt
genomen;»

`eigenwoningschuld` is the whole eigenwoningschuld for the new home, so also a loan for the costs of
the mortgage (`schuldVoorKostenVanDeSchulden`) or for improvements. With such loans it can be more
than the purchase costs; the reserve then does not change here. -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel a"]
def eigenwoningreserveNaVerwerving (eigenwoningreserve kostenVerwerving eigenwoningschuld : Euro) :
    Euro :=
  eigenwoningreserveNeemtAf eigenwoningreserve (voorZoverMeerDan kostenVerwerving eigenwoningschuld)

/-- The eigenwoningreserve after it lowered the partner's eigenwoningschuld: it falls by the same
amount (art. 3.119aa lid 2 b, first part).

«b. een bedrag gelijk aan het bedrag waarmee de eigenwoningschuld van de partner op grond van
artikel 3.119a, vierde lid, is verlaagd, […]»

`eigenwoningschuldPartner` is the partner's eigenwoningschuld before the lowering by
`eigenwoningschuldNaPartnerreserve`. -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel b"]
def eigenwoningreserveNaPartnerverlaging (eigenwoningreserve eigenwoningschuldPartner : Euro) :
    Euro :=
  eigenwoningreserveNeemtAf eigenwoningreserve
    (eigenwoningschuldPartner -
      eigenwoningschuldNaPartnerreserve eigenwoningschuldPartner eigenwoningreserve)

/-- The eigenwoningreserve when the couple no longer lives together in that home: the amount
`verlaging` that lowered the partner's debt comes back (art. 3.119aa lid 2 b: «met dien verstande
dat dit bedrag weer aan de eigenwoningreserve wordt toegevoegd ingeval artikel 3.119a, vierde lid,
niet meer van toepassing is op de eigenwoningschuld van de partner»).

Open point: the law does not say whether it keeps its old date for the three-year limit of lid 3. -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel b"]
def eigenwoningreserveNaEindePartnerverlaging (eigenwoningreserve verlaging : Euro) : Euro :=
  eigenwoningreserve + verlaging

/-- The eigenwoningreserve after improving or maintaining the home: it falls by the costs of the
year, also when part of them was borrowed (art. 3.119aa lid 2 c).

«c. een bedrag gelijk aan de in een kalenderjaar gemaakte kosten voor verbetering of onderhoud van
de woning of ter afkoop van de rechten van erfpacht, opstal of beklemming met betrekking tot de
woning.» -/
@[artikel "Wet IB 2001" "3.119aa lid 2 onderdeel c"]
def eigenwoningreserveNaVerbetering (eigenwoningreserve kostenVerbetering : Euro) : Euro :=
  eigenwoningreserveNeemtAf eigenwoningreserve kostenVerbetering

/-- The part of the gain on a shared home that one owner adds to his own reserve (art. 3.119aa
lid 5).

«De eigenwoningreserve die ontstaat door de vervreemding van een eigen woning waartoe meer dan een
belastingplichtige gerechtigd is, wordt aan elk van hen toegerekend naar de mate waarin zij
gerechtigd zijn tot het vervreemdingssaldo eigen woning.»

`aandeel` is his share in the gain, between 0 and 1. -/
@[artikel "Wet IB 2001" "3.119aa lid 5"]
def eigenwoningreserveGerechtigde (aandeel : ℚ) (vervreemdingssaldo : Euro) : Euro :=
  aandeel * vervreemdingssaldo

/-- The eigenwoningreserve of each partner after a marriage in full community of property: half of
the sum (art. 3.119aa lid 6).

«De eigenwoningreserve die is ontstaan voordat boedelmenging heeft plaatsgevonden door: a.
voltrekking van een huwelijk in algehele gemeenschap van goederen; of b. wijziging van huwelijkse
voorwaarden waardoor een gemeenschap als bedoeld in onderdeel a ontstaat; wordt bij die
boedelmenging bij helfte toegerekend aan elk van de partners.» -/
@[artikel "Wet IB 2001" "3.119aa lid 6"]
def eigenwoningreserveNaBoedelmenging (reserveEigen reservePartner : Euro) : Euro :=
  reserveEigen / 2 + reservePartner / 2

/-! ### The reserve by date of sale: each gain lapses after three years (art. 3.119aa lid 3)

The reserve is kept as a list of layers, one for each sale, oldest first. -/

/-- A calendar date. -/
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

/-- The date written as one number, year-month-day: 1 March 2023 is 20230301. A later date has a
higher number, and three years later is 30000 more (20260301). -/
@[modelkeuze "volgnummer jjjjmmdd dat kalendervolgorde geeft"]
def Kalenderdatum.volgnummer (d : Kalenderdatum) : ℕ := 10000 * d.jaar + 100 * d.maand + d.dag

/-- One layer of the eigenwoningreserve: the gain or loss on one sale, and the date of that sale
(art. 3.119aa lid 1 and 3). -/
@[artikel "Wet IB 2001" "3.119aa lid 1 en 3"]
structure Reservelaag where
  /-- The date of the sale. -/
  toegevoegdOp : Kalenderdatum
  /-- What is left of the gain; negative after a loss. -/
  bedrag : Euro

attribute [artikel "Wet IB 2001" "3.119aa lid 3"] Reservelaag.toegevoegdOp
attribute [artikel "Wet IB 2001" "3.119aa lid 1"] Reservelaag.bedrag

/-- The whole eigenwoningreserve: the sum of its layers. -/
@[modelkeuze "de eigenwoningreserve is de som van haar lagen"]
def reservelagenTotaal (lagen : List Reservelaag) : Euro :=
  (lagen.map Reservelaag.bedrag).sum

/-- The layers after a sale: the gain or loss becomes a new layer with the date of the sale
(art. 3.119aa lid 1). -/
@[artikel "Wet IB 2001" "3.119aa lid 1, eerste volzin"]
def reservelagenNaVervreemding (lagen : List Reservelaag) (datum : Kalenderdatum)
    (vervreemdingssaldo : Euro) : List Reservelaag :=
  lagen ++ [⟨datum, vervreemdingssaldo⟩]

/-- The layers that still count on `peildatum`: a layer lapses three years after the sale
(art. 3.119aa lid 3).

«De eigenwoningreserve vervalt voor zover die is toe te rekenen aan een vervreemdingssaldo eigen
woning dat drie jaar geleden is toegevoegd.»

A layer is gone from the same day and month three years later (1 March for a sale on 29 February).
No layer may be dated after `peildatum`.

Model reading on an open point: a loss lapses too, so the reserve goes up when it does: −20.000 and
then +50.000 give 30.000, and 50.000 once the loss is three years old. The Belastingdienst only says
that a loss lowers the reserve («waardoor uw eigenwoningreserve dus afneemt»). If it uses up older
gains for good, nothing comes back. -/
@[artikel "Wet IB 2001" "3.119aa lid 3"]
def reservelagenNaVerval (peildatum : Kalenderdatum) (lagen : List Reservelaag) :
    List Reservelaag :=
  lagen.filter (fun l => decide (peildatum.volgnummer < l.toegevoegdOp.volgnummer + 30000))

/-- Takes an amount off the layers in list order, from each positive layer as much as it has. A
helper of `reservelagenNeemtAf`. -/
@[modelkeuze "afboeken van lagen in lijstvolgorde: elke positieve laag zo ver als zij reikt"]
def reservelagenAfboeken : List Reservelaag → Euro → List Reservelaag
  | [], _ => []
  | l :: rest, afname =>
    let deel := min (max 0 afname) (max 0 l.bedrag)
    ⟨l.toegevoegdOp, l.bedrag - deel⟩ :: reservelagenAfboeken rest (afname - deel)

/-- The layers after a decrease of the reserve (art. 3.119aa lid 2). The total falls exactly as in
`eigenwoningreserveNeemtAf`.

Model choice where the law is silent: the oldest layers are used first. This matters only for what
lapses later under lid 3. -/
@[artikel "Wet IB 2001" "3.119aa lid 2, aanhef, met lid 3"]
def reservelagenNeemtAf (lagen : List Reservelaag) (afname : Euro) : List Reservelaag :=
  reservelagenAfboeken lagen (min (max 0 afname) (max 0 (reservelagenTotaal lagen)))

/-! ## The repayment curve: art. 3.119c lid 1 -/

/-- The longest term over which a home debt may be repaid: 360 months (art. 3.119c lid 1: «n: de
maximale looptijd van 360 maanden»). -/
@[artikel "Wet IB 2001" "3.119c lid 1 (n); 3.119a lid 1 onderdeel b en lid 6 onderdeel e"]
def maximaleLooptijd : ℕ := 360

/-- The repayment curve: the most a home debt may still be after `x` months to count as
eigenwoningschuld. It is the balance of an annuity loan (art. 3.119c lid 1).

«Aan de aflossingseis wordt voldaan indien een tot de eigenwoningschuld behorende schuld op het
toetsmoment niet meer bedraagt dan het bedrag dat per schuld volgt uit de formule:»

  B_x = B_0 × [1 − ((1 + i_m)^x − 1) / ((1 + i_m)^n − 1)]

«Bx: de maximale schuld op het toetsmoment; B0: het startbedrag van de schuld; im: de maandelijkse
rentevoet; x: het aantal verstreken gehele kalendermaanden van de looptijd; n: de maximale looptijd
van 360 maanden.»

The formula is an image in the official text, copied by eye. `i` is the monthly rate as a fraction
(`maandelijkseRentevoet`). `n` is 360, or the months left when a later schedule reuses the formula.
Assumes `n ≥ 1`, `x ≤ n` and `i > −1`; negative rates are allowed.

Model choice for a rate of 0, where the formula is 0/0 and the law is silent: equal instalments,
B_0 × (1 − x/n). That is the limit of the formula as the rate goes to 0. -/
@[artikel "Wet IB 2001" "3.119c lid 1"]
def maximaleEigenwoningschuld (b0 i : ℚ) (n x : ℕ) : Euro :=
  if i = 0 then b0 * (1 - (x : ℚ) / n)
  else b0 * (1 - ((1 + i) ^ x - 1) / ((1 + i) ^ n - 1))

/-- The repayment test: the debt is on or below the curve («niet meer […] dan», art. 3.119c lid 1).
Only the balance is tested, not each payment, so someone who repays faster passes. For a monthly
instalment paid just after the test date, see `schuldNaAflossingEersteWerkdagen`. -/
@[artikel "Wet IB 2001" "3.119c lid 1"]
abbrev voldoetAanAflossingseis (schuld b0 i : ℚ) (n x : ℕ) : Prop :=
  schuld ≤ maximaleEigenwoningschuld b0 i n x

/-- The debt that counts on the last day of a month when the instalment of that month is paid in the
first five working days of the next month: the instalment is already taken off (UR IB 2001
art. 17aa). So a December instalment paid on 2 January counts on 31 December.

«Indien de over een kalendermaand verschuldigde aflossing van een tot de eigenwoningschuld behorende
schuld in de eerste vijf werkdagen van de daaropvolgende kalendermaand wordt gedaan, wordt voor de
toepassing van de artikelen 3.119c en 3.119e van de wet het bedrag van deze schuld op de laatste dag
van de kalendermaand waarover de aflossing verschuldigd was, verminderd met die aflossing.»

`aflossing` is the repayment in that instalment, without the interest; pass 0 if it was paid later.
Which days are working days (lid 2) is left to the caller. -/
@[artikel "UR IB 2001" "17aa lid 1"]
def schuldNaAflossingEersteWerkdagen (schuld aflossing : Euro) : Euro :=
  schuld - aflossing

/-- The monthly rate for the curve: the yearly rate divided by 12.

Art. 3.119c lid 1 says only «de maandelijkse rentevoet». Model choice: this division reproduces the
figures in the decree of 24 January 2025 (BWBR0050717); converting the yearly rate with compound
interest does not. -/
@[modelkeuze "maandelijkse rentevoet = nominale jaarrente / 12; reproduceert het besluit van \
  24 januari 2025"]
def maandelijkseRentevoet (jaarrente : ℚ) : ℚ :=
  jaarrente / 12

/-- The number of whole calendar months that have passed since the debt was taken on (art. 3.119c
lid 1: «het aantal verstreken gehele kalendermaanden van de looptijd»).

The first month counted is the month of the loan if it started on the 1st, otherwise the next one.
The last month counted is the month of the test if that is its last day (31 December), otherwise the
month before. This follows every official example found: a debt of 1 February 2013 has «elf
maanden» on 31 December 2013, and one of 18 September starts «per 1 oktober van dat jaar» (Kamerstuk
33 405, nr. 3). -/
@[artikel "Wet IB 2001" "3.119c lid 1 (x)"]
def verstrekenGeheleKalendermaanden (jaarAangaan maandAangaan dagAangaan jaarToets maandToets : ℕ)
    (toetsOpLaatsteDagVanMaand : Bool) : ℕ :=
  let eersteMaand := 12 * jaarAangaan + maandAangaan + (if dagAangaan = 1 then 0 else 1)
  let laatsteMaand := 12 * jaarToets + maandToets
  (if toetsOpLaatsteDagVanMaand then laatsteMaand + 1 else laatsteMaand) - eersteMaand

/-- The part of a debt that still counts when the home is sold, the rate changes or the loan is
refinanced: the debt up to the curve. Only the part above the curve drops out (art. 3.119e lid 5).

«Voor zover een tot de eigenwoningschuld behorende schuld van de belastingplichtige op een
toetsmoment als bedoeld in artikel 3.119c, zevende lid, onderdelen b tot en met d, meer bedraagt dan
het bedrag dat volgt uit artikel 3.119a, eerste lid, onderdeel c, behoort die schuld […] niet meer
tot de eigenwoningschuld.»

Left out: the second sentence, for a home sold while payment is postponed. On 31 December the
stricter rules of `aflossingstoetsEindeJaar` apply. -/
@[artikel "Wet IB 2001" "3.119e lid 5"]
def eigenwoningschuldTotDeCurve (schuld maximaleSchuld : Euro) : Euro :=
  min schuld maximaleSchuld

/-! ## Repayment schedules over time: art. 3.119c lid 2 to 6 and 3.119d -/

/-- A repayment schedule: the start amount, the monthly rate and the term that the curve of
art. 3.119c lid 1 needs. A rate change, a refinancing, new terms after payment problems and a move
each start a new schedule, and its months are counted from that moment. -/
@[artikel "Wet IB 2001" "3.119c lid 1 (B0, im, n)"]
structure Aflossingsschema where
  /-- «B0: het startbedrag van de schuld». -/
  startbedrag : Euro
  /-- «im: de maandelijkse rentevoet». -/
  rentevoet : ℚ
  /-- n: the longest term in months from the start of this schedule, 360 for a new debt. -/
  looptijd : ℕ
  deriving DecidableEq

attribute [artikel "Wet IB 2001" "3.119c lid 1 (B0)"] Aflossingsschema.startbedrag
attribute [artikel "Wet IB 2001" "3.119c lid 1 (im)"] Aflossingsschema.rentevoet
attribute [artikel "Wet IB 2001" "3.119c lid 1 (n)"] Aflossingsschema.looptijd
attribute [modelkeuze "afgeleide gelijkheidstoets, nodig voor de rekentests"]
  instDecidableEqAflossingsschema instDecidableEqAflossingsschema.decEq

/-- The curve of a schedule after `x` whole months (art. 3.119c lid 1). -/
@[artikel "Wet IB 2001" "3.119c lid 1"]
def Aflossingsschema.maximaleSchuld (s : Aflossingsschema) (x : ℕ) : Euro :=
  maximaleEigenwoningschuld s.startbedrag s.rentevoet s.looptijd x

/-- The schedule after the interest rate changes: it starts again from the debt at that moment, with
the months that are left (art. 3.119c lid 2).

«a. onder B0 wordt verstaan: de omvang van de schuld op het moment direct voorafgaand aan de
wijziging van de maandelijkse rentevoet; b. onder im wordt verstaan: de nieuwe maandelijkse
rentevoet; […] d. onder n wordt verstaan: de nog resterende maximale looptijd van de oorspronkelijke
looptijd van de schuld in gehele kalendermaanden op het moment direct voorafgaand aan de wijziging
van de maandelijkse rentevoet.»

`x` is the number of months of `s` that have passed and `schuld` the debt at that moment. The part
of the debt above the curve drops out first (art. 3.119e lid 5). -/
@[artikel "Wet IB 2001" "3.119c lid 2, met lid 7 onderdeel c en 3.119e lid 5"]
def aflossingsschemaNaRentewijziging (s : Aflossingsschema) (x : ℕ) (schuld : Euro)
    (nieuweRentevoet : ℚ) : Aflossingsschema :=
  ⟨eigenwoningschuldTotDeCurve schuld (s.maximaleSchuld x), nieuweRentevoet, s.looptijd - x⟩

/-- The new schedule agreed with the lender after payment problems: it starts from the whole debt,
arrears included, and spreads it over the months that are left (art. 3.119e lid 2 a and lid 3).

Lid 2 a: «B0: de hoogte van de schuld ter zake waarvan sprake is van onvoldoende
betalingscapaciteit, op 31 december van het kalenderjaar volgend op het kalenderjaar waarin de
aflossingsachterstand is ontstaan; im: de nieuwe maandelijkse rentevoet; […] n: de nog resterende
maximale looptijd van de oorspronkelijke looptijd van de schuld in gehele kalendermaanden op 31
december […]». Lid 3 uses the moment just before the new schedule is agreed.

`x` is the number of months of `s` that have passed at that moment, `schuld` the debt then. -/
@[artikel "Wet IB 2001" "3.119e lid 2 onderdeel a en lid 3"]
def aflossingsschemaNaBetalingsproblemen (s : Aflossingsschema) (x : ℕ) (schuld : Euro)
    (nieuweRentevoet : ℚ) : Aflossingsschema :=
  ⟨schuld, nieuweRentevoet, s.looptijd - x⟩

/-- An amount of home debt with the months that are left to repay it. Used for debts that have just
ended and for the parts of an aflossingsstand. -/
@[modelkeuze "een schuld of schulddeel: het bedrag dat telt en de resterende maximale looptijd"]
structure Schulddeel where
  /-- The amount. -/
  bedrag : Euro
  /-- The months that are left. -/
  resterendeLooptijd : ℕ
  deriving DecidableEq

attribute [modelkeuze "schulddeel: bedrag"] Schulddeel.bedrag
attribute [modelkeuze "schulddeel: resterende maximale looptijd"] Schulddeel.resterendeLooptijd
attribute [modelkeuze "afgeleide gelijkheidstoets, nodig voor de rekentests"]
  instDecidableEqSchulddeel instDecidableEqSchulddeel.decEq

/-- What is left of a debt when the home is sold or the loan is refinanced: the amount up to the
curve and the remaining months.

Art. 3.119c lid 3: «a. onder B0 wordt verstaan: de laatste omvang van de voorgaande schuld […] d.
onder n wordt verstaan: de nog resterende maximale looptijd […] van de voorgaande schuld in maanden
op het laatste moment dat deze schuld bestond»; art. 3.119d lid 1: «het bedrag en de stand van de
resterende looptijd in maanden». -/
@[artikel "Wet IB 2001" "3.119c lid 3 a en d, lid 7 b en d; 3.119d lid 1; 3.119e lid 5"]
def schulddeelOpToetsmoment (s : Aflossingsschema) (x : ℕ) (schuld : Euro) : Schulddeel :=
  ⟨eigenwoningschuldTotDeCurve schuld (s.maximaleSchuld x), s.looptijd - x⟩

/-- The aflossingsstand: the old home debt and its remaining months, kept after a sale for a later
home (art. 3.119d lid 1). A list, because the old debts can have different remaining months. Those
months do not run on while there is no home debt. -/
@[artikel "Wet IB 2001" "3.119d lid 1"]
abbrev Aflossingsstand := List Schulddeel

/-- The total amount of a list of debt parts. -/
@[modelkeuze "som van de bedragen van schulddelen"]
def schulddelenTotaal (delen : List Schulddeel) : Euro :=
  (delen.map Schulddeel.bedrag).sum

/-- The debt parts sorted by remaining months, shortest first (art. 3.119c lid 5: «eerst de schuld
met de kortste resterende maximale looptijd in aanmerking genomen»). -/
@[artikel "Wet IB 2001" "3.119c lid 5"]
def kortsteLooptijdEerst (delen : List Schulddeel) : List Schulddeel :=
  delen.insertionSort (fun a b => a.resterendeLooptijd ≤ b.resterendeLooptijd)

/-- Divides an amount over debt parts in list order, to each part as much as it can take. Returns
the parts that were used and what is left of every part. A helper of `nieuweEigenwoningschuld`. -/
@[modelkeuze "toerekening van een bedrag aan schulddelen in lijstvolgorde"]
def schuldToerekenen : List Schulddeel → Euro → List Schulddeel × List Schulddeel
  | [], _ => ([], [])
  | d :: ds, bedrag =>
    let deel := min (max 0 bedrag) d.bedrag
    let rest := schuldToerekenen ds (bedrag - deel)
    (⟨deel, d.resterendeLooptijd⟩ :: rest.1, ⟨d.bedrag - deel, d.resterendeLooptijd⟩ :: rest.2)

/-- The repayment schedules of a new home debt after a move or a refinancing, and the
aflossingsstand that is left (art. 3.119c lid 3, 5 and 6, art. 3.119d lid 1 to 3).

1. The new debt first takes over the debts that just ended (`voorgaand`), with their remaining
   months.
2. What is above that takes over the aflossingsstand (`stand`), with its remaining months.
3. The rest gets a fresh 360 months.

After a sale (`vervreemding`), the part of the old debts that was not taken over joins the
aflossingsstand. Example (Kamerstuk 33 405, nr. 3, example 4): an old debt of 100.000 with 21 years
left, an aflossingsstand of 70.000 with 25 years left and a new debt of 200.000 give three
schedules: 100.000 over 21 years, 70.000 over 25 years and 30.000 over 30 years.

Art. 3.119c lid 3: «[…] wordt de formule in het eerste lid per schuld als volgt toegepast: a. onder
B0 wordt verstaan: de laatste omvang van de voorgaande schuld, dan wel indien het bedrag van de
nieuwe schuld lager is, dit lagere bedrag; […] d. onder n wordt verstaan: de nog resterende maximale
looptijd […] van de voorgaande schuld […]». Art. 3.119d lid 2: «a. onder B0 wordt verstaan: het
bedrag van de aflossingsstand, dan wel indien het bedrag van de nieuwe schuld lager is, dit lagere
bedrag, en b. onder n wordt verstaan: de resterende looptijd in maanden van de aflossingsstand.»
Art. 3.119c lid 6, for what exceeds both: «waarbij onder n wordt verstaan: de maximale looptijd van
360 maanden». Art. 3.119d lid 3: «Indien er sprake is van een gedeeltelijke toepassing van het
bedrag van de aflossingsstand, blijft de aflossingsstand behouden voor het resterende bedrag».

Model simplification: one new debt at one rate, and no negative amounts. Model choices where
art. 3.119d is silent: the aflossingsstand is also used shortest term first, and after a sale the
old debts with the longest terms are the ones kept. -/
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

/-- Where a home debt stands under the arrears rules at the start of a calendar year. Y is the year
in which the debt was first above the curve on 31 December. -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 4"]
inductive Aflossingsstatus where
  /-- No arrears, or a new schedule was agreed. -/
  | opSchema
  /-- Year Y+1, in which the arrears can still be made up (lid 1). -/
  | inhaaljaar
  /-- Year Y+2, after an unintended mistake: the debt must be back on the curve by the end of it
  (lid 2 b). -/
  | herstelFout
  /-- Year Y+`jaar` (2, 3 or 4) of postponed payment: a new schedule must be agreed by the end of
  Y+4 (lid 3). -/
  | betalingsuitstel (jaar : ℕ)
  /-- The debt is no longer eigenwoningschuld (lid 4, or lid 1 second sentence). -/
  | geenEigenwoningschuld

/-- The facts about one home debt on 31 December of a year: the debt, the curve, and which excuses
of art. 3.119e apply (none by default). -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 3"]
structure Eindejaarstoets where
  /-- The debt on 31 December. If the December instalment is paid in the first five working days of
  January, take it off already (`schuldNaAflossingEersteWerkdagen`, UR IB 2001 art. 17aa). -/
  schuld : Euro
  /-- The curve at that moment, from the schedule in force. -/
  maximaleSchuld : Euro
  /-- The arrears occur «vaker dan incidenteel» (lid 1, second sentence). -/
  vakerDanIncidenteel : Bool := false
  /-- The debtor could not pay, and a new schedule is agreed from 1 January of year Y+2 (lid 2 a).
  -/
  betalingscapaciteitNieuwSchema : Bool := false
  /-- The arrears come from an unintended mistake in the payment or its calculation (lid 2 b). -/
  onbedoeldeFout : Bool := false
  /-- The debtor could not meet a new schedule either, and the lender agrees to postpone payment
  (lid 3, first sentence). -/
  betalingsuitstel : Bool := false
  /-- A new schedule is agreed by this 31 December, after postponement (lid 3, second sentence). -/
  nieuwSchemaNaUitstel : Bool := false

attribute [artikel "Wet IB 2001" "3.119e lid 1, eerste volzin"] Eindejaarstoets.schuld
  Eindejaarstoets.maximaleSchuld
attribute [artikel "Wet IB 2001" "3.119e lid 1, tweede volzin"] Eindejaarstoets.vakerDanIncidenteel
attribute [artikel "Wet IB 2001" "3.119e lid 2 onderdeel a"]
  Eindejaarstoets.betalingscapaciteitNieuwSchema
attribute [artikel "Wet IB 2001" "3.119e lid 2 onderdeel b"] Eindejaarstoets.onbedoeldeFout
attribute [artikel "Wet IB 2001" "3.119e lid 3, eerste volzin"] Eindejaarstoets.betalingsuitstel
attribute [artikel "Wet IB 2001" "3.119e lid 3, tweede volzin"] Eindejaarstoets.nieuwSchemaNaUitstel

/-- One year of the arrears rules: does the whole debt count as eigenwoningschuld this year, and
where does it stand next year (art. 3.119e lid 1 to 4)?

On or below the curve on 31 December, a debt that is not out yet counts and is back on schedule.
Above the curve:

| status this year | condition | counts this year | status next year |
|---|---|---|---|
| on schedule | arrears more than incidental | yes | out |
| on schedule | otherwise | yes | year to catch up |
| year to catch up | new schedule agreed (lid 2 a) | yes | on schedule |
| year to catch up | payment postponed (lid 3) | yes | postponed, year Y+2 |
| year to catch up | unintended mistake (lid 2 b) | yes | year to repair it |
| year to catch up | no excuse | yes | out |
| year to repair a mistake | | no | out |
| postponed | new schedule agreed | yes | on schedule |
| postponed, before Y+4 | no new schedule | yes | postponed, one year on |
| postponed, Y+4 | no new schedule | no | out |
| out | | no | out |

Lid 1: «Indien een tot de eigenwoningschuld behorende schuld […] meer bedraagt dan het bedrag dat
volgt uit artikel 3.119a, eerste lid, onderdeel c, (de aflossingsachterstand) blijft die schuld
behoren tot de eigenwoningschuld, indien die schuld op 31 december van het daaropvolgende
kalenderjaar niet meer bedraagt dan het bedrag dat volgt uit artikel 3.119a, eerste lid, onderdeel
c, voor dat moment. De eerste volzin geldt niet indien de aflossingsachterstand vaker dan
incidenteel voorkomt.» Lid 4: «Indien het tweede lid of het derde lid er niet toe leidt dat de
schuld […] toch tot de eigenwoningschuld blijft behoren, behoort die schuld per 1 januari van het
tweede kalenderjaar […], onderscheidenlijk per 1 januari van het vierde kalenderjaar volgend op het
kalenderjaar waarin aflossingsachterstand is ontstaan, niet tot de eigenwoningschuld.»

Model choices:
* a debt that is back on its curve during postponement needs no new schedule. Lid 3 does not mention
  the case; the explanatory memorandum (Kamerstuk 33 405, nr. 3) lets the debt drop out only if «de
  schuld te hoog is en geen nieuw ten minste annuïtair aflossingsschema is berekend»;
* arrears that are more than incidental end the eigenwoningschuld on the next 1 January;
* if several excuses apply at once, the order is that of the table.

Not modelled: a debt that is out can count again as a new debt once it meets the conditions again
(art. 3.119c lid 8; the Belastingdienst: «Als u weer voldoet aan de aflossingsvoorwaarden dan kan u
de hypotheekschuld weer als eigenwoningschuld aanmerken»). So for the years after a debt dropped out
the model can be too strict. After a new schedule the caller passes the curve of
`aflossingsschemaNaBetalingsproblemen`. -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 4"]
def aflossingstoetsEindeJaar (status : Aflossingsstatus) (t : Eindejaarstoets) :
    Bool × Aflossingsstatus :=
  match status, decide (t.schuld ≤ t.maximaleSchuld) with
  | .geenEigenwoningschuld, _ => (false, .geenEigenwoningschuld)
  | _, true => (true, .opSchema)
  | .opSchema, false =>
    if t.vakerDanIncidenteel then (true, .geenEigenwoningschuld) else (true, .inhaaljaar)
  | .inhaaljaar, false =>
    if t.betalingscapaciteitNieuwSchema then (true, .opSchema)
    else if t.betalingsuitstel then (true, .betalingsuitstel 2)
    else if t.onbedoeldeFout then (true, .herstelFout)
    else (true, .geenEigenwoningschuld)
  | .herstelFout, false => (false, .geenEigenwoningschuld)
  | .betalingsuitstel jaar, false =>
    if t.nieuwSchemaNaUitstel then (true, .opSchema)
    else if jaar < 4 then (true, .betalingsuitstel (jaar + 1))
    else (false, .geenEigenwoningschuld)

/-- Year by year, whether the debt counts as eigenwoningschuld, from the status at the start and the
facts of each 31 December (art. 3.119e lid 1 to 4). -/
@[artikel "Wet IB 2001" "3.119e lid 1 tot en met 4"]
def behoortTotEigenwoningschuldPerJaar : Aflossingsstatus → List Eindejaarstoets → List Bool
  | _, [] => []
  | status, t :: ts =>
    (aflossingstoetsEindeJaar status t).1 ::
      behoortTotEigenwoningschuldPerJaar (aflossingstoetsEindeJaar status t).2 ts

/-- Year by year, the deductible interest on one debt: all interest of a year in which the debt
counts, otherwise nothing (art. 3.120 lid 1 a: «de renten van schulden die behoren tot de
eigenwoningschuld»). Each year pairs the facts of 31 December with the interest of that year. -/
@[artikel "Wet IB 2001" "3.120 lid 1 onderdeel a, met 3.119e lid 1 tot en met 4"]
def aftrekbareRentePerJaar : Aflossingsstatus → List (Eindejaarstoets × Euro) → List Euro
  | _, [] => []
  | status, (t, rente) :: rest =>
    (if (aflossingstoetsEindeJaar status t).1 then rente else 0) ::
      aftrekbareRentePerJaar (aflossingstoetsEindeJaar status t).2 rest

/-! ## Helpers for the theorem files

Facts used by both `NlTax.Theorems.EigenWoning` and `NlTax.Theorems.Eigenwoningschuld`. -/

/-- The 2026 forfait is never negative. -/
lemma forfait_nonneg (w : Euro) : 0 ≤ eigenwoningforfait p2026 w := by
  unfold eigenwoningforfait
  split_ifs <;> norm_num [p2026, pct, voorZoverMeerDan] at * <;>
    linarith [le_max_left (0 : ℚ) (w - 1350000)]

/-- While the costs stay at or below the forfait, the home adds `(1 − Hillen percentage) ×
(forfait − costs)` to box 1 income. -/
lemma saldo_hillen_zone_param (p : Parameters) (woz k : Euro)
    (hk : k ≤ eigenwoningforfait p woz) :
    saldoEigenWoning p woz k = (1 - p.hillenPct) * (eigenwoningforfait p woz - k) := by
  unfold saldoEigenWoning belastbareInkomstenEigenWoning belastbareInkomsten
    aftrekGeenOfGeringeEigenwoningschuld voorZoverMeerDan
  rw [max_eq_right (by linarith)]
  ring

/-- Once the costs reach the forfait, the home adds forfait minus costs: there is no Hillen
deduction. -/
lemma saldo_above_forfait_param (p : Parameters) (woz k : Euro)
    (hk : eigenwoningforfait p woz ≤ k) :
    saldoEigenWoning p woz k = eigenwoningforfait p woz - k := by
  unfold saldoEigenWoning belastbareInkomstenEigenWoning belastbareInkomsten
    aftrekGeenOfGeringeEigenwoningschuld voorZoverMeerDan
  rw [max_eq_left (by linarith)]
  ring

/-- At the start the curve is the start amount, at any rate. -/
lemma maximaleEigenwoningschuld_start (b0 i : ℚ) (n : ℕ) :
    maximaleEigenwoningschuld b0 i n 0 = b0 := by
  unfold maximaleEigenwoningschuld
  split_ifs <;> simp

/-- The curve as one formula for every rate, zero included: `b0 × (1 − S_x / S_n)` with
`S_m = ∑_{j<m} (1 + i)^j`, because `(1 + i)^m − 1 = i × S_m`. -/
lemma maximaleEigenwoningschuld_meetkundig (b0 i : ℚ) (n x : ℕ) :
    maximaleEigenwoningschuld b0 i n x =
      b0 * (1 - (∑ j ∈ Finset.range x, (1 + i) ^ j) / (∑ j ∈ Finset.range n, (1 + i) ^ j)) := by
  unfold maximaleEigenwoningschuld
  split_ifs with h
  · subst h; simp
  · rw [← geom_sum_mul (1 + i) x, ← geom_sum_mul (1 + i) n, add_sub_cancel_left,
      mul_div_mul_right _ _ h]

/-- The sum `S_n` above is positive for a rate above −100% and at least one month. -/
lemma geom_sum_rate_pos (i : ℚ) (hi : -1 < i) (n : ℕ) (hn : n ≠ 0) :
    0 < ∑ j ∈ Finset.range n, (1 + i) ^ j :=
  Finset.sum_pos (fun j _ => pow_pos (by linarith) j) (Finset.nonempty_range_iff.mpr hn)

end NlTax.EigenWoning
