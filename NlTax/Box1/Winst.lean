import NlTax.Box1.Tarief
import NlTax.Box1.Verliezen

/-!
# Business profit in box 1: from winst to belastbare winst (afdeling 3.2 and 3.4 Wet IB 2001)

In this file
* `Parameters` with `p2026` and `p2025` (all law), and the KIA tables of 2022 to 2026.
* `Ondernemer`: the facts of one person and one year. `winst` is the profit of all his businesses
  together (art. 3.75), after the investment deductions and before the ondernemersaftrek.
* The urencriterium (art. 3.6) and the five parts of the ondernemersaftrek (art. 3.74):
  zelfstandigenaftrek with the unused part of earlier years (art. 3.76), S&O-aftrek (3.77),
  meewerkaftrek (3.78), startersaftrek bij arbeidsongeschiktheid (3.78a), stakingsaftrek (3.79).
* The MKB-winstvrijstelling (art. 3.79a) and the belastbare winst (art. 3.2, 3.3).
* Making assets available to an own company or a relative: the terbeschikkingstellingsvrijstelling
  (art. 3.99b) and the belastbaar resultaat (art. 3.90).
* What these deductions mean for the rate correction of art. 2.10 lid 3
  (`grondslagverminderendePosten`).
* The investment deductions KIA, EIA and MIA (art. 3.41 to 3.45), what is taken back at a sale
  (art. 3.47), and the compulsory release of an old oudedagsreserve (art. 10a.29).

Order for one person and one year
1. `winst` = profit - KIA - EIA - MIA + desinvesteringsbijtelling + release of the oudedagsreserve;
2. minus the `ondernemersaftrek`, a plain sum: no part depends on another part;
3. minus the `mkbWinstvrijstelling` over what is left, with its sign;
4. plus the winst as medegerechtigde, which gets neither of the two.
The arbeidsinkomen for the credits uses `winst` itself, before steps 2 and 3 (art. 8.1 lid 1 e).

Left out (the caller passes values that already reflect them)
* The profit itself: goed koopmansgebruik (art. 3.25), the limits on costs (3.14 to 3.18),
  private use of a home or car (3.19 to 3.20a), depreciation (3.30 to 3.39), reserves (3.53 to
  3.54a), exempt profit (3.11 to 3.13), tonnage tax (3.22).
* Facts: who is an ondernemer (art. 3.4, 3.5), which hours and assets count, declarations and
  deadlines of the RVO, the share of a partner in a joint business.
* Passing a business on without tax (art. 3.59 to 3.65), non-residents, double-tax relief.
* Rooms let to lodgers (art. 3.97) and lucratief belang (art. 3.92b, 3.95b).

Open legal questions (the docstring named gives the choice made)
* Meewerkaftrek over a negative profit (`meewerkaftrek`).
* Whether a year of set-off may be skipped (`verhogingUitTegoed`).
* The threshold of art. 3.47: of which year, and over which goods (`desinvesteringsbijtelling`).
* A negative ondernemingsvermogen (`verplichteAfnemingOudedagsreserve`).
* Hours that art. 3.6 lid 2 excludes, in the test of more than half (`haaltUren`).
* Whether a medegerechtigde gets the KIA (art. 3.41 says «de belastingplichtige»): not modelled.

Notes
* Adopted on 15 December 2026, not seen in the Staatsblad on 19 December 2026: startersaftrek € 10
  in 2027 and none from 2028 (Kamerstuk 37 022), and a lower meewerkaftrek and stakingsaftrek from a
  date still to be set (Kamerstuk 37 024). The zelfstandigenaftrek of 2027, € 900, is published law
  (Stb. 2022, 532, art. V).
* The law has no rounding rule here; every amount is exact.
-/

namespace NlTax.Winst

open NlTax
open NlTax.Box1.Verliezen (Jaarbedrag som restantPerJaar)

/-! ## Parameters

Amounts and percentages are parameters. The hours (1225, 800, 500) and the 50% of art. 3.76 lid 4
are the same in every year and stand in the rules themselves. -/

/-- The table of the kleinschaligheidsinvesteringsaftrek for one year (art. 3.41 lid 2). -/
@[artikel "Wet IB 2001" "3.41 lid 2"]
structure KiaTabel where
  /-- Up to and including this total there is no KIA (2026: 2.900). -/
  ondergrens : Euro
  /-- Up to here the KIA is a percentage of the total (2026: 71.683). -/
  eindePercentage : Euro
  /-- Up to here the KIA is the fixed amount; above it the fixed amount shrinks (2026: 132.746). -/
  beginAfbouw : Euro
  /-- Above this total there is no KIA (2026: 398.236). -/
  bovengrens : Euro
  /-- The percentage of the second row (28%). -/
  percentage : ℚ
  /-- The fixed amount of the third and fourth row (2026: 20.072). -/
  vastBedrag : Euro
  /-- The percentage of the reduction in the fourth row (7,56%). -/
  afbouwpercentage : ℚ

attribute [artikel "Wet IB 2001" "3.41 lid 2"] KiaTabel.ondergrens KiaTabel.eindePercentage
  KiaTabel.beginAfbouw KiaTabel.bovengrens KiaTabel.percentage KiaTabel.vastBedrag
  KiaTabel.afbouwpercentage

/-- «€ 20.072 verminderd met 7,56% van het gedeelte van het investeringsbedrag dat de € 132.746 te
boven gaat», between € 132.746 and € 398.236. -/
@[artikel "Wet IB 2001" "3.41 lid 2 (tekst per 2026-01-01)"]
def kia2026 : KiaTabel where
  ondergrens := 2900
  eindePercentage := 71683
  beginAfbouw := 132746
  bovengrens := 398236
  percentage := pct 28
  vastBedrag := 20072
  afbouwpercentage := pct 7.56

/-- The table of 2025. This one and the older ones are still needed: a good sold in 2026 is taken
back at the percentage of the year in which it was bought (art. 3.47, 3.51). -/
@[artikel "Wet IB 2001" "3.41 lid 2 (tekst per 2025-01-01)"]
def kia2025 : KiaTabel where
  ondergrens := 2900
  eindePercentage := 70602
  beginAfbouw := 130744
  bovengrens := 392230
  percentage := pct 28
  vastBedrag := 19769
  afbouwpercentage := pct 7.56

/-- The table of 2024. -/
@[artikel "Wet IB 2001" "3.41 lid 2 (tekst per 2024-01-01)"]
def kia2024 : KiaTabel where
  ondergrens := 2800
  eindePercentage := 69765
  beginAfbouw := 129194
  bovengrens := 387580
  percentage := pct 28
  vastBedrag := 19535
  afbouwpercentage := pct 7.56

/-- The table of 2023. -/
@[artikel "Wet IB 2001" "3.41 lid 2 (tekst per 2023-01-01)"]
def kia2023 : KiaTabel where
  ondergrens := 2600
  eindePercentage := 63716
  beginAfbouw := 117991
  bovengrens := 353973
  percentage := pct 28
  vastBedrag := 17841
  afbouwpercentage := pct 7.56

/-- The table of 2022. -/
@[artikel "Wet IB 2001" "3.41 lid 2 (tekst per 2022-12-31)"]
def kia2022 : KiaTabel where
  ondergrens := 2400
  eindePercentage := 59939
  beginAfbouw := 110998
  bovengrens := 332994
  percentage := pct 28
  vastBedrag := 16784
  afbouwpercentage := pct 7.56

/-- The figures of one year. -/
@[artikel "Wet IB 2001" "3.41 tot en met 3.47, 3.76 tot en met 3.79a, 3.99b"]
structure Parameters where
  /-- The calendar year. -/
  jaar : ℕ
  /-- Zelfstandigenaftrek (2026: 1.200). -/
  zelfstandigenaftrek : Euro
  /-- The increase for starters, known as the startersaftrek (2.123). -/
  startersaftrek : Euro
  /-- S&O-aftrek (2026: 15.979). -/
  soAftrek : Euro
  /-- The increase of the S&O-aftrek for starters (2026: 7.996). -/
  soAftrekStarter : Euro
  /-- Meewerkaftrek from 525 partner hours (1,25%). -/
  meewerk525 : ℚ
  /-- Meewerkaftrek from 875 partner hours (2%). -/
  meewerk875 : ℚ
  /-- Meewerkaftrek from 1225 partner hours (3%). -/
  meewerk1225 : ℚ
  /-- Meewerkaftrek from 1750 partner hours (4%). -/
  meewerk1750 : ℚ
  /-- Startersaftrek bij arbeidsongeschiktheid, first time in six years (12.000). -/
  arbeidsongeschiktEersteKeer : Euro
  /-- The same, second time (8.000). -/
  arbeidsongeschiktTweedeKeer : Euro
  /-- The same, third time (4.000). -/
  arbeidsongeschiktDerdeKeer : Euro
  /-- The maximum of the stakingsaftrek over a whole life (3.630). -/
  stakingsaftrekMaximum : Euro
  /-- MKB-winstvrijstelling (12,7%). -/
  mkbPercentage : ℚ
  /-- Terbeschikkingstellingsvrijstelling (12%). -/
  tbsPercentage : ℚ
  /-- The KIA table. -/
  kia : KiaTabel
  /-- The smallest investment in one asset that counts for the KIA (450). -/
  kiaMinimumPerMiddel : Euro
  /-- The smallest investment in one asset that counts for the EIA and MIA (2.500). -/
  eiaMiaMinimumPerMiddel : Euro
  /-- Energie-investeringsaftrek (40%). -/
  eiaPercentage : ℚ
  /-- The most that counts for the EIA per business (2026: 153.000.000). -/
  eiaMaximum : Euro
  /-- The most that counts for the EIA per person over all businesses; new in 2026. -/
  eiaTotaalMaximum : Option Euro
  /-- Milieu-investeringsaftrek, category I (45%). -/
  miaPercentageI : ℚ
  /-- Milieu-investeringsaftrek, category II (36%). -/
  miaPercentageII : ℚ
  /-- Milieu-investeringsaftrek, category III (27%). -/
  miaPercentageIII : ℚ
  /-- The most that counts for the MIA per person, year and asset (25.000.000). -/
  miaMaximum : Euro
  /-- Sales of goods up to and including this total are not taken back (2.900). -/
  desinvesteringsdrempel : Euro

attribute [modelkeuze "het kalenderjaar waarvoor de cijfers gelden"] Parameters.jaar
attribute [artikel "Wet IB 2001" "3.76 lid 2"] Parameters.zelfstandigenaftrek
attribute [artikel "Wet IB 2001" "3.76 lid 3"] Parameters.startersaftrek
attribute [artikel "Wet IB 2001" "3.77 lid 1"] Parameters.soAftrek
attribute [artikel "Wet IB 2001" "3.77 lid 2"] Parameters.soAftrekStarter
attribute [artikel "Wet IB 2001" "3.78 lid 2"] Parameters.meewerk525 Parameters.meewerk875
  Parameters.meewerk1225 Parameters.meewerk1750
attribute [artikel "Wet IB 2001" "3.78a lid 4"] Parameters.arbeidsongeschiktEersteKeer
  Parameters.arbeidsongeschiktTweedeKeer Parameters.arbeidsongeschiktDerdeKeer
attribute [artikel "Wet IB 2001" "3.79 lid 2 en 4"] Parameters.stakingsaftrekMaximum
attribute [artikel "Wet IB 2001" "3.79a"] Parameters.mkbPercentage
attribute [artikel "Wet IB 2001" "3.99b lid 2"] Parameters.tbsPercentage
attribute [artikel "Wet IB 2001" "3.41 lid 2"] Parameters.kia
attribute [artikel "Wet IB 2001" "3.45 lid 2 b"] Parameters.kiaMinimumPerMiddel
attribute [artikel "Wet IB 2001" "3.45 lid 4 b"] Parameters.eiaMiaMinimumPerMiddel
attribute [artikel "Wet IB 2001" "3.42 lid 3"] Parameters.eiaPercentage
attribute [artikel "Wet IB 2001" "3.42 lid 4 a en b"] Parameters.eiaMaximum
attribute [artikel "Wet IB 2001" "3.42 lid 4 aanhef"] Parameters.eiaTotaalMaximum
attribute [artikel "Wet IB 2001" "3.42a lid 3"] Parameters.miaPercentageI
  Parameters.miaPercentageII Parameters.miaPercentageIII
attribute [artikel "Aanwijzingsregeling milieu-investeringen 2009" "3 lid 1"] Parameters.miaMaximum
attribute [artikel "Wet IB 2001" "3.47 lid 1"] Parameters.desinvesteringsdrempel

/-- The figures in force on 1 January 2026 (Stcrt. 2025, 40487; Stb. 2022, 532 for the
zelfstandigenaftrek). -/
@[artikel "Wet IB 2001" "3.41 tot en met 3.47, 3.76 tot en met 3.79a, 3.99b (per 2026-01-01)"]
def p2026 : Parameters where
  jaar := 2026
  zelfstandigenaftrek := 1200
  startersaftrek := 2123
  soAftrek := 15979
  soAftrekStarter := 7996
  meewerk525 := pct 1.25
  meewerk875 := pct 2
  meewerk1225 := pct 3
  meewerk1750 := pct 4
  arbeidsongeschiktEersteKeer := 12000
  arbeidsongeschiktTweedeKeer := 8000
  arbeidsongeschiktDerdeKeer := 4000
  stakingsaftrekMaximum := 3630
  mkbPercentage := pct 12.7
  tbsPercentage := pct 12
  kia := kia2026
  kiaMinimumPerMiddel := 450
  eiaMiaMinimumPerMiddel := 2500
  eiaPercentage := pct 40
  eiaMaximum := 153000000
  eiaTotaalMaximum := some 153000000
  miaPercentageI := pct 45
  miaPercentageII := pct 36
  miaPercentageIII := pct 27
  miaMaximum := 25000000
  desinvesteringsdrempel := 2900

/-- The figures in force on 1 January 2025 (Stcrt. 2024, 38492), where they differ from 2026. The
EIA had no maximum per person yet, only the one per business. -/
@[artikel "Wet IB 2001" "3.41 tot en met 3.47, 3.76 tot en met 3.79a, 3.99b (per 2025-01-01)"]
def p2025 : Parameters :=
  { p2026 with
    jaar := 2025
    zelfstandigenaftrek := 2470
    soAftrek := 15738
    soAftrekStarter := 7875
    kia := kia2025
    eiaMaximum := 151000000
    eiaTotaalMaximum := none }

/-! ## The facts of one person and one year -/

/-- One ondernemer in one calendar year. Several businesses count as one.

Art. 3.75: «Voor de toepassing van deze paragraaf en de daarop rustende bepalingen wordt onder een
onderneming mede verstaan: de gezamenlijke ondernemingen.»
Fields with a default can be left out when they do not apply. -/
@[artikel "Wet IB 2001" "3.6, 3.75 tot en met 3.79"]
structure Ondernemer where
  /-- The winst as ondernemer from all businesses (art. 3.76 lid 10), before the ondernemersaftrek.
  A loss is negative. It includes profit from ending a business. -/
  winst : Euro
  /-- Hours spent in the year on the own businesses, without the hours that art. 3.6 lid 2 excludes
  (such as mainly supporting work in an unusual partnership with relatives) and with the hours
  missed in the weeks of pregnancy leave (lid 5). -/
  uren : ℚ
  /-- Hours spent on a job or on other work (afdeling 3.3 and 3.4). -/
  overigeUren : ℚ := 0
  /-- «in een of meer van de vijf voorafgaande kalenderjaren geen ondernemer» -/
  onlangsBegonnen : Bool := false
  /-- The AOW age is reached at the start of the year. -/
  aowBijBegin : Bool := false
  /-- In how many of the five years before the zelfstandigenaftrek was applied. A year in which it
  was nil only because there was no profit counts too (art. 3.76 lid 5). -/
  keerZelfstandigenaftrek : ℕ := 0
  /-- He continues a former bv without tax (art. 14c Wet Vpb 1969), begun in this year or the five
  years before. -/
  geruislozeTerugkeer : Bool := false
  /-- The zelfstandigenaftrek of earlier years that is not used yet, oldest year first. -/
  tegoed : List Jaarbedrag := []
  /-- Own hours on research named in an S&O-verklaring. -/
  soUren : ℚ := 0
  /-- For how many of the five years before he got an S&O-verklaring. -/
  jarenSoVerklaring : ℕ := 0
  /-- Hours the partner worked in the businesses without any payment. -/
  urenPartner : ℚ := 0
  /-- The profit that counts for the meewerkaftrek; see `meewerkwinst`. -/
  winstMetPartner : Euro := 0
  /-- He is entitled to a disability benefit (art. 3.78a lid 2) or to Wajong support. -/
  arbeidsongeschikt : Bool := false
  /-- In how many of the five years before the startersaftrek bij arbeidsongeschiktheid was
  applied. -/
  keerArbeidsongeschikt : ℕ := 0
  /-- The part of `winst` made with or by ending one or more whole businesses. Art. 10a.29 lid 7
  adds the release of an old oudedagsreserve after a roll-over that would otherwise have been the
  end of a whole business. -/
  stakingswinst : Euro := 0
  /-- The stakingsaftrek enjoyed in all earlier years together. -/
  eerdereStakingsaftrek : Euro := 0
  /-- Winst that is not enjoyed as ondernemer: as medegerechtigde, such as a limited partner, or as
  lender (art. 3.3 lid 1). It is not part of `winst`. -/
  winstMedegerechtigde : Euro := 0

attribute [artikel "Wet IB 2001" "3.8, 3.76 lid 10"] Ondernemer.winst
attribute [artikel "Wet IB 2001" "3.6 lid 1, 2 en 5"] Ondernemer.uren
attribute [artikel "Wet IB 2001" "3.6 lid 1 a"] Ondernemer.overigeUren
attribute [artikel "Wet IB 2001" "3.6 lid 1 b, 3.76 lid 3, 3.77 lid 2, 3.78a lid 1"]
  Ondernemer.onlangsBegonnen
attribute [artikel "Wet IB 2001" "3.76 lid 2 en 4, 3.78a lid 1"] Ondernemer.aowBijBegin
attribute [artikel "Wet IB 2001" "3.76 lid 3 en 5"] Ondernemer.keerZelfstandigenaftrek
attribute [artikel "Wet IB 2001" "3.76 lid 3, 3.77 lid 2, 3.78a lid 1"]
  Ondernemer.geruislozeTerugkeer
attribute [artikel "Wet IB 2001" "3.76 lid 5 en 7"] Ondernemer.tegoed
attribute [artikel "Wet IB 2001" "3.77 lid 1 en 3"] Ondernemer.soUren
attribute [artikel "Wet IB 2001" "3.77 lid 2"] Ondernemer.jarenSoVerklaring
attribute [artikel "Wet IB 2001" "3.78 lid 1 en 2"] Ondernemer.urenPartner
attribute [artikel "Wet IB 2001" "3.78 lid 3"] Ondernemer.winstMetPartner
attribute [artikel "Wet IB 2001" "3.78a lid 1 en 2"] Ondernemer.arbeidsongeschikt
attribute [artikel "Wet IB 2001" "3.78a lid 4"] Ondernemer.keerArbeidsongeschikt
attribute [artikel "Wet IB 2001" "3.79 lid 1"] Ondernemer.stakingswinst
attribute [artikel "Wet IB 2001" "3.79 lid 4"] Ondernemer.eerdereStakingsaftrek
attribute [artikel "Wet IB 2001" "3.3 lid 1"] Ondernemer.winstMedegerechtigde

/-! ## Urencriterium (art. 3.6) -/

/-- He spends at least `minimum` hours on his businesses, and more than half of his working time;
the second test does not apply to someone who started in the last five years.

Art. 3.6 lid 1: «het gedurende het kalenderjaar besteden van ten minste 1225 uren aan werkzaamheden
voor een of meer ondernemingen waaruit de belastingplichtige als ondernemer winst geniet, indien:»
a. «de tijd die in totaal wordt besteed aan die ondernemingen en het verrichten van werkzaamheden in
de zin van de afdelingen 3.3 en 3.4, grotendeels wordt besteed aan die ondernemingen of»
b. «de ondernemer in een of meer van de vijf voorafgaande kalenderjaren geen ondernemer was.»

«grotendeels» is more than half (Kamerstuk 26 727, nr. 3). Someone who starts during the year also
needs all the hours. Model simplification: hours excluded by lid 2 are left out of both tests; the
text excludes them from the first one only. -/
@[artikel "Wet IB 2001" "3.6 lid 1"]
abbrev haaltUren (minimum : ℚ) (o : Ondernemer) : Prop :=
  minimum ≤ o.uren ∧ (o.overigeUren < o.uren ∨ o.onlangsBegonnen)

/-- The urencriterium: 1225 hours. -/
@[artikel "Wet IB 2001" "3.6 lid 1"]
abbrev urencriterium (o : Ondernemer) : Prop := haaltUren 1225 o

/-- Art. 3.78a lid 3: «Onder verlaagd-urencriterium wordt verstaan hetgeen op de voet van artikel
3.6 onder urencriterium zou worden verstaan bij vervanging in het eerste lid van dat artikel van
1225 uren door 800 uren.» -/
@[artikel "Wet IB 2001" "3.78a lid 3"]
abbrev verlaagdUrencriterium (o : Ondernemer) : Prop := haaltUren 800 o

/-! ## Zelfstandigenaftrek (art. 3.76) -/

/-- He gets the increase for starters.

Art. 3.76 lid 3: «Indien de ondernemer in een of meer van de vijf voorafgaande kalenderjaren geen
ondernemer was en bij hem in die periode niet meer dan tweemaal zelfstandigenaftrek is toegepast,
wordt de zelfstandigenaftrek verhoogd met € 2123.» Not after a geruisloze terugkeer (second
sentence). -/
@[artikel "Wet IB 2001" "3.76 lid 3"]
abbrev rechtOpStartersaftrek (o : Ondernemer) : Prop :=
  o.onlangsBegonnen ∧ o.keerZelfstandigenaftrek ≤ 2 ∧ ¬ o.geruislozeTerugkeer

/-- The zelfstandigenaftrek before the limit to the profit.

Art. 3.76 lid 1: «De zelfstandigenaftrek geldt voor de ondernemer die aan het urencriterium
voldoet.» Lid 2: «bedraagt de zelfstandigenaftrek € 1.200.» Lid 4, for someone of AOW age at the
start of the year: «50% van het bedrag van de zelfstandigenaftrek volgens het tweede en derde
lid.» -/
@[artikel "Wet IB 2001" "3.76 lid 1 tot en met 4"]
def volledigeZelfstandigenaftrek (p : Parameters) (o : Ondernemer) : Euro :=
  let bedrag := p.zelfstandigenaftrek + if rechtOpStartersaftrek o then p.startersaftrek else 0
  if urencriterium o then
    if o.aowBijBegin then pct 50 * bedrag else bedrag
  else 0

/-- The zelfstandigenaftrek of the year itself: at most the profit, except for a starter.

Art. 3.76 lid 5: «In afwijking in zoverre van het tweede en vierde lid bedraagt het bedrag van de
zelfstandigenaftrek niet meer dan het bedrag van de winst. De eerste volzin is niet van toepassing
op een ondernemer die in aanmerking komt voor de verhoging van de zelfstandigenaftrek, bedoeld in
het derde lid.» With a loss it is nil: lid 5 says «op nihil wordt gesteld». -/
@[artikel "Wet IB 2001" "3.76 lid 5"]
def zelfstandigenaftrekVanHetJaar (p : Parameters) (o : Ondernemer) : Euro :=
  if rechtOpStartersaftrek o then volledigeZelfstandigenaftrek p o
  else min (volledigeZelfstandigenaftrek p o) (max 0 o.winst)

/-- The part that did not fit in the profit and is kept for later years.

Art. 3.76 lid 5: «wordt het bedrag waarmee de zelfstandigenaftrek is verlaagd aangemerkt als niet
gerealiseerde zelfstandigenaftrek.» -/
@[artikel "Wet IB 2001" "3.76 lid 5"]
def nietGerealiseerd (p : Parameters) (o : Ondernemer) : Euro :=
  volledigeZelfstandigenaftrek p o - zelfstandigenaftrekVanHetJaar p o

/-- The unused zelfstandigenaftrek of the nine years before this one.

Art. 3.76 lid 7: «De niet gerealiseerde zelfstandigenaftrek wordt in de volgende negen kalenderjaren
verrekend door in die jaren een verhoging van de zelfstandigenaftrek in aanmerking te nemen.» -/
@[artikel "Wet IB 2001" "3.76 lid 7"]
def bruikbaarTegoed (p : Parameters) (o : Ondernemer) : List Jaarbedrag :=
  o.tegoed.filter fun t => t.jaar < p.jaar ∧ p.jaar ≤ t.jaar + 9

/-- The unused zelfstandigenaftrek of earlier years that is used now.

Art. 3.76 lid 7: «Deze verhoging bedraagt maximaal het bedrag waarmee de winst de
zelfstandigenaftrek van dat jaar overtreft.» It needs a right to the zelfstandigenaftrek in this
year too (Kamerstuk 32 128, nr. 3). Lid 7 has no exception for starters.
Model choice: as much as fits is used; the text («wordt [...] verrekend») gives no choice to
wait. -/
@[artikel "Wet IB 2001" "3.76 lid 7",
  modelkeuze "verrekening zodra er ruimte is; een jaar overslaan kan niet"]
def verhogingUitTegoed (p : Parameters) (o : Ondernemer) : Euro :=
  if urencriterium o then
    min (som (bruikbaarTegoed p o))
      (voorZoverMeerDan o.winst (zelfstandigenaftrekVanHetJaar p o))
  else 0

/-- The zelfstandigenaftrek in the sense of art. 3.74 a: this year's amount plus the increase. -/
@[artikel "Wet IB 2001" "3.74 a, 3.76 lid 5 en 7"]
def zelfstandigenaftrek (p : Parameters) (o : Ondernemer) : Euro :=
  zelfstandigenaftrekVanHetJaar p o + verhogingUitTegoed p o

/-- What is left for later years: the `tegoed` of the next year.

Art. 3.76 lid 7: «Verrekening van niet gerealiseerde zelfstandigenaftrek vindt plaats in de volgorde
waarin deze niet gerealiseerde zelfstandigenaftrek is ontstaan.» The same rule as for losses (art.
3.150 lid 5), so it uses the same function: the oldest year goes first. -/
@[artikel "Wet IB 2001" "3.76 lid 5 en 7"]
def tegoedNaJaar (p : Parameters) (o : Ondernemer) : List Jaarbedrag :=
  restantPerJaar (verhogingUitTegoed p o) (bruikbaarTegoed p o)
    ++ [⟨p.jaar, nietGerealiseerd p o⟩]

/-- Policy, not statute: what can be set off when the ondernemer dies and therefore misses the
urencriterium. It takes the place of `verhogingUitTegoed`.

«Ik keur goed dat als de ondernemer overlijdt, daardoor zijn onderneming(en) op dat tijdstip staakt
en als gevolg daarvan in dat jaar niet voldoet aan het urencriterium, de niet gerealiseerde
zelfstandigenaftrek alsnog in mindering komt op de winst behaald met of bij het staken van de gehele
onderneming.» Profit turned into a lijfrente (art. 3.131) comes off first. -/
@[artikel "Besluit 14 januari 2016, BLKB2016/66, Stcrt. 2016, 2495" "onderdeel 2 en 4"]
def verrekeningBijOverlijden (tegoed : List Jaarbedrag) (stakingswinst lijfrente : Euro) : Euro :=
  min (som tegoed) (verminderdTotNihil stakingswinst lijfrente)

/-! ## The other parts of the ondernemersaftrek -/

/-- Aftrek voor speur- en ontwikkelingswerk, a fixed amount that can turn a profit into a loss.

Art. 3.77 lid 1: for the ondernemer «die aan het urencriterium voldoet en in het kalenderjaar ten
minste 500 uur besteedt aan werk dat bij een S&O-verklaring [...] is aangemerkt als speur- en
ontwikkelingswerk. De aftrek voor speur- en ontwikkelingswerk bedraagt € 15.979.»
Lid 2: more for someone who «in een of meer van de vijf voorafgaande kalenderjaren geen ondernemer
was» and got such a declaration for «ten hoogste twee kalenderjaren». -/
@[artikel "Wet IB 2001" "3.77 lid 1 en 2"]
def soAftrek (p : Parameters) (o : Ondernemer) : Euro :=
  if urencriterium o ∧ 500 ≤ o.soUren then
    p.soAftrek
      + if o.onlangsBegonnen ∧ o.jarenSoVerklaring ≤ 2 ∧ ¬ o.geruislozeTerugkeer
        then p.soAftrekStarter else 0
  else 0

/-- The profit that counts for the meewerkaftrek: the field `Ondernemer.winstMetPartner`.

Art. 3.78 lid 3: the profit «uit ondernemingen waarin de partner zonder enige vergoeding arbeid
verricht, verminderd met:» a. profit in place of income lost by onteigening, b. «winst behaald met
of bij het staken van een onderneming of een gedeelte van een onderneming», c. profit from moving
assets abroad or from the eindafrekening. -/
@[artikel "Wet IB 2001" "3.78 lid 3"]
def meewerkwinst (winst onteigening staking overbrenging : Euro) : Euro :=
  winst - onteigening - staking - overbrenging

/-- The percentage for the unpaid hours of the partner.

Art. 3.78 lid 2: «525 | 875 | 1,25% van de winst», «875 | 1 225 | 2% van de winst», «1225 | 1 750 |
3% van de winst», «1 750 | – | 4% van de winst», from «gelijk aan of meer dan» to «maar minder dan».
It holds for the whole profit, so each limit is a jump. -/
@[artikel "Wet IB 2001" "3.78 lid 2"]
def meewerkpercentage (p : Parameters) (urenPartner : ℚ) : ℚ :=
  if urenPartner < 525 then 0
  else if urenPartner < 875 then p.meewerk525
  else if urenPartner < 1225 then p.meewerk875
  else if urenPartner < 1750 then p.meewerk1225
  else p.meewerk1750

/-- Meewerkaftrek, for a partner who works in the business without pay.

Art. 3.78 lid 1: for the ondernemer «die aan het urencriterium voldoet en van wie de partner zonder
enige vergoeding arbeid verricht in een onderneming waaruit de belastingplichtige als ondernemer
winst geniet.» The partner is not taxed for it.
Model choice: nil for a negative profit. The law is silent; the return form has no minus sign. -/
@[artikel "Wet IB 2001" "3.78",
  modelkeuze "negatieve winst geeft nihil meewerkaftrek; de wet zwijgt"]
def meewerkaftrek (p : Parameters) (o : Ondernemer) : Euro :=
  if urencriterium o then meewerkpercentage p o.urenPartner * max 0 o.winstMetPartner else 0

/-- The maximum of the startersaftrek bij arbeidsongeschiktheid, by the number of the five years
before in which it was applied.

Art. 3.78a lid 4: a. never: «€ 12 000»; b. «met betrekking tot één jaar»: «€ 8000»; c. «met
betrekking tot twee jaren»: «€ 4000». After three years no line of the list fits: nil. -/
@[artikel "Wet IB 2001" "3.78a lid 4"]
def maximumArbeidsongeschikt (p : Parameters) (keer : ℕ) : Euro :=
  if keer = 0 then p.arbeidsongeschiktEersteKeer
  else if keer = 1 then p.arbeidsongeschiktTweedeKeer
  else if keer = 2 then p.arbeidsongeschiktDerdeKeer
  else 0

/-- Startersaftrek bij arbeidsongeschiktheid.

Art. 3.78a lid 1: for a starter with a disability benefit who does «niet [...] aan het
urencriterium maar wel aan het verlaagde-urencriterium» and is below the AOW age at the start of the
year; not after a geruisloze terugkeer. Lid 4: «maar niet meer dan hetgeen aan winst is genoten».
What does not fit in the profit is lost. -/
@[artikel "Wet IB 2001" "3.78a lid 1, 4 en 5"]
def startersaftrekArbeidsongeschiktheid (p : Parameters) (o : Ondernemer) : Euro :=
  if o.onlangsBegonnen ∧ o.arbeidsongeschikt ∧ ¬ urencriterium o ∧ verlaagdUrencriterium o
      ∧ ¬ o.aowBijBegin ∧ ¬ o.geruislozeTerugkeer
  then min (maximumArbeidsongeschikt p o.keerArbeidsongeschikt) (max 0 o.winst)
  else 0

/-- Stakingsaftrek, for someone who ends a whole business. No hours are needed.

Art. 3.79 lid 2: «De stakingsaftrek is gelijk aan het bedrag van de in het eerste lid bedoelde
winst, maar bedraagt niet meer dan € 3 630.» Lid 4: the maximum «wordt verminderd – maar niet
verder dan tot nihil – met de in voorafgaande jaren door de ondernemer genoten bedragen aan
stakingsaftrek.» For a business taken over without tax less than three years ago (lid 3) the caller
leaves its profit out of `stakingswinst`. -/
@[artikel "Wet IB 2001" "3.79 lid 1, 2 en 4"]
def stakingsaftrek (p : Parameters) (o : Ondernemer) : Euro :=
  min (max 0 o.stakingswinst) (verminderdTotNihil p.stakingsaftrekMaximum o.eerdereStakingsaftrek)

/-- Art. 3.74: «De ondernemersaftrek is het gezamenlijke bedrag van: a. de zelfstandigenaftrek;
b. de aftrek voor speur- en ontwikkelingswerk; c. de meewerkaftrek; d. de startersaftrek bij
arbeidsongeschiktheid, en e. de stakingsaftrek.» -/
@[artikel "Wet IB 2001" "3.74"]
def ondernemersaftrek (p : Parameters) (o : Ondernemer) : Euro :=
  zelfstandigenaftrek p o + soAftrek p o + meewerkaftrek p o
    + startersaftrekArbeidsongeschiktheid p o + stakingsaftrek p o

/-! ## MKB-winstvrijstelling and belastbare winst (art. 3.79a, 3.2) -/

/-- The profit after the ondernemersaftrek: the base of the MKB-winstvrijstelling. It can be
negative. -/
@[artikel "Wet IB 2001" "3.79a, 2.10 lid 3 b"]
def winstNaOndernemersaftrek (p : Parameters) (o : Ondernemer) : Euro :=
  o.winst - ondernemersaftrek p o

/-- Art. 3.79a: «De MKB-winstvrijstelling bedraagt 12,7% van het gezamenlijke bedrag van de winst
die de belastingplichtige als ondernemer geniet uit een of meer ondernemingen (paragraaf 3.2.2)
nadat dit bedrag is verminderd met de ondernemersaftrek (paragraaf 3.2.4).»
There is no floor: with a loss it is negative and makes the loss smaller. No hours are needed. -/
@[artikel "Wet IB 2001" "3.79a"]
def mkbWinstvrijstelling (p : Parameters) (o : Ondernemer) : Euro :=
  p.mkbPercentage * winstNaOndernemersaftrek p o

/-- The belastbare winst uit onderneming, part of the box 1 income (art. 3.1 lid 2 a).

Art. 3.2: the winst as ondernemer «verminderd met de ondernemersaftrek (paragraaf 3.2.4) en de
MKB-winstvrijstelling (paragraaf 3.2.5).» Art. 3.3 lid 1 adds the winst as medegerechtigde or
lender; it gets neither deduction. -/
@[artikel "Wet IB 2001" "3.2, 3.3 lid 1"]
def belastbareWinst (p : Parameters) (o : Ondernemer) : Euro :=
  o.winst - ondernemersaftrek p o - mkbWinstvrijstelling p o + o.winstMedegerechtigde

/-! ## Making assets available (art. 3.90, 3.99b) -/

/-- Art. 3.99b lid 2: «De terbeschikkingstellingsvrijstelling bedraagt 12% van het gezamenlijke
bedrag van het resultaat uit werkzaamheden als bedoeld in de artikelen 3.91 en 3.92, met
uitzondering van artikel 3.91, eerste lid, onderdeel c.»
`resultaatTbs` is that joint result, for example rent from the own bv minus costs. With a loss the
exemption is negative. -/
@[artikel "Wet IB 2001" "3.99b lid 2"]
def terbeschikkingstellingsvrijstelling (p : Parameters) (resultaatTbs : Euro) : Euro :=
  p.tbsPercentage * resultaatTbs

/-- Art. 3.90: the result of all other work «verminderd met de terbeschikkingstellingsvrijstelling».
`overigResultaat` is the result outside art. 3.91 and 3.92, such as freelance work: no exemption, no
ondernemersaftrek. -/
@[artikel "Wet IB 2001" "3.90"]
def belastbaarResultaat (p : Parameters) (resultaatTbs overigResultaat : Euro) : Euro :=
  resultaatTbs + overigResultaat - terbeschikkingstellingsvrijstelling p resultaatTbs

/-! ## The rate correction (art. 2.10 lid 3) -/

/-- The deductions of this file that count for the correction of art. 2.10 lid 2, in the form the
tariff module takes. `Box1.somGrondslagverminderendePosten` applies the two «mits [...] positief is»
conditions. The caller fills in the own home and the persoonsgebonden aftrek (lid 3 d and e). The
investment deductions do not count: they lower the winst itself (art. 3.40). -/
@[artikel "Wet IB 2001" "2.10 lid 3 a tot en met c"]
def grondslagverminderendePosten (p : Parameters) (o : Ondernemer) (resultaatTbs : Euro) :
    Box1.GrondslagverminderendePosten where
  ondernemersaftrek := ondernemersaftrek p o
  mkbWinstvrijstelling := mkbWinstvrijstelling p o
  winstNaOndernemersaftrek := winstNaOndernemersaftrek p o
  terbeschikkingstellingsvrijstelling := terbeschikkingstellingsvrijstelling p resultaatTbs
  resultaatUitWerkzaamheden := resultaatTbs
  aftrekbareKostenEigenWoning := 0
  persoonsgebondenAftrek := 0

/-! ## Investment deductions (art. 3.40 to 3.45)

They are a choice in the return and come off the winst. The rules of the year of the order apply,
not those of the year of delivery (art. 3.43, 3.51). -/

/-- The total investment in assets that are large enough to count. `bedrijfsmiddelen` holds one
amount per asset, without the kinds that art. 3.45 excludes, such as land (always), homes and most
cars (not for the MIA, lid 3) and assets that are let (for the KIA, lid 2 a).

Art. 3.45 lid 2 b (KIA): not «bedrijfsmiddelen waarvan het investeringsbedrag minder bedraagt dan
€ 450.» Lid 4 b (EIA and MIA): not those «waarvan het investeringsbedrag minder bedraagt dan
€ 2.500.» -/
@[artikel "Wet IB 2001" "3.45 lid 2 b en lid 4 b"]
def investeringsbedrag (minimumPerMiddel : Euro) (bedrijfsmiddelen : List Euro) : Euro :=
  (bedrijfsmiddelen.filter fun bedrag => minimumPerMiddel ≤ bedrag).sum

/-- The KIA for a total investment of `totaal` in one business.

Art. 3.41 lid 2, row by row («meer dan | maar niet meer dan | bedraagt»): «– | € 2.900 | € 0»,
«€ 2.900 | € 71.683 | 28% van het investeringsbedrag», «€ 71.683 | € 132.746 | € 20.072»,
«€ 132.746 | € 398.236 | € 20.072 verminderd met 7,56% van het gedeelte van het investeringsbedrag
dat de € 132.746 te boven gaat», «€ 398.236 | – | € 0». -/
@[artikel "Wet IB 2001" "3.41 lid 2"]
def kiaVolgensTabel (t : KiaTabel) (totaal : Euro) : Euro :=
  if totaal ≤ t.ondergrens then 0
  else if totaal ≤ t.eindePercentage then t.percentage * totaal
  else if totaal ≤ t.beginAfbouw then t.vastBedrag
  else if totaal ≤ t.bovengrens then
    t.vastBedrag - t.afbouwpercentage * (totaal - t.beginAfbouw)
  else 0

/-- Kleinschaligheidsinvesteringsaftrek for one business. `eigen` is the investment of the taxpayer.
`totaal` is the same amount, or for a joint business the taxpayer's own investments outside it plus
the investments for it of everyone who gets winst uit onderneming from it or pays
vennootschapsbelasting.

Art. 3.41 lid 3: the table amount for the total «vermenigvuldigd met het aan de belastingplichtige
toe te rekenen investeringsbedrag en gedeeld door de som van het gezamenlijke investeringsbedrag
voor het samenwerkingsverband en het bedrag van de door de belastingplichtige voor de betreffende
onderneming gedane buitenvennootschappelijke investeringen.» -/
@[artikel "Wet IB 2001" "3.41 lid 1 tot en met 3"]
def kleinschaligheidsinvesteringsaftrek (t : KiaTabel) (eigen totaal : Euro) : Euro :=
  kiaVolgensTabel t totaal * eigen / totaal

/-- The energy investments of one business that count. `gezamenlijk` is the amount of all
ondernemers and companies in a joint business, or `eigen` again when there is no other participant.

Art. 3.42 lid 4: at most a. «€ 153.000.000», or b. in a joint business «€ 153.000.000
vermenigvuldigd met het bedrag aan energie-investeringen van de ondernemer en gedeeld door het
gezamenlijke bedrag aan energie-investeringen van de ondernemer en de bedoelde andere deelnemers aan
het samenwerkingsverband.» -/
@[artikel "Wet IB 2001" "3.42 lid 4 a en b"]
def energieInvesteringInAanmerking (p : Parameters) (eigen gezamenlijk : Euro) : Euro :=
  min eigen (p.eiaMaximum * eigen / gezamenlijk)

/-- Energie-investeringsaftrek of one person, over the amounts per business that count.

Art. 3.42 lid 3: «De energie-investeringsaftrek bedraagt 40 percent.» Lid 4, since 2026: «met dien
verstande dat het totale bedrag aan energie-investeringen dat per belastingplichtige per jaar in
aanmerking wordt genomen niet meer bedraagt dan € 153.000.000». -/
@[artikel "Wet IB 2001" "3.42 lid 3 en 4"]
def energieInvesteringsaftrek (p : Parameters) (perOnderneming : List Euro) : Euro :=
  match p.eiaTotaalMaximum with
  | none => p.eiaPercentage * perOnderneming.sum
  | some maximum => p.eiaPercentage * min perOnderneming.sum maximum

/-- The investment in one asset that counts for the MIA. `maximumLijst` is the maximum the
Milieulijst gives for the asset (`p.miaMaximum` if none); `eerderGeclaimd` is what counted in
earlier years.

Aanwijzingsregeling willekeurige afschrijving en investeringsaftrek milieu-investeringen 2009,
art. 3 lid 1: «voor niet meer dan € 25 miljoen per belastingplichtige per jaar en per
bedrijfsmiddel, tenzij in de bijlage voor een bedrijfsmiddel een lager maximumbedrag is opgenomen.»
Lid 2: amounts of earlier years come off the maximum. -/
@[artikel "Aanwijzingsregeling milieu-investeringen 2009" "3 lid 1 en 2"]
def milieuInvesteringInAanmerking (p : Parameters) (bedrag maximumLijst eerderGeclaimd : Euro) :
    Euro :=
  min bedrag (verminderdTotNihil (min p.miaMaximum maximumLijst) eerderGeclaimd)

/-- Milieu-investeringsaftrek over the amounts that count per category.

Art. 3.42a lid 3: «voor milieu-investeringen die behoren tot categorie I 45 percent, voor
milieu-investeringen die behoren tot categorie II 36 percent en voor milieu-investeringen die
behoren tot categorie III 27 percent.» An investment with EIA gets no MIA (lid 6); KIA goes with
either. -/
@[artikel "Wet IB 2001" "3.42a lid 3"]
def milieuInvesteringsaftrek (p : Parameters) (categorieI categorieII categorieIII : Euro) : Euro :=
  p.miaPercentageI * categorieI + p.miaPercentageII * categorieII
    + p.miaPercentageIII * categorieIII

/-- The part of the investeringsaftrek for one asset that counts this year. `aftrek` is the whole
deduction, `alGenomen` what counted in earlier years, `betaald` the payments of this year, and
`inGebruik` whether the asset is in use at the end of the year or the business has ended (lid 2).

Art. 3.44 lid 1: for an asset not in use yet «wordt [...] een bedrag gelijk aan de betaling in
aanmerking genomen en wordt het meerdere in aanmerking genomen in de volgende kalenderjaren en wel
voorzover betalingen plaatsvinden, maar niet later dan in het kalenderjaar waarin het bedrijfsmiddel
in gebruik wordt genomen.» -/
@[artikel "Wet IB 2001" "3.44"]
def investeringsaftrekDitJaar (aftrek alGenomen betaald : Euro) (inGebruik : Bool) : Euro :=
  if inGebruik then aftrek - alGenomen else min (aftrek - alGenomen) betaald

/-! ## Desinvesteringsbijtelling (art. 3.47) -/

/-- A good sold or withdrawn in the year, for which investeringsaftrek was taken before. -/
@[artikel "Wet IB 2001" "3.47"]
structure Desinvestering where
  /-- The calendar year of the investment. -/
  investeringsjaar : ℕ
  /-- The price, the market value when the good is withdrawn (lid 4), or the amount undone or paid
  back (lid 5). -/
  overdrachtsprijs : Euro
  /-- The investment, as far as investeringsaftrek was taken over it. -/
  investering : Euro
  /-- The percentage deducted at the time: `kiaPercentage`, plus that of the EIA or MIA. -/
  percentage : ℚ

attribute [artikel "Wet IB 2001" "3.47 lid 2"] Desinvestering.investeringsjaar
attribute [artikel "Wet IB 2001" "3.47 lid 1, 4 en 5"] Desinvestering.overdrachtsprijs
attribute [artikel "Wet IB 2001" "3.47 lid 2"] Desinvestering.investering
attribute [artikel "Wet IB 2001" "3.47 lid 1"] Desinvestering.percentage

/-- The KIA as a percentage of the total investment of that year. It is 28% only while the total is
in the second row of the table.

Kamerstuk 32 128, nr. 3: «de genoten KIA in het kalenderjaar waarin de goederen zijn aangeschaft
te delen door het totale bedrag aan investeringen van dat kalenderjaar waarover de KIA is
toegepast.» -/
@[artikel "Wet IB 2001" "3.47 lid 1, 3.41 lid 2"]
def kiaPercentage (t : KiaTabel) (totaal : Euro) : ℚ := kiaVolgensTabel t totaal / totaal

/-- What one good adds to the winst of `jaar`.

Art. 3.47 lid 2: «alleen [...] voorzover de vervreemding plaatsvindt binnen vijf jaar na het begin
van het kalenderjaar waarin de investering heeft plaatsgevonden en wordt over geen hoger bedrag
berekend dan het investeringsbedrag voorzover daarover investeringsaftrek in aanmerking is genomen.»
So the year of the investment and the four years after it. -/
@[artikel "Wet IB 2001" "3.47 lid 1 en 2"]
def Desinvestering.bijtelling (d : Desinvestering) (jaar : ℕ) : Euro :=
  if jaar < d.investeringsjaar + 5 then d.percentage * min d.overdrachtsprijs d.investering else 0

/-- Desinvesteringsbijtelling: part of the earlier deduction is taken back.

Art. 3.47 lid 1: «Indien in een kalenderjaar tegen overdrachtsprijzen voor een bedrag van meer dan
€ 2.900 aan goederen wordt vervreemd, wordt van de overdrachtsprijzen een gelijk percentage als ter
zake van de investering in die goederen als investeringsaftrek in aanmerking is genomen, ten bate
van de winst over dat jaar gebracht». Above the threshold all of it counts, not only the excess.
Model choice: the threshold of the year of sale, as the Belastingdienst does. Art. 3.51 points to
the rules of the year of the investment, when the threshold could be lower (2022: € 2.400).
Model choice: `verkocht` holds only goods with an earlier deduction, also those sold after the five
years. The text says «goederen», which can also mean every good sold. -/
@[artikel "Wet IB 2001" "3.47 lid 1",
  modelkeuze "drempel van het verkoopjaar, over goederen met eerdere investeringsaftrek"]
def desinvesteringsbijtelling (p : Parameters) (verkocht : List Desinvestering) : Euro :=
  if p.desinvesteringsdrempel < (verkocht.map fun d => d.overdrachtsprijs).sum then
    (verkocht.map fun d => d.bijtelling p.jaar).sum
  else 0

/-! ## The old oudedagsreserve (art. 10a.29) -/

/-- The compulsory release of an oudedagsreserve from before 2023, for one business. It is added to
the winst. `reserve` is what is left after the voluntary release for a lijfrente
(`NlTax.Inkomensvoorzieningen.afnemingOudedagsreserve`). `grond` says that one of the three reasons
of the article applies.

Art. 3.70 lid 1 b as it read on 31 December 2022: «het bedrag waarmee de oudedagsreserve het
ondernemingsvermogen bij het einde van het kalenderjaar overtreft indien:» 1. (part of) the business
ended in the year, 2. the AOW age was reached at the start of the year, or 3. the urencriterium is
not met in this year and the year before.
Model choice: a negative ondernemingsvermogen counts as nil, so the release is at most the
reserve. -/
@[artikel "Wet IB 2001" "10a.29 lid 1; 3.70 lid 1 b en lid 2 (tekst per 2022-12-31)",
  modelkeuze "negatief ondernemingsvermogen telt als nihil; de tekst kent geen maximum"]
def verplichteAfnemingOudedagsreserve (reserve ondernemingsvermogen : Euro) (grond : Bool) : Euro :=
  if grond then voorZoverMeerDan reserve (max 0 ondernemingsvermogen) else 0

/-! ## Helpers -/

/-- No negative amounts in the unused zelfstandigenaftrek of earlier years. -/
@[modelkeuze "voorwaarde op de invoer: geen negatieve bedragen in het tegoed"]
def Ondernemer.tegoedGeldig (o : Ondernemer) : Prop := ∀ t ∈ o.tegoed, 0 ≤ t.bedrag

lemma bruikbaarTegoed_nonneg (p : Parameters) {o : Ondernemer} (h : o.tegoedGeldig) :
    ∀ t ∈ bruikbaarTegoed p o, 0 ≤ t.bedrag :=
  fun t ht => h t (List.mem_filter.mp ht).1

lemma som_bruikbaarTegoed_nonneg (p : Parameters) {o : Ondernemer} (h : o.tegoedGeldig) :
    0 ≤ som (bruikbaarTegoed p o) :=
  Box1.Verliezen.som_nonneg (bruikbaarTegoed_nonneg p h)

lemma verhoging_nonneg (p : Parameters) {o : Ondernemer} (h : o.tegoedGeldig) :
    0 ≤ verhogingUitTegoed p o := by
  unfold verhogingUitTegoed
  split_ifs
  · exact le_min (som_bruikbaarTegoed_nonneg p h) (le_max_left _ _)
  · exact le_rfl

lemma volledige_nonneg (o : Ondernemer) : 0 ≤ volledigeZelfstandigenaftrek p2026 o := by
  unfold volledigeZelfstandigenaftrek
  split_ifs <;> norm_num [p2026, pct]

lemma zelfstandigenaftrek_nonneg {o : Ondernemer} (h : o.tegoedGeldig) :
    0 ≤ zelfstandigenaftrek p2026 o := by
  have h1 := verhoging_nonneg p2026 h
  have h2 := volledige_nonneg o
  have h3 : 0 ≤ zelfstandigenaftrekVanHetJaar p2026 o := by
    unfold zelfstandigenaftrekVanHetJaar
    split_ifs
    · exact h2
    · exact le_min h2 (le_max_left _ _)
  unfold zelfstandigenaftrek
  linarith

lemma meewerkpercentage_nonneg (uren : ℚ) : 0 ≤ meewerkpercentage p2026 uren := by
  unfold meewerkpercentage
  split_ifs <;> norm_num [p2026, pct]

lemma maximumArbeidsongeschikt_nonneg (keer : ℕ) : 0 ≤ maximumArbeidsongeschikt p2026 keer := by
  unfold maximumArbeidsongeschikt
  split_ifs <;> norm_num [p2026]

lemma zelfstandigenaftrek_zonder_uren (p : Parameters) {o : Ondernemer}
    (h : ¬ urencriterium o) : zelfstandigenaftrek p o = 0 := by
  have h0 : volledigeZelfstandigenaftrek p o = 0 := ite_eq_right h
  rw [zelfstandigenaftrek, zelfstandigenaftrekVanHetJaar, verhogingUitTegoed, h0, ite_eq_right h,
    min_eq_left (le_max_left _ _), ite_self, add_zero]

lemma arbeidsongeschiktheid_met_uren (p : Parameters) {o : Ondernemer} (h : urencriterium o) :
    startersaftrekArbeidsongeschiktheid p o = 0 :=
  ite_eq_right fun hc => hc.2.2.1 h

/-- None of the five parts can be negative, so the ondernemersaftrek never adds to the winst. -/
lemma ondernemersaftrek_nonneg {o : Ondernemer} (h : o.tegoedGeldig) :
    0 ≤ ondernemersaftrek p2026 o := by
  have h1 := zelfstandigenaftrek_nonneg h
  have h2 : 0 ≤ soAftrek p2026 o := by
    unfold soAftrek
    split_ifs <;> norm_num [p2026]
  have h3 : 0 ≤ meewerkaftrek p2026 o := by
    unfold meewerkaftrek
    split_ifs
    · exact mul_nonneg (meewerkpercentage_nonneg _) (le_max_left _ _)
    · exact le_rfl
  have h4 : 0 ≤ startersaftrekArbeidsongeschiktheid p2026 o := by
    unfold startersaftrekArbeidsongeschiktheid
    split_ifs
    · exact le_min (maximumArbeidsongeschikt_nonneg _) (le_max_left _ _)
    · exact le_rfl
  have h5 : 0 ≤ stakingsaftrek p2026 o := le_min (le_max_left _ _) (le_max_left _ _)
  unfold ondernemersaftrek
  linarith

/-! ## Results: the zelfstandigenaftrek -/

/-- Someone who is no longer a starter cannot make a loss with the zelfstandigenaftrek, not even
together with the unused amounts of earlier years: it never takes more than the profit (art. 3.76
lid 5 and 7). -/
theorem zelfstandigenaftrek_hoogstens_de_winst (p : Parameters) (o : Ondernemer)
    (h : ¬ rechtOpStartersaftrek o) : zelfstandigenaftrek p o ≤ max 0 o.winst := by
  have hz : zelfstandigenaftrekVanHetJaar p o ≤ max 0 o.winst := by
    rw [zelfstandigenaftrekVanHetJaar, ite_eq_right h]
    exact min_le_right _ _
  have hv : verhogingUitTegoed p o ≤ max 0 (o.winst - zelfstandigenaftrekVanHetJaar p o) := by
    unfold verhogingUitTegoed
    split_ifs
    · exact min_le_right _ _
    · exact le_max_left _ _
  unfold zelfstandigenaftrek
  rcases max_cases 0 (o.winst - zelfstandigenaftrekVanHetJaar p o) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    linarith [le_max_right 0 o.winst]

/-- A starter can: with no profit at all he still gets € 3.323, and after the MKB-winstvrijstelling
a loss of € 2.900,979 to set off against other income. Someone with the same hours who is not a
starter ends at nil (art. 3.76 lid 3 and 5). -/
theorem starter_zonder_winst_heeft_verlies :
    belastbareWinst p2026 { winst := 0, uren := 1225, onlangsBegonnen := true } = -2900.979 ∧
      belastbareWinst p2026 { winst := 0, uren := 1225 } = 0 := by
  decide +kernel

/-- Nothing gets lost in a year: what he could use is either deducted now or kept for later. Only
the nine-year term makes an amount expire (art. 3.76 lid 5 and 7). -/
theorem gebruikt_of_bewaard (p : Parameters) (o : Ondernemer) (h : o.tegoedGeldig) :
    zelfstandigenaftrek p o + som (tegoedNaJaar p o)
      = volledigeZelfstandigenaftrek p o + som (bruikbaarTegoed p o) := by
  have hv := verhoging_nonneg p h
  have hle : verhogingUitTegoed p o ≤ som (bruikbaarTegoed p o) := by
    unfold verhogingUitTegoed
    split_ifs
    · exact min_le_left _ _
    · exact som_bruikbaarTegoed_nonneg p h
  have hs := Box1.Verliezen.som_verrekendPerJaar (bruikbaarTegoed p o) _ hv
    (bruikbaarTegoed_nonneg p h)
  rw [min_eq_left hle] at hs
  rw [tegoedNaJaar, Box1.Verliezen.som_append, Box1.Verliezen.som_restantPerJaar, hs,
    Box1.Verliezen.som_cons, Box1.Verliezen.som_nil, zelfstandigenaftrek, nietGerealiseerd]
  ring

/-- In one year the unused amount either grows or shrinks, never both: a year that leaves
zelfstandigenaftrek unused has no room for older amounts (art. 3.76 lid 5 and 7). -/
theorem nieuw_tegoed_dan_geen_verrekening (p : Parameters) (o : Ondernemer) (h : o.tegoedGeldig)
    (hn : 0 < nietGerealiseerd p o) : verhogingUitTegoed p o = 0 := by
  refine le_antisymm ?_ (verhoging_nonneg p h)
  have hz : max 0 o.winst ≤ zelfstandigenaftrekVanHetJaar p o := by
    unfold nietGerealiseerd at hn
    unfold zelfstandigenaftrekVanHetJaar at hn ⊢
    split_ifs at hn ⊢
    · linarith
    · rcases min_cases (volledigeZelfstandigenaftrek p o) (max 0 o.winst) with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · exact h1.ge
  unfold verhogingUitTegoed
  split_ifs
  · refine (min_le_right _ _).trans (max_le le_rfl ?_)
    linarith [le_max_right 0 o.winst]
  · exact le_rfl

/-! ## Results: ondernemersaftrek and MKB-winstvrijstelling -/

/-- The startersaftrek bij arbeidsongeschiktheid never goes together with the zelfstandigenaftrek,
the S&O-aftrek or the meewerkaftrek: it is only for someone who misses the 1225 hours that the other
three need (art. 3.78a lid 1). -/
theorem arbeidsongeschiktheid_sluit_andere_aftrek_uit (p : Parameters) (o : Ondernemer)
    (h : startersaftrekArbeidsongeschiktheid p o ≠ 0) :
    zelfstandigenaftrek p o = 0 ∧ soAftrek p o = 0 ∧ meewerkaftrek p o = 0 := by
  have hu : ¬ urencriterium o := fun hu => h (arbeidsongeschiktheid_met_uren p hu)
  exact ⟨zelfstandigenaftrek_zonder_uren p hu, ite_eq_right fun hc => hu hc.1, ite_eq_right hu⟩

/-- The stakingsaftrek is € 3.630 for a whole life: what was enjoyed before plus what is enjoyed now
never exceeds it, however many businesses someone ends (art. 3.79 lid 4). -/
theorem stakingsaftrek_levenslang_maximum (p : Parameters) (o : Ondernemer)
    (h : o.eerdereStakingsaftrek ≤ p.stakingsaftrekMaximum) :
    o.eerdereStakingsaftrek + stakingsaftrek p o ≤ p.stakingsaftrekMaximum := by
  have h1 : stakingsaftrek p o ≤ max 0 (p.stakingsaftrekMaximum - o.eerdereStakingsaftrek) :=
    min_le_right _ _
  rw [max_eq_right (by linarith)] at h1
  linarith

/-- In 2026 the belastbare winst is 87,3% of the profit after the ondernemersaftrek, also when that
is a loss: the MKB-winstvrijstelling leaves 12,7% of a loss out of account (art. 3.79a). -/
theorem belastbareWinst_is_873_promille (o : Ondernemer) :
    belastbareWinst p2026 o
      = pct 87.3 * winstNaOndernemersaftrek p2026 o + o.winstMedegerechtigde := by
  simp only [belastbareWinst, mkbWinstvrijstelling, winstNaOndernemersaftrek]
  norm_num [p2026, pct]
  ring

/-- What an ordinary ondernemer pays tax on in 2026: the first € 1.200 of profit, plus the unused
amounts of earlier years, is free; above that 87,3 cents of every euro counts (art. 3.76, 3.79a).
For someone with the hours, below the AOW age, not a starter and without other deductions. -/
theorem belastbareWinst_gewone_ondernemer (winst uren : ℚ) (tegoed : List Jaarbedrag)
    (hw : 0 ≤ winst) (hu : 1225 ≤ uren) (ht : ∀ t ∈ tegoed, 0 ≤ t.bedrag) :
    let o : Ondernemer := { winst := winst, uren := uren, tegoed := tegoed }
    belastbareWinst p2026 o
      = pct 87.3 * voorZoverMeerDan winst (1200 + som (bruikbaarTegoed p2026 o)) := by
  intro o
  have hs : 0 ≤ som (bruikbaarTegoed p2026 o) := som_bruikbaarTegoed_nonneg p2026 ht
  have hU : urencriterium o := ⟨hu, Or.inl (show (0 : ℚ) < uren by linarith)⟩
  have hst : ¬ rechtOpStartersaftrek o := fun h => Bool.false_ne_true h.1
  have hB : volledigeZelfstandigenaftrek p2026 o = 1200 := by
    simp only [volledigeZelfstandigenaftrek, ite_eq_left hU, ite_eq_right hst]
    norm_num [o, p2026]
  have hZ : zelfstandigenaftrekVanHetJaar p2026 o = min 1200 winst := by
    rw [zelfstandigenaftrekVanHetJaar, ite_eq_right hst, hB,
      max_eq_right (show (0 : ℚ) ≤ o.winst from hw)]
  have hV : verhogingUitTegoed p2026 o
      = min (som (bruikbaarTegoed p2026 o)) (max 0 (winst - min 1200 winst)) := by
    rw [verhogingUitTegoed, ite_eq_left hU, hZ]
    rfl
  have hOA : ondernemersaftrek p2026 o = min 1200 winst + verhogingUitTegoed p2026 o := by
    rw [ondernemersaftrek, zelfstandigenaftrek, hZ]
    simp [soAftrek, meewerkaftrek, startersaftrekArbeidsongeschiktheid, stakingsaftrek, o,
      verminderdTotNihil, p2026]
  rw [belastbareWinst_is_873_promille, winstNaOndernemersaftrek, hOA, hV,
    show o.winst = winst from rfl, show o.winstMedegerechtigde = 0 from rfl, add_zero,
    voorZoverMeerDan]
  congr 1
  generalize som (bruikbaarTegoed p2026 o) = S at hs ⊢
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- More profit never gives less belastbare winst in 2026, when nothing else changes: the deductions
that depend on the profit grow at most as much as the profit does (art. 3.76, 3.78a, 3.79a). -/
theorem meer_winst_nooit_minder_belastbaar (o : Ondernemer) (meer : Euro) (h : o.winst ≤ meer)
    (ht : o.tegoedGeldig) :
    belastbareWinst p2026 o ≤ belastbareWinst p2026 { o with winst := meer } := by
  set o' : Ondernemer := { o with winst := meer } with ho'
  have hs : 0 ≤ som (bruikbaarTegoed p2026 o) := som_bruikbaarTegoed_nonneg p2026 ht
  have hB := volledige_nonneg o
  have hB' : volledigeZelfstandigenaftrek p2026 o' = volledigeZelfstandigenaftrek p2026 o := rfl
  have hs' : bruikbaarTegoed p2026 o' = bruikbaarTegoed p2026 o := rfl
  have hM := maximumArbeidsongeschikt_nonneg o.keerArbeidsongeschikt
  -- The two parts that depend on the profit exclude each other; each grows by at most the
  -- extra profit.
  have hkern : zelfstandigenaftrek p2026 o' + startersaftrekArbeidsongeschiktheid p2026 o'
      ≤ zelfstandigenaftrek p2026 o + startersaftrekArbeidsongeschiktheid p2026 o
        + (meer - o.winst) := by
    by_cases hu : urencriterium o
    · have hu' : urencriterium o' := hu
      rw [arbeidsongeschiktheid_met_uren p2026 hu, arbeidsongeschiktheid_met_uren p2026 hu']
      by_cases hst : rechtOpStartersaftrek o
      · have hst' : rechtOpStartersaftrek o' := hst
        simp only [zelfstandigenaftrek, verhogingUitTegoed, zelfstandigenaftrekVanHetJaar,
          ite_eq_left hu, ite_eq_left hu', ite_eq_left hst, ite_eq_left hst', hB', hs',
          voorZoverMeerDan]
        simp only [ho', min_def, max_def]
        split_ifs <;> linarith
      · have hst' : ¬ rechtOpStartersaftrek o' := hst
        simp only [zelfstandigenaftrek, verhogingUitTegoed, zelfstandigenaftrekVanHetJaar,
          ite_eq_left hu, ite_eq_left hu', ite_eq_right hst, ite_eq_right hst', hB', hs',
          voorZoverMeerDan]
        simp only [ho', min_def, max_def]
        split_ifs <;> linarith
    · have hu' : ¬ urencriterium o' := hu
      rw [zelfstandigenaftrek_zonder_uren p2026 hu, zelfstandigenaftrek_zonder_uren p2026 hu']
      unfold startersaftrekArbeidsongeschiktheid
      simp only [ho']
      split_ifs
      · simp only [min_def, max_def]
        split_ifs <;> linarith
      · linarith
  have h3 : soAftrek p2026 o' = soAftrek p2026 o := rfl
  have h4 : meewerkaftrek p2026 o' = meewerkaftrek p2026 o := rfl
  have h5 : stakingsaftrek p2026 o' = stakingsaftrek p2026 o := rfl
  rw [belastbareWinst_is_873_promille, belastbareWinst_is_873_promille]
  simp only [winstNaOndernemersaftrek, ondernemersaftrek, h3, h4, h5, pct]
  have h6 : o'.winst = meer := rfl
  have h7 : o'.winstMedegerechtigde = o.winstMedegerechtigde := rfl
  rw [h6, h7]
  linarith

/-- The deductions of an ondernemer that count for the rate correction of art. 2.10 are never
negative, also in a loss year. So the correction never lowers the tax. -/
theorem posten_nooit_negatief (o : Ondernemer) (resultaatTbs : Euro) (h : o.tegoedGeldig) :
    0 ≤ Box1.somGrondslagverminderendePosten
      (grondslagverminderendePosten p2026 o resultaatTbs) := by
  have hOA := ondernemersaftrek_nonneg h
  simp only [Box1.somGrondslagverminderendePosten, grondslagverminderendePosten,
    mkbWinstvrijstelling, terbeschikkingstellingsvrijstelling]
  norm_num [p2026, pct] at hOA ⊢
  split_ifs <;> linarith

/-! ## Results: the investment deductions -/

/-- The KIA is never more than € 20.072 a year for one business, and never negative (art. 3.41
lid 2). -/
theorem kia_hoogstens_20072 (totaal : Euro) :
    0 ≤ kiaVolgensTabel kia2026 totaal ∧ kiaVolgensTabel kia2026 totaal ≤ 20072 := by
  unfold kiaVolgensTabel
  split_ifs <;> norm_num [kia2026, pct] at * <;> constructor <;> linarith

/-- The threshold of the KIA is a jump: at a total of € 2.900 there is nothing, and just above it
the 28% counts over the whole amount, so more than € 812 (art. 3.41 lid 2). -/
theorem kia_springt_bij_2900 :
    kiaVolgensTabel kia2026 2900 = 0 ∧
      ∀ totaal : Euro, 2900 < totaal → totaal ≤ 71683 →
        812 < kiaVolgensTabel kia2026 totaal := by
  refine ⟨by decide +kernel, fun totaal h1 h2 => ?_⟩
  unfold kiaVolgensTabel
  split_ifs <;> norm_num [kia2026, pct] at * <;> linarith

/-- From a total of € 132.746 on, investing more never gives more KIA: the deduction goes down by
7,56 cents per euro and is gone above € 398.236 (art. 3.41 lid 2). -/
theorem kia_daalt_bij_grote_investeringen (minder meer : Euro) (h : 132746 ≤ minder)
    (h' : minder ≤ meer) : kiaVolgensTabel kia2026 meer ≤ kiaVolgensTabel kia2026 minder := by
  unfold kiaVolgensTabel
  split_ifs <;> norm_num [kia2026, pct] at * <;> linarith

/-- Splitting a business over two partners gives no extra KIA: without investments of their own
outside it, their shares add up to the KIA of one person who invests it all (art. 3.41 lid 3). -/
theorem kia_vennoten_samen_een_tabel (t : KiaTabel) (a b : Euro) (h : a + b ≠ 0) :
    kleinschaligheidsinvesteringsaftrek t a (a + b)
      + kleinschaligheidsinvesteringsaftrek t b (a + b) = kiaVolgensTabel t (a + b) := by
  unfold kleinschaligheidsinvesteringsaftrek
  field_simp

/-- A sale never takes back more than was deducted at the purchase, also when the good is sold at a
profit (art. 3.47 lid 2). -/
theorem bijtelling_hoogstens_de_aftrek (p : Parameters) (verkocht : List Desinvestering)
    (h : ∀ d ∈ verkocht, 0 ≤ d.percentage ∧ 0 ≤ d.investering) :
    desinvesteringsbijtelling p verkocht
      ≤ (verkocht.map fun d => d.percentage * d.investering).sum := by
  have hper : ∀ d ∈ verkocht, d.bijtelling p.jaar ≤ d.percentage * d.investering := by
    intro d hd
    obtain ⟨h1, h2⟩ := h d hd
    unfold Desinvestering.bijtelling
    split_ifs
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) h1
    · exact mul_nonneg h1 h2
  unfold desinvesteringsbijtelling
  split_ifs
  · exact List.sum_le_sum hper
  · refine List.sum_nonneg fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (h d hd).1 (h d hd).2

end NlTax.Winst
