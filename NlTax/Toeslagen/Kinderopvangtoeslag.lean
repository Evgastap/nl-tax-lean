import NlTax.Toeslagen.Awir

/-!
# Kinderopvangtoeslag 2026 (Wet kinderopvang, Besluit kinderopvangtoeslag)

In this file
* `Parameters` with `p2026`: the maximum hourly prices (Besluit art. 4), the 230 hours (art. 8a),
  the table of Bijlage I as data (`tabel2026`, 69 rows) and the 36,5% of art. 8 lid 3.
* The row of the table for an income and the two percentages (art. 6 and 8).
* Per child per month: the hours that count (230 a month, and 230 times the months with a right
  in the year, art. 8a) and the costs at the capped hourly price (art. 1 d and 4).
* The first child (art. 3) and the toeslag for one month (art. 2 and 8): `toeslagInMaand`.
* The award: the twelve months added up, rounded, nil below € 24 (Awir art. 14):
  `kinderopvangtoeslag`. There is no wealth test and no income ceiling.
* Results: the table has no gaps, art. 8 lid 3 agrees with it, every income gets at least 36,5%,
  96% up to € 56.412, more hours can give less toeslag, and one euro of income can cost € 774,87.

Left out
* Who has a right (Wko art. 1.5 and 1.6: registered care, work or a listed route, child benefit,
  address): the caller gives each parent's months of art. 8a lid 1 b. With 0 months for one of
  them the year maximum is 0, so there is no toeslag: the right is for the year (art. 1.6 lid 1).
* Paid against billed costs (Wko art. 1.5 lid 1): the caller passes the paid hours and price.
* Two kinds of care for one child in one month (handboek: the cheapest care loses the hours).
* Advances and the three-month limit for an application (Wko art. 1.3).

Open legal questions
* Which months lose hours when the year maximum binds: the model uses it up in calendar order
  (`urenDieTellen`).
* The first child is chosen on the hours after the caps, as the brochure does; the official
  calculator compares the hours before (`eersteKind`).
* An income with cents counts in the band of its whole euros (`rijVoorInkomen`).
* PhD candidates in 2026 (Wko art. 1.6 lid 1 m, back to 2025, but not in art. 8a until 2027):
  their months are a fact the caller gives.
* The € 24 test after rounding (`Awir.tegemoetkoming`).
-/

namespace NlTax.Toeslagen.Kinderopvangtoeslag

open Awir

/-! ## Parameters -/

/-- One row of the table of Bijlage I: an income band and the two percentages. -/
@[artikel "Besluit kinderopvangtoeslag" "6, 8 lid 2, bijlage I"]
structure Rij where
  /-- Toetsingsinkomen «vanaf». -/
  vanaf : Euro
  /-- Toetsingsinkomen «tot en met»; `none` for the last row («en hoger»). -/
  totEnMet : Option Euro
  /-- Vergoedingspercentage «eerste kind», as printed: 96.0 is 96,0%. -/
  eersteKind : ℚ
  /-- Vergoedingspercentage «volgend kind», as printed. -/
  volgendKind : ℚ

attribute [artikel "Besluit kinderopvangtoeslag" "bijlage I"] Rij.vanaf Rij.totEnMet Rij.eersteKind
  Rij.volgendKind

/-- The three kinds of care that have their own maximum hourly price (art. 4 lid 1). -/
@[artikel "Besluit kinderopvangtoeslag" "4 lid 1"]
inductive Opvangsoort where
  /-- Dagopvang in a kindercentrum. -/
  | dagopvang
  /-- Buitenschoolse opvang in a kindercentrum. -/
  | buitenschoolseOpvang
  /-- Gastouderopvang, by day or after school. -/
  | gastouderopvang

/-- The year-dependent figures of the kinderopvangtoeslag. -/
@[artikel "Besluit kinderopvangtoeslag" "4, 8, 8a, bijlage I"]
structure Parameters where
  /-- Maximum uurprijs dagopvang (art. 4 lid 1 a) (2026: 11,23). -/
  maximumUurprijsDagopvang : Euro
  /-- Maximum uurprijs buitenschoolse opvang (art. 4 lid 1 b) (2026: 9,98). -/
  maximumUurprijsBuitenschoolseOpvang : Euro
  /-- Maximum uurprijs gastouderopvang (art. 4 lid 1 c) (2026: 8,49). -/
  maximumUurprijsGastouderopvang : Euro
  /-- The hours per child per month, and per month with a right in the year (art. 8a) (230). -/
  urenPerMaand : ℚ
  /-- The table of Bijlage I, rows in order of income. -/
  tabel : List Rij
  /-- From this toetsingsinkomen the first child gets the fixed percentage (art. 8 lid 3)
  (2026: 165.658). -/
  inkomenVasteVoet : Euro
  /-- The fixed percentage for the first child (art. 8 lid 3) (2026: 36,5). -/
  percentageVasteVoet : ℚ

attribute [artikel "Besluit kinderopvangtoeslag" "4 lid 1"] Parameters.maximumUurprijsDagopvang
  Parameters.maximumUurprijsBuitenschoolseOpvang Parameters.maximumUurprijsGastouderopvang
attribute [artikel "Besluit kinderopvangtoeslag" "8a lid 1"] Parameters.urenPerMaand
attribute [artikel "Besluit kinderopvangtoeslag" "8 lid 2, bijlage I"] Parameters.tabel
attribute [artikel "Besluit kinderopvangtoeslag" "8 lid 3"] Parameters.inkomenVasteVoet
  Parameters.percentageVasteVoet

/-- The table of Bijlage I, «Kinderopvangtoeslagtabel 2026» (Stb. 2025, 233), all 69 rows:
vanaf, tot en met, eerste kind, volgend kind. The first row reads «€ 0 € 24.149 96,0% 96,0%»,
the last «€ 235.698 en hoger 36,5% 68,2%». Checked row by row against the consolidated text, the
Staatsblad and the Dienst Toeslagen brochure (notes, section 3). -/
@[artikel "Besluit kinderopvangtoeslag" "bijlage I (tekst per 2026-01-01)"]
def tabel2026 : List Rij := [
    ⟨0, some 24149, 96.0, 96.0⟩,
    ⟨24150, some 25756, 96.0, 96.0⟩,
    ⟨25757, some 27363, 96.0, 96.0⟩,
    ⟨27364, some 28973, 96.0, 96.0⟩,
    ⟨28974, some 30579, 96.0, 96.0⟩,
    ⟨30580, some 32189, 96.0, 96.0⟩,
    ⟨32190, some 33795, 96.0, 96.0⟩,
    ⟨33796, some 35400, 96.0, 96.0⟩,
    ⟨35401, some 37129, 96.0, 96.0⟩,
    ⟨37130, some 38855, 96.0, 96.0⟩,
    ⟨38856, some 40586, 96.0, 96.0⟩,
    ⟨40587, some 42313, 96.0, 96.0⟩,
    ⟨42314, some 44046, 96.0, 96.0⟩,
    ⟨44047, some 45776, 96.0, 96.0⟩,
    ⟨45777, some 47546, 96.0, 96.0⟩,
    ⟨47547, some 49318, 96.0, 96.0⟩,
    ⟨49319, some 51092, 96.0, 96.0⟩,
    ⟨51093, some 52864, 96.0, 96.0⟩,
    ⟨52865, some 54641, 96.0, 96.0⟩,
    ⟨54642, some 56412, 96.0, 96.0⟩,
    ⟨56413, some 58184, 95.5, 95.6⟩,
    ⟨58185, some 59957, 94.8, 95.6⟩,
    ⟨59958, some 61895, 93.9, 95.6⟩,
    ⟨61896, some 65695, 92.4, 95.6⟩,
    ⟨65696, some 69492, 91.6, 95.2⟩,
    ⟨69493, some 73292, 90.5, 94.6⟩,
    ⟨73293, some 77094, 88.2, 94.2⟩,
    ⟨77095, some 80891, 85.9, 93.9⟩,
    ⟨80892, some 84693, 83.7, 93.2⟩,
    ⟨84694, some 88491, 81.2, 92.7⟩,
    ⟨88492, some 92291, 78.9, 92.2⟩,
    ⟨92292, some 96091, 76.7, 91.5⟩,
    ⟨96092, some 99889, 74.3, 90.9⟩,
    ⟨99890, some 103694, 72.1, 90.5⟩,
    ⟨103695, some 107492, 69.6, 90.2⟩,
    ⟨107493, some 111290, 67.3, 89.5⟩,
    ⟨111291, some 115090, 65.1, 89.1⟩,
    ⟨115091, some 118963, 62.7, 88.6⟩,
    ⟨118964, some 122857, 60.6, 87.9⟩,
    ⟨122858, some 126747, 58.5, 87.4⟩,
    ⟨126748, some 130638, 56.4, 87.0⟩,
    ⟨130639, some 134527, 54.2, 86.7⟩,
    ⟨134528, some 138420, 52.3, 86.0⟩,
    ⟨138421, some 142312, 50.4, 85.4⟩,
    ⟨142313, some 146205, 48.5, 85.0⟩,
    ⟨146206, some 150092, 46.5, 84.4⟩,
    ⟨150093, some 153982, 44.5, 84.0⟩,
    ⟨153983, some 157877, 42.5, 83.3⟩,
    ⟨157878, some 161766, 40.5, 82.7⟩,
    ⟨161767, some 165657, 38.5, 81.7⟩,
    ⟨165658, some 169547, 36.5, 81.4⟩,
    ⟨169548, some 173440, 36.5, 80.6⟩,
    ⟨173441, some 177335, 36.5, 79.7⟩,
    ⟨177336, some 181223, 36.5, 79.1⟩,
    ⟨181224, some 185114, 36.5, 78.2⟩,
    ⟨185115, some 189002, 36.5, 77.7⟩,
    ⟨189003, some 192896, 36.5, 76.9⟩,
    ⟨192897, some 196789, 36.5, 76.2⟩,
    ⟨196790, some 200681, 36.5, 75.5⟩,
    ⟨200682, some 204571, 36.5, 74.5⟩,
    ⟨204572, some 208458, 36.5, 74.0⟩,
    ⟨208459, some 212353, 36.5, 73.3⟩,
    ⟨212354, some 216242, 36.5, 72.5⟩,
    ⟨216243, some 220134, 36.5, 71.8⟩,
    ⟨220135, some 224026, 36.5, 71.2⟩,
    ⟨224027, some 227915, 36.5, 70.4⟩,
    ⟨227916, some 231807, 36.5, 69.6⟩,
    ⟨231808, some 235697, 36.5, 69.1⟩,
    ⟨235698, none, 36.5, 68.2⟩]

/-- The 2026 figures.

Art. 4 lid 1: «De maximum uurprijs bedraagt voor: a. dagopvang € 11,23; b. buitenschoolse opvang
€ 9,98; en c. gastouderopvang € 8,49.» Art. 8a lid 1: «a. 230 uren per kalendermaand; b. per
berekeningsjaar 230 uren, vermenigvuldigd met het aantal maanden [...]» Art. 8 lid 3: «Indien het
toetsingsinkomen, bedoeld in artikel 6, € 165.658, of meer bedraagt, ontvangt de ouder voor de
kosten van de kinderopvang van het eerste kind, bedoeld in artikel 3, een kinderopvangtoeslag
waarvan de hoogte 36,5 procent van die kosten betreft.» -/
@[artikel "Besluit kinderopvangtoeslag" "4, 8, 8a, bijlage I (tekst per 2026-01-01)"]
def p2026 : Parameters where
  maximumUurprijsDagopvang := 11.23
  maximumUurprijsBuitenschoolseOpvang := 9.98
  maximumUurprijsGastouderopvang := 8.49
  urenPerMaand := 230
  tabel := tabel2026
  inkomenVasteVoet := 165658
  percentageVasteVoet := 36.5

/-! ## The percentages (art. 6 and 8) -/

/-- The row of the table that holds `inkomen`: going down the table, the first row whose «tot en
met» the income does not pass; the last row («en hoger») takes every higher income.

Art. 6: «Voor de berekening van de kinderopvangtoeslag is de verdeling van de toetsingsinkomens in
inkomensgroepen in de bij dit besluit behorende bijlage I opgenomen.»
Model choice: an income with cents belongs to the band of its whole euros (`inkomen < tot en met
+ 1`). An income below € 0 is not in the table and gets row 1, as the official calculator does. An
empty table would give a row of 0%. -/
@[artikel "Besluit kinderopvangtoeslag" "6, bijlage I",
  modelkeuze "centen in de band van de hele euro's; negatief inkomen in rij 1"]
def rijVoorInkomen (inkomen : Euro) : List Rij → Rij
  | [] => ⟨0, none, 0, 0⟩
  | r :: rest =>
    match r.totEnMet with
    | none => r
    | some totEnMet => if inkomen < totEnMet + 1 then r else rijVoorInkomen inkomen rest

/-- The percentage for the first child at a toetsingsinkomen (the joint income with a partner).

Art. 8 lid 1: «De kinderopvangtoeslag wordt uitgedrukt in een percentage van de kosten van
kinderopvang.» Lid 2: «De percentages, bedoeld in het eerste lid, worden vermeld in bijlage I.»
Lid 3 (quoted at `p2026`) gives 36,5% from € 165.658; in 2026 the table says the same
(`vaste_voet_volgt_tabel`). -/
@[artikel "Besluit kinderopvangtoeslag" "8"]
def percentageEersteKind (p : Parameters) (inkomen : Euro) : ℚ :=
  if p.inkomenVasteVoet ≤ inkomen then p.percentageVasteVoet
  else (rijVoorInkomen inkomen p.tabel).eersteKind

/-- The percentage for every other child (art. 8 lid 1 and 2, bijlage I). -/
@[artikel "Besluit kinderopvangtoeslag" "8 lid 1 en 2"]
def percentageVolgendKind (p : Parameters) (inkomen : Euro) : ℚ :=
  (rijVoorInkomen inkomen p.tabel).volgendKind

/-! ## Hours and costs per child -/

/-- The care of one child in one month. -/
@[modelkeuze "opvang van één kind in één maand als invoer"]
structure Opvang where
  /-- The kind of care. -/
  soort : Opvangsoort
  /-- The hours of care paid for this month. -/
  uren : ℚ
  /-- The price per hour paid (total paid costs / hours if the bill is not per hour). -/
  prijsPerUur : Euro

attribute [artikel "Besluit kinderopvangtoeslag" "4 lid 1"] Opvang.soort
attribute [artikel "Besluit kinderopvangtoeslag" "1 onderdeel d, 8a"] Opvang.uren
attribute [artikel "Besluit kinderopvangtoeslag" "1 onderdeel d, 4 lid 2"] Opvang.prijsPerUur

/-- A child in paid care, given by its care in each month (0 hours in a month without care). -/
@[modelkeuze "een kind als zijn opvang per maand"]
structure Kind where
  /-- The care in month `m`. -/
  opvang : ℕ → Opvang

attribute [artikel "Besluit kinderopvangtoeslag" "2, 3"] Kind.opvang

/-- The children in care and, for the year maximum of art. 8a, the number of months in which the
parent and the partner worked or had another route of art. 8a lid 1 b. Without a partner, leave
`maandenPartner` at 12. -/
@[modelkeuze "kinderen en maanden met recht als invoer"]
structure Gezin where
  /-- The children in paid care this year. -/
  kinderen : List Kind
  /-- The months of art. 8a lid 1 b of the parent who applies. -/
  maandenAanvrager : ℕ := 12
  /-- The months of art. 8a lid 1 b of the partner (12 if there is no partner). -/
  maandenPartner : ℕ := 12

attribute [artikel "Besluit kinderopvangtoeslag" "2, 3"] Gezin.kinderen
attribute [artikel "Besluit kinderopvangtoeslag" "8a lid 1 onderdeel b, lid 2"]
  Gezin.maandenAanvrager Gezin.maandenPartner

/-- The maximum uurprijs for a kind of care (art. 4 lid 1). -/
@[artikel "Besluit kinderopvangtoeslag" "4 lid 1"]
def maximumUurprijs (p : Parameters) : Opvangsoort → Euro
  | .dagopvang => p.maximumUurprijsDagopvang
  | .buitenschoolseOpvang => p.maximumUurprijsBuitenschoolseOpvang
  | .gastouderopvang => p.maximumUurprijsGastouderopvang

/-- The year maximum of hours per child: 230 times the months of the parent or partner with the
fewest months.

Art. 8a lid 1: «[...] bedraagt voor ieder kind niet meer dan: [...] b. per berekeningsjaar 230 uren,
vermenigvuldigd met het aantal maanden waarin de ouder of partner in dat berekeningsjaar: 1°.
arbeid heeft verricht [...]» Lid 2: «[...] wordt uitgegaan van het aantal uren van de ouder of
partner die in dat berekeningsjaar het minste aantal maanden heeft gewerkt [...]» -/
@[artikel "Besluit kinderopvangtoeslag" "8a lid 1 onderdeel b en lid 2"]
def jaarmaximumUren (p : Parameters) (g : Gezin) : ℚ :=
  p.urenPerMaand * min g.maandenAanvrager g.maandenPartner

/-- The hours of child `k` that count in month `m`: at most 230 in the month, and at most what is
left of the year maximum after the earlier months.

Art. 8a lid 1: «Het aantal uren kinderopvang dat voor kinderopvangtoeslag in aanmerking komt,
bedraagt voor ieder kind niet meer dan: a. 230 uren per kalendermaand; b. per berekeningsjaar 230
uren, vermenigvuldigd met het aantal maanden [...]»
Hours in a month in which nobody worked still count, within the year maximum: the right is for
the year (handboek hoofdstuk 22: «Jaarrecht»). Model choice: the law does not say which months
lose hours when the year maximum binds; the model uses it up in calendar order. -/
@[artikel "Besluit kinderopvangtoeslag" "8a lid 1",
  modelkeuze "jaarmaximum op volgorde van de maanden verbruikt (de wet zwijgt)"]
def urenDieTellen (p : Parameters) (jaarmaximum : ℚ) (k : Kind) (m : ℕ) : ℚ :=
  let urenInMaand := fun j => min (k.opvang j).uren p.urenPerMaand
  let eerder := ((maanden.filter (· < m)).map urenInMaand).sum
  min (urenInMaand m) (verminderdTotNihil jaarmaximum eerder)

/-- The kosten van kinderopvang of one child: the hours times the price, at most the maximum
uurprijs.

Art. 1 d: «kosten van kinderopvang: het aantal uren kinderopvang per kind, vermenigvuldigd met de
voor die kinderopvang te betalen prijs [...]» Art. 4 lid 2: «Indien de prijs per uur kinderopvang
hoger ligt dan de maximum uurprijs wordt bij de bepaling van de hoogte van de kinderopvangtoeslag
per kind in plaats van de prijs per uur kinderopvang de maximum uurprijs in aanmerking genomen.» -/
@[artikel "Besluit kinderopvangtoeslag" "1 onderdeel d, 4 lid 2"]
def kosten (p : Parameters) (uren : ℚ) (o : Opvang) : Euro :=
  uren * min o.prijsPerUur (maximumUurprijs p o.soort)

/-! ## The toeslag for one month -/

/-- The hours that count and the costs of one child in one month. -/
@[modelkeuze "uren en kosten van één kind in één maand"]
structure UrenEnKosten where
  /-- The hours that count. -/
  uren : ℚ
  /-- The kosten van kinderopvang. -/
  kosten : Euro

attribute [artikel "Besluit kinderopvangtoeslag" "3 lid 2, 8a"] UrenEnKosten.uren
attribute [artikel "Besluit kinderopvangtoeslag" "1 onderdeel d, 3 lid 3"] UrenEnKosten.kosten

/-- The first child: the child with the most hours, and with as many hours the highest costs.

Art. 3 lid 2: «Het kind met het hoogste aantal uren kinderopvang wordt [...] als eerste kind
beschouwd.» Lid 3: «In het geval meer kinderen van een ouder een zelfde aantal uren gebruik maken
van kinderopvang, wordt het kind met de hoogste kosten van kinderopvang als eerste kind
beschouwd.» Lid 4 lets Dienst Toeslagen choose between children with equal hours and costs; the
amount is the same whichever it picks, so the model takes the first in the list.
Model choice: hours and costs after the caps, as in the Dienst Toeslagen brochure. -/
@[artikel "Besluit kinderopvangtoeslag" "3",
  modelkeuze "eerste kind op de uren na het maximum (brochure Dienst Toeslagen)"]
def eersteKind (kinderen : List UrenEnKosten) : UrenEnKosten :=
  kinderen.foldl
    (fun eerste k =>
      if eerste.uren < k.uren ∨ (eerste.uren = k.uren ∧ eerste.kosten < k.kosten) then k
      else eerste)
    ⟨0, 0⟩

/-- The toeslag for one month: the first child's costs at the first-child percentage, the other
children's costs at the percentage for a next child.

Art. 2: «De hoogte van de kinderopvangtoeslag wordt voor iedere kalendermaand afzonderlijk
bepaald.» Art. 3 lid 1: «Indien meer dan één kind van een ouder gebruik maakt van kinderopvang,
wordt voor de kinderopvangtoeslag onderscheid gemaakt tussen het eerste kind en de overige
kinderen.» -/
@[artikel "Besluit kinderopvangtoeslag" "2, 3 lid 1, 8 lid 1"]
def toeslagInMaand (percentageEerste percentageVolgend : ℚ) (kinderen : List UrenEnKosten) :
    Euro :=
  let eerste := (eersteKind kinderen).kosten
  let alleKosten := (kinderen.map UrenEnKosten.kosten).sum
  pct percentageEerste * eerste + pct percentageVolgend * (alleKosten - eerste)

/-- The kinderopvangtoeslag for month `m`. The income is the claimant's toetsingsinkomen plus the
partner's in a month with a partner (Awir art. 7 lid 1); medebewoners do not count. -/
@[artikel "Besluit kinderopvangtoeslag" "2, 3, 8; Awir 7 lid 1"]
def bedragInMaand (p : Parameters) (h : Huishouden) (g : Gezin) (m : ℕ) : Euro :=
  let inkomen := gezamenlijkInkomen h m
  let kinderen := g.kinderen.map fun k =>
    let uren := urenDieTellen p (jaarmaximumUren p g) k m
    ({ uren := uren, kosten := kosten p uren (k.opvang m) } : UrenEnKosten)
  toeslagInMaand (percentageEersteKind p inkomen) (percentageVolgendKind p inkomen) kinderen

/-- The yearly amount before rounding: the twelve monthly amounts added up. -/
@[artikel "Besluit kinderopvangtoeslag" "2; Awir 2 lid 1 onderdeel b"]
def somMaandbedragen (p : Parameters) (h : Huishouden) (g : Gezin) : Euro :=
  (maanden.map (bedragInMaand p h g)).sum

/-- The kinderopvangtoeslag awarded for the year: rounded, and nil below € 24 (Awir art. 14 lid 4
and 5). There is no wealth test: the Wko does not make the right depend on wealth (Awir art. 7
lid 3 applies only where a regeling says so). -/
@[artikel "Besluit kinderopvangtoeslag" "2; Awir 14 lid 4 en 5"]
def kinderopvangtoeslag (p : Parameters) (h : Huishouden) (g : Gezin) : ℤ :=
  tegemoetkoming (somMaandbedragen p h g)

/-! ## Helpers -/

/-- If some row of `l₁` is open or holds the income, the row found lies in `l₁`. -/
lemma rijVoorInkomen_mem (x : Euro) (l₁ l₂ : List Rij)
    (h : ∃ r ∈ l₁, r.totEnMet = none ∨ ∃ t ∈ r.totEnMet, x < t + 1) :
    rijVoorInkomen x (l₁ ++ l₂) ∈ l₁ := by
  induction l₁ with
  | nil => simp at h
  | cons r rest ih =>
    simp only [List.cons_append, rijVoorInkomen]
    rcases ht : r.totEnMet with _ | t
    · exact List.mem_cons_self
    · by_cases hx : x < t + 1
      · simp only [hx, ↓reduceIte]
        exact List.mem_cons_self
      · simp only [hx, ↓reduceIte]
        apply List.mem_cons_of_mem
        apply ih
        obtain ⟨r', hr', h'⟩ := h
        rcases List.mem_cons.mp hr' with rfl | hr'
        · rcases h' with h' | ⟨t', ht', h'⟩
          · rw [ht] at h'; cases h'
          · rw [ht, Option.mem_def, Option.some_inj] at ht'
            subst ht'
            exact absurd h' hx
        · exact ⟨r', hr', h'⟩

/-- Rows whose band the income has passed can be skipped. -/
lemma rijVoorInkomen_overslaan (x : Euro) (l₁ l₂ : List Rij)
    (h : ∀ r ∈ l₁, ∃ t ∈ r.totEnMet, t + 1 ≤ x) :
    rijVoorInkomen x (l₁ ++ l₂) = rijVoorInkomen x l₂ := by
  induction l₁ with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨t, ht, htx⟩ := h r List.mem_cons_self
    rw [Option.mem_def] at ht
    have hx : ¬ x < t + 1 := by linarith
    simp only [List.cons_append, rijVoorInkomen, ht, hx, ↓reduceIte]
    exact ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')

/-- The 2026 percentage for the first child, written out. -/
lemma percentageEersteKind_p2026 (x : Euro) : percentageEersteKind p2026 x
    = if 165658 ≤ x then 36.5 else (rijVoorInkomen x tabel2026).eersteKind := rfl

/-- The 2026 percentage for a next child, written out. -/
lemma percentageVolgendKind_p2026 (x : Euro) :
    percentageVolgendKind p2026 x = (rijVoorInkomen x tabel2026).volgendKind := rfl

/-! ## Results -/

/-- The 2026 table has no gaps and no overlaps: it starts at € 0, each band ends one euro before
the next starts, and only the last band is open («en hoger») (Besluit bijlage I). -/
theorem tabel2026_sluit_aan :
    tabel2026.head?.map Rij.vanaf = some 0 ∧
      tabel2026.IsChain (fun r s => r.totEnMet = some (s.vanaf - 1)) ∧
      tabel2026.getLast?.map Rij.totEnMet = some none := by
  decide +kernel

/-- In the 2026 table both percentages never rise with income, and a next child never gets less
than the first child (Besluit bijlage I). -/
theorem tabel2026_dalend :
    tabel2026.IsChain (fun r s => s.eersteKind ≤ r.eersteKind ∧ s.volgendKind ≤ r.volgendKind) ∧
      ∀ r ∈ tabel2026, r.eersteKind ≤ r.volgendKind := by
  decide +kernel

/-- Art. 8 lid 3 adds nothing in 2026: from € 165.658 the table itself gives the first child
36,5% (Besluit art. 8 lid 2 and 3). -/
theorem vaste_voet_volgt_tabel {x : Euro} (hx : 165658 ≤ x) :
    (rijVoorInkomen x tabel2026).eersteKind = 36.5 := by
  have hvoor : ∀ r ∈ tabel2026.take 50, ∃ t ∈ r.totEnMet, t + 1 ≤ 165658 := by decide +kernel
  have hna : ∀ r ∈ tabel2026.drop 50, r.eersteKind = 36.5 := by decide +kernel
  obtain ⟨r, hr, hopen⟩ : ∃ r ∈ tabel2026.drop 50, r.totEnMet = none := by decide +kernel
  rw [← List.take_append_drop 50 tabel2026, rijVoorInkomen_overslaan]
  · apply hna
    simpa using rijVoorInkomen_mem x (tabel2026.drop 50) [] ⟨r, hr, Or.inl hopen⟩
  · intro r hr
    obtain ⟨t, ht, h⟩ := hvoor r hr
    exact ⟨t, ht, by linarith⟩

/-- No income ceiling: at every income the first child gets at least 36,5% of the costs and every
other child at least 68,2%, and nobody gets more than 96% (Besluit art. 8, bijlage I). -/
theorem percentages_begrensd (x : Euro) :
    36.5 ≤ percentageEersteKind p2026 x ∧ percentageEersteKind p2026 x ≤ 96 ∧
      68.2 ≤ percentageVolgendKind p2026 x ∧ percentageVolgendKind p2026 x ≤ 96 := by
  have hrij : ∀ r ∈ tabel2026, (36.5 ≤ r.eersteKind ∧ r.eersteKind ≤ 96) ∧
      68.2 ≤ r.volgendKind ∧ r.volgendKind ≤ 96 := by decide +kernel
  obtain ⟨r, hr, hopen⟩ : ∃ r ∈ tabel2026, r.totEnMet = none := by decide +kernel
  have hmem := rijVoorInkomen_mem x tabel2026 [] ⟨r, hr, Or.inl hopen⟩
  rw [List.append_nil] at hmem
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hrij _ hmem
  rw [percentageEersteKind_p2026, percentageVolgendKind_p2026]
  by_cases hv : (165658 : ℚ) ≤ x
  · simp only [hv, ↓reduceIte]
    exact ⟨by norm_num, by norm_num, h3, h4⟩
  · simp only [hv, ↓reduceIte]
    exact ⟨h1, h2, h3, h4⟩

/-- Up to a joint income of € 56.412 income does not matter: both percentages are 96% (Besluit
bijlage I). -/
theorem zesennegentig_procent_tot_56412 {x : Euro} (hx : x < 56413) :
    percentageEersteKind p2026 x = 96 ∧ percentageVolgendKind p2026 x = 96 := by
  have hrij : ∀ r ∈ tabel2026.take 20, r.eersteKind = 96 ∧ r.volgendKind = 96 := by
    decide +kernel
  obtain ⟨r, hr, t, ht, h⟩ :
      ∃ r ∈ tabel2026.take 20, ∃ t ∈ r.totEnMet, 56413 ≤ t + 1 := by decide +kernel
  have hmem := rijVoorInkomen_mem x (tabel2026.take 20) (tabel2026.drop 20)
    ⟨r, hr, Or.inr ⟨t, ht, by linarith⟩⟩
  rw [List.take_append_drop] at hmem
  obtain ⟨h1, h2⟩ := hrij _ hmem
  have hv : ¬ (165658 : ℚ) ≤ x := by linarith
  rw [percentageEersteKind_p2026, percentageVolgendKind_p2026]
  simp only [hv, ↓reduceIte]
  exact ⟨h1, h2⟩

/-- One more hour of care can lower the toeslag. At an income of € 170.000 (36,5% and 80,6%), a
child in dagopvang at € 11,23 and a child at a gastouder at € 8,49 for 100 hours: with 99 hours of
dagopvang the gastouder child is first and the month gives € 1.205,97162; with 100 hours the
dagopvang child is first (same hours, higher costs) and it gives € 1.094,189 (Besluit art. 3). -/
theorem meer_uren_minder_toeslag :
    bedragInMaand p2026 { toetsingsinkomen := 170000 }
        { kinderen := [⟨fun _ => ⟨.dagopvang, 99, 11.23⟩⟩,
                       ⟨fun _ => ⟨.gastouderopvang, 100, 8.49⟩⟩] } 1 = 1205.97162 ∧
      bedragInMaand p2026 { toetsingsinkomen := 170000 }
        { kinderen := [⟨fun _ => ⟨.dagopvang, 100, 11.23⟩⟩,
                       ⟨fun _ => ⟨.gastouderopvang, 100, 8.49⟩⟩] } 1 = 1094.189 := by
  decide +kernel

/-- One euro of income can cost € 774,87 a year: one child in dagopvang 230 hours a month at the
maximum price all year (€ 30.994,80) goes from 83,7% to 81,2% when the joint income goes from
€ 84.693 to € 84.694. No band edge lowers the first-child rate by more than these 2,5 points, so
for one child this is the largest jump (Besluit bijlage I). -/
theorem grootste_sprong :
    tabel2026.IsChain (fun r s => r.eersteKind - s.eersteKind ≤ 2.5) ∧
    somMaandbedragen p2026 { toetsingsinkomen := 84693 }
        { kinderen := [⟨fun _ => ⟨.dagopvang, 230, 11.23⟩⟩] }
      - somMaandbedragen p2026 { toetsingsinkomen := 84694 }
        { kinderen := [⟨fun _ => ⟨.dagopvang, 230, 11.23⟩⟩] } = 774.87 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 84693 }
        { kinderen := [⟨fun _ => ⟨.dagopvang, 230, 11.23⟩⟩] } = 25943 ∧
      kinderopvangtoeslag p2026 { toetsingsinkomen := 84694 }
        { kinderen := [⟨fun _ => ⟨.dagopvang, 230, 11.23⟩⟩] } = 25168 := by
  decide +kernel

/-- A price above the maximum uurprijs adds nothing: the costs count at the maximum price
(Besluit art. 4 lid 2). -/
theorem kosten_boven_maximum (p : Parameters) (uren : ℚ) (o : Opvang)
    (h : maximumUurprijs p o.soort ≤ o.prijsPerUur) :
    kosten p uren o = uren * maximumUurprijs p o.soort := by
  rw [kosten, min_eq_right h]

/-- No child ever counts more than 230 hours in a month (Besluit art. 8a lid 1 a). -/
theorem hoogstens_230_uren (g : Gezin) (k : Kind) (m : ℕ) :
    urenDieTellen p2026 (jaarmaximumUren p2026 g) k m ≤ 230 := by
  simp only [urenDieTellen]
  exact (min_le_left _ _).trans (min_le_right _ _)

end NlTax.Toeslagen.Kinderopvangtoeslag
