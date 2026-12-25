import NlTax.Heffingskortingen

/-!
# Box 1 losses: verlies uit werk en woning (afdeling 3.13 Wet IB 2001)

When the income of box 1 is negative in a year, that amount is a loss. It is set off against the
box 1 income of the three years before and the nine years after.

In this file
1. The two terms, three and nine years (`p2027`, `p2026`, `p2025`).
2. The loss of a year, and the part of it that comes from a business (art. 3.148).
3. Which years a loss can reach (`binnenTermijn`) and who goes first (`verrekendPerJaar`)
   (art. 3.150 lid 1 and 5).
4. The set-off year by year, back and forward (`verrekenJaar`, `verrekenJaren`).
5. What set-off saves after the tax credits (`belastingvoordeel`).

The input is the inkomen uit werk en woning of each year (art. 3.1 lid 2): everything in box 1 added
up with its sign, minus the persoonsgebonden aftrek. That aftrek stops at nil (art. 6.2 lid 1), so
it never makes a loss. `NlTax.Inkomstenbelasting.inkomenWerkEnWoning` computes the amount.

Left out
* Te conserveren inkomen (art. 3.149): the caller leaves it out of the income.
* Eight years back for uninsured damage of conscientious objectors (art. 3.150 lid 3 and 4).
* The loss that passes to the partner at death (art. 3.150 lid 6) and the losses of a former bv,
  which go only against the profit of that business (lid 7).
* Non-residents (art. 3.150 lid 2, 7.2).
* Procedure: decisions, revision, the provisional 80% (art. 3.151 to 3.153, UR IB 2001 art. 23).

Open legal question
* Whether the belastbaar inkomen of a loss year is negative or nil (`belastbaarInkomen`).

Good to know
* The law has no rounding rule here; every amount is exact.
* Set-off is compulsory, also in a year where it saves no tax (Hof Arnhem-Leeuwarden 19 April 2017,
  ECLI:NL:GHARL:2017:3301, r.o. 4.6).
* There is no yearly maximum. The limit of € 1.000.000 plus 50% is for company tax (art. 20 Wet Vpb
  1969).
-/

namespace NlTax.Box1.Verliezen

open NlTax

/-! ## 1. The terms -/

/-- How many years back and forward a loss can be used. Afdeling 3.13 has no other figures. -/
@[artikel "Wet IB 2001" "3.150 lid 1"]
structure Parameters where
  /-- How many calendar years before the loss year count: «de drie voorafgaande». -/
  jarenTerug : ℕ
  /-- How many calendar years after the loss year count: «de negen volgende». -/
  jarenVooruit : ℕ

attribute [artikel "Wet IB 2001" "3.150 lid 1"] Parameters.jarenTerug Parameters.jarenVooruit

/-- The terms in force on 1 January 2026 (text unchanged since 1 January 2015).

«Het verlies uit werk en woning wordt verrekend met de inkomens uit werk en woning van de drie
voorafgaande en de negen volgende kalenderjaren.» -/
@[artikel "Wet IB 2001" "3.150 lid 1 (tekst per 2026-01-01)"]
def p2026 : Parameters where
  jarenTerug := 3
  jarenVooruit := 9

/-- The terms in force on 1 January 2025: the same text as in 2026. -/
@[artikel "Wet IB 2001" "3.150 lid 1 (tekst per 2025-01-01)"]
def p2025 : Parameters where
  jarenTerug := 3
  jarenVooruit := 9

/-- The terms in force on 1 January 2027: the same text as in 2026. -/
@[artikel "Wet IB 2001" "3.150 lid 1 (tekst per 2027-01-01)"]
def p2027 : Parameters where
  jarenTerug := 3
  jarenVooruit := 9

/-! ## 2. The loss of a year (art. 3.148) -/

/-- The loss of a year, from the inkomen uit werk en woning of that year.

Art. 3.148 lid 1: «Indien de berekening van het inkomen uit werk en woning leidt tot een negatief
bedrag wordt dit aangemerkt als verlies uit werk en woning.»
So a business loss first meets the wages and other box 1 income of the same year. -/
@[artikel "Wet IB 2001" "3.148 lid 1"]
def verliesUitWerkEnWoning (inkomen : Euro) : Euro := max 0 (-inkomen)

/-- The part of the loss that comes from a business.

Art. 3.148 lid 2: «Indien de berekening van de belastbare winst uit onderneming leidt tot een
negatief bedrag, wordt dit tot ten hoogste het verlies uit werk en woning aangemerkt als
ondernemingsverlies.»
It is a separate figure on the assessment (art. 3.151 lid 3). It changes the set-off only in the
cases of art. 3.150 lid 3, 4 and 7, which are left out here. -/
@[artikel "Wet IB 2001" "3.148 lid 2"]
def ondernemingsverlies (belastbareWinst inkomen : Euro) : Euro :=
  if belastbareWinst < 0 then min (-belastbareWinst) (verliesUitWerkEnWoning inkomen) else 0

/-- Belastbaar inkomen uit werk en woning: the income minus the losses set off against it.

Art. 3.1 lid 1: «Belastbaar inkomen uit werk en woning is het inkomen uit werk en woning verminderd
met de te verrekenen verliezen uit werk en woning (afdeling 3.13).»
Model choice: in a loss year it stays the negative amount. The article has no floor, and
assessments show both nil and the negative amount. -/
@[artikel "Wet IB 2001" "3.1 lid 1",
  modelkeuze "belastbaar inkomen van een verliesjaar blijft negatief; de wet noemt geen ondergrens"]
def belastbaarInkomen (inkomen teVerrekenenVerliezen : Euro) : Euro :=
  inkomen - teVerrekenenVerliezen

/-! ## 3. Which years, and in which order (art. 3.150 lid 1 and 5) -/

/-- An amount of one calendar year: what is left of a loss, an income still open to a loss, or the
part of either that is set off. -/
@[modelkeuze "een bedrag met zijn kalenderjaar, voor verliezen en voor inkomens"]
structure Jaarbedrag where
  /-- The year of the loss or of the income. -/
  jaar : ℕ
  /-- The amount, nil or more. -/
  bedrag : Euro
  deriving DecidableEq

attribute [artikel "Wet IB 2001" "3.150 lid 1 en 5"] Jaarbedrag.jaar Jaarbedrag.bedrag
attribute [modelkeuze "afgeleide gelijkheidstoets, nodig voor de rekentests"]
  instDecidableEqJaarbedrag instDecidableEqJaarbedrag.decEq

/-- The sum over the years of a list. -/
@[modelkeuze "hulpfunctie: som van jaarbedragen"]
def som (l : List Jaarbedrag) : Euro := (l.map Jaarbedrag.bedrag).sum

/-- A loss of `verliesjaar` can be set off against the income of `inkomensjaar`.

Art. 3.150 lid 1: «Het verlies uit werk en woning wordt verrekend met de inkomens uit werk en woning
van de drie voorafgaande en de negen volgende kalenderjaren.»
Whole calendar years; the loss year itself is not one of them. -/
@[artikel "Wet IB 2001" "3.150 lid 1"]
abbrev binnenTermijn (p : Parameters) (verliesjaar inkomensjaar : ℕ) : Prop :=
  inkomensjaar ≠ verliesjaar ∧
    verliesjaar ≤ inkomensjaar + p.jarenTerug ∧ inkomensjaar ≤ verliesjaar + p.jarenVooruit

/-- Sets `bedrag` off against the years of a list, earliest first: the part that each year takes.

Art. 3.150 lid 5: «De verrekening vindt plaats in de volgorde waarin de verliezen zijn ontstaan en
de inkomens zijn genoten.»
It works in both directions: one income against several losses (the oldest loss first), and one
loss against several incomes (the earliest income first). The list runs from early to late
(`volgorde_blijft`). Each year takes as much as it can, so the only limit is what is there
(GHARL:2017:3301, r.o. 4.4). -/
@[artikel "Wet IB 2001" "3.150 lid 5"]
def verrekendPerJaar : Euro → List Jaarbedrag → List Jaarbedrag
  | _, [] => []
  | bedrag, v :: rest =>
    ⟨v.jaar, min bedrag v.bedrag⟩ :: verrekendPerJaar (bedrag - min bedrag v.bedrag) rest

/-- What is left of each year of the list after `verrekendPerJaar`; nil for a year used up. -/
@[artikel "Wet IB 2001" "3.150 lid 5"]
def restantPerJaar : Euro → List Jaarbedrag → List Jaarbedrag
  | _, [] => []
  | bedrag, v :: rest =>
    ⟨v.jaar, v.bedrag - min bedrag v.bedrag⟩ :: restantPerJaar (bedrag - min bedrag v.bedrag) rest

/-! ## 4. The set-off year by year -/

/-- The loss position of one person at the end of a year. Losses are personal: partners each have
their own.

Start with the last year done, for example
`⟨2025, [⟨2023, 10000⟩, ⟨2024, 20000⟩, ⟨2025, 5000⟩], []⟩` for someone without old losses. -/
@[artikel "Wet IB 2001" "3.150 lid 1 en 5"]
structure Verliesstand where
  /-- The last year processed. -/
  jaar : ℕ
  /-- What is still open to a later loss of the belastbaar inkomen of past years, earliest first. It
  is nil or more; a loss year has nothing open and can be left out. The next step drops the years
  that have gone out of reach. -/
  openInkomens : List Jaarbedrag
  /-- What is left of earlier losses, oldest first. A loss used up stays at nil until its term ends;
  the next step drops expired losses. -/
  verliezen : List Jaarbedrag

attribute [artikel "Wet IB 2001" "3.150 lid 1 en 5"] Verliesstand.jaar Verliesstand.openInkomens
  Verliesstand.verliezen

/-- The result of the set-off of one year. -/
@[artikel "Wet IB 2001" "3.1 lid 1, 3.150"]
structure Jaarverrekening where
  /-- The part of each earlier loss set off against the income of this year. -/
  gebruikt : List Jaarbedrag
  /-- The loss of this year, set off against earlier years: the part per income year. Those
  assessments go down by a separate decision (art. 3.152 lid 1). -/
  achterwaarts : List Jaarbedrag
  /-- The position after the year. -/
  stand : Verliesstand

attribute [artikel "Wet IB 2001" "3.1 lid 1, 3.150 lid 1 en 5"] Jaarverrekening.gebruikt
attribute [artikel "Wet IB 2001" "3.150 lid 1 en 5, 3.152 lid 1"] Jaarverrekening.achterwaarts
attribute [artikel "Wet IB 2001" "3.150"] Jaarverrekening.stand

/-- The earlier losses set off against the income of this year, in total. A loss of one of the next
three years can still add to it. -/
@[artikel "Wet IB 2001" "3.1 lid 1"]
def Jaarverrekening.verrekend (r : Jaarverrekening) : Euro := som r.gebruikt

/-- The losses that can be set off against the income of the year after `s.jaar`. -/
@[artikel "Wet IB 2001" "3.150 lid 1"]
def Verliesstand.bruikbareVerliezen (p : Parameters) (s : Verliesstand) : List Jaarbedrag :=
  s.verliezen.filter fun v => binnenTermijn p v.jaar (s.jaar + 1)

/-- The earlier incomes that a loss of the year after `s.jaar` can reach. -/
@[artikel "Wet IB 2001" "3.150 lid 1"]
def Verliesstand.bereikbareInkomens (p : Parameters) (s : Verliesstand) : List Jaarbedrag :=
  s.openInkomens.filter fun o => binnenTermijn p (s.jaar + 1) o.jaar

/-- The set-off for the year after `s.jaar`, with the inkomen uit werk en woning of that year.

Art. 3.150 lid 1 and 5. A positive income takes the old losses, oldest first; what is left stays
open for a loss of the next three years. A negative income is a loss (art. 3.148 lid 1): it first
goes back, earliest year first, and the rest is carried forward. Losses and incomes out of reach
are dropped: an expired box 1 loss is worth nothing. -/
@[artikel "Wet IB 2001" "3.148 lid 1, 3.150 lid 1 en 5"]
def verrekenJaar (p : Parameters) (s : Verliesstand) (inkomen : Euro) : Jaarverrekening :=
  let jaar := s.jaar + 1
  let verliezen := s.bruikbareVerliezen p
  let inkomens := s.bereikbareInkomens p
  if 0 ≤ inkomen then
    let gebruikt := verrekendPerJaar inkomen verliezen
    { gebruikt := gebruikt
      achterwaarts := []
      stand :=
        { jaar := jaar
          openInkomens := inkomens ++ [⟨jaar, belastbaarInkomen inkomen (som gebruikt)⟩]
          verliezen := restantPerJaar inkomen verliezen } }
  else
    let verlies := verliesUitWerkEnWoning inkomen
    let terug := verrekendPerJaar verlies inkomens
    { gebruikt := []
      achterwaarts := terug
      stand :=
        { jaar := jaar
          openInkomens := restantPerJaar verlies inkomens
          verliezen := verliezen ++ [⟨jaar, verlies - som terug⟩] } }

/-- The set-off for consecutive years, starting after `s.jaar`. -/
@[modelkeuze "verliesverrekening over opeenvolgende jaren"]
def verrekenJaren (p : Parameters) : Verliesstand → List Euro → List Jaarverrekening
  | _, [] => []
  | s, x :: xs => verrekenJaar p s x :: verrekenJaren p (verrekenJaar p s x).stand xs

/-- The years of a list run up, each year once, to `jaar` at the latest. -/
@[modelkeuze "voorwaarde op een lijst: de jaren lopen op, tot en met het laatst verwerkte jaar"]
def opVolgorde (jaar : ℕ) (l : List Jaarbedrag) : Prop :=
  (l.map Jaarbedrag.jaar).Pairwise (· < ·) ∧ ∀ j ∈ l.map Jaarbedrag.jaar, j ≤ jaar

/-- A position that can exist: no negative amounts, and no unused loss next to an open income (the
loss would have gone there). It stays so after every year (`geldig_blijft`). -/
@[modelkeuze "voorwaarde op een beginstand: geen ongebruikt verlies naast een open inkomen"]
def Verliesstand.geldig (s : Verliesstand) : Prop :=
  (∀ v ∈ s.verliezen, 0 ≤ v.bedrag) ∧ (∀ o ∈ s.openInkomens, 0 ≤ o.bedrag) ∧
    (som s.verliezen = 0 ∨ som s.openInkomens = 0)

/-! ## 5. What set-off saves -/

/-- What the set-off of losses saves in one year: the amount due without it minus the amount due
with it. `heffingZonder` and `heffingMet` are the gecombineerde inkomensheffing of that year.

Art. 8.8: «De gecombineerde heffingskorting bedraagt maximaal het bedrag van de gecombineerde
inkomensheffing.»
Both sides use the same person `q`: the credits depend on the verzamelinkomen, which is before
loss set-off (art. 2.18 a), and on the arbeidsinkomen. Only the maximum of art. 8.8 is applied
again, to the lower levy, and the credit above it is lost (Kamerstuk 26 727, nr. 7, p. 91). The
payout to a partner (art. 8.9) is left out. -/
@[artikel "Wet IB 2001" "2.18 a, 8.8"]
def belastingvoordeel (p : Heffingskortingen.Parameters) (q : Heffingskortingen.Persoon)
    (heffingZonder heffingMet : Euro) : Euro :=
  Heffingskortingen.verschuldigd p q heffingZonder - Heffingskortingen.verschuldigd p q heffingMet

/-! ## Helpers -/

lemma som_nil : som [] = 0 := rfl

lemma som_cons (v : Jaarbedrag) (l : List Jaarbedrag) : som (v :: l) = v.bedrag + som l := by
  simp [som]

lemma som_append (l m : List Jaarbedrag) : som (l ++ m) = som l + som m := by
  simp [som]

lemma som_nonneg {l : List Jaarbedrag} (h : ∀ v ∈ l, 0 ≤ v.bedrag) : 0 ≤ som l :=
  List.sum_nonneg (by simpa using h)

/-- A list splits into the part a test keeps and the part it drops. -/
lemma som_filter_split (f : Jaarbedrag → Bool) (l : List Jaarbedrag) :
    som l = som (l.filter f) + som (l.filter fun v => !f v) := by
  induction l with
  | nil => simp [som]
  | cons v l ih => cases h : f v <;> simp [h, som_cons, ih] <;> ring

/-- A part of a list that sums to nil, sums to nil. -/
lemma som_filter_nihil {l : List Jaarbedrag} (f : Jaarbedrag → Bool)
    (h : ∀ v ∈ l, 0 ≤ v.bedrag) (h0 : som l = 0) : som (l.filter f) = 0 := by
  have deel (g : Jaarbedrag → Bool) : 0 ≤ som (l.filter g) :=
    som_nonneg fun v hv => h v (List.mem_filter.mp hv).1
  linarith [som_filter_split f l, deel f, deel fun v => !f v]

/-- In total the smaller of the two sides is set off. -/
lemma som_verrekendPerJaar (l : List Jaarbedrag) :
    ∀ bedrag : Euro, 0 ≤ bedrag → (∀ v ∈ l, 0 ≤ v.bedrag) →
      som (verrekendPerJaar bedrag l) = min bedrag (som l) := by
  induction l with
  | nil => intro b hb _; simp [verrekendPerJaar, som, hb]
  | cons v l ih =>
    intro b hb h
    have hl : ∀ w ∈ l, 0 ≤ w.bedrag := fun w hw => h w (by simp [hw])
    have hs := som_nonneg hl
    rw [verrekendPerJaar, som_cons, som_cons, ih _ (by linarith [min_le_left b v.bedrag]) hl]
    grind

/-- What is left is the total minus what was set off. -/
lemma som_restantPerJaar (l : List Jaarbedrag) :
    ∀ bedrag : Euro, som (restantPerJaar bedrag l) = som l - som (verrekendPerJaar bedrag l) := by
  induction l <;> grind [restantPerJaar, verrekendPerJaar, som_cons, som_nil]

lemma restantPerJaar_nonneg (l : List Jaarbedrag) :
    ∀ bedrag : Euro, ∀ v ∈ restantPerJaar bedrag l, 0 ≤ v.bedrag := by
  induction l <;> grind [restantPerJaar]

/-- Only years of the list are used. -/
lemma jaar_verrekendPerJaar (l : List Jaarbedrag) :
    ∀ bedrag : Euro, ∀ v ∈ verrekendPerJaar bedrag l, ∃ w ∈ l, w.jaar = v.jaar := by
  induction l <;> grind [verrekendPerJaar]

lemma jaren_restantPerJaar (l : List Jaarbedrag) :
    ∀ bedrag : Euro, (restantPerJaar bedrag l).map Jaarbedrag.jaar = l.map Jaarbedrag.jaar := by
  induction l <;> simp_all [restantPerJaar]

lemma opVolgorde_restant {jaar : ℕ} {l : List Jaarbedrag} (h : opVolgorde jaar l) (bedrag : Euro) :
    opVolgorde (jaar + 1) (restantPerJaar bedrag l) := by
  unfold opVolgorde
  rw [jaren_restantPerJaar]
  exact ⟨h.1, fun j hj => Nat.le_succ_of_le (h.2 j hj)⟩

lemma opVolgorde_filter {jaar : ℕ} {l : List Jaarbedrag} (h : opVolgorde jaar l)
    (f : Jaarbedrag → Bool) : opVolgorde jaar (l.filter f) :=
  have hs := (List.filter_sublist (p := f) (l := l)).map Jaarbedrag.jaar
  ⟨h.1.sublist hs, fun j hj => h.2 j (hs.subset hj)⟩

lemma opVolgorde_nieuw_jaar {jaar : ℕ} {l : List Jaarbedrag} (h : opVolgorde jaar l)
    (bedrag : Euro) : opVolgorde (jaar + 1) (l ++ [⟨jaar + 1, bedrag⟩]) := by
  grind [opVolgorde]

lemma bruikbareVerliezen_nonneg {p : Parameters} {s : Verliesstand}
    (h : ∀ v ∈ s.verliezen, 0 ≤ v.bedrag) : ∀ v ∈ s.bruikbareVerliezen p, 0 ≤ v.bedrag :=
  fun v hv => h v (List.mem_filter.mp hv).1

lemma bereikbareInkomens_nonneg {p : Parameters} {s : Verliesstand}
    (h : ∀ o ∈ s.openInkomens, 0 ≤ o.bedrag) : ∀ o ∈ s.bereikbareInkomens p, 0 ≤ o.bedrag :=
  fun o ho => h o (List.mem_filter.mp ho).1

/-- Setting `bedrag` off against one side of a position keeps the position possible: the amounts
stay nil or more, and of that side and of `bedrag` at least one is used up. The other side `m` gets
what is left of `bedrag`. -/
lemma geldig_na_verrekening {l m : List Jaarbedrag} {bedrag : Euro} (jaar : ℕ) (hb : 0 ≤ bedrag)
    (hl : ∀ v ∈ l, 0 ≤ v.bedrag) (hm : ∀ v ∈ m, 0 ≤ v.bedrag) (h : som l = 0 ∨ som m = 0) :
    let rest : List Jaarbedrag := m ++ [⟨jaar, bedrag - som (verrekendPerJaar bedrag l)⟩]
    (∀ v ∈ restantPerJaar bedrag l, 0 ≤ v.bedrag) ∧ (∀ v ∈ rest, 0 ≤ v.bedrag) ∧
      (som (restantPerJaar bedrag l) = 0 ∨ som rest = 0) := by
  have hs := som_nonneg hl
  rw [som_restantPerJaar, som_verrekendPerJaar l _ hb hl]
  refine ⟨restantPerJaar_nonneg _ _, by grind, ?_⟩
  rw [som_append, som_cons, som_nil]
  grind

/-! ## Results -/

/-- The income of 2026 can be reduced by losses of 2017 to 2025, and later by losses of 2027, 2028
and 2029; so it is final only when the result of 2029 is known (art. 3.150 lid 1). -/
theorem verliesjaren_voor_inkomen_2026 (verliesjaar : ℕ) :
    binnenTermijn p2026 verliesjaar 2026 ↔
      (2017 ≤ verliesjaar ∧ verliesjaar ≤ 2025) ∨ (2027 ≤ verliesjaar ∧ verliesjaar ≤ 2029) := by
  simp only [binnenTermijn, p2026]
  omega

/-- A loss of 2026 reaches the incomes of 2023, 2024 and 2025 and those of 2027 to 2035, and no
others (art. 3.150 lid 1). -/
theorem inkomensjaren_voor_verlies_2026 (inkomensjaar : ℕ) :
    binnenTermijn p2026 2026 inkomensjaar ↔
      (2023 ≤ inkomensjaar ∧ inkomensjaar ≤ 2025) ∨
        (2027 ≤ inkomensjaar ∧ inkomensjaar ≤ 2035) := by
  simp only [binnenTermijn, p2026]
  omega

/-- When box 1 losses are set off, the earliest year goes first and later years get only what it
leaves over (art. 3.150 lid 5). It holds for several losses against one income, oldest loss first,
and for one loss against several incomes, earliest income first. -/
theorem oudste_eerst (ouder jonger : List Jaarbedrag) :
    ∀ bedrag : Euro, verrekendPerJaar bedrag (ouder ++ jonger) =
      verrekendPerJaar bedrag ouder
        ++ verrekendPerJaar (bedrag - som (verrekendPerJaar bedrag ouder)) jonger := by
  induction ouder with
  | nil => intro b; simp [verrekendPerJaar, som]
  | cons v l ih =>
    intro b
    rw [List.cons_append, verrekendPerJaar, ih, verrekendPerJaar, som_cons, List.cons_append,
      sub_sub]

/-- A loss position keeps its years in order: if they run from early to late, they still do after
the next year, so the first in the list is always the oldest (art. 3.150 lid 5). -/
theorem volgorde_blijft (p : Parameters) (s : Verliesstand) (inkomen : Euro)
    (hv : opVolgorde s.jaar s.verliezen) (ho : opVolgorde s.jaar s.openInkomens) :
    opVolgorde (s.jaar + 1) (verrekenJaar p s inkomen).stand.verliezen ∧
      opVolgorde (s.jaar + 1) (verrekenJaar p s inkomen).stand.openInkomens := by
  have hV : opVolgorde s.jaar (s.bruikbareVerliezen p) := opVolgorde_filter hv _
  have hO : opVolgorde s.jaar (s.bereikbareInkomens p) := opVolgorde_filter ho _
  unfold verrekenJaar
  split_ifs
  · exact ⟨opVolgorde_restant hV _, opVolgorde_nieuw_jaar hO _⟩
  · exact ⟨opVolgorde_nieuw_jaar hV _, opVolgorde_restant hO _⟩

/-- In a year with box 1 income, the old losses set off are the smaller of that income and the
losses still in term. There is no yearly maximum as in company tax, and no choice to use less
(art. 3.150). -/
theorem verrekend_is_minimum (p : Parameters) (s : Verliesstand) (inkomen : Euro)
    (h : 0 ≤ inkomen) (hs : ∀ v ∈ s.verliezen, 0 ≤ v.bedrag) :
    (verrekenJaar p s inkomen).verrekend = min inkomen (som (s.bruikbareVerliezen p)) := by
  simp only [verrekenJaar, h, ite_true, Jaarverrekening.verrekend]
  exact som_verrekendPerJaar _ _ h (bruikbareVerliezen_nonneg hs)

/-- Old losses bring the belastbaar inkomen down to nil at most, never below (art. 3.1 lid 1,
3.150; GHARL:2017:3301, r.o. 4.4). -/
theorem verrekening_tot_nihil (p : Parameters) (s : Verliesstand) (inkomen : Euro)
    (h : 0 ≤ inkomen) (hs : ∀ v ∈ s.verliezen, 0 ≤ v.bedrag) :
    0 ≤ belastbaarInkomen inkomen (verrekenJaar p s inkomen).verrekend ∧
      belastbaarInkomen inkomen (verrekenJaar p s inkomen).verrekend ≤ inkomen := by
  rw [verrekend_is_minimum p s inkomen h hs, belastbaarInkomen]
  have := le_min h (som_nonneg (bruikbareVerliezen_nonneg (p := p) hs))
  constructor <;> linarith [min_le_left inkomen (som (s.bruikbareVerliezen p))]

/-- A new loss goes back first, up to all the income still open in the three years before; only the
rest is carried forward (art. 3.150 lid 1 and 5). -/
theorem verlies_eerst_terug (p : Parameters) (s : Verliesstand) (inkomen : Euro)
    (h : inkomen < 0) (hs : ∀ o ∈ s.openInkomens, 0 ≤ o.bedrag) :
    som (verrekenJaar p s inkomen).achterwaarts = min (-inkomen) (som (s.bereikbareInkomens p)) ∧
      (verrekenJaar p s inkomen).stand.verliezen = s.bruikbareVerliezen p
        ++ [⟨s.jaar + 1, voorZoverMeerDan (-inkomen) (som (s.bereikbareInkomens p))⟩] := by
  have hv : verliesUitWerkEnWoning inkomen = -inkomen := max_eq_right (by linarith)
  have hm := som_verrekendPerJaar (s.bereikbareInkomens p) (-inkomen) (by linarith)
    (bereikbareInkomens_nonneg hs)
  simp only [verrekenJaar, not_le.mpr h, ite_false, hv]
  refine ⟨hm, ?_⟩
  rw [hm, voorZoverMeerDan]
  congr 3
  grind

/-- A loss is never used outside its term: every loss used is from a year that reaches this
income, and this year's loss goes only to incomes it can reach (art. 3.150 lid 1). -/
theorem verrekening_binnen_termijn (p : Parameters) (s : Verliesstand) (inkomen : Euro) :
    (∀ v ∈ (verrekenJaar p s inkomen).gebruikt, binnenTermijn p v.jaar (s.jaar + 1)) ∧
      ∀ o ∈ (verrekenJaar p s inkomen).achterwaarts, binnenTermijn p (s.jaar + 1) o.jaar := by
  unfold verrekenJaar
  split_ifs
  · refine ⟨fun v hv => ?_, by simp⟩
    obtain ⟨w, hw, hj⟩ := jaar_verrekendPerJaar _ _ v hv
    exact hj ▸ of_decide_eq_true (List.mem_filter.mp hw).2
  · refine ⟨by simp, fun o ho => ?_⟩
    obtain ⟨w, hw, hj⟩ := jaar_verrekendPerJaar _ _ o ho
    exact hj ▸ of_decide_eq_true (List.mem_filter.mp hw).2

/-- Nobody has an unused box 1 loss and an open earlier income at the same time, if the starting
position could exist. So a new loss never competes with an older one for the same earlier income
(art. 3.150 lid 5). -/
theorem geldig_blijft (p : Parameters) (s : Verliesstand) (inkomen : Euro) (hs : s.geldig) :
    (verrekenJaar p s inkomen).stand.geldig := by
  obtain ⟨hv, ho, hnul⟩ := hs
  have hV := bruikbareVerliezen_nonneg (p := p) hv
  have hO := bereikbareInkomens_nonneg (p := p) ho
  have hnul' : som (s.bruikbareVerliezen p) = 0 ∨ som (s.bereikbareInkomens p) = 0 :=
    hnul.imp (som_filter_nihil _ hv) (som_filter_nihil _ ho)
  unfold verrekenJaar
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := geldig_na_verrekening (s.jaar + 1) h hV hO hnul'
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := geldig_na_verrekening (s.jaar + 1)
      (le_max_left 0 (-inkomen)) hO hV hnul'.symm
    exact ⟨h2, h1, h3.symm⟩

/-- When set-off does not raise the levy (`heffingMet ≤ heffingZonder`), it costs nothing and saves
at most the drop in the levy. The difference is credit that the lower levy can no longer absorb
(art. 8.8). Just above a bracket limit the levy can rise, by less than € 0,523
(`Theorems/Verliezen.lean`). -/
theorem belastingvoordeel_grenzen (p : Heffingskortingen.Parameters)
    (q : Heffingskortingen.Persoon) {heffingZonder heffingMet : Euro}
    (h : heffingMet ≤ heffingZonder) :
    0 ≤ belastingvoordeel p q heffingZonder heffingMet ∧
      belastingvoordeel p q heffingZonder heffingMet ≤ heffingZonder - heffingMet := by
  simp only [belastingvoordeel, Heffingskortingen.verschuldigd_eq]
  grind

/-- If the credits already brought the amount due to nil, set-off saves nothing, yet the loss is
used up (art. 8.8; GHARL:2017:3301, r.o. 4.6). -/
theorem geen_voordeel_als_korting_groter (p : Heffingskortingen.Parameters)
    (q : Heffingskortingen.Persoon) {heffingZonder heffingMet : Euro}
    (h : heffingMet ≤ heffingZonder)
    (hk : heffingZonder ≤ Heffingskortingen.gecombineerdeHeffingskortingVoorMaximum p q) :
    belastingvoordeel p q heffingZonder heffingMet = 0 := by
  simp only [belastingvoordeel, Heffingskortingen.verschuldigd_eq]
  rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_zero]

end NlTax.Box1.Verliezen
