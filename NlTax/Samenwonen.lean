import NlTax.Toeslagen

/-!
# Two adults apart, and together in one home

What changes in income tax and toeslagen when a second adult moves in with the first. Whether the
two become partners depends on more than the move (`NlTax.Toeslagen.Partnerbegrip`), and from 2027
they can be partners for the income tax without being toeslagpartners. So each part looks at its
own rule:
* the income tax: with fiscal partners the IACK (inkomensafhankelijke combinatiekorting) goes to the
  one who earns least;
* zorgtoeslag and kindgebonden budget: one joint claim for toeslagpartners, otherwise two claims,
  each on one's own income;
* huurtoeslag: one claim for the home on the income of everyone who lives there, partner or
  medebewoner alike.

In this file
* `alleen`: one adult in a home of his own, with children and rent, or without.
* `belastingSamen`, `toeslagenSamen`, `besteedbaarSamen`: the two together.
* `verandering`: together minus apart, the change in what the two have to spend.
* The same change per rule: `veranderingBelasting`, `veranderingZorgtoeslag`,
  `veranderingKindgebondenBudget`, `veranderingHuurtoeslag`.
* `gehuwdeOuderMetHuisgenoot`, `tweeHuisgenoten`, `tweeHuisgenotenMetContract` and
  `gehuwdeHuisgenoten`: examples of two people, next to `Partnerbegrip.ouderMetHuisgenoot`.

Model choices
* The children are the first adult's, are under 12 and live in the home. The first adult rents it.
  Whether the two are partners (`Samenwoners`) and the number of children are separate inputs: the
  caller makes them fit.
* The second adult is not a subtenant. The income of a subtenant with a written contract does not
  count for the huurtoeslag (Awir art. 2 lid 1 e). In 2026 the second adult is also not a refugee
  from Ukraine under temporary protection who lives with someone without it: such a person becomes a
  medebewoner only from 2027 (Awir art. 3b, repealed by Stb. 2026, 326, art. I B).
* The rules of `NlTax.Toeslagen` for a household: wages only, both aged 21 or older and under the
  AOW age, insured for the Zvw, the same situation all year.
* No savings and no paid childcare. Without savings no wealth test plays a part.

Left out
* What the two save by sharing a home: rent, energy and other living costs. `verandering` counts
  tax and toeslagen only.
* The month in which they move in. Each situation here lasts the whole year. In a real year the
  toeslagen change from the month after the move, or from the same month if they move on the first
  day (Awir art. 5), and the income tax looks at the whole year.
* Kinderopvangtoeslag. With a toeslagpartner it counts the income of both, and the partner has to
  work or be in another listed group, such as students (Wko art. 1.6 lid 3). So in 2026 a parent can
  lose all of it when a housemate without work moves in. In 2027 that ends for the couple of
  `ouderMetHuisgenoot`, because they are no longer toeslagpartners.
* The payout of the algemene heffingskorting to a partner with little or no income who was born
  before 1963, up to € 3.115 (2027: € 3.164; Wet IB art. 8.9). Such a couple can gain where
  `verandering` shows a loss.
* An own home. Two who own their home together count as partners here, but the eigenwoningforfait
  and the mortgage interest deduction are not in the amounts. Partners for the income tax may divide
  that income between them (Wet IB art. 2.17), so such a couple can gain where `verandering` shows a
  loss.
* Social assistance and other benefits that depend on a partner.
* What `NlTax.Toeslagen` leaves out. That includes the minimum of the arbeidskorting from the wage
  tax (Wet IB art. 8.11 lid 2, second sentence), which can change the tax amounts.

Open legal questions: none of its own.
-/

namespace NlTax.Samenwonen

open NlTax NlTax.Inkomstenbelasting NlTax.Toeslagen NlTax.Toeslagen.Partnerbegrip

/-- One adult in a home of his own, with `kinderen` children under 12 and a rent of `huur` a month
(0 for no rent). -/
@[modelkeuze "huishouden van één volwassene"]
def alleen (kinderen : ℕ) (huur : Euro) : Werknemershuishouden :=
  { kinderen := kinderen, huur := huur }

/-- The home of the two together, seen as one household with a partner who earns `loonB`. It is the
household of full partners. For partners for the income tax only, its tax and its huurtoeslag are
used, and for two who are not partners at all only its huurtoeslag. -/
@[modelkeuze "huishouden van twee volwassenen in één woning"]
def huishoudenSamen (kinderen : ℕ) (huur loonB : Euro) : Werknemershuishouden :=
  { partner := some loonB, kinderen := kinderen, huur := huur }

/-- A married parent and spouse at one address with a child under 18 of one of them: the two of
`ouderMetHuisgenoot`, but married. They are partners for every rule in both years. -/
@[modelkeuze "voorbeeld: gehuwd, met een minderjarig kind van één van beiden"]
def gehuwdeOuderMetHuisgenoot : Samenwoners := { ouderMetHuisgenoot with gehuwd := true }

/-- Two adults at one address who are not married or registered partners. They have no child
together of any age, no child under 18 in the home, no notarial contract, no pension together and no
home that they own together, and they were not partners the year before. They are not partners for
any rule, in either year. -/
@[modelkeuze "voorbeeld: twee volwassenen op één adres zonder kind en zonder samenlevingscontract"]
def tweeHuisgenoten : Samenwoners := { zelfdeAdres := true, beidenMeerderjarig := true }

/-- The same two with a cohabitation contract made by a notary. They are partners for every rule in
both years. -/
@[modelkeuze "voorbeeld: twee volwassenen op één adres met een notarieel samenlevingscontract"]
def tweeHuisgenotenMetContract : Samenwoners := { tweeHuisgenoten with notarieelContract := true }

/-- The same two, but married. They are partners for every rule in both years. -/
@[modelkeuze "voorbeeld: twee gehuwde volwassenen op één adres zonder kind"]
def gehuwdeHuisgenoten : Samenwoners := { tweeHuisgenoten with gehuwd := true }

/-! ## The two together -/

/-- The income tax and premiums of the two together. Fiscal partners share one rule here: the IACK
goes to the one who earns least (Wet IB art. 8.14a lid 1 c). Without fiscal partnership each pays
what he paid alone. -/
@[artikel "Wet IB 2001" "1.2, 2.7, 8.14a"]
def belastingSamen (r : Jaarregels) (s : Samenwoners) (kinderen : ℕ) (loonA loonB : Euro) : Euro :=
  if fiscalePartners s then belasting (huishoudenSamen kinderen 0 loonB) loonA r
  else belasting (alleen kinderen 0) loonA r + belasting (alleen 0 0) loonB r

/-- The zorgtoeslag of the two together: one award on the joint income for toeslagpartners (Wzt
art. 2), otherwise two awards. -/
@[artikel "Wet op de zorgtoeslag" "2; Awir 3, 7 lid 1, 14 lid 4 en 5"]
def zorgtoeslagSamen (r : Jaarregels) (s : Samenwoners) (loonA loonB : Euro) : ℤ :=
  if r.toeslagpartners s then
    Awir.tegemoetkoming (zorgtoeslagVoorAfronding (huishoudenSamen 0 0 loonB) loonA r)
  else Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleen 0 0) loonA r)
    + Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleen 0 0) loonB r)

/-- The kindgebonden budget for the children of the first adult: on the joint income and without the
increase for a single parent if the two are toeslagpartners (Wkb art. 2 lid 6 and 8), otherwise as
when he lived alone. -/
@[artikel "Wet op het kindgebonden budget" "2 lid 6 tot en met 8; Awir 3, 7 lid 1"]
def kindgebondenBudgetSamen (r : Jaarregels) (s : Samenwoners) (kinderen : ℕ)
    (loonA loonB : Euro) : ℤ :=
  if r.toeslagpartners s then
    Awir.tegemoetkoming
      (kindgebondenBudgetVoorAfronding (huishoudenSamen kinderen 0 loonB) loonA r)
  else Awir.tegemoetkoming (kindgebondenBudgetVoorAfronding (alleen kinderen 0) loonA r)

/-- The huurtoeslag for the home. The income and the number of persons count the other adult as
partner, or else as medebewoner (the header names who does not count).

Awir art. 7 lid 2: «Indien in een inkomensafhankelijke regeling is bepaald dat naast de draagkracht
van de belanghebbende en diens partner ook de draagkracht van medebewoners van belang is [...],
wordt mede het toetsingsinkomen van de medebewoners in aanmerking genomen.» The government says the
same of couples who stop being toeslagpartners in 2027 (Kamerstukken II, 36 932, nr. 7). -/
@[artikel "Wet op de huurtoeslag" "2, 7 lid 1, 21; Awir 7 lid 1 en 2"]
def huurtoeslagSamen (r : Jaarregels) (kinderen : ℕ) (huur loonA loonB : Euro) : ℤ :=
  Awir.tegemoetkoming (huurtoeslagVoorAfronding (huishoudenSamen kinderen huur loonB) loonA r)

/-- The toeslagen of the two together, as awarded. -/
@[modelkeuze "som van zorgtoeslag, kindgebonden budget en huurtoeslag"]
def toeslagenSamen (r : Jaarregels) (s : Samenwoners) (kinderen : ℕ) (huur loonA loonB : Euro) :
    Euro :=
  zorgtoeslagSamen r s loonA loonB + kindgebondenBudgetSamen r s kinderen loonA loonB
    + huurtoeslagSamen r kinderen huur loonA loonB

/-- What the two have to spend together for the year: both wages, minus tax and premiums, plus the
toeslagen as awarded. For two who are partners for the income tax and the toeslagen this is
`besteedbaar` of `huishoudenSamen` (`besteedbaarSamen_partners`). -/
@[modelkeuze "besteedbaar inkomen van twee samenwonenden: lonen min belasting plus toeslagen"]
def besteedbaarSamen (r : Jaarregels) (s : Samenwoners) (kinderen : ℕ) (huur loonA loonB : Euro) :
    Euro :=
  loonA + loonB - belastingSamen r s kinderen loonA loonB
    + toeslagenSamen r s kinderen huur loonA loonB

/-! ## Together minus apart -/

/-- Two adults who may move in together. The first one has the children and rents the home they will
share. -/
@[modelkeuze "invoer: twee volwassenen met hun loon, de kinderen en de huren"]
structure Verhuizing where
  /-- The first adult's children, all under 12. -/
  kinderen : ℕ := 0
  /-- The first adult's wage. -/
  loonA : Euro
  /-- The second adult's wage. -/
  loonB : Euro
  /-- The rent a month of the first adult's home, where they will live together. -/
  huurA : Euro := 0
  /-- The rent a month of the second adult's own home before the move (0 if he had none, such as
  someone who lived with his parents). -/
  huurB : Euro := 0

attribute [modelkeuze "invoer van de verhuizing"] Verhuizing.kinderen Verhuizing.loonA
  Verhuizing.loonB Verhuizing.huurA Verhuizing.huurB

/-- The extra income tax and premiums, with a minus sign: negative when the two owe more. -/
@[modelkeuze "belasting apart min belasting samen"]
def veranderingBelasting (r : Jaarregels) (s : Samenwoners) (v : Verhuizing) : Euro :=
  belasting (alleen v.kinderen 0) v.loonA r + belasting (alleen 0 0) v.loonB r
    - belastingSamen r s v.kinderen v.loonA v.loonB

/-- The change in the zorgtoeslag. -/
@[modelkeuze "zorgtoeslag samen min zorgtoeslag apart"]
def veranderingZorgtoeslag (r : Jaarregels) (s : Samenwoners) (v : Verhuizing) : ℤ :=
  zorgtoeslagSamen r s v.loonA v.loonB
    - (Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleen 0 0) v.loonA r)
      + Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleen 0 0) v.loonB r))

/-- The change in the kindgebonden budget. -/
@[modelkeuze "kindgebonden budget samen min kindgebonden budget apart"]
def veranderingKindgebondenBudget (r : Jaarregels) (s : Samenwoners) (v : Verhuizing) : ℤ :=
  kindgebondenBudgetSamen r s v.kinderen v.loonA v.loonB
    - Awir.tegemoetkoming (kindgebondenBudgetVoorAfronding (alleen v.kinderen 0) v.loonA r)

/-- The change in the huurtoeslag. -/
@[modelkeuze "huurtoeslag samen min huurtoeslag apart"]
def veranderingHuurtoeslag (r : Jaarregels) (v : Verhuizing) : ℤ :=
  huurtoeslagSamen r v.kinderen v.huurA v.loonA v.loonB
    - (Awir.tegemoetkoming (huurtoeslagVoorAfronding (alleen v.kinderen v.huurA) v.loonA r)
      + Awir.tegemoetkoming (huurtoeslagVoorAfronding (alleen 0 v.huurB) v.loonB r))

/-- What the two have to spend together, minus what they had apart, for a whole year. Rent and other
living costs do not count. -/
@[modelkeuze "besteedbaar samen min besteedbaar apart; huur en andere kosten tellen niet mee"]
def verandering (r : Jaarregels) (s : Samenwoners) (v : Verhuizing) : Euro :=
  besteedbaarSamen r s v.kinderen v.huurA v.loonA v.loonB
    - (besteedbaar (alleen v.kinderen v.huurA) v.loonA r
      + besteedbaar (alleen 0 v.huurB) v.loonB r)

/-! ## Helpers -/

/-- An award on nil is nil. -/
lemma tegemoetkoming_nihil : Awir.tegemoetkoming 0 = 0 := by decide +kernel

/-- Without children there is no kindgebonden budget. -/
lemma kgb_nihil (r : Jaarregels) (h : Werknemershuishouden) (hk : h.kinderen = 0) (x : Euro) :
    kindgebondenBudgetVoorAfronding h x r = 0 := by
  simp [kindgebondenBudgetVoorAfronding, KindgebondenBudget.kindgebondenBudgetJaarbedrag, hk]

/-- Without children in care there is no kinderopvangtoeslag, whatever the year. -/
lemma kinderopvangtoeslag_nihil (h : Werknemershuishouden) (ho : h.opvang = []) (x : Euro)
    (r : Jaarregels) : kinderopvangtoeslagVoorAfronding h x r = 0 := by
  simp [kinderopvangtoeslagVoorAfronding, Kinderopvangtoeslag.somMaandbedragen,
    Kinderopvangtoeslag.bedragInMaand, Kinderopvangtoeslag.toeslagInMaand,
    Kinderopvangtoeslag.eersteKind, ho, Awir.maanden]

/-- What one adult has to spend, with each toeslag on the household that matters for it: the rent
plays no part in the tax and the kindgebonden budget, nor the children in the zorgtoeslag. -/
lemma besteedbaar_alleen (r : Jaarregels) (n : ℕ) (huur x : Euro) :
    besteedbaar (alleen n huur) x r = x - belasting (alleen n 0) x r
      + (Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleen 0 0) x r)
        + Awir.tegemoetkoming (kindgebondenBudgetVoorAfronding (alleen n 0) x r)
        + Awir.tegemoetkoming (huurtoeslagVoorAfronding (alleen n huur) x r)) := by
  have h1 : belasting (alleen n huur) x r = belasting (alleen n 0) x r := rfl
  have h2 : zorgtoeslagVoorAfronding (alleen n huur) x r
      = zorgtoeslagVoorAfronding (alleen 0 0) x r := rfl
  have h3 : kindgebondenBudgetVoorAfronding (alleen n huur) x r
      = kindgebondenBudgetVoorAfronding (alleen n 0) x r := rfl
  have h4 : (alleen n huur).partner.getD 0 = 0 := rfl
  rw [besteedbaar, toeslagen, h1, h2, h3, kinderopvangtoeslag_nihil _ rfl, tegemoetkoming_nihil, h4]
  push_cast
  ring

/-- The change is the sum of the four changes per rule. -/
lemma verandering_per_regel (r : Jaarregels) (s : Samenwoners) (v : Verhuizing) :
    verandering r s v = veranderingBelasting r s v + veranderingZorgtoeslag r s v
      + veranderingKindgebondenBudget r s v + veranderingHuurtoeslag r v := by
  have h0 := kgb_nihil r (alleen 0 0) rfl v.loonB
  simp only [verandering, besteedbaarSamen, toeslagenSamen, besteedbaar_alleen, h0,
    tegemoetkoming_nihil, veranderingBelasting, veranderingZorgtoeslag,
    veranderingKindgebondenBudget, veranderingHuurtoeslag]
  push_cast
  ring

/-- For two who are partners for the income tax and for the toeslagen, `besteedbaarSamen` is the
household with a partner of `NlTax.Toeslagen`. -/
lemma besteedbaarSamen_partners (r : Jaarregels) (s : Samenwoners) (hf : fiscalePartners s = true)
    (ht : r.toeslagpartners s = true) (n : ℕ) (huur a b : Euro) :
    besteedbaarSamen r s n huur a b = besteedbaar (huishoudenSamen n huur b) a r := by
  have h1 : belasting (huishoudenSamen n huur b) a r = belasting (huishoudenSamen n 0 b) a r := rfl
  have h2 : zorgtoeslagVoorAfronding (huishoudenSamen n huur b) a r
      = zorgtoeslagVoorAfronding (huishoudenSamen 0 0 b) a r := rfl
  have h3 : kindgebondenBudgetVoorAfronding (huishoudenSamen n huur b) a r
      = kindgebondenBudgetVoorAfronding (huishoudenSamen n 0 b) a r := rfl
  have h4 : (huishoudenSamen n huur b).partner.getD 0 = b := rfl
  rw [besteedbaar, toeslagen, h1, h2, h3, kinderopvangtoeslag_nihil _ rfl, tegemoetkoming_nihil, h4]
  simp only [besteedbaarSamen, belastingSamen, toeslagenSamen, zorgtoeslagSamen,
    kindgebondenBudgetSamen, huurtoeslagSamen, hf, ht, ↓reduceIte]
  push_cast
  ring

end NlTax.Samenwonen
