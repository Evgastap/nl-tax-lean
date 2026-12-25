import NlTax.Basic

/-!
# Who is a partner: for the toeslagen in 2026 and 2027, and for the income tax

A partner's income counts for a toeslag, and a partner changes the amounts. Through 2026 the
toeslagen and the income tax used nearly the same list of grounds. From 1 January 2027 the toeslagen
drop two of them (Wet vereenvoudiging partnerbegrip toeslagen, Stb. 2026, 326), and the income tax
keeps them. The new text also asks that both are 18 or older, for every ground except marriage.
Through 2026 a child or a home together was enough without that. So two people can be fiscal
partners without being toeslagpartners.

For the huurtoeslag an adult at the address who is not a partner is a medebewoner, unless he rents
a part of the home from the claimant under a written contract. A parent or child of the claimant or
the partner, also by marriage, is a medebewoner even with such a contract (Awir art. 2 lid 1 e). The
income of a medebewoner still counts there (Awir art. 7 lid 2). Only the wealth test differs: he is
tested alone against the limit for one person, no longer together with the claimant (Awir art. 7
lid 3 and 4). So for two adults who stop being toeslagpartners, the income that counts changes for
the zorgtoeslag, the kindgebonden budget and the kinderopvangtoeslag.

In this file
* `Samenwoners`: the facts about two people on one day.
* `toeslagpartners2026` and `toeslagpartners2027`: Awir art. 3 before and after the change.
* `fiscalePartners`: AWR art. 5a with Wet IB art. 1.2, the same in both years.

Left out
* The rest of the year. A partnership of the income tax also works back to the start of the year if
  the two lived at one address (AWR art. 5a lid 2, Wet IB art. 1.2 lid 2). For the toeslagen it
  worked forward only (Awir art. 3 lid 3), and that rule ends in 2027 too.
* The exceptions, which the caller checks. For both laws:
  - parents and children, by marriage only after a joint request (Awir art. 3 lid 5 a and 9). For
    the income tax only while one of the two was under 27 at the start of the year (Wet IB art. 1.2
    lid 4 a and 8);
  - foster children, after a joint request (Awir art. 3 lid 5 b). For the income tax only under 27
    (Wet IB art. 1.2 lid 4 c);
  - spouses who filed for divorce or for separation from bed and board and no longer share an
    address (AWR art. 5a lid 4), and spouses who are separated from bed and board (AWR art. 5a lid
    3, from 2027 also Awir art. 3 lid 6).
* Exceptions for the toeslagen only: on request, the spouse of a claimant who stays in a shelter
  after domestic violence (Awir art. 3a), and a partner who is missing or detained for more than
  three months (art. 3c lid 1). Without a request, a spouse from before the claimant got asylum here
  who was never registered in the Netherlands (art. 3c lid 2). From 2027 a decree lists the
  exceptions for the toeslagen (Uitvoeringsbesluit Awir art. 1ter). It was not in the Staatsblad on
  24 December 2026.
* An exception for the income tax only: someone who lives abroad and is not a kwalificerende
  buitenlandse belastingplichtige (Wet IB art. 1.2 lid 4 b).
* Three exceptions for the toeslagen that applied only to the ground of a child under 18 of one of
  the two at the address, and end with it in 2027: for refugees from Ukraine, unless the claimant
  has the same protection (Awir art. 3b), for two adults in a shelter who each have their own
  decision (Awir art. 3 lid 8; the income tax has the same exception and keeps it, Wet IB art. 1.2
  lid 7), and for informal care (Verzamelbesluit Toeslagen 2.4).
* A move to a nursing home, as long as neither has a new partner. In 2026 partners stay partners for
  the toeslagen unless one of them asks otherwise (Awir art. 3 lid 6). From 2027 unmarried partners
  stay partners only if one of them asks, for as long as the stay lasts (art. 3 lid 5). Spouses stay
  partners, and the way out for them is meant to be in the decree. For the income tax unmarried
  partners stay partners in both years, unless one of them objects in writing (AWR art. 5a lid 7,
  Wet IB art. 1.2 lid 5).
* Which of several candidates is the partner (Awir art. 3 lid 4, from 2027 lid 3).

The results are in `NlTax.Theorems.Jaar2027`. Open legal questions: none of its own.
-/

namespace NlTax.Toeslagen.Partnerbegrip

/-- The facts about two people on one day. Every field is false unless given.

Model choice: the two are not parent and child and none of the other exceptions in the header
applies. -/
@[modelkeuze "feiten over twee personen op één dag als invoer; zonder de wettelijke uitzonderingen"]
structure Samenwoners where
  /-- They are married or registered partners. -/
  gehuwd : Bool := false
  /-- They are registered at the same address. -/
  zelfdeAdres : Bool := false
  /-- Both are 18 or older. -/
  beidenMeerderjarig : Bool := false
  /-- They have a cohabitation contract made by a notary. -/
  notarieelContract : Bool := false
  /-- They have a child together. -/
  kindSamen : Bool := false
  /-- One of them has recognised a child of the other. -/
  kindErkend : Bool := false
  /-- One is registered as the partner of the other for a pension. -/
  pensioenpartners : Bool := false
  /-- They own the home they live in together. -/
  woningSamen : Bool := false
  /-- A child under 18 of one of them is registered at the address, there are no other adults, and
  neither rents a part of the home on business terms. -/
  kindVanEenVanBeiden : Bool := false
  /-- They were partners in the year before. -/
  partnersVorigJaar : Bool := false

attribute [artikel "Awir" "3 lid 1 en 2"] Samenwoners.gehuwd Samenwoners.zelfdeAdres
  Samenwoners.beidenMeerderjarig Samenwoners.notarieelContract Samenwoners.kindSamen
  Samenwoners.kindErkend Samenwoners.pensioenpartners Samenwoners.woningSamen
  Samenwoners.partnersVorigJaar
attribute [artikel "Awir" "3 lid 2 onderdeel e (tot 2027)",
  modelkeuze "geen derde volwassene (ABRvS ECLI:NL:RVS:2018:2771), geen zakelijke huur"]
  Samenwoners.kindVanEenVanBeiden

/-- The grounds that the three rules share: a child together, a recognised child, a pension partner
or a home owned together.

Awir art. 3 lid 2: «a. uit wiens relatie met de belanghebbende een kind is geboren; b. die een kind
van de belanghebbende heeft erkend dan wel van wie een kind door de belanghebbende is erkend; c. die
voor de toepassing van een pensioenregeling als partner van de belanghebbende is aangemeld; d. die
samen met de belanghebbende een woning heeft, die hun anders dan tijdelijk als hoofdverblijf ter
beschikking staat op grond van eigendom [...]». In 2027 these are the letters b to e. -/
@[artikel "Awir" "3 lid 2 onderdelen a tot en met d; Wet IB 2001 1.2 lid 1 a tot en met d"]
def gedeeldeGrond (s : Samenwoners) : Bool :=
  s.kindSamen || s.kindErkend || s.pensioenpartners || s.woningSamen

/-- Married, or two adults at one address with a notarial cohabitation contract.

AWR art. 5a lid 1: «Als partner wordt aangemerkt: a. de echtgenoot; b. de ongehuwde meerderjarige
persoon waarmee de ongehuwde meerderjarige belastingplichtige een notarieel samenlevingscontract is
aangegaan en met wie hij staat ingeschreven op hetzelfde woonadres [...]». Registered partners count
as married (AWR art. 2 lid 6). -/
@[artikel "AWR" "5a lid 1, 2 lid 6"]
def partnersVolgensAwr (s : Samenwoners) : Bool :=
  s.gehuwd || (s.zelfdeAdres && s.beidenMeerderjarig && s.notarieelContract)

/-- Whether the two are toeslagpartners in 2026.

Awir art. 3 lid 1 takes over AWR art. 5a lid 1. Lid 2 adds someone at the same address on the shared
grounds, or: «e. die evenals de belanghebbende meerderjarig is, waarbij op dat woonadres tevens een
minderjarig kind van ten minste een van beiden staat ingeschreven, [...]; of f. die in het aan het
berekeningsjaar voorafgaande kalenderjaar reeds partner van de belanghebbende was.» -/
@[artikel "Awir" "3 lid 1 en 2 (tekst 2026)"]
def toeslagpartners2026 (s : Samenwoners) : Bool :=
  partnersVolgensAwr s ||
    (s.zelfdeAdres &&
      (gedeeldeGrond s || (s.beidenMeerderjarig && s.kindVanEenVanBeiden) || s.partnersVorigJaar))

/-- Whether the two are toeslagpartners in 2027.

Stb. 2026, 326, art. I onderdeel A. Lid 1: «De echtgenoot of geregistreerd partner van de
belanghebbende wordt als partner van de belanghebbende aangemerkt.» Lid 2: someone at the same
address, «indien zowel diegene als de belanghebbende de leeftijd van 18 jaar heeft bereikt, en:»
«a. met wie de belanghebbende een notarieel samenlevingscontract is aangegaan;», or on one of the
shared grounds. The old letters e and f are gone: «De onderdelen f (nieuw) en g (nieuw)
vervallen». -/
@[artikel "Awir" "3 lid 1 en 2 (tekst 2027, Stb. 2026, 326)"]
def toeslagpartners2027 (s : Samenwoners) : Bool :=
  s.gehuwd ||
    (s.zelfdeAdres && s.beidenMeerderjarig && (s.notarieelContract || gedeeldeGrond s))

/-- Whether the two are partners for the income tax, in 2026 and in 2027.

Wet IB art. 1.2 lid 1 has the same letters a to f as Awir art. 3 lid 2 had in 2026. Stb. 2026, 326,
changes only lid 9 of that article. The government wants to follow in 2030 at the earliest
(Kamerstukken II, 36 932, nr. 3). -/
@[artikel "Wet IB 2001" "1.2 lid 1; AWR 5a lid 1"]
def fiscalePartners (s : Samenwoners) : Bool :=
  partnersVolgensAwr s ||
    (s.zelfdeAdres &&
      (gedeeldeGrond s || (s.beidenMeerderjarig && s.kindVanEenVanBeiden) || s.partnersVorigJaar))

/-- A parent with a child under 18 and one other adult at the same address, with no contract, child,
pension or home that they share. -/
@[modelkeuze "voorbeeld: ouder met minderjarig kind en één andere volwassene op hetzelfde adres"]
def ouderMetHuisgenoot : Samenwoners :=
  { zelfdeAdres := true, beidenMeerderjarig := true, kindVanEenVanBeiden := true }

end NlTax.Toeslagen.Partnerbegrip
