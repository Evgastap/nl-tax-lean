import NlTax.Samenwonen

/-!
# Tests: two adults who live together, against official sources

Every test is checked by the Lean kernel (`decide +kernel`). "Own arithmetic" marks an amount for
which we found no official example.

In this file
1. Who is a partner: for the toeslagen in 2026 and 2027, and for the income tax
2. Official couple examples: three from `NlTax.Tests.Toeslagen`, run here through
   `NlTax.Samenwonen`, and a monthly zorgtoeslag amount from the newer sheet
3. The toeslagen of five couples against the official calculator [PT]
4. The income tax: who gets the combination credit (IACK), and official amounts for partners

Sources (web pages read on 24 December 2026)
* [TP] Dienst Toeslagen, Toeslagpartner voor de toeslagen,
  https://www.belastingdienst.nl/wps/wcm/connect/nl/toeslagen/content/toeslagpartner
* [SW] Dienst Toeslagen, Ik ga trouwen of samenwonen - wat verandert er voor mijn toeslag? (web
  page)
* [V27] Dienst Toeslagen, Wat verandert er in 2027 voor uw toeslagen? (web page)
* [P] Dienst Toeslagen, Vanaf welk moment zijn wij toeslagpartners? (web page)
* [PT] Dienst Toeslagen, Proefberekening toeslagen, the official calculator (web page), its
  calculation script of 24 December 2026
* [H6] and [H12] Handboek Toeslagen, hoofdstuk 6 Partner and hoofdstuk 12 Inkomen,
  https://handboek.toeslagen.nl/
* [Z] Berekening zorgtoeslag 2026, TG 082 - 1Z62FD,
  https://download.belastingdienst.nl/toeslagen/docs/berekening_zorgtoeslag_tg0821z62fd.pdf
* [K] Berekening kindgebonden budget 2026, TG 081 - 1Z61FD
* [HB] Berekening huurtoeslag 2026, TG 083 - 1Z62FD
* [FP] Belastingdienst, Fiscaal partnerschap - Wanneer ben ik fiscaal partner? (web page, no year)
* [FI 2026] and [FI 2027] Belastingdienst, Fiscale informatie, hoofdstuk 1 Fiscaal partnerschap and
  hoofdstuk 21 Heffingskortingen,
  https://www.belastingdienst.nl/wps/wcm/connect/fisin/fisin2027/heffingskortingen

Official couple examples checked elsewhere: `NlTax.Tests.Toeslagen` (zorgtoeslag, kindgebonden
budget, huurtoeslag and kinderopvangtoeslag for partners, and a partner from May),
`NlTax.Tests.Heffingskortingen` (the IACK examples of 2026, and the payout of the algemene
heffingskorting to a partner born before 1963, which the household model leaves out) and
`NlTax.Tests.PersoonsgebondenAftrek` (a gift deduction in 2026 and 2027).

Not reproduced, with the reason
* [H12] par. 1.4.1.3, the 10% rule for the income of a former partner or medebewoner (Awir art. 8
  lid 3 and 4): € 15.000, € 25.500 and € 7.500 as the income that counts. The rule is not in the
  model.
* [FI 2026] par. 1.4.1 and [FP]: partners for the income tax from 1 January, or from the day they
  share an address, when they marry or have a child later that year. The model looks at one day.
* [FI 2026] par. 1.3.1 and [TP]: which of two people is the partner. The model looks at one pair.
* [P]: a couple who marry on 15 April 2027 and share an address from 2 July. For the huurtoeslag the
  partner counts from 1 August (Wht art. 1a lid 3). The same with 7 January, 24 March and 1 April.
  The household here shares one address all year.
-/

namespace NlTax.Samenwonen.Tests

open NlTax.Toeslagen NlTax.Toeslagen.Partnerbegrip

/-! ## 1. Who is a partner

Each test gives three answers: toeslagpartners in 2026, toeslagpartners in 2027, partners for the
income tax (the same list in both years). -/

/-- The three answers for two people. -/
@[modelkeuze "testhulp: toeslagpartners in 2026, in 2027, en fiscale partners"]
def partners (s : Samenwoners) : Bool × Bool × Bool :=
  (toeslagpartners2026 s, toeslagpartners2027 s, fiscalePartners s)

/-- A parent with a child under 18 and one other adult at the address, unmarried and without a
contract, child, pension or a home that they own together: partners for the income tax in both
years, and toeslagpartners in 2026 but not in 2027.

[TP]: «Tot en met 2026 kon u toeslagpartners zijn als u samenwoonde met een andere volwassene en 1
van u een minderjarig kind had dat ook ingeschreven stond op hetzelfde adres.» [V27]: «In de
volgende situatie zien wij u niet meer als toeslagpartners: U woont met een andere volwassene op
hetzelfde adres. En op dat adres staat ook een minderjarig kind van 1 van u ingeschreven.»
[FI 2027] par. 1.2 still lists it: «U bent allebei meerderjarig en op het adres waar u beiden staat
ingeschreven in de BRP staat ook een minderjarig kind van 1 van u beiden ingeschreven.» -/
theorem ouder_en_andere_volwassene : partners ouderMetHuisgenoot = (true, false, true) := by
  decide +kernel

-- [H6] par. 1.3.7: «Dit betekent dat de meerderjarigen geen gezamenlijke huishouding hoeven te
-- voeren. Of een (liefdes)relatie met elkaar hoeven te hebben.» «Zolang ze op hetzelfde woonadres
-- ingeschreven staan met een kind van één van hen, is sprake van toeslagpartnerschap.» The facts of
-- `ouderMetHuisgenoot` are the address, the two adults and the child, and nothing about a relation.
example : ouderMetHuisgenoot = { tweeHuisgenoten with kindVanEenVanBeiden := true } := rfl

-- [SW], «Ik ga samenwonen zonder samenlevingscontract»: «Dan wordt u meestal geen toeslagpartners.»
-- Two adults without children: partners for neither law.
example : partners tweeHuisgenoten = (false, false, false) := by decide +kernel

-- The same record, so the same answer, also stands for the cases below. The caller decides them: a
-- subtenant, a third adult or an adult child makes `kindVanEenVanBeiden` false, and one owner or a
-- rented home makes `woningSamen` false.
-- * [TP]: «In de volgende situaties was u geen toeslagpartner van elkaar: Deze persoon was een
--   onderhuurder.»
-- * [H6] par. 1.3.7.2: «Er bestaat dus geen toeslagpartnerschap wanneer drie of meer meerderjarigen
--   op hetzelfde adres ingeschreven staan samen met een minderjarig kind van één van hen.»
--   [FI 2026] par. 1.3.1 says the same for the income tax: «U bent geen fiscale partners op grond
--   van deze situatie.»
-- * [H6] par. 1.3.7.1: «Dit betekent dat er geen partnerschap ontstaat wanneer het inwonende kind
--   al meerderjarig is.»
-- * [H6] par. 1.3.6: «Er ontstaat dus geen partnerschap wanneer slechts één van beiden eigenaar is
--   en de ander bij hem/haar inwoont.»
-- * [TP], «U woont samen met uw broer, zus, grootouder of kleinkind»: «Dan is deze persoon uw
--   toeslagpartner als 1 van de situaties uit het overzicht geldt.» So two sisters in a rented home
--   are not partners, and two who own their home together are.

-- [TP]: «Als u een echtgenoot of geregistreerd partner hebt, dan is deze persoon uw
-- toeslagpartner.» [H6] par. 1.3.1.1: «Personen die op basis van huwelijk of geregistreerd
-- partnerschap toeslagpartners zijn, hoeven niet op hetzelfde adres in de BRP ingeschreven te
-- staan.»
example : partners gehuwdeHuisgenoten = (true, true, true) ∧
    partners { gehuwd := true } = (true, true, true) := by decide +kernel

-- [SW]: «Soms wordt u toch toeslagpartners» «Bijvoorbeeld als u samen een kind hebt. Of als u samen
-- een eigen woning bezit.»
-- [TP], the situations at one address: «U hebt een samenlevingscontract afgesloten bij de notaris.»
-- «U hebt samen een kind. Of u of de persoon die op uw adres staat ingeschreven, heeft een kind van
-- de ander erkend.» «U of degene die op uw adres staat ingeschreven, is partner voor de
-- pensioenregeling van de ander.» «U hebt samen een koopwoning en woont daar allebei.»
example : ∀ s ∈ [tweeHuisgenotenMetContract,
      { tweeHuisgenoten with kindSamen := true }, { tweeHuisgenoten with kindErkend := true },
      { tweeHuisgenoten with pensioenpartners := true },
      { tweeHuisgenoten with woningSamen := true }],
    partners s = (true, true, true) := by decide +kernel

-- [TP], for 2027: «Dit is het geval als u en deze persoon allebei 18 jaar of ouder zijn en 1 van de
-- volgende situaties geldt». In 2026 a couple with a child together needed no age ([H6] par. 1.3.3:
-- «Het wetsartikel geeft geen verdere voorwaarden.»), and for the income tax it needs none.
example : partners { zelfdeAdres := true, kindSamen := true } = (true, false, true) := by
  decide +kernel

-- [TP]: «Als iemand uw adres gebruikt als postadres en niet bij u woont, dan is deze persoon niet
-- uw toeslagpartner.»
example : partners { beidenMeerderjarig := true, kindSamen := true, notarieelContract := true }
    = (false, false, false) := by decide +kernel

-- [TP]: «Tot en met 2026 kon u ook toeslagpartners zijn als u in het jaar daarvoor toeslagpartners
-- was.» [FP] still has it: «U was het jaar ervoor al fiscale partners.» [H6] par. 1.3.7.2, when a
-- third adult moves in later: «Dit partnerschap blijft bestaan, maar dan niet meer op grond van
-- onderdeel e, maar op grond van onderdeel f of het derde lid».
example : partners { tweeHuisgenoten with partnersVorigJaar := true } = (true, false, true) := by
  decide +kernel

-- [V27]: «U kunt nog wel om een andere reden toeslagpartners zijn.» A parent and another adult who
-- marry, sign a contract at a notary, have a child together or own the home together.
example : ∀ s ∈ [gehuwdeOuderMetHuisgenoot,
      { ouderMetHuisgenoot with notarieelContract := true },
      { ouderMetHuisgenoot with kindSamen := true },
      { ouderMetHuisgenoot with woningSamen := true }],
    partners s = (true, true, true) := by decide +kernel

-- [H6] par. 1.3.2, a contract: «Staan deze partners niet meer op hetzelfde adres ingeschreven, dan
-- eindigt het partnerschap.»
example : partners { beidenMeerderjarig := true, notarieelContract := true }
    = (false, false, false) := by decide +kernel

-- [FP], a home bought together: «Vanaf 28 augustus staat deze huisgenoot niet meer op uw adres
-- ingeschreven, maar u blijft nog wel samen eigenaar van het huis. U bent dan fiscale partners tot
-- 28 augustus.» Before and after that day.
example : fiscalePartners { tweeHuisgenoten with woningSamen := true } = true ∧
    fiscalePartners { beidenMeerderjarig := true, woningSamen := true } = false := by
  decide +kernel

-- The month from which the toeslagen count a partner (Awir art. 5). [SW]: «U tekent op 1 mei 2027
-- een samenlevingscontract en gaat vanaf 17 mei 2027 samenwonen. Dan bent u vanaf 1 juni 2027
-- toeslagpartners.» and «U woont sinds 1 september 2026 samen en u hebt op 1 september 2026 het
-- samenlevingscontract getekend. Dan bent u sinds 1 september 2026 toeslagpartners.» [P]: «U woont
-- sinds 1 maart 2026 samen en u kreeg 17 november 2026 een kind. U bent vanaf 1 december 2026
-- toeslagpartners.»
example : max (Awir.ingangsmaand 5 1) (Awir.ingangsmaand 5 17) = 6 ∧
    Awir.ingangsmaand 9 1 = 9 ∧
    max (Awir.ingangsmaand 3 1) (Awir.ingangsmaand 11 17) = 12 := by decide

/-! ## 2. Official couple examples

The first three run through `NlTax.Samenwonen`, so they check that module too. -/

-- [K] rekenvoorbeeld 1: Richard (€ 25.000) and Kevin (€ 20.000), children of 4 and 8. «Totaal
-- kindgebonden budget per jaar € 4.714,72»; award 4.715.
example : kindgebondenBudgetSamen regels2026 gehuwdeOuderMetHuisgenoot 2 20000 25000 = 4715 := by
  decide +kernel

-- [HB] voorbeeld 2: Demi (€ 26.000) and Sophie (€ 8.000) with a child of 2, rent € 1.200. «De
-- huurtoeslag is € 492 per maand.» Year 5.904,404, award 5.904.
example : huurtoeslagSamen regels2026 1 1200 26000 8000 = 5904 := by decide +kernel

-- [Z] stap 3 and stap 2: for partners the maximum is € 2.963, and there is no right above € 51.142.
example : zorgtoeslagSamen regels2026 gehuwdeHuisgenoten 20000 9736 = 2963 ∧
    zorgtoeslagSamen regels2026 gehuwdeHuisgenoten 40000 11142 = 24 ∧
    zorgtoeslagSamen regels2026 gehuwdeHuisgenoten 40000 11143 = 0 := by decide +kernel

-- [Z] rekenvoorbeeld 2, partners with € 7.000 and € 26.200 of whom one is not insured: «Bedrag per
-- maand € 103,62 (na afronding € 103)». Exact 1.243,50788 / 12 = 103,6257, cut off at cents. (The
-- edition of January 2026 printed 103,02. The yearly amount is in `NlTax.Tests.Toeslagen`.)
example :
    let h : Awir.Huishouden := { toetsingsinkomen := 7000, toetsingsinkomenPartner := 26200,
                                 partnerInMaand := fun _ => true }
    let maand := Awir.jaarbedrag (Zorgtoeslag.bedragInMaand Zorgtoeslag.p2026 h
      { partner := fun _ => false }) / 12
    (heleEuroOmlaag (100 * maand) : ℚ) / 100 = 103.62 := by decide +kernel

/-! ## 3. Five couples against the official calculator [PT]

The amounts below come from the calculation script of [PT], run on made-up households: wage only, no
savings, no paid childcare, everyone 35 and the children 5, the same situation for the whole year.
* This compares the toeslagen only. The calculator has no income tax. The cost of living, which two
  people can share, plays no part either.
* For housemates who are not toeslagpartners, [PT] was run with the other adult as medebewoner, and
  once more for the other adult's own zorgtoeslag. So their zorgtoeslag is written as a sum.
* [PT] rounds the kindgebonden budget and the huurtoeslag for the year to whole euros. Its
  zorgtoeslag for the year is not rounded; we rounded it. Where that is negative we write 0.
* All amounts are equal to the euro. For another household a difference of 1 euro can come from an
  exact half euro: [PT] calculates with floating point and may then round down, the law rounds up
  here (Awir art. 14 lid 4).
* In 2026 a parent with a child under 18 and one other adult are toeslagpartners, a few exceptions
  aside (`ouderMetHuisgenoot`, `NlTax.Toeslagen.Partnerbegrip`). The rows of 2026 with a child and
  `tweeHuisgenoten` only check the amounts for two people who are not. -/

/-- The zorgtoeslag, kindgebonden budget and huurtoeslag of one adult alone, as awarded. -/
@[modelkeuze "testhulp: drie toeslagen van één volwassene"]
def apart (r : Jaarregels) (kinderen : ℕ) (huur loon : Euro) : ℤ × ℤ × ℤ :=
  (Awir.tegemoetkoming (zorgtoeslagVoorAfronding (alleen kinderen huur) loon r),
    Awir.tegemoetkoming (kindgebondenBudgetVoorAfronding (alleen kinderen huur) loon r),
    Awir.tegemoetkoming (huurtoeslagVoorAfronding (alleen kinderen huur) loon r))

/-- The zorgtoeslag, kindgebonden budget and huurtoeslag of the two together, as awarded. -/
@[modelkeuze "testhulp: drie toeslagen van twee samenwonenden"]
def samen (r : Jaarregels) (s : Samenwoners) (kinderen : ℕ) (huur loonA loonB : Euro) :
    ℤ × ℤ × ℤ :=
  (zorgtoeslagSamen r s loonA loonB, kindgebondenBudgetSamen r s kinderen loonA loonB,
    huurtoeslagSamen r kinderen huur loonA loonB)

/-- In 2026 our toeslagen for a parent with two children who shares the home with a second adult are
those of the official calculator, to the euro, apart and together. Made-up household for the whole
year: wages of € 30.000 and € 25.000, a rent of € 750 a month, no savings, no paid childcare.
Married or not, the two are toeslagpartners; the last row is for two people who are not. Income tax
and what they save by sharing a home are not in it. -/
theorem proefberekening_ouder_twee_kinderen_2026 :
    apart regels2026 2 750 30000 = (1514, 8556, 5534) ∧
      apart regels2026 0 0 25000 = (1550, 0, 0) ∧
      samen regels2026 gehuwdeOuderMetHuisgenoot 2 750 30000 25000 = (0, 3955, 364) ∧
      samen regels2026 ouderMetHuisgenoot 2 750 30000 25000 = (0, 3955, 364) ∧
      samen regels2026 tweeHuisgenoten 2 750 30000 25000 = (1514 + 1550, 8556, 364) := by
  decide +kernel

/-- In 2027 the unmarried couple of `proefberekening_ouder_twee_kinderen_2026` keeps the zorgtoeslag
and the kindgebonden budget they had apart, because they are no longer toeslagpartners. Their
huurtoeslag is that of a married couple. All amounts are those of the official calculator, to the
euro, for the same household and wages; income tax is not in it. -/
theorem proefberekening_ouder_twee_kinderen_2027 :
    apart regels2027 2 750 30000 = (1689, 8937, 5491) ∧
      apart regels2027 0 0 25000 = (1689, 0, 0) ∧
      samen regels2027 gehuwdeOuderMetHuisgenoot 2 750 30000 25000 = (0, 4270, 536) ∧
      samen regels2027 ouderMetHuisgenoot 2 750 30000 25000 = (1689 + 1689, 8937, 536) := by
  decide +kernel

/-- These two adults without children lose their zorgtoeslag by moving in together only if they are
toeslagpartners, and most of their huurtoeslag in both cases. All amounts are those of the official
calculator, to the euro, in 2026 and 2027. Made-up household for the whole year: wages of € 30.000
and € 25.000, no savings, each with a rent of € 750 a month and then one home at € 750. Income tax
and the rent they save are not in it.

[SW]: «Voor de huurtoeslag werkt het anders. Dan wordt 1 van beiden 'medebewoner'. Dat betekent dat
het inkomen van uw partner meetelt voor de huurtoeslag, maar niet voor andere toeslagen.» -/
theorem proefberekening_zonder_kinderen :
    apart regels2026 0 750 30000 = (1514, 0, 3626) ∧
      apart regels2026 0 750 25000 = (1550, 0, 4976) ∧
      samen regels2026 gehuwdeHuisgenoten 0 750 30000 25000 = (0, 0, 253) ∧
      samen regels2026 tweeHuisgenoten 0 750 30000 25000 = (1514 + 1550, 0, 253) ∧
      apart regels2027 0 750 30000 = (1689, 0, 3860) ∧
      apart regels2027 0 750 25000 = (1689, 0, 5210) ∧
      samen regels2027 gehuwdeHuisgenoten 0 750 30000 25000 = (0, 0, 506) ∧
      samen regels2027 tweeHuisgenoten 0 750 30000 25000 = (1689 + 1689, 0, 506) := by
  decide +kernel

-- A parent with € 29.000, one child and a rent of € 900, and someone with € 10.500 without rent.
-- The joint income of 39.500 is just above the point where the kindgebonden budget of partners
-- starts to fall in 2026 (39.141) and below it in 2027 (40.560). The second adult is the third
-- person, so more of the rent counts (Wht art. 20 lid 2).
example :
    apart regels2026 1 900 29000 = (1550, 5996, 6143) ∧
      apart regels2026 0 0 10500 = (1550, 0, 0) ∧
      samen regels2026 ouderMetHuisgenoot 1 900 29000 10500 = (1622, 2553, 4536) ∧
      samen regels2026 tweeHuisgenoten 1 900 29000 10500 = (1550 + 1550, 5996, 4536) ∧
      apart regels2027 1 900 29000 = (1689, 6221, 6182) ∧
      apart regels2027 0 0 10500 = (1689, 0, 0) ∧
      samen regels2027 gehuwdeOuderMetHuisgenoot 1 900 29000 10500 = (2059, 2716, 4795) ∧
      samen regels2027 ouderMetHuisgenoot 1 900 29000 10500 = (1689 + 1689, 6221, 4795) := by
  decide +kernel

-- Two adults without children, € 28.142 and € 23.000, each with a rent of € 500, then together at
-- € 500. Their joint income is exactly the last one with zorgtoeslag for partners in 2026 (51.142),
-- and the rent lies just above the part that counts in full in 2026 (498,20).
example :
    apart regels2026 0 500 28142 = (1550, 0, 2289) ∧
      apart regels2026 0 500 23000 = (1550, 0, 3562) ∧
      samen regels2026 gehuwdeHuisgenoten 0 500 28142 23000 = (24, 0, 0) ∧
      samen regels2026 tweeHuisgenoten 0 500 28142 23000 = (1550 + 1550, 0, 0) ∧
      apart regels2027 0 500 28142 = (1689, 0, 2370) ∧
      apart regels2027 0 500 23000 = (1689, 0, 3448) ∧
      samen regels2027 gehuwdeHuisgenoten 0 500 28142 23000 = (457, 0, 0) ∧
      samen regels2027 tweeHuisgenoten 0 500 28142 23000 = (1689 + 1689, 0, 0) := by
  decide +kernel

-- The couple of `met_huur_kan_een_paar_winnen`: € 40.000 with a rent of € 750, and someone with no
-- income and no rented home. Together they get more.
example :
    apart regels2026 0 750 40000 = (141, 0, 926) ∧
      apart regels2026 0 0 0 = (1550, 0, 0) ∧
      samen regels2026 gehuwdeHuisgenoten 0 750 40000 0 = (1553, 0, 3553) ∧
      apart regels2027 0 750 40000 = (439, 0, 1160) ∧
      apart regels2027 0 0 0 = (1689, 0, 0) ∧
      samen regels2027 gehuwdeHuisgenoten 0 750 40000 0 = (1990, 0, 3806) := by
  decide +kernel

/-! ## 4. The income tax

### Who gets the combination credit (IACK), [FI 2027] par. 21.6.3

P has a child of 10 in the household all year and arbeidsinkomen 25.000; B earns 40.000, C 20.000.
The examples and answers are those of [FI 2026]; only the income limit («Uw arbeidsinkomen is hoger
dan € 6.336.») and the birth date of the child moved up. `iackRecht` is the statute,
`iackRechtMetGoedkeuring` adds the policy that a partner of less than six months does not count. -/

/-- Voorbeeld 1: C is P's partner from 1 August. «U krijgt de inkomensafhankelijke
combinatiekorting, want u voldoet aan alle voorwaarden». C does not: «omdat hij minder dan 6 maanden
tot hetzelfde huishouden als het kind». Under the statute alone P would get nothing either. -/
example :
    Heffingskortingen.iackRechtMetGoedkeuring Heffingskortingen.p2027 25000 true
        [⟨20000, false, true⟩] = true ∧
      Heffingskortingen.iackRecht Heffingskortingen.p2027 25000 true [⟨20000, false, true⟩]
        = false ∧
      Heffingskortingen.iackRecht Heffingskortingen.p2027 20000 false [⟨25000, false, true⟩]
        = false := by
  decide +kernel

/-- Voorbeeld 2: B is P's partner until 1 July, C from 1 July. «C krijgt de inkomensafhankelijke
combinatiekorting», who is not the parent. «U hebt geen recht op de inkomensafhankelijke
combinatiekorting, omdat u een fiscale partner hebt met een lager arbeidsinkomen. Ook B heeft geen
recht op de korting, omdat uw arbeidsinkomen lager is dan dat van B.» -/
example :
    Heffingskortingen.iackRechtMetGoedkeuring Heffingskortingen.p2027 25000 true
        [⟨40000, false, false⟩, ⟨20000, false, false⟩] = false ∧
      Heffingskortingen.iackRecht Heffingskortingen.p2027 40000 true [⟨25000, false, false⟩]
        = false ∧
      Heffingskortingen.iackRecht Heffingskortingen.p2027 20000 true [⟨25000, false, false⟩]
        = true := by
  decide +kernel

/-- Voorbeeld 3: B until 1 July, C from 1 October. P gets it: «U hebt 2 fiscale partners, maar
alleen het fiscaal partnerschap met B is hier van belang.» B and C do not. -/
example :
    Heffingskortingen.iackRechtMetGoedkeuring Heffingskortingen.p2027 25000 true
        [⟨40000, false, false⟩, ⟨20000, false, true⟩] = true ∧
      Heffingskortingen.iackRecht Heffingskortingen.p2027 40000 true [⟨25000, false, false⟩]
        = false ∧
      Heffingskortingen.iackRecht Heffingskortingen.p2027 20000 false [⟨25000, false, true⟩]
        = false := by
  decide +kernel

/-- With a fiscal partner all year the combination credit goes to the one who earns less, also when
the child is not his. Parent P has a wage of € 25.000 and a child under 12: next to C (€ 20.000) the
credit goes to C and not to P, next to B (€ 40.000) it goes to P. These are the returns that
`belastingSamen` uses (Wet IB art. 8.14a lid 1 c). -/
theorem iack_naar_de_partner_die_minder_verdient :
    let metC := huishoudenSamen 1 0 20000
    let metB := huishoudenSamen 1 0 40000
    ((aangifte metC 25000).iackRecht, (aangiftePartner metC 25000).iackRecht) = (false, true) ∧
      ((aangifte metB 25000).iackRecht, (aangiftePartner metB 25000).iackRecht)
        = (true, false) := by
  decide +kernel

-- Own arithmetic, the income tax and premiums of these couples (one child, wage only, no savings,
-- the whole year). Alone P gets the credit and owes nothing. With C, who then gets it, P owes
-- 784,48 in 2026 and 961,09 in 2027 and C nothing. With B, P keeps the credit and owes nothing, and
-- B owes what he owed alone.
example :
    belasting (alleen 1 0) 25000 regels2026 = 0 ∧ belasting (alleen 1 0) 25000 regels2027 = 0 ∧
      belastingSamen regels2026 ouderMetHuisgenoot 1 25000 20000 = 784.47685 ∧
      belastingSamen regels2027 ouderMetHuisgenoot 1 25000 20000 = 961.09086 ∧
      belastingSamen regels2026 ouderMetHuisgenoot 1 25000 40000
        = belasting (alleen 0 0) 40000 regels2026 ∧
      belastingSamen regels2027 ouderMetHuisgenoot 1 25000 40000
        = belasting (alleen 0 0) 40000 regels2027 := by
  decide +kernel

/-! ### Official amounts for fiscal partners -/

/-- With a fiscal partner all year the income of both counts for the threshold for medical costs.
[FP]: «U hebt een drempelinkomen van € 23.000. [...] Uw
drempelbedrag is in dit geval € 379.» With a partner who has € 15.000: «Het drempelbedrag voor u
samen is dan € 627.» Exact 379,50 and 627,00. The page names no year; 2026 and 2027 give the
same. -/
theorem drempel_ziektekosten_met_partner :
    ∀ p ∈ [PersoonsgebondenAftrek.p2026, PersoonsgebondenAftrek.p2027],
      PersoonsgebondenAftrek.drempelZorgkosten p false 23000 = 379.5 ∧
        PersoonsgebondenAftrek.drempelZorgkosten p true (23000 + 15000) = 627 := by
  decide +kernel

end NlTax.Samenwonen.Tests
