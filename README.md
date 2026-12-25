# nl-tax-lean

A model of Dutch income tax (boxes 1, 2 and 3) and the four toeslagen for 2026 and 2027, written in
Lean 4, with machine-checked proofs about its cliffs and edge cases. Wages, pensions, dividends and
the yearly profit of a business go in as amounts.

This is not tax advice. No tax adviser or lawyer has reviewed it.

## Reading it without knowing Lean

Lean is a programming language that can also check mathematical proofs. Here the programs are the
tax rules, and the proofs are claims about what those rules do.

- A **definition** (`def`) is one rule written as a function. Amounts are exact fractions, so
  37.56% of a euro is exactly 0.3756 and nothing is lost to rounding. Each definition names the
  article it follows, and its comment says what it means and quotes the Dutch text:

  ```lean
  /-- The algemene heffingskorting, which everyone gets, for a given verzamelinkomen.

  «De algemene heffingskorting bedraagt € 3.115, verminderd, doch niet verder dan tot nihil, met
  6,398% van het gedeelte van het verzamelinkomen dat meer bedraagt dan € 29.736.» (lid 2) … -/
  @[artikel "Wet IB 2001" "8.10"]
  def algemeneHeffingskorting (p : Parameters) (verzamelinkomen : Euro) : Euro :=
    verminderdTotNihil p.ahkBedrag
      (p.ahkAfbouwpercentage * voorZoverMeerDan verzamelinkomen p.ahkAfbouwgrens)
  ```

  Where the law leaves a question open, the definition says so with `@[modelkeuze "…"]` (model
  choice) and the reason. The build fails if a definition, public or private, has neither mark.
- A **theorem** is a claim about every input in a range, not about a few test values.
  `employee_max_marginal_rate_is_56_01` says that for an employee under AOW age no extra euro of
  wage ever costs more than 56.01 cents, and that no lower figure holds. Lean accepts a theorem
  only with a complete proof. The build fails on a missing proof (`sorry`), on a proof the kernel
  does not check itself (`native_decide`), and on any axiom beyond Lean's three standard ones, in a
  theorem or a definition.
- A **test** (an `example`, or a named `theorem` in `NlTax/Tests/`) runs the model on an official
  worked example, a court case or a published table, or on our own arithmetic from the statute, and
  checks the result. The files mark which ones are ours.

A proof shows that the model behaves as the theorem says. It does not show that the model is the
law. That rests on the quotes, the official examples and the reviews described below, and it can be
wrong.

Comments in the code write amounts the Dutch way (€ 38.883 and 0,523). The Lean code writes 38883
and 0.523, and this file writes €38,883.

Where to start:

- `docs/index.html` explains each theorem of `NlTax/Theorems/` in plain English next to its Lean
  statement. Clone the repository and open it in a browser.
- `NlTax/Inkomstenbelasting.lean` puts the whole assessment together, in the order of a tax return.
- `NlTax/Tests/` holds the official examples and our own checks, each file with its list of sources.

## What the theorems show

A selection. The first two groups are about couples and the third compares 2027 with 2026. All other
figures are exact 2026 amounts for one person, rounded to cents, and without toeslagen except in the
toeslagen group. Box 3 figures use the forfait with the 1.37% bank rate, without the
tegenbewijsregeling unless stated. Box 2, box 3 and annuity figures are before credits, and the box
2 ones assume no personal deductions or earlier losses. None of the figures includes the
income-related Zvw contribution.

### Living together

Two adults go from two homes to one, and stay there all year. Both are 21 or older and born in 1963
or later, and have only a wage, no savings and no paid childcare. All children are under 12 and
belong to the first adult. A registered partnership counts as a marriage. The amounts are per year,
for the two together, with the toeslagen in whole euros as awarded. **What they save by sharing rent
and living costs is not counted.** The toeslag amounts of the first household, and of the couple
below that gains with rent, were compared with the official calculator of Dienst Toeslagen
(`NlTax/Tests/Samenwonen.lean`). The income tax was not, because that calculator has none.

Someone born before 1963 with little or no income can have the algemene heffingskorting paid out
through a partner, up to €3,115 in 2026 and €3,164 in 2027 (Wet IB 2001 art. 8.9). Such a couple can
gain where the figures below show a loss.

An own home is not in the amounts either. Partners for the income tax may divide the income from the
home, such as the mortgage interest deduction, between them as they like (art. 2.17). That can also
turn a loss into a gain. The payroll minimum of the arbeidskorting (art. 8.11 lid 2) is not modelled
and can change these amounts.

- **In 2026 living together costs this made-up couple €14,296.** One is a parent on €30,000 with two
  children under 12 and a rent of €750 a month. The other earns €25,000 and had no rented home. They
  pay €1,461 more tax and premiums, and get €3,064 less zorgtoeslag, €4,601 less kindgebonden budget
  and €5,170 less huurtoeslag. Being married makes no difference (`voorbeeld_2026`).
- **In 2027 it costs them €14,168 if they are married or have a notarial contract, and €6,123 if
  they are not toeslagpartners** (`voorbeeld_2027_gehuwd_of_contract`, `voorbeeld_2027_ongehuwd`).
  The lower amount is for an unmarried couple with no registered partnership, no notarial contract,
  and no child, pension or own home together. They are still partners for the income tax, so the
  inkomensafhankelijke combinatiekorting moves to the one who earns less, and the huurtoeslag counts
  both incomes.
- **A couple like that who already live together stop being toeslagpartners on 1 January 2027.** A
  toeslag they had a right to on 31 December 2026 goes on without a new application (Stb. 2026, 326,
  art. VIIIA, and Kamerstukken II, 36 932, nr. 7). For the one who applied, zorgtoeslag, kindgebonden
  budget and kinderopvangtoeslag go on from January on that person's own income and wealth. The other
  counts as having applied for the zorgtoeslag too, and for kindgebonden budget and
  kinderopvangtoeslag only as a parent of the child. The huurtoeslag goes on too, but still counts the
  income and wealth of both: the other is then a medebewoner, someone who lives in the home without
  being the partner. With savings the huurtoeslag can then end. As partners they could have up to
  €76,958 together in 2026, and in 2027 neither may have more than €39,480 on 1 January (Awir art. 7
  lid 3 and 4). **A toeslag they had no right to in 2026 does not start by itself.** The couple above
  earned too much together for zorgtoeslag in 2026, so each of them has to check that there is an
  application for 2027. Both still have to report changes in income or wealth. The model does not
  have this transition.
- **Without rent or an own home, two toeslagpartners never gain by living together,** whatever each
  of them earns (`toeslagpartners_winnen_nooit`). Under the same conditions, a single parent on up to
  €60,000 who starts to live with a toeslagpartner loses at least €3,552 in 2026 and €3,641 in 2027,
  both adults counted (`ouder_verliest_minstens`). Two who are partners for the income tax only, and
  who paid no rent before the move and pay none after it, lose at most €2,927 in 2027
  (`alleen_fiscale_partners_verliezen_hoogstens_de_iack`).
- **With rent a couple can gain.** A single renter without children on €40,000, with a rent of €750 a
  month, who marries someone with no income and no rented home before gets €2,489 more in 2026. For a
  home with two persons the huurtoeslag starts to fall at a higher income, and falls more slowly
  (`met_huur_kan_een_paar_winnen`).
- **For two adults without children, a contract or a marriage can cost zorgtoeslag.** Two on €30,000
  and €25,000 in a home of €750 a month lose €3,373 of huurtoeslag in 2026 by living together if only
  the first rented before. With a notarial cohabitation contract, or married, they lose €3,064 of
  zorgtoeslag too (`contract_of_huwelijk_kost_zorgtoeslag`).

### One wage or two

A made-up couple who already live together and are partners for the toeslagen and the income tax. Both
are 21 or older and born in 1963 or later. A whole year, wages only, no own home, no savings, and no
paid childcare except in the last point. The payroll minimum of the arbeidskorting (art. 8.11 lid 2)
is not modelled and can change these amounts.

- **Two wages of €25,000 leave €9,290 more than one wage of €50,000** in 2026, and €10,075 more with
  two children under 12 (`twee_verdieners_houden_meer_over`). All of it is income tax, because the
  toeslagen look at the joint wage only (`toeslagen_volgen_het_gezamenlijke_loon`).
- **In 2026, next to a wage of €30,000, the household keeps 86 to 57 cents of each extra euro of a
  second wage** up to about €21,314, before the toeslagen are rounded, with two children under 12 and
  a rent of €750 a month (`tweede_verdiener_houdt_over`). The second earner owes no income tax up to
  €30,000. The toeslagen that fall take the rest. Of the first €10,000 the household keeps €6,692,
  with the toeslagen as awarded (`tweede_verdiener_eerste_tienduizend`).
- **A fifth working day can leave almost nothing.** Take a couple without rent, with two children in a
  day nursery at €11.62 an hour, 11 hours a day, and one partner on €48,000. In 2026 each of the first
  four days a week at the minimum wage leaves €3,739 to €4,884 a year, after tax, toeslagen and the
  nursery bill. The fifth leaves €271 (`extra_werkdag_met_opvang`). Five days are 238 hours of care a
  month for each child, and the kinderopvangtoeslag counts 230. So the last half day costs €1,272,
  if the nursery bills half a day as 5.5 hours (`laatste_halve_dag_kost_geld`).

### 2027 against 2026

The same household in both years, with the same wage and the same rent: an employee aged 21 or older
and under AOW age, with no other income, no paid childcare and no savings unless stated. What
someone has to spend is the wage minus income tax and premiums, plus the toeslagen, per year. The
toeslagen are not rounded to whole euros, unless stated. The payroll minimum of the arbeidskorting
(art. 8.11 lid 2) is not modelled and can change these amounts.

- **Savings above €119,122 end two toeslagen in 2027.** Someone without a partner who has more than
  that in the bank on 1 January gets no zorgtoeslag and no kindgebonden budget, at any wage. In 2026
  the limit is €146,011 (`lagere_vermogensgrens_in_2027`). A single parent with two children under
  12, a wage of €25,000 and €119,123 in the bank is awarded €10,126 of toeslagen in 2026 and nothing
  in 2027 (`ouder_boven_de_lagere_vermogensgrens`). For partners the limit goes from €184,633 to
  €158,748.
- **A parent and a housemate stop being toeslagpartners.** In 2026 two adults at one address are
  partners for the toeslagen if a child under 18 of one of them lives there too, with no third adult
  and no commercial rent between them, or if they were partners the year before. Both grounds end on
  1 January 2027. Unless they are married or have a notarial contract, a child, a pension or a home
  together, they stay partners for the income tax only (`alleen_nog_fiscale_partners_iff`). For the
  huurtoeslag the housemate then counts as a medebewoner, unless they rent a part of the home from
  the claimant under a written contract. Their income still counts there. Their wealth is tested
  alone against the limit for one person, no longer together with the claimant's. The income that
  counts changes for the zorgtoeslag, the kindgebonden budget and the kinderopvangtoeslag. The
  change makes nobody a toeslagpartner (`geen_nieuwe_toeslagpartners_in_2027`). The exceptions in
  the law, such as the one for a parent with an adult child, are left out.
- **A single renter at €750 a month has more to spend in 2027, at any wage.** It is at least €13.69
  more, at a wage of €23,425, and at most €707.74 more, at €30,910
  (`huurder_750_heeft_meer_in_2027`). That does not hold for every rent. At €600 a month the same
  renter has €67.61 less at €23,425, a checked example in `Theorems/Jaar2027.lean`. With any rent
  from €600 a month, an extra euro of wage leaves 18.93 cents from €30,910 to €39,337 in 2027. In
  2026 it leaves 19.07 cents from €29,736 to €38,883 (`huurder_houdt_over_in_2027`).
- **A single parent who rents has as much or more to spend up to a wage of about €135,834.** With
  two children under 12 and a rent of €750 a month it is at most €1,009.12 more, at a wage of
  €32,475. Above €135,834 it is less, by at most €86.36 (`ouder_750_in_2027`).
- **Without children, income tax and premiums rise only for a wage between €12,105.61 and
  €26,493.84** (`meer_belasting_in_2027_iff`). The largest rise is €183.39, at about €25,845. The
  largest fall is €316.73, at about €47,785 (`belasting_2027_tegen_2026`). With the zorgtoeslag
  added, a single person who does not rent has less to spend only between €20,308.64 and €26,001.96,
  by at most €44.40 (`alleenstaande_zonder_huur_2027`).

### Wages, pensions and credits

- **An employee's top marginal rate is 56.01%, not 49.50%.** Under AOW age with only a wage, each
  euro from €78,426 to €132,919.19 costs 49.50% tax plus 6.51% of lost arbeidskorting, and no wage
  has a higher rate (`employee_max_marginal_rate_is_56_01`). Someone past AOW age with only a
  pension peaks at 55.75% (`pensioner_max_marginal_rate`). With a wage between €46,002 and €59,782
  as well, it is 59.00% (`working_pensioner_marginal_rate_46002_to_59782`).
- **The 2026 table drops twice.** Its kolom III amounts are whole euros just below the exact tax, so
  €38,884 is taxed €0.15 less than €38,883 (`tax_table_2026_not_monotone`). Just above €78,426 the
  tax falls €0.35 (`tax_2026_just_above_78426`).
- **A negative marginal rate, 40 cents wide.** Between €11,965 and €11,965.40 two parts of the
  arbeidskorting build up at once, so earning more lowers what an employee owes
  (`employee_negative_marginal_rate_11965_to_11965_40`). The payroll minimum of art. 8.11 lid 2 is
  not modelled and can remove this window.
- **One day of birth, €2,545.** With €38,883 of pension and no wage, someone born on 1 January 1960
  owes €2,544.69 more than someone born a day earlier. The younger one pays €583 more premium and
  gets no ouderenkorting (€2,067), while the older one loses a month of the AOW part of the credits
  (€106) (`aow_cliffs_after_credits`).
- **Being born before 1946 instead of in 1946 can cost more**, before credits, by less than €0.53,
  for an income just above €38,883 (`older_table_costs_more_iff`, `older_table_extra_cost_lt`).
- **Earning more than your partner can cost €3,032.** The inkomensafhankelijke combinatiekorting
  goes to the parent who earns less. With a child under 12 who lives with them for at least six
  months, a parent whose partner earns €32,720 or more loses all of it by earning one euro more than
  the partner (`iack_cliff_at_partner_income`). It moves to the partner only if the child lives
  with the partner too (`iack_couple_total`).
- **Deductions in the top bracket save 37.56%, not 49.50%.** Art. 2.10 lid 2 limits own-home costs,
  the persoonsgebonden aftrek and the other deductions of lid 3 (`deduction_saving_2026_top`).

### The own home

- **Extra mortgage interest can raise your tax.** Below the eigenwoningforfait a euro of interest
  lowers income by 28 cents. If that moves income back across a drop in the table, the tax rises, by
  €0.33 in one case (`extra_interest_can_raise_tax_2026`).
- **One euro behind the repayment curve can cost the whole deduction.** For a loan under the rules
  since 2013, a debt above its curve on two 31 Decembers in a row, without an excuse in art.
  3.119e, stops being eigenwoningschuld from the third year, not just the arrears
  (`een_euro_boven_curve_klif`). An instalment paid in the first five working days of January
  counts on 31 December (UR IB 2001 art. 17aa).

### Business, annuities, personal deductions and losses

- **One hour can cost a business owner the zelfstandigenaftrek.** Someone under AOW age who is past
  the starter years and works 1,224 hours instead of 1,225 loses the €1,200 of 2026 for good. Unused
  amounts of earlier years have to wait, and one from 2017 expires
  (`een_uur_tekort_kost_de_zelfstandigenaftrek`). For someone with only profit the €1,200 saves at
  most €460.50 in income tax and premiums (`zelfstandigenaftrek_bespaart_hoogstens_460`). It also
  lowers the Zvw contribution, by up to €50.81.
- **Ordering in two years can double the investment deduction.** Orders of €70,602 in 2025 and
  €71,683 in 2026 give €39,839.80 of kleinschaligheidsinvesteringsaftrek. The same orders in 2026
  alone give €19,350.85 (`kia_twee_jaren_kan_dubbel`).
- **Cashing in a slightly bigger annuity can leave you less.** Up to €5,513 there is no 20%
  revisierente, if nothing has been paid out yet. In the top bracket, with all premiums deducted,
  cashing in between €5,513 and about €9,128 leaves less than cashing in €5,513
  (`netto_afkoop_2026`). For a contract of 2016 or later the counter-proof of AWR art. 30i can shrink
  or remove this.
- **One euro of income can cost €794 of care deduction.** Paid home help counts only above a
  threshold, which goes from 2% to 3% of the whole income at €79,387. A single person under AOW age
  who paid at least €4,839 for home help, and has no other care costs, loses €793.96 of deduction
  there (`gezinshulp_een_euro_over_de_grens`).
- **Two years of gifts in one year can be deducted better, or worse.** Ordinary gifts, not periodic
  or cultural ones, count above 1% of income or €60, whichever is more, and up to 10% of income. With
  the same income in both years, giving two years' worth in one year raises the deduction by one such
  threshold, if each year's gifts alone pass it and the total stays within the threshold plus 10% of
  income (`giften_bundelen`). Someone with at least €6,000 of income who gives 11% of it or more each
  year loses 10% of income in deduction that way (`giften_bundelen_boven_het_maximum`).
- **Old losses can be used up for nothing.** Set-off goes on after the credits already cover the tax.
  An employee under AOW age with only a €40,000 wage owes nothing once old losses reach about €17,526
  (`verlies_bruikbaar_deel_40000`). Larger losses are still used, up to €40,000.

### Toeslagen

The earner is an employee aged 21 or older and under AOW age, in a household that stays the same
all year, without savings unless stated. Wage means taxable wage, after the employee's own pension
contribution. The rates are before the awards are rounded to whole euros. The amounts in the last
point are after it.

- **A single renter on €29,736 to €39,507 keeps less than 20 cents of an extra euro.** With rent
  of at least €600 a month, an extra euro of wage leaves 19.07 cents up to €38,883 and 17.26 cents
  above it (`alleenstaande_huurder_houdt_over`). Tax, premiums, and lower credits, zorgtoeslag and
  huurtoeslag take the rest. The zorgtoeslag and the algemene heffingskorting both start to fall
  at €29,736. From €25,845 up to there the renter keeps 39.2 cents. Passing €38,883 also gives 52
  cents once, because the tax table drops there.
- **A single parent who rents keeps about 15 to 28 cents.** With two children under 12 and rent of
  at least €600 a month, this holds from a wage of about €31,651, where tax starts, to €51,335.
  The lowest rate, 14.66 cents, runs from €38,883 to about €41,028
  (`alleenstaande_ouder_houdt_over`). The 52 cents at €38,883 come on top here too.
- **One euro can cost a whole toeslag.** Take a single renter who pays €713.02 a month. At a wage
  of €40,857 one euro more ends a €24 zorgtoeslag and leaves €23.42 less (`minimum_van_24_euro`).
  This rests on the rounding order described below. At a wage of €20,000, €38,480 instead of
  €38,479 in the bank on 1 January costs the whole huurtoeslag of that year, €5,224
  (`vermogensgrens_huurtoeslag`).

### Box 2

- **The box 2 table drops too, so some partners have no cheapest split.** Kolom III prints €16,866
  where 24.5% of €68,843 is €16,866.535, so €68,844 of box 2 income is taxed €0.225 less than
  €68,843 (`belasting_niet_monotoon`). Full-year partners may split their joint box 2 income in any
  ratio. If it is above €68,843 and at most €137,686, every split can be beaten by another
  (`geen_goedkoopste_verdeling`). In whole euros the cheapest split gives one partner €68,844
  (`goedkoopste_verdeling_hele_euro`).
- **Splitting box 2 saves partners at most €4,475.33** against one of them taking it all
  (`partnerbesparing_hoogstens`). The equal split, which applies when they choose none, can cost
  up to about half a euro more than two singles (`gelijke_verdeling_duurder_iff`). €68,844 and nil
  pay €0.47 more (`gelijke_verdeling_duurder_voorbeeld`).
- **One share can move a holding from box 3 to box 2.** Take a company with 1,000 shares of €2,000
  that each pay €100 and keep their value. For a holder with nothing else, 49 shares cost €834.69 in
  box 3. With 50 shares (5%) the dividend costs €1,225 in box 2 (`vijftigste_aandeel`). With nothing
  else the algemene heffingskorting would cover either one.
- **A high dividend makes box 2 dearer than the box 3 forfait.** Take someone whose other box 3
  wealth is €59,357 or more in investments, and whose only box 2 income is a dividend of at most
  €68,843. Box 2 costs more in a year once the dividend is above about 8.82% of the holding's value
  (`box2_of_box3_dividendgrens`).

### Box 3

- **Box 3 can tax more than you earned.** Without the tegenbewijsregeling the tax can be any multiple
  of a positive actual return (`forfait_tax_exceeds_any_multiple_of_actual_return`). With it, the
  tax is at most 36% of that return, nil after a loss (`tegenbewijs_caps_box3_tax`).
- **Being partners can cost box 3 tax.** Full-year partners with €59,357 in shares on one side and
  €1,000,000 in the bank on the other pay €878.49 more than two singles under the forfait, whatever
  the split (`joint_assessment_costs_more_2026`). The tegenbewijsregeling can shrink or remove this.
  Repaying debt from savings can also raise box 3 tax (`repaying_debt_example_2026`).
- **One euro of policy value can cost €192.** A death-cover policy insuring more than €8,904 counts
  in full once it is worth more than €8,904. For a single person whose other box 3 wealth is
  €59,357 or more in investments, going from €8,904 to €8,905 costs €192
  (`uitvaartverzekering_klif_2026`).
- **The adopted Wet werkelijk rendement would tax a gain followed by an equal loss**, if the gain is
  above €1,800, because losses only carry forward, and only above €500 (`gain_then_loss_pays_tax`).
  The law is not in force, so these are not 2026 amounts: with its adopted 35.5% rate, €18,000 of
  gain in one year costs €5,751, and €1,800 a year for ten years costs nothing
  (`bunching_examples`).

## What is modelled

| Area | Articles | File in `NlTax/` |
|---|---|---|
| Rate tables, limit on deductions | Wet IB 2001 art. 2.10, 2.10a | `Box1/Tarief.lean` |
| Premie volksverzekeringen | Wfsv art. 7, 8, 10, 11; Regeling Wfsv art. 2.4-2.7 | `Box1/Tarief.lean` |
| Own home, repayment curve, reserve | Afdeling 3.6, 3.6a | `Box1/EigenWoning.lean` |
| Profit: hours test, entrepreneur and investment deductions | Afdeling 3.2 and 3.4 in part | `Box1/Winst.lean` |
| Annuity premiums, surrender, revisierente | Afdeling 3.5, 3.7 and 3.8 in part; AWR art. 30fc, 30hb, 30i | `Box1/Inkomensvoorzieningen.lean` |
| Box 1 losses | Art. 3.148, 3.150 lid 1 and 5 | `Box1/Verliezen.lean` |
| Personal deductions: alimony, care costs, gifts | Hoofdstuk 6 in part; UR IB 2001 art. 37, 38, 40 | `PersoonsgebondenAftrek.lean` |
| Credits, their split and cap | Hoofdstuk 8; Wfsv art. 9, 12 | `Heffingskortingen.lean` |
| Box 2: the 5% test, benefits, disposals, losses, rate | Hoofdstuk 4 in part, art. 2.12, 2.17 lid 5 b | `Box2/AanmerkelijkBelang.lean` |
| Box 3 forfait, exemptions, arbitrage, let homes | Afdeling 5.1-5.5, art. 2.13, 2.17; UB IB 2001 art. 17a, 17b | `Box3/Forfaitair.lean` |
| Tegenbewijsregeling | Art. 5.25-5.32a | `Box3/Tegenbewijs.lean` |
| Wet werkelijk rendement (published, not in force) | Stb. 2026, 488; Stb. 2026, 489 art. I; Stb. 2026, 484 art. LXIA | `Box3/WerkelijkRendement.lean` |
| Assessment for one taxpayer | Art. 2.7, 2.12, 2.14 lid 3 a, 2.18, 3.1, 4.1, 6.2, 8.8 | `Inkomstenbelasting.lean` |
| Toeslagen: the shared rules, zorg, kindgebonden budget, huur, kinderopvang | Awir art. 5, 7, 8, 14; Wet op de zorgtoeslag art. 1-4; Wet op het kindgebonden budget art. 1-3; Wet op de huurtoeslag art. 2, 5, 7, 13, 16, 17, 20, 21; Besluit kinderopvangtoeslag art. 1-4, 6, 8, 8a; each in part | `Toeslagen/` |
| Who are toeslagpartners in 2026 and in 2027 | Awir art. 3; AWR art. 5a; Wet IB 2001 art. 1.2 | `Toeslagen/Partnerbegrip.lean` |
| What a household keeps, with toeslagen | The rows above, for one household that stays the same all year | `Toeslagen.lean` |
| Two adults apart and in one home, tax and toeslagen | The rows above | `Samenwonen.lean` |
| Indexation check of the printed figures: most of 2027, and for 2026 the rates, own home, credits and box 3 | Hoofdstuk 10 | `Theorems/Indexatie.lean` |

An employee is a record with two fields, both the wage: box 1 income and arbeidsinkomen. For a
business, annuity premiums, personal deductions or old losses, `Aangifte.metFeiten` works out the
taxable profit, the deductions and the loss set-off and fills them in. It starts from the yearly
profit and hours, the premiums, the care costs, alimony and gifts, and the losses still open.
`aanslag` does both steps in one call and gives what is due, after moving home debt that is not
eigenwoningschuld to box 3. Investment deductions, the revisierente and a few other rules are
separate functions that the caller applies.

Most results are in `NlTax/Theorems/`, examples and tables in `NlTax/Tests/`. Some modules end with
results of their own, such as the incomes at which the zorgtoeslag, the huurtoeslag and the
kindgebonden budget end.

Each module with yearly amounts has those of 2026 and 2027 next to each other, as `p2026` and
`p2027` or a name such as `tarief2027`. For the whole assessment of 2027 the year is `jaar2027` in
`Inkomstenbelasting.lean`, and `Toeslagen.lean` takes `regels2027` as a last argument. The income tax
modules also have 2025, for comparison. No consolidated 2027 text was online on 24 December 2026, so a 2027 rule is the 2026
text with the changes published in the Staatsblad and Staatscourant up to that day. The theorems use
the 2026 amounts unless they name another year. `Theorems/Jaar2027.lean` compares the two years.

### Points that are not settled

- **Box 3 percentages for bank balances and debts.** Only the rate for overige bezittingen is
  final: 6% in 2026, 6.38% in 2027. The other two are set early in the next year. On 1 January 2027
  the statute still reads the final 2025 figures, 1.37% and 2.70% (Stcrt. 2026, 3708). The final
  2026 figures, due early in 2027, will replace them, also in the text for 2027, until the final
  2027 figures follow early in 2028. Provisional assessments use 1.28% and 2.70% for 2026 and 1.27%
  and 2.85% for 2027. The model has both sets for each year (`p2026Wettekst`, `p2026Voorlopig`,
  `p2027Wettekst`, `p2027Voorlopig`). The 1 January 2026 text (1.44%, 2.61%) is only in
  `NlTax/Tests/Box3.lean`.
- **Wet werkelijk rendement box 3.** Published on 21 December 2026 (Stb. 2026, 488), with changes in
  Stb. 2026, 489, art. I (financial instruments taxed on realisation) and Stb. 2026, 484, art. LXIA
  (35.5% up to €60,000, 38.5% above). A royal decree sets the start year. We found none by 24
  December 2026. The government intends 2029, and the model does not fix a year.
- **The 2.35% row of the eigenwoningforfait.** The model uses the statute's rate for homes above
  €1,350,000 (€1,370,000 in 2027). Cases on whether that rate breaches the ECHR were before the Hoge
  Raad on 24 December 2026. The conclusions (ECLI:NL:PHR:2026:1157 and 1158) see a breach, but say a
  court cannot repair it and advise to reject the appeals.
- **The highest inkomensafhankelijke combinatiekorting of 2027.** The model has €2,927, as the
  explanation of Stcrt. 2026, 43889 and the Belastingdienst print. The printed amounts it comes from
  give €3,079 − €153 = €2,926 (`iack_maximum_2027`). With €2,926 the single parent in "2027 against
  2026" would have up to €1 less to spend in 2027. Without rent before or after the move, the most
  that partners for the income tax only can lose by living together would be €2,926.
- **The childcare table of 2027.** Art. 8 lid 3 of the Besluit kinderopvangtoeslag gives 39.1% for
  the first child from an income of €171,406. The table of the same decree still gives 41.6% and
  39.6% there and reaches 39.1% at €179,459. The model follows the table. Read to the letter, art. 8
  would pay up to €800.40 a year less for one child (`artikel_8_lid_3_tegen_de_tabel`).
- **Not published by 24 December 2026.** The Milieulijst 2027, so the maximum of €25 million per
  asset for the milieu-investeringsaftrek is the one of 2026. The kinderbijslag of 2027, which the
  model leaves out. The decree with the exceptions to the new partner rule of the toeslagen.

## How it was checked

1. **Sources.** Statute texts come from the official open-data repository
   (repository.officiele-overheidspublicaties.nl), the rest from official sites: the
   Belastingdienst, Dienst Toeslagen, the Staatsblad, the Staatscourant, parliamentary papers and
   rechtspraak.nl.
2. **Figures.** Every official figure was recomputed apart from the Lean code before it went into a
   test, and the Dutch quotes in the code were compared with the saved statute texts by script.
3. **Rules.** Each module was compared with its articles in a separate review. These reviews fixed,
   among others, an alleenstaande ouderenkorting under AOW age, a negative eigenwoningreserve
   raised to nil, the €8,904 policy test run per policy instead of per holder, and a 90% letting
   test too loose for short periods.
4. **Theorems.** A second review checked that each theorem says what its name and comment claim,
   that its conditions can all hold at once, and recomputed the key numbers with separate code.
5. **Coverage.** [docs/coverage.md](docs/coverage.md) lists each provision in scope and its status.
6. **A review of all of 2026.** In December 2026 every area was checked again against the statute,
   the official figures and published court rulings. It changed two rules to follow the courts
   (below) and corrected smaller points, mostly in comments and in this file.
7. **A review of the 2027 rules and of the results for couples.** Both came after the review of 2026
   and had one of their own. It compared the rules with the published changes and recomputed the key
   numbers of the theorems with separate code. It had no consolidated 2027 text to compare with,
   because none was online.

No tax adviser or lawyer took part in these reviews. Lean proves the theorems about the model.
Whether the model reads the law right rests on the reviews.

## Where the model follows court rulings

Two rules are not spelled out in the 2026 statute in a way that settles the amounts. The model
follows published rulings. In both cases the parties did not dispute the point.

- **The year someone reaches the AOW age.** The AOW premium stops on the first day of the month in
  which the person reaches the AOW age (Wfsv art. 10 lid 2). The AOW part of the credits follows the
  same whole months: someone who reaches the AOW age on 18 June pays AOW premium for five months,
  150/360 of the year (ECLI:NL:GHARL:2024:1290, ECLI:NL:RBNNE:2023:3585, ECLI:NL:RBZWB:2025:6274).
- **The toetsniveau of art. 8.9.** The payout to a partner with little income is capped by the
  algemene heffingskorting that applies to that partner. That leaves out the AOW part the partner
  has lost: all of it past the AOW age, part of it in the year the AOW age is reached, as in both
  rulings (ECLI:NL:GHARL:2021:4512, ECLI:NL:RBZWB:2025:6274).

## Where official figures and the statute disagree

The tests record each gap, and the cause where one was found.

- The Belastingdienst's "Box 1" page rounds AOW-year rates half up. Regeling Wfsv art. 2.6 rounds
  down, so six of its 2026 rates are 0.01 point too high.
- Fiscale informatie 2026 gives 35.75% as the first-bracket rate past AOW age, not 17.85%. The 2027
  edition has two AOW-year typos.
- Two 2027 examples add up brackets instead of using kolom III, which adds €0.70. In 2026 that
  shortcut overstates by €0.52 or €0.87 (`tax_2026_bracket_sum_minus_rounding`).
- Five 2025 box 3 examples on one page do not follow from the 2025 figures. Two use 2026 figures, one
  of them without the debt threshold. A Fiscale informatie 2025 example uses 1.44% instead of 1.37%.
- The credit tables of 2026 exceed the statutory caps at a few incomes and end the algemene
  heffingskorting at €78,426, not €78,423.09.
- Fiscale informatie 2027 still prints figures that the last changes replaced: €4,950 as the top
  forfait amount (law €4,795), the meewerkaftrek at 1.25% to 4% (law 0.32% to 1%), a stakingsaftrek
  of €3,630 (law €908) and €500,000 as the limit on borrowing from the own company (law €420,000).
- The 2027 calculator of Dienst Toeslagen tests the zorgtoeslag against the €24 minimum before
  rounding, so it pays nothing from €43,014 to €43,017 (one person) and from €54,288 to €54,290
  (partners). The page of Dienst Toeslagen gives €43,017 and €54,290 as the last incomes with a
  right to it.
- For 2027 the page of Volkshuisvesting Nederland on the huurtoeslag gives every household of more
  than one person the aftoppingsgrens of €793.18. Wht art. 20 lid 2 gives two persons the €740.12 of
  someone alone. With a rent from €793.18 the page would pay two persons €13.27 a month too much.
  For 2026 the same page has the groups right.
- For a let home the Belastingdienst's test ("10% of meer lager") is stricter than the statute's
  ("ten minste 10% hoger") between 90% and 90.9% of the table value
  (`marktwaardeplafond_strenger_bij_belastingdienst`).
- Fiscale informatie 2026 has an example of a box 2 loss from 2024, turned into a belastingkorting in
  2026. One chapter lets it be used until 2032. Another says 2033, but sets it off against 2024
  first. Art. 4.53 lid 4 gives 2026 to 2033.
- Examples in Fiscale informatie 2025 and 2026 use €2,740 as the zelfstandigenaftrek of 2025. The
  2025 text of art. 3.76 says €2,470.
- The gift worksheet of Fiscale informatie 2025 to 2027 adds the increase for periodic cultural gifts
  to the maximum for other gifts. Art. 6.39a lid 3 allows only the increase on other gifts.
- For the annuity premium someone may deduct on ending a business, Fiscale informatie 2026 takes
  earlier pension provisions off the profit. Art. 3.129 takes them off the maximum. Depending on the
  amounts, either reading allows more (`staking_lezing_fiscale_informatie`).
- Fiscale informatie 2026 lets mortgage arrears from 2022, caused by a mistake, be made up until
  1 January 2026. Art. 3.119e lid 2 b says 31 December 2024.

## Where the model departs from the law

We found no rounding rule for income, tax, premiums or credits in an assessment, so the model uses
exact fractions and rounds only the AOW-year premium percentage (Regeling Wfsv art. 2.6). The
Belastingdienst's whole-euro rounding sits in separate helpers.

The source marks open points with `@[modelkeuze "…"]` or a "Model choice" line. Those that matter:

- Income of nil or less gives nil tax. Art. 2.10 lid 2 uses the signed income, and lid 3 counts a
  negative own-home amount as nil.
- AOW position and birth before 1946 are inputs.
- Credits set off against tax and premium stop at nil, so their split does not change the total
  (`split_over_tax_and_premium_irrelevant`).
- A debt that left under art. 3.119e stays out for good. The law lets it qualify again: art. 3.119c
  lid 8 then treats it as a new debt, and the Belastingdienst describes how. The order of the
  excuses and of the reserve layers is also chosen.
- Peildatumarbitrage (art. 5.24) is capped at what was moved and came back, and borrowed money comes
  off the bank balance, as the explanatory memorandum and the Belastingdienst describe.
- At a 0% rate the formula of art. 3.119c is 0/0, so the model uses its limit, a linear schedule.
- Unused zelfstandigenaftrek is used as soon as there is room. We read art. 3.76 lid 7 as giving no
  choice to wait.
- Sales of business assets with an earlier investment deduction are tested against the threshold of
  the year of sale (€2,900 in 2026, €3,000 in 2027), as the Belastingdienst does. Art. 3.51 read
  literally gives the threshold of the year of purchase (€2,400 to €2,800 for 2022 to 2024).
- The belastbaar inkomen of a loss year is negative. Reading it as nil changes only the correction of
  art. 2.10 lid 2, and only with deductions above the top bracket limit, €78,426 in 2026
  (`open_vraag_negatief_of_nihil`).
- In box 2, partners split one joint sum, as the return form does. Shares and options are tested
  apart for the 5% line. A relative's interest counts under art. 4.10 only if it passes the 5% test
  itself. Losses from 2018 and earlier keep nine years. The explanatory memorandum and the
  Belastingdienst say so, but we found no article that does. A loss past its term stays on the list,
  because art. 4.53 can still turn it into a credit.
- The zorgtoeslag and a single parent's kindgebonden budget start to fall at €29,736 in 2026 and
  €30,910 in 2027, the figures the Dienst Toeslagen uses. The formula in the law gives €29,735.42
  and €30,909.60, and we found no rule that rounds it. The threshold of partners for the
  kindgebonden budget is built on the same figure.
- An award is rounded to whole euros before the €24 minimum is tested. Awir art. 14 does not give
  the order. Only this one gives the official incomes at which the zorgtoeslag ends: in 2026 €40,857
  for one person and €51,142 for partners, in 2027 €43,017 and €54,290.
- For werkelijk rendement the model keeps the nil floor on negative income that the new art. 2.13
  drops, and does not index the €1,800 and €500.

## Out of scope, and why

- **How income arises in box 1.** Wages, pensions, periodic payments, freelance results and the yearly
  profit go into the assessment as amounts. Valuation, depreciation, reserves and private use of a car
  or home are not modelled.
- **The income-related Zvw contribution** (4.85% in 2026 up to €79,409, also due on profit,
  freelance income and alimony). It is a separate levy, so "what is due" leaves it out.
- **Parts of box 2:** emigration, share mergers and the dividend tax credit. What counts as a
  disposal, market values and which debts count are inputs. The whole assessment takes box 2 income
  as one amount. The box 2 rules that are in scope but not modelled are under "Coverage".
- **Non-residents and part-year residence** (apart from box 3 proration), double-tax relief, te
  conserveren inkomen.
- **Questions of fact:** main residence, whether a loan, annuity, care cost or gift qualifies, who is a
  partner, what is a financial instrument, business reasons, valuation. The answer is an input.
  `Toeslagen/Partnerbegrip.lean` has the grounds that make two people partners, and `Samenwonen.lean`
  applies them. The household in `Toeslagen.lean` takes the answer as input.
- **Old rights that need older records:** home debt and products from before 2013 (hoofdstuk 10bis),
  school costs and losses on venture loans (art. 10a.9, 10a.16).
- **Partners in the assessment.** The modules have partner rules, but `Inkomstenbelasting.lean`
  assesses one taxpayer, without the art. 8.9 payout or the green-investment credit. For a partner
  the caller passes their share of the joint personal deductions.
- **Procedure:** forms, deadlines, burden of proof, the thresholds of art. 9.4.
- **Parts of the toeslagen:** advances and recovery, applications and deadlines, non-residents,
  and two different partners in one year. `Toeslagen.lean` takes a household that stays the same all
  year, with children under 12 and partners under AOW age, and leaves out the art. 8.9 payout. The
  month rules are in the modules under `Toeslagen/`.

## Coverage

The table in [docs/coverage.md](docs/coverage.md) has 643 rows, one per article or group of leden:
331 covered, 10 partial, 36 missing and 266 out of scope (facts, procedure, valuation, how profit
arises, cross-border, old rights). It covers both years, with notes where a row needs one and a list
of the open rows by priority.

The 46 partial and missing rows are a few definitions each. By subject:

- Own home: a part-year or shared home in the whole assessment (3.112 lid 6), an aflossingsstand the
  partner used (3.119d lid 4), a sale during a payment postponement (3.119e lid 5), prepaid interest
  in the year of death (3.120 lid 4)
- Business: the limit on a limited partner's losses (3.9)
- Wages and other work: commuting by public transport (3.87), carried interest held through a company
  (3.95b lid 4-6), rent from lodgers (3.97)
- Annuities: one bought from the successor of the business (3.126 lid 1 a, 10a.29 lid 9), one day of
  interest in the counter-proof (UR AWR 31 lid 1)
- Personal deductions and losses: repaid care costs and revoked gifts (3.139 b-c), box 1 losses after
  a death, from a former bv or of a conscientious objector (3.150 lid 3, 4, 6 and 7)
- Credits: the green-investment credit, always nil in the whole assessment (8.19 lid 1), the 156-day
  co-parenting test (8.14a lid 1 b), the box 2 loss credit, never taken off the box 1 tax (2.11a)
- Box 3: mid-year values of let homes in the tegenbewijs (5.31 lid 4-5), and the costs of real estate
  (5.25a, 5.25b; Stb. 2026, 489), which wait for a royal decree
- Box 2 shares: the 5% test on profit-sharing certificates, cooperatives and other bodies (4.6 c-f),
  investment companies (4.14 lid 1-3 and 9, 4.16 lid 7, 4.27, 10.6ter lid 1), bonus shares (4.13 lid
  1 e and lid 2, 4.26)
- Box 2 prices: a sale of part of the rights in a share (4.19 lid 1), instalments, later price changes
  and options (4.28 to 4.32), prepaid interest (4.45)
- Box 2 after a death: dividends, losses and the loss credit (4.12a, 4.49 lid 4, 4.53 lid 4-5)
- Box 2 borrowing from the own company through a partnership or with a part-year partner (4.14a lid 7,
  4.14b lid 6)
- Box 2 rare cases (4.17a lid 13, 4.24a, 4.33a, 4.34 lid 4-5)
- Toeslagen: two kinds of childcare for one child in one month (Besluit kinderopvangtoeslag 8a), the
  income that counts after a partnership ends, a death or forgiven debts (Awir 8 lid 3-7)

Covered means a module has the rule. The whole assessment does not apply every one. See "Out of scope,
and why" above.

On 25 December 2026 the audit counts 1,339 definitions and fields and 1,242 theorems and lemmas, 464
of them on the walkthrough page, and `NlTax/Tests/` has 689 tests.

## Build

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
lake exe cache get      # Mathlib from the cache; never build it from source
lake build              # builds everything and runs the audit
scripts/check.sh        # build, a scan of NlTax/ for sorry, native_decide and axioms, and a check
                        # that NlTax/Audit.lean imports every file
python3 scripts/walkthrough.py   # regenerates docs/index.html
```

Lean and Mathlib `v4.37.1`. `#nltax_bronnen` prints every definition with its citation.

## Related work

- [lean-dutch-law](https://github.com/degrootruben/lean-dutch-law) (code MIT) encodes the structure
  and cross-references of Dutch laws in Lean, without article text, rules or amounts.
- [Catala](https://catala-lang.org) (compiler Apache-2.0) writes law as code next to the statute
  text, with a proof of concept for French income tax. Its proofs cover the language and rule
  conflicts, not what a tax computes.
- [nl-law-rocq](https://github.com/grootstebozewolf/nl-law-rocq) (EUPL-1.2) models box 1 for 2026 in
  Rocq for a wage earner. It claims a 56.01% peak, a −3.583% window at €11,965 and a 51.88-cent drop
  from €38,883.00 to €38,883.01. All three are proved here, the last as
  `employee_first_cent_above_38883`.

No code from these projects is used here.

## Licence

MIT, see [LICENSE](LICENSE).
