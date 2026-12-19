# nl-tax-lean

A Lean 4 model of Dutch income tax boxes 1, 2 and 3 and the four toeslagen for 2026, with
machine-checked theorems about its cliffs and edge cases. Wages, pensions, dividends and the
yearly profit of a business go in as amounts.

Every definition cites the article it encodes, or is marked as a helper or modelling choice:

```lean
@[artikel "Wet IB 2001" "8.10"]
def algemeneHeffingskorting (p : Parameters) (verzamelinkomen : Euro) : Euro :=
  verminderdTotNihil p.ahkBedrag
    (p.ahkAfbouwpercentage * voorZoverMeerDan verzamelinkomen p.ahkAfbouwgrens)
```

The build fails when a definition has neither mark, or when a named theorem depends on `sorry`,
`native_decide` or an axiom beyond Lean's three standard ones. `docs/index.html`, generated from
the sources, explains each theorem in `NlTax/Theorems` in plain language next to its Lean statement.

Status on 19 December 2026: a local draft. Nothing is published, and this is not tax advice.

## What the theorems show

A selection. Figures are exact 2026 amounts for one person, rounded to cents, and without toeslagen
except in the toeslagen group. Box 3 figures use the 1.37% bank rate. Box 2, box 3 and annuity
figures are before credits, and the box 2 ones assume no personal deductions or earlier losses.

### Wages, pensions and credits

- **An employee's top marginal rate is 56.01%, not 49.50%.** Under AOW age with only a wage, each
  euro from €78,426 to €132,919.19 costs 49.50% tax plus 6.51% of lost arbeidskorting, and no wage
  has a higher rate (`employee_max_marginal_rate_is_56_01`). A pensioner peaks at 55.75%
  (`pensioner_max_marginal_rate`).
- **The 2026 table drops twice.** Its kolom III amounts are whole euros just below the exact tax, so
  €38,884 is taxed €0.15 less than €38,883 (`tax_table_2026_not_monotone`). Just above €78,426 the
  tax falls €0.35 (`tax_2026_just_above_78426`).
- **A negative marginal rate, 40 cents wide.** Between €11,965 and €11,965.40 two parts of the
  arbeidskorting build up at once, so earning more lowers what an employee owes
  (`employee_negative_marginal_rate_11965_to_11965_40`). The payroll minimum of art. 8.11 lid 2 is
  not modelled and can remove this window.
- **One day of birth, €2,650.** With €38,883 of pension and no wage, someone born on 1 January 1960
  owes €2,650.25 more than someone born a day earlier: a €583 premium step plus the €2,067
  ouderenkorting (`aow_cliffs_after_credits`). This rests on the day count described below.
- **Being born before 1946 instead of in 1946 can cost more**, up to €0.52 just above €38,883
  (`older_table_costs_more_iff`).
- **Earning more than your partner can cost €3,032.** The inkomensafhankelijke combinatiekorting
  goes to the parent who earns less, so a parent on €45,592 to €78,423 who passes the partner loses
  all of it (`parent_due_jumps_when_crossing_partner`). It moves to the partner only if the child
  lives with the partner too (`iack_couple_total`).
- **Deductions in the top bracket save 37.56%, not 49.50%.** Art. 2.10 lid 2 limits own-home costs,
  the persoonsgebonden aftrek and the other deductions of lid 3 (`deduction_saving_2026_top`).

### The own home

- **Extra mortgage interest can raise your tax.** Below the eigenwoningforfait a euro of interest
  lowers income by 28 cents. If that moves income back across a drop in the table, the tax rises, by
  €0.33 in one case (`extra_interest_can_raise_tax_2026`).
- **One euro behind the repayment curve can cost the whole deduction.** A debt above its curve on
  two 31 Decembers in a row, without an excuse in art. 3.119e, stops being eigenwoningschuld from
  the third year, not just the arrears (`een_euro_boven_curve_klif`).

### Business, annuities, personal deductions and losses

- **One hour can cost a business owner the zelfstandigenaftrek.** Someone under AOW age who is past
  the starter years and works 1,224 hours instead of 1,225 loses the €1,200 of 2026 for good. Unused
  amounts of earlier years have to wait (`een_uur_tekort_kost_de_zelfstandigenaftrek`). For someone
  with only profit the €1,200 saves at most €460.50 (`zelfstandigenaftrek_bespaart_hoogstens_460`).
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
all year, without savings unless stated. The rates are before the awards are rounded to whole
euros. The amounts in the last point are after it.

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
  box 3. With 50 shares (5%) the dividend costs €1,225 in box 2 (`vijftigste_aandeel`). Both are
  before credits, and with nothing else the algemene heffingskorting would cover either one.
- **A high dividend makes box 2 dearer than the box 3 forfait.** Take someone whose other box 3
  wealth is €59,357 or more in investments, and whose only box 2 income is a dividend of at most
  €68,843. Box 2 costs more in a year once the dividend is above about 8.82% of the holding's value
  (`box2_of_box3_dividendgrens`).

### Box 3

- **Box 3 can tax more than you earned.** Without the tegenbewijsregeling the tax can be any multiple
  of a positive actual return (`forfait_tax_exceeds_any_multiple_of_actual_return`). With it, the
  tax is at most 36% of that return, nil after a loss (`tegenbewijs_caps_box3_tax`).
- **Being partners can cost box 3 tax.** Full-year partners with €59,357 in shares on one side and
  €1,000,000 in the bank on the other pay €878.49 more than two singles, whatever the split
  (`joint_assessment_costs_more_2026`). Repaying debt from savings can also raise box 3 tax
  (`repaying_debt_example_2026`).
- **One euro of policy value can cost €192.** A death-cover policy insuring more than €8,904 counts
  in full once it is worth more than €8,904. For a single person whose other box 3 wealth is
  €59,357 or more in investments, going from €8,904 to €8,905 costs €192
  (`uitvaartverzekering_klif_2026`).
- **The Wet werkelijk rendement taxes a gain followed by an equal loss**, if the gain is above
  €1,800, because losses only carry forward, and only above €500 (`gain_then_loss_pays_tax`).
  €18,000 in one year costs €5,751; €1,800 a year for ten years costs nothing (`bunching_examples`).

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
| Wet werkelijk rendement (not in force) | Kamerstuk 36 748, 37 053, 37 022 art. LXIA | `Box3/WerkelijkRendement.lean` |
| Assessment for one taxpayer | Art. 2.7, 2.12, 2.14 lid 3 a, 2.18, 3.1, 4.1, 6.2, 8.8 | `Inkomstenbelasting.lean` |
| Toeslagen: the shared rules, zorg, kindgebonden budget, huur, kinderopvang | Awir art. 5, 7, 8, 14; Wet op de zorgtoeslag art. 1-4; Wet op het kindgebonden budget art. 1-3; Wet op de huurtoeslag art. 2, 5, 7, 13, 16, 17, 20, 21; Besluit kinderopvangtoeslag art. 1-4, 6, 8, 8a; each in part | `Toeslagen/` |
| What a household keeps, with toeslagen | The rows above, for one household that stays the same all year | `Toeslagen.lean` |
| Indexation check of the 2026 rates, own home, credits and box 3 figures | Hoofdstuk 10 | `Theorems/Indexatie.lean` |

An employee is a record with two fields. For a business, annuity premiums, personal deductions or old
losses, `Aangifte.metFeiten` works out the taxable profit, the deductions and the loss set-off and
fills them in. It starts from the yearly profit and hours, the premiums, the care costs, alimony and
gifts, and the losses still open. Investment deductions, the revisierente and a few other rules are
separate functions that the caller applies.

Results are in `NlTax/Theorems/`, examples and tables in `NlTax/Tests/`. 2025 is there for
comparison. We found no Staatsblad publication of the adopted 2027 figures by 19 December, so only
the fixed 2027 premium percentages are in (Stcrt. 2026, 42053).

### Three points that are not settled

- **Box 3 percentages for 2026.** Only the 6% for overige bezittingen is final. Since Stcrt. 2026,
  3708 the statute reads the final 2025 figures: 1.37% for bank balances and 2.70% for debts. The
  Belastingdienst uses provisional figures of 1.28% and 2.70% and sets the final ones in early 2027.
  The model has both (`p2026Wettekst`, `p2026Voorlopig`), and the 1 January 2026 text (1.44%, 2.61%).
- **Wet werkelijk rendement box 3.** Adopted by the Eerste Kamer on 15 December 2026, with novelle
  37 053 (financial instruments taxed on realisation) and Belastingplan 2027 art. LXIA (35.5% up to
  €60,000, 38.5% above). We found no Staatsblad number or commencement decree. A royal decree sets
  the start year (the government intends 2029), so the model takes it as a parameter.
- **The kilometre amount for care and gifts in 2026.** The text in force says €0.23. A decree (Stcrt.
  2026, 18302) approves €0.25 back to 1 January 2026, and the Belastingdienst uses that. The
  Belastingplan 2027, adopted on 15 December 2026, puts €0.25 in art. 6.17 and 6.36 from the same
  date, but we found no Staatsblad publication. The model uses €0.23; `p2026Goedgekeurd` has €0.25.

## How it was checked

1. **Sources.** Statute text from repository.officiele-overheidspublicaties.nl, the rest from
   official sites.
2. **Research notes.** One pass wrote them per area. Another recomputed the figures and listed what
   it could not check. Scripts compared the Dutch quotes with the saved sources.
3. **Modules.** Another pass compared each module with its articles. Reviews fixed four errors in
   the law as coded: an alleenstaande ouderenkorting under AOW age, a negative eigenwoningreserve
   raised to nil, the €8,904 policy test run per policy instead of per holder, and a 90% letting test
   too loose for short periods.
4. **Theorems.** One pass proved them. Another checked that each is not vacuous, is about the real
   functions and claims no more than it proves, and recomputed the key numbers.
5. **Coverage.** A final review listed each provision in scope and its status.

The modules for profit, annuities, personal deductions and losses, added last, went through the same
five steps. Their reviews found no wrong amount or formula; they fixed docstrings and tests.

Lean proves the theorems about the model. Whether the model reads the law right rests on review.

## Where official figures and the statute disagree

The tests record each gap, and the cause where one was found.

- The Belastingdienst's "Box 1" page rounds AOW-year rates half up. Regeling Wfsv art. 2.6 rounds
  down, so six of its 2026 rates are 0.01 point too high.
- Fiscale informatie 2026 gives 35.75% as the first-bracket rate past AOW age, not 17.85%. The 2027
  edition has two AOW-year typos.
- Two 2027 examples add up brackets instead of using kolom III, which adds €0.70. In 2026 that
  shortcut overstates by €0.52 or €0.87 (`tax_2026_bracket_sum_minus_rounding`).
- Five 2025 box 3 examples on one page do not follow from the 2025 figures; one uses 2026 figures. A
  Fiscale informatie 2025 example uses 1.44% instead of 1.37%.
- The credit tables exceed the statutory caps at a few incomes and end the algemene heffingskorting
  at €78,426, not €78,423.09.
- Two pages give €4,925 and €4,950 as the 2027 top forfait amount. Art. 10.3 lid 8 gives €4,795
  (in the notes, not tested).
- For a let home the Belastingdienst's test ("10% of meer lager") is stricter than the statute's
  ("ten minste 10% hoger") between 90% and 90.9% of the table value
  (`marktwaardeplafond_strenger_bij_belastingdienst`).
- Fiscale informatie 2026 has an example of a box 2 loss from 2024, turned into a belastingkorting in
  2026. One chapter lets it be used until 2032. Another says 2033, but sets it off against 2024
  first. Art. 4.53 lid 4 gives 2026 to 2033.
- The Belastingdienst's 2027 box 2 example uses €16,178 as the tax on the first €68,843. In art. 2.12
  the adopted 2027 text changes only the rates. Read literally, kolom III stays €16,866 and the tax
  jumps by €687.90 just above €68,843. The model has no 2027 box 2 table, only a test of this
  example.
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
- In the AOW year, the AOW part of the credits follows the days of premium liability (Regeling Wfsv
  art. 2.6a, 2.7), not whole months.
- The toetsniveau of art. 8.9 is read as the full art. 8.10 amount, which can lift a pensioner above
  his own credit (`reading_i_raises_pensioner_above_own_credit`).
- Credits set off against tax and premium stop at nil, so their split does not change the total
  (`split_over_tax_and_premium_irrelevant`).
- A debt that left under art. 3.119e stays out, though in practice it can count again as a new debt.
  The order of the excuses and of the reserve layers is also chosen.
- Peildatumarbitrage (art. 5.24) is capped at what was moved and came back, and borrowed money comes
  off the bank balance, as the explanatory memorandum and the Belastingdienst describe.
- At a 0% rate the formula of art. 3.119c is 0/0, so the model uses its limit, a linear schedule.
- Unused zelfstandigenaftrek is used as soon as there is room. We read art. 3.76 lid 7 as giving no
  choice to wait.
- Sales of business assets with an earlier investment deduction are tested against the €2,900 of the
  year of sale, as the Belastingdienst does. Art. 3.51 can also mean the threshold of the year of
  purchase.
- The belastbaar inkomen of a loss year is negative. Reading it as nil changes only the correction of
  art. 2.10 lid 2, and only with deductions above €78,426 (`open_vraag_negatief_of_nihil`).
- In box 2, partners split one joint sum, as the return form does. Shares and options are tested
  apart for the 5% line. A relative's interest counts under art. 4.10 only if it passes the 5% test
  itself. Losses from 2018 and earlier keep nine years. The explanatory memorandum and the
  Belastingdienst say so, but we found no article that does. A loss past its term stays on the list,
  because art. 4.53 can still turn it into a credit.
- The zorgtoeslag and a single parent's kindgebonden budget start to fall at €29,736, the figure the
  Dienst Toeslagen uses. The formula in the law gives €29,735.42, and we found no rule that rounds
  it. The threshold of partners for the kindgebonden budget is built on the same figure.
- An award is rounded to whole euros before the €24 minimum is tested. Awir art. 14 does not give
  the order. Only this one gives the official incomes at which the zorgtoeslag ends, €40,857 for one
  person and €51,142 for partners.
- For werkelijk rendement the model keeps the nil floor on negative income that the adopted art. 2.13
  dropped, and does not index the €1,800 and €500.

## Out of scope, and why

- **How income arises in box 1.** Wages, pensions, periodic payments, freelance results and the yearly
  profit go into the assessment as amounts. Valuation, depreciation, reserves and private use of a car
  or home are not modelled.
- **Parts of box 2:** emigration, share mergers and the dividend tax credit. What counts as a
  disposal, market values and which debts count are inputs. The whole assessment takes box 2 income
  as one amount. The box 2 rules that are in scope but not modelled are under "Coverage".
- **Non-residents and part-year residence** (apart from box 3 proration), double-tax relief, te
  conserveren inkomen.
- **Questions of fact:** main residence, whether a loan, annuity, care cost or gift qualifies, who is a
  partner, what is a financial instrument, business reasons, valuation. The answer is an input.
- **Old rights that need older records:** home debt and products from before 2013 (hoofdstuk 10bis),
  school costs and losses on venture loans (art. 10a.9, 10a.16).
- **Partners in the assessment.** The modules have partner rules, but `Inkomstenbelasting.lean`
  assesses one taxpayer, without the art. 8.9 payout or the green-investment credit. For a partner
  the caller passes his share of the joint personal deductions.
- **Procedure:** forms, deadlines, burden of proof, the thresholds of art. 9.4.
- **Parts of the toeslagen:** advances and recovery, applications and deadlines, non-residents,
  and two different partners in one year. `Toeslagen.lean` takes a household that stays the same all
  year, with children under 12. The month rules are in the modules under `Toeslagen/`.

## Coverage

The table in [docs/coverage.md](docs/coverage.md) has 636 rows, one per article or group of leden:
326 covered, 11 partial, 35 missing and 264 out of scope (facts, procedure, valuation, how profit
arises, cross-border, old rights). It has a note for each row and a list by priority.

The 46 partial and missing rows are a few definitions each. By subject:

- Own home: a part-year or shared home in the whole assessment (3.112 lid 6), an aflossingsstand the
  partner used (3.119d lid 4), a sale during a payment postponement (3.119e lid 5), prepaid interest
  in the year of death (3.120 lid 4)
- Business: hours in a partnership with relatives (3.6 lid 2), the limit on a limited partner's
  losses (3.9)
- Wages and other work: commuting by public transport (3.87), carried interest held through a company
  (3.95b lid 4-6), rent from lodgers (3.97)
- Annuities: one bought from the successor of the business (3.126 lid 1 a, 10a.29 lid 9), one day of
  interest in the counter-proof (UR AWR 31 lid 1)
- Personal deductions and losses: repaid care costs and revoked gifts (3.139 b-c), box 1 losses after
  a death, from a former bv or of a conscientious objector (3.150 lid 3, 4, 6 and 7)
- Credits: the green-investment credit, always nil in the whole assessment (8.19 lid 1), the 156-day
  co-parenting test (8.14a lid 1 b), the box 2 loss credit, never taken off the box 1 tax (2.11a)
- Box 3: mid-year values of let homes in the tegenbewijs (5.31 lid 4-5)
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

On 19 December 2026 the audit counts 1,222 definitions and fields and 1,012 theorems and lemmas, 419
of them on the walkthrough page. The tests hold 638 facts.

## Build

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
lake exe cache get      # Mathlib from the cache; never build it from source
lake build              # builds everything and runs the audit
scripts/check.sh        # build plus a scan of NlTax/ for sorry, native_decide and axioms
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

None chosen yet.
