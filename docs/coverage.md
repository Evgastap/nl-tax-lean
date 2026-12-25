# Coverage of the nl-tax-lean model against the statute (tax years 2026 and 2027)

Completeness check of 2026-12-19, recounted on 2026-12-24 after the 2027 rules were added. Scope set by the project owner: box 1 (income, rates, national-insurance premiums, own home, losses), the personal deductions, the credits that reduce the tax, box 2, box 3 as it applies in 2026 and 2027 with the tegenbewijsregeling, the Wet werkelijk rendement box 3 (published, not in force), and the zorgtoeslag, kindgebonden budget, huurtoeslag and kinderopvangtoeslag with the Awir rules they share. How wages, pensions and the yearly profit arise is not in scope: they are inputs.

Sources compared:
- the statute text from the BWB open-data repository: Wet IB 2001 as in force on 2026-01-01 and 2026-02-21 (they differ only in art. 5.2), Wfsv, Regeling Wfsv, UB IB 2001 art. 15bis, 15ter, 17a and 17b, UR IB 2001 art. 36 to 40, AWR, UR AWR 1994 art. 31, Wet LB 1964 art. 18a and 38r, Belastingplan 2023 art. LIIa, Besluit belasting- en invorderingsrente art. 1 lid 1, and the Awir, Wet op de zorgtoeslag, Wet op het kindgebonden budget, Wet op de huurtoeslag, Wet kinderopvang and Besluit kinderopvangtoeslag as in force on 2026-01-01;
- two decrees, Stcrt. 2016, 2495 (BLKB2016/66) and Stcrt. 2026, 18302, and the Aanwijzingsregeling milieu-investeringen 2009 art. 3;
- the acts and regulations that change these texts on 1 January 2027, listed under "The rules of 2027";
- the Wet werkelijk rendement box 3 (Stb. 2026, 488) with the changes of Stb. 2026, 489, art. I, and Stb. 2026, 484, art. LXIA;
- what the model holds: the article attributes and docstrings of the modules in `NlTax/Box1/`, `NlTax/Box2/`, `NlTax/Box3/` and `NlTax/Toeslagen/`, and of `NlTax/PersoonsgebondenAftrek.lean`, `NlTax/Heffingskortingen.lean`, `NlTax/Inkomstenbelasting.lean`, `NlTax/Toeslagen.lean` and `NlTax/Theorems/Indexatie.lean`.

Status values:
- **covered**: a definition encodes the provision, or the provision only fixes what an input means and the model takes that input.
- **partial**: some of the arithmetic is there; the note says what is missing.
- **missing**: in scope, arithmetic, not in the model. Effort: small is a few definitions, medium is a new structure or a multi-step state, large is a new module.
- **out of scope**: facts or classification rather than arithmetic, profit determination, procedure, cross-border, transitional rules that need older records, or valuation that the model takes as input.
- **repealed**: vervallen in the 2026 text, listed so the chapter has no gaps.

The review of December 2026 corrected two rules to follow court rulings, art. 8.9 and Regeling Wfsv 2.6a, and fixed a few rows below. Everything below is about what is absent. The counts do not check the arithmetic of the definitions; the reviews of each module did that.

## The rules of 2027

No consolidated text of 2027 was online on 24 December 2026, so the 2027 rules are the 2026 text with the published changes: Stb. 2026, 326, 376 (with the start date of its art. I A in Stb. 2026, 483), 484, 485, 486 (in force through Stb. 2026, 491) and 489, and the older acts with a step in 2027; Stcrt. 2026, 25913, 38817, 39507, 40523, 41699, 42053, 43045, 43531 and 43889; and for the kinderopvangtoeslag Stb. 2026, 184 (in force through Stb. 2026, 253), 308 and 391.

- Every article below with a yearly amount or percentage has its 2027 figures next to those of 2026, in the same module: `p2027`, or `tarief2027`, `premies2027`, `kia2027`, `ruimte2027`, `vrijstellingen2027`, `tabel2027` and, for box 3, `p2027Wettekst` and `p2027Voorlopig`. One exception: `dieetbedrag2026` also holds for 2027. A parameter set with 2026 in its name has a 2027 counterpart, unless the note says otherwise. A theorem with 2026 in its name is about 2026.
- The amounts in the notes are those of 2026, unless 2027 is named.
- The kinderbijslag of 2027 is not in the model. Its amounts were not published on 24 December 2026.
- `Inkomstenbelasting.jaar2027` is the whole assessment for 2027, and `NlTax/Toeslagen.lean` takes `regels2027` as a last argument.

## Summary

Row counts, repealed rows excluded: covered 331, partial 10, missing 36, out of scope 266, together 643. A row is one article, one lid or a small group of leden with the same status, so the counts say how many rows have a status, not how much of the law they hold.

| Part | Covered | Partial | Missing | Out of scope |
|---|---|---|---|---|
| Hoofdstuk 2 | 20 | 0 | 1 | 15 |
| Profit (afdeling 3.2) | 23 | 0 | 1 | 28 |
| Wages and other work (afdeling 3.3 and 3.4) | 6 | 0 | 3 | 14 |
| Periodic payments (afdeling 3.5) | 5 | 0 | 0 | 7 |
| Eigen woning (3.1, afdeling 3.6 and 3.6a) | 39 | 3 | 1 | 21 |
| Lijfrente and other premiums (afdeling 3.7 and 3.8) | 19 | 0 | 1 | 15 |
| Negative personal deduction, timing (afdeling 3.9 to 3.12) | 1 | 0 | 1 | 2 |
| Box 1 losses (afdeling 3.13 to 3.15) | 3 | 0 | 3 | 5 |
| Box 2 (hoofdstuk 4) | 29 | 2 | 21 | 45 |
| Box 3 in 2026 and 2027 (hoofdstuk 5) | 35 | 1 | 0 | 22 |
| Personal deductions (hoofdstuk 6) | 22 | 0 | 0 | 13 |
| Credits (hoofdstuk 8) | 20 | 2 | 0 | 3 |
| Hoofdstuk 10 and 10bis | 8 | 0 | 1 | 6 |
| Hoofdstuk 10a, the cited articles | 10 | 0 | 1 | 7 |
| Wfsv and Regeling Wfsv | 13 | 0 | 0 | 4 |
| Other laws: AWR, UR AWR, UR IB, Wet LB, Belastingplan 2023, Besluit Stcrt. 2026, 18302 | 17 | 1 | 0 | 6 |
| Toeslagen: Awir, Wzt, Wkb, Wht, Wko, Besluit kinderopvangtoeslag, Stb. 2026, 326 | 28 | 1 | 1 | 23 |
| Wet werkelijk rendement box 3 | 33 | 0 | 1 | 30 |

Earlier counts: 131 covered of 278 rows at first, 167 of 282 after the first gaps were filled, and 198 of 380 after box 2 was added. The rest of box 1 income took the table from 380 to 588 rows, the toeslagen to 636, the review of December 2026 to 638, and the partner rule of 2027 to 643. The recount of 638 rows also moved 2.17 lid 5 c from partial to covered, because `PersoonsgebondenAftrek.toegerekendeAftrek` now does the split.

A covered row means the rule is a definition in its own module. It does not mean the whole assessment uses it. `Inkomstenbelasting` takes one taxpayer, with a full-year main home of one owner.
- `Aangifte.metFeiten` works out the ondernemersaftrek, the MKB-winstvrijstelling, the terbeschikkingstellingsvrijstelling, the deduction for lijfrente premiums, the persoonsgebonden aftrek and the box 1 loss set-off. It starts from the profit and hours, the premiums paid and last year's income, the care costs, gifts and alimony, and the losses still open.
- These stay amounts: wages, pensions, periodic payments, negatieve uitgaven, freelance results, the yearly profit after the investment deductions, box 2 income before the persoonsgebonden aftrek, and box 3 wealth after exemptions and valuation.
- The caller applies the box 3 exemptions, art. 5.24 and the partner splits before the assessment, and the payout of art. 8.9 and the revisierente after it.
- `Toeslagen.lean` takes one employee household that stays the same all year, with children under 12. The month rules, medebewoners with income and older children are in the modules only. `Samenwonen.lean` adds a second adult, whose income counts for the huurtoeslag as partner or as medebewoner.

## Wet IB 2001 hoofdstuk 2

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 2.1 | out of scope | | Residence is a fact; the model assumes a resident for the whole year. | |
| 2.2 | out of scope | | Residence fiction for posted officials: facts, cross-border. | |
| 2.3 | covered | `Inkomstenbelasting.gecombineerdeInkomensheffing` | Three bases, each with its own tax. | |
| 2.4 lid 1-3 | covered | | Resident branch only; the non-resident branch (afdeling 7) is out of scope. | |
| 2.5, 2.6 | repealed | | 2.6 ended on 1 January 2025. Until 31 December 2026 a worker who had the expat scheme (30%-regeling) in the last pay period of 2023 could still choose to be taxed as a non-resident in box 2 and box 3 (old 2.6; Stb. 2023, 499, art. XIIA). The model leaves that choice out. | |
| 2.7 lid 1 first sentence | covered | `Inkomstenbelasting.gecombineerdeInkomensheffing` | | |
| 2.7 lid 1 second sentence | covered | `Heffingskortingen.verschuldigdeInkomstenbelasting` | No double-tax relief, so «na toepassing van regelingen» changes nothing. | |
| 2.7 lid 1 third sentence | out of scope | | Non-resident taxpayers. | |
| 2.7 lid 2 | out of scope | | Part-year residents; ministerial rules. | |
| 2.7 lid 3 | covered | `verschuldigdeInkomstenbelasting`, theorem `verschuldigd_som` | Offsets stop at nil (model choice). | |
| 2.8, 2.9 | out of scope | | Te conserveren inkomen, emigration. | |
| 2.10 lid 1 | covered | `Box1.belastingWerkEnWoning`, `tarief2026` | Kolom III as printed. | |
| 2.10 lid 2 | covered | `Box1.tariefsaanpassing`, `belastingBox1` | Signed belastbaar inkomen (model choice). | |
| 2.10 lid 3 a-e | covered | `GrondslagverminderendePosten`, `somGrondslagverminderendePosten`, `Winst.grondslagverminderendePosten` | `metFeiten` works out a to c. A negative d counts as nil (model choice). | |
| 2.10a lid 1-3 | covered | `tarief2026Voor1946`, `tabel` | | |
| 2.11 | repealed | | | |
| 2.11a lid 1-2 | missing | | The box 2 loss credit of 4.53 lowers the box 1 tax, and the premie volksverzekeringen when both are in one assessment. The amount and the last year are there (`Box2.belastingkortingVerlies`, `Box2.laatsteJaarBelastingkorting`), but nothing takes the credit off the tax. | small |
| 2.11a lid 3-6 | out of scope | | Decision on the set-off: procedure. | |
| 2.12 | covered | `Box2.belastingAanmerkelijkBelang`, `Box2.p2026`, `Inkomstenbelasting.belastingAanmerkelijkBelang` | Kolom III as printed. An income of nil or less gives no tax (model choice). Non-residents (afdeling 7.3) are out of scope. | |
| 2.13 | covered | `Box3.belastingBox3` | | |
| 2.14 lid 1-2 | out of scope | `Box2.behoortTotAanmerkelijkBelang` | Which box an item belongs to: classification. For shares the definition says whether they are box 2 (see 4.6 to 4.11). | |
| 2.14 lid 3 a | covered | `Inkomstenbelasting.schuldEigenWoningInBox3`, `Aangifte.metSchuldEigenWoningInBox3` | Home debt that is not eigenwoningschuld moves to the box 3 debts and shares their threshold (€ 3.800). The caller applies it before the assessment. The first group of onderdeel a (debts whose interest a specific rule excludes) stays an input in `vermogen.schulden`. | |
| 2.14 lid 3 b-e, lid 4 | out of scope | | Cross-box arbitrage over 3 to 18 month windows with a business-reasons test; home office facts. | |
| 2.14a, 2.14bis | out of scope | | Separated private assets, transparent entities: facts. | |
| 2.15 lid 1-4 | out of scope | | Minor children: attributed values are inputs. | |
| 2.16 | out of scope | | Civil recourse against the child. | |
| 2.17 lid 1 | covered | | Each person's own items are inputs. | |
| 2.17 lid 2 first sentence | covered | `Box3.toegerekendeGrondslag`, `EigenWoning.toegerekendAanPartner` | | |
| 2.17 lid 2 second to fourth sentence | covered | `Box3.aandeelKortingGroeneBeleggingen`, `Box3.toegerekendeGroeneVrijstelling` | Equal verzamelinkomen and equal age: the law is silent, the Bool input decides. Not wired into `Inkomstenbelasting` (see 8.19 lid 1). | |
| 2.17 lid 3 | covered | `Box3.aandeelZonderKeuze` | | |
| 2.17 lid 4 | out of scope | | Changing the split until the assessment is final: procedure. | |
| 2.17 lid 5 a | covered | `toegerekendAanPartner`, `hillenVerhouding` | | |
| 2.17 lid 5 b | covered | `Box2.gezamenlijkInkomen`, `Box2.toegerekendInkomen`, `Box2.aandeelZonderKeuze` | Partners split one joint sum, as the return form does (model choice). Not wired into `Inkomstenbelasting`: it has no partner and takes each person's share as input. | |
| 2.17 lid 5 c | covered | `PersoonsgebondenAftrek.toegerekendeAftrek` | Not wired into `Inkomstenbelasting`: it has no partner, so the caller works out the joint aftrek from both incomes and passes each person's share. | |
| 2.17 lid 6 | out of scope | | Negative aftrek of an earlier partner: history. | |
| 2.17 lid 7-8 | out of scope | `Box3.Situatie` | The election and part-year partners are facts; `metPartner` covers «geacht wordt te hebben gehad». | |
| 2.17 lid 9 | out of scope | | Procedure. | |
| 2.18 | covered | `Inkomstenbelasting.verzamelinkomen` | Te conserveren inkomen set to nil. | |

## Wet IB 2001 afdeling 3.2 (winst)

Model names without a module are in `NlTax/Box1/Winst.lean`. `Aangifte.metFeiten` takes the winst of the year as one input and works out the rest: ondernemersaftrek, MKB-winstvrijstelling, belastbare winst. "Not in `metFeiten`" means that the caller applies the rule first and puts the result in `Ondernemer.winst`. "Profit determination" means how the winst of the year arises, which the model does not work out.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.2 | covered | `belastbareWinst`, `Aangifte.metOnderneming` | Theorem `belastbareWinst_is_873_promille`. | |
| 3.3 lid 1 | covered | `Ondernemer.winstMedegerechtigde`, `belastbareWinst` | One input for the medegerechtigde and the lender. It gets no ondernemersaftrek and no MKB-winstvrijstelling. | |
| 3.3 lid 2-6 | out of scope | | Which rights and loans count, and how their benefits are worked out: facts, profit determination. | |
| 3.4, 3.5 | out of scope | | Who is an ondernemer: a fact. | |
| 3.6 lid 1, 5 | covered | `urencriterium`, `haaltUren`, `Ondernemer.uren` | More than half is strict. The hours missed during pregnancy leave are part of the hours input. | |
| 3.6 lid 2 | covered | `Ondernemer.uitgeslotenUren`, `haaltUren` | Excluded hours do not count towards the 1225 hours but do count in the more-than-half test. Which hours are excluded is an input. | |
| 3.6 lid 3, 4 | out of scope | | Who is a relative, and which partnerships count: facts behind the hours input. | |
| 3.7 | repealed | | | |
| 3.8 | covered | `Ondernemer.winst` | Fixes what the input holds. | |
| 3.9 | missing | | Caps the total loss of a medegerechtigde at his capital in the business. The excess moves to the next year. The caller applies it. | small |
| 3.10 | out of scope | | Start-up costs of earlier years: profit determination. Delegation. | |
| 3.11, 3.12 | out of scope | | Exempt profit from forestry and farm land: profit determination. | |
| 3.12a | repealed | | | |
| 3.13 | out of scope | | Exempt profit: profit determination. For remitted debts (lid 1 a) the caller also needs the box 1 loss and the old losses. | |
| 3.14-3.18 | out of scope | | Limits on costs and pension premiums, such as the € 5.700 of 3.15: profit determination. | |
| 3.19, 3.20, 3.20a | out of scope | | Private use of a business home, car or bicycle: profit determination. | |
| 3.21 | out of scope | | Bonus shares of a beleggingsinstelling count as profit: profit determination. | |
| 3.22-3.24 | out of scope | | Tonnage tax, a fixed profit per ship: profit determination. | |
| 3.25-3.28 | out of scope | | Goed koopmansgebruik and the year in which costs count: profit determination. | |
| 3.29, 3.29a, 3.29b, 3.29c | out of scope | | Valuation of pension obligations, fund holdings, work in progress and assets. | |
| 3.29d | repealed | | | |
| 3.30, 3.30a, 3.31 | out of scope | | Depreciation: profit determination. | |
| 3.32, 3.33 | repealed | | | |
| 3.34, 3.34a, 3.35-3.39 | out of scope | | Free depreciation and its conditions: profit determination, procedure. | |
| 3.40 | covered | `kleinschaligheidsinvesteringsaftrek`, `energieInvesteringsaftrek`, `milieuInvesteringsaftrek` | `Ondernemer.winst` is the profit after these three. Not in `metFeiten`. | |
| 3.41 | covered | `KiaTabel`, `kia2026`, `kiaVolgensTabel`, `kleinschaligheidsinvesteringsaftrek` | Once per business. The choice in the return is the caller's. Theorems `kia_hoogstens_20072` and `kia_springt_bij_2900`. Not in `metFeiten`. | |
| 3.42 lid 1, 2, 5-8 | out of scope | | Which investments count, the declaration and the notification: facts, procedure. Delegation. | |
| 3.42 lid 3, 4 | covered | `energieInvesteringInAanmerking`, `energieInvesteringsaftrek` | Both maxima: per business and, since 2026, per person. Not in `metFeiten`. | |
| 3.42a lid 1, 2, 4, 5, 7-9 | out of scope | | Which investments count, the declaration and the notification: facts, procedure. Delegation. | |
| 3.42a lid 3, 6 | covered | `milieuInvesteringsaftrek` | Lid 6 fixes what the input holds: an investment with EIA stays out of it. Not in `metFeiten`. | |
| Aanwijzingsregeling milieu-investeringen 2009 art. 3 | covered | `milieuInvesteringInAanmerking`, `Parameters.miaMaximum` | The lower maximum in the list is an input. Not in `metFeiten`. | |
| 3.42b | repealed | | | |
| 3.43 | out of scope | | What counts as investing, and when: facts. Delegation. | |
| 3.44 | covered | `investeringsaftrekDitJaar` | One asset at a time. The caller splits the KIA over the assets. Not in `metFeiten`. | |
| 3.45 lid 1, 2 a, 3, 4 a, 5 | out of scope | | Excluded kinds of assets, such as land, homes and most cars: classification. | |
| 3.45 lid 2 b, 4 b | covered | `investeringsbedrag` | An asset of exactly € 450 or € 2.500 counts. Not in `metFeiten`. | |
| 3.46 | out of scope | | Contracts with relatives or the own company do not count: facts. | |
| 3.47 lid 1, 2, 4, 5 | covered | `Desinvestering`, `Desinvestering.bijtelling`, `desinvesteringsbijtelling`, `kiaPercentage` | The threshold covers only goods with an earlier deduction (model choice). Theorem `bijtelling_hoogstens_de_aftrek`. Not in `metFeiten`. | |
| 3.47 lid 3, 6, 7 | out of scope | | What else counts as a sale or as an undone investment: facts. Delegation. | |
| 3.47a, 3.48, 3.49, 3.50 | repealed | | | |
| 3.51 | covered | `kia2022`, `kia2023`, `kia2024`, `kia2025`, `Desinvestering.percentage` | Older EIA and MIA percentages are the caller's input. The threshold of 3.47 is the one of the year of sale (model choice). | |
| 3.52 | out of scope | | A ministerial regulation may change the percentages: delegation. They are parameters in the model. | |
| 3.52a | repealed | | | |
| 3.53, 3.54, 3.54a, 3.54aa | out of scope | | Reserves: profit determination. | |
| 3.55-3.57 | out of scope | | Share mergers, splits and legal mergers: classification and book values. | |
| 3.58-3.65 | out of scope | | Ending a business, moving it abroad or passing it on: facts, valuation. The outcome is in `Ondernemer.winst` and `Ondernemer.stakingswinst`. | |
| 3.66 | out of scope | | Timing: the winst is taken as already assigned to the year. | |
| 3.67-3.73 | repealed | | Old reserves still follow 3.70 through 10a.29: `verplichteAfnemingOudedagsreserve`. | |
| 3.74 | covered | `ondernemersaftrek` | | |
| 3.75 | covered | `Ondernemer` | Fixes what the inputs hold: all businesses together. | |
| 3.76 lid 1-5, 7, 10 | covered | `volledigeZelfstandigenaftrek`, `zelfstandigenaftrekVanHetJaar`, `nietGerealiseerd`, `verhogingUitTegoed`, `tegoedNaJaar`, `zelfstandigenaftrek` | Set-off cannot skip a year (model choice). The caller carries `tegoedNaJaar` to the next year. Theorem `gebruikt_of_bewaard`. | |
| 3.76 lid 6, 8, 9 | out of scope | | Decisions on the unused amount and its set-off: procedure. | |
| Besluit BLKB2016/66, onderdeel 2 and 4 | covered | `verrekeningBijOverlijden` | Policy, not statute: set-off at death, in place of `verhogingUitTegoed`. Only unused amounts of the last nine years count (art. 3.76 lid 7). `metFeiten` does not apply it. | |
| 3.77 lid 1-3 | covered | `soAftrek` | The own hours and the years with an S&O-verklaring are inputs. | |
| 3.77 lid 4 | out of scope | | A ministerial regulation may change the amount: delegation. | |
| 3.78 | covered | `meewerkaftrek`, `meewerkpercentage`, `meewerkwinst` | A negative profit gives nil (model choice). `metFeiten` takes the profit of lid 3 as an input, which `meewerkwinst` works out. | |
| 3.78a | covered | `startersaftrekArbeidsongeschiktheid`, `maximumArbeidsongeschikt`, `verlaagdUrencriterium` | Which benefit counts (lid 2) is one Bool input. Theorem `arbeidsongeschiktheid_sluit_andere_aftrek_uit`. | |
| 3.79 lid 1, 2, 4 | covered | `stakingsaftrek` | Theorem `stakingsaftrek_levenslang_maximum`. | |
| 3.79 lid 3 | out of scope | | Three years of own ownership after a tax-free takeover: a fact. The caller leaves that profit out of `Ondernemer.stakingswinst`. | |
| 3.79a | covered | `mkbWinstvrijstelling`, `winstNaOndernemersaftrek` | No floor: with a loss it is negative. | |

## Wet IB 2001 afdeling 3.3 (loon)

The model has no module for wages. The taxable wage goes into `Aangifte.overigInkomenWerkEnWoning`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.80 | covered | `Aangifte.overigInkomenWerkEnWoning` | Fixes what the input holds: the wage after the reisaftrek. The amount of that deduction is in 3.87. | |
| 3.81, 3.82 | out of scope | | What counts as wage: classification under the wage tax. | |
| 3.83 | out of scope | | Pension rights taxed on emigration or after a transfer: cross-border, valuation. | |
| 3.84 | out of scope | | Benefits the employer pays the tax on are not wage: classification. | |
| 3.85, 3.86 | repealed | | | |
| 3.87 | missing | | Deduction for commuting by public transport: a table by distance and days, at most € 2.649 (2027: € 2.691), minus the allowance received. | small |
| 3.88, 3.89 | repealed | | | |

## Wet IB 2001 afdeling 3.4 (resultaat uit overige werkzaamheden)

`Aangifte.metFeiten` takes the result of making assets available as one input. The result of other work, such as freelance work, goes into `Aangifte.overigInkomenWerkEnWoning`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.90 | covered | `belastbaarResultaat`, `Aangifte.metTerbeschikkingstelling` | `metFeiten` fills in nil for the result of other work. | |
| 3.91 lid 1 | covered | `Feiten.terbeschikkingstelling`, `belastbaarResultaat` | Fixes what the input holds: the result of a and b. The result of c gets no exemption and belongs with the other work. | |
| 3.91 lid 2, 3 | out of scope | | Who is related, and what equals making available: facts. Delegation. | |
| 3.92 lid 1 | covered | `Feiten.terbeschikkingstelling` | Fixes what the input holds, together with 3.91 lid 1 a and b. | |
| 3.92 lid 2-4 | out of scope | | What equals making available, and to whom: facts. The caller splits an asset of both spouses in halves (lid 4). | |
| 3.92a | out of scope | | Having an opwaarderingsreserve counts as a werkzaamheid: goes with 3.98a. | |
| 3.92b | out of scope | | Which shares, claims and rights are a lucratief belang: classification. | |
| 3.93 | out of scope | | Former relatives, a workspace at home, work of the same kind: facts. | |
| 3.94 | covered | `belastbaarResultaat` | Fixes what the two inputs hold. | |
| 3.95, 3.95a | out of scope | | Which profit rules also hold for a result, and the costs of a workspace: profit determination. | |
| 3.95b lid 1-3 | out of scope | | Book value and timing for a lucratief belang: valuation. | |
| 3.95b lid 4-6 | missing | | On indirect holdings a negative result does not count. A positive one may stay out of box 1 when box 2 taxes at least 95% of it in the same year. | small |
| 3.96 | out of scope | | Exempt results, such as gambling and volunteer work: profit determination. | |
| 3.97 | missing | | Rent from lodgers up to € 6.633 (2027: € 6.927) a year may count as income from the owned or rented home instead of a result. Above that there is no choice. | small |
| 3.98 | out of scope | | Book values pass on when the bv ends and its owner continues the business: profit determination. | |
| 3.98a, 3.98b | out of scope | | Reserve and add-back for a written-down loan to the own company: profit determination, valuation. | |
| 3.98c, 3.98d, 3.99 | out of scope | | Book values pass on at marriage, divorce or a change into a business: profit determination. | |
| 3.99a | repealed | | | |
| 3.99b | covered | `terbeschikkingstellingsvrijstelling`, `Parameters.tbsPercentage` | No floor: with a loss it is negative. | |

## Wet IB 2001 afdeling 3.5 and 3.5a (periodieke uitkeringen)

Model names without a module are in `NlTax/Box1/Inkomensvoorzieningen.lean`. `metFeiten` is `Inkomstenbelasting.Aangifte.metFeiten`, which works out the box 1 amounts of one taxpayer. "Not in `metFeiten`" means that the caller applies the rule first and passes the result. No rule of this afdeling is in `metFeiten`: taxed periodic payments go into the input `Aangifte.overigInkomenWerkEnWoning`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.100 lid 1 | covered | `belastbarePeriodiekeUitkeringen` | Payments minus costs. Which payments are taxed is the caller's. Not in `metFeiten`. | |
| 3.100 lid 2-4 | out of scope | | Foreign child benefit, nettolijfrente, lijfrente that no longer qualifies: classification. | |
| 3.101 lid 1 | out of scope | | Which payments count: classification. | |
| 3.101 lid 2 | covered | `PersoonsgebondenAftrek.huisvestingExpartner` | Housing is valued at a share of the eigenwoningforfait. Written for the payer (6.3 lid 2), who counts the same amount. Not in `metFeiten`. | |
| 3.102-3.105 | out of scope | | Extensions and exemptions by kind of payment: classification. | |
| 3.106 lid 1 | out of scope | | The value above the negatieve uitgaven. It matters at emigration: cross-border. The module does not tax the saldo again after a surrender. | |
| 3.106 lid 2-3 | out of scope | | Foreign provisions: cross-border. | |
| 3.107 | out of scope | | Payments on a right already taxed under 3.106. Goes with it. | |
| 3.107a lid 1 | covered | `belasteTermijn`, `saldoNaTermijn`, `belasteTermijnen` | Payments are untaxed until the saldo is used up. Theorem `totaal_belaste_termijnen`. Not in `metFeiten`. | |
| 3.107a lid 2 | covered | `maximumNietAfgetrokken`, `nietAfgetrokkenInAanmerking`, `saldoNietAfgetrokken` | Premiums from before 2001 follow older law (Invoeringswet Wet IB 2001, hoofdstuk 2, art. I, onderdeel O), which is not modelled; they count in full, as the Belastingdienst says (model choice). Not in `metFeiten`. | |
| 3.108 | covered | `belastbarePeriodiekeUitkeringen` | The usual amount of costs is an input. Not in `metFeiten`. | |
| 3.109 | out of scope | | Which costs do not count, such as interest: classification. The caller leaves them out. | |
| 3.109a | repealed | | Never entered into force. | |

## Wet IB 2001 art. 3.1 and afdeling 3.6 and 3.6a (eigen woning)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.1 lid 1 | covered | `Inkomstenbelasting.belastbaarInkomenWerkEnWoning` | `metVerliezen` works out the carried losses from a loss position. | |
| 3.1 lid 2 a, c, i | covered | `Aangifte.metOnderneming`, `Aangifte.metTerbeschikkingstelling`, `Aangifte.metPremies` | `metFeiten` works them out; freelance results stay an input. | |
| 3.1 lid 2 b, d, f, g | covered | `Aangifte.overigInkomenWerkEnWoning` | One input: wages, periodic payments and negative amounts, each after its own rules. | |
| 3.1 lid 2 e, h | covered | `EigenWoning.saldoEigenWoning`, `Inkomstenbelasting.saldoEigenWoning` | | |
| 3.1 lid 2 j | covered | `Inkomstenbelasting.persoonsgebondenAftrekBox1` | | |
| 3.110 | covered | `belastbareInkomsten`, `belastbareInkomstenEigenWoning` | | |
| 3.111 lid 1-6 | covered | `Woningsoort` | Which lid applies is a fact; each case maps to its 3.112 rule. | |
| 3.111 lid 7-12 | out of scope | | Who counts as a third party, one main home per couple, business use, and, from 1 January 2027, when a home with a clause that shares its change in value still counts as an eigen woning (lid 12: Stb. 2026, 376, art. I A; Stb. 2026, 483, art. VIII): facts. | |
| 3.112 lid 1 | covered | `eigenwoningforfait` | | |
| 3.112 lid 2-3 | out of scope | | WOZ value is an input. | |
| 3.112 lid 4 | covered | `voordelenArt3112` | | |
| 3.112 lid 5 | covered | `forfaitUitzending` | | |
| 3.112 lid 6 | partial | `voordelenDeelVanJaar` | Days / 365 is a model choice; the BRP dates are inputs. `Inkomstenbelasting` still takes only a full-year main home with one owner, so the part-year, co-owner and `Woningsoort` variants are not reachable from the assessment. | small |
| 3.113 | covered | `tijdelijkeVerhuur` | Letting benefit is an input. | |
| 3.114 lid 1 | covered | `kamerverhuurvrijstelling` | Amount test only. | |
| 3.114 lid 2 | out of scope | | BRP registration: fact. | |
| 3.115 | covered | `voordelenMedeEigenaar` | | |
| 3.116, 3.116a, 3.117, 3.118, 3.118a, 3.119, 3.122 | repealed | | | |
| 3.119a lid 1 | out of scope | `maximaleLooptijd` | The four conditions are facts; the 360 months are encoded. | |
| 3.119a lid 2 a-b | covered | `schuldInVerbandMetEigenWoning` | | |
| 3.119a lid 2 c | covered | `schuldVoorKostenVanDeSchulden` | Closing commission counts up to the 3.120 lid 5 maximum, other financing costs in full. | |
| 3.119a lid 3 | covered | `schuldInVerbandMetEigenWoning` | One reserve figure; how the reduction splits over a and b is a model choice. | |
| 3.119a lid 4 | covered | `eigenwoningschuldNaPartnerreserve` | | |
| 3.119a lid 5 | out of scope | | Contractor debt before delivery: timing fact. | |
| 3.119a lid 6 a-d | out of scope | | Lender and purpose: facts. | |
| 3.119a lid 6 e | covered | `maximaleLooptijd` | Expiry itself left to the caller. | |
| 3.119a lid 7 | out of scope | | Elapsed term of debts from before 2013: transitional with debt history. | |
| 3.119a lid 8 | out of scope | | Inherited usufruct: facts. | |
| 3.119a lid 9 | covered | | Boeterente is part of the interest input. | |
| 3.119a lid 10 | covered | `kanSamenTotEigenwoningschuldBehoren`, `eigenwoningschuldMetGezamenlijkeSchuld` | The pooled computation is a model reading. How two partners share the unused room is left open; theorem `gezamenlijkeSchuld_binnen_ruimte`. | |
| 3.119aa lid 1 | covered | `vervreemdingssaldo`, `eigenwoningreserveNaVervreemding` | | |
| 3.119aa lid 2 a | covered | `eigenwoningreserveNaVerwerving` | | |
| 3.119aa lid 2 b, c | covered | `eigenwoningreserveNaPartnerverlaging`, `eigenwoningreserveNaEindePartnerverlaging`, `eigenwoningreserveNaVerbetering` | Share the floor at nil in `eigenwoningreserveNeemtAf`; a negative reserve is not raised. | |
| 3.119aa lid 3 | covered | `Reservelaag`, `reservelagenNaVerval`, `reservelagenNeemtAf` | Dated layers. Oldest layer first, and a negative layer lapsing too, are model choices. Theorem `reserve_verval_klif`. | |
| 3.119aa lid 4 | out of scope | | What counts as acquisition or disposal: facts. | |
| 3.119aa lid 5, 6 | covered | `eigenwoningreserveGerechtigde`, `eigenwoningreserveNaBoedelmenging` | | |
| 3.119aa lid 7, 8 | out of scope | | Usufruct part; delegation. | |
| 3.119b | out of scope | | Decision on the reserve: procedure. | |
| 3.119c lid 1 | covered | `maximaleEigenwoningschuld`, `voldoetAanAflossingseis`, `verstrekenGeheleKalendermaanden`, `maandelijkseRentevoet` | i = 0 case and the monthly rate are model choices. | |
| 3.119c lid 2, 3, 6 | covered | `aflossingsschemaNaRentewijziging`, `schulddeelOpToetsmoment`, `nieuweEigenwoningschuld` | One new debt at one rate per call. Theorem `maximaleEigenwoningschuld_samenstelling`: chaining at the same rate gives back the original curve. | |
| 3.119c lid 4 | out of scope | | Debts from before 2013. | |
| 3.119c lid 5 | covered | `kortsteLooptijdEerst`, `nieuweEigenwoningschuld` | | |
| 3.119c lid 7 | covered | | The test moment fixes x; an input. | |
| 3.119c lid 8-11 | out of scope | | Definitions, schedule passing on marriage or inheritance, delegation. The rule made under lid 11 is UR IB 2001 art. 17aa (row below, under UR IB 2001). | |
| 3.119d lid 1-3 | covered | `Aflossingsstand`, `schulddeelOpToetsmoment`, `nieuweEigenwoningschuld` | Amount and remaining months kept after a sale, reused later, rest kept. The order of the parts is a model choice (shortest term first). | |
| 3.119d lid 4 | missing | | A home debt taken on jointly with the partner: an aflossingsstand also counts as used as far as the partner used it for his share of that debt. Arithmetic on two persons; the module names it as left out. | small |
| 3.119d lid 5 | out of scope | | Decision on the aflossingsstand: procedure. | |
| 3.119e lid 1-4 | covered | `aflossingstoetsEindeJaar`, `behoortTotEigenwoningschuldPerJaar`, `aflossingsschemaNaBetalingsproblemen`, `aftrekbareRentePerJaar` | The excuses of lid 2 and 3 are Bool inputs. The order of the excuses, and a debt that left staying out for good, are model choices. A debt back on its curve during postponed payment is on schedule again without a new schedule (model choice, following Kamerstuk 33 405 nr. 3). Theorem `een_euro_boven_curve_klif`. | |
| 3.119e lid 5 | partial | `eigenwoningschuldTotDeCurve` | The cut of the first sentence is there. The second sentence is not: no cut when lid 3 (payment postponement) applies and the home is sold before the fourth year is over. `schulddeelOpToetsmoment` always cuts. | small |
| 3.119e lid 6 | out of scope | | Delegation. The rule made under it is UR IB 2001 art. 17aa (row below, under UR IB 2001). | |
| 3.119f | out of scope | | Two homes at once: a sequence of re-determinations over the debt history. | |
| 3.119g | out of scope | | Information duty. | |
| 3.120 lid 1 a | covered | cost input; `renteEigenwoningschuld`, `renteNaSaldering` | Both helpers are marked model choices. | |
| 3.120 lid 1 b, c | covered | | Loan costs and ground rent are part of the cost input. | |
| 3.120 lid 2 | out of scope | | Limited repayment obligation: facts. | |
| 3.120 lid 3 a | covered | `vooruitbetaaldeRenteInJaar` | | |
| 3.120 lid 3 b | out of scope | | End of residence. | |
| 3.120 lid 4 | partial | `vooruitbetaaldeRentePerLaterJaar` | The equal parts of the first sentence are there. The second sentence is not: in the year of death the whole remainder counts. | small |
| 3.120 lid 5 | covered | `afsluitprovisieNietVooruitbetaald` | | |
| 3.120a | out of scope | | Restschuld from sales in 2012-2017: transitional with debt history. Its interest enters through the cost input. | |
| 3.121 | covered | `aftrekbareKostenMedeEigenaar` | Interest by share of the acquisition debts, periodic payments as borne. Not reachable from `Inkomstenbelasting` (see 3.112 lid 6). | |
| 3.123 | out of scope | | Written proof of improvement: fact. | |
| 3.123a lid 1-2 | covered | `aftrekGeenOfGeringeEigenwoningschuld` | 3.113 increase left out of the difference (model choice on an open point). | |
| 3.123a lid 3 | covered | `aftrekGeenOfGeringeEigenwoningschuldPartner`, `hillenVerhouding` | | |
| 3.123a lid 4 | covered | `Kostenpost`, `kostenToegerekendAanJaar`, `toegerekendeKosten` | `saldoEigenWoning`, and so the assessment, still assumes costs paid equal costs allocated; its docstring says how to combine the parts otherwise. | |

## Wet IB 2001 afdeling 3.7 (uitgaven voor inkomensvoorzieningen)

Model names without a module are in `NlTax/Box1/Inkomensvoorzieningen.lean`. `metFeiten` applies the jaarruimte, the reserveringsruimte and the total deduction (`Inkomstenbelasting.Premiegegevens.aftrek`).

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.124 lid 1 | covered | `Premies`, `aftrekbareLijfrentepremie`, `uitgavenVoorInkomensvoorzieningen`, `Inkomstenbelasting.Premiegegevens.aftrek` | Onderdeel b to d have no maximum. In `metFeiten`. | |
| 3.124 lid 2 | out of scope | | A lijfrente account counts as a lijfrente: classification. | |
| 3.125 | out of scope | | Terms of a qualifying lijfrente: facts. The € 27.192 (2027: € 27.615) a year for a tijdelijke oudedagslijfrente is one of them and is not tested. | |
| 3.126 lid 1 except a 2°, lid 2-3 | out of scope | | Which insurers qualify: facts. Delegation. | |
| 3.126 lid 1 a 2° | missing | | Lijfrente bought from the successor of the business: the premium counts up to the profit made on the transfer (see 10a.29 lid 9). | small |
| 3.126a lid 1-4, 6-10 | out of scope | | Terms of a blocked account, such as the minimum payout period: facts. Delegation. | |
| 3.126a lid 5 | covered | `Afkoop.isKlein`, `Afkoop.waardeBijAanbieder`, `Parameters.grensKleineAfkoop` | Accounts at one provider count as one. The limit is the one of 3.133 lid 2 d. Not in `metFeiten`. | |
| 3.127 lid 1 | covered | `jaarruimte`, `ruimte2026` | The age condition is a Bool input. In `metFeiten`. | |
| 3.127 lid 2 | covered | `reserveringsruimte`, `binnenTienJaar`, `gebruikOudsteEerst`, `onbenutteJaarruimte`, `onbenutVolgendJaar` | No age limit (model choice). `metFeiten` applies the maximum, not the carry-over to next year. | |
| 3.127 lid 3 | covered | `Inkomsten`, `premiegrondslag` | Not below nil (model choice). In `metFeiten`. | |
| 3.127 lid 4 | covered | `Pensioenregeling`, `verminderingRegeling`, `verminderingPensioenopbouw`, `Ruimteparameters.nettofactor` | The premiums are inputs. In `metFeiten`. | |
| 3.127 lid 5 | covered | `inkomenNaStakingskeuze` | The stakingswinst comes off before the maximum (model choice). Stb. 2026, 376 drops «en tweede» from the second sentence, back to 2023, which changes no amount. Not in `metFeiten`: the caller passes the figures of the chosen year. | |
| 3.127 lid 6 | out of scope | | Delegation. Duty of the insurer to state the premiums (UB IB 2001 art. 15). | |
| 3.128, 3.131a, 3.131b | repealed | | 3.131a and 3.131b never entered into force. | |
| 3.129 lid 1 | covered | `ruimteStakingslijfrente` | Earlier provisions come off the maximum, not off the profit. `metFeiten` takes the result as input (`Premiegegevens.ruimteStaking`). | |
| 3.129 lid 2, 5 | covered | `Staking`, `maximumStakingslijfrente` | Ages in months. Disability under lid 5 is a Bool input. Not in `metFeiten`. | |
| 3.129 lid 3 | covered | `Voorzieningen`, `Voorzieningen.totaal` | Not in `metFeiten`. | |
| 3.129 lid 4 | out of scope | | Which medegerechtigde counts as ondernemer: classification. | |
| 3.130 lid 1-2 | covered | `aftrekjaar` | Payment within six months can count for the year before, only for premiums under 3.127 lid 5, 3.129 and 10a.29 lid 12. Not in `metFeiten`: the caller passes the premiums of the year. | |
| 3.130 lid 3 | out of scope | | Choice in the year of emigration: cross-border. | |
| 3.131 | out of scope | | Choice to deduct premiums paid after a death in the return of the deceased. The maximum of lid 3 is the one of 3.129. | |

## Wet IB 2001 afdeling 3.8 (negatieve uitgaven voor inkomensvoorzieningen)

Model names without a module are in `NlTax/Box1/Inkomensvoorzieningen.lean`. No rule of this afdeling is in `metFeiten`: the negatieve uitgaven go into the input `Aangifte.overigInkomenWerkEnWoning`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.132 | covered | `Inkomstenbelasting.Aangifte.overigInkomenWerkEnWoning` | A refund of premiums goes into this input as it is. No definition of its own. | |
| 3.133 lid 1, lid 2 a-c, e-g, i | covered | `negatieveUitgavenGeenAfkoop` | Whether one of these events happened is the caller's. | |
| 3.133 lid 2 d | covered | `Afkoop`, `Afkoop.isKlein`, `Afkoop.termijn`, `Afkoop.negatieveUitgaven` | A surrender of at most € 5.513 (2027: € 5.599) is an ordinary payment, if no payment has been made yet. Theorem `kleine_afkoop_klif`. | |
| 3.133 lid 2 h, j | out of scope | | Transfer to a foreign insurer: cross-border, te conserveren inkomen (2.8 lid 2). | |
| 3.133 lid 2 k | covered | `negatieveUitgavenBijPensioenverbetering` | Without the return on the excess (model choice). | |
| 3.133 lid 3 | covered | `Afkoop.negatieveUitgaven` | Payments that start too late count as a surrender. Whether the deadline passed is the caller's. | |
| 3.133 lid 4-8, 13 | out of scope | | Reinsurance, accounts, lijfrente that no longer qualifies: classification. Delegation, deferral of payment. | |
| 3.133 lid 9 | covered | `grensAfkoopArbeidsongeschikt`, `termijnArbeidsongeschikt`, `negatieveUitgavenArbeidsongeschikt` | The disability and the age (a, b) are the caller's. Income below the franchise counts as it is (model choice). | |
| 3.134 | out of scope | | Conversion, divorce, decisions of the minister: facts and procedure. | |
| 3.135 | out of scope | | The same rule for a beroepspensioen: facts. The module leaves it out. | |
| 3.136 | out of scope | | Emigration: cross-border. | |
| 3.137 lid 1 | covered | `Afkoop.negatieveUitgaven`, `negatieveUitgavenGeenAfkoop` | The market value is an input. At least the premiums paid, except at a surrender. | |
| 3.137 lid 2 | covered | `Afkoop.saldo`, `Afkoop.negatieveUitgaven` | Not below nil (model choice). Theorem `afkoop_belast_bedrag`. | |
| 3.137 lid 3 | out of scope | | Return over a period outside the Netherlands: cross-border. | |
| 3.138 | out of scope | | Lowering the conserverende aanslag: cross-border, procedure. | |

## Wet IB 2001 afdeling 3.9 to 3.12 (negatieve persoonsgebonden aftrek, waardering, tijdstip)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.139 a | covered | `Inkomstenbelasting.Aangifte.overigInkomenWerkEnWoning` | Repaid maintenance goes into this input as it is. No definition of its own. | |
| 3.139 b-c | missing | | Repaid care costs count up to the amount deducted. A revoked gift counts with its cultural increase, as far as deducted. | small |
| 3.140-3.143, 3.145 | repealed | | | |
| 3.144 | out of scope | | Income in kind: valuation. | |
| 3.146, 3.147 | out of scope | | Timing: income and costs are taken as already assigned to the year. | |

## Wet IB 2001 afdeling 3.13 to 3.15 (verliezen)

Model names without a module are in `NlTax/Box1/Verliezen.lean`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.148 lid 1 | covered | `verliesUitWerkEnWoning` | In `metFeiten`. | |
| 3.148 lid 2 | covered | `ondernemingsverlies` | A separate figure. Nothing reads it, because it only matters for 3.150 lid 3, 4 and 7. Not in `metFeiten`. | |
| 3.149 | out of scope | | Te conserveren inkomen. | |
| 3.150 lid 1, 5 | covered | `binnenTermijn`, `verrekendPerJaar`, `restantPerJaar`, `verrekenJaar`, `Inkomstenbelasting.Aangifte.metVerliezen` | In `metFeiten`. It gives the amount carried back (`Jaarverrekening.achterwaarts`) but does not recompute the assessments of earlier years. | |
| 3.150 lid 2 | out of scope | | Non-residents. | |
| 3.150 lid 3-4 | missing | | Eight years back for a conscientious objector's ondernemingsverlies from uninsured damage. The model has one term for every loss. | small |
| 3.150 lid 6 | missing | | When a taxpayer with a partner dies, the unused loss that came from the partner split becomes the partner's loss. | small |
| 3.150 lid 7 | missing | | The loss taken over from a former bv goes only against the profit of that business. | small |
| 3.151 | out of scope | | Decision on the loss: procedure. | |
| 3.152 | out of scope | `Jaarverrekening.achterwaarts` | Decision that lowers the earlier assessments: procedure. The field holds the amount per year. | |
| 3.153 | out of scope | | Decision on the set-off in a later year: procedure. | |
| 3.154-3.157 | repealed | | Middeling ended on 1 January 2023. | |

## Wet IB 2001 hoofdstuk 4 (box 2)

Model names without a module are in `NlTax/Box2/AanmerkelijkBelang.lean`. The whole assessment takes the box 2 income before the persoonsgebonden aftrek as one input and goes on from there: aftrek, loss set-off, tax. "Not wired in" means that the caller applies the rule first and puts the result in that input (see 4.12).

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 4.1 | covered | `belastbaarInkomen`, `Inkomstenbelasting.belastbaarInkomenAanmerkelijkBelang` | | |
| 4.2 | out of scope | | In-laws after a divorce: a fact behind the Bool input of 4.10. | |
| 4.3 | out of scope | | A right to the benefits of shares counts as a share: classification. | |
| 4.4 | out of scope | | An option counts as a share, except in the 5% test: classification. The test has its own field for options (`Soort.rechten`, see 4.6 a, b). | |
| 4.5 | out of scope | | Fund units count as shares, measured against the units in issue: classification. | |
| 4.5a | out of scope | | Membership of a cooperative counts as a winstbewijs: classification. | |
| 4.5b | out of scope | | Stakes in bodies without shares count as shares: classification. | |
| 4.6 a, b | covered | `Soort`, `tenMinsteVijfProcent`, `heeftAanmerkelijkBelang` | Exactly 5% counts (theorem `vijf_procent_grens`). Shares and rights to shares are not added up, and an indirect holding counts proportionally (model choices). Not wired in. | |
| 4.6 c-f | missing | | The 5% test on winstbewijzen, on votes in a cooperative and on stakes in other bodies. `heeftAanmerkelijkBelang` ignores them. The comparison itself exists (`tenMinsteVijfProcent`). | small |
| 4.7 lid 1 | covered | `heeftAanmerkelijkBelang` | The test also runs per class of shares. Not wired in. | |
| 4.7 lid 2-3 | out of scope | | Which shares form one class: facts. Delegation. | |
| 4.8 | covered | `Soort.kapitaal` | Not wired in. | |
| 4.9 | covered | `behoortTotAanmerkelijkBelang` | The test is per company, so one class at 5% brings in the other classes. Not wired in. | |
| 4.10 | covered | `behoortTotAanmerkelijkBelang` (`meetrek`) | The interest of the partner or relative is a Bool input. It must come from 4.6 or 4.7, not from 4.10 itself (model choice). Not wired in. | |
| 4.11 | covered | `behoortTotAanmerkelijkBelang` (`fictief`) | Whether one of the listed articles was applied is a Bool input. Not wired in. | |
| 4.12 | covered | `Voordelen`, `Voordelen.inkomenVoorPersoonsgebondenAftrek`, `inkomenUitAanmerkelijkBelang`, `Inkomstenbelasting.inkomenAanmerkelijkBelangNaAftrek` | The sum of onderdeel a and b is the input `Aangifte.inkomenAanmerkelijkBelang`. The assessment takes off the persoonsgebonden aftrek. | |
| 4.12a | missing | | Dividends an heir receives within 24 months of the death lower the verkrijgingsprijs instead of being taxed, up to the income that was taxed at the death. From 2027 not for the deemed income of 4.13 lid 1 f (lid 2, Stb. 2026, 485). | small |
| 4.13 lid 1 a | out of scope | | Which companies the forfait applies to: facts. The amount is in 4.14. | |
| 4.13 lid 1 b-d | covered | `teruggaafBuitenReguliereVoordelen`, `teruggaafRegulierVoordeel` | The two conditions of onderdeel b are one Bool input. Not wired in. | |
| 4.13 lid 1 e, lid 2 | missing | | Bonus shares of a beleggingsinstelling: the nominal value minus what was paid in. The caller can add the amount to `Voordelen.reguliereVoordelen`. | small |
| 4.13 lid 1 f | covered | `fictiefRegulierVoordeel` | The amount follows 4.14a. Which debts count is the caller's. Not wired in. | |
| 4.13 lid 3 | covered | `Voordelen.reguliereVoordelen` | Fixes what the input holds: other shares issued to shareholders stay out of it. | |
| 4.13 lid 4-5 | out of scope | | Liability for the debts of a partnership: facts. | |
| 4.14 lid 1-3, 9 | missing | | The forfait for a vrijgestelde beleggingsinstelling or a foreign investment company: 6% (2027: 6,38%) of the value on 1 January, by whole months, minus the other benefits, at least nil. Lid 9 gives each holder a pro rata share when a Dutch company holds the shares. The percentage is not in `Box2.Parameters`. | small |
| 4.14 lid 4-8, 10 | out of scope | | Which bodies and assets count as investment, and what they are worth: classification and valuation. | |
| 4.14a lid 1-5 | covered | `maximumbedrag`, `fictiefRegulierVoordeel`, `saldoFictiefRegulierVoordeel`, `schuldenEindeJaar` | The debts of both partners at 31 December are one input. A negative year lowers the maximum again (reading from the MvT). Amounts taxed abroad and the emigration exception of lid 5 are left out. Theorems `saldo_na_jaar` and `fictiefRegulierVoordeel_eq`. Not wired in. | |
| 4.14a lid 6 | out of scope | | Own-home debt with a mortgage to the company: a fact. The caller leaves it out of the debts. | |
| 4.14a lid 7 | missing | | A partnership debt that counts for several participants: each one's amount goes down until the total is the nominal value. | small |
| 4.14b lid 1, 2, 4 | covered | `toegerekendeSchuldVerbondenPersoon` | Who is a relative, and which debts are own-home debts, are inputs. Not wired in. | |
| 4.14b lid 3, 5 | out of scope | | Debts that already count in another way: facts. | |
| 4.14b lid 6 with UB IB 2001 15bis, 15ter | missing | | The joint maximum when a partnership starts during the year, and its split in halves when it ends. | small |
| 4.14c | out of scope | | The maximum on immigration: cross-border. Delegation. | |
| 4.14d | out of scope | | The exit gain on emigration: cross-border. | |
| 4.15 lid 1, 4 a | covered | `Voordelen.aftrekbareKosten`, `Voordelen.regulierInkomen` | Costs above the benefits give a negative amount. What is usual is the caller's. The benefits go in before dividend tax. Not wired in. | |
| 4.15 lid 2, 3, 4 b | out of scope | | Interest linked to inheritance claims, limited repayment obligations, foreign tax: facts, cross-border. | |
| 4.16 lid 1-6 | out of scope | | What counts as a disposal, and when: facts. Emigration (lid 1 h) is cross-border. | |
| 4.16 lid 7 | missing | | No loss when shares start to fall under the forfait of 4.14. | small |
| 4.17 | out of scope | | Transfer by marriage, or division within two years after a divorce: facts. | |
| 4.17a lid 1, 3-5, 7-12, 14-16 | out of scope | | Whether the roll-over at death applies and which assets are business assets (lid 8 c: from € 103.000 per asset, in 2027 € 106.000): facts. Delegation. | |
| 4.17a lid 2, 6 | covered | `ondernemingsvermogen` | Business assets plus investments up to 5% of them. A negative business value leaves no room for investments. Lid 2 has no definition of its own: the untaxed part of the price is this amount. Both amounts are inputs, for the shares transferred. Not wired in. | |
| 4.17a lid 13 | missing | | The part of a claim from a sale of shares before 2010 that counts as business assets: V × O/T, at most O. | small |
| 4.17b | out of scope | | Division of the estate within two years: facts. Delegation. | |
| 4.17c lid 1, 4 | out of scope | | Whether the roll-over for a gift applies: facts. Delegation. | |
| 4.17c lid 2, 3 | covered | `nietVervreemdBijSchenking`, `ondernemingsvermogen` | Nil, not negative, when the donee pays more than the overdrachtsprijs. From the leden that lid 3 refers to, the model has 4.17a lid 6. The others are facts. Not wired in. | |
| 4.18 | out of scope | | Emigration within eight years of arrival: cross-border. | |
| 4.19 lid 1 | partial | `vervreemdingsvoordeel` | The first sentence is there. The second sentence is not: a sale of part of the rights in a share takes a proportional part of the verkrijgingsprijs. Not wired in. | small |
| 4.19 lid 2 | covered | `verkrijgingsprijsBijDoorschuiving` | Not wired in. | |
| 4.20 | covered | `Transactie.overdrachtsprijs` | Not wired in. | |
| 4.21 lid 1-4 | covered | `Transactie.verkrijgingsprijs`, `Pakket`, `Pakket.koop`, `Pakket.verkrijgingsprijsVan`, `Pakket.verkoop` | Theorem `gemiddelde_verkrijgingsprijs_na_verkoop`. Lid 4 has no definition of its own: amounts are signed, so a negative verkrijgingsprijs can go in. Not wired in. | |
| 4.21 lid 5 | out of scope | | Delegation, for shares that come back to a resident: cross-border. | |
| 4.22 | covered | `Transactie.tegenprestatieInAanmerking` | Market value and whether the deal was at arm's length are inputs. The exception of lid 2 for newly issued shares is the caller's. Not wired in. | |
| 4.23 | covered | `Pakket.naarAanmerkelijkBelang` | Theorem `groei_voor_aanmerkelijk_belang_onbelast`. Not wired in. | |
| 4.24 | covered | `vervreemdingsvoordeelInAanmerking`, `nietGenomenVerlies` | Lid 3 to 5 are folded into the Bool `belangBehouden`. The caller adds the loss to the price of the shares that lid 2 names. Not wired in. | |
| 4.24a | missing | | The gain at a geruisloze terugkeer (art. 14c Wet Vpb 1969) is at least nil. Goes with 4.34 lid 5. | small |
| 4.24bis | out of scope | | Loss on shares in separated private assets: a test of intent, then timing. | |
| 4.25 | out of scope | | Market value on immigration: cross-border. | |
| 4.26 | missing | | Verkrijgingsprijs of bonus shares: the amount taxed under 4.13 plus any extra payment. | small |
| 4.27 | missing | | The verkrijgingsprijs goes up by the taxed forfait of 4.14, and by the gain taxed when the shares started to fall under it. | small |
| 4.28 | missing | | Price in open instalments: an estimate first, then a gain for what comes in above it or a loss for what falls short. | small |
| 4.29 | missing | | A later change of the overdrachtsprijs is a gain or a loss. | small |
| 4.30 | missing | | The price of an option goes to the shares it bought. When the option lapses it goes to the shares of the same class. | small |
| 4.31 | missing | | Granting an option: the gain is the premium. | small |
| 4.32 | missing | | The price of a right to sell lowers the overdrachtsprijs when the holder uses it, and the verkrijgingsprijs of the buyer. | small |
| 4.33 | covered | `verkrijgingsprijsNaTeruggaaf` | Not wired in. | |
| 4.33a | missing | | The verkrijgingsprijs goes up by the benefit on a written-down claim on the company that box 1 taxed under 3.98a. | small |
| 4.34 lid 1-3 | covered | `liquidatievoordeel`, `verkrijgingsprijsNaLiquidatieuitkering`, `vervreemdingsvoordeelBijOntbinding` | Not wired in. | |
| 4.34 lid 4-5 | missing | | The gain when the shareholder continues the business of the company (geruisloze terugkeer): a formula with the value of the assets, half the loss, the lowest Vpb rate and part of the verkrijgingsprijs. | small |
| 4.35 | out of scope | | Where a body is resident: fact, cross-border. | |
| 4.36 | out of scope | | Decision on the verkrijgingsprijs: procedure. | |
| 4.37 | out of scope | | Revision of that decision: procedure. | |
| 4.38 | out of scope | | Choice not to apply 4.17, made in the return: procedure. | |
| 4.39 | out of scope | | Whose price carries over after a marriage or a divorce: facts. The division over a usufruct (lid 3) is valuation. | |
| 4.39a lid 1 | covered | `doorgeschovenVerkrijgingsprijs` | Not wired in. | |
| 4.39a lid 2 | out of scope | | Division over a usufruct: valuation. | |
| 4.39b | out of scope | `doorgeschovenVerkrijgingsprijs` | Whose price carries over when the estate is divided: facts. The amount of lid 2 is the one of 4.39a lid 1. | |
| 4.39c lid 1 | covered | `doorgeschovenVerkrijgingsprijs` | Not wired in. | |
| 4.39c lid 2 | out of scope | | Division over a usufruct: valuation. | |
| 4.40 | out of scope | | Request to skip the deemed disposal when the interest drops below 5%: a fact. The shares then stay in box 2 (see 4.11). | |
| 4.41 | out of scope | | Share mergers, splits and legal mergers: classification-heavy. | |
| 4.42 | out of scope | | The price that carries over after 4.41: goes with it. | |
| 4.42a | out of scope | | Request and ministerial conditions at a geruisloze terugkeer: procedure. | |
| 4.43 | out of scope | | Timing: benefits are taken as already assigned to the year. | |
| 4.44 | out of scope | | Timing: costs are taken as already assigned to the year. | |
| 4.45 | missing | | Prepaid interest: the part for later years moves to those years. `EigenWoning.vooruitbetaaldeRenteInJaar` and `EigenWoning.vooruitbetaaldeRentePerLaterJaar` do the same sum for 3.120, but nothing uses them for box 2 costs. | small |
| 4.46 | out of scope | | Timing: disposals are taken as already assigned to the year. | |
| 4.47 | covered | `Verlies`, `verrekenJaar`, `Inkomstenbelasting.verliesverrekeningAanmerkelijkBelang` | | |
| 4.48 | out of scope | | Te conserveren inkomen. | |
| 4.49 lid 1, 3 with Belastingplan 2019 art. XXXVI | covered | `termijnVoorwaarts`, `volgorde`, `verrekenMetVerliezen`, `verrekenJaar`, `Inkomstenbelasting.verliesverrekeningAanmerkelijkBelang` | Losses of 2018 and earlier keep nine years, from the MvT, as no article was found (model choice). Set-off stops at nil (model choice). The assessment gives the amount carried back (`Jaarverrekening.achterwaarts`) but does not recompute last year's tax. | |
| 4.49 lid 2 | out of scope | | Non-residents. | |
| 4.49 lid 4 | missing | | When a taxpayer with a partner dies, the unused loss that came from the partner split becomes the partner's loss. | small |
| 4.50 | out of scope | | Decision on the loss: procedure. | |
| 4.51 | out of scope | `Jaarverrekening.achterwaarts` | Decision that lowers last year's assessment: procedure. The field holds the amount. | |
| 4.52 | out of scope | | Decision on the set-off in a later year: procedure. | |
| 4.53 lid 1, 2 | covered | `belastingkortingVerlies` | The rate is the one of the year of conversion (model choice). Whether the conditions of lid 1 hold is the caller's. Not wired into `Inkomstenbelasting` (see 2.11a lid 1-2). | |
| 4.53 lid 3 | out of scope | | Decision on the credit: procedure. | |
| 4.53 lid 4 | partial | `laatsteJaarBelastingkorting` | The first sentence is there. The second sentence is not: after a death without a partner the credit counts only in the year of death. | small |
| 4.53 lid 5 | missing | | When a taxpayer with a partner dies, the unused credit that came from the partner split becomes the partner's credit. | small |

## Wet IB 2001 hoofdstuk 5, box 3 in 2026 and 2027

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 5.1 | covered | `Box3.belastbaarInkomenSparenEnBeleggen` | | |
| 5.2 lid 1 | covered | `voordeelUitSparenEnBeleggen`, `grondslagSparenEnBeleggen` | | |
| 5.2 lid 2 | covered | `rendement`, `effectiefRendementspercentage`; `p2026Wettekst`, `p2026Voorlopig`, `p2027Wettekst`, `p2027Voorlopig` | The final bank and debt rates of 2026 and 2027 are not set yet (10.6ter lid 2, 4), so each year has two parameter sets: the statute text of today and the rates for provisional assessments (9.5a, UR IB 2001 45abis). | |
| 5.2 lid 3, 4 | out of scope | `Vermogen.banktegoeden` | What counts as a bank balance or a debt: classification. | |
| 5.2 lid 5 | covered | `Vermogen.tezamen`, `voordeelUitSparenEnBeleggenPartner` | | |
| 5.2 lid 6 | covered | `naarTijdsgelang` | | |
| 5.3 lid 1 | covered | `rendementsgrondslag` | | |
| 5.3 lid 2, lid 3 a-e, lid 4 | out of scope | | What counts as an asset or a debt: classification. | |
| 5.3 lid 3 f | covered | `schuldenInAanmerking`, `schuldendrempelVan` | | |
| 5.4, 5.4a | out of scope | | Inheritance claims, usufruct, intra-family claims: classification. | |
| 5.5 | covered | `Parameters.heffingvrijVermogen`, `heffingvrijVermogenVan` | | |
| 5.6, 5.11, 5.15, 5.18 | repealed | | | |
| 5.7, 5.8, 5.9 | out of scope | | Woods, nature, art, inherited household goods: exempt by kind; the caller leaves them out. | |
| 5.10 a | covered | `uitvaartverzekeringInAanmerking`, `uitvaartverzekeringenInAanmerking` | Test 1° per insured person, test 2° over all rights of the holder (model reading). Theorem `uitvaartverzekering_klif_2026`. | |
| 5.10 b, c, e | out of scope | | Exempt by kind. | |
| 5.10 d | covered | `contantGeldInAanmerking`, `naVrijstellingen` | Chip-card money and vouchers counted with cash (Belastingdienst reading). | |
| 5.12 | out of scope | | Running terms of income: valuation fact. | |
| 5.13 lid 1-2 | covered | `groenVrijgesteldOverig`, `groenVrijgesteldBank`, `vrijgesteldeGroeneBeleggingen`, `naVrijstellingen` | The order of lid 2 is applied to a couple as one (model reading). Theorem `groene_vrijstelling_eerst_overige`. | |
| Invoeringswet IB 2001 hfst. 2 art. I onderdeel AN lid 1-3 | covered | `kapitaalverzekeringInAanmerking` | Old capital insurance exempt up to € 123.428 (partners € 246.856). Row added in the recount. The conditions of lid 3 are facts. | |
| 5.14 | out of scope | | Designation of green funds. | |
| 5.16, 5.16a, 5.16b, 5.17-5.17d, 5.17f | out of scope | | Net annuities and net pensions: exempt by kind; their premium caps are not box 3 arithmetic. | |
| 5.16c, 5.17e | out of scope | | Penalty after a breach of the conditions (half the value times ten added to assets); rare, and the caller can add the amount to overige bezittingen. | |
| 5.19 | out of scope | | Market value: input. | |
| 5.20 lid 1 | covered | `waardeWoning` | | |
| 5.20 lid 2 | out of scope | | Value when no WOZ value exists. | |
| 5.20 lid 3, 5 | covered | `waardeWoning`, `leegwaarderatio`, `waardeVerhuurdeWoning`, `jaarhuur`, `wozVerhuurdDeel` | UB IB 2001 17a lid 1-3, 5. | |
| 5.20 lid 4 | covered | `wozNaErfpacht`, `waardeErfpachtcanon` | UB IB 2001 17b first sentence. | |
| UB IB 2001 17a lid 4 | covered | `wozVoorLeegwaarderatio`, `waardeVerhuurdeWoningUB` | `waardeWoning` (5.20 lid 3, 5) uses lid 1 and 2 only; the caller picks `waardeVerhuurdeWoningUB` for lid 4 and 6. | |
| UB IB 2001 17a lid 6 | covered | `marktwaardeplafond`, `waardeVerhuurdeWoningUB` | The market value in let state is an input. Theorem `marktwaardeplafond_klif_2026`. | |
| UB IB 2001 17b second and third sentence | covered | `waardeErfpachtcanonNietZelfstandig` | | |
| 5.21, 5.22, 5.23 | out of scope | | Quoted securities, usufruct valuation by age tables, delegation: valuation inputs. | |
| 5.24 lid 1-2 | covered | `Peildatumarbitrage`, `naPeildatumarbitrage` | The values within the three-month window and the business reasons are inputs. The cap by the amount moved, borrowed money leaving the bank balance, and partners tested as one are model readings. | |
| 5.24 lid 3 | out of scope | | Delegation. | |
| 5.25 lid 1 | covered | `inkomenVoorPersoonsgebondenAftrek`, `belastbaarInkomenSparenEnBeleggen` | | |
| 5.25 lid 2 | covered | `werkelijkRendementTenMinsteNihil` | | |
| 5.25 lid 3 | out of scope | | A child's actual return is added to the parent's inputs. | |
| 5.25 lid 4 | covered | `toegerekendWerkelijkRendement` | | |
| 5.25 lid 5 | covered | `gezamenlijkWerkelijkRendement` | | |
| 5.25 lid 6-8 | out of scope | | Form and procedure. | |
| 5.26 lid 1-2 | covered | `werkelijkRendement` | | |
| 5.26 lid 3 | covered | | No debt threshold and no forfait exemptions on the actual-return side; cash, green investments, old capital and death-cover insurance go into the fields of `WerkelijkRendementMetVrijstellingen` (5.31a-5.32a). | |
| 5.26 lid 4 | out of scope | | Running terms on bank balances: input. | |
| 5.27 lid 1 | covered | `WerkelijkRendementInvoer.reguliereVoordelen` | Input total. | |
| 5.27 lid 2 | covered | `negatieveReguliereVoordelen` | | |
| 5.27 lid 3 | out of scope | | Arm's length: facts. | |
| 5.27a lid 1-2 | covered | `voordeelEigenGebruik` | `economischeHuurwaardeForfaitair` (5,06%) is Belastingdienst practice. | |
| 5.27a lid 3 | out of scope | | Let, under construction, unusable: facts. | |
| 5.28 | covered | `vermogensaanwas` | | |
| 5.29, 5.30 | covered | `stortingen`, `onttrekkingen` | Classification is the caller's. | |
| 5.31 lid 1, 3 | out of scope | | Valuation under afdeling 5.4; WOZ without the improvement. | |
| 5.31 lid 2 | covered | `waardeWoningOpTijdstip` | Values a and b are inputs. | |
| 5.31 lid 4, 5 | partial | `waardeVerhuurdeWoning`, `wozNaErfpacht` | Helpers exist and tests `mvt36706_art531_vb3` and `mvt36706_art531_vb4` combine them by hand, but no function applies the leegwaarderatio (with the rent at that moment) or the ground rent to the mid-year value of `waardeWoningOpTijdstip`. | small |
| 5.31a | covered | `werkelijkRendementUitvaartverzekering` | All or nothing, read like 5.10 a. Theorem `uitvaartverzekering_tegenbewijs_klif`. | |
| 5.31b | covered | `werkelijkRendementContantGeld`, `werkelijkRendementNaarRato` | A loss is left out pro rata too, as the text has no sign condition. | |
| 5.32 | covered | `werkelijkRendementGroeneBeleggingen` | | |
| 5.32a | covered | `werkelijkRendementKapitaalverzekering` | | |
| 5.33 | out of scope | | Part-year residence: only changes the dates of the inputs. | |
| 5.34 | out of scope | | Timing of regular benefits: input. | |
| 5.35, 5.36 | out of scope | | Penalty after a net annuity or net pension breach; rare. | |

## Wet IB 2001 hoofdstuk 6 (persoonsgebonden aftrek)

Model names without a module are in `NlTax/PersoonsgebondenAftrek.lean`. `metFeiten` adds up the items of the year, with the increase and threshold for care costs and the limits for gifts, for a taxpayer who counts alone. With a partner all year the caller computes the joint amount and passes each share (`toegerekendeAftrek`). "Not in `metFeiten`" means that the caller applies the rule first and passes the result.

### Afdeling 6.1 (general)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 6.1 lid 1 | covered | `persoonsgebondenAftrek`, `aftrekVanHetJaar`, `restantVolgendJaar`, `Inkomstenbelasting.Aangifte.metAftrekposten` | In `metFeiten`, with what earlier years left as input. `restantVolgendJaar` gives what goes to next year; `metFeiten` does not. | |
| 6.1 lid 2 | covered | `Aftrekposten`, `aftrekVanHetJaar` | In `metFeiten`. Onderdeel b, c, f and g are repealed. | |
| 6.1 lid 3-4 | out of scope | | Whether the taxpayer felt bound to make the costs: a fact. Delegation. | |
| 6.2 lid 1 | covered | `Inkomstenbelasting.persoonsgebondenAftrekBox1` | | |
| 6.2 lid 2 | covered | `Box3.belastbaarInkomenSparenEnBeleggen` (`pgaNaBox1`), `Inkomstenbelasting.persoonsgebondenAftrekSparenEnBeleggen` | | |
| 6.2 lid 3 | covered | `Box2.persoonsgebondenAftrekBox2`, `Inkomstenbelasting.persoonsgebondenAftrekAanmerkelijkBelang`, `Inkomstenbelasting.inkomenAanmerkelijkBelangNaAftrek`, `Inkomstenbelasting.verzamelinkomen` | It lowers the verzamelinkomen and the box 2 tax. | |
| 6.2 lid 4 | out of scope | | Te conserveren inkomen. | |
| 6.2 lid 5 | out of scope | | Care costs go first. That changes what the rest consists of, not the total, and the model keeps one total. | |
| 6.2a | out of scope | | Decision on the unused aftrek: procedure. | |
| 6.2b | repealed | | | |

### Afdeling 6.2 to 6.4 (onderhoudsverplichtingen)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 6.3 lid 1 | covered | `aftrekOnderhoudsverplichtingen` | Which payments count is the caller's. No threshold or maximum. Not in `metFeiten`. | |
| 6.3 lid 2 | covered | `huisvestingExpartner` | A share of the eigenwoningforfait. Not in `metFeiten`. | |
| 6.4-6.7 | out of scope | | Which payments count, and lijfrente for an ex-partner: classification. | |
| 6.8-6.15 | repealed | | For loans from before 2011 see 10a.9. | |

### Afdeling 6.5 (specifieke zorgkosten)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 6.16 | out of scope | | For whom the costs may be made: facts. Delegation (UB IB 2001 art. 20). | |
| 6.17 lid 1 | covered | `Zorgkosten`, `reiskostenZiekenbezoek` | One input per onderdeel. What qualifies is the caller's. The 10 km test of onderdeel i is not in `metFeiten`. | |
| 6.17 lid 2, 5, 8-10 | out of scope | | Excluded aids, invoices, prescriptions, which treatments count: classification and proof. | |
| 6.17 lid 3-4 | covered | `drempelGezinshulp`, `extraGezinshulp` | The percentage applies to the whole income, so the threshold jumps at each limit. In `metFeiten`. | |
| 6.17 lid 6 | covered | `vervoerskosten` | € 0,25 per kilometre from 1 January 2026 (Stb. 2026, 484, art. I onderdeel H, back to that date). Not in `metFeiten`. | |
| 6.17 lid 7 | covered | `vervoerBijLoopbeperking` | Not in `metFeiten`. | |
| 6.18 | out of scope | | Excluded costs, such as premiums and the eigen risico: classification. The caller leaves them out. | |
| 6.19 | covered | `verhogingspercentage`, `Zorgkosten.onderdelenBTotEnMetH`, `Zorgkosten.naVerhoging` | In `metFeiten`. For partners the caller passes both incomes and both ages. | |
| 6.20 | covered | `drempelZorgkosten`, `aftrekZorgkosten` | In `metFeiten`. Theorem `drempelZorgkosten_daalt`: one euro more income can lower the threshold. | |
| 6.21-6.24 | repealed | | | |

### Afdeling 6.6 to 6.8 (weekenduitgaven voor gehandicapten)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 6.25 | out of scope | | Who counts as a disabled child, sibling or ward: facts. Delegation. | |
| 6.26 | covered | `weekenduitgaven` | The amounts are in UR IB 2001 art. 40. Not in `metFeiten`. | |
| 6.27-6.31 | repealed | | For school costs up to 2014/2015 see 10a.16. | |

### Afdeling 6.9 and 6.10 (giften, tijdstip)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 6.32 | covered | `Giften`, `aftrekGiften` | In `metFeiten`. | |
| 6.33, 6.37 | out of scope | | What is a gift and which institutions qualify: classification. The caller leaves out cash. | |
| 6.34, 6.35 | covered | `Giften.periodiek`, `Giften.andere` | Fixes what the two inputs hold. Whether a recipient qualifies is the caller's. | |
| 6.36 | covered | `vrijwilligersgift` | The conditions of lid 1 are the caller's. Car costs at `kilometerbedrag` (see 6.17 lid 6). Not in `metFeiten`. | |
| 6.38 lid 1, 4 | covered | `Giften.periodiek`, `aftrekPeriodiekeGiften` | The deed for five years is the caller's. Maximum € 1.500.000, the same for partners (lid 5). In `metFeiten`. | |
| 6.38 lid 2, 5 | covered | `giftenInNatura` | € 10.000, for partners € 20.000. Not in `metFeiten`. | |
| 6.38 lid 3, 6-8 | out of scope | | Waived claims, terms of the deed, early end: facts. Delegation. | |
| 6.39 lid 1, 4 a, 5 | covered | `drempelAndereGiften`, `aftrekAndereGiften` | The 10% is nil at a negative income (model choice). The partner choice of lid 5 is an input. In `metFeiten`. | |
| 6.39 lid 2, 4 b | covered | `giftenInNatura` | Not in `metFeiten`. | |
| 6.39 lid 3 | out of scope | | Waived claims count as gifts in kind: classification. | |
| 6.39a | covered | `Giften.verhogingPeriodiek`, `Giften.verhogingAndereGiften`, `aftrekAndereGiften` | The € 1.250 goes to periodieke giften first (model choice). Theorem `periodiek_eerst_is_nooit_slechter`. In `metFeiten`. | |
| 6.40 | out of scope | | Timing: amounts are taken as already assigned to the year. | |

## Wet IB 2001 hoofdstuk 8 (credits)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 8.1 lid 1 a | covered | `Parameters.tariefEersteSchijf`, theorems `jaar2026_consistent`, `jaar2027_consistent` | | |
| 8.1 lid 1 b | covered | `Inkomstenbelasting.gecombineerdeInkomensheffing`, `Box1.gecombineerdeHeffingBox1` | | |
| 8.1 lid 1 c | covered | `gecombineerdHeffingspercentage` | | |
| 8.1 lid 1 d | covered | `gecombineerdeHeffingskortingVoorMaximum` | | |
| 8.1 lid 1 e, lid 2 | covered | `Persoon.arbeidsinkomen` | Input. `metFeiten` adds the winst. | |
| 8.2 | covered | `Kortingen`, `som`, `standaardheffingskorting` | | |
| 8.3-8.6 | covered | `heffingskortingInkomstenbelasting`, `heffingskortingAow`, `heffingskortingAnw`, `heffingskortingWlz` | Theorem `som_delen`. | |
| 8.7 | covered | `deelZonderAowDeel` | | |
| 8.8 | covered | `gecombineerdeHeffingskorting` | | |
| 8.9 lid 1-2 | covered | `verhogingMinstverdienendePartner`, `toetsniveau` | The toetsniveau is the algemene heffingskorting that applies to the partner, without its AOW part (ECLI:NL:GHARL:2021:4512, ECLI:NL:RBZWB:2025:6274). Not wired into `Inkomstenbelasting`. | |
| 8.9 lid 3 | covered | | Death rule folded into the Bool input. | |
| 8.9a | out of scope | | Non-premieplichtig taxpayers: cross-border. | |
| 8.10 | covered | `algemeneHeffingskorting` | | |
| 8.11 lid 1, lid 2 first sentence | covered | `arbeidskorting`, `arbeidskortingA/AB/ABC` | | |
| 8.11 lid 2 second sentence | out of scope | | Minimum equal to the wage-tax arbeidskorting: needs the payroll tables; owner's scope choice. | |
| 8.12, 8.13, 8.14, 8.14b, 8.15, 8.16, 8.18a, 8.20, 8.21 | repealed | | 8.22 never entered into force. | |
| 8.14a lid 1 a, c and lid 3 | covered | `iackRecht`, `lagerArbeidsinkomenDan` | `Samenwonen.belastingSamen` gives it to the partner who earns less. | |
| 8.14a lid 1 b with the co-parenting sentences | partial | `iackRecht` (`kind`), `Persoon.iackRecht` | The child condition is a Bool input. The 156-day co-parenting test and its pro-rating in the first or last year are day arithmetic that could be a function. | small |
| 8.14a lid 2 | covered | `inkomensafhankelijkeCombinatiekorting` | | |
| 8.14a lid 4, 5 | out of scope | | Death and partner-equivalence facts. | |
| 8.16a | covered | `jonggehandicaptenkortingGeldt`, `jonggehandicaptenkorting` | | |
| 8.17 lid 1 | covered | `ouderenkortingGeldt` | Full-year liability assumed. | |
| 8.17 lid 2 | covered | `ouderenkorting` | | |
| 8.18 | covered | `alleenstaandeOuderenkorting` | Entitlement is a Bool. | |
| 8.19 lid 1 | partial | `Persoon.groeneVrijstelling`, `Box3.vrijgesteldeGroeneBeleggingen`, `Box3.toegerekendeGroeneVrijstelling` | The exempt amount and its split between partners are computed, but `Inkomstenbelasting.persoon` never sets `groeneVrijstelling`, so the whole assessment always grants a nil credit, also to a single taxpayer with green investments. | small |
| 8.19 lid 2 | covered | `kortingGroeneBeleggingen` | | |

## Wet IB 2001 hoofdstuk 10 and 10bis

The figures of 2026 and 2027 are in the parameter sets as printed. `NlTax/Theorems/Indexatie.lean` checks them against the indexation rules, from the printed figures of the year before and the published factors. It is a consistency check: the law may or must start from unrounded figures of the year before, which are not published. The relations within 2026, which the first count checked by hand and the theorems now state:
- 10.2a: 49,50 − 37,56 = 11,94.
- 10.3 lid 6-8 with 10.5 lid 1, flooring to 0,05 percentage point: 0,4, 0,6 and 0,8 times 0,35 floor to 0,10, 0,20 and 0,25; 10/6 times 0,35 floors to 0,55; 1.350.000 × 0,35% = 4.725 and 1.350.000 × 0,55% = 7.425.
- 10.6b lid 2: 3.115 / (78.426 − 29.736) = 6,398% after rounding to three decimals.
- 10.7 lid 2, 3, 5: 996 / 11.965 = 8,324%; 4.304 / 13.880 = 31,009%; 385 / 19.747 = 1,950%.
- 10.6bis: 76 2/3 − 4,8 = 71,8667, printed as 71,867.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 10.1 | covered | `Theorems.Indexatie`: `indexatiefactor2026`, `grensEersteSchijf_2026`, `grensTweedeSchijf_2026`, `heffingskortingen_bedragen_2026`, `heffingvrijVermogen_2026`, `box3_vrijstellingen_2026`; `indexatiefactoren_2027` and the theorems after it | Was out of scope. The printed amounts are checked against those of the year before times the factor. In 2027 the factor is 1,015548 and not the full inflation of 2,6% (Stb. 2026, 484, art. LI). The rounding («nodig geachte afronding») is an observation, not a rule. Not checked for 2026: the box 2 limit of 2.12 (€ 68.843) and the amounts of the winst, lijfrente and zorgkosten articles. | |
| 10.2 | out of scope | `tabelcorrectiefactor2026` | The factor comes from CBS price indices and is taken as printed. | |
| 10.2a | covered | `tariefsaanpassing_2026`, `tarief_percentages_2026_2027` | Theorem on both tables, for 2025, 2026 and 2027. | |
| 10.2b | out of scope | | Yearly replacement of the jaarruimte figures in 3.127 lid 1 and 3. The model takes the figures as printed. Lid 1 does not apply from 2027 to 2032 (Stb. 2026, 484, art. LVII), so the maximum income stays € 137.800. | |
| 10.3 lid 1-8 with 10.5 | covered | `naarBenedenOpVijfhonderdste`, `naarBenedenOpTienduizend`, `forfaitgrens_2026`, `forfait_lid6_7`, `forfait_vaste_bedragen`, `forfait_pct4_2026_iff`, `eigen_woning_2027`, `forfaitgrens_2027_ongerond`, `forfait_pct4_2027` | Consistency with the printed figures only. Lid 2 and 3 start from an unrounded threshold and percentage that are not published; the theorems say which unrounded values fit. | |
| 10.6 | covered | `kamerverhuurgrens_2026` | Was out of scope. € 6.633 is € 6.324 times the rent index factor, rounded up. `eigen_woning_2027` has the step to € 6.927. | |
| 10.6b | covered | `ahk_afbouwpercentage_2026`, `minimumloonbedragen_2026`, `heffingskortingen_percentages_2027`, `minimumloonbedragen_2027` | | |
| 10.6bis | covered | `hillenpercentage`, `hillen_2026_rounded`, `eigen_woning_2027` | The printed 71,867% is rounded, which the article does not order. | |
| 10.6ter lid 1 | missing | | Sets the percentage of the forfait of 4.14 equal to the second percentage of 5.2 lid 2 (6% in 2026, 6,38% in 2027). Goes with 4.14 lid 1-3. | small |
| 10.6ter lid 2-4 | covered | `p2026Wettekst`, `p2026Voorlopig`, `p2027Wettekst`, `p2027Voorlopig` | Status of each set in the docstring; the DNB-based formula itself is out of scope. | |
| 10.6ter lid 5 and further | out of scope | `rekenkundigOpTweeDecimalen` | Long-term return formulas from CBS and DNB series. Only the two decimals of lid 8 are checked. | |
| 10.7 | covered | `arbeidskorting_percentages_2026`, `minimumloonbedragen_2026`, `aftrekbedrag_10_7_lid7_2026`, `heffingskortingen_percentages_2027`, `minimumloonbedragen_2027`, `naar_beneden_2027` | | |
| 10.3a, 10.4, 10.6a, 10.7a | repealed | | | |
| 10.8-10.11 | out of scope | | Information duties, landed estates, BES assets, pension experiment. | |
| 10bis.1, 10bis.9, 10bis.10 | out of scope | | Bestaande eigenwoningschuld from before 2013. The 30-year limit cannot bite before 2031. | |
| 10bis.2-10bis.8, 10bis.11, 10bis.11a, 10bis.12 | out of scope | | KEW, SEW and BEW products from before 2013. `voordelenUitEigenWoning` says the 10bis.3 benefit is left out. The € 207.500 cap of 10bis.6 would be a small addition if ever wanted. | |

## Wet IB 2001 hoofdstuk 10a (transitional articles that the box 1 and hoofdstuk 6 modules cite)

Model names without a module are in `NlTax/Box1/Inkomensvoorzieningen.lean`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 10a.6 lid 1 | covered | `nietAfgetrokkenInAanmerking` | No cap of € 2.269 for premiums of 2001 to 2009. Not in `metFeiten`. | |
| 10a.6 lid 2 | out of scope | | Delegation. | |
| 10a.9 | out of scope | | Losses on durfkapitaal loans from before 2011: transitional. | |
| 10a.16 | out of scope | | School costs of study years up to 2014/2015: transitional. | |
| 10a.25 lid 1 | covered | `Pensioenregeling.oudeRegeling`, `verminderingRegeling` | 6,27 times the yearly pension growth (factor A). In `metFeiten`. | |
| 10a.25 lid 2 | covered | `Pensioenregeling.leeftijdsafhankelijkePremie`, `verminderingRegeling`, `verminderingPensioenopbouw` | Theorem `volledige_leeftijdspremie`. In `metFeiten`. | |
| 10a.29 lid 1 with old 3.70 | covered | `afnemingOudedagsreserve`, `Winst.verplichteAfnemingOudedagsreserve` | Both releases. A negative ondernemingsvermogen counts as nil (model choice). Not in `metFeiten`: the caller adds them to the winst. | |
| 10a.29 lid 1 with old 3.71-3.73 | out of scope | | The ondernemingsvermogen, moving a release to another business, book years: profit determination. | |
| 10a.29 lid 2 | out of scope | | Pension limits for a beroepspensioen: profit determination. | |
| 10a.29 lid 3-6 | out of scope | | The reserve passes to a partner, or the business becomes a bv: facts, profit determination. | |
| 10a.29 lid 7 | covered | `Winst.Ondernemer.stakingswinst` | Fixes what the input holds: the release after a roll-over counts for the stakingsaftrek. | |
| 10a.29 lid 8, 12 | covered | `Premies.lijfrenteOudedagsreserve`, `uitgavenVoorInkomensvoorzieningen` | In `metFeiten`, which takes the release as input (`Premiegegevens.afnemingOudedagsreserve`). | |
| 10a.29 lid 9 | missing | | Adds the release to the limit on a lijfrente bought from the successor. Goes with 3.126 lid 1 a 2°. | small |
| 10a.29 lid 10 | covered | `Inkomsten.winst` | Fixes what the input holds: winst before the release. | |
| 10a.29 lid 11 | covered | `verminderingOudedagsreserve` | Only for unused jaarruimte of earlier years. Not in `metFeiten`. | |
| 10a.29 lid 13 | covered | `Voorzieningen.oudedagsreserve` | Not in `metFeiten`. | |
| 10a.29 lid 14 | covered | `aftrekjaar` | Not in `metFeiten`. | |
| 10a.29 lid 15 | out of scope | | Premiums paid after a death. Goes with 3.131. | |

## Wfsv art. 6-12 and Regeling Wfsv art. 2.4-2.7

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| Wfsv 6 lid 1 | covered | `Premieplicht`, `premieplichtIngezetene` | Input with a resident default. | |
| Wfsv 6 lid 2 | out of scope | | Wet LB 1964 art. 26b case. | |
| Wfsv 7 | covered | `Box1.premieInkomen` | | |
| Wfsv 8 lid 1 | covered | `premieInkomen` | Partner allocation is inside the income passed in. Floor at nil is a model choice. | |
| Wfsv 8 lid 2 | out of scope | | Withholding. | |
| Wfsv 8 lid 3 | covered | `maximumPremieInkomen` | Reads the bracket limit from the same `Tariefparameters` field, so the two cannot drift apart. | |
| Wfsv 9 lid 1-2 | covered | `verschuldigdePremie` | | |
| Wfsv 10 lid 1-2 | covered | `premiepercentage`, `premieVolksverzekeringen` | | |
| Wfsv 11 lid 1-3 | covered | `premies2025`, `premies2026`, `premies2027` | The 18,25 maximum of lid 1 is not stated (17,90 is within it). | |
| Wfsv 11 lid 4 | out of scope | | No mid-year change in 2025, 2026 or 2027. | |
| Wfsv 12 lid 1, 3 | covered | `heffingskortingVolksverzekeringen` | | |
| Wfsv 12 lid 2 | out of scope | | Withholding. | |
| Regeling Wfsv 2.4 | covered | `premieInkomenDeeljaar` | | |
| Regeling Wfsv 2.5 | covered | `premieInkomenDeeljaar` | Day count is an input. | |
| Regeling Wfsv 2.6 | covered | `premiepercentage`, `afgerondOpHonderdstenNaarBeneden` | | |
| Regeling Wfsv 2.6a | covered | `premieplichtAowFractie` | Whole months: premium liability for the AOW ends on the first day of the month of the AOW age (Wfsv 10 lid 2; ECLI:NL:GHARL:2024:1290, ECLI:NL:RBNNE:2023:3585, ECLI:NL:RBZWB:2025:6274). | |
| Regeling Wfsv 2.7 | covered | `premieplichtAowFractie`, `premieInkomenDeeljaar` | | |

## AWR (revisierente and the interest in its counter-proof)

Model names in this section and the next are in `NlTax/Box1/Inkomensvoorzieningen.lean`. The revisierente is due on top of the income tax. `Inkomstenbelasting.verschuldigd` does not include it, and `metFeiten` does not compute it.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| AWR 30fc lid 1, 3-7 | out of scope | | Interest on a late assessment: procedure. | |
| AWR 30fc lid 2 | covered | `renteOverJaar`, `renteTotEindjaar` | Only as the counter-proof of 30i lid 3 uses it: simple interest from 1 July after the premium year. | |
| AWR 30hb | covered | `belastingrentepercentage` | Percentages through 2026 from the list of the Belastingdienst. The 5,5% of 2027 follows from the formula in the Besluit belasting- en invorderingsrente, art. 1 lid 1: 2,65% + 3 points, rounded to half points. After 2027 the function keeps 5,5% (model choice). | |
| AWR 30i lid 1 b, lid 2 second sentence | covered | `revisierente` | 20% of the negatieve uitgaven, so after the saldo. Theorem `kleine_afkoop_klif`. Emigration is left out (see 3.136). | |
| AWR 30i lid 1 a, c, lid 2 first sentence, lid 3 b, lid 4 | out of scope | | Pension claims, claims taxed as wages, emigration. | |
| AWR 30i lid 3 except b | covered | `tegenbewijs`, `tegenbewijsArbeidsongeschikt`, `revisierenteMetTegenbewijs` | The ten years are tested per calendar year (model choice). | |
| AWR 30j | out of scope | | Decision on the interest and the revisierente: procedure. | |

## UR AWR 1994 art. 31 (interest in the counter-proof)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| UR AWR 31 lid 1 | partial | `renteTotEindjaar` | Counts quarters, as the official tool does (model choice). Missing: the day count, which gives one day more in the last December. | small |
| UR AWR 31 lid 2 | covered | `tegenbewijs` | Rounded down to whole euros per premium year. | |
| UR AWR 31 lid 3 | out of scope | | Interest paid to the taxpayer. | |

## UR IB 2001 art. 17aa and 36 to 40 (aflossing, zorgkosten, weekenduitgaven)

Model names for art. 36 to 40 are in `NlTax/PersoonsgebondenAftrek.lean`. None of these rules is in `metFeiten`: the caller passes the results.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 17aa | covered | `schuldNaAflossingEersteWerkdagen` | An instalment paid in the first five working days of the next month is taken off the debt on the last day of the month. Which days are working days is an input. | |
| 36 | repealed | | | |
| 37 lid 1 | covered | `Dieet`, `dieetbedrag2026` | One amount per diet. The caller checks that the table lists the diet for the disease. | |
| 37 lid 2, 5 | out of scope | | Definitions of the diets, contents of the prescription. | |
| 37 lid 3 | covered | `dieetkosten` | Which diets overlap is the caller's. | |
| 37 lid 4 | covered | `naarTijdsgelang` | Per month, as the Belastingdienst does (model choice). | |
| 38 lid 1 | covered | `kledingEnBeddengoed` | Exactly € 660 gives the lower amount. The conditions a and b are the caller's. | |
| 38 lid 2 | covered | `naarTijdsgelang` | Per month (model choice). | |
| 39, 39a | out of scope | | Which paramedics count, which costs are excluded: classification. | |
| 40 lid 1 | covered | `weekenduitgaven` | € 13 a day in 2026, € 14 in 2027, and the amount per kilometre (see 6.17 lid 6). | |
| 40 lid 2 | covered | `weekenduitgavenHelft` | For partners who both deduct. Rounded up to a whole number. | |

## Wet LB 1964 (pension premiums in the jaarruimte)

Model names are in `NlTax/Box1/Inkomensvoorzieningen.lean`. Only the parts that 10a.25 lid 2 uses.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 18a lid 1 | covered | `premiepercentagePensioen` | 30%. The pensioengrondslag is an input. | |
| 38r lid 1 | covered | `maximumpercentagePremie` | The table by age at the end of the year before. | |

## Belastingplan 2023 art. LIIa (old periodieke giften)

Model names in this section and the next are in `NlTax/PersoonsgebondenAftrek.lean`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| Belastingplan 2023 art. LIIa | covered | `Giften.periodiekOudeVerplichting`, `Parameters.oudeVerplichtingZonderMaximum`, `aftrekPeriodiekeGiften` | Periodieke giften under an obligation from before 4 October 2022 have no maximum through 2026. From 2027 the maximum of 6.38 lid 4 holds for all periodieke giften together. In `metFeiten`. | |

## Besluit Stcrt. 2026, 18302 (kilometre amount)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| Besluit Stcrt. 2026, 18302, par. 2.2 | covered | `PersoonsgebondenAftrek.p2026` | Approved € 0,25 per kilometre back to 1 January 2026. It is law now, back to the same date: Stb. 2026, 484, art. I onderdelen H and I (6.17 and 6.36), and Stcrt. 2026, 43531, art. I onderdeel D 2 (UR IB 2001 art. 40). | |

## Toeslagen (Awir, Wzt, Wkb, Wht, Wko and Besluit kinderopvangtoeslag)

The texts in force on 1 January 2026, and what changes on 1 January 2027. Model names are in `NlTax/Toeslagen/`, one module per law, and the Awir names in `Awir.lean`. `NlTax/Toeslagen.lean` adds the four toeslagen to the whole assessment for one household that stays the same all year. The month rules are in the modules. `Theorems/Indexatie.lean` checks the step of most amounts from 2026 to 2027.

### Awir

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 1, 2 | covered | `Awir.Huishouden`, `Awir.jaarbedrag` | Scope and definitions. Each month counts for a twelfth of the yearly amount (model choice: the law does not say so). | |
| 3 lid 1, 2 | covered | `Partnerbegrip.Samenwoners`, `Partnerbegrip.toeslagpartners2026`, `Partnerbegrip.toeslagpartners2027` | The grounds are facts about two people on one day. `NlTax/Samenwonen.lean` uses the test for two adults in one home. `Awir.Huishouden.partnerInMaand` is still the caller's. Theorems in `Theorems/Jaar2027.lean` and `Theorems/Samenwonen.lean`. | |
| 3 lid 3-9, 3a, 3b, 3c, 4, 6 | out of scope | `Awir.Huishouden.partnerInMaand` | The rest of the year (2026 only), who counts with several candidates, the exceptions, and who is a medebewoner or a child: facts. Art. 3a to 3c end in 2027. Art. 3b, for refugees from Ukraine, has no replacement, so such a person then counts as a medebewoner. So does someone left out on request because of informal care (Verzamelbesluit Toeslagen 2.4). The exceptions of 3a and 3c are meant to move to a decree (Uitvoeringsbesluit Awir art. 1ter), which was not published on 24 December 2026. The model takes a partner per month, and at most one partner in a year (model choice). | |
| 5 | covered | `Awir.ingangsmaand` | A change counts from the next month, or from its own month when it falls on the first day. | |
| 7 lid 1, 2 and 6 | covered | `Awir.gezamenlijkInkomen`, `Awir.inkomenMetMedebewoners`, `Awir.inkomenMedebewoner` | The partner's income counts in the months with a partner. € 6.218 of the income of a medebewoner who is a child or foster child under 23 does not count. | |
| 7 lid 3, 4 | covered | `Awir.vermogenstoets`, `Awir.vermogenstoetsMedebewoners`, `Awir.binnenVermogensgrens` | € 38.479, or € 76.958 with a partner. With a partner all year only the joint limit applies (model choice). | |
| 7 lid 5, 7 | out of scope | | Assets behind income not taxed in the Netherlands, and indexation of the € 6.218. The model takes the figures as printed. From 2027 lid 8 holds the power to leave out assets on request. | |
| 8 lid 1, 2 | covered | `Awir.inkomensgegeven`, `Awir.toetsingsinkomen` | The verzamelinkomen, or the belastbaar loon without an assessment (AWR 21 e). Income not taxable in the Netherlands is an input. | |
| 8 lid 3-7 | missing | | On request: the partner's or medebewoner's income after the partnership ends (lid 3, 4), and profit from forgiven debts (lid 7). After a death: income scaled to a full year, or last year's income (lid 5, 6). Needs income by part of the year as input. | small |
| 8a, 9, 9a, 10 | out of scope | | Income not taxable in the Netherlands, residence status, the exclusion of an uitreiziger (9a), minors. | |
| 14 lid 4, 5 | covered | `Awir.afgerond`, `Awir.tegemoetkoming` | The yearly amount is rounded once, then nil below € 24. Testing after rounding is a model choice. | |
| 11-13b, 14 lid 1-3 and 6-7, 15-26b, 28, 29, 30-34 | out of scope | | Applications, advances, changes, revision, payment and recovery. 13a (how messages are sent) came into force on 1 October 2026. | |
| 35-42, 43-48, 50, 51 | out of scope | | Objection, exchange of data, fines, supervision, the hardship clause and final articles. | |
| 27, 29a, 42a, 49, 49a-49j, 49bis | repealed | | | |

### Wet op de zorgtoeslag

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 1 | covered | `Zorgtoeslag.verzekerdVanaf18`, `Awir.drempelinkomenVolgensWet`, `Awir.drempelinkomen2026` | Insured per month, from the month after the 18th birthday. The drempelinkomen is 108% of twelve times the monthly minimum wage (Wml 8 lid 1 b): € 29.735,424, in 2027 € 30.909,60. The model uses € 29.736 and € 30.910, as Dienst Toeslagen does (model choice). | |
| 2 lid 1-5 | covered | `Zorgtoeslag.normpremie`, `Zorgtoeslag.zorgtoeslagJaarbedrag`, `Zorgtoeslag.bedragInMaand` | When only one partner is insured, the couple gets half. | |
| 3 lid 1 | covered | `Zorgtoeslag.vermogenstoets` | € 146.011, or € 184.633 with a partner. In 2027 € 119.122 and € 158.748. | |
| 4 | covered | `Zorgtoeslag.Parameters.standaardpremie` | € 2.119, from the Regeling standaardpremie 2026. | |
| 2 lid 6, 7, 3 lid 2-5 | out of scope | | Delegation, and indexation of the wealth limits. The model takes the figures as printed. | |
| 4a, 5-8 | out of scope | | Insured people who live abroad (woonlandfactor), execution, evaluation and final articles. | |

### Wet op het kindgebonden budget

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 1 lid 1, 2 and 4 | covered | `KindgebondenBudget.Parameters.drempelinkomen`, `KindgebondenBudget.vermogenstoets` | The same drempelinkomen choice and the same wealth limits as the zorgtoeslag. | |
| 1 lid 3, 5 | out of scope | | Which children count and residence status, where the Wkb departs from Awir art. 4 and 9. | |
| 2 lid 1-11 | covered | `KindgebondenBudget.aanspraakVoorKind`, `isTwaalfTotZestien`, `isZestienOfZeventien`, `somBedragen`, `kindgebondenBudgetJaarbedrag`, `bedragInMaand` | Kinderbijslag per month is an input, which settles lid 10. In the month of the 16th birthday the € 724 still applies, and the amount never goes below nil (both model choices). | |
| 2 lid 12-14 | out of scope | | Children abroad (woonlandfactor). | |
| 3 lid 5 | covered | `KindgebondenBudget.p2026`, `KindgebondenBudget.p2027` | 7,60% in 2026, 8,05% in 2027. | |
| 3 lid 1-4, 6-11 | out of scope | | Indexation and scheduled changes of the amounts. The model takes the figures as printed. | |
| 4, 5, 8-12 | out of scope | | Not counted for other income-tested schemes, execution, amendments and final articles. | |
| 6, 6a, 7 | repealed | | | |

The module also has the 2026 kinderbijslag amounts per quarter (AKW 7 lid 1, 11 lid 2, 12 lid 3). Double kinderbijslag, the country percentages and the amounts of 2027 are not in it.

### Wet op de huurtoeslag

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 1, 8-11, 23, 1a lid 1-2, 7 lid 2 | out of scope | `Huurtoeslag.Woning.voorwaarden` | Facts: an adult tenant registered at the address, an independent home, one toeslag per home, moving. The model takes one yes or no per month. Also definitions and who carries the law out. | |
| 2, 1a lid 3 | covered | `Huurtoeslag.aantalPersonen`, `Huurtoeslag.meerpersoonshuishouden` | A partner counts only when registered at the tenant's address: the caller gives the household. | |
| 5 lid 1 | covered | `Huurtoeslag.Woning.rekenhuur` | The bare rent per month, plus the pitch rent of a caravan. Service costs no longer count from 2026. | |
| 5 lid 2 | out of scope | | A lower rent after advice of the huurcommissie: the caller passes the rent. | |
| 13 | covered | `Huurtoeslag.maximaleHuurgrens` | € 932,93, or € 498,20 for young households (lid 1 b). | |
| 16, 17 | covered | `Huurtoeslag.basishuur`, `Huurtoeslag.minimumInkomensijkpunt` | With the reduction of Wet verlaging eigen bijdrage huurtoeslag art. 1 and the 2026 ijkpunten of the Regeling huurtoeslaggrenzen art. 3. | |
| 20 | covered | `Huurtoeslag.Parameters.kwaliteitskortingsgrens`, `Huurtoeslag.aftoppingsgrens` | € 498,20, and € 713,02 or, from three persons, € 764,14. | |
| 21, 7 lid 1 | covered | `Huurtoeslag.huurtoeslagInMaand`, `Huurtoeslag.afbouw`, `Huurtoeslag.huurtoeslag` | The percentages of Besluit op de huurtoeslag art. 7. The monthly amount never goes below nil (model choice). Rules on request (Besluit op de huurtoeslag art. 2, 2a, 2b) are left out. | |
| 14, 27 | out of scope | | Norminkomens that no calculation article uses since 2020, and indexation. The model takes the figures as printed. | |
| 28, 48c, 49, 50, 54, 55, 57-59 | out of scope | | Municipal tasks, data for municipalities, designated homes, the old Wet individuele huursubsidie and final articles. | |
| 3, 4, 6, 7a, 12, 15, 18, 19, 22, 22a, 24-26g, 29-48b, 51-53, 56, 56a, 56b | repealed | | | |

### Wet kinderopvang, the kinderopvangtoeslag (hoofdstuk 1 afdeling 2)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 1.1, 1.3, 1.4 | out of scope | | Which care is registered care, execution, and the three-month limit for an application. | |
| 1.5, 1.5a, 1.6, 1.6b | out of scope | `Kinderopvangtoeslag.Gezin` | Who has a right: registered care that the parent pays, work or a listed route. The model takes each parent's months with a right. Stb. 2026, 184, art. I A, changes 1.6 on 1 January 2027: a new text for people who have to pass the inburgering, back to 1 January 2022, and a right for PhD candidates, back to 1 January 2025. | |
| 1.7, 1.8 | covered | `Kinderopvangtoeslag.kinderopvangtoeslag`, `Kinderopvangtoeslag.Opvang.uren` | They delegate the price, hours and percentages to the Besluit below. From 2027 the hours that count are those agreed in writing on which care is available, and public holidays may be counted (Stb. 2026, 184, art. I B): the caller passes these hours. Art. I C drops a clause of 1.8 on a toeslag of 33,3% or less, which changes no amount. | |
| 1.9 | out of scope | | Indexation. The model takes the figures as printed. | |
| 1.10-1.13 | out of scope | | Financing, not counted for other income-tested schemes, tasks of the municipality. 1.12 is not yet in force. | |
| 1.45-1.88, hoofdstuk 3 | out of scope | | Registration, quality, supervision and enforcement of childcare, transitional and final articles. | |
| 1.1a, 1.6a, 1.22-1.44, hoofdstuk 2 and the other articles marked vervallen | repealed | | | |

### Besluit kinderopvangtoeslag

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 1, 2 | covered | `Kinderopvangtoeslag.kosten`, `Kinderopvangtoeslag.somMaandbedragen` | Costs are the hours times the price, month by month. | |
| 1a | out of scope | | Hours of after-school care when pupils have different school times: a fact. | |
| 3 | covered | `Kinderopvangtoeslag.eersteKind` | The child with the most hours after the caps is the first child (model choice, as in the brochure). | |
| 4 | covered | `Kinderopvangtoeslag.maximumUurprijs` | € 11,23, € 9,98 and € 8,49 an hour. | |
| 6, 8, bijlage I | covered | `Kinderopvangtoeslag.tabel2026`, `Kinderopvangtoeslag.tabel2027`, `Kinderopvangtoeslag.rijVoorInkomen`, `Kinderopvangtoeslag.percentageEersteKind`, `Kinderopvangtoeslag.percentageVolgendKind` | 69 rows of income. An income with cents counts in the row of its whole euros (model choice). For 2027 lid 3 of art. 8 and the table disagree on the incomes from € 171.406 to € 179.458; the model follows the table (model choice), and the test `artikel_8_lid_3_tegen_de_tabel` has the difference. | |
| 8a | partial | `Kinderopvangtoeslag.urenDieTellen`, `Kinderopvangtoeslag.jaarmaximumUren` | 230 hours a month per child, used up in calendar order when the year maximum binds (model choice). One kind of care per child per month: for two kinds in one month the handbook cuts the hours of the cheapest care, and the model cannot take them. From 2027 the months of a PhD candidate count, and those of pre-trial detention (Stb. 2026, 391, art. I B); the months are the caller's. | small |
| 5, 7, 22b, 23, 24 | out of scope | | Indexation of prices and income groups, a claim for an earlier year, final articles. The model takes the figures as printed. | |
| 5a, 7a, 8b, 9-22a | repealed | | | |

### Wet vereenvoudiging partnerbegrip toeslagen (Stb. 2026, 326), in force on 1 January 2027

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| I | covered | `Partnerbegrip.toeslagpartners2027` | Awir 3 without the grounds of a child of one of the two at the address and of partners in the year before, and with both 18 or older for every ground except marriage. Theorem `alleen_nog_fiscale_partners_iff`. `NlTax/Samenwonen.lean` works out what it means for two adults in one home. | |
| IV, VI | covered | `Zorgtoeslag.p2027`, `KindgebondenBudget.p2027` | The wealth limits of both toeslagen go down by € 29.908, before the indexation. Theorem `lagere_vermogensgrens_in_2027`. | |
| II, III, V, VII-IX | out of scope | | References in other laws, the rise of the limits in 2030, and the application that counts as made on 1 January 2027 for someone who stops being a partner (VIIIA). The README says what that means for a couple. | |
| AWR 5a lid 1 with Wet IB 2001 1.2 lid 1 | covered | `Partnerbegrip.fiscalePartners` | The partner rule of the income tax, which keeps both grounds. The assessment has no partner. | |

## Wet werkelijk rendement box 3 (published, not in force)

Stb. 2026, 488. Article numbers as the Wet IB 2001 will have them, with the changes of the novelle (Stb. 2026, 489, art. I) and of Belastingplan 2027 (Stb. 2026, 484, art. LXIA), as used in `Box3/WerkelijkRendement.lean`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 2.13 (LXIA text) | covered | `tabel`, `belasting`, `tariefAangenomen` | Floor at nil for negative income is a model choice on an open question. | |
| 2.17 lid 2-3 (amended) | covered | `inkomenPartner`, `aandeelZonderKeuze`, `jaarPartners` | | |
| 2.17 lid 8 (amended) | out of scope | | Part-year partners who migrate together. | |
| 2.18 c (amended) | covered | `WerkelijkRendement.verzamelinkomen` | Income before set-off of carried losses. There is no full assessment with credits for a year under the new regime. | |
| 5.1 | covered | `belastbaarInkomen`, `verrekendVerlies` | Set-off stops at nil (model choice). | |
| 5.2 lid 1 | covered | `inkomen` | | |
| 5.2 lid 2-3 | covered | `gezamenlijkInkomenVoorAftrek`, `inkomenPartner` | `jaarPartners` passes no personal deduction. | |
| 5.3 | covered | `resultaat` | | |
| 5.4, 5.5 | out of scope | | Definitions of assets and debts: classification. | |
| 5.6 lid 1-2 | covered | `resultaatBezittingenEnSchulden` | | |
| 5.6 lid 3 | out of scope | | Which items are real estate or instruments: classification. | |
| 5.7 lid 1-2 | covered | `BezittingenEnSchulden` | | |
| 5.7 lid 3 | out of scope | | Arm's length. | |
| 5.8 | covered | `vermogensaanwas` | | |
| 5.9, 5.10, 5.11 | covered | `stortingen`, `onttrekkingen` | Which costs count as deposits is the caller's. | |
| 5.12 | out of scope | | Part-year residence. | |
| 5.13 | out of scope | | Own use of movables excluded: input. | |
| 5.14 lid 1, 3 | covered | `kwijtscheldingsvoordeelvrijstelling`, `kwijtscheldingsvoordeelvrijstellingPartners` | | |
| 5.14 lid 2 | out of scope | | Faillissementswet 358: fact. | |
| 5.15 lid 1-2 | covered | `resultaatOnroerendeZaak`, `reguliereVoordelenDanWelVastgoedbijtelling`, `nagenoegGeheelVerhuurd` | The 90% norm comes from the MvT (model choice). | |
| 5.15 lid 3, 4, 6 | covered | `OnroerendeZaak` fields | Inputs. | |
| 5.15 lid 5 | out of scope | | AMvB not found. | |
| 5.16 | covered | `resultaatFinancieleInstrumenten` | | |
| 5.18 lid 1-2 | covered | `FinancieleInstrumenten`, `OnroerendeZaak.reguliereVoordelen` | | |
| 5.18 lid 3 | out of scope | | Arm's length. | |
| 5.19 | covered | `vastgoedbijtelling` | | |
| 5.20 | out of scope | `OnroerendeZaak.waarde` | Valuation input. | |
| 5.21 | covered | `vervreemdingsvoordeel` | | |
| 5.22 lid 1, 5.23 lid 1 | covered | `overdrachtsprijs`, `verkrijgingsprijs` | | |
| 5.22 lid 2, 5.23 lid 2 | out of scope | | Market value substitution: valuation. | |
| 5.24 | out of scope | | Step-up on immigration: cross-border. | |
| 5.25 lid 1 | out of scope | | Step-up to market value when property enters box 3: a valuation input. | |
| 5.25 lid 2 | covered | `verkrijgingsprijsNaVerbetering` | | |
| 5.26 lid 1-2 | covered | `Positie`, `Positie.vervreemd` | | |
| 5.29, 5.30, 5.30a, 5.30b | covered | `Positie.verkrijgDoorUitoefening`, `Positie.vervreemdDoorUitoefening`, `vervreemdingsvoordeelVerleendRecht` | Exercise going before the deemed disposal of 5.32 is a model choice. Cash settlement outside these articles is left out. | |
| 5.31, 5.32 | covered | `fictiefVervreemdingsvoordeel`, `OnroerendeZaak.metFictieveVervreemding`, `Positie.fictiefVervreemd` | Market value is an input. | |
| 5.33, 5.34, 5.36 | out of scope | | Mergers and liquidations: classification-heavy. | |
| 5.37 lid 1 | covered | `vervreemdingsvoordelenBijOverlijden` | | |
| 5.37 lid 2 | out of scope | | Emigration. | |
| 5.38 | covered | `resultaat` (`aftrekbareKosten`) | Input. | |
| 5.39 lid 1 | covered | | Interest is never a cost, by construction. | |
| 5.39 lid 2, 3, 5 | out of scope | | Exclusion list: classification. | |
| 5.39 lid 4 | out of scope | | Crime-cost add-back. | |
| 5.40 | covered | `Parameters.heffingsvrijResultaat` | | |
| 5.41, 5.43-5.53 | out of scope | | Inheritance claims, net annuities, net pensions: exempt by kind. | |
| 5.56 d | covered | `contantGeldBezitting`, `BezittingenEnSchulden.metContantGeld`, `contantGeldBedragenArtVI2026` | Uses the 2026 amounts of 5.10 d (2027: € 683 and € 1.366); the amounts at the real start are not known. | |
| 5.56 other onderdelen | out of scope | | Exempt by kind. | |
| 5.57 | out of scope | | Nominal value of loans between persons: valuation. | |
| 5.59, 5.60 | out of scope | | Usufruct and bare ownership. | |
| 5.62, 5.63, 5.64 | out of scope | | Timing: amounts are taken as already assigned to the year. | |
| 5.65 | covered | `nieuwVerlies` | | |
| 5.66 | out of scope | | Te conserveren inkomen. | |
| 5.67 lid 1 | covered | `jaarInkomen`, `overJaren`, `belastingOverJaren` | | |
| 5.67 lid 2 | out of scope | | Non-residents. | |
| 5.67 lid 3 | covered | `verliesOvergangBijOverlijden`, `Jaarstaat.naOverlijdenPartner` | Which part of the loss came from the partner split is an input. | |
| 5.68 | out of scope | | Loss decision: procedure. | |
| 6.2 (art. I onderdeel S) | covered | `persoonsgebondenAftrekSparenEnBeleggen` | | |
| 7.7 | out of scope | | Non-residents. | |
| 10.1 (amended) | out of scope | | Indexation from the year after the start; amounts unknown. | |
| 10a.30 | out of scope | | Valuation of loans between persons at the start. | |
| 10a.31 lid 1 | covered | `Positie.bijAanvang` | | |
| 10a.31 lid 2 | out of scope | | Opening WOZ value of homes: valuation input. | |
| Stb. 2026, 488, art. VI, VII, IX | out of scope | | Start date, set by royal decree, which was not published on 24 December 2026; described in the header of `Box3/WerkelijkRendement.lean`. | |
| Stb. 2026, 489, art. II onderdeel C (5.25a, 5.25b) | missing | | Costs on real estate deducted from the actual return in the tegenbewijsregeling, from a date set by royal decree (art. VII lid 3). None was published on 24 December 2026. | small |

## Still open, by priority

All are small: a few definitions each.

1. 8.19 lid 1: `Inkomstenbelasting.persoon` never sets `groeneVrijstelling`, so the whole assessment gives a taxpayer with green investments no credit. The amount is computed in `Box3/Forfaitair.lean`.
2. 2.11a lid 1-2: the whole assessment never takes the box 2 loss credit off the box 1 tax. The amount is computed in `Box2/AanmerkelijkBelang.lean`.
3. 3.87: the deduction for commuting by public transport.
4. 3.119e lid 5, second sentence: no cut of the debt when the lender allowed postponement (lid 3) and the home is sold before the fourth year is over.
5. 3.119d lid 4: an aflossingsstand the partner used for the taxpayer's share of a joint debt.
6. 3.112 lid 6: the assessment takes only a full-year main home with one owner.
7. 5.31 lid 4 and 5: leegwaarderatio and ground rent on the mid-year value of a let home. For the same tegenbewijsregeling 5.25a and 5.25b: the costs on real estate, once a royal decree sets the date.
8. 8.14a lid 1 b: the 156-day co-parenting test.
9. 3.139 b-c: repaid care costs and revoked gifts, up to what was deducted.
10. 3.97: rent from lodgers as income from the home.
11. 3.126 lid 1 a 2° with 10a.29 lid 9: a lijfrente bought from the successor of the business.
12. 3.120 lid 4, second sentence: the rest of prepaid interest counts in the year of death.
13. 3.150 lid 6: an unused box 1 loss that passes to the partner when the taxpayer dies.
14. 3.9: the limit on the total loss of a medegerechtigde.
15. 4.14 lid 1-3 and 9, with 4.16 lid 7, 4.27 and 10.6ter lid 1: the forfait for shares in a vrijgestelde beleggingsinstelling or a foreign investment company.
16. 4.45: prepaid interest on a loan for the shares. The functions for 3.120 can do the sum.
17. 4.28 and 4.29: a price in open instalments, and a later change of the price.
18. 4.12a: dividends an heir receives within 24 months of the death.
19. 4.49 lid 4, 4.53 lid 4 second sentence and 4.53 lid 5: box 2 losses and the loss credit when the taxpayer dies.
20. 4.14a lid 7 and 4.14b lid 6: excessive borrowing through a partnership, and the maximum when fiscal partners start or stop during the year.
21. 4.19 lid 1, second sentence: a sale of part of the rights in a share.
22. 4.6 c-f: the 5% test on winstbewijzen, votes in a cooperative and stakes in other bodies.
23. 4.30, 4.31 and 4.32: options.
24. 4.13 lid 1 e and lid 2 with 4.26: bonus shares of a beleggingsinstelling.
25. UR AWR 31 lid 1: the day count of the interest in the counter-proof, one day more in the last December.
26. Besluit kinderopvangtoeslag 8a: two kinds of care for one child in one month.
27. Awir 8 lid 3-7: the income that counts after a partnership ends, after a death or after debts are forgiven.
28. Rare: 3.95b lid 4-6 (indirect lucratief belang), 3.150 lid 3-4 (eight years back for a conscientious objector), 3.150 lid 7 (a loss taken over from a former bv), 4.24a and 4.34 lid 4-5 (geruisloze terugkeer), 4.33a (a written-down claim on the company), 4.17a lid 13 (a claim from before 2010).

## Not checked

- The figures of 2027 against a consolidated text, which was not online on 24 December 2026.
- Correctness of the existing definitions and their docstring quotes against the statute. That was the work of the module reviews, not of this table.
- Most of the rows added in the last round. About 30 of them were compared with the statute text and the code, and their notes fixed where needed. For the others the check was only that the names in the table exist in the code, that every article of hoofdstuk 3 and 6 has a row, and that the repealed ones are marked.
- Articles of hoofdstuk 10a that no module cites. They have no row.
- The toeslagen rows against the full text. A script checked that every article of the six laws has a row and that the names exist in the code, and about 20 articles and leden were read in full.
- The 2026 amounts of the later box 1 and hoofdstuk 6 modules, of box 2 and of the toeslagen against the indexation rules. For those modules `Theorems/Indexatie.lean` covers only the step from 2026 to 2027.
- The werkelijk-rendement articles 5.41, 5.43-5.53, 5.56, 5.59, 5.60, 5.68, 7.7 and 10a.30. They were classified from a summary of the bill, not from the text of the law.
- Belastingplan 2019 art. XXXVI comes from the quote in the docstring of `Box2.volgorde`, not from the Staatsblad.
- The order of the list above is an estimate of how often a rule matters, not a count from data.
