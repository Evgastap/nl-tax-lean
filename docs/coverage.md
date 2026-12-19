# Coverage of the nl-tax-lean model against the statute (tax year 2026)

Completeness check, 2026-12-19, recounted the same day after two more rounds of work on the model and again after box 2 was added. Scope set by the project owner: box 1 rate brackets with the national-insurance premiums, the eigen woning, the credits that reduce box 1 tax, box 2, box 3 as it applies in 2026 with the tegenbewijsregeling, and the adopted Wet werkelijk rendement box 3.

Sources compared:
- the statute text from the BWB open-data repository (Wet IB 2001 as in force 2026-01-01 and 2026-02-21, Wfsv, Regeling Wfsv, UB IB 2001 15bis, 15ter, 17a and 17b);
- the adopted werkelijk-rendement texts (Kamerstukken 36 748 A, 37 053 A and 37 022 A);
- what the model holds: the citation list that `#nltax_bronnen` prints, and the module docstrings of `NlTax/Box1/Tarief.lean`, `NlTax/Box1/EigenWoning.lean`, `NlTax/Heffingskortingen.lean`, `NlTax/Box2/AanmerkelijkBelang.lean`, `NlTax/Box3/Forfaitair.lean`, `NlTax/Box3/Tegenbewijs.lean`, `NlTax/Box3/WerkelijkRendement.lean`, `NlTax/Inkomstenbelasting.lean` and `NlTax/Theorems/Indexatie.lean`.

Status values:
- **covered**: a definition encodes the provision, or the provision only fixes what an input means and the model takes that input.
- **partial**: some of the arithmetic is there; the note says what is missing.
- **missing**: in scope, arithmetic, not in the model. Effort: small is a few definitions, medium is a new structure or a multi-step state, large is a new module.
- **out of scope**: facts or classification rather than arithmetic, procedure, cross-border, transitional rules that need a debt or product history from before 2013, or valuation that the model takes as input.
- **repealed**: vervallen in the 2026 text, listed so the chapter has no gaps.

No module was found WRONG against the text. Everything below is about what is absent, not about errors in what is there. None of the counts re-verified the arithmetic of the existing definitions; that belongs to the adversarial review.

## Summary

Recounted on 2026-12-19 after box 2 was added, against the working tree on top of commit 9b369ac. Row counts, repealed rows excluded: covered 198, partial 9, missing 24, out of scope 149. A row is one article, one lid or a small group of leden with the same status, so the counts say how many rows have a status, not how much of the law they hold.

| Part | Covered | Partial | Missing | Out of scope |
|---|---|---|---|---|
| Hoofdstuk 2 | 19 | 1 | 1 | 15 |
| Eigen woning (3.1, afdeling 3.6 and 3.6a) | 37 | 3 | 1 | 22 |
| Box 2 (hoofdstuk 4) | 29 | 2 | 21 | 45 |
| Box 3 in 2026 (hoofdstuk 5) | 35 | 1 | 0 | 22 |
| Hoofdstuk 6 | 3 | 0 | 0 | 3 |
| Credits (hoofdstuk 8) | 20 | 2 | 0 | 3 |
| Hoofdstuk 10 and 10bis | 8 | 0 | 1 | 6 |
| Wfsv and Regeling Wfsv | 13 | 0 | 0 | 4 |
| Wet werkelijk rendement box 3 | 34 | 0 | 0 | 29 |

The first count was covered 131, partial 16, missing 24, out of scope 107. The second count, at commit 6bf386c after the gap-fill and the simplification, was covered 167, partial 7, missing 1, out of scope 107. What changed between them:
- Of the 40 rows that were partial or missing, 34 are now covered, 5 are still partial (2.17 lid 5 c, 3.112 lid 6, 5.31 lid 4 and 5, 8.14a lid 1 b, 8.19 lid 1), and 3.119d is split: lid 1 to 3 covered, lid 4 missing, lid 5 out of scope.
- Two rows went from covered to partial: 3.119e lid 5 and 3.120 lid 4. Their notes already said that the second sentence is left out, which is what partial means here.
- 10.1 and 10.6 went from out of scope to covered, because `Theorems/Indexatie.lean` now checks the printed 2026 amounts against them. 10.2 has its own row and stays out of scope.
- One row is new: Invoeringswet IB 2001 hoofdstuk 2 art. I onderdeel AN (old capital insurance). The repealed articles 10.3a, 10.4, 10.6a and 10.7a also got a row.

What box 2 changed after the second count:
- Hoofdstuk 4 has its own section, 97 rows.
- 2.12 and 2.17 lid 5 b went from out of scope to covered.
- 2.11a went from out of scope to two rows: lid 1-2 missing, lid 3-6 out of scope.
- 10.6ter lid 1 went from out of scope to missing. Its only reason was that box 2 was out of scope.
- All 24 missing rows but one (3.119d lid 4) are box 2 rules, each a few definitions. Most are about investment companies, options, instalments, bonus shares and death.

A covered row means the rule is a definition in its own module. It does not mean the whole assessment uses it: `Inkomstenbelasting` takes one taxpayer, a full-year main home with one owner, box 2 income before the persoonsgebonden aftrek, and box 3 wealth after exemptions and valuation, so the caller works out the box 2 benefits and gains and applies the box 3 exemptions, art. 5.24 and the partner splits before it, and the payout of art. 8.9 after it.

## Wet IB 2001 hoofdstuk 2

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 2.1 | out of scope | | Residence is a fact; the model assumes a resident for the whole year. | |
| 2.2 | out of scope | | Residence fiction for posted officials: facts, cross-border. | |
| 2.3 | covered | `Inkomstenbelasting.gecombineerdeInkomensheffing` | Three bases, each with its own tax. | |
| 2.4 lid 1-3 | covered | | Resident branch only; the non-resident branch (afdeling 7) is out of scope. | |
| 2.5, 2.6 | repealed | | | |
| 2.7 lid 1 first sentence | covered | `Inkomstenbelasting.gecombineerdeInkomensheffing` | | |
| 2.7 lid 1 second sentence | covered | `Heffingskortingen.verschuldigdeInkomstenbelasting` | No double-tax relief, so «na toepassing van regelingen» changes nothing. | |
| 2.7 lid 1 third sentence | out of scope | | Non-resident taxpayers. | |
| 2.7 lid 2 | out of scope | | Part-year residents; ministerial rules. | |
| 2.7 lid 3 | covered | `verschuldigdeInkomstenbelasting`, theorem `verschuldigd_som` | Offsets stop at nil (model choice). | |
| 2.8, 2.9 | out of scope | | Te conserveren inkomen, emigration. | |
| 2.10 lid 1 | covered | `Box1.belastingWerkEnWoning`, `tarief2026` | Kolom III as printed. | |
| 2.10 lid 2 | covered | `Box1.tariefsaanpassing`, `belastingBox1` | Signed belastbaar inkomen (model choice). | |
| 2.10 lid 3 a-e | covered | `GrondslagverminderendePosten`, `somGrondslagverminderendePosten` | Amounts of a to c are inputs (ondernemer rules are out of scope). A negative d counts as nil (model choice). | |
| 2.10a lid 1-3 | covered | `tarief2026Voor1946`, `tabel` | | |
| 2.11 | repealed | | | |
| 2.11a lid 1-2 | missing | | The box 2 loss credit of 4.53 lowers the box 1 tax, and the premie volksverzekeringen when both are in one assessment. The amount and the last year are there (`Box2.belastingkortingVerlies`, `Box2.laatsteJaarBelastingkorting`), but nothing takes the credit off the tax. | small |
| 2.11a lid 3-6 | out of scope | | Decision on the set-off: procedure. | |
| 2.12 | covered | `Box2.belastingAanmerkelijkBelang`, `Box2.p2026`, `Inkomstenbelasting.belastingAanmerkelijkBelang` | Kolom III as printed. An income of nil or less gives no tax (model choice). Non-residents (afdeling 7.3) are out of scope. | |
| 2.13 | covered | `Box3.belastingBox3` | | |
| 2.14 lid 1-2 | out of scope | `Box2.behoortTotAanmerkelijkBelang` | Which box an item belongs to: classification. For shares the definition says whether they are box 2 (see 4.6 to 4.11). | |
| 2.14 lid 3 a | covered | `Inkomstenbelasting.schuldEigenWoningInBox3`, `Aangifte.metSchuldEigenWoningInBox3` | Home debt that is not eigenwoningschuld moves to the box 3 debts and shares their € 3.800 threshold. The caller applies it before the assessment. The first group of onderdeel a (debts whose interest a specific rule excludes) stays an input in `vermogen.schulden`. | |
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
| 2.17 lid 5 c | partial | `toegerekendAanPartner` | The function multiplies any joint item by a share, but nothing applies it to the persoonsgebonden aftrek; `Inkomstenbelasting` has no partner and takes each person's own aftrek as input. | small |
| 2.17 lid 6 | out of scope | | Negative aftrek of an earlier partner: history. | |
| 2.17 lid 7-8 | out of scope | `Box3.Situatie` | The election and part-year partners are facts; `metPartner` covers «geacht wordt te hebben gehad». | |
| 2.17 lid 9 | out of scope | | Procedure. | |
| 2.18 | covered | `Inkomstenbelasting.verzamelinkomen` | Te conserveren inkomen set to nil. | |

## Wet IB 2001 art. 3.1 and afdeling 3.6 and 3.6a (eigen woning)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 3.1 lid 1 | covered | `Inkomstenbelasting.belastbaarInkomenWerkEnWoning` | Carried losses are an input. | |
| 3.1 lid 2 a-d, f, g, i | out of scope | `Aangifte.overigInkomenWerkEnWoning` | Other afdelingen; one input. | |
| 3.1 lid 2 e, h | covered | `EigenWoning.saldoEigenWoning`, `Inkomstenbelasting.saldoEigenWoning` | | |
| 3.1 lid 2 j | covered | `Inkomstenbelasting.persoonsgebondenAftrekBox1` | | |
| 3.110 | covered | `belastbareInkomsten`, `belastbareInkomstenEigenWoning` | | |
| 3.111 lid 1-6 | covered | `Woningsoort` | Which lid applies is a fact; each case maps to its 3.112 rule. | |
| 3.111 lid 7-11 | out of scope | | Who counts as a third party, one main home per couple, business use: facts. | |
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
| 3.119c lid 8-11 | out of scope | | Definitions, schedule passing on marriage or inheritance, delegation. | |
| 3.119d lid 1-3 | covered | `Aflossingsstand`, `schulddeelOpToetsmoment`, `nieuweEigenwoningschuld` | Amount and remaining months kept after a sale, reused later, rest kept. The order of the parts is a model choice (shortest term first). | |
| 3.119d lid 4 | missing | | A home debt taken on jointly with the partner: an aflossingsstand also counts as used as far as the partner used it for his share of that debt. Arithmetic on two persons; the module names it as left out. | small |
| 3.119d lid 5 | out of scope | | Decision on the aflossingsstand: procedure. | |
| 3.119e lid 1-4 | covered | `aflossingstoetsEindeJaar`, `behoortTotEigenwoningschuldPerJaar`, `aflossingsschemaNaBetalingsproblemen`, `aftrekbareRentePerJaar` | The excuses of lid 2 and 3 are Bool inputs. The order of the excuses, and a debt that left staying out for good, are model choices. Theorem `een_euro_boven_curve_klif`. | |
| 3.119e lid 5 | partial | `eigenwoningschuldOpToetsmomentBTotD` | The cut of the first sentence is there. The second sentence is not: no cut when lid 3 (payment postponement) applies and the home is sold before the fourth year is over. `schulddeelOpToetsmoment` always cuts. | small |
| 3.119e lid 6 | out of scope | | Delegation. | |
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
| 4.12a | missing | | Dividends an heir receives within 24 months of the death lower the verkrijgingsprijs instead of being taxed, up to the income that was taxed at the death. | small |
| 4.13 lid 1 a | out of scope | | Which companies the forfait applies to: facts. The amount is in 4.14. | |
| 4.13 lid 1 b-d | covered | `teruggaafBuitenReguliereVoordelen`, `teruggaafRegulierVoordeel` | The two conditions of onderdeel b are one Bool input. Not wired in. | |
| 4.13 lid 1 e, lid 2 | missing | | Bonus shares of a beleggingsinstelling: the nominal value minus what was paid in. The caller can add the amount to `Voordelen.reguliereVoordelen`. | small |
| 4.13 lid 1 f | covered | `fictiefRegulierVoordeel` | The amount follows 4.14a. Which debts count is the caller's. Not wired in. | |
| 4.13 lid 3 | covered | `Voordelen.reguliereVoordelen` | Fixes what the input holds: other shares issued to shareholders stay out of it. | |
| 4.13 lid 4-5 | out of scope | | Liability for the debts of a partnership: facts. | |
| 4.14 lid 1-3, 9 | missing | | The forfait for a vrijgestelde beleggingsinstelling or a foreign investment company: 6% of the value on 1 January, by whole months, minus the other benefits, at least nil. Lid 9 gives each holder a pro rata share when a Dutch company holds the shares. The 6% is not in `Box2.Parameters`. | small |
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
| 4.17a lid 1, 3-5, 7-12, 14-16 | out of scope | | Whether the roll-over at death applies and which assets are business assets (lid 8 c: from € 103.000 per asset): facts. Delegation. | |
| 4.17a lid 2, 6 | covered | `ondernemingsvermogen` | Business assets plus investments up to 5% of them. Lid 2 has no definition of its own: the untaxed part of the price is this amount. Both amounts are inputs, for the shares transferred. Not wired in. | |
| 4.17a lid 13 | missing | | The part of a claim from a sale of shares before 2010 that counts as business assets: V × O/T, at most O. | small |
| 4.17b | out of scope | | Division of the estate within two years: facts. Delegation. | |
| 4.17c lid 1, 4 | out of scope | | Whether the roll-over for a gift applies: facts. Delegation. | |
| 4.17c lid 2, 3 | covered | `nietVervreemdBijSchenking`, `ondernemingsvermogen` | From the leden that lid 3 refers to, the model has 4.17a lid 6. The others are facts. Not wired in. | |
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

## Wet IB 2001 hoofdstuk 5, box 3 in 2026

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 5.1 | covered | `Box3.belastbaarInkomenSparenEnBeleggen` | | |
| 5.2 lid 1 | covered | `voordeelUitSparenEnBeleggen`, `grondslagSparenEnBeleggen` | | |
| 5.2 lid 2 | covered | `rendement`, `effectiefRendementspercentage`; `p2026Wettekst`, `p2026WettekstPer20260101`, `p2026Voorlopig` | Final 2026 bank and debt rates are not set yet (10.6ter lid 2, 4); three parameter sets with their status. | |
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
| 5.31 lid 4, 5 | partial | `waardeVerhuurdeWoning`, `wozNaErfpacht` | Helpers exist and tests T72 and T73 combine them by hand, but no function applies the leegwaarderatio (with the rent at that moment) or the ground rent to the mid-year value of `waardeWoningOpTijdstip`. | small |
| 5.31a | covered | `werkelijkRendementUitvaartverzekering` | All or nothing, read like 5.10 a. Theorem `uitvaartverzekering_tegenbewijs_klif`. | |
| 5.31b | covered | `werkelijkRendementContantGeld`, `werkelijkRendementNaarRato` | A loss is left out pro rata too, as the text has no sign condition. | |
| 5.32 | covered | `werkelijkRendementGroeneBeleggingen` | | |
| 5.32a | covered | `werkelijkRendementKapitaalverzekering` | | |
| 5.33 | out of scope | | Part-year residence: only changes the dates of the inputs. | |
| 5.34 | out of scope | | Timing of regular benefits: input. | |
| 5.35, 5.36 | out of scope | | Penalty after a net annuity or net pension breach; rare. | |

## Wet IB 2001 hoofdstuk 6 (as far as it touches the three boxes)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 6.1 lid 1-4 | out of scope | `Aangifte.persoonsgebondenAftrek` | The amount, including earlier remainders, is an input. | |
| 6.2 lid 1 | covered | `Inkomstenbelasting.persoonsgebondenAftrekBox1` | | |
| 6.2 lid 2 | covered | `Box3.belastbaarInkomenSparenEnBeleggen` (`pgaNaBox1`), `Inkomstenbelasting.persoonsgebondenAftrekSparenEnBeleggen` | | |
| 6.2 lid 3 | covered | `Box2.persoonsgebondenAftrekBox2`, `persoonsgebondenAftrekAanmerkelijkBelang`, `inkomenAanmerkelijkBelangNaAftrek`, `verzamelinkomen` | Wired into the verzamelinkomen and the box 2 tax. | |
| 6.2 lid 4 | out of scope | | Te conserveren inkomen. | |
| 6.2 lid 5 | out of scope | | Order of items; matters only for which item carries forward, which the model does not track. | |

## Wet IB 2001 hoofdstuk 8 (credits)

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 8.1 lid 1 a | covered | `Parameters.tariefEersteSchijf`, theorem `jaar2026_consistent` | | |
| 8.1 lid 1 b | covered | `Inkomstenbelasting.gecombineerdeInkomensheffing`, `Box1.gecombineerdeHeffingBox1` | | |
| 8.1 lid 1 c | covered | `gecombineerdHeffingspercentage` | | |
| 8.1 lid 1 d | covered | `gecombineerdeHeffingskortingVoorMaximum` | | |
| 8.1 lid 1 e, lid 2 | covered | `Persoon.arbeidsinkomen` | Input. | |
| 8.2 | covered | `Kortingen`, `som`, `standaardheffingskorting` | | |
| 8.3-8.6 | covered | `heffingskortingInkomstenbelasting`, `heffingskortingAow`, `heffingskortingAnw`, `heffingskortingWlz` | Theorem `som_delen`. | |
| 8.7 | covered | `deelZonderAowDeel` | | |
| 8.8 | covered | `gecombineerdeHeffingskorting` | | |
| 8.9 lid 1-2 | covered | `verhogingMinstverdienendePartner`, `toetsniveau` | Toetsniveau reading (i) is a model choice. Not wired into `Inkomstenbelasting`. | |
| 8.9 lid 3 | covered | | Death rule folded into the Bool input. | |
| 8.9a | out of scope | | Non-premieplichtig taxpayers: cross-border. | |
| 8.10 | covered | `algemeneHeffingskorting` | | |
| 8.11 lid 1, lid 2 first sentence | covered | `arbeidskorting`, `arbeidskortingA/AB/ABC` | | |
| 8.11 lid 2 second sentence | out of scope | | Minimum equal to the wage-tax arbeidskorting: needs the payroll tables; owner's scope choice. | |
| 8.12, 8.13, 8.14, 8.14b, 8.15, 8.16, 8.18a, 8.20, 8.21 | repealed | | 8.22 never entered into force. | |
| 8.14a lid 1 a, c and lid 3 | covered | `iackRecht`, `lagerArbeidsinkomenDan` | | |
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

The 2026 figures are in the parameter sets as printed. `NlTax/Theorems/Indexatie.lean` checks them against the indexation rules, from the printed 2025 figures and the published factors. It is a consistency check: the law may or must start from unrounded figures of the year before, which are not published. The relations within 2026, which the first count checked by hand and the theorems now state:
- 10.2a: 49,50 − 37,56 = 11,94.
- 10.3 lid 6-8 with 10.5 lid 1, flooring to 0,05 percentage point: 0,4, 0,6 and 0,8 times 0,35 floor to 0,10, 0,20 and 0,25; 10/6 times 0,35 floors to 0,55; 1.350.000 × 0,35% = 4.725 and 1.350.000 × 0,55% = 7.425.
- 10.6b lid 2: 3.115 / (78.426 − 29.736) = 6,398% after rounding to three decimals.
- 10.7 lid 2, 3, 5: 996 / 11.965 = 8,324%; 4.304 / 13.880 = 31,009%; 385 / 19.747 = 1,950%.
- 10.6bis: 76 2/3 − 4,8 = 71,8667, printed as 71,867.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 10.1 | covered | `Theorems.Indexatie`: `indexatiefactor2026`, `grensEersteSchijf_2026`, `grensTweedeSchijf_2026`, `heffingskortingen_bedragen_2026`, `heffingvrijVermogen_2026`, `box3_vrijstellingen_2026` | Was out of scope. The printed 2026 amounts in the parameter sets are checked against the printed 2025 amounts times the factor. The rounding («nodig geachte afronding») is an observation, not a rule. The box 2 limit of 2.12 (€ 68.843) is not checked yet. | |
| 10.2 | out of scope | `tabelcorrectiefactor2026` | The factor comes from CBS price indices and is taken as printed. | |
| 10.2a | covered | `tariefsaanpassing_2026` | Theorem on both tables; also for 2025. | |
| 10.2b | out of scope | | Lijfrente. | |
| 10.3 lid 1-8 with 10.5 | covered | `naarBenedenOpVijfhonderdste`, `naarBenedenOpTienduizend`, `forfaitgrens_2026`, `forfait_lid6_7`, `forfait_vaste_bedragen`, `forfait_pct4_2026_iff` | Consistency with the printed figures only. Lid 3 starts from an unrounded percentage that is not published; the theorem says which unrounded values fit. | |
| 10.6 | covered | `kamerverhuurgrens_2026` | Was out of scope. € 6.633 is € 6.324 times the rent index factor, rounded up. | |
| 10.6b | covered | `ahk_afbouwpercentage_2026`, `minimumloonbedragen_2026` | | |
| 10.6bis | covered | `hillenpercentage`, `hillen_2026_rounded` | The printed 71,867% is rounded, which the article does not order. | |
| 10.6ter lid 1 | missing | | Sets the percentage of the forfait of 4.14 equal to the second percentage of 5.2 lid 2 (6% in 2026). Goes with 4.14 lid 1-3. | small |
| 10.6ter lid 2-4 | covered | `p2026Wettekst`, `p2026Voorlopig` | Status of each set in the docstring; the DNB-based formula itself is out of scope. | |
| 10.6ter lid 5 and further | out of scope | `rekenkundigOpTweeDecimalen` | Long-term return formulas from CBS and DNB series. Only the two decimals of lid 8 are checked. | |
| 10.7 | covered | `arbeidskorting_percentages_2026`, `minimumloonbedragen_2026`, `aftrekbedrag_10_7_lid7_2026` | | |
| 10.3a, 10.4, 10.6a, 10.7a | repealed | | | |
| 10.8-10.11 | out of scope | | Information duties, landed estates, BES assets, pension experiment. | |
| 10bis.1, 10bis.9, 10bis.10 | out of scope | | Bestaande eigenwoningschuld from before 2013. The 30-year limit cannot bite before 2031 (notes). | |
| 10bis.2-10bis.8, 10bis.11, 10bis.11a, 10bis.12 | out of scope | | KEW, SEW and BEW products from before 2013. `voordelenUitEigenWoning` says the 10bis.3 benefit is left out. The € 207.500 cap of 10bis.6 would be a small addition if ever wanted. | |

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
| Wfsv 11 lid 4 | out of scope | | No mid-year change in 2025 or 2026. | |
| Wfsv 12 lid 1, 3 | covered | `heffingskortingVolksverzekeringen` | | |
| Wfsv 12 lid 2 | out of scope | | Withholding. | |
| Regeling Wfsv 2.4 | covered | `premieInkomenDeeljaar` | | |
| Regeling Wfsv 2.5 | covered | `premieInkomenDeeljaar` | Day count is an input. | |
| Regeling Wfsv 2.6 | covered | `premiepercentage`, `afgerondOpHonderdstenNaarBeneden` | | |
| Regeling Wfsv 2.6a | covered | `premieplichtAowFractie` | Reading (a) by day; reading (b) kept as `premieplichtAowFractieMaandlezing`. | |
| Regeling Wfsv 2.7 | covered | `premieplichtAowFractie`, `premieInkomenDeeljaar` | | |

## Wet werkelijk rendement box 3 (adopted, not in force)

Article numbers as renumbered by 36 748 A with the novelle 37 053 A and Belastingplan 2027 art. LXIA, as listed in `notes/werkelijk-rendement.md`.

| Provision | Status | Model | Note | Effort |
|---|---|---|---|---|
| 2.13 (LXIA text) | covered | `tabel`, `belasting`, `tariefAangenomen` | Floor at nil for negative income is a model choice on an open question. | |
| 2.17 lid 2-3 (amended) | covered | `inkomenPartner`, `standaardAandeel`, `jaarPartners` | | |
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
| 5.56 d | covered | `contantGeldBezitting`, `BezittingenEnSchulden.metContantGeld`, `contantGeldBedragenArtVI2026` | Uses the 2026 amounts of 5.10 d; the amounts at the real start are not known. | |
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
| 36 748 art. VI, VII, IX | covered | `Parameters.startjaar` | | |

## Still open, by priority

1. 8.19 lid 1: `Inkomstenbelasting.persoon` never sets `groeneVrijstelling`, so the whole assessment gives a taxpayer with green investments no credit. The amount is computed in `Box3/Forfaitair.lean`. Small.
2. 2.11a lid 1-2: the whole assessment never takes the box 2 loss credit off the box 1 tax. The amount is computed in `Box2/AanmerkelijkBelang.lean`. Small.
3. 3.119e lid 5, second sentence: no cut of the debt when the lender allowed postponement (lid 3) and the home is sold before the fourth year is over. Small.
4. 3.119d lid 4: an aflossingsstand the partner used for the taxpayer's share of a joint debt. Small.
5. 3.112 lid 6: the assessment takes only a full-year main home with one owner. Small.
6. 2.17 lid 5 c: the split of the persoonsgebonden aftrek between partners. Small.
7. 5.31 lid 4 and 5: leegwaarderatio and ground rent on the mid-year value of a let home. Small.
8. 8.14a lid 1 b: the 156-day co-parenting test. Small.
9. 3.120 lid 4, second sentence: the rest of prepaid interest counts in the year of death. Small.
10. 4.14 lid 1-3 and 9, with 4.16 lid 7, 4.27 and 10.6ter lid 1: the forfait for shares in a vrijgestelde beleggingsinstelling or a foreign investment company. Small.
11. 4.45: prepaid interest on a loan for the shares. Small, as the functions for 3.120 can do the sum.
12. 4.28 and 4.29: a price in open instalments, and a later change of the price. Small.
13. 4.12a: dividends an heir receives within 24 months of the death. Small.
14. 4.49 lid 4, 4.53 lid 4 second sentence and 4.53 lid 5: box 2 losses and the loss credit when the taxpayer dies. Small.
15. 4.14a lid 7 and 4.14b lid 6: excessive borrowing through a partnership, and the maximum when fiscal partners start or stop during the year. Small.
16. 4.19 lid 1, second sentence: a sale of part of the rights in a share. Small.
17. 4.6 c-f: the 5% test on winstbewijzen, votes in a cooperative and stakes in other bodies. Small.
18. 4.30, 4.31 and 4.32: options. Small.
19. 4.13 lid 1 e and lid 2 with 4.26: bonus shares of a beleggingsinstelling. Small.
20. 4.24a and 4.34 lid 4-5, the geruisloze terugkeer. 4.33a, a written-down claim on the company. 4.17a lid 13, a claim from before 2010. Small and rare.

## Not checked

- Correctness of the existing definitions and their docstring quotes against the statute. I read the code only to see which lid each definition covers.
- Articles of the 2026-02-21 text other than 5.2 and 5.5. The module docstrings say the eigen-woning articles are unchanged; I did not diff all files. The files of hoofdstuk 4 are identical in both texts.
- The werkelijk-rendement articles outside the consolidated appendix of the notes (5.41, 5.43-5.53, 5.56, 5.59, 5.60, 5.68, 7.7, 10a.30). I classified them from the notes' description, not from the bill text.
- In the recount I re-checked the rows that were partial or missing, and the covered rows whose note names something left out. I did not re-check the other covered rows or the out-of-scope rows, beyond confirming that every definition or theorem named in the table still exists in the code.
- For box 2 I read every article of hoofdstuk 4 and the whole module, and set each status from the definitions and their article attributes. I did not check the arithmetic or run the proofs. Belastingplan 2019 art. XXXVI comes from the quote in the docstring of `volgorde`, not from the Staatsblad.
- The order of the box 2 items in the list above is my estimate of how often a rule matters, not a count from data.
