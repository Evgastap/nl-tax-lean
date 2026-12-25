"""Build docs/index.html, the web walkthrough of the theorems, from the Lean sources.

Usage: python3 scripts/walkthrough.py   (needs `lake` on PATH)

Everything on the page comes from the repo: theorem statements and docstrings are parsed from
NlTax/Theorems/*.lean, the marginal-rate chart is computed by the Lean model itself
(scripts/MarginalRates.lean), and the counts come from the build-time audit. The page has no
external assets.
"""
from __future__ import annotations

import csv
import html
import io
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "index.html"

# Order and wording of the sections. Files not listed here are appended at the end, except files that
# hold only lemmas (such as Loon2027), which get no section.
SECTIONS = [
    ("Tarief", "Box 1: the rate table and premiums",
     "Art. 2.10 and 2.10a Wet IB 2001 and the Wfsv premiums. The table is modelled exactly as "
     "printed, with its rounded kolom III amounts."),
    ("Heffingskortingen", "Tax credits",
     "Hoofdstuk 8 Wet IB 2001: the credits, their phase-outs, the split over tax and premiums "
     "and the cap of art. 8.8."),
    ("MarginaleDruk", "What an extra euro costs",
     "The whole assessment for one taxpayer: box 1 tax, premiums, box 3 and the credits "
     "together."),
    ("EigenWoning", "The own home",
     "Afdeling 3.6 and 3.6a: the eigenwoningforfait, the Hillen deduction, the rate cap on "
     "deductions and the annuity test."),
    ("Eigenwoningschuld", "Home debt over the years",
     "Art. 3.119a to 3.119e: the repayment curve across refinancing, the aflossingsstand, the "
     "eigenwoningreserve and what happens when a debt falls behind its curve."),
    ("Winst", "Profit from a business",
     "Afdeling 3.2: the hours test, the ondernemersaftrek, the MKB-winstvrijstelling and the "
     "investment deductions."),
    ("Inkomensvoorzieningen", "Annuity premiums and surrender",
     "Afdeling 3.7 and 3.8: the jaarruimte and reserveringsruimte, and what surrendering an "
     "annuity costs, with the revisierente of art. 30i AWR."),
    ("PersoonsgebondenAftrek", "Personal deductions",
     "Hoofdstuk 6: alimony, care costs and gifts, with their thresholds and maxima."),
    ("Verliezen", "Box 1 losses",
     "Afdeling 3.13: three years back, nine years forward, and what a loss is worth."),
    ("Toeslagen", "What a household keeps of one more euro, with toeslagen",
     "Zorgtoeslag, huurtoeslag, kindgebonden budget and kinderopvangtoeslag 2026 on top of the "
     "whole assessment, for three households, and the cliffs where one euro or one euro of "
     "savings loses a whole toeslag."),
    ("Samenwonen", "What two people lose or gain by living together",
     "Income tax and toeslagen of two adults apart and in one home, under the rules of 2026 and of "
     "2027. A whole year, wages only, no own home, no paid childcare, no savings unless a theorem "
     "names them, and both adults 21 or older and born in 1963 or later. What they save by sharing "
     "rent and living costs is not counted. The toeslag amounts of the first household were compared "
     "with the official calculator of Dienst Toeslagen. The income tax was not."),
    ("Tweeverdieners", "One wage or two",
     "A made-up couple, both 21 or older and born in 1963 or later, who are partners for the "
     "toeslagen and the income tax. They have only wages, no own home and no savings, and nothing "
     "changes during the year. How the split of one joint wage changes what is left, what a second earner keeps, "
     "and what one more working day leaves after the day nursery is paid."),
    ("Jaar2027", "What changes in 2027",
     "The new partner rule and the lower wealth limits of the toeslagen (Stb. 2026, 326). Then the "
     "same employee, 21 or older and under AOW age, with the same wage and rent in both years: "
     "income tax, toeslagen and what is left to spend. The last theorems show that the "
     "arbeidskorting never reaches its printed maximum, that the box 1 tax still drops a little "
     "where a new row of the table starts, and that in box 2 a whole euro more no longer lowers the "
     "tax. The income tax figures are those of Stb. 2026, 484 and 489 and Stcrt. 2026, 43889. The "
     "premiums and the toeslagen have regulations of their own, named in the modules."),
    ("Box2", "Box 2: aanmerkelijk belang",
     "Hoofdstuk 4 and art. 2.12 Wet IB 2001: the two-bracket rate as printed, the partner split "
     "of art. 2.17, the 5% line between box 2 and box 3, and loss set-off."),
    ("Box3", "Box 3 in 2026",
     "Hoofdstuk 5 as it applies to 2026: the deemed return and the tegenbewijsregeling of "
     "art. 5.25."),
    ("Box3Vrijstellingen", "Box 3 exemptions, arbitrage and valuation",
     "Art. 5.10, 5.13 and 5.24, and the valuation of let homes in the Uitvoeringsbesluit "
     "art. 17a and 17b."),
    ("WerkelijkRendement", "Box 3 under the Wet werkelijk rendement",
     "Published on 21 December 2026 (Stb. 2026, 488) and not in force. A royal decree sets the "
     "start year, and none was published by 24 December 2026; the government intends 2029."),
    ("WerkelijkRendementExtra", "Werkelijk rendement: partners, letting and smaller rules",
     "The partner split and loss carry-forward, the 90% letting rule of art. 5.15 and the cash "
     "exemption, under the published text."),
    ("Indexatie", "Do the printed 2026 and 2027 figures follow from the indexation rules?",
     "Hoofdstuk 10 fixes how many amounts are derived and rounded each year. These theorems check "
     "printed figures of 2026 and 2027 against those rules, so a typo in one of these figures fails "
     "the build."),
]

THEOREM_RE = re.compile(
    r"/--(?P<doc>(?:(?!/--).)*?)-/\s*(?:@\[[^\]]*\]\s*)*(?P<kind>theorem)\s+(?P<name>[^\s(:{\[]+)",
    re.S,
)

LET_RE = re.compile(r"\blet\b")


def statement_end(text: str, i: int) -> int:
    """Index of the `:=` that starts the proof: the first one outside all brackets and not of a `let`.

    A record in the statement, such as `{ vermogen := ⟨0, o, 0⟩ }`, contains `:=` too.
    """
    depth, in_let = 0, False
    while i < len(text) - 1:
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and LET_RE.match(text, i):
            in_let = True
        elif depth == 0 and text.startswith(":=", i):
            if not in_let:
                return i
            in_let = False
        i += 1
    return len(text)


def run_lean(rel: str) -> str:
    """Run `lake env lean <file>` in the repo and return stdout (raise on failure)."""
    lake = os.environ.get("LAKE", "lake")  # e.g. a wrapper that limits concurrent builds
    r = subprocess.run([lake, "env", "lean", rel], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"lean failed on {rel}:\n{r.stdout}\n{r.stderr}")
    return r.stdout


def esc(s: str) -> str:
    return html.escape(s, quote=True)


def inline(s: str) -> str:
    """Docstring text to HTML: escape, then `code` and **bold**."""
    s = esc(s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s)
    return s


def split_first_sentence(doc: str) -> tuple[str, str]:
    doc = " ".join(doc.split("\n\n")[0].split()) + "\n\n" + "\n\n".join(doc.split("\n\n")[1:])
    # The dot of "art.", "par." or "Stb." does not end a sentence.
    m = re.match(r"(.+?(?<!\bart)(?<!\bpar)(?<!\bStb)[.!?])(\s+|$)(.*)", doc.strip(), re.S)
    if not m:
        return doc.strip(), ""
    return m.group(1).strip(), m.group(3).strip()


def paragraphs(text: str) -> str:
    out = []
    for p in re.split(r"\n\s*\n", text.strip()):
        p = p.strip()
        if not p:
            continue
        lines = p.splitlines()
        if all(l.strip().startswith(("-", "*")) for l in lines):
            items = "".join(f"<li>{inline(l.strip()[1:].strip())}</li>" for l in lines)
            out.append(f"<ul>{items}</ul>")
        else:
            out.append(f"<p>{inline(' '.join(l.strip() for l in lines))}</p>")
    return "\n".join(out)


def parse_theorems(path: pathlib.Path) -> list[dict]:
    text = path.read_text(encoding="utf-8")
    items = []
    for m in THEOREM_RE.finditer(text):
        doc = m.group("doc").strip()
        end = statement_end(text, m.end())
        stmt = f"{m.group('kind')} {m.group('name')}{text[m.end():end]}".rstrip()
        line = text.count("\n", 0, m.start("kind")) + 1
        head, rest = split_first_sentence(doc)
        items.append({
            "name": m.group("name"), "line": line, "head": head, "rest": rest,
            "stmt": stmt,
        })
    return items


def chart_svg(rows: list[dict]) -> str:
    """Step chart of the marginal rate (%) against income (EUR), two series."""
    W, H = 960, 420
    L, R, T, B = 56, 132, 20, 48
    xmax, ymin, ymax = 160_000, 0.0, 60.0
    def X(v: float) -> float: return L + (W - L - R) * v / xmax
    def Y(v: float) -> float: return T + (H - T - B) * (1 - (v - ymin) / (ymax - ymin))
    parts = [f'<svg viewBox="0 0 {W} {H}" role="img" aria-labelledby="chart-title chart-desc" '
             f'class="chart">']
    parts.append('<title id="chart-title">Marginal rate on the next euro, 2026</title>')
    parts.append('<desc id="chart-desc">Step chart. Employee under AOW age: 0% at low incomes, '
                 '50.47% from 45,592 euro, a peak of 56.01% from 78,426 to 132,919 euro, then '
                 '49.50%. Pensioner over AOW age: peak of 55.75% between 46,002 and 59,782 euro.'
                 '</desc>')
    for v in range(0, 61, 10):
        parts.append(f'<line class="grid" x1="{L}" x2="{W - R}" y1="{Y(v):.1f}" y2="{Y(v):.1f}"/>')
        parts.append(f'<text class="tick" x="{L - 8}" y="{Y(v) + 4:.1f}" text-anchor="end">{v}%</text>')
    for v in range(0, xmax + 1, 20_000):
        label = "€0" if v == 0 else f"€{v // 1000}k"
        parts.append(f'<text class="tick" x="{X(v):.1f}" y="{H - B + 20}" text-anchor="middle">{label}</text>')
    parts.append(f'<line class="axis" x1="{L}" x2="{W - R}" y1="{Y(0):.1f}" y2="{Y(0):.1f}"/>')
    # top statutory rate, for reference
    parts.append(f'<line class="ref" x1="{L}" x2="{W - R}" y1="{Y(49.5):.1f}" y2="{Y(49.5):.1f}"/>')
    parts.append(f'<text class="ref-label" x="{L + 6}" y="{Y(49.5) - 6:.1f}">top rate in the table, 49.50%</text>')
    for key, cls in (("werknemer", "s1"), ("gepensioneerde", "s2")):
        pts = [(float(r["inkomen"]), 100 * float(r[key])) for r in rows if float(r["inkomen"]) <= xmax]
        d = [f"M{X(pts[0][0]):.1f},{Y(pts[0][1]):.1f}"]
        for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
            d.append(f"H{X(x1):.1f}V{Y(y1):.1f}")
        parts.append(f'<path class="line {cls}" d="{"".join(d)}"/>')
    lx = X(xmax) + 8
    last = rows[-1]
    parts.append(f'<text class="series-label s1" x="{lx:.1f}" y="{Y(100 * float(last["werknemer"])) - 8:.1f}">Employee</text>')
    parts.append(f'<text class="series-label s2" x="{lx:.1f}" y="{Y(100 * float(last["gepensioneerde"])) + 18:.1f}">Pensioner</text>')
    # annotations of the two peaks
    parts.append(f'<text class="note" x="{X(105_000):.1f}" y="{Y(56.01) - 10:.1f}" text-anchor="middle">56.01%</text>')
    parts.append(f'<text class="note" x="{X(52_900):.1f}" y="{Y(55.754) - 10:.1f}" text-anchor="middle">55.75%</text>')
    parts.append(f'<line class="hover-line" x1="0" x2="0" y1="{T}" y2="{H - B}" visibility="hidden"/>')
    parts.append(f'<rect class="hit" x="{L}" y="{T}" width="{W - L - R}" height="{H - T - B}"/>')
    parts.append("</svg>")
    return "".join(parts)


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(run_lean("scripts/MarginalRates.lean"))))
    audit = run_lean("scripts/AuditReport.lean")
    m = re.search(r"audit: (\d+) definitions all cited, (\d+) theorems", audit)
    n_defs, n_thms = (m.group(1), m.group(2)) if m else ("?", "?")
    tests_dir = ROOT / "NlTax" / "Tests"
    n_tests = sum(len(re.findall(r"^\s*(?:example|theorem)\b", p.read_text(encoding="utf-8"), re.M))
                  for p in tests_dir.glob("*.lean"))

    files = {p.stem: p for p in sorted((ROOT / "NlTax" / "Theorems").glob("*.lean"))}
    order = [s for s in SECTIONS if s[0] in files]
    order += [(k, k, "") for k in files if k not in {s[0] for s in SECTIONS}
              and parse_theorems(files[k])]
    sections_html, toc, n_listed = [], [], 0
    for key, title, intro in order:
        thms = parse_theorems(files[key])
        n_listed += len(thms)
        anchor = key.lower()
        toc.append(f'<li><a href="#{anchor}">{esc(title)}</a> <span class="count">{len(thms)}</span></li>')
        entries = []
        for t in thms:
            loc = f"NlTax/Theorems/{esc(files[key].name)}, line {t['line']}"
            src = f'<a href="../NlTax/Theorems/{esc(files[key].name)}#L{t["line"]}">{loc}</a>'
            entries.append(f"""
<article class="thm" id="{esc(t['name'])}">
  <h3>{inline(t['head'])}</h3>
  {paragraphs(t['rest'])}
  <p class="meta">{src}</p>
  <details><summary>Lean statement <code>{esc(t['name'])}</code></summary><pre><code>{esc(t['stmt'])}</code></pre></details>
</article>""")
        sections_html.append(f"""
<section class="box" id="{anchor}">
  <h2>{esc(title)}</h2>
  <p class="intro">{esc(intro)}</p>
  {''.join(entries)}
</section>""")

    table_rows = "".join(
        f"<tr><td>€{int(r['inkomen']):,}</td><td>{100 * float(r['werknemer']):.2f}%</td>"
        f"<td>{100 * float(r['gepensioneerde']):.2f}%</td></tr>"
        for r in rows if int(r["inkomen"]) % 5000 == 37 and int(r["inkomen"]) <= 160_037)
    data_json = json.dumps([[float(r["inkomen"]), float(r["werknemer"]), float(r["gepensioneerde"])]
                            for r in rows if float(r["inkomen"]) <= 160_000])

    page = TEMPLATE.format(
        chart=chart_svg(rows), table_rows=table_rows, data=data_json,
        sections="".join(sections_html), toc="".join(toc),
        n_defs=n_defs, n_thms=n_thms, n_tests=n_tests, n_listed=n_listed,
    )
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(page, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)}: {n_listed} theorems, {len(rows)} chart points")


TEMPLATE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>nl-tax-lean: Dutch income tax and toeslagen in Lean 4</title>
<meta name="description" content="Machine-checked theorems about Dutch income tax (boxes 1, 2 and 3) and the toeslagen for 2026 and 2027, each in plain English next to its Lean 4 statement. Nearly all name the articles of law they rest on.">
<style>
:root {{
  color-scheme: light;
  --paper: #f6f7f4; --ink: #182033; --ink-2: #545c6e; --rule: #d3d7de; --code-bg: #eceee9;
  --s1: #257de0; --s2: #f47230; --mark: #1d6b45;
  --serif: Charter, "Bitstream Charter", "Sitka Text", Cambria, "Iowan Old Style", Georgia, serif;
  --mono: ui-monospace, "SF Mono", "JetBrains Mono", "Cascadia Mono", Menlo, Consolas, monospace;
}}
@media (prefers-color-scheme: dark) {{
  :root:where(:not([data-theme="light"])) {{ color-scheme: dark; --paper: #131823; --ink: #e7eaf0;
    --ink-2: #a2aabb; --rule: #2b3345; --code-bg: #1b2130; --s1: #338ced; --s2: #e76624; --mark: #5fc28f; }}
}}
:root[data-theme="dark"] {{ color-scheme: dark; --paper: #131823; --ink: #e7eaf0; --ink-2: #a2aabb;
  --rule: #2b3345; --code-bg: #1b2130; --s1: #338ced; --s2: #e76624; --mark: #5fc28f; }}
* {{ box-sizing: border-box; }}
html {{ background: var(--paper); color: var(--ink); }}
body {{ margin: 0; font: 18px/1.6 var(--serif); font-variant-numeric: tabular-nums lining-nums; }}
a {{ color: inherit; text-decoration-thickness: 1px; text-underline-offset: 3px; }}
a:focus-visible, summary:focus-visible {{ outline: 2px solid var(--s1); outline-offset: 3px; }}
code, pre {{ font-family: var(--mono); font-size: 0.82em; }}
p code, li code, h3 code {{ background: var(--code-bg); padding: 0.05em 0.3em; border-radius: 3px; }}
.wrap {{ max-width: 46rem; margin: 0 auto; padding: 0 1.25rem; }}
.wide {{ max-width: 64rem; margin: 0 auto; padding: 0 1.25rem; }}
header {{ padding: 4.5rem 0 1.5rem; }}
.kicker {{ font-size: 1rem; color: var(--ink-2); margin: 0 0 1.25rem; }}
h1 {{ font-size: clamp(2.1rem, 5vw, 3.4rem); line-height: 1.08; letter-spacing: -0.015em;
  font-weight: 700; margin: 0 0 1.25rem; max-width: 20ch; }}
.lede {{ font-size: 1.2rem; line-height: 1.55; max-width: 38rem; margin: 0; }}
figure {{ margin: 2.5rem 0 1rem; }}
.chart {{ width: 100%; height: auto; display: block; }}
.chart .grid {{ stroke: var(--rule); stroke-width: 1; }}
.chart .axis {{ stroke: var(--ink-2); stroke-width: 1; }}
.chart .tick {{ fill: var(--ink-2); font: 13px var(--serif); }}
.chart .ref {{ stroke: var(--ink-2); stroke-width: 1; stroke-dasharray: 3 4; }}
.chart .ref-label {{ fill: var(--ink-2); font: italic 13px var(--serif); }}
.chart .line {{ fill: none; stroke-width: 2; stroke-linejoin: round; }}
.chart .line.s1 {{ stroke: var(--s1); }} .chart .line.s2 {{ stroke: var(--s2); }}
.chart .series-label {{ font: 600 14px var(--serif); fill: var(--ink); }}
.chart .note {{ font: 700 15px var(--serif); fill: var(--ink); }}
.chart .hover-line {{ stroke: var(--ink-2); stroke-width: 1; }}
.chart .hit {{ fill: transparent; }}
.key {{ display: inline-block; width: 1.1em; height: 2px; vertical-align: middle; margin-right: 0.35em; }}
figcaption {{ font-size: 0.95rem; color: var(--ink-2); max-width: 46rem; margin-top: 0.75rem; }}
.tip {{ position: fixed; pointer-events: none; background: var(--paper); border: 1px solid var(--rule);
  padding: 0.4rem 0.6rem; font-size: 0.9rem; line-height: 1.4; border-radius: 4px; display: none; }}
details.data {{ margin: 0.75rem 0 0; font-size: 0.95rem; }}
details.data table {{ border-collapse: collapse; margin-top: 0.5rem; }}
details.data td, details.data th {{ padding: 0.15rem 1.25rem 0.15rem 0; text-align: right; }}
.facts {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(11rem, 1fr)); gap: 1.25rem 2rem;
  padding: 1.5rem 0; margin: 2rem 0; border-top: 1px solid var(--rule); border-bottom: 1px solid var(--rule); }}
.facts p {{ margin: 0; font-size: 0.95rem; color: var(--ink-2); }}
.facts strong {{ display: block; font-size: 1.6rem; color: var(--ink); line-height: 1.2; }}
h2 {{ font-size: 1.75rem; line-height: 1.2; margin: 3.5rem 0 0.5rem; letter-spacing: -0.01em; }}
.intro {{ color: var(--ink-2); margin: 0 0 1.5rem; }}
.how ol {{ padding-left: 1.2rem; }} .how li {{ margin: 0.4rem 0; }}
nav ul {{ list-style: none; padding: 0; margin: 1rem 0 0; columns: 2; column-gap: 2rem; }}
nav li {{ margin: 0.25rem 0; break-inside: avoid; }}
.count {{ color: var(--ink-2); font-size: 0.9rem; }}
.box {{ border-top: 3px solid var(--ink); margin-top: 3rem; }}
.thm {{ padding: 1.25rem 0 1.25rem 1.1rem; border-left: 2px solid var(--rule); margin: 0 0 1.25rem; }}
.thm h3 {{ font-size: 1.15rem; line-height: 1.4; margin: 0 0 0.5rem; }}
.thm h3::before {{ content: "\\2713"; color: var(--mark); font-weight: 700; margin-right: 0.5rem;
  font-family: var(--mono); }}
.thm p {{ margin: 0.5rem 0; }}
.thm .meta {{ font-size: 0.9rem; color: var(--ink-2); }}
.thm summary {{ cursor: pointer; font-size: 0.95rem; color: var(--ink-2); margin-top: 0.5rem; }}
.thm pre {{ background: var(--code-bg); padding: 0.9rem 1rem; overflow-x: auto; line-height: 1.5;
  border-radius: 4px; white-space: pre; }}
footer {{ margin: 4rem 0 3rem; padding-top: 1.5rem; border-top: 1px solid var(--rule);
  color: var(--ink-2); font-size: 0.95rem; }}
@media (max-width: 40rem) {{ body {{ font-size: 17px; }} header {{ padding-top: 2.5rem; }}
  nav ul {{ columns: 1; }} .chart .tick {{ font-size: 16px; }} }}
@media (prefers-reduced-motion: reduce) {{ * {{ scroll-behavior: auto; }} }}
</style>
</head>
<body>
<header class="wrap">
  <p class="kicker">nl-tax-lean. Wet inkomstenbelasting 2001, tax years 2026 and 2027, in Lean 4.</p>
  <h1>In 2026 an employee earning €80,000 keeps 44 cents of the next euro.</h1>
  <p class="lede">The 2026 table's top rate is 49.50%, but the arbeidskorting is still being phased out above
  €78,426, so an employee under AOW age with a wage between €78,426 and €132,919 pays 56.01% on each
  extra euro in 2026. This page lists the {n_listed} theorems in <code>NlTax/Theorems</code>. Each is proved
  about a model of the statute, and Lean's kernel checked every proof. Every definition in the model
  cites its article or is marked as a modelling choice.</p>
</header>

<figure class="wide">
  {chart}
  <figcaption>
    <span class="key" style="background:var(--s1)"></span>Employee under AOW age, wage only.
    <span class="key" style="background:var(--s2)"></span>Pensioner over AOW age, pension only.
    Income tax plus premiums minus credits, 2026, computed by the Lean model. Not visible at this scale:
    a 40-cent window just above €11,965 where the employee's rate is −3.58%, and drops of €0.52 and €0.35
    in the tax itself at €38,883 and €78,426.
    <details class="data"><summary>Table of the plotted values</summary>
      <table><thead><tr><th>Income</th><th>Employee</th><th>Pensioner</th></tr></thead>
      <tbody>{table_rows}</tbody></table></details>
  </figcaption>
</figure>
<div class="tip" role="status" aria-live="polite"></div>

<main class="wrap">
  <div class="facts">
    <p><strong>{n_thms}</strong>theorems and lemmas, no <code>sorry</code>, standard axioms only</p>
    <p><strong>{n_defs}</strong>definitions and fields, each citing an article or marked as a modelling choice</p>
    <p><strong>{n_tests}</strong>tests against official worked examples, court cases, published tables and our own arithmetic from the statute</p>
  </div>

  <section class="how">
    <h2>How to read this</h2>
    <ol>
      <li>Each definition in the model carries <code>@[artikel "Wet IB 2001" "8.11 lid 2"]</code>, or
      <code>@[modelkeuze "…"]</code> where it encodes no provision: a helper, or a choice the law leaves
      open. The build fails if both are missing.</li>
      <li>Official examples (Belastingdienst, explanatory memoranda) and published tables are tests.
      Where an official figure does not match the statute, the test records the gap, and the cause
      where one was found, instead of forcing a match.</li>
      <li>The theorems below hold for the model. The sentence at the top of each one says what it means for
      a taxpayer; the text under it gives the exact claim and, for nearly all of them, the articles it
      rests on. Amounts are those of 2026, unless the theorem or its section names another year.</li>
      <li>Amounts are exact fractions. We found no rule in the law that rounds income, tax, premiums or
      credits in an assessment, so the model rounds only the AOW-year premium percentage, as Regeling
      Wfsv art. 2.6 orders. Where a theorem rounds, it says so.</li>
    </ol>
    <nav aria-label="Sections"><ul>{toc}</ul></nav>
  </section>

  {sections}

  <footer>
    <p>{n_listed} theorems listed. Generated from the Lean sources by <code>scripts/walkthrough.py</code>.
    The README lists where the model departs from the law. This is not tax advice, and the
    Wet werkelijk rendement box 3 is published but not in force.</p>
  </footer>
</main>
<script>
(() => {{
  const data = {data};
  const svg = document.querySelector('.chart'); const hit = svg.querySelector('.hit');
  const line = svg.querySelector('.hover-line'); const tip = document.querySelector('.tip');
  const vb = svg.viewBox.baseVal; const L = 56, R = 132, xmax = 160000;
  const fmt = v => (100 * v).toFixed(2) + '%';
  function show(evt) {{
    const pt = svg.createSVGPoint(); pt.x = evt.clientX; pt.y = evt.clientY;
    const p = pt.matrixTransform(svg.getScreenCTM().inverse());
    const inc = (p.x - L) / (vb.width - L - R) * xmax;
    let best = data[0];
    for (const d of data) if (Math.abs(d[0] - inc) < Math.abs(best[0] - inc)) best = d;
    const x = L + (vb.width - L - R) * best[0] / xmax;
    line.setAttribute('x1', x); line.setAttribute('x2', x); line.setAttribute('visibility', 'visible');
    tip.innerHTML = '€' + Math.round(best[0]).toLocaleString('en') + '<br>Employee ' + fmt(best[1]) +
      '<br>Pensioner ' + fmt(best[2]);
    tip.style.display = 'block';
    tip.style.left = Math.min(evt.clientX + 14, innerWidth - 170) + 'px'; tip.style.top = (evt.clientY + 14) + 'px';
  }}
  hit.addEventListener('pointermove', show);
  hit.addEventListener('pointerleave', () => {{ tip.style.display = 'none'; line.setAttribute('visibility', 'hidden'); }});
}})();
</script>
</body>
</html>
"""

if __name__ == "__main__":
    main()
