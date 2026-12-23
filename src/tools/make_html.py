#!/usr/bin/env python3
"""Build the web version: every module with clickable names, and a front page.

    python3 src/tools/make_html.py [--agda agda] [--out html]

Run check_all.py first: this only loads what has been checked.  The front page
lists the folders in reading order, with their guides.
"""
import argparse, glob, html, os, re, shutil, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('--agda', default='agda'); ap.add_argument('--out', default=os.path.join(ROOT, 'html'))
ap.add_argument('--index-only', action='store_true', help='write the front page and nothing else')
A = ap.parse_args(); OUT = os.path.abspath(A.out); SRC = os.path.join(ROOT, 'src')
os.makedirs(OUT, exist_ok=True)
if not A.index_only:
    agda = shutil.which(os.path.expanduser(A.agda)) or sys.exit(f'{A.agda}: not found')
    subprocess.run([agda, '+RTS', '-M24G', '-RTS', '--html', f'--html-dir={OUT}', 'EverythingMeta.agda'], cwd=SRC,
                   check=True, stdout=subprocess.DEVNULL)

def inline(s):
    s = html.escape(s, quote=False)
    s = re.sub(r'\[`([^`]+)`\]\(([^)]+)\.agda\)', lambda m: f'<a href="{m.group(2)}.html"><code>{m.group(1)}</code></a>', s)
    s = re.sub(r'\[`([^`]+)`\]\(([^)]+)/README\.md\)', lambda m: f'<a href="#{m.group(2)}"><code>{m.group(1)}</code></a>', s)
    s = re.sub(r'`([^`]+)`', r'<code>\1</code>', s)
    s = re.sub(r'(?<=\w)_\{([^}]+)\}', r'<sub>\1</sub>', s)
    return re.sub(r'\*\*([^*]+)\*\*', r'<strong>\1</strong>', s)

def guide(folder):
    """One folder's README.md, as a section of the front page."""
    dots = 'Cayley.' + folder.replace('/', '.') + '.'
    out, table, para = [], False, []
    def flush():
        if para: out.append('<p>' + inline(' '.join(para)) + '</p>'); para.clear()
    for l in open(os.path.join(SRC, 'Cayley', folder, 'README.md'), encoding='utf8').read().split('\n')[1:]:
        l = re.sub(r'\]\((\w[\w₀-₉]*)\.agda\)', lambda m: f']({dots}{m.group(1)}.agda)', l)
        l = re.sub(r'\]\((\w+)/README\.md\)', lambda m: f']({folder}/{m.group(1)}/README.md)', l)
        if l.startswith('|'):
            flush()
            if re.fullmatch(r'\|[-|\s]*\|', l): continue
            if not table: out.append('<table>'); table = True
            cells = [c.strip() for c in re.split(r'(?<!\\)\|', l)[1:-1]]
            out.append('<tr>' + ''.join('<td>' + inline(c.replace('\\|', '|')) + '</td>' for c in cells) + '</tr>')
            continue
        if table: out.append('</table>'); table = False
        if l.strip(): para.append(l.strip())
        else: flush()
    flush()
    if table: out.append('</table>')
    n = min(6, 2 + folder.count('/'))
    return f'<section><h{n} id="{folder}">{folder}</h{n}>\n' + '\n'.join(out) + '\n</section>'

def tree(folder):
    """A folder, then its subfolders, in the order that its guide gives."""
    sub = re.findall(r'\]\((\w+)/README\.md\)', open(os.path.join(SRC, 'Cayley', folder, 'README.md'), encoding='utf8').read())
    return [folder] + [g for s in dict.fromkeys(sub) for g in tree(f'{folder}/{s}')]
top = re.findall(r'\]\(src/Cayley/(\w+)/README\.md\)', open(os.path.join(ROOT, 'README.md'), encoding='utf8').read())
folders = [g for f in dict.fromkeys(top) for g in tree(f)]
page = '''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Coherence from Cayley: the Agda formalisation</title>
<style>
:root { color-scheme: light dark; --rule: #8884; --link: light-dark(#1a4f8b, #8ab4f8); }
body { font: 17px/1.55 Georgia, 'Times New Roman', serif; max-width: 46rem; margin: 2.5rem auto; padding: 0 1.2rem; }
h1 { font-size: 1.7rem; line-height: 1.25; } h2 { margin-top: 3rem; border-top: 1px solid var(--rule); padding-top: 1.4rem; }
h3, h4 { margin-top: 2.2rem; } code { font: .86em/1.4 ui-monospace, Menlo, Consolas, monospace; } a { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; } table { border-collapse: collapse; width: 100%; }
td { vertical-align: top; padding: .32rem .8rem .32rem 0; border-bottom: 1px solid var(--rule); } td:first-child { white-space: nowrap; }
@media (max-width: 36rem) { td { display: block; border: 0; padding: .1rem 0; } td:last-child { border-bottom: 1px solid var(--rule); padding-bottom: .5rem; } }
</style></head><body>
<h1>Coherence from Cayley: the Agda formalisation</h1>
<p>Every module of the development, with clickable names. Start with
<a href="Cayley.Theorems.html"><code>Theorems</code></a>, which writes out every formalised theorem of the paper, or with
the two main results: <a href="Cayley.Correctness.Main.html">correctness at every level</a> and
<a href="Cayley.Comparison.Main.html">the comparison of semi-simplicial types</a>.</p>
<p>The folders are in reading order: a module uses only modules from its own folder and from the folders above it, except
that a folder&rsquo;s <code>Main</code>, its main result, comes after the folder&rsquo;s subfolders.</p>
''' + '\n'.join(guide(f) for f in folders) + '\n</body></html>\n'
open(os.path.join(OUT, 'index.html'), 'w', encoding='utf8').write(page)
print(len(folders), 'folders on the front page;', len(glob.glob(OUT + '/*.html')) - 1, 'modules')
