import re, sys
t = sys.stdin.read()
errs = [l for l in t.split('\n') if 'error' in l or 'warning' in l]
t2 = re.sub(r'\n ', ' ', t)
ok = {'propext', 'Classical.choice', 'Quot.sound'}
n = 0; bad = []
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", t2):
    n += 1
    ax = {a.strip() for a in m.group(2).split(',')}
    if not ax <= ok: bad.append((m.group(1), sorted(ax)))
noax = re.findall(r"'([^']+)' does not depend on any axioms", t2)
print(f"{n + len(noax)} results audited ({len(noax)} with no axioms); offending: {bad}; errors/warnings: {errs}")
sys.exit(1 if bad or errs else 0)
