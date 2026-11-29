"""Independent check: columns h_1..h_n over F_q (q prime or 4) form a perfect 2-burst-correcting
parity-check matrix iff the syndromes a*h_i and a*h_i + b*h_{i+1} (a, b nonzero) are pairwise
distinct and are all q^r - 1 nonzero vectors. Usage: check.py q < file containing a COLUMNS line."""
import sys, ast
q = int(sys.argv[1])
cols = None
for line in sys.stdin:
    if line.startswith("COLUMNS"):
        cols = ast.literal_eval(line[len("COLUMNS"):].strip())
r = len(cols[0])
if q == 4:
    A = lambda a, b: a ^ b
    T = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    Mu = lambda a, b: T[a][b]
else:
    A = lambda a, b: (a + b) % q
    Mu = lambda a, b: (a * b) % q
seen = set(); total = 0
for i, h in enumerate(cols):
    for a in range(1, q):
        s = tuple(Mu(a, x) for x in h); seen.add(s); total += 1
        if i + 1 < len(cols):
            for b in range(1, q):
                s2 = tuple(A(x, Mu(b, y)) for x, y in zip(s, cols[i + 1])); seen.add(s2); total += 1
zero = tuple([0] * r)
ok = total == len(seen) == q ** r - 1 and zero not in seen
print(f"q={q} r={r} n={len(cols)}: {total} syndromes, {len(seen)} distinct, need {q**r-1}: {'PERFECT' if ok else 'NOT perfect'}")
