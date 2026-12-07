# Results

| n | a(n) | unique prime pair | how checked |
|---|---|---|---|
| 10 | 315801084250730 | 4346029² + 17231167² | search; brute-force check.c |
| 11 | 9312124357423810 | 3² + 96499349² | search; brute-force check.c |
| 12 | 82200229991440194010 | 3² + 9066434249² | Actions run 47747389362 (all 96 slices of (4.6·10¹⁹, 10²¹] complete; the first slice has no valid m); check.c finds exactly one prime pair; sympy gives 12 distinct prime factors 2·5·13·17·29·37·41·97·173·193·281·929 |

The coverage below 4.6·10¹⁹ comes from earlier local runs (three consecutive slices whose candidate
counts add up to the full count up to 4.6·10¹⁹). All three terms are ≡ 0 (mod 10), consistent with
the conjecture in the entry.
