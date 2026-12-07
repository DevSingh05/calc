# Longer searches on two OEIS positivity conjectures

Leads from a sweep of Zhi-Wei Sun-type conjectures ("a(n) > 0 for all n"), where the minimum of
a(n) was still small at the end of a first search. Nothing is claimed from these runs unless a
zero is found and then re-checked by an independent program.

| Program | Sequence | Usage |
|---|---|---|
| `a352356w.c` | [A352356](https://oeis.org/A352356): 12n+5 = 2x²+5y²+9z²+xyz | `./a352356w n0 n1` checks the window n0..n1, prints zeros and the minimum |
| `a304689.c` | [A304689](https://oeis.org/A304689): n − F(k)F(k+1) positive squarefree | `./a304689 N` checks n = 1..N (needs N/8 bytes of memory) |

Run on GitHub Actions by `.github/workflows/leads.yml`.
