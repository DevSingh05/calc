# A215174: search for a(12)

[A215174](https://oeis.org/A215174): a(n) is the least number m with exactly n distinct prime divisors that is
p^2 + q^2 with p <= q primes in exactly one way (a term of A214723). The entry conjectures a(n) == 0 (mod 10)
for n >= 3. Known: a(3..9) from the OEIS; a(10) = 315801084250730 and a(11) = 9312124357423810 from this
program; a(12) > 4.6e19 (no valid m up to there).

## Method (`a215174.c`, 128-bit)

For n >= 3 a valid m is either
1. m = 2k with k odd, every prime of k == 1 (mod 4), omega(k) = n-1 (p, q odd and distinct), or
2. m = 4 + q^2 odd, every prime of m == 1 (mod 4), omega(m) = n (then the pair is automatically unique).

The program enumerates every such candidate in (LO, HI] by depth-first search over prime powers. For type 1 it
builds all 2^(n-2) primitive representations k = u^2 + v^2 from the Gaussian factors, and counts those with
|u+v| and |u-v| both prime (deterministic Miller-Rabin below 2^64); m is valid when the count is exactly 1.

    cc -O2 -o a215174 a215174.c -lm
    ./a215174 12 HI LO          # tests every candidate m with LO < m <= HI
    ./a215174 12 HI LO count    # only counts the candidates (seconds), to size slices

Output: one `VALID m=... mod10=...` line per valid m as soon as it is found (not in increasing order), a
summary line with the least valid m of the slice, and finally `SLICE COMPLETE LO HI`. A slice without that
last line did not finish and proves nothing about its range. The prime table goes to 2e7, enough for
HI <= 4e22 at n = 12 (the program stops with an error if it is too small).

Sanity check: `./a215174 n HI` for n = 3..11 reproduces 130, 6890, 254930, 3352570, 683351890, 45139676530,
2744959126130, 315801084250730, 9312124357423810.

## Workflow (`.github/workflows/a215174.yml`)

Inputs `n`, `lo`, `hi`, `slices`. The range (lo, hi] is cut into contiguous slices of roughly equal work
(boundaries equally spaced in m^1.6, which fits the candidate counts for n = 12 up to 1e21), one job each,
12 at a time. Each job uploads `out.txt` even when cancelled or timed out.

Cost for n = 12: about 0.4 ms per candidate on an Apple M-series core; (4.6e19, 1e21] holds 6.3e8 candidates.

## Reading the results

- a(12) is the LEAST valid m. A `VALID` line is a(12) only if it is the least one of its slice, that slice is
  complete, and every earlier slice down to 4.6e19 printed `SLICE COMPLETE` with no `VALID` line.
- The mod 10 conjecture is refuted by a(12) not ending in 0 only under the same condition: every smaller
  candidate must have been ruled out.
- Re-check any hit independently before believing it: `cc -O2 -o check check.c -lm && ./check m` factorises m by
  trial division and lists every x <= y with x^2 + y^2 = m by brute force over x (no Gaussian integers; minutes
  for m near 1e20). The hit stands if omega = n and exactly one pair is prime; confirm the two primes with a
  second tool (for example sympy `isprime`). `check` does not prove minimality, only the slice logs do.
