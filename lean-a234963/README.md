# Sun's conjecture in OEIS A234963 is false at n = 28113

[OEIS A234963](https://oeis.org/A234963) (Zhi-Wei Sun, January 2014) defines, with σ the sum of
divisors and φ Euler's totient function,

> a(n) = the number of ways to write n = k + m with k > 0 and m > 2 such that
> C(2σ(k) + φ(m), σ(k) + φ(m)/2) − 1 is prime,

and conjectures a(n) > 0 for all n ≥ 180.

**It fails at n = 28113**: the number C(2σ(k) + φ(28113−k), σ(k) + φ(28113−k)/2) − 1 is composite
for every k from 1 to 28110.

## Status

**The Lean proof is written but not yet fully checked.** The last step, `Main.lean`, needs all 52
files of Fermat tests, and only some of them have been built so far.

| Part | Status |
|---|---|
| σ and φ tables equal Mathlib's definitions (`TableSpec`) | built locally, kernel-checked |
| Every k leads to a listed N (`Cover`) | built locally, kernel-checked |
| 10173 prime factors (`FactorsAll`) | built locally, kernel-checked |
| Fermat tests, `Seg000`–`Seg016` (17 of 52 files) | built locally, kernel-checked |
| Fermat tests, `Seg017`–`Seg051` (35 files) | not yet built |
| `Main.lean` (the theorem and `#print axioms`) | not yet built |

A full rebuild of every file on GitHub Actions is in progress (`.github/workflows/lean_a234963.yml` in this repo).

So at this point the counterexample rests on the computer search (see "Independent check" below),
and on Lean for every part except the Fermat tests that are still to be built. No claim of a
complete kernel-checked proof is made until `lake build` has finished on everything.

## Reading the proof

Three files are written by hand. Start with them:

| File | What it is |
|---|---|
| [`OeisA234963/Main.lean`](OeisA234963/Main.lean) | The theorem |
| [`OeisA234963/Checker.lean`](OeisA234963/Checker.lean) | A compositeness checker that the Lean kernel can run, with its soundness proofs |
| [`OeisA234963/Sanity.lean`](OeisA234963/Sanity.lean) | Checks that the checker refuses primes and wrong data |

Everything in [`OeisA234963/Generated/`](OeisA234963/Generated) is produced by
`scripts/gen_lean.py`: the tables, the reasons, and the checker applied to them.

```lean
theorem conjecture_false :
    ¬ ∀ n : ℕ, 180 ≤ n → ∃ k m : ℕ, 0 < k ∧ 2 < m ∧ k + m = n ∧
      (Nat.choose (2 * (∑ d ∈ k.divisors, d) + Nat.totient m)
        ((∑ d ∈ k.divisors, d) + Nat.totient m / 2) - 1).Prime
```

`Main.lean` also proves `not_main : ¬ ∀ n, 180 ≤ n → 0 < a n`, with `a` defined by `Set.ncard` as
in the statement file of [Left to Solve](https://lefttosolve.com/p/oeis-a234963).

### How the proof works

With N = σ(k) + φ(m)/2 the number is B = C(2N, N) − 1, so it depends only on N. The 28110 values
of k give 16137 distinct N, from 3272 to 112450; the largest B has 224,891 bits. Each N gets a
reason why B is composite:

- **A prime factor** p below 3·10⁶, for 10173 of the N (63%). The kernel computes C(2N, N) by the
  recurrence C(2n+2, n+1) = C(2n, n) · 2(2n+1)/(n+1), carried from one N to the next, and checks
  one division.
- **A failed Fermat test**, for the other 5964: 2^(B−1) ≢ 1 (mod B), so B is not prime by
  Fermat's little theorem (from Mathlib). No factor of these B is known. The kernel does the
  whole modular exponentiation: 2N squarings of a 2N-bit number.

σ and φ are read from tables, which `Generated/TableSpec.lean` proves equal to Mathlib's
`∑ d ∈ m.divisors, d` and `Nat.totient m` by checking, for every m, the recurrences for a prime
factor p of m with r = m/p: φ(m) = p·φ(r) and σ(m) + p·σ(r/p) = (p+1)·σ(r) if p divides r, and
φ(m) = (p−1)·φ(r), σ(m) = (p+1)·σ(r) otherwise. `Generated/Cover.lean` then checks that every k
leads to an N that has a reason. Every check is closed by `decide +kernel`: no `native_decide`,
no `sorry`, no new axioms.

### Why the Fermat tests are cut into pieces

The kernel remembers every intermediate number until the declaration it is checking is finished,
about 3.6 residues per squaring. One Fermat test for N = 112450 would need 23 GB. So a test that
would need more than 3.5 GB is cut into pieces (1252 of the tests, those with N above 43,000, into
2 to 7 pieces). Each piece
is its own theorem: "starting from the residue r₁ after the top digits of the exponent, the residue
after the next digits is r₂". The residues at the cuts (1573 of them, 46 MB in hexadecimal) are
computed by `scripts/checkpoints.py` and written into the generated files. They are not trusted:
the kernel recomputes each piece, and the pieces are chained by `reach_of_fermatMid` in
`Checker.lean`.

Measured kernel time for one Fermat test on an Apple M-series core, with all other cores busy:
0.14 s for N = 3304, 6 s for N = 20011, 71 s for N = 60006 (two pieces), 318 s for N = 112450
(seven pieces). On an idle machine the same tests run about 1.4 times faster. A prime factor
takes 27 ms on average.

### Build

    lake exe cache get
    lake build

The Fermat tests are 25 to 30 CPU-hours in total, in 52 files `Generated/SegNNN.lean` of about
half a CPU-hour each (Apple M-series; a file needs up to 4.5 GB of memory). Two ways to run them:

- `scripts/build_local.sh 4 1 51` builds files 1 to 51 four at a time, with a memory guard.
- `.github/workflows/build.yml` builds each file in its own job, at most 20 at a time, and a last
  job collects the compiled files and builds `Main.lean`. (Written but not run yet.)

`lake build OeisA234963.Generated.Reduced` checks the method end to end on the 200 smallest N
(141 prime factors, 59 Fermat tests) in a few minutes.

To regenerate from scratch:

    python scripts/checkpoints.py   # residues at the cuts; about 10 CPU-hours, needs gmpy2
    python scripts/gen_lean.py      # writes OeisA234963/Generated

## Independent check

`data/certs.txt` lists every N with its reason. `python scripts/check.py` recomputes the N from
the definition, checks that the file lists exactly those, and checks every prime factor (plain
Python, about 6 minutes); `python scripts/check.py --fermat` repeats the 5964 Fermat tests (about
15 core-hours, needs gmpy2). The Fermat tests were run twice before, by separate programs: base 3
in C with GMP's binomial, then base 2 in Python.

No claim is made that 28113 is the least counterexample. For smaller n the search stopped at the
first probable prime, and those are not proved prime.

## Prior work

The OEIS entry (checked 6 December 2026) has no comment beyond the conjecture and the range checked
by its author (n up to 10000). The problem is listed as open on
[Left to Solve](https://lefttosolve.com/p/oeis-a234963), with no proof, disproof or counterexample
recorded there on that date. A web search found no report of a failure. If an earlier report
exists, please open an issue and I will credit it here.

## Credits

Found on 2026-12-06 by Dev Pratap Singh, in a search of Sun's family of conjectures. The search,
certificates and Lean proof were produced with AI assistance (Claude, Anthropic). MIT license.
