# calc

Search scripts for a family of conjectures of Zhi-Wei Sun in the OEIS (A234337, A234359 and
relatives): for every n, some number of the form a^x + a^y − 1, with x and y given by Euler's
totient, should be prime. `hunt2.py` looks for an n where none is.

The `hunt` workflow splits a range of n over parallel GitHub Actions jobs. Each job prints
`ZERO ... n=...` if it finds an n with no probable prime (a candidate counterexample, to be
verified separately) and uploads its log and the new probable-prime exponent pairs it found.

    gh workflow run hunt -f task=A234337_a3 -f start=32000 -f step=100 -f jobs=20

`hunt/*.primes` holds exponent pairs already known to give probable primes.

## pinwheel

`pinwheel/search.c` enumerates pinwheel scheduling instances with minimum period a1 whose density is
within the conjectured bound 1 − (a1 − 1)/(a1(a1 + 1)) and reports any that it cannot schedule
(candidates, to be confirmed with `pinwheel/check.c`). See
[pinwheel-density-counterexample](https://github.com/DevSingh05/pinwheel-density-counterexample).

    gh workflow run pinwheel -f k=5 -f P=80 -f N=10 -f jobs=60

## a215174

`a215174/` searches for a(12) of OEIS A215174 (least m with 12 distinct prime divisors that is a sum of two
prime squares in exactly one way), split over slices of m. See `a215174/README.md`.

    gh workflow run a215174 -f n=12 -f lo=46000000000000000000 -f hi=1000000000000000000000 -f slices=96
