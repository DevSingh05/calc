"""Search for failures of Sun's "exponential" representation conjectures (Dec 2013 OEIS family).

Each task: for every n in range, is there an admissible k whose value is prime?
A value is tested with gmpy2.is_prime (BPSW-strength): "composite" answers are certain, so an
n reported as a ZERO is a genuine counterexample candidate (to be re-verified independently);
"prime" answers are probable primes and only ever used as witnesses.
Results of exponent pairs are memoised: the value depends only on the two exponents.

usage: search.py TASK NMAX        (one process per task; prints ZERO lines as found)
"""
import sys, time
import gmpy2
from sympy import totient

def phis(N): return [0] + [int(totient(m)) for m in range(1, N + 1)]

def tasks(N):
    P = phis(N)
    T = {}
    def expo(a):      # A234337: a^k + a^(phi(n-k)/2) - 1, 0 < k < n-2, n > 3
        def cands(n): return [(k, P[n - k] // 2) for k in range(1, n - 2)]
        return (lambda x, y: a ** x + a ** y - 1), cands, 4
    for a in (2, 3, 4): T[f"A234337_a{a}"] = expo(a)
    def phiphi(a):    # A234359: a^phi(k) + a^(phi(n-k)/2) - 1, 2 < k < n-2
        def cands(n): return [(P[k], P[n - k] // 2) for k in range(3, n - 2)]
        return (lambda x, y: a ** x + a ** y - 1), cands, 18 if a == 7 else 6
    for a in range(2, 9): T[f"A234359_a{a}"] = phiphi(a)
    # A234309 (i): 2^phi(k) + 2^phi(n-k) - 1, 2 < k <= n/2, n > 5
    T["A234309_i"] = ((lambda x, y: 2 ** x + 2 ** y - 1),
                      (lambda n: [(P[k], P[n - k]) for k in range(3, n // 2 + 1)]), 6)
    # A234309 (ii) first form: 2^k + 2^phi(n-k) - 1, 0 < k < n, n > 1
    T["A234309_ii"] = ((lambda x, y: 2 ** x + 2 ** y - 1),
                       (lambda n: [(k, P[n - k]) for k in range(1, n)]), 2)
    # A234388 (i): 2^k (2^phi(m) - 1) + 1, k + m = n, n > 1 ; (ii): ... - 1, n > 2
    T["A234388_i"] = ((lambda x, y: 2 ** x * (2 ** y - 1) + 1),
                      (lambda n: [(k, P[n - k]) for k in range(1, n)]), 2)
    T["A234388_ii"] = ((lambda x, y: 2 ** x * (2 ** y - 1) - 1),
                       (lambda n: [(k, P[n - k]) for k in range(1, n)]), 3)
    return T

if __name__ == "__main__":
    name, N = sys.argv[1], int(sys.argv[2])
    f, cands, n0 = tasks(N)[name]
    memo, t0, tests = {}, time.time(), 0
    for n in range(n0, N + 1):
        cs = sorted(set(cands(n)), key=lambda xy: max(xy))
        found = None
        for xy in cs:
            r = memo.get(xy)
            if r is None:
                r = memo[xy] = bool(gmpy2.is_prime(f(*xy), 8)); tests += 1
            if r: found = xy; break
        if found is None:
            print(f"ZERO {name} n={n} candidates={len(cs)}", flush=True)
        if n % 500 == 0:
            print(f"# {name} n={n} tests={tests} memo={len(memo)} t={time.time()-t0:.0f}s", flush=True)
