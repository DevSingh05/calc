"""Second pass over an exhaust result file: for every line "x y 0" (said composite by a strong base-3 test),
confirm compositeness again with a plain Fermat test to base 2: 2^(v-1) != 1 (mod v), v = a^x + a^y - 1.
usage: verify_exhaust.py A FILE SHARDS J   -> prints "VERIFIED count" or "FAIL x y" lines."""
import sys, os, gmpy2
from gmpy2 import mpz
from multiprocessing import Pool
def chk(t):
    a, x, y = t
    v = mpz(a) ** x + mpz(a) ** y - 1
    return x, y, gmpy2.powmod(2, v - 1, v) != 1
if __name__ == "__main__":
    a, fn, S, j = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    rows = [tuple(map(int, l.split())) for l in open(fn)]
    todo = sorted((x, y) for x, y, r in rows if r == 0)[j::S]
    bad = 0
    with Pool(int(os.environ.get("NP", 0)) or None) as pool:
        for x, y, ok in pool.imap_unordered(chk, [(a, x, y) for x, y in todo], chunksize=4):
            if not ok: bad += 1; print("FAIL", x, y, flush=True)
    print("VERIFIED" if bad == 0 else "PROBLEM", len(todo), "bad", bad)
