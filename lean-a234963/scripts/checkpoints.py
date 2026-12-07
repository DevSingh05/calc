#!/usr/bin/env python3
"""Step 1 of 2: intermediate residues for the long Fermat tests (needs gmpy2).

The kernel power loop reads the exponent e = B - 1, B = C(2N, N) - 1, in K-bit digits from the top.
After the digits with index >= i the residue is 2^(e >> K*i) mod B.  A test too long for one kernel
declaration is cut at the indices given by plan.cuts, and the residues at the cuts are written to
data/checkpoints.txt, one line per N:   N D i_1:hex i_2:hex ...

Nothing here is trusted: the Lean kernel recomputes every piece between two checkpoints.
"""
import os, sys, multiprocessing as mp
import gmpy2
from plan import K, cuts, load_certs

def work(N):
    B = gmpy2.comb(2 * N, N) - 1
    e = B - 1
    D = -(-e.bit_length() // K)
    cs = cuts(N, D)
    if len(cs) == 2: return None
    a, out, mask = gmpy2.mpz(1), [], (1 << K) - 1
    for hi, lo in zip(cs, cs[1:-1]):
        for i in range(hi - 1, lo - 1, -1):
            for _ in range(K): a = a * a % B
            a = (a << int((e >> (K * i)) & mask)) % B
        out.append(f"{lo}:{a:x}")
    return f"{N} {D} " + " ".join(out)

if __name__ == "__main__":
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    _, fer = load_certs()
    done = set()
    if os.path.exists("data/checkpoints.txt"):
        done = {int(l.split()[0]) for l in open("data/checkpoints.txt")}
    todo = [N for N in sorted(fer, reverse=True) if N not in done]
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()
    with mp.Pool(procs) as pool, open("data/checkpoints.txt", "a") as f:
        for line in pool.imap_unordered(work, todo, chunksize=1):
            if line: f.write(line + "\n"); f.flush()
