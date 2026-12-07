"""Shared constants: how a Fermat test is cut into kernel-sized pieces."""
import math

N0 = 28113                 # the counterexample
K = 12                     # exponent bits read per step of the kernel power loop
MEM = 3.5e9                # most bytes the kernel may hold in one declaration

def kernel_bytes(N):
    """Measured: the kernel keeps about 1.4 kB + 3.6 residues per squaring until the declaration ends."""
    return 2 * N * (1.4e3 + 0.9 * N)

def kernel_seconds(N):
    """Measured on an Apple M-series core: 100 us per squaring at 40,000 bits, growing like n^1.34."""
    return 2 * N * 100e-6 * (2 * N / 40e3) ** 1.34

def cuts(N, D):
    """Digit indices D = i_0 > i_1 > ... > i_m = 0; one declaration handles digits [i_(j+1), i_j)."""
    m = max(1, math.ceil(kernel_bytes(N) / MEM))
    return [round(D * (m - j) / m) for j in range(m + 1)]

def load_certs(path="data/certs.txt"):
    fac, fer = [], []
    for line in open(path):
        r = line.split()
        if not r: continue
        if r[1] == "factor": fac.append((int(r[0]), int(r[2])))
        else: assert r[1] == "fermat"; fer.append(int(r[0]))
    return fac, fer
