"""R16: one-step preimages of S for the chain map h(y) = ((y+1)/2)^2.

A preimage d = 2^W v - 1 (v odd >= 3) needs 2^W v^3 - v^2 + 1 = 2^n.
Then 2^W divides v^2 - 1 and k = (v^2 - 1)/2^W = v^3 - 2^m is odd, so
W = v_2(v^2 - 1) and 0 < v^3 - 2^m < v^2 with m = floor(log2 v^3).
The scan lists these near misses and reports any exact solution.
Usage: python3 scripts/polymaps_square.py N   (scans odd v < N)
"""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
near, sols = [], []
for v in range(3, N, 2):
    c = v * v * v
    m = c.bit_length() - 1
    k = c - (1 << m)
    if 0 < k < v * v:
        q, r = divmod(v * v - 1, k)
        near.append((v, m, k))
        if r == 0 and q & (q - 1) == 0:
            sols.append((v, m, k, q))
print("near misses (v, m, v^3 - 2^m):", near)
print("solutions:", sols)
