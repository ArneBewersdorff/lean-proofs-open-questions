"""Search for Skolem sequences of quadruplets of order n.
Number k (1..n) sits at positions p, p+k, p+2k, p+3k in 0..4n-1; every position is used once."""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def build(n):
    L = 4 * n
    var = {}; nv = 0
    cover = [[] for _ in range(L)]
    clauses = []
    for k in range(1, n + 1):
        ps = list(range(0, L - 3 * k))
        vs = []
        for p in ps:
            nv += 1; var[(k, p)] = nv; vs.append(nv)
            for j in range(4): cover[p + j * k].append(nv)
        clauses.append(vs)                      # k is placed at least once
    # mirror symmetry: the largest number starts in the first half of its range
    k = n; maxp = L - 3 * k - 1
    for p in range(maxp // 2 + 1, maxp + 1):
        clauses.append([-var[(k, p)]])
    top = nv
    for i in range(L):                          # each position used exactly once
        clauses.append(cover[i])
        enc = CardEnc.atmost(lits=cover[i], bound=1, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv); clauses.extend(enc.clauses)
    return var, clauses

def solve(n):
    var, clauses = build(n)
    s = Cadical153(bootstrap_with=clauses)
    t = time.time(); ok = s.solve(); dt = time.time() - t
    seq = None
    if ok:
        m = set(l for l in s.get_model() if l > 0)
        seq = [0] * (4 * n)
        for (k, p), v in var.items():
            if v in m:
                for j in range(4):
                    assert seq[p + j * k] == 0; seq[p + j * k] = k
        assert all(seq) and check(n, seq)
    return ok, dt, seq

def check(n, seq):
    if len(seq) != 4 * n: return False
    for k in range(1, n + 1):
        pos = [i for i, x in enumerate(seq) if x == k]
        if len(pos) != 4 or any(pos[j + 1] - pos[j] != k for j in range(3)): return False
    return True

if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        ok, dt, seq = solve(n)
        print(f"n={n}: {'FOUND' if ok else 'none exists'}  ({dt:.1f}s)", flush=True)
        if ok: print("  ", seq, flush=True)
