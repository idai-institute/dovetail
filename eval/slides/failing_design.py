from fractions import Fraction

DELTA = 5

def _best_others(others):
    n = 5
    full = 1 << n
    g = [0] * full  # no bidders: zero welfare
    for b in others:
        ng = [0] * full
        for S in range(full):
            best = None
            T = S
            while True:
                val = g[S & ~T] + b[T]
                if best is None or val > best:
                    best = val
                if T == 0:
                    break
                T = (T - 1) & S
            ng[S] = best
        g = ng
    # free disposal: monotone closure
    f = list(g)
    for S in range(full):
        for i in range(n):
            if S >> i & 1:
                f[S] = max(f[S], f[S ^ (1 << i)])
    return f

def run(request):
    others = request["others"]
    bid = request["bid"]
    f = _best_others(others)
    full = 31
    best_k, best_u, best_p = 0, 0, 0
    for k in range(1, 32):
        p = f[full] - f[full & ~k] + DELTA
        u = bid[k] - p
        if u > best_u:
            best_k, best_u, best_p = k, u, p
    bundle = [i for i in range(5) if best_k >> i & 1]
    if best_k == 0:
        best_p = 0
    return {"bundle": bundle, "payment": str(Fraction(best_p))}
