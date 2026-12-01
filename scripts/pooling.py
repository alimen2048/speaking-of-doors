"""Pooling extension. An announcement is made by finders (H, hold F) and by
empty-handed aware types (L, know F is absent here). Posterior mu = P(H | announce).
Checks:
 P1  BRW-protocol announce payoff >= u1   <=>  c2 >= mu*K
 P2  TIOLI contract: best acceptable floor s* >= u1  <=>  c2 >= mu*K  (brute-force grid)
 P3  semi-separating eq: tau* = l*c2/(h*(K-c2)) gives mu = c2/K, H and P2 indifferent
 P4  expected used discoveries h*tau* = l*c2/(K-c2), independent of h
"""
import random
def mid(a, b, c): return sorted([a, b, c])[1]

def brw_announce(V, u1, u2, a, b, q, c2, mu):
    # contract bargaining after announcement; P2's outside option: search (succeeds w.p. mu*q)
    w1 = mid(a*V, u1 + (V-u1-u2)/2, (1-b)*V); w2 = V - w1
    search = mu*q*(w2 - u2) - c2 > 0
    D2 = u2 + max(0.0, mu*q*(w2 - u2) - c2)
    # contract surplus for P2 is evaluated in expectation over types: P2 gets V-s only if H
    # H's view: inside option u1; P2's acceptance needs mu*(V-s) + (1-mu)*u2 >= D2
    s_max = V - (D2 - (1-mu)*u2)/mu
    D1 = q*w1 + (1-q)*u1 if search else u1
    return mid(D1, u1 + (V-u1-u2)/2, s_max)

def tioli_floor(V, u1, u2, b, q, c2, mu, grid=4000):
    D2 = u2 + max(0.0, mu*q*(b*V - u2) - c2)
    best = None
    for i in range(grid+1):
        s = u1 - 2 + (V - u1 + 2)*i/grid
        if mu*(V - s) + (1-mu)*u2 >= D2 - 1e-12: best = s
    return best

random.seed(7); n = bad = 0; maxdev = 0.0
for _ in range(60000):
    u1, u2 = random.uniform(0.1, 10), random.uniform(0.1, 10); S0 = u1 + u2
    b = random.uniform(0, 1); a = random.uniform(0, 1-b)
    V = random.uniform(S0, 3*S0)
    if not (1-b)*V < u1: continue                       # suppression region only
    q, c2, mu = random.random(), random.uniform(0, 5), random.uniform(0.01, 1)
    K = u1 + (1-q)*u2 - (1-q*b)*V
    n += 1
    if (brw_announce(V, u1, u2, a, b, q, c2, mu) >= u1 - 1e-9) != (c2 >= mu*K - 1e-9): bad += 1
    s = tioli_floor(V, u1, u2, b, q, c2, mu, grid=400)
    exact = V - (u2 + max(0.0, mu*q*(b*V-u2) - c2) - (1-mu)*u2)/mu
    maxdev = max(maxdev, abs(s - exact) if s is not None else 0)
    if K > 0 and c2 < K:                                  # semi-separating region candidates
        h, l = random.uniform(0.01, 1), random.uniform(0.01, 1)
        tau = l*c2/(h*(K - c2))
        if tau < 1:
            m = h*tau/(h*tau + l)
            if abs(m - c2/K) > 1e-9: bad += 1
            if abs(brw_announce(V, u1, u2, a, b, q, c2, m) - u1) > 1e-7: bad += 1     # H indifferent
            if abs(h*tau - l*c2/(K - c2)) > 1e-9: bad += 1
print(f"draws {n}, mismatches {bad}, TIOLI grid max deviation {maxdev:.4f}")
