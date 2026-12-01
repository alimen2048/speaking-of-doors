"""Stationary SPE of alternating offers with inside options (flows u_i per period while
bargaining, weighted 1-delta) and outside options (responder may opt out after rejecting).
x = P1's share when P1 proposes, y = P1's share when P2 proposes.
P2 accepts x iff V-x >= max(bV, (1-d)u2 + d(V-y));  P1 accepts y iff y >= max(aV, (1-d)u1 + d x).
Proposer offers exactly the responder's acceptance threshold, so:
  x = V - max(bV, (1-d)u2 + d(V-y)),  y = max(aV, (1-d)u1 + d x).
Check: as d->1, x and y converge to med(aV, u1+(V-S0)/2, (1-b)V)."""
import random
def med(a, b, c): return sorted([a, b, c])[1]
random.seed(5); worst = 0.0
for _ in range(20000):
    u1, u2 = random.uniform(0, 10), random.uniform(0, 10); S0 = u1 + u2
    V = random.uniform(S0 + 0.01, 3*S0 + 1); b = random.random(); a = random.uniform(0, 1 - b)
    d = 0.99999; x = y = V/2
    for _ in range(4000000):
        nx = V - max(b*V, (1-d)*u2 + d*(V - y)); ny = max(a*V, (1-d)*u1 + d*nx)
        if abs(nx-x) + abs(ny-y) < 1e-13: break
        x, y = nx, ny
    worst = max(worst, abs(x - med(a*V, u1 + (V-S0)/2, (1-b)*V)) / V)
    if _ > 300: break
print("max relative gap at delta=0.99999:", worst)
