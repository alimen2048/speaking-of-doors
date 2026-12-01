"""Brute-force check of the closed-form conditions against direct payoff comparisons."""
import random
def mid(a, b, c): return sorted([a, b, c])[1]

def w1_reveal(V, u1, u2, a, b):           # BRW: inside options (u1,u2), outside (aV, bV)
    return mid(a*V, u1 + (V-u1-u2)/2, (1-b)*V)

def announce_payoff(V, u1, u2, a, b, q, c2):
    """Player 1 after discovery raises awareness (posterior: F exists = 1).
    Player 2's outside option: search once; success -> F public, continuation BRW."""
    w1 = w1_reveal(V, u1, u2, a, b); w2 = V - w1
    D2 = max(u2, q*w2 + (1-q)*u2 - c2)
    D1 = q*w1 + (1-q)*u1 if D2 > u2 else u1          # player 1's own outside option (never binds)
    return mid(D1, u1 + (V-u1-u2)/2, V - D2)

def aware_baseline_ok(V, u1, u2, a, b, q, c2, p):
    """t=0 contract (floor u1 on the public event 'F revealed') is acceptable to player 2."""
    w2 = V - w1_reveal(V, u1, u2, a, b)
    no_contract = u2 + max(0.0, p*q*(w2 - u2) - c2)
    with_contract = p*(V - u1) + (1-p)*u2
    return with_contract >= no_contract - 1e-12

random.seed(1); n = bad = inregion = wedge = 0
for _ in range(400000):
    u1, u2 = random.uniform(0.1, 10), random.uniform(0.1, 10); S0 = u1 + u2
    b = random.uniform(0, 1); a = random.uniform(0, 1-b)
    V = random.uniform(S0, 3*S0); q = random.random(); c2 = random.uniform(0, 5); p = random.uniform(0.01, 1)
    n += 1
    region = (1-b)*V < u1
    if region != (w1_reveal(V, u1, u2, a, b) < u1): bad += 1          # Prop A
    if not region: continue
    inregion += 1
    K = u1 + (1-q)*u2 - (1-q*b)*V
    if (announce_payoff(V, u1, u2, a, b, q, c2) >= u1 - 1e-12) != (c2 >= K - 1e-12): bad += 1   # Prop B
    if aware_baseline_ok(V, u1, u2, a, b, q, c2, p) != (c2 >= p*K - 1e-12): bad += 1           # Prop C
    if p*K <= c2 < K: wedge += 1
print(f"draws {n}, in suppression region {inregion}, mismatches {bad}, lost-only-to-unawareness {wedge}")
u1,u2,b,a,V,q,p = 6,2,0.5,0.2,10,0.9,0.2
K = u1+(1-q)*u2-(1-q*b)*V
print(f"example: region 8<V<{u1/(1-b)}, K={K:.2f}, pK={p*K:.2f}")
