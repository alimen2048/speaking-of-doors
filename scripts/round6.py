"""Checks for the round-6 revisions of note.tex.
 A. Early awareness, contract bargained by the Lemma-1 protocol over expected payoffs:
    player 1 gets min(u1 + p(V-S0)/2, T - D2) with T = pV+(1-p)S0; >= u1 iff c2 >= pK, > u1 iff c2 > pK.
 B. Outside options in the contract bargaining never cross: D1 + D2 <= total (late and early).
 C. Fixed floor s_bar in (u1, V-u2): semi-separating equilibrium with player 2 mixing.
    mu = c2/K(s_bar), K(s_bar) = K + s_bar - u1; a* = (u1-L)/(s_bar-L), L = q(1-b)V + (1-q)u1;
    H indifferent; player 2 indifferent; refusal triggers search; used mass a* l c2/(K(s_bar)-c2), indep. of h.
"""
import random
random.seed(11); n = bad = 0
for _ in range(200000):
    u1, u2 = random.uniform(0.1, 10), random.uniform(0.1, 10); S0 = u1 + u2
    b = random.uniform(0, 0.999); V = random.uniform(S0, 3*S0)
    if not (1-b)*V < u1: continue
    q, p, c2 = random.uniform(0.01, 1), random.uniform(0.01, 0.99), random.uniform(0, 5)
    K = u1 + (1-q)*u2 - (1-q*b)*V; w1 = (1-b)*V; n += 1
    # A
    T = p*V + (1-p)*S0
    srch = p*q*(b*V-u2) - c2 > 0
    D2 = u2 + max(0.0, p*q*(b*V-u2) - c2)
    D1 = (1-p*q)*u1 + p*q*w1 if srch else u1
    pay = min(u1 + p*(V-S0)/2, T - D2)
    if (pay >= u1 - 1e-9) != (c2 >= p*K - 1e-9): bad += 1
    if (pay > u1 + 1e-9) != (c2 > p*K + 1e-9) and abs(c2 - p*K) > 1e-7: bad += 1
    # B
    if D1 + D2 > T + 1e-9: bad += 1
    srchL = q*(b*V-u2) - c2 > 0
    D2L = u2 + max(0.0, q*(b*V-u2) - c2); D1L = (1-q)*u1 + q*w1 if srchL else u1
    if D1L + D2L > V + 1e-9: bad += 1
    # C
    if K <= 0: continue
    sb = random.uniform(u1, V - u2); Ks = K + sb - u1
    h, l = random.uniform(0.01, 1), random.uniform(0.01, 1)
    if not (0 < c2 < h*Ks/(h+l)): continue
    mu = c2/Ks; tau = l*c2/(h*(Ks - c2))
    if abs(h*tau/(h*tau+l) - mu) > 1e-9 or not (0 < tau < 1): bad += 1
    acc = mu*(V - sb) + (1-mu)*u2; ref = u2 + max(0.0, mu*q*(b*V-u2) - c2)
    if abs(acc - ref) > 1e-7: bad += 1                       # player 2 indifferent
    if not mu*q*(b*V-u2) - c2 > 0: bad += 1                  # refusal triggers search
    L = q*w1 + (1-q)*u1; a = (u1 - L)/(sb - L)
    if not (0 < a < 1) or abs(a*sb + (1-a)*L - u1) > 1e-9: bad += 1   # H indifferent
print(f"draws {n}, mismatches {bad}")
