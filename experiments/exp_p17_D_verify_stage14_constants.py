"""
Phase 17D — Pre-Formalization Exact Verification for Stage 14 (`Phase17MotivesAndArakelov.lean`):
  Find the cleanest small common exponent K and exact integer weights (p, a_p, w_p) for a list of
  verified primes p (p nmid S_p) such that:
    1. 2^{a_p} <= p^K   for every p in list
    2. w_p * p <= S * a_p  (for a small integer scale S, e.g. S = 10)
    3. sum w_p > S * 4 * K   (beating (16^n)^K = 2^{4*K*n}!)
    4. Compute exact threshold N0 where (sum w_p - S*4*K) * N0 > sum w_p * (p - 1)!
"""
import math


def primes_upto(N):
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, N + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def is_good(p):
    if p == 2:
        return False
    s, f = 0, 1
    for k in range(p):
        s = (s + f) % p if k % 2 == 0 else (s - f) % p
        f = (f * (k + 1)) % p
    return s % p != 0


good = [p for p in primes_upto(200) if is_good(p)]
# Take first 35 good primes (p <= 167) with K = 8 (tiny powers p^8 < 10^18, 60-bit!), S = 10!
for count in [32, 34, 36]:
    ps = good[:count]
    for K in [6, 8, 10]:
        S = 10
        triples = []
        for p in ps:
            ap = int(math.floor(K * math.log2(p)))
            assert (2 ** ap) <= (p ** K)
            wp = (S * ap) // p
            assert wp * p <= S * ap
            triples.append((p, ap, wp))
        sum_w = sum(w for _, _, w in triples)
        target = S * 4 * K
        if sum_w > target:
            slack = sum_w - target
            err_const = sum(w * (p - 1) for p, _, w in triples)
            N0 = (err_const // slack) + 1
            print(f"count={count} (max p={ps[-1]}), K={K}, S={S}: sum_w={sum_w} > {target} (slack={slack}), err={err_const}, N0={N0}", flush=True)
            if count == 34 and K == 8:
                print("  CHOSEN LIST (p, a_p, w_p):", triples, flush=True)
