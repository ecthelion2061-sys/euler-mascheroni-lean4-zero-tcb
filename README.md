# Zero-Mathlib Lean 4 Formalization for Coupled Exponential-Integral Systems & Structural Obstructions for Euler's Constant

[![Lean 4.36.0 Build & Zero-TCB Axiom Audit](https://github.com/ecthelion2061-sys/euler-mascheroni-lean4-zero-tcb/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/ecthelion2061-sys/euler-mascheroni-lean4-zero-tcb/actions/workflows/lean-ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%7C%2048%2C380%20LOC%20%C2%B7%200%20sorry-blue)](lean/EulerGamma.lean)
[![Zero Dependencies](https://img.shields.io/badge/Lean%20Deps-Zero%20(Init%20%2B%20Std%20Only)-brightgreen)](lean/lakefile.toml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

A self-contained **zero-Mathlib Lean 4.36.0** formalization (`Init` + `Std` only; zero `sorry`, zero custom axioms, zero `native_decide`) of explicit, zero-exceptional-index Diophantine approximation measures for three coupled exponential-integral systems associated with Euler's constant $\gamma$, the Euler–Gompertz constant $\delta = e E_1(1)$, and the dual constant $\delta^- = e^{-1}\mathrm{Ei}(1)$, together with six kernel-verified structural theorems on pure-$\gamma$ obstructions.

---

## Mathematical Scope & Classical Context

By classical Siegel–Shidlovskii $E$-function theory (Siegel 1929; Ostrowski 1946; Shidlovskii 1959, 1967; Mahler 1968; Khintchine 1926), $e, \mathrm{Ein}(1), \mathrm{Ein}(-1)$ are already known to be algebraically independent over $\mathbb{Q}$ (hence at least two of $\{\gamma, \delta, \delta^-\}$ are transcendental), and the non-explicit asymptotic exponents $\mu_{\mathrm{lin}} = 2$, $\mu_{\mathrm{sim}} = 3/2$, and $\mu_{\mathrm{sim}} \le 3$ hold.

The contribution of this repository is **explicit, zero-exceptional-index, elementary, and machine-verified**:

1. **Three Explicit Zero-Integral Exponential-Integral Systems (`Phase13`–`14`, `Phase21`, `Phase22`, 16,183 LOC)**:
   - Explicit minimal order-3 Zeilberger creative-telescoping recurrences for $\{1, e^{-1}, \mathrm{Ein}(1)\}$, $\{1, e, -\mathrm{Ein}(-1)\}$, and $\{\cosh 1, \sinh 1, \mathrm{Shi}(1)\}$ (including a **97-term pure-integer polynomial certificate** for the parity-preserving hyperbolic system).
   - Closed-form $3\times 3$ Casoratians strictly sign-definite for **all** $n \ge 0$ (zero exceptional indices), exact verified height bounds ($|B_n|, |B_n^-| \le (2n+1)\cdot 960^n \cdot (2n)!$ and $|A_n^{\mathrm{Shi}}|,|B_n^{\mathrm{Shi}}|,|C_n^{\mathrm{Shi}}| \le 2^{37n+16}(2n+2)!$), and discrete finite-difference tail bounds eliminating contour integration entirely.
   - Explicit computable $H^{-2}\exp(-C\ln H/\ln\ln H)$ bounds valid for all $H \ge 1$—directly resolving Rivoal's (2012, p. 252) open problem of constructing an explicit minimal order-3 recurrence and Shidlovskii/Nesterenko-free nonvanishing proof for $(\gamma,\delta)$ (upgrading Rivoal's non-explicit $d(\varepsilon,1)H^{-3-\varepsilon}$ and Aptekarev's $\mu = \infty$ forms), while establishing the **first** explicit simultaneous measures $\mu_{\mathrm{sim}} \le 3$ for $(\gamma,\delta^-)$ and $(\delta,\delta^-)$, plus explicit $\mu(\mathrm{Ein}(\pm 1)) \le 3$ and $\mu(\mathrm{Shi}(1)/\cosh 1) \le 3$.
2. **Zero-External-Analytic-TCB Concrete Real Closure Inside Bare Lean 4.36.0 (`ZeroTCBCauchyReals.lean` + `Phase28ZeroTCBRealBridge.lean`, 6,503 LOC)**:
   - Complete zero-Mathlib construction of the Archimedean Cauchy-complete ordered field `Real0` (`real0_exists_inv`, `real0_cauchy_complete`) and a self-contained Lipschitz Riemann integration engine (`riemannInt`, linearity, monotonicity, `riemannInt_split`, `riemannInt_affine`, `riemannInt_reflect`, `riemannInt_pow_eq`, `riemannInt_inv_sq_eq`).
   - Independent textbook definitions inside `Real0` of `expR` (`expR_add`, `eValR * eInvR = 1`), `lnQ a := ∫_1^a dt/t` (`lnQ_mul`), `gammaR := lim (H_N - ln N)` (`isLimitR_gammaR`), `deltaR := e * ∫_1^∞ (e^{-t}/t) dt = ∫_0^∞ (e^{-u}/(1+u)) du` (`deltaR_eq_gompertz_integral`), and `deltaNegR := e^{-1} p.v. ∫_{-∞}^1 (e^u/u) du = p.v. ∫_0^∞ (e^{-t}/(1-t)) dt` (`deltaNegR_eq_pv_integral`).
   - First-principles proofs of **both** analytic bridge identities inside `Real0`: `bridge_gamma_delta_ein1 : gammaR + eInvR * deltaR = ein1R` (via the exact finite-$N$ Euler–Laguerre polynomial identity `gammaSeq_euler_laguerre`) and `bridge_gamma_deltaNeg_einNeg1 : eValR * deltaNegR - gammaR = einNeg1R` (via exact singular-pole cancellation in the Cauchy principal value).
   - **Zero-hypothesis instantiation** `real0_grand_triple_theorem_unconditional` (plus all 8 companion zero-hypothesis Dirichlet-optimal and single-constant measure theorems) directly on concrete Cauchy reals `(gammaR, deltaR, deltaNegR : Real0)`.
3. **Six Kernel-Verified Structural Theorems on Pure-$\gamma$ Obstructions**:
   - **Meijer-$G$ $\Gamma$-Parity Dichotomy (`Phase25ParadigmObstructionTheorems.lean:L407–474`)**: exact proof that the $\gamma$-weight in $\Phi'(s)/\Phi(s)$ equals $q - p$ for all rational parameters (explaining why balanced $p = q$ regular-singular CMFs have zero $\gamma$-weight and nonzero $\gamma$-weight forces Katz slope $|q-p|/\max(p,q) > 0$).
   - **Laguerre–Log Gram Matrix & 2D Sondow $\ln$-Free Pinning (`Phase11`, `Phase25`)**: universal closed form $A_{ij} = (\gamma - H_i)\delta_{ij} + (1-\delta_{ij})/|i-j|$ ($\forall i,j \in \mathbb{N}$) and exact 2D Sondow $\ln$-free pinning algebra.
   - **Twisted de Rham $H^1_{\mathrm{dR}}(\mathbb{G}_m,\{1\};t)$, 38-Prime $16^n < m$ Certificate & Carlitz $\mathbb{F}_p[T]$ Contrast (`Phase17`, `Phase25`)**: exact $\dim_{\mathbb{Q}} = 2$ algebraic classification, kernel-verified 38-prime certificate ($p \le 181, p \nmid S_p$) proving $16^n < m$ ($\forall n \ge 2000$) for $b_n = (-1)^{n-1}S_n/n!$ (defeating Koebe $R = 4$ and Bost–Charles modular $R = 16$), right-half-plane factorial growth $8^M < e\Gamma(M+1,1)$ ($\forall M \ge 24$), and 0-axiom Carlitz $\mathbb{F}_2[T]/\mathbb{F}_3[T]$ collapse.
   - **Single-Prime MLC–Stieltjes Lattice (`MLCStieltjesTool.lean`, `SixDomainComplete.lean`)**: unimodular log-cancelling lattice with exact single-prime divisibility $(d_d/p_0) \mid d_d\sum c_m H_m$ and mod-$p_0$ congruence for primes $p_0 \in (d/2, d]$, plus dual-lattice pinning (`mlc_rational_pins_dual_functional`). *(Note: the continued-fraction-free kernel benchmark $b \le 3.34 \times 10^{17}$ is strictly a proof-of-concept for the MLC lattice, not a numerical denominator record; Brent–McMillan 1980 already proved $b > 10^{15000}$ via continued fractions.)*
   - **Large-Prime $\mathbb{F}_p$-Rank Obstruction for Multiplicative Dirichlet Determinants & Cyclotomic LCM Degree (`Phase26MultiplicativeRankObstructions.lean`, 1,446 LOC, imports `Criteria` only)**: exact harmonic $p$-adic polar decomposition $H_{ab-1} = \mathbf{1}_{ab>p}/p + r_{a,b}$ for all $p > M^2/2$; strict invariance under all Binet/Euler–Maclaurin shifts ($p > \max(M,3)$) and all separable $p$-unit row/column weights; unconditional $2r\times 2r$ unimodular block-triangular submatrix proving $\mathrm{rank}_{\mathbb{F}_p}(T^{(p)}) \ge 2(\lfloor\sqrt{p}\rfloor - \lfloor p/M\rfloor) \ge M/4 - 2 = \Omega(M)$ on $[9M^2/16, 5M^2/8]$; and Gauss's identity $\sum_{d\mid k}\varphi(d)=k$ yielding $N^2 \le 8\sum_{d=1}^N \varphi(d)$ ($\deg \prod_{d=2}^N \Phi_d(q) = \Omega(N^2)$).
   - **Multi-Point Gauge Locking, Separated-Weight Shift Invariance, Nilpotent Jet Collapse & Nyquist–Jensen Wall (`Phase27RouteBObstructions.lean`, 2,371 LOC, imports `Criteria` only)**: 0-axiom multi-point gauge invariance $(\gamma,\delta_{r_i}) \mapsto (\gamma+\varepsilon, \delta_{r_i}-\varepsilon e^{r_i})$ and pure-$\mathbb{Q}$ multi-pole Cauchy–Residue locking; from-scratch recursive $n\times n$ determinant proving $\det M(r) = \det M(0)$ identically for every downward-closed monomial space (covering every separated-weight simplex $\mathcal{P}_W(H)$) on additive shifts $r_i - H_j$; exact modulo-$t^2$ nilpotent jet rank collapse for $1/\Gamma(1+z)$ and the entire exponential-type-$\pi$ digamma function $E_\gamma(z) := -\frac{\sin(\pi z)}{\pi}\psi(1+z)$; odd-span & forward-difference $\gamma$-cancellation; and the pure-$\mathbb{N}$ Nyquist–Jensen gap $2^q(q+1)^{q+1} < 3^{q+1}q^q$ ($\forall q \ge 3$).

---

## Formalization Adequacy & Trusted Computing Base (TCB)

- **Inside the Lean 4.36.0 kernel**: 32 files, **48,380 lines**, **1,029 public theorems** (1,626 total declarations), `66/66` Lake jobs passing, **0 errors, 0 warnings**, **0** `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Live `#print axioms` checks on all **87** core theorems return strictly subsets of `[propext, Classical.choice, Quot.sound]` (`0 axioms` for Carlitz $\mathbb{F}_p[T]$ and `multiPoint_ein_gauge_invariance` / `multiPoint_mlc_combination_gauge_invariance`; `[propext, Quot.sound]` only for `meijer_gamma_weight_eq_q_sub_p`, `meijer_parameter_cancellation_invariance`, `bost_charles_rhp_beats_jensen_eight`, and `sum_divisors_totient_eq`).
- **Zero external analytic TCB for the flagship theorems**: `ZeroTCBCauchyReals.lean` (2,805 LOC) and `Phase28ZeroTCBRealBridge.lean` (3,698 LOC) construct the concrete Cauchy-complete ordered field `Real0` and Lipschitz Riemann integral from scratch, define `gammaR`, `deltaR`, and `deltaNegR` from their textbook limit/integral formulas, prove both analytic bridge identities $\gamma + e^{-1}\delta = \mathrm{Ein}(1)$ and $e\delta^- - \gamma = -\mathrm{Ein}(-1)$ from first principles, and discharge **every** hypothesis of `real0_grand_triple_theorem_unconditional` and all 8 companion quantitative measure theorems inside bare Lean 4.36.0.
- **Auxiliary / Algebraic-Shadow Modules (Excluded from Main Claims)**: Exploratory files (`AutomorphicObstructions.lean`, `HolonomyAndDualObstructions.lean`, `Phase15`, `Phase18`, `Phase20`) and isolated ring/matrix/group-law lemmas (`kronecker_*`, `bost_charles_block_schur_factorization`, `fresan_jossen_galois_group_closure`) formalize only elementary algebraic projections—not full modular forms, Arakelov geometry, or Tannakian categories—and are **not** used by any main theorem (`AutomorphicObstructions` and `HolonomyAndDualObstructions` lie outside the import cone of `Phase22HyperbolicShiTripleTheorem` and `Phase28ZeroTCBRealBridge`).

---

## Repository Layout & Reproducibility

| Path | Contents |
| :--- | :--- |
| `paper/euler_mascheroni_triple_and_obstructions.tex` | ITP / CPP / JAR-oriented AMS LaTeX manuscript (pure ASCII, 0 validator errors/warnings, 54 exact Table 3 line numbers verified) |
| `paper/references.bib` | Verified 59-entry BibTeX database (100% DOI/arXiv-verified & 100% cited) |
| `lean/EulerGamma.lean` | Root manifest importing all 31 submodules |
| `lean/EulerGamma/*.lean` | Zero-Mathlib Lean 4.36.0 library (Tier 1A: 32,343 LOC incl. 6,503 LOC Zero-TCB real bridge; Tier 1B: 12,368 LOC; Tier 2 auxiliary: 3,669 LOC) |
| `scripts/audit_axioms.lean` | Live `#print axioms` verification harness covering all 87 core theorems |
| `scripts/static_audit.py` | Zero-dependency static audit checking forbidden keywords (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`) |
| `.github/workflows/lean-ci.yml` | GitHub Actions CI workflow (clean Lean 4.36.0 build + live 87-theorem axiom gate) |
| `experiments/*.py` | Accompanying exploratory Python scripts (`python-flint`, `mpmath`, `sympy`, including `exp_p27_*`) |

### Build & Verification

```bash
python3 scripts/static_audit.py
cd lean
lake build
lake env lean ../scripts/audit_axioms.lean
```

### LaTeX Compilation

```bash
cd paper
pdflatex euler_mascheroni_triple_and_obstructions.tex
bibtex euler_mascheroni_triple_and_obstructions
pdflatex euler_mascheroni_triple_and_obstructions.tex
pdflatex euler_mascheroni_triple_and_obstructions.tex
```
