# Asymptotic Resolution and Transfer Duality for the Girth Conjecture of Lazebnik–Ustimenko Graphs $D(k, q)$ in Odd Characteristic

[![Lean Build & Axiom Audit](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/build.yml/badge.svg)](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/build.yml)
[![Palomar Mechanical Preflight](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/palomar-preflight.yml)
[![Build Paper PDF](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/paper.yml/badge.svg)](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/paper.yml)

**Author:** Abdul Rahim Iqbal  
**Preprint:** [Zenodo (`doi:10.5281/zenodo.25576879`)](https://zenodo.org/records/25576879) · [`paper/dkq_odd_girth.tex`](paper/dkq_odd_girth.tex)  
**Formalization:** Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`), zero `sorry`, zero `native_decide`, zero custom axioms (`Challenge.lean` / `Solution.lean` / `comparator.json` / `formalization.yaml`).

---

## Overview

In 1995, Füredi, Lazebnik, Seress, Ustimenko, and Woldar conjectured that for every integer $k \ge 2$ and every prime power $q$, the girth of the Lazebnik–Ustimenko graph $D(k, q)$ equals
$$g_k = \begin{cases} k + 4 & \text{if } k \text{ is even}, \\ k + 5 & \text{if } k \text{ is odd}. \end{cases}$$
This repository contains the complete LaTeX manuscript, machine-checked Lean 4 formalization (`DkqOddGirth`), and independent Python verification suite (`scripts/verify_all.py`) establishing three main theorems:

1. **Theorem 1 (Explicit Polynomial-Threshold Resolution & Characteristic $0$ — 100% Lean-verified end-to-end):**
   - Over every characteristic-$0$ field $F$ (including $\mathbb{Q}$ and $\mathbb{R}$, where non-algebraically-closed fields were previously open), $g(\Lambda_{k, F}) = g_k$ for all $k \ge 2$.
   - Over every finite field $\mathbb{F}_q$ ($q = p^e$) with $p \ge g_k / 2$ and $q > \frac{1}{16} g_k^3$, $g(D(k, q)) = g_k$, proved completely elementarily via pure-integer Catalan Taylor–Hensel continuant families, the exact Stieltjes–Hankel criterion, the exact binomial Hankel determinant product formula, and single-variable root counting.
   - Includes a 5-line self-contained proof of the lower bound $g(\Lambda_{k, F}) \ge g_k$ over every field $F$.

2. **Theorem 2 (Complete Asymptotic Resolution in ALL Characteristics):**
   - For every integer $k \ge 2$, there exists $q_0(k)$ such that $g(D(k, q)) = g_k$ for every prime power $q \ge q_0(k)$ in **every** characteristic $p$ (combining characteristic $2$ [ZMCTJ26], Theorem 1 for $p \ge g_k / 2$, and Sylvester Jacobian smoothness $\det J \in \{\pm 1\}$ + exact Hankel specializations $\pm a_k^k, \pm a_k^{k+1}$ + Lang–Weil for the finitely many odd primes $3 \le p < g_k / 2$).
   - Lean 4 formalizes the complete algebraic and combinatorial core (Sylvester Jacobian determinants, exact Hankel specializations, and the point-to-circuit theorem); the paper invokes classical Lang–Weil for the finitely many odd primes $3 \le p < g_k / 2$.

3. **Theorem 3 (Diagonal-Flip Transfer Duality, Palindromic Annihilation & New Small-Odd-$q$ Infinite Families):**
   - Exact $\widetilde{U}$-conjugation, absorption identity, forward transfer duality ($N = p^t(p^r + G)$, $N = p^t(G p^r + 1)$, and general $N = p^t(G p^{m_A} + p^{m_B})$), and pole-free converse transfer duality with a 3-line proof of $\lambda = 1$ and $r_G = -r_0$.
   - **Palindromic Annihilation Theorem** (all $G \ge 1$) and **Exact Completeness** for $G = 3, 4$.
   - New infinite families for fixed small odd $q$:
     - $N = p^t(3 p^r + 1)$ on $E_3 : y^2 = s_1(s_1+2)(2s_1+1)$ ($r_0 = y/(2s_1+1)$, smooth for $p \ge 5$, all $q \notin \{3,5,7,11\}$; new for $p \ge 5$).
     - **Complete determination of Bai's open variety $C_4$ (Dec 2026)** as the smooth projective genus-2 curve $\widetilde{C}_4 : v^2 = -u(u^4 - 6u^2 + 1)$ (smooth for all odd $p \ge 3$), reproducing Bai's exact degree-8 discriminant factor and Table 1 counts, with an elementary zero-Hasse proof for all $q \equiv 3 \pmod 4, q \ge 11$ (fully formalized in Lean 4!), bi-elliptic reduction $E_+ : Y^2 = -(w+2)(w^2-8)$ for $q \equiv 1 \pmod 4, q \ge 37$, and certified Lean 4 witnesses for $q \in \{13, 17, 25, 29\}$, proving $N = p^t(p^r + 4)$ (new for $p \ge 5, r \ge 1$ and $p = 3, r \ge 2$) and $N = p^t(4 p^r + 1)$ (new for all odd $q \ge 11, r \ge 1$).

---

## Repository Layout

| Path | Description |
|---|---|
| `DkqOddGirth/Basic.lean` | Model $\Lambda_{k,F}$, explicit edge-transitivity, XCT matrix walk formula, 5-line lower bound $g(\Lambda_{k,F}) \ge g_k$ |
| `DkqOddGirth/Continuant.lean` | Good words $I(w)=1$, circuit doubling, odd & even Continuant Converse |
| `DkqOddGirth/HankelCatalan.lean` | Stieltjes–Hankel equivalence (exact corrected indices), binomial Hankel determinant product formula, pure-integer Catalan congruence |
| `DkqOddGirth/TaylorHensel.lean` | Pure-integer Catalan Taylor–Hensel polynomials, root counting, **Theorem 1** (`theorem1_charZero`, `theorem1_finite_field`) |
| `DkqOddGirth/SylvesterCore.lean` | **Theorem 2 algebraic core**: Sylvester Jacobian $\det = (-1)^m, (-1)^{m-1}$, Hankel specializations $\pm a_k^k, \pm a_k^{k+1}$, point-to-circuit theorem |
| `DkqOddGirth/TransferDuality.lean` | **Theorem 3 algebraic core**: $\widetilde{U}$-conjugation, absorption, forward & pole-free converse Transfer Duality, Palindromic Annihilation & $G=3,4$ Completeness |
| `DkqOddGirth/CurvesAndFamilies.lean` | Curves $E_3$ & $\widetilde{C}_4$, smoothness Bézout identities, Bai's degree-8 discriminant, elementary zero-Hasse theorem ($q \equiv 3 \pmod 4, q \ge 11$), bi-elliptic morphism, witnesses $q \in \{13, 17, 25, 29\}$ |
| `Challenge.lean` / `Solution.lean` | Self-contained Palomar Registry challenge specification (29 headline theorems, 10 headline definitions) and solution export |
| `comparator.json` / `formalization.yaml` | Palomar Registry comparator configuration and `v0.4` formalization provenance metadata |
| `CheckAxioms.lean` | Axiom audit (`#print axioms` on 49 headline theorems) |
| `scripts/verify_all.py` | Zero-dependency Python verification suite (run locally and in CI) |
| `paper/dkq_odd_girth.tex` | Publication-grade LaTeX manuscript |

---

## Verification & Reproduction

Run the independent Python verification suite locally (requires only Python 3 standard library):

```bash
python3 scripts/verify_all.py
```

Build the Lean 4 library and run the axiom audit (performed automatically on every push in GitHub Actions):

```bash
lake exe cache get
lake build DkqOddGirth
lake env lean CheckAxioms.lean
```

Every audited theorem in `CheckAxioms.lean` depends strictly on `[propext, Classical.choice, Quot.sound]` — with zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, and zero custom axioms.
