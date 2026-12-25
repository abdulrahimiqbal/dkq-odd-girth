# Asymptotic Resolution and Transfer Duality for the Girth Conjecture of Lazebnik–Ustimenko Graphs $D(k, q)$ in Odd Characteristic

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000127.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000127)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25576879.svg)](https://doi.org/10.5281/zenodo.25576879)
[![Lean Build & Axiom Audit](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/build.yml/badge.svg)](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/build.yml)
[![Palomar Mechanical Preflight](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/palomar-preflight.yml)
[![Build Paper PDF](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/paper.yml/badge.svg)](https://github.com/abdulrahimiqbal/dkq-odd-girth/actions/workflows/paper.yml)

**Author:** Abdul Rahim Iqbal  
**Preprint:** [Zenodo (`doi:10.5281/zenodo.25576879`)](https://zenodo.org/records/25576879) · [`paper/dkq_odd_girth.tex`](paper/dkq_odd_girth.tex)  
**Formalization:** Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`), zero `sorry`, zero `native_decide`, zero custom axioms (`Challenge.lean` / `Solution.lean` / `comparator.json` / `formalization.yaml`).

---

## Overview

In 1995, Füredi, Lazebnik, Seress, Ustimenko, and Woldar conjectured that for every integer $k \ge 2$ and every prime power $q \ge 4$, the girth of the Lazebnik–Ustimenko graph $D(k, q)$ equals
$$g_k = \begin{cases} k + 4 & \text{if } k \text{ is even}, \\ k + 5 & \text{if } k \text{ is odd}. \end{cases}$$
This repository contains the LaTeX manuscript, machine-checked Lean 4 formalization (`DkqOddGirth`, working directly in the Xu–Cheng–Tang algebraic bipartite model $\Lambda_{k, F}$, which is classically isomorphic to $D(k, q)$ when $F = \mathbb{F}_q$), and a standalone Python sanity-check script (`scripts/verify_all.py`) accompanying three main theorems in the manuscript:

1. **Theorem 1 (Explicit Polynomial-Threshold Resolution & Characteristic $0$ — 100% Lean-verified end-to-end):**
   - Over every characteristic-$0$ field $F$ (including $\mathbb{Q}$ and $\mathbb{R}$, where non-algebraically-closed fields were previously open), $g(\Lambda_{k, F}) = g_k$ for all $k \ge 2$.
   - Over every finite field $\mathbb{F}_q$ ($q = p^e$) with $p \ge g_k / 2$ and $q > \frac{1}{16} g_k^3$, $g(\Lambda_{k, \mathbb{F}_q}) = g_k$ (hence $g(D(k, q)) = g_k$), proved completely elementarily via pure-integer Catalan Taylor–Hensel continuant families, the exact Stieltjes–Hankel criterion, the exact binomial Hankel determinant product formula, and single-variable root counting.
   - Includes a 5-line self-contained proof of the universal lower bound $g(\Lambda_{k, F}) \ge g_k$ over every field $F$.

2. **Theorem 2 (Complete Asymptotic Resolution in ALL Characteristics — manuscript theorem with selected Lean 4 algebraic/combinatorial components):**
   - In the manuscript, for every integer $k \ge 2$, there exists $q_0(k)$ such that $g(D(k, q)) = g_k$ for every prime power $q \ge q_0(k)$ in **every** characteristic $p$ (combining characteristic $2$ [ZMCTJ26], Theorem 1 for $p \ge g_k / 2$, and a Sylvester-variety + Lang–Weil argument for the finitely many odd primes $3 \le p < g_k / 2$).
   - **Verified in Lean 4 (`SylvesterCore.lean` / `Challenge.lean`):** exact Sylvester Jacobian determinants $\det J \in \{\pm 1\}$ (`sylvester_jacobian_odd_det`, `sylvester_jacobian_even_det`), exact Hankel specializations $\pm a^k, \pm a^{k+1}$ for the auxiliary series $(1 + a w^k)^{-1}$ (`hankel_special_1`, `hankel_special_2`), and conditional circuit existence given a rational point satisfying the Sylvester–Hankel open-locus conditions (`variety_point_gives_circuit_odd`, `variety_point_gives_circuit_even`).
   - **Proved in the companion manuscript (outside Lean 4):** descent of a smooth geometrically irreducible component of the Sylvester variety to the prime field $\mathbb{F}_p$ (Proposition 5.2), generic nonvanishing of the required Hankel determinants in the constrained monic polynomial family $\widetilde{B}(w)$ (Corollary 5.4), and the Lang–Weil point-counting invocation (alongside characteristic $2$ from [ZMCTJ26]).

3. **Theorem 3 (Diagonal-Flip Transfer Duality, Palindromic Annihilation & Small-Odd-$q$ Infinite Families):**
   - **Verified in Lean 4 (`TransferDuality.lean`, `CurvesAndFamilies.lean`, `Challenge.lean`):** exact $\widetilde{U}$-conjugation and absorption identities; Forward Transfer Duality for $N = p^t(p^r + G)$, $N = p^t(G p^r + 1)$, and general $N = p^t(G p^{m_A} + p^{m_B})$; Pole-Free Converse Transfer Duality in post-$\widetilde{U}$-conjugation coordinates ($\lambda = 1$, $r_G = -r_0$, and the $A^G B$ trace system); universal **Palindromic Annihilation** (all $G \ge 1$) and **Exact Completeness** for $G \in \{3, 4\}$; affine common-root exclusion for the defining polynomials of $E_3$ ($p \ge 5$), $\widetilde{C}_4$ ($p \ge 3$), and $E_+$ ($p \ge 3$); dual circuits from admissible affine $E_3(F)$ points (covering both Bai's $N = p^t(p^r + 3)$ and the dual $N = p^t(3 p^r + 1)$); the affine coordinate identity on $u \ne 0$ sending an affine solution of $v^2 = -u(u^4 - 6u^2 + 1)$ to a solution of $Y^2 = -(w + 2)(w^2 - 8)$; the integer cubic discriminant polynomial identity matching Bai's degree-8 discriminant factor; unconditional elementary zero-Hasse existence of an admissible affine point and dual circuits for $N = p^t(p^r + 4)$ and $N = p^t(4 p^r + 1)$ over all finite fields with $q \equiv 3 \pmod 4$, $q \ge 11$; and certified affine witnesses yielding dual circuits for $q \in \{13, 17, 25, 29\}$ (with Bai's Table 1 already finding valid $G = 4$ inserts at $q \in \{13, 17, 29\}$, while $q = 25$ and the dual $4p^r + 1$ lengths extend beyond Bai).
   - **Proved in the companion manuscript (outside Lean 4):** the inverse rational map from Bai's $G = 4$ insert variety $C_4$ to $\widetilde{C}_4$ and its birational inverse identities; the smooth projective curve models and genus identifications for $\widetilde{C}_4$ (genus $2$), $E_+$, and $E_3$; the projective extension, degree-two morphism, bi-elliptic quotient, and Jacobian isogeny claims for $\widetilde{C}_4 \to E_+$; Table 1's mod-8 excluded-point counts $(14, 4, 10, 8)$; and the Hasse–Weil point-count bounds for $E_3(\mathbb{F}_q)$ ($q \notin \{3, 5, 7, 11\}$) and $E_+(\mathbb{F}_q)$ ($q \equiv 1 \pmod 4, q \ge 37$).
   - **Novelty qualification (distinguishing the uniform construction from newly covered parameter values):** Our uniform Transfer-Duality / curve constructions produce circuits for $N = p^t(3 p^r + 1)$ ($q \notin \{3, 5, 7, 11\}$) and $N = p^t(p^r + 4), p^t(4 p^r + 1)$ (all odd $q \ge 11$, $r \ge 1$, $t \ge 0$). Certain individual parameter triples overlap earlier results—in particular, the divisibility/lifting family $N = h p^t$ with $h \mid (q - 1)$ [FLSUW95, CCT16] (for example, $q = 27, r = 1, t = 0$ gives $N = 4 \cdot 3 + 1 = 13 \mid 26 = q - 1$, which is already covered by [FLSUW95]), small-parameter coincidences ($3p^r + 1 = p^{r+1} + 1$ at $p = 3$ [ZCTX26b]; $p^r + 4 = 2p^r + 1$ at $p = 3, r = 1$ [Bai26]), finite-table prime certificates for $p \le 97$ in [Bai26], and $p^t$-lifting from $t = 0$ once a base length is known. Outside these overlaps—and in particular at $t = 0$ whenever the odd factor $M \in \{p^r + 4, 4p^r + 1\}$ satisfies $M \nmid (q - 1)$ (automatically true for all sufficiently large $r$ at any fixed odd $q \ge 11$, with $p \ge 5, r \ge 1$ or $p = 3, r \ge 2$ for $p^r + 4$, and all odd $q \ge 11$ for $4p^r + 1$), and for $M = 3p^r + 1$ at $p \ge 5$ with $p^r \equiv 1 \pmod 4$ and $M \nmid (q - 1)$—the construction yields infinitely many genuinely new parameter values for every fixed odd prime power $q \ge 11$ (novelty of individual intermediate triples outside these verified regimes has not been exhaustively checked against all prior lifting/doubling families).

---

## Repository Layout

| Path | Description |
|---|---|
| `DkqOddGirth/Basic.lean` | Model $\Lambda_{k,F}$, explicit edge-transitivity, XCT matrix walk formula, 5-line lower bound $g(\Lambda_{k,F}) \ge g_k$ |
| `DkqOddGirth/Continuant.lean` | Good words $I(w)=1$, circuit doubling, odd & even Continuant Converse |
| `DkqOddGirth/HankelCatalan.lean` | Stieltjes–Hankel equivalence (exact corrected indices), binomial Hankel determinant product formula, pure-integer Catalan congruence |
| `DkqOddGirth/TaylorHensel.lean` | Pure-integer Catalan Taylor–Hensel polynomials, root counting, **Theorem 1** (`theorem1_charZero`, `theorem1_finite_field`) |
| `DkqOddGirth/SylvesterCore.lean` | **Selected Theorem 2 components**: Sylvester Jacobian $\det = (-1)^m, (-1)^{m-1}$, auxiliary $(1 + a w^k)^{-1}$ Hankel specializations $\pm a^k, \pm a^{k+1}$, conditional point-to-circuit bridge |
| `DkqOddGirth/TransferDuality.lean` | **Theorem 3 algebraic core**: $\widetilde{U}$-conjugation, absorption, forward & pole-free converse Transfer Duality, Palindromic Annihilation & $G=3,4$ Completeness |
| `DkqOddGirth/CurvesAndFamilies.lean` | Affine common-root exclusion for $E_3$, $\widetilde{C}_4$, $E_+$; affine coordinate identity $u \ne 0$ from $\widetilde{C}_4$ to $E_+$; Bai's degree-8 integer discriminant identity; elementary zero-Hasse existence & dual circuits ($q \equiv 3 \pmod 4, q \ge 11$); certified affine witnesses $q \in \{13, 17, 25, 29\}$ |
| `Challenge.lean` / `Solution.lean` | Self-contained Palomar Registry challenge specification (29 headline theorems, 10 headline definitions) and solution export |
| `comparator.json` / `formalization.yaml` | Palomar Registry comparator configuration and `v0.4` formalization provenance metadata |
| `CheckAxioms.lean` | Axiom audit (`#print axioms` on 49 headline theorems) |
| `scripts/verify_all.py` | Standalone zero-dependency Python sanity script (checks finite-field walk examples and manuscript table counts; separate from Lean proof verification) |
| `paper/dkq_odd_girth.tex` | Companion LaTeX manuscript |

---

## Verification & Reproduction

Run the standalone Python sanity script locally (requires only Python 3 standard library):

```bash
python3 scripts/verify_all.py
```

Build the Lean 4 library and run the axiom audit (performed automatically on every push in GitHub Actions):

```bash
lake exe cache get
lake build DkqOddGirth
lake env lean CheckAxioms.lean
```

Every audited Lean theorem in `CheckAxioms.lean` depends strictly on `[propext, Classical.choice, Quot.sound]` — with zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, and zero custom axioms.
