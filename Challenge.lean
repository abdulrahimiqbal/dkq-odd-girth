module

public import Mathlib

/-!
# Girth of Lazebnik–Ustimenko Graphs `Λ_{k, F}` and `D(k, q)`: Characteristic-0 & Cubic Finite-Field Thresholds, Sylvester–Hankel Algebraic Core, and Diagonal-Flip Transfer Duality

Self-contained Lean 4 + Mathlib specification of the formally verified theorems accompanying the
preprint *"Asymptotic Resolution and Transfer Duality for the Girth Conjecture of
Lazebnik–Ustimenko Graphs D(k, q) in Odd Characteristic"* (Abdul Rahim Iqbal, Zenodo,
`doi:10.5281/zenodo.25576879`).

We work directly in the Xu–Cheng–Tang algebraic bipartite graph model `Λ_{k, F}` (isomorphic to
Lazebnik–Ustimenko's `D(k, q)` when `F = 𝔽_q`; that classical isomorphism is background and not
re-proved here), formulating girth via `BacktracklessCircuit F k s` (a shortest backtrackless
circuit in a graph is automatically a simple cycle).

### Scope of Formally Proved Theorems in `Challenge.lean`
1. **Universal Girth Lower Bound (Preprint Theorem 1.2(a)):**
   - `DkqOddGirth.girth_lower_bound`: over every field `F` and every `k ≥ 2`, every backtrackless
     circuit of length `2s` in `Λ_{k, F}` satisfies `2s ≥ g_k`.
2. **Exact Characteristic-0 Girth & Explicit Cubic Finite-Field Threshold (Preprint Theorem 1.2(b)–(c)
   & Proposition 4.1 — proved unconditionally end-to-end):**
   - `DkqOddGirth.binomial_hankel_det`: exact binomial Hankel determinant product formula for
     `(1 + w)^{-N}`.
   - `DkqOddGirth.theorem1_charZero`: for every `k ≥ 2` and every characteristic-`0` field `F`
     (including `ℚ` and `ℝ`), `Λ_{k, F}` admits a backtrackless `g_k`-circuit and no shorter
     backtrackless circuit.
   - `DkqOddGirth.theorem1_finite_field`: for every `k ≥ 2`, prime `p ≥ g_k / 2`, and finite field
     `F` of characteristic `p` with `16 * |F| > g_k ^ 3`, `Λ_{k, F}` admits a backtrackless
     `g_k`-circuit and no shorter backtrackless circuit.
3. **Selected Algebraic & Combinatorial Components Supporting Preprint Theorem 1.4
   (Lemmas 5.1, 5.3 & conditional point-to-circuit bridge):**
   - `DkqOddGirth.sylvester_jacobian_odd_det` & `DkqOddGirth.sylvester_jacobian_even_det`:
     exact Sylvester Jacobian determinant `(-1)^m` / `(-1)^{m-1}` in every commutative ring `R`.
   - `DkqOddGirth.hankel_special_1` & `DkqOddGirth.hankel_special_2`: characteristic-free exact
     Hankel specializations `± a^k` and `± a^{k+1}` for the auxiliary series `(1 + a w^k)^{-1}`.
   - `DkqOddGirth.variety_point_gives_circuit_odd` & `DkqOddGirth.variety_point_gives_circuit_even`:
     conditional circuit construction producing a backtrackless `2n`-circuit in `Λ_{2n - 4, F}`
     from any rational point satisfying the Sylvester–Hankel open-locus conditions.
4. **Diagonal-Flip Transfer Duality, Palindromic Annihilation, Checked Affine Curve/Discriminant
   Identities, Elementary Zero-Hasse `q ≡ 3 (mod 4)` Existence, and Small-Field Witnesses
   (Preprint Theorem 1.5 — Theorems 6.3–6.5 & affine/circuit parts of Propositions 6.6–6.8):**
   - `DkqOddGirth.forward_transfer_duality_pr_plus_G`, `forward_transfer_duality_Gpr_plus_1`,
     `forward_transfer_duality_general`: forward transfer duality for `N = p^t (p^r + G)`,
     `N = p^t (G p^r + 1)`, and `N = p^t (G p^{m_A} + p^{m_B})`.
   - `DkqOddGirth.converse_transfer_duality_pole_free`: pole-free converse transfer duality
     (in post-`Ũ`-conjugation `matP_AGB` coordinates, proving `λ = 1`, `r_G = -r₀`, and the
     `A^G B` trace system).
   - `DkqOddGirth.palindromic_annihilation`, `completeness_G3`, `completeness_G4`: palindromic
     annihilation for all `G ≥ 1` and exact completeness for `G ∈ {3, 4}`.
   - `DkqOddGirth.E3_smooth_ge_five`, `E3_gives_dual_circuits`: affine common-root exclusion for
     the defining cubic of `E₃` when `2, 3 ≠ 0`, and dual circuits (`p^t(p^r + 3)` and
     `p^t(3 p^r + 1)`) from any admissible affine `E₃(F)` point.
   - `DkqOddGirth.C4_smooth_all_odd`, `Eplus_smooth_all_odd`, `C4_to_Eplus_morphism`,
     `C4_bai_discriminant_match`: affine common-root exclusion for the defining quintic of `C̃₄`
     and cubic of `E₊` when `2 ≠ 0`, the affine coordinate identity on `u ≠ 0` sending an affine
     `C̃₄` solution to an affine `E₊` solution, and the integer cubic discriminant polynomial
     identity reproducing Bai's degree-8 discriminant factor.
   - `DkqOddGirth.C4_valid_point_exists_mod4_eq3`, `C4_circuits_all_q_mod4_eq3`: elementary
     zero-Hasse existence of an admissible affine `C̃₄` point and dual circuits for all finite
     fields with `|F| ≡ 3 (mod 4)`, `|F| ≥ 11`.
   - `DkqOddGirth.C4_circuits_q13`, `C4_circuits_q17`, `C4_circuits_q25`, `C4_circuits_q29`:
     certified dual circuits from explicit affine witnesses for `q ∈ {13, 17, 25, 29}`.

### Explicitly Outside `Challenge.lean` (Handled in Companion Preprint)
- **Preprint Theorem 1.4:** existence and descent of a smooth geometrically irreducible component
  of the Sylvester variety to `𝔽_p` (Proposition 5.2), generic nonvanishing of the required Hankel
  determinants in the constrained monic polynomial family (Corollary 5.4), the Lang–Weil
  point-counting bound for small odd primes `3 ≤ p < g_k / 2`, and the characteristic-2 theorem of
  Zhang–Meng–Cheng–Tang–Ji (2026).
- **Preprint Theorem 1.5:** the inverse rational map from Bai's `G = 4` insert variety `C₄` to
  the affine curve `C̃₄` and its birational inverse identities; the smooth projective models and
  genus identifications for `C̃₄` (genus 2), `E₊`, and `E₃`; the projective extension, degree-2
  claim, bi-elliptic quotient identification, and Jacobian isogeny of `C̃₄ → E₊`; Table 1's mod-8
  excluded-point counts; and the Hasse–Weil point-count bounds for `E₃(𝔽_q)` (`q ∉ {3, 5, 7, 11}`)
  and `E₊(𝔽_q)` (`q ≡ 1 (mod 4)`, `q ≥ 37`).
-/

@[expose] public section

noncomputable section

namespace DkqOddGirth

open Polynomial Matrix Finset

/-- The conjectured girth value `g_k = k + 4` (even `k`) or `k + 5` (odd `k`). -/
def gk (k : ℕ) : ℕ :=
  if k % 2 = 0 then k + 4 else k + 5

section GraphModel

variable {F : Type*} [Field F]

/-- Left vertex `[l] = (l_0, l_1, ..., l_k) ∈ F^{k+1}` with `l_1 = l_2` (when `k ≥ 2`). -/
@[ext]
structure LeftVertex (F : Type*) (k : ℕ) where
  coord : Fin (k + 1) → F
  h12 : ∀ h2 : 2 ≤ k,
    coord ⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) h2)⟩ =
    coord ⟨2, Nat.lt_succ_of_le h2⟩

/-- Right vertex `⟨r⟩ = (r_0, r_1, ..., r_k) ∈ F^{k+1}` with `r_1 = 0` (when `k ≥ 1`). -/
@[ext]
structure RightVertex (F : Type*) [Zero F] (k : ℕ) where
  coord : Fin (k + 1) → F
  h1 : ∀ h1 : 1 ≤ k, coord ⟨1, Nat.lt_succ_of_le h1⟩ = 0

/-- Safe coordinate accessor returning `0` beyond `k`. -/
def LeftVertex.get {k : ℕ} (l : LeftVertex F k) (i : ℕ) : F :=
  if h : i ≤ k then l.coord ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- Safe coordinate accessor returning `0` beyond `k`. -/
def RightVertex.get {k : ℕ} (r : RightVertex F k) (i : ℕ) : F :=
  if h : i ≤ k then r.coord ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- Adjacency relation `[l] ~ ⟨r⟩` in `Λ_{k, F}`. -/
def Adj {k : ℕ} (l : LeftVertex F k) (r : RightVertex F k) : Prop :=
  ∀ i, 2 ≤ i → i ≤ k →
    l.get i + r.get i =
      if i % 4 = 2 ∨ i % 4 = 3 then r.get 0 * l.get (i - 2) else l.get 0 * r.get (i - 2)

/-- A backtrackless circuit of length `2 * s` (`s ≥ 2`) in `Λ_{k, F}`. -/
structure BacktracklessCircuit (F : Type*) [Field F] (k s : ℕ) where
  hs : 2 ≤ s
  L : Fin s → LeftVertex F k
  R : Fin s → RightVertex F k
  adj_LR : ∀ j : Fin s, Adj (L j) (R j)
  adj_RL : ∀ j : Fin s,
    Adj (L ⟨(j.1 + 1) % s, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs)⟩) (R j)
  ne_L : ∀ j : Fin s,
    L j ≠ L ⟨(j.1 + 1) % s, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs)⟩
  ne_R : ∀ j : Fin s,
    R j ≠ R ⟨(j.1 + 1) % s, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs)⟩

/-- **Universal Girth Lower Bound (Preprint Theorem 1.2(a)):**
Over every field `F` and every `k ≥ 2`, every backtrackless circuit of length `2s` in `Λ_{k, F}`
satisfies `2s ≥ g_k`. -/
theorem girth_lower_bound {k s : ℕ} (hk : 2 ≤ k) (C : BacktracklessCircuit F k s) :
    gk k ≤ 2 * s := by
  sorry

end GraphModel

section HankelBasics

variable {R : Type*} [CommRing R]

/-- The `k × k` Hankel matrix `H_k^{(r)}(h) = (h_{r + i + j})_{0 ≤ i, j < k}`. -/
def hankelMat (h : ℕ → R) (r k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => h (r + i.1 + j.1)

/-- The `k × k` Hankel determinant `H_k^{(r)}(h)`. -/
def hankelDet (h : ℕ → R) (r k : ℕ) : R :=
  (hankelMat h r k).det

/-- Exact recursive formal series coefficients of `P(w) / Q(w)` when `Q.coeff 0 = 1`. -/
def seriesDivUnit (P Q : R[X]) : ℕ → R
  | 0 => P.coeff 0
  | j + 1 => P.coeff (j + 1) -
      ∑ i ∈ Finset.range (j + 1), Q.coeff (i + 1) * seriesDivUnit P Q (j - i)

end HankelBasics

section StieltjesHankel

variable {F : Type*} [Field F]

/-- Reverse of a polynomial `p` of formal degree `d`: `∑_{i=0}^d p_i w^{d - i}`. -/
def revPoly (d : ℕ) (p : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i)

end StieltjesHankel

section BinomialHankel

/-- Taylor sequence of `(1 + w)^{-N}` in `ℤ`: `h_j = (-1)^j C(N - 1 + j, N - 1)`. -/
def binomNegSeq (N : ℕ) (j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (Nat.choose (N - 1 + j) (N - 1) : ℤ)

/-- **Exact Binomial Hankel Determinant Product Formula (Preprint Proposition 4.1):**
For every `N ≥ 1`, `r : ℕ`, and `1 ≤ k ≤ N`, in `ℚ`:
`H_k^{(r)}((1+w)^{-N}) * ∏_{i=0}^{k-1} ((N-1-i)! * (r+k-1+i)!)`
`= (-1)^{k r + k(k-1)/2} * ∏_{i=0}^{k-1} ((N-1+r+i)! * i!)`. -/
theorem binomial_hankel_det {N r k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ((hankelDet (binomNegSeq N) r k : ℤ) : ℚ) *
      (∏ i ∈ Finset.range k, (((N - 1 - i).factorial : ℚ) * ((r + k - 1 + i).factorial : ℚ))) =
    (-1 : ℚ) ^ (k * r + k * (k - 1) / 2) *
      (∏ i ∈ Finset.range k, (((N - 1 + r + i).factorial : ℚ) * (i.factorial : ℚ))) := by
  sorry

end BinomialHankel

section MainTheorem1

/-- **Characteristic-0 Girth Resolution (Preprint Theorem 1.2(b)):**
For every integer `k ≥ 2` and every field `F` of characteristic `0` (including `ℚ` and `ℝ`),
`Λ_{k, F}` has exact girth `g_k`: it admits a backtrackless circuit of length `g_k`, and every
backtrackless circuit has length `≥ g_k`. -/
theorem theorem1_charZero {F : Type*} [Field F] [CharZero F] {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (BacktracklessCircuit F k (gk k / 2)) ∧
    (∀ s, BacktracklessCircuit F k s → gk k ≤ 2 * s) := by
  sorry

/-- **Explicit Cubic Finite-Field Threshold (Preprint Theorem 1.2(c)):**
For every integer `k ≥ 2`, every prime `p ≥ g_k / 2`, and every finite field `F` of
characteristic `p` satisfying `16 * |F| > g_k ^ 3`, `Λ_{k, F}` has exact girth `g_k`. -/
theorem theorem1_finite_field {F : Type*} [Field F] [Fintype F] {p k : ℕ}
    (hp : Nat.Prime p) (hcp : CharP F p) (hk : 2 ≤ k)
    (hp_ge : gk k / 2 ≤ p) (hq : (gk k) ^ 3 < 16 * Fintype.card F) :
    Nonempty (BacktracklessCircuit F k (gk k / 2)) ∧
    (∀ s, BacktracklessCircuit F k s → gk k ≤ 2 * s) := by
  sorry

end MainTheorem1

section SylvesterJacobian

variable {R : Type*} [CommRing R]

/-- The `(2m) × (2m)` Sylvester Jacobian at `ε = 0` for odd `n = 2m + 1`. -/
def sylvesterJacOdd (m : ℕ) (b : ℕ → R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun r c =>
    if c.1 < m then
      if c.1 ≤ r.1 ∧ r.1 - c.1 ≤ m then b (r.1 - c.1) else 0
    else
      if r.1 = c.1 then -1 else 0

/-- The `(2m - 1) × (2m - 1)` Sylvester Jacobian at `ε = 0` for even `n = 2m` (`m ≥ 1`). -/
def sylvesterJacEven (m : ℕ) (b : ℕ → R) : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) R :=
  Matrix.of fun r c =>
    if c.1 < m then
      if c.1 ≤ r.1 ∧ r.1 - c.1 < m then b (r.1 - c.1) else 0
    else
      if r.1 = c.1 then -1 else 0

/-- **Sylvester Jacobian Smoothness — Odd (Preprint Lemma 5.1):**
For every `b` with `b 0 = 1`, `det(J_odd(b)) = (-1)^m` in every commutative ring `R`. -/
theorem sylvester_jacobian_odd_det (m : ℕ) (b : ℕ → R) (hb0 : b 0 = 1) :
    (sylvesterJacOdd m b).det = (-1 : R) ^ m := by
  sorry

/-- **Sylvester Jacobian Smoothness — Even (Preprint Lemma 5.1):**
For every `m ≥ 1` and every `b` with `b 0 = 1`, `det(J_even(b)) = (-1)^{m-1}` in every
commutative ring `R`. -/
theorem sylvester_jacobian_even_det (m : ℕ) (hm : 1 ≤ m) (b : ℕ → R) (hb0 : b 0 = 1) :
    (sylvesterJacEven m b).det = (-1 : R) ^ (m - 1) := by
  sorry

end SylvesterJacobian

section HankelSpecializations

variable {R : Type*} [CommRing R]

/-- Formal Taylor sequence of `1 / (1 + a w^k)`: `h_{j k} = (-a)^j` and `h_r = 0` for `k ∤ r`. -/
def geomSkipSeq (k : ℕ) (a : R) (r : ℕ) : R :=
  if k ∣ r then (-a) ^ (r / k) else 0

/-- **Characteristic-Free Hankel Specialization I (Preprint Lemma 5.3):**
For every `k ≥ 1` and every `a ∈ R`, `H_k^{(1)}(1 / (1 + a w^k)) = (-1)^{k(k+1)/2} a^k`. -/
theorem hankel_special_1 {k : ℕ} (hk : 1 ≤ k) (a : R) :
    hankelDet (geomSkipSeq k a) 1 k = (-1 : R) ^ (k * (k + 1) / 2) * a ^ k := by
  sorry

/-- **Characteristic-Free Hankel Specialization II (Preprint Lemma 5.3):**
For every `k ≥ 1` and every `a ∈ R`, `H_k^{(2)}(1 / (1 + a w^k)) = (-1)^{k(k-1)/2} a^{k+1}`. -/
theorem hankel_special_2 {k : ℕ} (hk : 1 ≤ k) (a : R) :
    hankelDet (geomSkipSeq k a) 2 k = (-1 : R) ^ (k * (k - 1) / 2) * a ^ (k + 1) := by
  sorry

end HankelSpecializations

section PointToCircuit

variable {F : Type*} [Field F]

/-- **Point-to-Circuit Bridge — Odd (Preprint Theorem 1.4 Algebraic Core):**
Any rational point `(b, d, γ)` on the Sylvester–Hankel open locus `U_{2m+1}(F)` produces a
backtrackless `(4m + 2)`-circuit in `Λ_{4m - 2, F}`. -/
theorem variety_point_gives_circuit_odd {m : ℕ} (hm : 1 ≤ m)
    (b d : F[X]) (γ : F)
    (hdegB : ∀ j > m, b.coeff j = 0) (hlcB : b.coeff m = 1) (hB0 : b.coeff 0 = 1)
    (hdegD : ∀ j ≥ m, d.coeff j = 0)
    (hdvd : b ∣ 1 + X * d * (C γ * X ^ m - d))
    (hγ : γ ≠ 0)
    (hH1 : ∀ k, 1 ≤ k → k ≤ m →
      hankelDet (seriesDivUnit (revPoly m (C γ * X ^ m - d)) (revPoly m b)) 1 k ≠ 0)
    (hH2 : ∀ k, 1 ≤ k → k ≤ m - 1 →
      hankelDet (seriesDivUnit (revPoly m (C γ * X ^ m - d)) (revPoly m b)) 2 k ≠ 0) :
    Nonempty (BacktracklessCircuit F (2 * (2 * m + 1) - 4) (2 * m + 1)) := by
  sorry

/-- **Point-to-Circuit Bridge — Even (Preprint Theorem 1.4 Algebraic Core):**
Any rational point `(b, d, γ)` on the Sylvester–Hankel open locus `U_{2m}(F)` produces a
backtrackless `4m`-circuit in `Λ_{4m - 4, F}`. -/
theorem variety_point_gives_circuit_even {m : ℕ} (hm : 2 ≤ m)
    (b d : F[X]) (γ : F)
    (hdegB : ∀ j > m - 1, b.coeff j = 0) (hlcB : b.coeff (m - 1) = 1) (hB0 : b.coeff 0 = 1)
    (hdegD : ∀ j ≥ m, d.coeff j = 0) (hD0 : d.coeff 0 = 1)
    (hdvd : b ∣ d * (C γ * X ^ m + d) - 1)
    (hγ : γ ≠ 0)
    (hH1 : ∀ k, 1 ≤ k → k ≤ m - 1 →
      hankelDet (seriesDivUnit (revPoly m (C γ * X ^ m + d)) (revPoly (m - 1) b)) 1 k ≠ 0)
    (hH2 : ∀ k, 1 ≤ k → k ≤ m - 1 →
      hankelDet (seriesDivUnit (revPoly m (C γ * X ^ m + d)) (revPoly (m - 1) b)) 2 k ≠ 0) :
    Nonempty (BacktracklessCircuit F (2 * (2 * m) - 4) (2 * m)) := by
  sorry

end PointToCircuit

section UtildeConjugation

/-- Diagonal-flip block matrix `M(r, z) = diag(r, 1) * F(z) = [[r, r z], [z, 1]]`. -/
def matMy {R : Type*} [CommRing R] (r : R) (z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![r, r * z; z, 1]

end UtildeConjugation

section TransferDualityTheorems

variable {F : Type*} [Field F]

/-- The `A^G B` trace-system matrix `P(y) = M(r_0, y) M(s_1, y) ⋯ M(s_{G-1}, y) diag(r_G, 1)`. -/
def matP_AGB (rs : List F) (rLast : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  (rs.foldl (fun M r => M * matMy (C r) X) 1) * !![C rLast, 0; 0, 1]

/-- A tuple `(rs, rLast)` of length `G + 1` is an admissible `A^G B` solution if every entry lies
in `F \ {0, -1}`, `tr(P(y)) = ∏ (1 + r_i)`, and `P_{01}(y) + P_{10}(y) = 0`. -/
structure ValidAGBSol (F : Type*) [Field F] where
  rs : List F
  rLast : F
  hG : 1 ≤ rs.length
  hrs_ne0 : ∀ r ∈ rs, r ≠ 0
  hrs_ne_neg1 : ∀ r ∈ rs, 1 + r ≠ 0
  hrLast_ne0 : rLast ≠ 0
  hrLast_ne_neg1 : 1 + rLast ≠ 0
  htr : (matP_AGB rs rLast).trace = C ((rs.map (1 + ·)).prod * (1 + rLast))
  hoff : matP_AGB rs rLast 0 1 + matP_AGB rs rLast 1 0 = 0

/-- **Forward Transfer Duality I (`N = p^t (p^r + G)`, Preprint Theorem 6.3 / Theorem 1.5(a)):**
Every admissible `A^G B` solution over a field `F` of odd prime characteristic `p` yields a
backtrackless `2N`-circuit in `Λ_{2N - 4, F}` for `N = p^t (p^r + G)` (`r ≥ 1`, `t ≥ 0`). -/
theorem forward_transfer_duality_pr_plus_G {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (S : ValidAGBSol F) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N := p ^ t * (p ^ r + S.rs.length)
    Nonempty (BacktracklessCircuit F (2 * N - 4) N) := by
  sorry

/-- **Forward Transfer Duality II (`N = p^t (G p^r + 1)`, Preprint Theorem 6.3 / Theorem 1.5(a)):**
The exact dual length `N = p^t (G p^r + 1)` from the same admissible `A^G B` solution `S`. -/
theorem forward_transfer_duality_Gpr_plus_1 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (S : ValidAGBSol F) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N := p ^ t * (S.rs.length * p ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N - 4) N) := by
  sorry

/-- **Forward Transfer Duality III (`N = p^t (G p^{m_A} + p^{m_B})`, Preprint Theorem 6.3):**
General dual lengths `N = p^t (G p^{m_A} + p^{m_B})` (`m_A, m_B ≥ 1`, `t ≥ 0`). -/
theorem forward_transfer_duality_general {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (S : ValidAGBSol F) {mA mB : ℕ} (hmA : 1 ≤ mA) (hmB : 1 ≤ mB) (t : ℕ) :
    let N := p ^ t * (S.rs.length * p ^ mA + p ^ mB)
    Nonempty (BacktracklessCircuit F (2 * N - 4) N) := by
  sorry

/-- **Pole-Free Converse Transfer Duality (Preprint Theorem 6.4 / Theorem 1.5(a)):**
In post-`Ũ`-conjugation coordinates `(rs, rLast, lam)`, the two conjugated trace equations of a
pole-free insert force `lam = 1`, `rLast = -r₀`, and the `A^G B` trace system. -/
theorem converse_transfer_duality_pole_free (h2 : (2 : F) ≠ 0)
    (rs : List F) (rLast lam : F) (hG : 1 ≤ rs.length)
    (hrs_ne0 : ∀ r ∈ rs, r ≠ 0) (hrs_ne_neg1 : ∀ r ∈ rs, 1 + r ≠ 0)
    (hrLast_ne0 : rLast ≠ 0) (hrLast_ne_neg1 : 1 + rLast ≠ 0)
    (h1 : let P := matP_AGB rs rLast
          let C0 := (rs.map (1 + ·)).prod * (1 + rLast)
          X * P 0 0 + C (1 - lam) * P 0 1 + C lam * X * P 1 1 = C C0 * X)
    (h2_eq : let P := matP_AGB rs rLast
          let C0 := (rs.map (1 + ·)).prod * (1 + rLast)
          X * P 0 0 + (C (1 - lam) + C lam * X ^ 2) * P 0 1 + X ^ 2 * P 1 0 + X * P 1 1 = C C0 * X) :
    lam = 1 ∧
    (∀ r0 rest, rs = r0 :: rest → rLast = -r0) ∧
    (matP_AGB rs rLast).trace = C ((rs.map (1 + ·)).prod * (1 + rLast)) ∧
    matP_AGB rs rLast 0 1 + matP_AGB rs rLast 1 0 = 0 := by
  sorry

/-- **Palindromic Annihilation Theorem (Preprint Theorem 6.5 / Theorem 1.5(b)):**
For every `G ≥ 1`, every `r₀ ∈ F`, and every palindromic middle tuple `mid`,
`P_{01}(y) + P_{10}(y) = 0` holds identically. -/
theorem palindromic_annihilation (r0 : F) (mid : List F) (hpal : mid.reverse = mid) :
    matP_AGB (r0 :: mid) (-r0) 0 1 + matP_AGB (r0 :: mid) (-r0) 1 0 = 0 := by
  sorry

/-- **Exact Palindromic Completeness for `G = 3` (Preprint Theorem 6.5):**
Every solution `(r₀, s₁, s₂, -r₀)` with `r₀ ≠ 0` to `P_{01}(y) + P_{10}(y) = 0` satisfies `s₁ = s₂`. -/
theorem completeness_G3 {r0 s1 s2 : F} (hr0 : r0 ≠ 0)
    (hoff : matP_AGB [r0, s1, s2] (-r0) 0 1 + matP_AGB [r0, s1, s2] (-r0) 1 0 = 0) :
    s1 = s2 := by
  sorry

/-- **Exact Palindromic Completeness for `G = 4` (Preprint Theorem 6.5):**
Every solution `(r₀, s₁, s₂, s₃, -r₀)` with `r₀ ≠ 0` and `1 + s₂ ≠ 0` to
`P_{01}(y) + P_{10}(y) = 0` satisfies `s₁ = s₃`. -/
theorem completeness_G4 {r0 s1 s2 s3 : F} (hr0 : r0 ≠ 0) (hs2 : 1 + s2 ≠ 0)
    (hoff : matP_AGB [r0, s1, s2, s3] (-r0) 0 1 + matP_AGB [r0, s1, s2, s3] (-r0) 1 0 = 0) :
    s1 = s3 := by
  sorry

end TransferDualityTheorems

section CurveE3

variable {F : Type*} [Field F]

/-- **Affine Common-Root Exclusion for the Defining Cubic of `E₃` when `2, 3 ≠ 0` (Preprint Theorem 1.5(c)).** -/
theorem E3_smooth_ge_five (s : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    let f := s * (s + 2) * (2 * s + 1)
    let df := 2 + 10 * s + 6 * s ^ 2
    ¬(f = 0 ∧ df = 0) := by
  sorry

/-- **Dual Circuits from Admissible `E₃(F)` Points (Preprint Theorem 1.5(c)):**
Any admissible point on `E₃(F)` yields backtrackless `2N`-circuits in `Λ_{2N - 4, F}` for both
`N = p^t (p^r + 3)` and `N = p^t (3 p^r + 1)`. -/
theorem E3_gives_dual_circuits {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (s1 y : F) (hcurve : y ^ 2 = s1 * (s1 + 2) * (2 * s1 + 1))
    (hs1_0 : s1 ≠ 0) (hs1_neg1 : 1 + s1 ≠ 0) (h2s1 : 2 * s1 + 1 ≠ 0)
    (hr0_0 : y * (2 * s1 + 1)⁻¹ ≠ 0)
    (hr0_1 : 1 + y * (2 * s1 + 1)⁻¹ ≠ 0)
    (hr0_neg1 : 1 + -(y * (2 * s1 + 1)⁻¹) ≠ 0)
    {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := p ^ t * (p ^ r + 3)
    let N2 := p ^ t * (3 * p ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit F (2 * N2 - 4) N2) := by
  sorry

end CurveE3

section CurveC4

variable {F : Type*} [Field F]

/-- **Affine Common-Root Exclusion for the Defining Quintic of `C̃₄` in Odd Characteristic (Preprint Proposition 6.6(a)).** -/
theorem C4_smooth_all_odd (u : F) (h2 : (2 : F) ≠ 0) :
    let f := -u * (u ^ 4 - 6 * u ^ 2 + 1)
    let df := -1 + 18 * u ^ 2 - 5 * u ^ 4
    ¬(f = 0 ∧ df = 0) := by
  sorry

/-- **Affine Common-Root Exclusion for the Defining Cubic of `E₊` in Odd Characteristic
(Preprint Proposition 6.8(a)).** -/
theorem Eplus_smooth_all_odd (w : F) (h2 : (2 : F) ≠ 0) :
    let g := -(w + 2) * (w ^ 2 - 8)
    let dg := 8 - 4 * w - 3 * w ^ 2
    ¬(g = 0 ∧ dg = 0) := by
  sorry

/-- **Affine Coordinate Identity on `u ≠ 0` from `C̃₄` to `E₊` (Preprint Proposition 6.8(a)).**
Verifies that `(u, v) ↦ (u + u⁻¹, v (u + 1) / u²)` maps an affine solution of
`v² = -u(u⁴ - 6u² + 1)` with `u ≠ 0` to a solution of `Y² = -(w + 2)(w² - 8)`. -/
theorem C4_to_Eplus_morphism {u v : F} (hu : u ≠ 0)
    (hcurve : v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1)) :
    let w := u + u⁻¹
    let Y := v * (u + 1) * (u ^ 2)⁻¹
    Y ^ 2 = -(w + 2) * (w ^ 2 - 8) := by
  sorry

/-- **Integer Cubic Discriminant Identity Matching Bai's Degree-8 Factor (Preprint Proposition 6.6(b)).** -/
theorem C4_bai_discriminant_match (a : ℤ) :
    let c3 := (1 + a) ^ 2
    let c2 := -2 * (1 + a) ^ 2 + (1 - a) ^ 2
    let c1 := -(1 + a) ^ 2 + 2 * (1 - a) ^ 2
    let c0 := -(1 - a) ^ 2
    c2 ^ 2 * c1 ^ 2 - 4 * c3 * c1 ^ 3 - 4 * c2 ^ 3 * c0 - 27 * c3 ^ 2 * c0 ^ 2 +
      18 * c3 * c2 * c1 * c0 =
      -16 * (a ^ 8 + 76 * a ^ 6 - 282 * a ^ 4 + 76 * a ^ 2 + 1) := by
  sorry

/-- **Elementary Zero-Hasse Admissible Point Existence on `C̃₄(F)` for All `q ≡ 3 (mod 4)`, `q ≥ 11`
(Preprint Proposition 6.7).** -/
theorem C4_valid_point_exists_mod4_eq3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h4 : Fintype.card F % 4 = 3) (h11 : 11 ≤ Fintype.card F) :
    ∃ u v : F,
      v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1) ∧
      u ≠ 0 ∧ u ^ 2 - 2 * u - 1 ≠ 0 ∧ u ^ 2 + 2 * u - 1 ≠ 0 ∧ v ≠ 0 ∧
      1 + -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹ ≠ 0 ∧
      1 + (v * (u ^ 2 - 2 * u - 1)⁻¹) ^ 2 ≠ 0 ∧
      1 + (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹ ≠ 0 ∧
      1 + -((-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹) ≠ 0 := by
  sorry

/-- **Unconditional Infinite Dual Families for All `q ≡ 3 (mod 4)`, `q ≥ 11` (Preprint Proposition 6.7 /
Theorem 1.5(d)):**
Produces backtrackless `2N`-circuits in `Λ_{2N - 4, F}` for both `N = p^t (p^r + 4)` and
`N = p^t (4 p^r + 1)` (`r ≥ 1`, `t ≥ 0`). -/
theorem C4_circuits_all_q_mod4_eq3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (h4 : Fintype.card F % 4 = 3) (h11 : 11 ≤ Fintype.card F)
    {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := p ^ t * (p ^ r + 4)
    let N2 := p ^ t * (4 * p ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit F (2 * N2 - 4) N2) := by
  sorry

instance instFactPrime13 : Fact (Nat.Prime 13) :=
  ⟨@of_decide_eq_true (Nat.Prime 13) (Nat.decidablePrime 13) rfl⟩
instance instFactPrime17 : Fact (Nat.Prime 17) :=
  ⟨@of_decide_eq_true (Nat.Prime 17) (Nat.decidablePrime 17) rfl⟩
instance instFactPrime29 : Fact (Nat.Prime 29) :=
  ⟨@of_decide_eq_true (Nat.Prime 29) (Nat.decidablePrime 29) rfl⟩

/-- **Certified Dual Circuits over `𝔽₁₃` (Preprint Proposition 6.8).** -/
theorem C4_circuits_q13 {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 13 ^ t * (13 ^ r + 4)
    let N2 := 13 ^ t * (4 * 13 ^ r + 1)
    Nonempty (BacktracklessCircuit (ZMod 13) (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit (ZMod 13) (2 * N2 - 4) N2) := by
  sorry

/-- **Certified Dual Circuits over `𝔽₁₇` (Preprint Proposition 6.8).** -/
theorem C4_circuits_q17 {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 17 ^ t * (17 ^ r + 4)
    let N2 := 17 ^ t * (4 * 17 ^ r + 1)
    Nonempty (BacktracklessCircuit (ZMod 17) (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit (ZMod 17) (2 * N2 - 4) N2) := by
  sorry

/-- **Certified Dual Circuits over `𝔽₂₉` (Preprint Proposition 6.8).** -/
theorem C4_circuits_q29 {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 29 ^ t * (29 ^ r + 4)
    let N2 := 29 ^ t * (4 * 29 ^ r + 1)
    Nonempty (BacktracklessCircuit (ZMod 29) (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit (ZMod 29) (2 * N2 - 4) N2) := by
  sorry

/-- **Certified Dual Circuits over `𝔽₂₅` (Preprint Proposition 6.8).** -/
theorem C4_circuits_q25 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 5] (h25 : Fintype.card F = 25) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 5 ^ t * (5 ^ r + 4)
    let N2 := 5 ^ t * (4 * 5 ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit F (2 * N2 - 4) N2) := by
  sorry

end CurveC4

end DkqOddGirth
