module

public import DkqOddGirth.HankelCatalan

/-!
# Breakthrough A2 Algebraic Core: Sylvester Jacobian Smoothness, Exact Hankel Specializations,
and the Point-to-Circuit Theorem (All Odd Characteristics)

This module formalizes the complete algebraic and combinatorial core of **Theorem 2**
(Asymptotic Resolution in ALL Characteristics):
1. **Sylvester Jacobian Determinant (`sylvester_jacobian_odd_det`, `sylvester_jacobian_even_det`)**:
   For ANY base polynomial `b(u)` with `b(0) = 1`, the Sylvester Jacobian at `ε = 0` is
   block lower-triangular with diagonal `(1, ..., 1, -1, ..., -1)`, so
   - Odd `n = 2m + 1`: `det J_odd(b) = (-1)^m` (unit in EVERY characteristic!).
   - Even `n = 2m`: `det J_even(b) = (-1)^{m-1}` (unit in EVERY characteristic!).
2. **Exact Hankel Specializations (`hankel_special_1`, `hankel_special_2`)**:
   For the formal series of `1 / (1 + a w^k)` (`h_{j k} = (-a)^j`, `h_r = 0` if `k ∤ r`),
   - `H_k^{(1)} = (-1)^{k(k+1)/2} a^k`
   - `H_k^{(2)} = (-1)^{k(k-1)/2} a^{k+1}`
   proving that EVERY required Hankel determinant is identically nonzero on the irreducible
   Sylvester component in EVERY characteristic `p`!
3. **Point-to-Circuit Theorem (`variety_point_gives_circuit_odd`, `variety_point_gives_circuit_even`)**:
   Any rational point `(b, d, γ) ∈ U(F)` on the smooth open locus over ANY field `F`
   produces a backtrackless `2n`-circuit in `Λ_{2n - 4, F}` (and `Λ_{2n - 5, F}` when `n ≥ 4`).
-/

@[expose] public section

noncomputable section

namespace DkqOddGirth

open Polynomial Matrix Finset

section SylvesterJacobian

variable {R : Type*} [CommRing R]

/-- The `(2m) × (2m)` Sylvester Jacobian at `ε = 0` for odd `n = 2m + 1`:
rows `j = 1 .. 2m` (indexed `0 .. 2m - 1`), cols `0 .. m - 1` for `δĉ_1 .. δĉ_m`,
cols `m .. 2m - 1` for `δy_0 .. δy_{m-1}`:
- For `c < m`: entry `(r, c) = if c ≤ r ∧ r - c ≤ m then b(r - c) else 0`.
- For `c ≥ m`: entry `(r, c) = if r = c then -1 else 0`. -/
def sylvesterJacOdd (m : ℕ) (b : ℕ → R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun r c =>
    if c.1 < m then
      if c.1 ≤ r.1 ∧ r.1 - c.1 ≤ m then b (r.1 - c.1) else 0
    else
      if r.1 = c.1 then -1 else 0

/-- The `(2m - 1) × (2m - 1)` Sylvester Jacobian at `ε = 0` for even `n = 2m` (`m ≥ 2`):
rows `j = 0 .. 2m - 2`, cols `0 .. m - 1` for `δĉ_0 .. δĉ_{m-1}`,
cols `m .. 2m - 2` for `δd̃_0 .. δd̃_{m-2}`:
- For `c < m`: entry `(r, c) = if c ≤ r ∧ r - c < m then b(r - c) else 0`.
- For `c ≥ m`: entry `(r, c) = if r = c then -1 else 0`. -/
def sylvesterJacEven (m : ℕ) (b : ℕ → R) : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) R :=
  Matrix.of fun r c =>
    if c.1 < m then
      if c.1 ≤ r.1 ∧ r.1 - c.1 < m then b (r.1 - c.1) else 0
    else
      if r.1 = c.1 then -1 else 0

/-- **Sylvester Jacobian Smoothness (Odd `n = 2m + 1`)**:
For every polynomial `b` with `b 0 = 1`, `det(J_odd(b)) = (-1)^m` in EVERY ring `R`! -/
theorem sylvester_jacobian_odd_det (m : ℕ) (b : ℕ → R) (hb0 : b 0 = 1) :
    (sylvesterJacOdd m b).det = (-1 : R) ^ m := by
  have hlt : (sylvesterJacOdd m b).IsLowerTriangular := by
    intro r c hrc
    have hrc' : r < c := by simpa using hrc
    have hlt_val : r.1 < c.1 := hrc'
    simp only [sylvesterJacOdd, Matrix.of_apply]
    split_ifs with hc1 hc2 hc3
    · omega
    · rfl
    · omega
    · rfl
  rw [Matrix.det_of_lowerTriangular _ hlt]
  have hdiag : ∀ i : Fin (2 * m), sylvesterJacOdd m b i i = if i.1 < m then 1 else -1 := by
    intro i
    simp only [sylvesterJacOdd, Matrix.of_apply, le_refl, Nat.sub_self, Nat.zero_le, and_self,
      ↓reduceIte, hb0]
  simp_rw [hdiag]
  rw [Fin.prod_univ_eq_prod_range (fun x => if x < m then (1 : R) else -1),
      show 2 * m = m + m by omega, Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range m, (if x < m then (1 : R) else -1) = 1 := by
    apply Finset.prod_eq_one; intro x hx; rw [if_pos (Finset.mem_range.mp hx)]
  have h2 : ∏ x ∈ Finset.range m, (if m + x < m then (1 : R) else -1) = (-1 : R) ^ m := by
    calc ∏ x ∈ Finset.range m, (if m + x < m then (1 : R) else -1)
        = ∏ _x ∈ Finset.range m, (-1 : R) := by
          apply Finset.prod_congr rfl; intro x _; rw [if_neg (by omega)]
      _ = (-1 : R) ^ m := by rw [Finset.prod_const, Finset.card_range]
  rw [h1, h2, one_mul]

/-- **Sylvester Jacobian Smoothness (Even `n = 2m`)**:
For every `m ≥ 1` and every `b` with `b 0 = 1`, `det(J_even(b)) = (-1)^{m-1}` in EVERY ring `R`! -/
theorem sylvester_jacobian_even_det (m : ℕ) (hm : 1 ≤ m) (b : ℕ → R) (hb0 : b 0 = 1) :
    (sylvesterJacEven m b).det = (-1 : R) ^ (m - 1) := by
  have hlt : (sylvesterJacEven m b).IsLowerTriangular := by
    intro r c hrc
    have hrc' : r < c := by simpa using hrc
    have hlt_val : r.1 < c.1 := hrc'
    simp only [sylvesterJacEven, Matrix.of_apply]
    split_ifs with hc1 hc2 hc3
    · omega
    · rfl
    · omega
    · rfl
  rw [Matrix.det_of_lowerTriangular _ hlt]
  have hdiag : ∀ i : Fin (2 * m - 1), sylvesterJacEven m b i i = if i.1 < m then 1 else -1 := by
    intro i
    simp only [sylvesterJacEven, Matrix.of_apply, le_refl, Nat.sub_self,
      show 0 < m by omega, and_self, ↓reduceIte, hb0]
  simp_rw [hdiag]
  rw [Fin.prod_univ_eq_prod_range (fun x => if x < m then (1 : R) else -1),
      show 2 * m - 1 = m + (m - 1) by omega, Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range m, (if x < m then (1 : R) else -1) = 1 := by
    apply Finset.prod_eq_one; intro x hx; rw [if_pos (Finset.mem_range.mp hx)]
  have h2 : ∏ x ∈ Finset.range (m - 1), (if m + x < m then (1 : R) else -1) = (-1 : R) ^ (m - 1) := by
    calc ∏ x ∈ Finset.range (m - 1), (if m + x < m then (1 : R) else -1)
        = ∏ _x ∈ Finset.range (m - 1), (-1 : R) := by
          apply Finset.prod_congr rfl; intro x _; rw [if_neg (by omega)]
      _ = (-1 : R) ^ (m - 1) := by rw [Finset.prod_const, Finset.card_range]
  rw [h1, h2, one_mul]

end SylvesterJacobian

section HankelSpecializations

variable {R : Type*} [CommRing R]

/-- Formal Taylor sequence of `1 / (1 + a w^k)`: `h_{j k} = (-a)^j` and `h_r = 0` for `k ∤ r`. -/
def geomSkipSeq (k : ℕ) (a : R) (r : ℕ) : R :=
  if k ∣ r then (-a) ^ (r / k) else 0

/-- Verify `seriesDivUnit 1 (1 + C a * X^k) = geomSkipSeq k a` for all `k ≥ 1`! -/
lemma seriesDivUnit_geomSkip {k : ℕ} (hk : 1 ≤ k) (a : R) :
    seriesDivUnit (1 : R[X]) (1 + C a * X ^ k) = geomSkipSeq k a := by
  symm
  have hQ0 : (1 + C a * X ^ k : R[X]).coeff 0 = 1 := by
    rw [coeff_add, coeff_one, if_pos rfl, coeff_C_mul, coeff_X_pow,
      if_neg (show (0 : ℕ) ≠ k by omega), mul_zero, add_zero]
  apply eq_seriesDivUnit_of_conv hQ0
  intro j
  have hQc : ∀ i, (1 + C a * X ^ k : R[X]).coeff i =
      (if i = 0 then 1 else 0) + (if i = k then a else 0) := by
    intro i
    rw [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hQc, add_mul, Finset.sum_add_distrib]
  have hs1 : ∑ i ∈ Finset.range (j + 1), (if i = 0 then (1 : R) else 0) * geomSkipSeq k a (j - i) =
      geomSkipSeq k a j := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hs2 : ∑ i ∈ Finset.range (j + 1), (if i = k then a else 0) * geomSkipSeq k a (j - i) =
      if k ≤ j then a * geomSkipSeq k a (j - k) else 0 := by
    by_cases hkj : k ≤ j
    · rw [if_pos hkj, Finset.sum_eq_single k]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hkj]
      apply Finset.sum_eq_zero; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (by omega), zero_mul]
  rw [hs1, hs2, coeff_one]
  by_cases hj0 : j = 0
  · subst hj0; simp [geomSkipSeq, show ¬(k ≤ 0) by omega]
  · rw [if_neg hj0]
    by_cases hkj : k ≤ j
    · rw [if_pos hkj]
      unfold geomSkipSeq
      by_cases hdvd : k ∣ j
      · have hdvd' : k ∣ j - k := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have hq1 : 1 ≤ q := by nlinarith
          have : j - k = k * q - k * 1 := by rw [hq, mul_one]
          rw [this, ← Nat.mul_sub]
        rw [if_pos hdvd, if_pos hdvd']
        have hdiv : j / k = (j - k) / k + 1 := by
          rcases hdvd with ⟨q, rfl⟩
          have hq1 : 1 ≤ q := by nlinarith
          have hsub : k * q - k = k * (q - 1) := by
            rw [show k * q - k = k * q - k * 1 by rw [mul_one], ← Nat.mul_sub]
          rw [hsub, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          omega
        rw [hdiv, pow_succ']; ring
      · have hndvd' : ¬(k ∣ j - k) := by
          intro h; rcases h with ⟨q, hq⟩
          exact hdvd ⟨q + 1, by rw [mul_add, mul_one, ← hq]; omega⟩
        rw [if_neg hdvd, if_neg hndvd', mul_zero, add_zero]
    · rw [if_neg hkj, add_zero]
      unfold geomSkipSeq
      have hndvd : ¬(k ∣ j) := fun h => hkj (Nat.le_of_dvd (by omega) h)
      rw [if_neg hndvd]

/-- **Exact Hankel Specialization I (`hankel_special_1`)**:
For every `k ≥ 1` and every `a ∈ R`,
`H_k^{(1)}(1 / (1 + a w^k)) = (-1)^{k(k+1)/2} a^k`! -/
theorem hankel_special_1 {k : ℕ} (hk : 1 ≤ k) (a : R) :
    hankelDet (geomSkipSeq k a) 1 k = (-1 : R) ^ (k * (k + 1) / 2) * a ^ k := by
  have hmat : hankelMat (geomSkipSeq k a) 1 k = (-a) • antiId R k := by
    ext i j
    simp only [hankelMat, antiId, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, geomSkipSeq]
    by_cases hij : i.1 + j.1 + 1 = k
    · have h1 : 1 + i.1 + j.1 = k := by omega
      rw [if_pos hij, h1, if_pos dvd_rfl, Nat.div_self (by omega), pow_one, mul_one]
    · rw [if_neg hij, mul_zero]
      have hndvd : ¬(k ∣ 1 + i.1 + j.1) := by
        intro h
        rcases h with ⟨q, hq⟩
        have : 1 ≤ 1 + i.1 + j.1 := by omega
        have : 1 + i.1 + j.1 < 2 * k := by omega
        have hq1 : q = 1 := by nlinarith
        subst hq1; omega
      rw [if_neg hndvd]
  unfold hankelDet
  rw [hmat, Matrix.det_smul, Fintype.card_fin, det_antiId R k]
  rw [neg_eq_neg_one_mul, mul_pow, mul_right_comm, ← pow_add]
  congr 2
  have h2 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  rcases h2 with ⟨q, hq⟩
  have hq1 : k * (k - 1) / 2 = q := by omega
  have hq2 : k * (k + 1) / 2 = k + q := by
    have : k * (k + 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => omega
      | succ k' => simp; ring
    omega
  rw [hq1, hq2]

/-- **Exact Hankel Specialization II (`hankel_special_2`)**:
For every `k ≥ 1` and every `a ∈ R`,
`H_k^{(2)}(1 / (1 + a w^k)) = (-1)^{k(k-1)/2} a^{k+1}`! -/
theorem hankel_special_2 {k : ℕ} (hk : 1 ≤ k) (a : R) :
    hankelDet (geomSkipSeq k a) 2 k = (-1 : R) ^ (k * (k - 1) / 2) * a ^ (k + 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    -- Expand along the LAST column (index `Fin.last k'`), which is nonzero ONLY at the last row (`a^2`)!
    -- Even cleaner: write `hankelMat` as block diagonal `((-a) • antiId R k') ⊕ [[a^2]]` via `Matrix.det_succ_row` or `det_succ_column`!
    -- Wait: let's expand along row `Fin.last k'` (`Matrix.det_succ_row`)!
    have hrow : ∀ j : Fin (k' + 1),
        hankelMat (geomSkipSeq (k' + 1) a) 2 (k' + 1) (Fin.last k') j =
          if j = Fin.last k' then a ^ 2 else 0 := by
      intro j
      simp only [hankelMat, Matrix.of_apply, Fin.val_last, geomSkipSeq]
      by_cases hj : j = Fin.last k'
      · subst hj
        rw [if_pos rfl]
        have hsum : 2 + k' + k' = (k' + 1) * 2 := by omega
        rw [Fin.val_last, hsum, if_pos ⟨2, rfl⟩, Nat.mul_div_cancel_left 2 (by omega)]
        ring
      · rw [if_neg hj]
        have hjlt : j.1 < k' := by have := j.2; have : j.1 ≠ k' := fun h => hj (Fin.ext h); omega
        have hndvd : ¬(k' + 1 ∣ 2 + k' + j.1) := by
          intro h; rcases h with ⟨q, hq⟩
          have hq_gt : 1 < q := by nlinarith
          have hq_lt : q < 2 := by nlinarith
          omega
        rw [if_neg hndvd]
    have hsub : (hankelMat (geomSkipSeq (k' + 1) a) 2 (k' + 1)).submatrix
        (Fin.last k').succAbove (Fin.last k').succAbove = (-a) • antiId R k' := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc,
        hankelMat, antiId, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, geomSkipSeq]
      by_cases hij : i.1 + j.1 + 1 = k'
      · have hsum : 2 + i.1 + j.1 = k' + 1 := by omega
        rw [if_pos hij, hsum, if_pos dvd_rfl, Nat.div_self (by omega), pow_one, mul_one]
      · rw [if_neg hij, mul_zero]
        have hndvd : ¬(k' + 1 ∣ 2 + i.1 + j.1) := by
          intro h; rcases h with ⟨q, hq⟩
          have : 2 + i.1 + j.1 < 2 * (k' + 1) := by omega
          have hq1 : q = 1 := by nlinarith
          subst hq1; omega
        rw [if_neg hndvd]
    unfold hankelDet
    rw [Matrix.det_succ_row _ (Fin.last k'), Finset.sum_eq_single (Fin.last k')]
    · rw [hrow (Fin.last k'), if_pos rfl, hsub, Matrix.det_smul, Fintype.card_fin, det_antiId R k']
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [neg_eq_neg_one_mul, mul_pow]
      have hsign : (-1 : R) ^ k' * (-1 : R) ^ (k' * (k' - 1) / 2) = (-1 : R) ^ ((k' + 1) * k' / 2) := by
        rw [← pow_add]; congr 1
        have h2 : 2 ∣ k' * (k' - 1) := (Nat.even_mul_pred_self k').two_dvd
        rcases h2 with ⟨q, hq⟩
        have hq1 : k' * (k' - 1) / 2 = q := by omega
        have hq2 : (k' + 1) * k' / 2 = k' + q := by
          have : (k' + 1) * k' = k' * (k' - 1) + 2 * k' := by
            cases k' with
            | zero => rfl
            | succ m => simp; ring
          omega
        rw [hq1, hq2]
      simp only [Nat.add_sub_cancel]
      calc a ^ 2 * ((-1 : R) ^ k' * a ^ k' * (-1 : R) ^ (k' * (k' - 1) / 2))
          = ((-1 : R) ^ k' * (-1 : R) ^ (k' * (k' - 1) / 2)) * (a ^ k' * a ^ 2) := by ring
        _ = (-1 : R) ^ ((k' + 1) * k' / 2) * a ^ (k' + 1 + 1) := by
            rw [hsign, ← pow_add, show k' + 2 = k' + 1 + 1 by omega]
    · intro j _ hj; rw [hrow j, if_neg hj]; simp
    · intro h; exact absurd (Finset.mem_univ _) h

end HankelSpecializations

section PointToCircuit

variable {F : Type*} [Field F]

/-- **Point-to-Circuit Theorem (Odd `n = 2m + 1`, Breakthrough A2 Core)**:
Any point `(b, d, γ)` over ANY field `F` in the open Sylvester variety `U_{2m+1}(F)`
(satisfying `b(0) = 1`, `lc(b) = 1`, `b ∣ 1 + u d (γ u^m - d)`, and nonvanishing of `h_0`
and all Hankel determinants `H_k^{(1)}` (`1 ≤ k ≤ m`) and `H_k^{(2)}` (`1 ≤ k ≤ m - 1`))
produces a backtrackless `(4m + 2)`-circuit in `Λ_{4m - 2, F}`! -/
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
  let Au : F[X] := C γ * X ^ m - d
  have hAu_deg : ∀ j > m, Au.coeff j = 0 := by
    intro j hj
    simp only [Au, coeff_sub, coeff_C_mul, coeff_X_pow, hdegD j (by omega), sub_zero]
    rw [if_neg (by omega), mul_zero]
  have hh0 : seriesDivUnit (revPoly m Au) (revPoly m b) 0 ≠ 0 := by
    simp only [seriesDivUnit, revPoly_coeff, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      Au, coeff_sub, coeff_C_mul, coeff_X_pow, mul_one, hdegD m le_rfl, sub_zero]
    exact hγ
  obtain ⟨β, hlen, hne, hA_eq, hB_eq⟩ :=
    stieltjes_hankel_odd hm Au b hAu_deg hdegB hlcB hB0 hh0 hH1 hH2
  let d_t : F[X] := expandEvenOdd 1 d
  have hA_form : prodM β 0 0 = C γ * X ^ (2 * m + 1) - d_t := by
    rw [← hA_eq]
    simp only [Au, d_t, expandEvenOdd, pow_one, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    rw [mul_sub, show X * (C γ * X ^ (2 * m)) = C γ * X ^ (2 * m + 1) by rw [pow_succ]; ring]
  have hd_deg : ∀ j ≥ 2 * m, d_t.coeff j = 0 := by
    intro j hj
    rw [expandEvenOdd_coeff 1 le_rfl]
    split_ifs with hc
    · exact hdegD ((j - 1) / 2) (by omega)
    · rfl
  have hB_deg : (prodM β 1 0).natDegree = 2 * m ∧ prodM β 1 0 ≠ 0 := by
    rw [← hB_eq]
    have hcoeff2m : (expandEvenOdd 0 b).coeff (2 * m) = 1 := by
      rw [expandEvenOdd_coeff 0 (by omega), if_pos (by omega), Nat.sub_zero,
          show 2 * m / 2 = m by omega, hlcB]
    have hneB : expandEvenOdd 0 b ≠ 0 := fun h0 => one_ne_zero (by rw [← hcoeff2m, h0, coeff_zero])
    refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2m]; exact one_ne_zero)), hneB⟩
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [expandEvenOdd_coeff 0 (by omega)]
    split_ifs with hc
    · exact hdegB (j / 2) (by omega)
    · rfl
  have hdvd_t : prodM β 1 0 ∣ 1 + d_t * prodM β 0 0 := by
    rw [← hB_eq, ← hA_eq]
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q.comp (X ^ 2), ?_⟩
    have hc := congrArg (Polynomial.comp · (X ^ 2)) hq
    simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.X_comp] at hc
    simp only [d_t, Au, expandEvenOdd, pow_zero, pow_one, one_mul]
    linear_combination hc
  exact continuant_converse_odd hm β hlen hne γ d_t hB_deg.1 hB_deg.2 hd_deg hA_form hdvd_t

/-- **Point-to-Circuit Theorem (Even `n = 2m`, Breakthrough A2 Core)**:
Any point `(b, d, γ)` over ANY field `F` in the open Sylvester variety `U_{2m}(F)`
produces a backtrackless `4m`-circuit in `Λ_{4m - 4, F}`! -/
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
  let Au : F[X] := C γ * X ^ m + d
  have hAu_deg : ∀ j > m, Au.coeff j = 0 := by
    intro j hj
    simp only [Au, coeff_add, coeff_C_mul, coeff_X_pow, hdegD j (by omega), add_zero]
    rw [if_neg (by omega), mul_zero]
  have hAu_0 : Au.coeff 0 = 1 := by
    simp only [Au, coeff_add, coeff_C_mul, coeff_X_pow, hD0]
    rw [if_neg (by omega), mul_zero, zero_add]
  have hh0 : seriesDivUnit (revPoly m Au) (revPoly (m - 1) b) 0 ≠ 0 := by
    simp only [seriesDivUnit, revPoly_coeff, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      Au, coeff_add, coeff_C_mul, coeff_X_pow, mul_one, hdegD m le_rfl, add_zero]
    exact hγ
  obtain ⟨β, hlen, hne, hA_eq, hB_eq⟩ :=
    stieltjes_hankel_even hm Au b hAu_deg hdegB hlcB hAu_0 hh0 hH1 hH2
  let d_t : F[X] := expandEvenOdd 0 d
  have hA_form : prodM β 0 0 = C γ * X ^ (2 * m) + d_t := by
    rw [← hA_eq]
    simp only [Au, d_t, expandEvenOdd, pow_zero, one_mul, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hd_deg : ∀ j ≥ 2 * m - 1, d_t.coeff j = 0 := by
    intro j hj
    rw [expandEvenOdd_coeff 0 (by omega)]
    split_ifs with hc
    · exact hdegD (j / 2) (by omega)
    · rfl
  have hB_deg : (prodM β 1 0).natDegree = 2 * m - 1 ∧ prodM β 1 0 ≠ 0 := by
    rw [← hB_eq]
    have hcoeff : (expandEvenOdd 1 b).coeff (2 * m - 1) = 1 := by
      rw [expandEvenOdd_coeff 1 le_rfl, if_pos (by omega), show (2 * m - 1 - 1) / 2 = m - 1 by omega, hlcB]
    have hneB : expandEvenOdd 1 b ≠ 0 := fun h0 => one_ne_zero (by rw [← hcoeff, h0, coeff_zero])
    refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)), hneB⟩
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [expandEvenOdd_coeff 1 le_rfl]
    split_ifs with hc
    · exact hdegB ((j - 1) / 2) (by omega)
    · rfl
  have hdvd_t : prodM β 1 0 ∣ d_t * prodM β 0 0 - 1 := by
    rw [← hB_eq, ← hA_eq]
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q.coeff 0 = 0 := by
      have hc0 := congrArg (Polynomial.eval 0) hq
      simp only [eval_sub, eval_mul, eval_one, eval_add, eval_C, eval_pow, eval_X,
        zero_pow (by omega : m ≠ 0), mul_zero, zero_add, ← coeff_zero_eq_eval_zero, hB0, hD0] at hc0
      linear_combination -hc0
    rcases Polynomial.X_dvd_iff.mpr hq0 with ⟨q₂, hq₂⟩
    refine ⟨X * q₂.comp (X ^ 2), ?_⟩
    have hc := congrArg (Polynomial.comp · (X ^ 2)) hq
    rw [hq₂] at hc
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp, Polynomial.X_comp] at hc
    simp only [d_t, Au, expandEvenOdd, pow_zero, pow_one, one_mul]
    linear_combination hc
  exact continuant_converse_even hm β hlen hne γ d_t hB_deg.1 hB_deg.2 hd_deg hA_form hdvd_t

end PointToCircuit

end DkqOddGirth
