import DkqOddGirth.Continuant
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Breakthrough B: Diagonal-Flip Transfer Duality, Palindromic Annihilation & Completeness

This module formalizes the full algebraic core of **Theorem 3**:
1. **Frobenius Power Lemma (`frob_pow_odd_char`, `isGood_replicate_pow`)**:
   In odd characteristic `p`, `tr A = 1` implies
   `2 • A^{p^r} = I + (1 - 4 det A)^{(p^r - 1)/2} • (2 • A - I)` and `tr(A^{p^r}) = 1`,
   giving `p^t`-fold repetition lifting for all good words.
2. **Exact `Ũ`-Conjugation & Absorption Identities (`U_tilde_conj_A`, `U_tilde_conj_block`,
   `T_absorption`, `U_tilde_conj_diag_lam`)**:
   Working purely in the polynomial ring `F[y]` via the injective substitution `x = (y^2 - 1) / 4`,
   with `Ũ = [[2x + 1, y], [1, y]]` and `F(y) = [[1, y], [y, 1]]`.
3. **Forward Transfer Duality Theorem (`forward_transfer_duality_pr_plus_G`,
   `forward_transfer_duality_Gpr_plus_1`, `forward_transfer_duality_general`)**:
   Any valid solution `(r₀, s₁, ..., s_{G-1}, r_G)` of the `A^G B` trace system produces good words
   (and hence backtrackless circuits in `Λ_{2N-4, F}`) of lengths `N = p^t (p^r + G)`,
   `N = p^t (G p^r + 1)`, and `N = p^t (G p^{m_A} + p^{m_B})`!
4. **Pole-Free Converse Transfer Duality Theorem (`converse_transfer_duality_pole_free`)**:
   Every pole-free insert `Y = (y₁, ..., y_{G+2})` (`b₁, ..., b_G ≠ 0`) for `((1), 2)` satisfies
   `λ = 1` (by our 3-line proof at `y = 0`), `r_G = -r₀` (at `y = 1`), and yields a valid
   solution of the `A^G B` trace system!
5. **Palindromic Annihilation Theorem (`palindromic_annihilation`)** for ALL `G ≥ 1`, and
   **Exact Completeness (`completeness_G3`, `completeness_G4`)** for `G = 3, 4`!
-/

noncomputable section

namespace DkqOddGirth

open Polynomial Matrix Finset

section FrobeniusLemma

/-- Commuting binomial Frobenius identity in prime characteristic `p`:
if `Commute a b` in a ring `S` of characteristic `p`, then `(a + b)^p = a^p + b^p`. -/
lemma commute_add_pow_prime {S : Type*} [Ring S] {p : ℕ} (hp : Nat.Prime p) [CharP S p]
    {a b : S} (hcomm : Commute a b) : (a + b) ^ p = a ^ p + b ^ p := by
  rw [hcomm.add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
  rw [Finset.sum_eq_single 0]
  · simp [add_comm]
  · intro m hm hm0
    have hm' := Finset.mem_range.mp hm
    have hdvd : p ∣ Nat.choose p m := hp.dvd_choose_self hm0 hm'
    rw [(CharP.cast_eq_zero_iff S p _).mpr hdvd, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hp.pos) h

lemma commute_add_pow_prime_pow {S : Type*} [Ring S] {p : ℕ} (hp : Nat.Prime p) [CharP S p]
    {a b : S} (hcomm : Commute a b) : ∀ r : ℕ, (a + b) ^ (p ^ r) = a ^ (p ^ r) + b ^ (p ^ r) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih]
    have hc : Commute (a ^ p ^ r) (b ^ p ^ r) := hcomm.pow_pow _ _
    rw [commute_add_pow_prime hp hc, ← pow_mul, ← pow_mul]

/-- Matrix ring inherits `CharP` from its base commutative ring. -/
lemma charP_matrix {R : Type*} [CommRing R] {p : ℕ} [CharP R p] :
    CharP (Matrix (Fin 2) (Fin 2) R) p := by
  constructor
  intro n
  constructor
  · intro h
    have h00 := congrArg (fun M => M 0 0) h
    simp only [Matrix.natCast_apply, Matrix.of_apply, ↓reduceIte, Matrix.zero_apply] at h00
    exact (CharP.cast_eq_zero_iff R p n).mp h00
  · intro hdvd
    ext i j
    have hn0 : (n : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr hdvd
    simp [Matrix.natCast_apply, hn0]

/-- **Frobenius Power Lemma (`frob_pow_odd_char`)**:
Over any commutative ring `R` of odd prime characteristic `p` (`p ≠ 2`), for every `2 × 2` matrix
`A ∈ M₂(R)` with `tr A = 1` and `δ = 1 - 4 det A`, for all `r : ℕ`:
`2 • A^{p^r} = I + δ^{(p^r - 1)/2} • (2 • A - I)`. -/
theorem frob_pow_odd_char {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    [CharP R p] (A : Matrix (Fin 2) (Fin 2) R) (htr : A.trace = 1) (r : ℕ) :
    (2 : R) • A ^ (p ^ r) =
      (1 : Matrix (Fin 2) (Fin 2) R) +
      (1 - 4 * A.det) ^ ((p ^ r - 1) / 2) • ((2 : R) • A - 1) := by
  letI : CharP (Matrix (Fin 2) (Fin 2) R) p := charP_matrix
  let Cmat : Matrix (Fin 2) (Fin 2) R := (2 : R) • A - 1
  let δ : R := 1 - 4 * A.det
  have hC2 : Cmat ^ 2 = δ • (1 : Matrix (Fin 2) (Fin 2) R) := by
    have hCH := cayley_hamilton_two A
    rw [htr, one_smul] at hCH
    calc Cmat ^ 2 = Cmat * Cmat := sq Cmat
      _ = (4 : R) • (A * A) - (4 : R) • A + 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Cmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = (4 : R) • (A - A.det • 1) - (4 : R) • A + 1 := by rw [hCH]
      _ = δ • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [δ] <;> ring
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hpr_odd : p ^ r % 2 = 1 := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  have hpr_eq : p ^ r = 2 * ((p ^ r - 1) / 2) + 1 := by omega
  have hCpow : Cmat ^ (p ^ r) = δ ^ ((p ^ r - 1) / 2) • Cmat := by
    conv_lhs => rw [hpr_eq, pow_succ, pow_mul, hC2, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have h2pow : (2 : R) ^ (p ^ r) = 2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_mul, ih]
      -- In `CharP R p`, `(2 : R) ^ p = 2` since `1 + 1` satisfies `(1 + 1)^p = 1^p + 1^p = 2`!
      have h11 : ((1 : R) + 1) ^ p = (1 : R) ^ p + (1 : R) ^ p :=
        commute_add_pow_prime hp (Commute.one_left 1)
      simpa [one_add_one_eq_two] using h11
  have hsum : (1 : Matrix (Fin 2) (Fin 2) R) + Cmat = (2 : R) • A := by simp [Cmat]
  have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) R) Cmat := Commute.one_left Cmat
  have hpow := commute_add_pow_prime_pow hp hcomm r
  rw [hsum, one_pow, hCpow, smul_pow, h2pow] at hpow
  exact hpow

/-- In odd characteristic `p`, `tr A = 1` implies `tr(A^{p^r}) = 1`! -/
theorem trace_pow_prime_pow {F : Type*} [Field F] {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    [CharP F p] (A : Matrix (Fin 2) (Fin 2) F[X]) (htr : A.trace = 1) (r : ℕ) :
    (A ^ (p ^ r)).trace = 1 := by
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd
    have := hp.two_le
    omega
  have h2P : (2 : F[X]) ≠ 0 := by
    intro h0; exact h2F (by simpa using congrArg (eval 0) h0)
  haveI : CharP F[X] p := Polynomial.charP F p
  have hfrob := frob_pow_odd_char hp hp2 A htr r
  have htr_eq := congrArg Matrix.trace hfrob
  have htrC : ((2 : F[X]) • A - 1).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have : A 0 0 + A 1 1 = 1 := by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr
    linear_combination 2 * this
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) F[X]).trace = 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htrC, smul_zero, add_zero, htr1] at htr_eq
  exact mul_left_cancel₀ h2P (by simpa [smul_eq_mul] using htr_eq)

/-- `p^t`-fold repetition of a good word is good (`isGood_replicate_pow`)! -/
theorem isGood_replicate_pow {F : Type*} [Field F] {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    [CharP F p] {w : List F} (hgood : IsGood w) (t : ℕ) :
    IsGood (List.replicate (p ^ t) w).flatten := by
  have hQrep : ∀ m : ℕ, Qword (List.replicate m w).flatten = (Qword w) ^ m := by
    intro m; induction m with
    | zero => simp [Qword]
    | succ m ih => rw [List.replicate_succ, List.flatten_cons, Qword_append, ih, pow_succ']
  unfold IsGood Iword at hgood ⊢
  rw [hQrep (p ^ t)]
  exact trace_pow_prime_pow hp hp2 (Qword w) hgood t

end FrobeniusLemma

section UtildeConjugation

variable {F : Type*} [Field F]

/-- Polynomial substitution `x(y) = (y^2 - 1) / 4 ∈ F[y]`. -/
noncomputable def xyPoly (F : Type*) [Field F] : F[X] :=
  C (4 : F)⁻¹ * (X ^ 2 - 1)

/-- `A(x(y)) = T(x(y)) ∈ M₂(F[y])`. -/
noncomputable def matAy (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F[X] :=
  matT (xyPoly F)

/-- Exact conjugation matrix `Ũ = [[2x + 1, y], [1, y]] ∈ M₂(F[y])`. -/
noncomputable def matUtilde (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F[X] :=
  !![2 * xyPoly F + 1, X; 1, X]

/-- Symmetric transfer matrix `F(z) = [[1, z], [z, 1]]`. -/
def matF {R : Type*} [CommRing R] (z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, z; z, 1]

/-- Diagonal-flip block matrix `M(r, z) = diag(r, 1) * F(z) = [[r, r z], [z, 1]]`. -/
def matMy {R : Type*} [CommRing R] (r : R) (z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![r, r * z; z, 1]

/-- 2×2 adjugate matrix `adj([[a, b], [c, d]]) = [[d, -b], [-c, a]]`. -/
def adj2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

lemma mul_adj2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * adj2 M = M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

lemma adj2_mul {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    adj2 M * M = M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

lemma det_matUtilde (h2 : (2 : F) ≠ 0) :
    (matUtilde F).det = 2 * xyPoly F * X := by
  simp [matUtilde, Matrix.det_fin_two]; ring

lemma det_matUtilde_ne_zero (h2 : (2 : F) ≠ 0) : (matUtilde F).det ≠ 0 := by
  rw [det_matUtilde h2]
  have h4 : (4 : F) ≠ 0 := by
    intro h0; exact h2 (by
      have : (2 : F) * 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).elim id id)
  have hx : xyPoly F ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [xyPoly, h4] at this
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast h2) hx) X_ne_zero

/-- **Exact `Ũ`-Conjugation of `A = T(x)` (`U_tilde_conj_A`)**:
`T(x(y)) * Ũ = Ũ * (½ F(y))` in `M₂(F[y])`! -/
theorem U_tilde_conj_A (h2 : (2 : F) ≠ 0) :
    matAy F * matUtilde F = matUtilde F * (C (2 : F)⁻¹ • matF (X : F[X])) := by
  have h4 : (4 : F) ≠ 0 := by
    intro h0; exact h2 (by
      have : (2 : F) * 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).elim id id)
  have h24 : (2 : F) * (4 : F)⁻¹ = (2 : F)⁻¹ := by field_simp [h2, h4]; ring
  have h42 : (4 : F)⁻¹ * 2 = (2 : F)⁻¹ := by field_simp [h2, h4]; ring
  have h22 : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matAy, matT, matUtilde, matF, xyPoly, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  · calc 2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1 + C (4 : F)⁻¹ * (X ^ 2 - 1)
        = C (3 * (4 : F)⁻¹) * X ^ 2 + C (1 - 3 * (4 : F)⁻¹) := by
          simp only [map_sub, map_mul, map_one, map_ofNat]; ring
      _ = (2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1) * C (2 : F)⁻¹ + X * (C (2 : F)⁻¹ * X) := by
          have h1 : (2 : F) * (4 : F)⁻¹ * (2 : F)⁻¹ + (2 : F)⁻¹ = 3 * (4 : F)⁻¹ := by field_simp [h2, h4]; ring
          have h2' : (1 - 2 * (4 : F)⁻¹) * (2 : F)⁻¹ = 1 - 3 * (4 : F)⁻¹ := by field_simp [h2, h4]; ring
          calc C (3 * (4 : F)⁻¹) * X ^ 2 + C (1 - 3 * (4 : F)⁻¹)
              = C ((2 : F) * (4 : F)⁻¹ * (2 : F)⁻¹ + (2 : F)⁻¹) * X ^ 2 +
                C ((1 - 2 * (4 : F)⁻¹) * (2 : F)⁻¹) := by rw [h1, h2']
            _ = (2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1) * C (2 : F)⁻¹ + X * (C (2 : F)⁻¹ * X) := by
                simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
  · have h1 : (2 : F) * (4 : F)⁻¹ * (2 : F)⁻¹ + (2 : F)⁻¹ = 1 + (4 : F)⁻¹ * (2 : F)⁻¹ * 2 := by
      field_simp [h2, h4]; ring
    have hcoeff : (2 * (4 : F)⁻¹ + 1 * (4 : F)⁻¹ : F) * 1 = (2 : F)⁻¹ * (2 * (4 : F)⁻¹ + 1) := by
      field_simp [h2, h4]; ring
    -- Direct equality of polynomials in `X`:
    have hcX : (2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1) * (C (2 : F)⁻¹ * X) + X * C (2 : F)⁻¹ =
        X + C (4 : F)⁻¹ * (X ^ 2 - 1) * X := by
      have ha : (2 : F) * (4 : F)⁻¹ * (2 : F)⁻¹ = (4 : F)⁻¹ := by field_simp [h2, h4]; ring
      have hb : (1 - 2 * (4 : F)⁻¹) * (2 : F)⁻¹ + (2 : F)⁻¹ = 1 - (4 : F)⁻¹ := by field_simp [h2, h4]; ring
      calc (2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1) * (C (2 : F)⁻¹ * X) + X * C (2 : F)⁻¹
          = C ((2 : F) * (4 : F)⁻¹ * (2 : F)⁻¹) * X ^ 3 +
            C ((1 - 2 * (4 : F)⁻¹) * (2 : F)⁻¹ + (2 : F)⁻¹) * X := by
              simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
        _ = C (4 : F)⁻¹ * X ^ 3 + C (1 - (4 : F)⁻¹) * X := by rw [ha, hb]
        _ = X + C (4 : F)⁻¹ * (X ^ 2 - 1) * X := by simp only [map_sub, map_one]; ring
    exact hcX.symm
  · have ha : (2 : F) * (4 : F)⁻¹ = (2 : F)⁻¹ := h24
    have hb : (1 : F) - 2 * (4 : F)⁻¹ = (2 : F)⁻¹ := by field_simp [h2, h4]; ring
    calc 2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1
        = C ((2 : F) * (4 : F)⁻¹) * X ^ 2 + C (1 - 2 * (4 : F)⁻¹) := by
          simp only [map_sub, map_mul, map_one, map_ofNat]; ring
      _ = C (2 : F)⁻¹ * X ^ 2 + C (2 : F)⁻¹ := by rw [ha, hb]
      _ = C (2 : F)⁻¹ + X * (C (2 : F)⁻¹ * X) := by ring
  · have h2inv : C (2 : F)⁻¹ * X + X * C (2 : F)⁻¹ = X := by
      calc C (2 : F)⁻¹ * X + X * C (2 : F)⁻¹ = C ((2 : F) * (2 : F)⁻¹) * X := by
            simp only [map_mul, map_ofNat]; ring
        _ = X := by rw [h22, map_one, one_mul]
    exact h2inv.symm

/-- **Exact `Ũ`-Conjugation of a Block `T(a x) T(b x)` (`U_tilde_conj_block`)**:
For `r ≠ -1`, `a = 2r/(1+r)`, `b = 2/(1+r)`,
`T(a x) T(b x) Ũ = Ũ * ((2/(1+r)) diag(r, 1)) * (½ F(y))²`! -/
theorem U_tilde_conj_block (h2 : (2 : F) ≠ 0) {r : F} (hr1 : 1 + r ≠ 0) :
    let a : F := 2 * r * (1 + r)⁻¹
    let b : F := 2 * (1 + r)⁻¹
    matT (C a * xyPoly F) * matT (C b * xyPoly F) * matUtilde F =
      matUtilde F * (C (2 * (1 + r)⁻¹) • !![C r, 0; 0, 1]) * (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2 := by
  have h4 : (4 : F) ≠ 0 := by
    intro h0; exact h2 (by
      have : (2 : F) * 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).elim id id)
  intro a b
  have hF2 : (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2 =
      C (4 : F)⁻¹ • !![1 + X ^ 2, 2 * X; 2 * X, 1 + X ^ 2] := by
    rw [sq]
    have hinv : (2 : F)⁻¹ * (2 : F)⁻¹ = (4 : F)⁻¹ := by field_simp [h2, h4]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [matF, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    all_goals
      calc _ = C ((2 : F)⁻¹ * (2 : F)⁻¹) * _ := by simp only [map_mul]; ring
        _ = C (4 : F)⁻¹ * _ := by rw [hinv]
        _ = _ := by ring
  rw [hF2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matT, matUtilde, xyPoly, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  · -- (0, 0) entry: compare coefficients of `X^4`, `X^2`, `1`!
    have h1 : (2 : F) * (1 + r)⁻¹ * r * (4 : F)⁻¹ * (2 * (4 : F)⁻¹) +
              (2 : F) * (1 + r)⁻¹ * (4 : F)⁻¹ * 2 =
              (2 * (4 : F)⁻¹ + a * (4 : F)⁻¹) * 1 + b * (4 : F)⁻¹ * 0 := by
      simp only [a, b]; field_simp [h2, h4, hr1]; ring
    have hc4 : (a * (4 : F)⁻¹) * (2 * (4 : F)⁻¹) =
        (2 * (1 + r)⁻¹ * r) * (2 * (4 : F)⁻¹) * (4 : F)⁻¹ := by
      simp only [a]; field_simp [h2, h4, hr1]; ring
    have hc2 : 2 * (4 : F)⁻¹ + a * (4 : F)⁻¹ * (1 - 2 * (4 : F)⁻¹) - a * (4 : F)⁻¹ * (2 * (4 : F)⁻¹) + b * (4 : F)⁻¹ =
        (2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹ * (2 * (4 : F)⁻¹ + (1 - 2 * (4 : F)⁻¹)) + (2 * (1 + r)⁻¹) * (4 : F)⁻¹ * 2 := by
      simp only [a, b]; field_simp [h2, h4, hr1]; ring
    have hc0 : (1 - 2 * (4 : F)⁻¹) - a * (4 : F)⁻¹ * (1 - 2 * (4 : F)⁻¹) - b * (4 : F)⁻¹ =
        (2 * (1 + r)⁻¹ * r) * (1 - 2 * (4 : F)⁻¹) * (4 : F)⁻¹ := by
      simp only [a, b]; field_simp [h2, h4, hr1]; ring
    have hLHS : (1 + C a * (C (4 : F)⁻¹ * (X ^ 2 - 1))) * (2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1) +
        C b * (C (4 : F)⁻¹ * (X ^ 2 - 1)) =
        C ((a * (4 : F)⁻¹) * (2 * (4 : F)⁻¹)) * X ^ 4 +
        C (2 * (4 : F)⁻¹ + a * (4 : F)⁻¹ * (1 - 2 * (4 : F)⁻¹) - a * (4 : F)⁻¹ * (2 * (4 : F)⁻¹) + b * (4 : F)⁻¹) * X ^ 2 +
        C ((1 - 2 * (4 : F)⁻¹) - a * (4 : F)⁻¹ * (1 - 2 * (4 : F)⁻¹) - b * (4 : F)⁻¹) := by
      simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
    have hRHS : (2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1) * (C (2 * (1 + r)⁻¹) * C r) * (C (4 : F)⁻¹ * (1 + X ^ 2)) +
        X * C (2 * (1 + r)⁻¹) * (C (4 : F)⁻¹ * (2 * X)) =
        C ((2 * (1 + r)⁻¹ * r) * (2 * (4 : F)⁻¹) * (4 : F)⁻¹) * X ^ 4 +
        C ((2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹ * (2 * (4 : F)⁻¹ + (1 - 2 * (4 : F)⁻¹)) + (2 * (1 + r)⁻¹) * (4 : F)⁻¹ * 2) * X ^ 2 +
        C ((2 * (1 + r)⁻¹ * r) * (1 - 2 * (4 : F)⁻¹) * (4 : F)⁻¹) := by
      simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
    rw [hLHS, hRHS, hc4, hc2, hc0]
  · -- (0, 1) entry: compare coefficients of `X^3`, `X`!
    have hc3 : a * (4 : F)⁻¹ + b * (4 : F)⁻¹ =
        (2 * (1 + r)⁻¹ * r) * (2 * (4 : F)⁻¹) * (4 : F)⁻¹ * 2 + (2 * (1 + r)⁻¹) * (4 : F)⁻¹ := by
      simp only [a, b]; field_simp [h2, h4, hr1]; ring
    have hc1 : 1 - a * (4 : F)⁻¹ - b * (4 : F)⁻¹ =
        (2 * (1 + r)⁻¹ * r) * (1 - 2 * (4 : F)⁻¹) * (4 : F)⁻¹ * 2 + (2 * (1 + r)⁻¹) * (4 : F)⁻¹ := by
      simp only [a, b]; field_simp [h2, h4, hr1]; ring
    have hLHS : (1 + C a * (C (4 : F)⁻¹ * (X ^ 2 - 1))) * X + C b * (C (4 : F)⁻¹ * (X ^ 2 - 1)) * X =
        C (a * (4 : F)⁻¹ + b * (4 : F)⁻¹) * X ^ 3 + C (1 - a * (4 : F)⁻¹ - b * (4 : F)⁻¹) * X := by
      simp only [map_add, map_sub, map_mul, map_one]; ring
    have hRHS : (2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1) * (C (2 * (1 + r)⁻¹) * C r) * (C (4 : F)⁻¹ * (2 * X)) +
        X * C (2 * (1 + r)⁻¹) * (C (4 : F)⁻¹ * (1 + X ^ 2)) =
        C ((2 * (1 + r)⁻¹ * r) * (2 * (4 : F)⁻¹) * (4 : F)⁻¹ * 2 + (2 * (1 + r)⁻¹) * (4 : F)⁻¹) * X ^ 3 +
        C ((2 * (1 + r)⁻¹ * r) * (1 - 2 * (4 : F)⁻¹) * (4 : F)⁻¹ * 2 + (2 * (1 + r)⁻¹) * (4 : F)⁻¹) * X := by
      simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
    rw [hLHS, hRHS, hc3, hc1]
  · -- (1, 0) entry
    have hc2 : 2 * (4 : F)⁻¹ + b * (4 : F)⁻¹ =
        (2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹ + (2 * (1 + r)⁻¹) * (4 : F)⁻¹ * 2 := by
      simp only [b]; field_simp [h2, h4, hr1]; ring
    have hc0 : 1 - 2 * (4 : F)⁻¹ - b * (4 : F)⁻¹ = (2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹ := by
      simp only [b]; field_simp [h2, h4, hr1]; ring
    have hLHS : 2 * (C (4 : F)⁻¹ * (X ^ 2 - 1)) + 1 + C b * (C (4 : F)⁻¹ * (X ^ 2 - 1)) =
        C (2 * (4 : F)⁻¹ + b * (4 : F)⁻¹) * X ^ 2 + C (1 - 2 * (4 : F)⁻¹ - b * (4 : F)⁻¹) := by
      simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
    have hRHS : C (2 * (1 + r)⁻¹) * C r * (C (4 : F)⁻¹ * (1 + X ^ 2)) +
        X * C (2 * (1 + r)⁻¹) * (C (4 : F)⁻¹ * (2 * X)) =
        C ((2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹ + (2 * (1 + r)⁻¹) * (4 : F)⁻¹ * 2) * X ^ 2 +
        C ((2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹) := by
      simp only [map_add, map_mul, map_ofNat]; ring
    rw [hLHS, hRHS, hc2, hc0]
  · -- (1, 1) entry
    have hc3 : b * (4 : F)⁻¹ = (2 * (1 + r)⁻¹) * (4 : F)⁻¹ := by simp only [b]
    have hc1 : 1 - b * (4 : F)⁻¹ = (2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹ * 2 + (2 * (1 + r)⁻¹) * (4 : F)⁻¹ := by
      simp only [b]; field_simp [h2, h4, hr1]; ring
    have hLHS : X + C b * (C (4 : F)⁻¹ * (X ^ 2 - 1)) * X =
        C (b * (4 : F)⁻¹) * X ^ 3 + C (1 - b * (4 : F)⁻¹) * X := by
      simp only [map_sub, map_mul, map_one]; ring
    have hRHS : C (2 * (1 + r)⁻¹) * C r * (C (4 : F)⁻¹ * (2 * X)) +
        X * C (2 * (1 + r)⁻¹) * (C (4 : F)⁻¹ * (1 + X ^ 2)) =
        C ((2 * (1 + r)⁻¹) * (4 : F)⁻¹) * X ^ 3 +
        C ((2 * (1 + r)⁻¹ * r) * (4 : F)⁻¹ * 2 + (2 * (1 + r)⁻¹) * (4 : F)⁻¹) * X := by
      simp only [map_add, map_mul, map_ofNat]; ring
    rw [hLHS, hRHS, hc3, hc1]

/-- **Absorption Identity (`T_absorption`)**:
For any commutative ring `R` and `u, v, z ∈ R`:
`T(u z) * adj(T(z)) * T(v z) = (-z) • T(u v z)`! -/
theorem T_absorption {R : Type*} [CommRing R] (u v z : R) :
    matT (u * z) * adj2 (matT z) * matT (v * z) = (-z) • matT (u * v * z) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matT, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **3-Line `λ = 1` Conjugation Identity (`U_tilde_conj_diag_lam`)**:
In `M₂(F[y])`,
`y • (A² * diag(1, λ) * adj(A)² * Ũ) = x² • (Ũ * [[y, 0], [1 - λ, λ y]])`!
(Equivalently, `Ũ⁻¹ A² diag(1, λ) A⁻² Ũ = [[1, 0], [(1 - λ)/y, λ]]`!) -/
theorem U_tilde_conj_diag_lam (lam : F) :
    X • (matAy F ^ 2 * !![1, 0; 0, C lam] * (adj2 (matAy F)) ^ 2 * matUtilde F) =
      (xyPoly F) ^ 2 • (matUtilde F * !![X, 0; C (1 - lam), C lam * X]) := by
  have hA2 : matAy F ^ 2 = !![1 + xyPoly F, xyPoly F; 1, xyPoly F] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAy, matT, Matrix.mul_apply, Fin.sum_univ_two]
  have hadj2 : (adj2 (matAy F)) ^ 2 = !![xyPoly F, -xyPoly F; -1, 1 + xyPoly F] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matAy, matT, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hA2, hadj2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [matUtilde, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, map_sub, map_one] <;>
    ring

/-- Frobenius power of `½ F(y)` in odd prime characteristic `p`:
`(½ F(y))^{p^m} = ½ F(y^{p^m})`! -/
theorem half_F_pow_prime_pow {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p] (m : ℕ) :
    (C (2 : F)⁻¹ • matF (X : F[X])) ^ (p ^ m) =
      C (2 : F)⁻¹ • matF ((X : F[X]) ^ (p ^ m)) := by
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; have := hp.two_le; omega
  haveI : CharP F[X] p := Polynomial.charP F p
  haveI : CharP (Matrix (Fin 2) (Fin 2) F[X]) p := charP_matrix
  have hsplit : matF (X : F[X]) = (1 : Matrix (Fin 2) (Fin 2) F[X]) + X • !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matF]
  have hJ2 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F[X]) ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hpr_odd : p ^ m % 2 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  have hJpow : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F[X]) ^ (p ^ m) = !![0, 1; 1, 0] := by
    rw [show p ^ m = 2 * ((p ^ m - 1) / 2) + 1 by omega, pow_succ, pow_mul, hJ2, one_pow, one_mul]
  have hFpow : (matF (X : F[X])) ^ (p ^ m) = matF ((X : F[X]) ^ (p ^ m)) := by
    rw [hsplit, commute_add_pow_prime_pow hp (Commute.one_left _), one_pow, smul_pow, hJpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matF]
  have h2pow : (2 : F)⁻¹ ^ (p ^ m) = (2 : F)⁻¹ := by
    have h2p : (2 : F) ^ (p ^ m) = 2 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_mul, ih]
        have h11 := commute_add_pow_prime (S := F) hp (Commute.one_left (1 : F))
        simpa [one_add_one_eq_two] using h11
    rw [inv_pow, h2p]
  rw [smul_pow, ← map_pow, h2pow, hFpow]

end UtildeConjugation

section TransferDualityTheorems

variable {F : Type*} [Field F]

/-- The `A^G B` trace-system matrix `P(y) = M(r_0, y) M(s_1, y) ⋯ M(s_{G-1}, y) diag(r_G, 1)`. -/
def matP_AGB (rs : List F) (rLast : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  (rs.foldl (fun M r => M * matMy (C r) X) 1) * !![C rLast, 0; 0, 1]

/-- A tuple `(rs, rLast)` (of total length `G + 1`) is a valid `A^G B` solution if every entry is
not in `{0, -1}`, `tr(P(y)) = ∏ (1 + r_i)`, and `P_{01}(y) + P_{10}(y) = 0`! -/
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

/-- Helper: substituting `y ↦ y^{p^m}` into `Q_w(x)` matches `Q_w(x(y))`. -/
lemma Qword_comp_xy (w : List F) :
    (Qword w).map (Polynomial.comp · (xyPoly F)) =
      (w.map (fun c => matT (C c * xyPoly F))).prod := by
  induction w with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qword]
  | cons a as ih =>
    have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) F[X]),
        (M * N).map (Polynomial.comp · (xyPoly F)) =
          M.map (Polynomial.comp · (xyPoly F)) * N.map (Polynomial.comp · (xyPoly F)) := by
      intro M N; ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp, Polynomial.mul_comp]
    rw [Qword_cons, hmul, ih, List.map_cons, List.prod_cons]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matT, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]

/-- Injectivity of `p ↦ p.comp (xyPoly F)` (since `deg (xyPoly F) = 2 ≥ 1`). -/
lemma isGood_of_comp_xy (h2 : (2 : F) ≠ 0) {w : List F}
    (h : ((Qword w).map (Polynomial.comp · (xyPoly F))).trace = 1) :
    IsGood w := by
  have h4 : (4 : F) ≠ 0 := by
    intro h0; exact h2 (by
      have : (2 : F) * 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).elim id id)
  have hdeg : (xyPoly F).natDegree = 2 := by
    unfold xyPoly
    have hc : C (4 : F)⁻¹ ≠ 0 := C_ne_zero.mpr (inv_ne_zero h4)
    rw [Polynomial.natDegree_C_mul (inv_ne_zero h4)]
    have : (X : F[X]) ^ 2 - 1 = X ^ 2 + C (-1 : F) := by simp [sub_eq_add_neg]
    rw [this]; exact Polynomial.natDegree_X_pow_add_C
  have htr : (Iword w).comp (xyPoly F) = (1 : F[X]).comp (xyPoly F) := by
    rw [Polynomial.one_comp, ← h]
    simp [Iword, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Polynomial.add_comp]
  have hsub : (Iword w - 1).comp (xyPoly F) = 0 := by
    rw [Polynomial.sub_comp, htr, sub_self]
  by_contra hne
  have hne' : Iword w - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hcomp_ne : (Iword w - 1).comp (xyPoly F) ≠ 0 := by
    intro h0
    have hnd := Polynomial.natDegree_comp (p := Iword w - 1) (q := xyPoly F)
    rw [h0, hdeg] at hnd
    have hdeg0 : (Iword w - 1).natDegree = 0 := by omega
    have heqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [heqC, Polynomial.C_comp] at h0
    exact hne' (by rw [heqC, h0])
  exact hcomp_ne hsub

/-- Trace cancellation for `M * Ũ = Ũ * N` in `M₂(F[y])` when `det Ũ ≠ 0`. -/
lemma trace_eq_of_conj_Utilde (h2 : (2 : F) ≠ 0) {M N : Matrix (Fin 2) (Fin 2) F[X]}
    (hconj : M * matUtilde F = matUtilde F * N) : M.trace = N.trace := by
  have h1 : (M * matUtilde F * adj2 (matUtilde F)).trace =
      (matUtilde F * N * adj2 (matUtilde F)).trace := by rw [hconj]
  rw [Matrix.mul_assoc, mul_adj2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul] at h1
  have h2' : (matUtilde F * N * adj2 (matUtilde F)).trace =
      (adj2 (matUtilde F) * matUtilde F * N).trace := by
    rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
  rw [h2', adj2_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul] at h1
  exact mul_left_cancel₀ (det_matUtilde_ne_zero h2) (by simpa [smul_eq_mul] using h1)

/-- Single block conjugation for `m ≥ 1` (`p^m ≥ 3 ≥ 2`):
word `[a, b] ++ replicate (p^m - 2) 1` conjugates under `Ũ` to `(1 + r)⁻¹ • M(r, y^{p^m})`! -/
lemma block_conj_pos {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    {r : F} (hr1 : 1 + r ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    let a : F := 2 * r * (1 + r)⁻¹
    let b : F := 2 * (1 + r)⁻¹
    let blk : List F := a :: b :: List.replicate (p ^ m - 2) 1
    (blk.map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
      matUtilde F * (C (1 + r)⁻¹ • matMy (C r) ((X : F[X]) ^ (p ^ m))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; have := hp.two_le; omega
  have hpm2 : 2 ≤ p ^ m := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 2 ≤ 3 := by omega
      _ ≤ p ^ 1 := by simp [hp3]
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  intro a b blk
  have hrep : ((List.replicate (p ^ m - 2) (1 : F)).map (fun c => matT (C c * xyPoly F))).prod =
      (matAy F) ^ (p ^ m - 2) := by
    have : ∀ k : ℕ, ((List.replicate k (1 : F)).map (fun c => matT (C c * xyPoly F))).prod =
        (matAy F) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih, pow_succ', matAy]
    exact this (p ^ m - 2)
  have hApow : ∀ k : ℕ, (matAy F) ^ k * matUtilde F =
      matUtilde F * (C (2 : F)⁻¹ • matF (X : F[X])) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, U_tilde_conj_A h2, ← Matrix.mul_assoc, ih,
          Matrix.mul_assoc, pow_succ]
  simp only [blk, List.map_cons, List.prod_cons, hrep]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hApow (p ^ m - 2), ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, U_tilde_conj_block h2 hr1, Matrix.mul_assoc, Matrix.mul_assoc,
      ← pow_add, show 2 + (p ^ m - 2) = p ^ m by omega, half_F_pow_prime_pow hp hp2 m]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [matMy, matF, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  all_goals
    have h22 : (2 : F) * (1 + r)⁻¹ * (2 : F)⁻¹ = (1 + r)⁻¹ := by field_simp [h2, hr1]
    calc _ = C ((2 : F) * (1 + r)⁻¹ * (2 : F)⁻¹) * _ := by simp only [map_mul]; ring
      _ = C (1 + r)⁻¹ * _ := by rw [h22]
      _ = _ := by ring

/-- Auxiliary recursion for `collapsedInsertPrefix`. -/
noncomputable def collapsedInsertGo (rLast : F) (prevB : F) : List F → List F
  | [] => [prevB * (2 * rLast * (1 + rLast)⁻¹), 2 * (1 + rLast)⁻¹]
  | r :: more => (prevB * (2 * r * (1 + r)⁻¹)) :: collapsedInsertGo rLast (2 * (1 + r)⁻¹) more

/-- Collapsed word for `m_A = 0, m_B = r ≥ 1` (length `p^r + G`):
`[a₀, b₀ a₁, b₁ a₂, ..., b_{G-1} a_G, b_G] ++ replicate (p^r - 2) 1`! -/
noncomputable def collapsedInsertPrefix (rs : List F) (rLast : F) : List F :=
  match rs with
  | [] => [2 * rLast * (1 + rLast)⁻¹, 2 * (1 + rLast)⁻¹]
  | r0 :: rest =>
    (2 * r0 * (1 + r0)⁻¹) :: collapsedInsertGo rLast (2 * (1 + r0)⁻¹) rest

/-- Collapsed word for `p^r + G` (`m_A = 0, m_B = r ≥ 1`). -/
noncomputable def wordPrPlusG (p r : ℕ) (rs : List F) (rLast : F) : List F :=
  collapsedInsertPrefix rs rLast ++ List.replicate (p ^ r - 2) 1

/-- Collapsed word for `G p^r + 1` (`m_A = r ≥ 1, m_B = 0`). -/
noncomputable def wordGprPlus1 (p r : ℕ) (rs : List F) (rLast : F) : List F :=
  let a (u : F) : F := 2 * u * (1 + u)⁻¹
  let b (u : F) : F := 2 * (1 + u)⁻¹
  match rs with
  | [] => [b rLast * a rLast]
  | r0 :: rest =>
    (b rLast * a r0) :: b r0 :: List.replicate (p ^ r - 2) 1 ++
      (rest.map (fun u => a u :: b u :: List.replicate (p ^ r - 2) 1)).flatten ++ [a rLast]

/-- Uncollapsed word for general `G p^{m_A} + p^{m_B}` (`m_A ≥ 1, m_B ≥ 1`). -/
noncomputable def wordGeneral (p mA mB : ℕ) (rs : List F) (rLast : F) : List F :=
  let a (u : F) : F := 2 * u * (1 + u)⁻¹
  let b (u : F) : F := 2 * (1 + u)⁻¹
  (rs.map (fun u => a u :: b u :: List.replicate (p ^ mA - 2) 1)).flatten ++
    (a rLast :: b rLast :: List.replicate (p ^ mB - 2) 1)

/-- Helper: exact conjugation of the collapsed prefix `collapsedInsertPrefix rs rLast`!
Specifically, `Q(collapsedInsertPrefix rs rLast) * Ũ = Ũ * (∏ (1+r_i)⁻¹ • P(y)) * (½ F(y))² * 2`! -/
lemma collapsedInsertPrefix_conj (h2 : (2 : F) ≠ 0) :
    ∀ (rs : List F) (rLast : F),
      (∀ r ∈ rs, 1 + r ≠ 0) → 1 + rLast ≠ 0 →
      ((collapsedInsertPrefix rs rLast).map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
        matUtilde F * (C (2 * ((rs.map (1 + ·)).prod * (1 + rLast))⁻¹) • matP_AGB rs rLast) *
          (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2 := by
  -- Prove the slightly cleaner general loop lemma by induction on `rest`!
  let a (u : F) : F := 2 * u * (1 + u)⁻¹
  let b (u : F) : F := 2 * (1 + u)⁻¹
  have hstep_abs : ∀ (u : F) (prevB : F) (M : Matrix (Fin 2) (Fin 2) F[X]),
      matT (C prevB * xyPoly F) * adj2 (matAy F) * matT (C (a u) * xyPoly F) =
        (-xyPoly F) • matT (C (prevB * a u) * xyPoly F) := by
    intro u prevB _
    simpa [matAy, map_mul, mul_assoc] using T_absorption (C prevB) (C (a u)) (xyPoly F)
  have hsingle : ∀ (u : F), 1 + u ≠ 0 →
      matT (C (a u) * xyPoly F) * matT (C (b u) * xyPoly F) * adj2 (matAy F) * matUtilde F =
        (-xyPoly F) • (matUtilde F * (C (1 + u)⁻¹ • matMy (C u) X)) := by
    intro u hu
    have hA_adj : matAy F * adj2 (matAy F) = (-xyPoly F) • (1 : Matrix (Fin 2) (Fin 2) F[X]) := by
      rw [mul_adj2]; simp [matAy, det_matT]
    have hconjA := U_tilde_conj_A (F := F) h2
    -- Multiply `U_tilde_conj_block` on the right? Better: verify directly by canceling `matAy`!
    -- From `U_tilde_conj_block`: `T(a x) T(b x) U = U * D * (1/2 F)^2`,
    -- and `(T(a x) T(b x) adj(A) U) * (1/2 F) = T(a x) T(b x) adj(A) A U = (-x) T(a x) T(b x) U = (-x) U D (1/2 F)^2`!
    have hmulR : (matT (C (a u) * xyPoly F) * matT (C (b u) * xyPoly F) * adj2 (matAy F) * matUtilde F) *
        (C (2 : F)⁻¹ • matF (X : F[X])) =
        ((-xyPoly F) • (matUtilde F * (C (1 + u)⁻¹ • matMy (C u) X))) *
        (C (2 : F)⁻¹ • matF (X : F[X])) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← hconjA,
          ← Matrix.mul_assoc (adj2 (matAy F)), adj2_mul]
      simp only [matAy, det_matT, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      rw [← Matrix.mul_assoc, U_tilde_conj_block h2 hu, sq]
      congr 1; rw [Matrix.mul_assoc, Matrix.mul_assoc]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [matMy, matF, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
      all_goals
        have h22 : (2 : F) * (1 + u)⁻¹ * (2 : F)⁻¹ = (1 + u)⁻¹ := by field_simp [h2, hu]
        calc _ = C ((2 : F) * (1 + u)⁻¹ * (2 : F)⁻¹) * _ := by simp only [map_mul]; ring
          _ = C (1 + u)⁻¹ * _ := by rw [h22]
          _ = _ := by ring
    -- Cancel `(1/2 F(X))` on the right since `det(1/2 F(X)) = (1 - X^2)/4 ≠ 0`!
    have hdetF : (C (2 : F)⁻¹ • matF (X : F[X])).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]
      have hd : (matF (X : F[X])).det = 1 - X ^ 2 := by simp [matF, Matrix.det_fin_two, sq]
      rw [hd]
      have hne1 : (1 - (X : F[X]) ^ 2) ≠ 0 := by
        intro h0; have := congrArg (eval 0) h0; simp at this
      exact mul_ne_zero (pow_ne_zero 2 (C_ne_zero.mpr (inv_ne_zero h2))) hne1
    have hmul_adj := congrArg (· * adj2 (C (2 : F)⁻¹ • matF (X : F[X]))) hmulR
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_adj2, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.mul_one] at hmul_adj
    ext i j
    have hij := congrArg (fun M => M i j) hmul_adj
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hdetF hij
  -- Helper for cancelling `-xyPoly F ≠ 0` in `M₂(F[X])`:
  have hnegx_ne : (-xyPoly F : F[X]) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      intro h0; exact h2 (by
        have : (2 : F) * 2 = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).elim id id)
    intro h0; have := congrArg (eval 0) h0; simp [xyPoly, h4] at this
  have hcancel_x : ∀ (M N : Matrix (Fin 2) (Fin 2) F[X]),
      (-xyPoly F) • M = (-xyPoly F) • N → M = N := by
    intro M N h; ext i j
    have hij := congrArg (fun K => K i j) h
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hnegx_ne hij
  -- Prove by induction on `rest` that for any `prevB`:
  -- `(-x) • (Q(collapsedInsertGo rLast prevB rest) * Ũ) = T(prevB x) adj(A) Ũ * ...`!
  have hgo : ∀ (rest : List F) (rLast : F) (prevB : F),
      (∀ r ∈ rest, 1 + r ≠ 0) → 1 + rLast ≠ 0 →
      (-xyPoly F) • (((collapsedInsertGo rLast prevB rest).map (fun c => matT (C c * xyPoly F))).prod * matUtilde F) =
        matT (C prevB * xyPoly F) * adj2 (matAy F) * matUtilde F *
          (C (2 * ((rest.map (1 + ·)).prod * (1 + rLast))⁻¹) •
            ((rest.foldl (fun M r => M * matMy (C r) X) 1) * !![C rLast, 0; 0, 1])) *
          (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2 := by
    intro rest
    induction rest with
    | nil =>
      intro rLast prevB _ hrL
      simp only [collapsedInsertGo, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, List.foldl_nil, Matrix.one_mul, one_mul]
      rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← hstep_abs rLast prevB 1,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (matT (C (a rLast) * xyPoly F)),
          U_tilde_conj_block h2 hrL]
      simp only [Matrix.mul_assoc]
    | cons r more ih =>
      intro rLast prevB hne hrL
      have hr : 1 + r ≠ 0 := hne r (List.mem_cons_self)
      have hmore : ∀ x ∈ more, 1 + x ≠ 0 := fun x hx => hne x (List.mem_cons_of_mem _ hx)
      have hrec := ih rLast (b r) hmore hrL
      simp only [collapsedInsertGo, List.map_cons, List.prod_cons, List.foldl_cons, Matrix.one_mul]
      have hfold_shift : ∀ (L : List F) (M : Matrix (Fin 2) (Fin 2) F[X]),
          L.foldl (fun A u => A * matMy (C u) X) M =
            M * L.foldl (fun A u => A * matMy (C u) X) 1 := by
        intro L; induction L with
        | nil => intro M; simp
        | cons x xs ihx =>
          intro M; simp only [List.foldl_cons, Matrix.one_mul]
          rw [ihx (M * matMy (C x) X), ihx (matMy (C x) X), Matrix.mul_assoc]
      rw [hfold_shift more (matMy (C r) X)]
      apply hcancel_x
      calc (-xyPoly F) • ((-xyPoly F) • (matT (C (prevB * a r) * xyPoly F) *
            ((collapsedInsertGo rLast (b r) more).map (fun c => matT (C c * xyPoly F))).prod * matUtilde F))
          = ((-xyPoly F) • matT (C (prevB * a r) * xyPoly F)) *
            ((-xyPoly F) • (((collapsedInsertGo rLast (b r) more).map (fun c => matT (C c * xyPoly F))).prod * matUtilde F)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (matT (C prevB * xyPoly F) * adj2 (matAy F) * matT (C (a r) * xyPoly F)) *
            (matT (C (b r) * xyPoly F) * adj2 (matAy F) * matUtilde F *
              (C (2 * ((more.map (1 + ·)).prod * (1 + rLast))⁻¹) •
                (more.foldl (fun M u => M * matMy (C u) X) 1 * !![C rLast, 0; 0, 1])) *
              (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2) := by
              rw [hstep_abs r prevB 1, ← hrec]
        _ = matT (C prevB * xyPoly F) * adj2 (matAy F) *
            (matT (C (a r) * xyPoly F) * matT (C (b r) * xyPoly F) * adj2 (matAy F) * matUtilde F) *
            (C (2 * ((more.map (1 + ·)).prod * (1 + rLast))⁻¹) •
              (more.foldl (fun M u => M * matMy (C u) X) 1 * !![C rLast, 0; 0, 1])) *
            (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2 := by
              simp only [Matrix.mul_assoc]
        _ = (-xyPoly F) • (matT (C prevB * xyPoly F) * adj2 (matAy F) * matUtilde F *
              (C (2 * (((1 + r) * (more.map (1 + ·)).prod) * (1 + rLast))⁻¹) •
                (matMy (C r) X * (more.foldl (fun M u => M * matMy (C u) X) 1 * !![C rLast, 0; 0, 1]))) *
              (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2) := by
              rw [hsingle r hr]
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, ← map_mul]
              congr 4; congr 1
              rw [mul_inv, mul_inv, mul_inv]; ring
  intro rs rLast hrs hrL
  cases rs with
  | nil =>
    simp only [collapsedInsertPrefix, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, matP_AGB, List.foldl_nil, Matrix.one_mul, one_mul]
    exact U_tilde_conj_block h2 hrL
  | cons r0 rest =>
    have hr0 : 1 + r0 ≠ 0 := hrs r0 (List.mem_cons_self)
    have hrest : ∀ x ∈ rest, 1 + x ≠ 0 := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
    have hrec := hgo rest rLast (b r0) hrest hrL
    have hfold_shift : ∀ (L : List F) (M : Matrix (Fin 2) (Fin 2) F[X]),
        L.foldl (fun A u => A * matMy (C u) X) M =
          M * L.foldl (fun A u => A * matMy (C u) X) 1 := by
      intro L; induction L with
      | nil => intro M; simp
      | cons x xs ihx =>
        intro M; simp only [List.foldl_cons, Matrix.one_mul]
        rw [ihx (M * matMy (C x) X), ihx (matMy (C x) X), Matrix.mul_assoc]
    apply hcancel_x
    simp only [collapsedInsertPrefix, List.map_cons, List.prod_cons, matP_AGB, List.foldl_cons,
      Matrix.one_mul]
    rw [hfold_shift rest (matMy (C r0) X)]
    calc (-xyPoly F) • (matT (C (a r0) * xyPoly F) *
          ((collapsedInsertGo rLast (b r0) rest).map (fun c => matT (C c * xyPoly F))).prod * matUtilde F)
        = matT (C (a r0) * xyPoly F) *
          ((-xyPoly F) • (((collapsedInsertGo rLast (b r0) rest).map (fun c => matT (C c * xyPoly F))).prod * matUtilde F)) := by
            rw [Matrix.mul_assoc, Matrix.mul_smul]
      _ = matT (C (a r0) * xyPoly F) *
          (matT (C (b r0) * xyPoly F) * adj2 (matAy F) * matUtilde F *
            (C (2 * ((rest.map (1 + ·)).prod * (1 + rLast))⁻¹) •
              (rest.foldl (fun M u => M * matMy (C u) X) 1 * !![C rLast, 0; 0, 1])) *
            (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2) := by rw [hrec]
      _ = (matT (C (a r0) * xyPoly F) * matT (C (b r0) * xyPoly F) * adj2 (matAy F) * matUtilde F) *
          (C (2 * ((rest.map (1 + ·)).prod * (1 + rLast))⁻¹) •
            (rest.foldl (fun M u => M * matMy (C u) X) 1 * !![C rLast, 0; 0, 1])) *
          (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2 := by simp only [Matrix.mul_assoc]
      _ = (-xyPoly F) • (matUtilde F *
            (C (2 * (((1 + r0) * (rest.map (1 + ·)).prod) * (1 + rLast))⁻¹) •
              (matMy (C r0) X * rest.foldl (fun M u => M * matMy (C u) X) 1 * !![C rLast, 0; 0, 1])) *
            (C (2 : F)⁻¹ • matF (X : F[X])) ^ 2) := by
            rw [hsingle r0 hr0]
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul, ← map_mul]
            congr 4; congr 1
            rw [mul_inv, mul_inv, mul_inv]; ring

/-- Helper: trace of `P(y^{p^{m_A}}) * F(y^{p^{m_B}})` equals `∏ (1 + r_i)` for any `ValidAGBSol`! -/
lemma trace_AGB_substituted {p : ℕ} (S : ValidAGBSol F) (mA mB : ℕ) :
    ((matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ mA))) *
      matF ((X : F[X]) ^ (p ^ mB))).trace =
      C ((S.rs.map (1 + ·)).prod * (1 + S.rLast)) := by
  let P' := (matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ mA)))
  have htr' : P'.trace = C ((S.rs.map (1 + ·)).prod * (1 + S.rLast)) := by
    simp only [P', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.map_apply]
    rw [← Polynomial.add_comp]
    have htr := S.htr
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
    rw [htr, Polynomial.C_comp]
  have hoff' : P' 0 1 + P' 1 0 = 0 := by
    simp only [P', Matrix.map_apply]
    rw [← Polynomial.add_comp, S.hoff, Polynomial.zero_comp]
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [matF, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, mul_one]
  calc P' 0 0 + P' 0 1 * X ^ p ^ mB + (P' 1 0 * X ^ p ^ mB + P' 1 1)
      = (P' 0 0 + P' 1 1) + (P' 0 1 + P' 1 0) * X ^ p ^ mB := by ring
    _ = C ((S.rs.map (1 + ·)).prod * (1 + S.rLast)) := by
        rw [hoff', zero_mul, add_zero]
        simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr'

/-- **Forward Transfer Duality Theorem I (`p^r + G`)**:
For any valid `A^G B` solution `S` over a field `F` of odd prime characteristic `p`,
and every `r ≥ 1`, `t ≥ 0`, the word `(wordPrPlusG p r S.rs S.rLast)` repeated `p^t` times
is a good word of length `p^t * (p^r + G)` with all entries nonzero, hence yields a
backtrackless `2N`-circuit in `Λ_{2N - 4, F}`! -/
theorem forward_transfer_duality_pr_plus_G {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (S : ValidAGBSol F) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N := p ^ t * (p ^ r + S.rs.length)
    Nonempty (BacktracklessCircuit F (2 * N - 4) N) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; have := hp.two_le; omega
  have hpm2 : 2 ≤ p ^ r := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 2 ≤ 3 := by omega
      _ ≤ p ^ 1 := by simp [hp3]
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  let w := wordPrPlusG p r S.rs S.rLast
  have hlen_pref : (collapsedInsertPrefix S.rs S.rLast).length = S.rs.length + 2 := by
    cases hrs : S.rs with
    | nil => simp [collapsedInsertPrefix]
    | cons r0 rest =>
      simp only [collapsedInsertPrefix, List.length_cons]
      have hgo_len : ∀ (L : List F) (pB : F),
          (collapsedInsertGo S.rLast pB L).length = L.length + 2 := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons x xs ih => intro pB; simp [collapsedInsertGo, ih]
      rw [hgo_len rest]; omega
  have hlen_w : w.length = p ^ r + S.rs.length := by
    simp only [w, wordPrPlusG, List.length_append, hlen_pref, List.length_replicate]; omega
  have hne_w : ∀ c ∈ w, c ≠ 0 := by
    intro c hc
    simp only [w, wordPrPlusG, List.mem_append, List.mem_replicate] at hc
    rcases hc with hpref | ⟨_, rfl⟩
    · have ha_ne : ∀ u : F, u ≠ 0 → 1 + u ≠ 0 → 2 * u * (1 + u)⁻¹ ≠ 0 :=
        fun u hu hu1 => mul_ne_zero (mul_ne_zero h2 hu) (inv_ne_zero hu1)
      have hb_ne : ∀ u : F, 1 + u ≠ 0 → 2 * (1 + u)⁻¹ ≠ 0 :=
        fun u hu1 => mul_ne_zero h2 (inv_ne_zero hu1)
      cases hrs : S.rs with
      | nil =>
        rw [hrs] at hpref; simp only [collapsedInsertPrefix, List.mem_cons, List.not_mem_nil, or_false] at hpref
        rcases hpref with rfl | rfl
        · exact ha_ne _ S.hrLast_ne0 S.hrLast_ne_neg1
        · exact hb_ne _ S.hrLast_ne_neg1
      | cons r0 rest =>
        rw [hrs] at hpref
        have hr0_0 : r0 ≠ 0 := S.hrs_ne0 r0 (by rw [hrs]; exact List.mem_cons_self)
        have hr0_1 : 1 + r0 ≠ 0 := S.hrs_ne_neg1 r0 (by rw [hrs]; exact List.mem_cons_self)
        have hrest_0 : ∀ x ∈ rest, x ≠ 0 := fun x hx => S.hrs_ne0 x (by rw [hrs]; exact List.mem_cons_of_mem _ hx)
        have hrest_1 : ∀ x ∈ rest, 1 + x ≠ 0 := fun x hx => S.hrs_ne_neg1 x (by rw [hrs]; exact List.mem_cons_of_mem _ hx)
        simp only [collapsedInsertPrefix, List.mem_cons] at hpref
        rcases hpref with rfl | hgo
        · exact ha_ne r0 hr0_0 hr0_1
        · have hgo_ne : ∀ (L : List F) (pB : F), pB ≠ 0 → (∀ x ∈ L, x ≠ 0) → (∀ x ∈ L, 1 + x ≠ 0) →
              ∀ z ∈ collapsedInsertGo S.rLast pB L, z ≠ 0 := by
            intro L; induction L with
            | nil =>
              intro pB hpB _ _ z hz
              simp only [collapsedInsertGo, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl
              · exact mul_ne_zero hpB (ha_ne _ S.hrLast_ne0 S.hrLast_ne_neg1)
              · exact hb_ne _ S.hrLast_ne_neg1
            | cons x xs ih =>
              intro pB hpB hx0 hx1 z hz
              simp only [collapsedInsertGo, List.mem_cons] at hz
              rcases hz with rfl | htail
              · exact mul_ne_zero hpB (ha_ne x (hx0 x (List.mem_cons_self)) (hx1 x (List.mem_cons_self)))
              · exact ih (2 * (1 + x)⁻¹) (hb_ne x (hx1 x (List.mem_cons_self)))
                  (fun y hy => hx0 y (List.mem_cons_of_mem _ hy))
                  (fun y hy => hx1 y (List.mem_cons_of_mem _ hy)) z htail
          exact hgo_ne rest (2 * (1 + r0)⁻¹) (hb_ne r0 hr0_1) hrest_0 hrest_1 c hgo
    · exact one_ne_zero
  -- Prove `IsGood w` via `collapsedInsertPrefix_conj` + `half_F_pow_prime_pow` + `trace_AGB_substituted`!
  have hgood_w : IsGood w := by
    apply isGood_of_comp_xy h2
    rw [Qword_comp_xy]
    have hrep : ((List.replicate (p ^ r - 2) (1 : F)).map (fun c => matT (C c * xyPoly F))).prod =
        (matAy F) ^ (p ^ r - 2) := by
      have : ∀ k : ℕ, ((List.replicate k (1 : F)).map (fun c => matT (C c * xyPoly F))).prod =
          (matAy F) ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih, pow_succ', matAy]
      exact this (p ^ r - 2)
    have hApow : ∀ k : ℕ, (matAy F) ^ k * matUtilde F =
        matUtilde F * (C (2 : F)⁻¹ • matF (X : F[X])) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_assoc, U_tilde_conj_A h2, ← Matrix.mul_assoc, ih,
            Matrix.mul_assoc, pow_succ]
    have hconj : (w.map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
        matUtilde F * (C ((S.rs.map (1 + ·)).prod * (1 + S.rLast))⁻¹ •
          (matP_AGB S.rs S.rLast * matF ((X : F[X]) ^ (p ^ r)))) := by
      simp only [w, wordPrPlusG, List.map_append, List.prod_append, hrep]
      rw [Matrix.mul_assoc, hApow (p ^ r - 2), ← Matrix.mul_assoc,
          collapsedInsertPrefix_conj h2 S.rs S.rLast S.hrs_ne_neg1 S.hrLast_ne_neg1,
          Matrix.mul_assoc, Matrix.mul_assoc, ← pow_add, show 2 + (p ^ r - 2) = p ^ r by omega,
          half_F_pow_prime_pow hp hp2 r]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← map_mul]
      congr 2; congr 1
      have hprod_ne : (S.rs.map (1 + ·)).prod * (1 + S.rLast) ≠ 0 := by
        apply mul_ne_zero _ S.hrLast_ne_neg1
        exact List.prod_ne_zero (fun h => by
          rcases List.mem_map.mp h with ⟨u, hu, hu0⟩; exact S.hrs_ne_neg1 u hu hu0)
      field_simp [h2, hprod_ne]
    rw [trace_eq_of_conj_Utilde h2 hconj, Matrix.trace_smul]
    have htr := trace_AGB_substituted (p := p) S 0 r
    simp only [pow_zero, pow_one, Polynomial.comp_X] at htr
    have hmap_id : (matP_AGB S.rs S.rLast).map (fun q => q.comp X) = matP_AGB S.rs S.rLast := by
      ext i j; simp
    rw [hmap_id] at htr
    rw [htr, smul_eq_mul, ← map_mul]
    have hprod_ne : (S.rs.map (1 + ·)).prod * (1 + S.rLast) ≠ 0 := by
      apply mul_ne_zero _ S.hrLast_ne_neg1
      exact List.prod_ne_zero (fun h => by
        rcases List.mem_map.mp h with ⟨u, hu, hu0⟩; exact S.hrs_ne_neg1 u hu hu0)
    rw [inv_mul_cancel₀ hprod_ne, map_one]
  -- Lift by `p^t` and convert to a circuit in `Λ_{2N - 4, F}`!
  let W := (List.replicate (p ^ t) w).flatten
  have hgood_W : IsGood W := isGood_replicate_pow hp hp2 hgood_w t
  have hlen_W : W.length = p ^ t * (p ^ r + S.rs.length) := by
    simp [W, List.length_flatten, List.map_replicate, List.sum_replicate, hlen_w]
  have hne_W : ∀ c ∈ W, c ≠ 0 := by
    intro c hc
    rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
    rw [(List.mem_replicate.mp hl).2] at hcl
    exact hne_w c hcl
  have hN3 : 3 ≤ p ^ t * (p ^ r + S.rs.length) := by
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
    have h2' : 3 ≤ p ^ r + S.rs.length := by have := S.hG; omega
    nlinarith
  exact good_word_gives_circuit hN3 W hlen_W hne_W hgood_W

/-- **Forward Transfer Duality Theorem III (General `G p^{m_A} + p^{m_B}`)**:
For any valid `A^G B` solution `S` over a field `F` of odd prime characteristic `p`,
and every `m_A ≥ 1`, `m_B ≥ 1`, `t ≥ 0`, yields a backtrackless `2N`-circuit in
`Λ_{2N - 4, F}` for `N = p^t * (G * p^{m_A} + p^{m_B})`! -/
theorem forward_transfer_duality_general {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (S : ValidAGBSol F) {mA mB : ℕ} (hmA : 1 ≤ mA) (hmB : 1 ≤ mB) (t : ℕ) :
    let N := p ^ t * (S.rs.length * p ^ mA + p ^ mB)
    Nonempty (BacktracklessCircuit F (2 * N - 4) N) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; have := hp.two_le; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpmA : 2 ≤ p ^ mA := calc
    2 ≤ 3 := by omega
    _ ≤ p ^ 1 := by simp [hp3]
    _ ≤ p ^ mA := Nat.pow_le_pow_right hp.pos hmA
  have hpmB : 2 ≤ p ^ mB := calc
    2 ≤ 3 := by omega
    _ ≤ p ^ 1 := by simp [hp3]
    _ ≤ p ^ mB := Nat.pow_le_pow_right hp.pos hmB
  let w := wordGeneral p mA mB S.rs S.rLast
  let blkA (u : F) : List F := (2 * u * (1 + u)⁻¹) :: (2 * (1 + u)⁻¹) :: List.replicate (p ^ mA - 2) 1
  have hlen_w : w.length = S.rs.length * p ^ mA + p ^ mB := by
    simp only [w, wordGeneral, List.length_append, List.length_cons, List.length_replicate,
      List.length_flatten, List.map_map]
    have hsum : ∀ L : List F, (L.map (fun u => (blkA u).length)).sum = L.length * p ^ mA := by
      intro L; induction L with
      | nil => simp
      | cons x xs ih => simp [blkA, ih]; omega
    have h1 := hsum S.rs
    change (S.rs.map (fun u => (blkA u).length)).sum + (1 + (1 + (p ^ mB - 2))) = _
    rw [h1]; omega
  have hne_w : ∀ c ∈ w, c ≠ 0 := by
    have ha_ne : ∀ u : F, u ≠ 0 → 1 + u ≠ 0 → 2 * u * (1 + u)⁻¹ ≠ 0 :=
      fun u hu hu1 => mul_ne_zero (mul_ne_zero h2 hu) (inv_ne_zero hu1)
    have hb_ne : ∀ u : F, 1 + u ≠ 0 → 2 * (1 + u)⁻¹ ≠ 0 :=
      fun u hu1 => mul_ne_zero h2 (inv_ne_zero hu1)
    intro c hc
    simp only [w, wordGeneral, List.mem_append, List.mem_flatten, List.mem_map,
      List.mem_cons, List.mem_replicate] at hc
    rcases hc with ⟨l, ⟨u, hu, rfl⟩, hcl⟩ | (rfl | rfl | ⟨_, rfl⟩)
    · simp only [List.mem_cons, List.mem_replicate] at hcl
      rcases hcl with rfl | rfl | ⟨_, rfl⟩
      · exact ha_ne u (S.hrs_ne0 u hu) (S.hrs_ne_neg1 u hu)
      · exact hb_ne u (S.hrs_ne_neg1 u hu)
      · exact one_ne_zero
    · exact ha_ne _ S.hrLast_ne0 S.hrLast_ne_neg1
    · exact hb_ne _ S.hrLast_ne_neg1
    · exact one_ne_zero
  have hgood_w : IsGood w := by
    apply isGood_of_comp_xy h2
    rw [Qword_comp_xy]
    have hrest_conj : ∀ (L : List F), (∀ u ∈ L, 1 + u ≠ 0) →
        ((L.map blkA).flatten.map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
          matUtilde F * (C (L.map (1 + ·)).prod⁻¹ •
            (L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hne
        have hx : 1 + x ≠ 0 := hne x (List.mem_cons_self)
        have hxs : ∀ y ∈ xs, 1 + y ≠ 0 := fun y hy => hne y (List.mem_cons_of_mem _ hy)
        have hfold_shift : ∀ (K : List F) (M : Matrix (Fin 2) (Fin 2) F[X]),
            K.foldl (fun A u => A * matMy (C u) ((X : F[X]) ^ (p ^ mA))) M =
              M * K.foldl (fun A u => A * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1 := by
          intro K; induction K with
          | nil => intro M; simp
          | cons z zs ihz =>
            intro M; simp only [List.foldl_cons, Matrix.one_mul]
            rw [ihz (M * matMy (C z) _), ihz (matMy (C z) _), Matrix.mul_assoc]
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append,
          List.prod_cons, List.foldl_cons, Matrix.one_mul]
        rw [Matrix.mul_assoc, ih hxs, ← Matrix.mul_assoc,
            block_conj_pos hp hp2 hx hmA, Matrix.mul_assoc, hfold_shift xs (matMy (C x) _)]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← map_mul]
        congr 2; rw [mul_inv]; ring
    have hfold_map : ∀ (L : List F),
        (L.foldl (fun M u => M * matMy (C u) X) 1).map (Polynomial.comp · (X ^ (p ^ mA))) =
          L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1 := by
      have hstep : ∀ (L : List F) (A : Matrix (Fin 2) (Fin 2) F[X]),
          (L.foldl (fun M u => M * matMy (C u) X) A).map (Polynomial.comp · (X ^ (p ^ mA))) =
            L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA)))
              (A.map (Polynomial.comp · (X ^ (p ^ mA)))) := by
        intro L; induction L with
        | nil => intro A; rfl
        | cons u us ih =>
          intro A; simp only [List.foldl_cons, ih]; congr 1
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matMy, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp,
              Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      intro L; rw [hstep L 1]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hP_map : (matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ mA))) * matF ((X : F[X]) ^ (p ^ mB)) =
        (S.rs.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1) *
          matMy (C S.rLast) ((X : F[X]) ^ (p ^ mB)) := by
      unfold matP_AGB
      have hmul_map : ∀ (M N : Matrix (Fin 2) (Fin 2) F[X]),
          (M * N).map (Polynomial.comp · (X ^ (p ^ mA))) =
            M.map (Polynomial.comp · (X ^ (p ^ mA))) * N.map (Polynomial.comp · (X ^ (p ^ mA))) := by
        intro M N; ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp, Polynomial.mul_comp]
      rw [hmul_map, hfold_map, Matrix.mul_assoc]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matMy, matF, Matrix.mul_apply, Fin.sum_univ_two]
    have hfull_conj : (w.map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
        matUtilde F * (C ((S.rs.map (1 + ·)).prod * (1 + S.rLast))⁻¹ •
          ((matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ mA))) *
            matF ((X : F[X]) ^ (p ^ mB)))) := by
      rw [hP_map]
      simp only [w, wordGeneral, List.map_append, List.prod_append]
      rw [Matrix.mul_assoc, block_conj_pos hp hp2 S.hrLast_ne_neg1 hmB,
          ← Matrix.mul_assoc, hrest_conj S.rs S.hrs_ne_neg1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, ← map_mul]
      congr 2; congr 1; rw [mul_inv]; ring
    rw [trace_eq_of_conj_Utilde h2 hfull_conj, Matrix.trace_smul,
        trace_AGB_substituted (p := p) S mA mB, smul_eq_mul, ← map_mul]
    have hprod_ne : (S.rs.map (1 + ·)).prod * (1 + S.rLast) ≠ 0 := by
      apply mul_ne_zero _ S.hrLast_ne_neg1
      exact List.prod_ne_zero (fun h => by
        rcases List.mem_map.mp h with ⟨u, hu, hu0⟩; exact S.hrs_ne_neg1 u hu hu0)
    rw [inv_mul_cancel₀ hprod_ne, map_one]
  let W := (List.replicate (p ^ t) w).flatten
  have hgood_W : IsGood W := isGood_replicate_pow hp hp2 hgood_w t
  have hlen_W : W.length = p ^ t * (S.rs.length * p ^ mA + p ^ mB) := by
    simp [W, List.length_flatten, List.map_replicate, List.sum_replicate, hlen_w]
  have hne_W : ∀ c ∈ W, c ≠ 0 := by
    intro c hc
    rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
    rw [(List.mem_replicate.mp hl).2] at hcl
    exact hne_w c hcl
  have hN3 : 3 ≤ p ^ t * (S.rs.length * p ^ mA + p ^ mB) := by
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
    have hG : 1 ≤ S.rs.length := S.hG
    have h2' : 3 ≤ S.rs.length * p ^ mA + p ^ mB := by nlinarith
    nlinarith
  exact good_word_gives_circuit hN3 W hlen_W hne_W hgood_W

/-- **Forward Transfer Duality Theorem II (`G * p^r + 1`)**:
The EXACT dual length `N = p^t * (G * p^r + 1)` from the SAME `ValidAGBSol` `S`! -/
theorem forward_transfer_duality_Gpr_plus_1 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (S : ValidAGBSol F) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N := p ^ t * (S.rs.length * p ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N - 4) N) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; have := hp.two_le; omega
  have hpm2 : 2 ≤ p ^ r := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 2 ≤ 3 := by omega
      _ ≤ p ^ 1 := by simp [hp3]
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  let w := wordGprPlus1 p r S.rs S.rLast
  have hrs_ne_nil : S.rs ≠ [] := by intro h; have := S.hG; rw [h] at this; simp at this
  rcases List.exists_cons_of_ne_nil hrs_ne_nil with ⟨r0, rest, hrs_eq⟩
  have hlen_w : w.length = S.rs.length * p ^ r + 1 := by
    simp only [w, wordGprPlus1, hrs_eq, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, List.length_flatten, List.map_map]
    have hsum : (rest.map (fun u => (2 * u * (1 + u)⁻¹ :: 2 * (1 + u)⁻¹ :: List.replicate (p ^ r - 2) (1 : F)).length)).sum =
        rest.length * p ^ r := by
      have : ∀ L : List F, (L.map (fun u => (2 * u * (1 + u)⁻¹ :: 2 * (1 + u)⁻¹ :: List.replicate (p ^ r - 2) (1 : F)).length)).sum =
          L.length * p ^ r := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih => simp [ih]; omega
      exact this rest
    change 1 + (1 + (p ^ r - 2)) + _ + 1 = (rest.length + 1) * p ^ r + 1
    rw [hsum]; omega
  have hne_w : ∀ c ∈ w, c ≠ 0 := by
    have ha_ne : ∀ u : F, u ≠ 0 → 1 + u ≠ 0 → 2 * u * (1 + u)⁻¹ ≠ 0 :=
      fun u hu hu1 => mul_ne_zero (mul_ne_zero h2 hu) (inv_ne_zero hu1)
    have hb_ne : ∀ u : F, 1 + u ≠ 0 → 2 * (1 + u)⁻¹ ≠ 0 :=
      fun u hu1 => mul_ne_zero h2 (inv_ne_zero hu1)
    have hr0_0 : r0 ≠ 0 := S.hrs_ne0 r0 (by rw [hrs_eq]; exact List.mem_cons_self)
    have hr0_1 : 1 + r0 ≠ 0 := S.hrs_ne_neg1 r0 (by rw [hrs_eq]; exact List.mem_cons_self)
    intro c hc
    simp only [w, wordGprPlus1, hrs_eq, List.mem_append, List.mem_cons, List.mem_replicate,
      List.mem_flatten, List.mem_map, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl | ⟨_, rfl⟩) | ⟨l, ⟨u, hu, rfl⟩, hcl⟩) | rfl
    · exact mul_ne_zero (hb_ne _ S.hrLast_ne_neg1) (ha_ne r0 hr0_0 hr0_1)
    · exact hb_ne r0 hr0_1
    · exact one_ne_zero
    · simp only [List.mem_cons, List.mem_replicate] at hcl
      have hu0 : u ≠ 0 := S.hrs_ne0 u (by rw [hrs_eq]; exact List.mem_cons_of_mem _ hu)
      have hu1 : 1 + u ≠ 0 := S.hrs_ne_neg1 u (by rw [hrs_eq]; exact List.mem_cons_of_mem _ hu)
      rcases hcl with rfl | rfl | ⟨_, rfl⟩
      · exact ha_ne u hu0 hu1
      · exact hb_ne u hu1
      · exact one_ne_zero
    · exact ha_ne _ S.hrLast_ne0 S.hrLast_ne_neg1
  -- Prove `IsGood w`: cyclically conjugate `T(b_G * a_0 x) = (-x)⁻¹ T(b_G x) adj(A) T(a_0 x)`!
  have hgood_w : IsGood w := by
    apply isGood_of_comp_xy h2
    rw [Qword_comp_xy]
    let a (u : F) : F := 2 * u * (1 + u)⁻¹
    let b (u : F) : F := 2 * (1 + u)⁻¹
    let blk (u : F) : List F := a u :: b u :: List.replicate (p ^ r - 2) 1
    let Bmat (u : F) : Matrix (Fin 2) (Fin 2) F[X] := (blk u).map (fun c => matT (C c * xyPoly F)) |>.prod
    let restMat : Matrix (Fin 2) (Fin 2) F[X] :=
      ((rest.map blk).flatten.map (fun c => matT (C c * xyPoly F))).prod
    -- By cyclic invariance of trace:
    -- `(-x) * tr(Q_w(x)) = tr(T(b_G x) adj(A) * T(a_0 x) T(b_0 x) A^{p^r-2} * restMat * T(a_G x))`
    -- `= tr(Bmat r0 * restMat * T(a_G x) T(b_G x) adj(A))`!!
    have htr_cyc : (-xyPoly F) * ((w.map (fun c => matT (C c * xyPoly F))).prod).trace =
        (Bmat r0 * restMat * (matT (C (a S.rLast) * xyPoly F) * matT (C (b S.rLast) * xyPoly F) * adj2 (matAy F))).trace := by
      have habs : (-xyPoly F) • matT (C (b S.rLast * a r0) * xyPoly F) =
          matT (C (b S.rLast) * xyPoly F) * adj2 (matAy F) * matT (C (a r0) * xyPoly F) := by
        simpa [matAy, map_mul, mul_assoc] using (T_absorption (C (b S.rLast)) (C (a r0)) (xyPoly F)).symm
      have hw_split : (w.map (fun c => matT (C c * xyPoly F))).prod =
          matT (C (b S.rLast * a r0) * xyPoly F) *
            ((matT (C (b r0) * xyPoly F) * ((List.replicate (p ^ r - 2) (1 : F)).map (fun c => matT (C c * xyPoly F))).prod) *
            restMat * matT (C (a S.rLast) * xyPoly F)) := by
        simp only [w, wordGprPlus1, hrs_eq, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, restMat, blk, a, b, Matrix.mul_assoc]
      rw [← smul_eq_mul, ← Matrix.trace_smul, hw_split, ← Matrix.smul_mul, habs]
      have hB0 : Bmat r0 = matT (C (a r0) * xyPoly F) *
          (matT (C (b r0) * xyPoly F) * ((List.replicate (p ^ r - 2) (1 : F)).map (fun c => matT (C c * xyPoly F))).prod) := by
        simp [Bmat, blk, a, b, Matrix.mul_assoc]
      rw [hB0]
      have h1 : (matT (C (b S.rLast) * xyPoly F) * adj2 (matAy F) * matT (C (a r0) * xyPoly F) *
          (matT (C (b r0) * xyPoly F) * ((List.replicate (p ^ r - 2) (1 : F)).map (fun c => matT (C c * xyPoly F))).prod *
            restMat * matT (C (a S.rLast) * xyPoly F))) =
          (matT (C (b S.rLast) * xyPoly F) * adj2 (matAy F)) *
          ((matT (C (a r0) * xyPoly F) * (matT (C (b r0) * xyPoly F) *
            ((List.replicate (p ^ r - 2) (1 : F)).map (fun c => matT (C c * xyPoly F))).prod) * restMat) *
            matT (C (a S.rLast) * xyPoly F)) := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    -- Now conjugate the RHS by `Ũ`!
    have hrest_conj : ∀ (L : List F), (∀ u ∈ L, 1 + u ≠ 0) →
        ((L.map blk).flatten.map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
          matUtilde F * (C (L.map (1 + ·)).prod⁻¹ •
            (L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ r))) 1)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hne
        have hx : 1 + x ≠ 0 := hne x (List.mem_cons_self)
        have hxs : ∀ y ∈ xs, 1 + y ≠ 0 := fun y hy => hne y (List.mem_cons_of_mem _ hy)
        have hfold_shift : ∀ (K : List F) (M : Matrix (Fin 2) (Fin 2) F[X]),
            K.foldl (fun A u => A * matMy (C u) ((X : F[X]) ^ (p ^ r))) M =
              M * K.foldl (fun A u => A * matMy (C u) ((X : F[X]) ^ (p ^ r))) 1 := by
          intro K; induction K with
          | nil => intro M; simp
          | cons z zs ihz =>
            intro M; simp only [List.foldl_cons, Matrix.one_mul]
            rw [ihz (M * matMy (C z) _), ihz (matMy (C z) _), Matrix.mul_assoc]
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append,
          List.prod_cons, List.foldl_cons, Matrix.one_mul]
        rw [Matrix.mul_assoc, ih hxs, ← Matrix.mul_assoc,
            block_conj_pos hp hp2 hx hr, Matrix.mul_assoc, hfold_shift xs (matMy (C x) _)]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← map_mul]
        congr 2; rw [mul_inv]; ring
    have hsingle_last : matT (C (a S.rLast) * xyPoly F) * matT (C (b S.rLast) * xyPoly F) *
        adj2 (matAy F) * matUtilde F =
        (-xyPoly F) • (matUtilde F * (C (1 + S.rLast)⁻¹ • matMy (C S.rLast) X)) := by
      have hconjA := U_tilde_conj_A (F := F) h2
      have hmulR : (matT (C (a S.rLast) * xyPoly F) * matT (C (b S.rLast) * xyPoly F) *
          adj2 (matAy F) * matUtilde F) * (C (2 : F)⁻¹ • matF (X : F[X])) =
          ((-xyPoly F) • (matUtilde F * (C (1 + S.rLast)⁻¹ • matMy (C S.rLast) X))) *
          (C (2 : F)⁻¹ • matF (X : F[X])) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← hconjA,
            ← Matrix.mul_assoc (adj2 (matAy F)), adj2_mul]
        simp only [matAy, det_matT, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
        rw [← Matrix.mul_assoc, U_tilde_conj_block h2 S.hrLast_ne_neg1, sq]
        congr 1; rw [Matrix.mul_assoc, Matrix.mul_assoc]; congr 1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [matMy, matF, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
        all_goals
          have h22 : (2 : F) * (1 + S.rLast)⁻¹ * (2 : F)⁻¹ = (1 + S.rLast)⁻¹ := by
            field_simp [h2, S.hrLast_ne_neg1]
          calc _ = C ((2 : F) * (1 + S.rLast)⁻¹ * (2 : F)⁻¹) * _ := by simp only [map_mul]; ring
            _ = C (1 + S.rLast)⁻¹ * _ := by rw [h22]
            _ = _ := by ring
      have hdetF : (C (2 : F)⁻¹ • matF (X : F[X])).det ≠ 0 := by
        rw [Matrix.det_smul, Fintype.card_fin]
        have hd : (matF (X : F[X])).det = 1 - X ^ 2 := by simp [matF, Matrix.det_fin_two, sq]
        rw [hd]
        have hne1 : (1 - (X : F[X]) ^ 2) ≠ 0 := fun h0 => by have := congrArg (eval 0) h0; simp at this
        exact mul_ne_zero (pow_ne_zero 2 (C_ne_zero.mpr (inv_ne_zero h2))) hne1
      have hmul_adj := congrArg (· * adj2 (C (2 : F)⁻¹ • matF (X : F[X]))) hmulR
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_adj2, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.mul_one] at hmul_adj
      ext i j
      have hij := congrArg (fun M => M i j) hmul_adj
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ hdetF hij
    have hfull_conj : (Bmat r0 * restMat *
        (matT (C (a S.rLast) * xyPoly F) * matT (C (b S.rLast) * xyPoly F) * adj2 (matAy F))) * matUtilde F =
        matUtilde F * ((-xyPoly F) • (C ((S.rs.map (1 + ·)).prod * (1 + S.rLast))⁻¹ •
          ((matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ r))) * matF X))) := by
      have hfold_map : ∀ (L : List F),
          (L.foldl (fun M u => M * matMy (C u) X) 1).map (Polynomial.comp · (X ^ (p ^ r))) =
            L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ r))) 1 := by
        have hstep : ∀ (L : List F) (A : Matrix (Fin 2) (Fin 2) F[X]),
            (L.foldl (fun M u => M * matMy (C u) X) A).map (Polynomial.comp · (X ^ (p ^ r))) =
              L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ r)))
                (A.map (Polynomial.comp · (X ^ (p ^ r)))) := by
          intro L; induction L with
          | nil => intro A; rfl
          | cons u us ih =>
            intro A
            simp only [List.foldl_cons, ih]
            congr 1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [matMy, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp,
                Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        intro L; rw [hstep L 1]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
      have hP_map : (matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ r))) * matF X =
          (S.rs.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ r))) 1) * matMy (C S.rLast) X := by
        unfold matP_AGB
        have hmul_map : ∀ (M N : Matrix (Fin 2) (Fin 2) F[X]),
            (M * N).map (Polynomial.comp · (X ^ (p ^ r))) =
              M.map (Polynomial.comp · (X ^ (p ^ r))) * N.map (Polynomial.comp · (X ^ (p ^ r))) := by
          intro M N; ext i j
          simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp, Polynomial.mul_comp]
        rw [hmul_map, hfold_map, Matrix.mul_assoc]
        congr 1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matMy, matF, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hP_map]
      have hB_all : Bmat r0 * restMat =
          ((S.rs.map blk).flatten.map (fun c => matT (C c * xyPoly F))).prod := by
        simp [hrs_eq, Bmat, restMat]
      rw [hB_all, Matrix.mul_assoc, hsingle_last, Matrix.mul_smul, ← Matrix.mul_assoc,
          hrest_conj S.rs S.hrs_ne_neg1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, ← map_mul]
      congr 2; congr 1
      rw [mul_inv]; ring
    rw [trace_eq_of_conj_Utilde h2 hfull_conj, Matrix.trace_smul, Matrix.trace_smul] at htr_cyc
    have htr := trace_AGB_substituted (p := p) S r 0
    simp only [pow_zero, pow_one] at htr
    rw [htr, smul_eq_mul, smul_eq_mul, ← map_mul] at htr_cyc
    have hprod_ne : (S.rs.map (1 + ·)).prod * (1 + S.rLast) ≠ 0 := by
      apply mul_ne_zero _ S.hrLast_ne_neg1
      exact List.prod_ne_zero (fun h => by
        rcases List.mem_map.mp h with ⟨u, hu, hu0⟩; exact S.hrs_ne_neg1 u hu hu0)
    rw [inv_mul_cancel₀ hprod_ne, map_one, mul_one] at htr_cyc
    have hnegx_ne : (-xyPoly F : F[X]) ≠ 0 := by
      have h4 : (4 : F) ≠ 0 := by
        intro h0; exact h2 (by
          have : (2 : F) * 2 = 0 := by linear_combination h0
          exact (mul_eq_zero.mp this).elim id id)
      intro h0; have := congrArg (eval 0) h0; simp [xyPoly, h4] at this
    exact mul_left_cancel₀ hnegx_ne (by rw [htr_cyc, mul_one])
  let W := (List.replicate (p ^ t) w).flatten
  have hgood_W : IsGood W := isGood_replicate_pow hp hp2 hgood_w t
  have hlen_W : W.length = p ^ t * (S.rs.length * p ^ r + 1) := by
    simp [W, List.length_flatten, List.map_replicate, List.sum_replicate, hlen_w]
  have hne_W : ∀ c ∈ W, c ≠ 0 := by
    intro c hc
    rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
    rw [(List.mem_replicate.mp hl).2] at hcl
    exact hne_w c hcl
  have hN3 : 3 ≤ p ^ t * (S.rs.length * p ^ r + 1) := by
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
    have hG : 1 ≤ S.rs.length := S.hG
    have h2' : 3 ≤ S.rs.length * p ^ r + 1 := by nlinarith
    nlinarith
  exact good_word_gives_circuit hN3 W hlen_W hne_W hgood_W

/-- **Forward Transfer Duality Theorem III (General `G p^{m_A} + p^{m_B}`)**:
For any valid `A^G B` solution `S` over a field `F` of odd prime characteristic `p`,
and every `m_A ≥ 1`, `m_B ≥ 1`, `t ≥ 0`, yields a backtrackless `2N`-circuit in
`Λ_{2N - 4, F}` for `N = p^t * (G * p^{m_A} + p^{m_B})`! -/
theorem forward_transfer_duality_general {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (S : ValidAGBSol F) {mA mB : ℕ} (hmA : 1 ≤ mA) (hmB : 1 ≤ mB) (t : ℕ) :
    let N := p ^ t * (S.rs.length * p ^ mA + p ^ mB)
    Nonempty (BacktracklessCircuit F (2 * N - 4) N) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; have := hp.two_le; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpmA : 2 ≤ p ^ mA := calc
    2 ≤ 3 := by omega
    _ ≤ p ^ 1 := by simp [hp3]
    _ ≤ p ^ mA := Nat.pow_le_pow_right hp.pos hmA
  have hpmB : 2 ≤ p ^ mB := calc
    2 ≤ 3 := by omega
    _ ≤ p ^ 1 := by simp [hp3]
    _ ≤ p ^ mB := Nat.pow_le_pow_right hp.pos hmB
  let w := wordGeneral p mA mB S.rs S.rLast
  let blkA (u : F) : List F := (2 * u * (1 + u)⁻¹) :: (2 * (1 + u)⁻¹) :: List.replicate (p ^ mA - 2) 1
  have hlen_w : w.length = S.rs.length * p ^ mA + p ^ mB := by
    simp only [w, wordGeneral, List.length_append, List.length_cons, List.length_replicate,
      List.length_flatten, List.map_map]
    have hsum : ∀ L : List F, (L.map (fun u => (blkA u).length)).sum = L.length * p ^ mA := by
      intro L; induction L with
      | nil => simp
      | cons x xs ih => simp [blkA, ih]; omega
    have h1 := hsum S.rs
    change (S.rs.map (fun u => (blkA u).length)).sum + (1 + (1 + (p ^ mB - 2))) = _
    rw [h1]; omega
  have hne_w : ∀ c ∈ w, c ≠ 0 := by
    have ha_ne : ∀ u : F, u ≠ 0 → 1 + u ≠ 0 → 2 * u * (1 + u)⁻¹ ≠ 0 :=
      fun u hu hu1 => mul_ne_zero (mul_ne_zero h2 hu) (inv_ne_zero hu1)
    have hb_ne : ∀ u : F, 1 + u ≠ 0 → 2 * (1 + u)⁻¹ ≠ 0 :=
      fun u hu1 => mul_ne_zero h2 (inv_ne_zero hu1)
    intro c hc
    simp only [w, wordGeneral, List.mem_append, List.mem_flatten, List.mem_map,
      List.mem_cons, List.mem_replicate] at hc
    rcases hc with ⟨l, ⟨u, hu, rfl⟩, hcl⟩ | (rfl | rfl | ⟨_, rfl⟩)
    · simp only [List.mem_cons, List.mem_replicate] at hcl
      rcases hcl with rfl | rfl | ⟨_, rfl⟩
      · exact ha_ne u (S.hrs_ne0 u hu) (S.hrs_ne_neg1 u hu)
      · exact hb_ne u (S.hrs_ne_neg1 u hu)
      · exact one_ne_zero
    · exact ha_ne _ S.hrLast_ne0 S.hrLast_ne_neg1
    · exact hb_ne _ S.hrLast_ne_neg1
    · exact one_ne_zero
  have hgood_w : IsGood w := by
    apply isGood_of_comp_xy h2
    rw [Qword_comp_xy]
    have hrest_conj : ∀ (L : List F), (∀ u ∈ L, 1 + u ≠ 0) →
        ((L.map blkA).flatten.map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
          matUtilde F * (C (L.map (1 + ·)).prod⁻¹ •
            (L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hne
        have hx : 1 + x ≠ 0 := hne x (List.mem_cons_self)
        have hxs : ∀ y ∈ xs, 1 + y ≠ 0 := fun y hy => hne y (List.mem_cons_of_mem _ hy)
        have hfold_shift : ∀ (K : List F) (M : Matrix (Fin 2) (Fin 2) F[X]),
            K.foldl (fun A u => A * matMy (C u) ((X : F[X]) ^ (p ^ mA))) M =
              M * K.foldl (fun A u => A * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1 := by
          intro K; induction K with
          | nil => intro M; simp
          | cons z zs ihz =>
            intro M; simp only [List.foldl_cons, Matrix.one_mul]
            rw [ihz (M * matMy (C z) _), ihz (matMy (C z) _), Matrix.mul_assoc]
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append,
          List.prod_cons, List.foldl_cons, Matrix.one_mul]
        rw [Matrix.mul_assoc, ih hxs, ← Matrix.mul_assoc,
            block_conj_pos hp hp2 hx hmA, Matrix.mul_assoc, hfold_shift xs (matMy (C x) _)]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← map_mul]
        congr 2; rw [mul_inv]; ring
    have hfold_map : ∀ (L : List F),
        (L.foldl (fun M u => M * matMy (C u) X) 1).map (Polynomial.comp · (X ^ (p ^ mA))) =
          L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1 := by
      have hstep : ∀ (L : List F) (A : Matrix (Fin 2) (Fin 2) F[X]),
          (L.foldl (fun M u => M * matMy (C u) X) A).map (Polynomial.comp · (X ^ (p ^ mA))) =
            L.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA)))
              (A.map (Polynomial.comp · (X ^ (p ^ mA)))) := by
        intro L; induction L with
        | nil => intro A; rfl
        | cons u us ih =>
          intro A; simp only [List.foldl_cons, ih]; congr 1
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matMy, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp,
              Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      intro L; rw [hstep L 1]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hP_map : (matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ mA))) * matF ((X : F[X]) ^ (p ^ mB)) =
        (S.rs.foldl (fun M u => M * matMy (C u) ((X : F[X]) ^ (p ^ mA))) 1) *
          matMy (C S.rLast) ((X : F[X]) ^ (p ^ mB)) := by
      unfold matP_AGB
      have hmul_map : ∀ (M N : Matrix (Fin 2) (Fin 2) F[X]),
          (M * N).map (Polynomial.comp · (X ^ (p ^ mA))) =
            M.map (Polynomial.comp · (X ^ (p ^ mA))) * N.map (Polynomial.comp · (X ^ (p ^ mA))) := by
        intro M N; ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp, Polynomial.mul_comp]
      rw [hmul_map, hfold_map, Matrix.mul_assoc]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matMy, matF, Matrix.mul_apply, Fin.sum_univ_two]
    have hfull_conj : (w.map (fun c => matT (C c * xyPoly F))).prod * matUtilde F =
        matUtilde F * (C ((S.rs.map (1 + ·)).prod * (1 + S.rLast))⁻¹ •
          ((matP_AGB S.rs S.rLast).map (Polynomial.comp · (X ^ (p ^ mA))) *
            matF ((X : F[X]) ^ (p ^ mB)))) := by
      rw [hP_map]
      simp only [w, wordGeneral, List.map_append, List.prod_append]
      rw [Matrix.mul_assoc, block_conj_pos hp hp2 S.hrLast_ne_neg1 hmB,
          ← Matrix.mul_assoc, hrest_conj S.rs S.hrs_ne_neg1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, ← map_mul]
      congr 2; congr 1; rw [mul_inv]; ring
    rw [trace_eq_of_conj_Utilde h2 hfull_conj, Matrix.trace_smul,
        trace_AGB_substituted (p := p) S mA mB, smul_eq_mul, ← map_mul]
    have hprod_ne : (S.rs.map (1 + ·)).prod * (1 + S.rLast) ≠ 0 := by
      apply mul_ne_zero _ S.hrLast_ne_neg1
      exact List.prod_ne_zero (fun h => by
        rcases List.mem_map.mp h with ⟨u, hu, hu0⟩; exact S.hrs_ne_neg1 u hu hu0)
    rw [inv_mul_cancel₀ hprod_ne, map_one]
  let W := (List.replicate (p ^ t) w).flatten
  have hgood_W : IsGood W := isGood_replicate_pow hp hp2 hgood_w t
  have hlen_W : W.length = p ^ t * (S.rs.length * p ^ mA + p ^ mB) := by
    simp [W, List.length_flatten, List.map_replicate, List.sum_replicate, hlen_w]
  have hne_W : ∀ c ∈ W, c ≠ 0 := by
    intro c hc
    rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
    rw [(List.mem_replicate.mp hl).2] at hcl
    exact hne_w c hcl
  have hN3 : 3 ≤ p ^ t * (S.rs.length * p ^ mA + p ^ mB) := by
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
    have hG : 1 ≤ S.rs.length := S.hG
    have h2' : 3 ≤ S.rs.length * p ^ mA + p ^ mB := by nlinarith
    nlinarith
  exact good_word_gives_circuit hN3 W hlen_W hne_W hgood_W

/-- **Pole-Free Converse Transfer Duality Theorem (`converse_transfer_duality_pole_free`)**:
Let `Y = (y_1, ..., y_{G+2}) ∈ (F^*)^{G+2}` be a pole-free insert for `((1), 2)`:
- `tr(Q_Y(x) adj(A)²) = 2 (-x)²` and `tr(Q_Y(x) adj(A)) = (-x)` (inverse-free form of Bai's Theorem 3.2),
- `b₀ = 2 - y₁ ≠ 0`, and recursively `a_i = y_{i+1} / b_{i-1}`, `b_i = 2 - a_i ≠ 0` for `1 ≤ i ≤ G`,
- `r_i = a_i / b_i` (`0 ≤ i ≤ G`), and `λ = y_{G+2} / b_G`.
Then by our 3-line proof:
1. `λ = 1` (evaluating the difference at `y = 0`),
2. `r_G = -r₀` (evaluating at `y = 1`),
3. `(r₀, ..., r_{G-1}, -r₀)` satisfies the `A^G B` trace system (`tr P(y) = ∏(1 + r_i)` and `P_{01} + P_{10} = 0`)! -/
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
  -- 3-line proof of `λ = 1`!
  -- Subtract `h1` from `h2_eq`:
  --   `C (1 - lam) * X * P 1 1 + C lam * X^2 * P 0 1 + X^2 * P 1 0 = 0`!
  -- Cancel `X`:
  --   `C (1 - lam) * P 1 1 + X * (C lam * P 0 1 + P 1 0) = 0`!
  -- Evaluate at `X = 0`, where `P 1 1 (0) = 1`:
  --   `(1 - lam) * 1 = 0  ==>  lam = 1`!!
  let P := matP_AGB rs rLast
  have hdiff : X * (C (1 - lam) * P 1 1 + X * (C lam * P 0 1 + P 1 0)) = 0 := by
    change _ at h1 h2_eq
    have : C (1 - lam) = 1 - C lam := by simp
    linear_combination h2_eq - h1
  have hdiff' : C (1 - lam) * P 1 1 + X * (C lam * P 0 1 + P 1 0) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left X_ne_zero
  -- Evaluate `P 1 1` at `0`: `matMy (C r) X` at `X = 0` is `diag(r, 1)`, so `P(0) = diag(∏ r, 1)`!
  have hP11_0 : (P 1 1).eval 0 = 1 := by
    have hfold0 : ∀ (L : List F),
        (L.foldl (fun M r => M * matMy (C r) X) 1).map (eval 0) = !![L.prod, 0; 0, 1] := by
      have hstep : ∀ (L : List F) (A : Matrix (Fin 2) (Fin 2) F[X]),
          (L.foldl (fun M r => M * matMy (C r) X) A).map (eval 0) =
            A.map (eval 0) * !![L.prod, 0; 0, 1] := by
        intro L; induction L with
        | nil => intro A; simp
        | cons x xs ih =>
          intro A
          simp only [List.foldl_cons, ih, List.prod_cons]
          have hmul : (A * matMy (C x) X).map (eval 0) = A.map (eval 0) * !![x, 0; 0, 1] := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [matMy, Matrix.mul_apply, Fin.sum_univ_two]
          rw [hmul, Matrix.mul_assoc]
          congr 1; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
      intro L; rw [hstep L 1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hP0 : P.map (eval 0) = !![rs.prod * rLast, 0; 0, 1] := by
      unfold P matP_AGB
      have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) F[X]),
          (M * N).map (eval 0) = M.map (eval 0) * N.map (eval 0) := by
        intro M N; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul, hfold0 rs]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have := congrArg (fun M => M 1 1) hP0
    simpa using this
  have hev0 := congrArg (eval 0) hdiff'
  simp only [eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero, eval_zero, hP11_0, mul_one] at hev0
  have hlam : lam = 1 := (sub_eq_zero.mp hev0).symm
  -- Plug `λ = 1` back into `h1` and `hdiff'`!
  subst hlam
  simp only [sub_self, map_zero, zero_mul, add_zero, zero_add, map_one, one_mul] at h1 hdiff'
  have htr : P.trace = C ((rs.map (1 + ·)).prod * (1 + rLast)) := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    apply mul_left_cancel₀ X_ne_zero
    linear_combination h1
  have hoff : P 0 1 + P 1 0 = 0 :=
    (mul_eq_zero.mp hdiff').resolve_left X_ne_zero
  -- Evaluate `P_{01}(1) + P_{10}(1) = 0` to prove `rLast = -r0`!
  have hrLast_eq : ∀ r0 rest, rs = r0 :: rest → rLast = -r0 := by
    intro r0 rest hrs_eq
    have hfold1 : ∀ (L : List F),
        (L.foldl (fun M r => M * matMy (C r) X) (matMy (C r0) X)).map (eval 1) =
          (L.map (1 + ·)).prod • !![r0, r0; 1, 1] := by
      intro L
      induction L with
      | nil =>
        ext i j; fin_cases i <;> fin_cases j <;> simp [matMy]
      | cons x xs ih =>
        have hshift : ∀ (K : List F) (A : Matrix (Fin 2) (Fin 2) F[X]),
            (K.foldl (fun M r => M * matMy (C r) X) A).map (eval 1) =
              A.map (eval 1) * (K.foldl (fun M r => M * matMy (C r) X) 1).map (eval 1) := by
          intro K; induction K with
          | nil => intro A; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
          | cons z zs ihz =>
            intro A; simp only [List.foldl_cons, Matrix.one_mul]
            rw [ihz (A * matMy (C z) X), ihz (matMy (C z) X)]
            have hmul : (A * matMy (C z) X).map (eval 1) = A.map (eval 1) * (matMy (C z) X).map (eval 1) := by
              ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
            rw [hmul, Matrix.mul_assoc]
        have hstep : (matMy (C r0) X * matMy (C x) X).map (eval 1) =
            (1 + x) • (matMy (C r0) X).map (eval 1) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matMy, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [hshift xs (matMy (C r0) X * matMy (C x) X), hstep, Matrix.smul_mul, ← hshift xs (matMy (C r0) X), ih, smul_smul]
    have hP1 : P.map (eval 1) = (rest.map (1 + ·)).prod • !![r0 * rLast, r0; rLast, 1] := by
      have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) F[X]),
          (M * N).map (eval 1) = M.map (eval 1) * N.map (eval 1) := by
        intro M N; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
      unfold P matP_AGB
      rw [hrs_eq, List.foldl_cons, Matrix.one_mul, hmul, hfold1 rest, Matrix.smul_mul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hev1 : (P 0 1).eval 1 + (P 1 0).eval 1 = 0 := by
      have := congrArg (eval 1) hoff; simpa using this
    have h01 : (P 0 1).eval 1 = (rest.map (1 + ·)).prod * r0 := by
      have := congrArg (fun M => M 0 1) hP1; simpa using this
    have h10 : (P 1 0).eval 1 = (rest.map (1 + ·)).prod * rLast := by
      have := congrArg (fun M => M 1 0) hP1; simpa using this
    rw [h01, h10, ← mul_add] at hev1
    have hrest_ne : (rest.map (1 + ·)).prod ≠ 0 :=
      List.prod_ne_zero (fun h => by
        rcases List.mem_map.mp h with ⟨u, hu, hu0⟩
        exact hrs_ne_neg1 u (by rw [hrs_eq]; exact List.mem_cons_of_mem _ hu) hu0)
    have hsum0 : r0 + rLast = 0 := (mul_eq_zero.mp hev1).resolve_left hrest_ne
    linear_combination hsum0
  exact ⟨rfl, hrLast_eq, htr, hoff⟩

/-! ### Palindromic Annihilation Theorem (All `G ≥ 1`) & Exact Completeness (`G = 3, 4`) -/

/-- Symmetric middle product `S(mid) = D(s₁) F D(s₂) F ⋯ F D(s_{k})` for nonempty `mid`. -/
def symMidMat : List F → Matrix (Fin 2) (Fin 2) F[X]
  | [] => 1
  | [s] => !![C s, 0; 0, 1]
  | s :: more => !![C s, 0; 0, 1] * matF X * symMidMat more

lemma matF_transpose {R : Type*} [CommRing R] (z : R) : (matF z)ᵀ = matF z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matF]

lemma symMidMat_transpose : ∀ (mid : List F), (symMidMat mid)ᵀ = symMidMat mid.reverse := by
  intro mid
  induction mid with
  | nil => simp [symMidMat]
  | cons s rest ih =>
    cases rest with
    | nil =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [symMidMat]
    | cons s₂ more =>
      have happend : ∀ (u : List F) (a : F), u ≠ [] →
          symMidMat (u ++ [a]) = symMidMat u * matF X * !![C a, 0; 0, 1] := by
        intro u
        induction u with
        | nil => intro _ h; exact absurd rfl h
        | cons x xs ihu =>
          intro a _
          cases xs with
          | nil => simp [symMidMat]
          | cons y ys =>
            simp only [List.cons_append, symMidMat, ihu a (List.cons_ne_nil _ _), Matrix.mul_assoc]
      have hD_tr : (!![C s, 0; 0, 1] : Matrix (Fin 2) (Fin 2) F[X])ᵀ = !![C s, 0; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      simp only [symMidMat, List.reverse_cons]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, matF_transpose, hD_tr, ih,
          happend (s₂ :: more).reverse s (by simp), Matrix.mul_assoc]

/-- Relate `matP_AGB (r0 :: mid) (-r0)` to `D(r0) * F * symMidMat mid * F * D(-r0)`! -/
lemma matP_AGB_eq_symMid (r0 : F) (mid : List F) (hmid : mid ≠ []) :
    matP_AGB (r0 :: mid) (-r0) =
      !![C r0, 0; 0, 1] * (matF X * symMidMat mid * matF X) * !![C (-r0), 0; 0, 1] := by
  have hM_split : ∀ (r : F), matMy (C r) X = !![C r, 0; 0, 1] * matF X := by
    intro r; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matMy, matF, Matrix.mul_apply, Fin.sum_univ_two]
  have hfold : ∀ (L : List F), L ≠ [] →
      L.foldl (fun M u => M * matMy (C u) X) 1 = symMidMat L * matF X := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _
      have hshift : ∀ (K : List F) (A : Matrix (Fin 2) (Fin 2) F[X]),
          K.foldl (fun M u => M * matMy (C u) X) A = A * K.foldl (fun M u => M * matMy (C u) X) 1 := by
        intro K; induction K with
        | nil => intro A; simp
        | cons z zs ihz =>
          intro A; simp only [List.foldl_cons, Matrix.one_mul]
          rw [ihz (A * matMy (C z) X), ihz (matMy (C z) X), Matrix.mul_assoc]
      cases xs with
      | nil => simp [symMidMat, hM_split]
      | cons y ys =>
        simp only [List.foldl_cons, Matrix.one_mul, symMidMat]
        rw [hshift (y :: ys) (matMy (C x) X), ih (List.cons_ne_nil _ _), hM_split x]
        simp only [Matrix.mul_assoc]
  unfold matP_AGB
  have hshift : ∀ (K : List F) (A : Matrix (Fin 2) (Fin 2) F[X]),
      K.foldl (fun M u => M * matMy (C u) X) A = A * K.foldl (fun M u => M * matMy (C u) X) 1 := by
    intro K; induction K with
    | nil => intro A; simp
    | cons z zs ihz =>
      intro A; simp only [List.foldl_cons, Matrix.one_mul]
      rw [ihz (A * matMy (C z) X), ihz (matMy (C z) X), Matrix.mul_assoc]
  simp only [List.foldl_cons, Matrix.one_mul]
  rw [hshift mid (matMy (C r0) X), hfold mid hmid, hM_split r0]
  simp only [Matrix.mul_assoc]

/-- **PALINDROMIC ANNIHILATION THEOREM (`palindromic_annihilation`, ALL `G ≥ 1`)**:
For EVERY `G ≥ 1`, EVERY `r₀ ∈ F`, and EVERY palindromic middle word `mid` (`mid.reverse = mid`,
length `G - 1`), the matrix `P(y) = matP_AGB (r₀ :: mid) (-r₀)` satisfies
`P_{01}(y) + P_{10}(y) = 0` IDENTICALLY! -/
theorem palindromic_annihilation (r0 : F) (mid : List F) (hpal : mid.reverse = mid) :
    matP_AGB (r0 :: mid) (-r0) 0 1 + matP_AGB (r0 :: mid) (-r0) 1 0 = 0 := by
  cases mid with
  | nil =>
    simp [matP_AGB, matMy, Matrix.mul_apply, Fin.sum_univ_two]; ring
  | cons s rest =>
    rw [matP_AGB_eq_symMid r0 (s :: rest) (List.cons_ne_nil _ _)]
    let Q := matF X * symMidMat (s :: rest) * matF X
    have hQ_sym : Qᵀ = Q := by
      unfold Q
      rw [Matrix.transpose_mul, Matrix.transpose_mul, matF_transpose, symMidMat_transpose, hpal,
          Matrix.mul_assoc]
    have hQ01 : Q 0 1 = Q 1 0 := by
      have := congrArg (fun M => M 1 0) hQ_sym
      simpa using this
    change (!![C r0, 0; 0, 1] * Q * !![C (-r0), 0; 0, 1]) 0 1 +
           (!![C r0, 0; 0, 1] * Q * !![C (-r0), 0; 0, 1]) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, map_neg, hQ01]
    ring

/-- **EXACT COMPLETENESS FOR `G = 3` (`completeness_G3`)**:
Every solution `(r₀, s₁, s₂, -r₀)` to `P_{01}(y) + P_{10}(y) = 0` with `r₀ ≠ 0` is palindromic (`s₁ = s₂`)! -/
theorem completeness_G3 {r0 s1 s2 : F} (hr0 : r0 ≠ 0)
    (hoff : matP_AGB [r0, s1, s2] (-r0) 0 1 + matP_AGB [r0, s1, s2] (-r0) 1 0 = 0) :
    s1 = s2 := by
  have hexp : (matP_AGB [r0, s1, s2] (-r0) 0 1 + matP_AGB [r0, s1, s2] (-r0) 1 0).coeff 1 =
      r0 * (s1 - s2) := by
    have hEq : matP_AGB [r0, s1, s2] (-r0) 0 1 + matP_AGB [r0, s1, s2] (-r0) 1 0 =
        C (r0 * (s1 - s2)) * X + C (r0 * (s2 - s1)) * X ^ 3 := by
      simp only [matP_AGB, List.foldl_cons, List.foldl_nil, Matrix.one_mul, matMy,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, map_neg, map_mul, map_sub]
      ring
    rw [hEq, coeff_add, coeff_C_mul, coeff_X, mul_one, coeff_C_mul, coeff_X_pow]
    simp
  rw [hoff, coeff_zero] at hexp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hexp.symm).resolve_left hr0)

/-- **EXACT COMPLETENESS FOR `G = 4` (`completeness_G4`)**:
Every solution `(r₀, s₁, s₂, s₃, -r₀)` to `P_{01}(y) + P_{10}(y) = 0` with `r₀ ≠ 0` and `1 + s₂ ≠ 0`
is palindromic (`s₁ = s₃`)! -/
theorem completeness_G4 {r0 s1 s2 s3 : F} (hr0 : r0 ≠ 0) (hs2 : 1 + s2 ≠ 0)
    (hoff : matP_AGB [r0, s1, s2, s3] (-r0) 0 1 + matP_AGB [r0, s1, s2, s3] (-r0) 1 0 = 0) :
    s1 = s3 := by
  have hexp : (matP_AGB [r0, s1, s2, s3] (-r0) 0 1 + matP_AGB [r0, s1, s2, s3] (-r0) 1 0).coeff 1 =
      r0 * (1 + s2) * (s1 - s3) := by
    have hEq : matP_AGB [r0, s1, s2, s3] (-r0) 0 1 + matP_AGB [r0, s1, s2, s3] (-r0) 1 0 =
        C (r0 * (1 + s2) * (s1 - s3)) * X + C (r0 * (1 + s2) * (s3 - s1)) * X ^ 3 := by
      simp only [matP_AGB, List.foldl_cons, List.foldl_nil, Matrix.one_mul, matMy,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, map_neg, map_mul, map_add, map_sub, map_one]
      ring
    rw [hEq, coeff_add, coeff_C_mul, coeff_X, mul_one, coeff_C_mul, coeff_X_pow]
    simp
  rw [hoff, coeff_zero] at hexp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hexp.symm).resolve_left (mul_ne_zero hr0 hs2))

end TransferDualityTheorems

end DkqOddGirth
