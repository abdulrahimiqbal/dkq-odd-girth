import DkqOddGirth.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Transfer Matrices `Q_w(x)`, Good Words, and the Continuant Converse

This module establishes the bridge between algebraic polynomial/matrix objects and
backtrackless circuits in `Λ_{2n-4, F}`:
1. Transfer matrix `T(z) = [[1, z], [1, 0]]`, `Q_w(x) = ∏ T(w_i x)`, `I_w(x) = tr Q_w(x)`,
   and `IsGood w ↔ I_w(x) = 1`.
2. Pure-polynomial homogenization identity (`prodM_conj_Qtilde`) and doubling lemmas
   (`doubled_odd_gives_circuit`, `doubled_even_gives_circuit`) proving `good_word_gives_circuit`:
   every good word `w ∈ (F^*)^n` (`n ≥ 3`) gives a backtrackless `2n`-circuit in `Λ_{2n-4, F}`.
3. **Continuant Converse (`continuant_converse_odd`, `continuant_converse_even`)**:
   If `P_β(t)` has first column `(A(t), B(t))^T` with `β ∈ (F^*)^n`, and `A(t), B(t)` satisfy
   the Sylvester/Hensel congruence (`B ∣ 1 + d_t A` for odd `n`; `B ∣ d_t A - 1` for even `n`),
   then `tr P_β(t) = γ t^n` (odd) or `tr (P_β(t) E) = γ t^n` (even), immediately yielding a
   backtrackless `2n`-circuit in `Λ_{2n-4, F}`!
-/

namespace DkqOddGirth

open Polynomial Matrix

section TransferMatrix

variable {R : Type*} [CommRing R]

/-- Transfer matrix `T(z) = [[1, z], [1, 0]]`. -/
def matT (z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, z; 1, 0]

lemma det_matT (z : R) : (matT z).det = -z := by
  simp [matT, Matrix.det_fin_two]

lemma trace_matT (z : R) : (matT z).trace = 1 := by
  simp [matT, Matrix.trace, Fin.sum_univ_two]

/-- Transfer product `Q_w(x) = T(w_1 x) ⋯ T(w_n x) ∈ M₂(R[x])`. -/
def Qword : List R → Matrix (Fin 2) (Fin 2) R[X]
  | [] => 1
  | w :: ws => matT (C w * X) * Qword ws

/-- Independence polynomial of the weighted cycle `I_w(x) = tr Q_w(x) ∈ R[x]`. -/
def Iword (w : List R) : R[X] := (Qword w).trace

/-- A word `w` is *good* if `I_w(x) = 1` in `R[x]`. -/
def IsGood (w : List R) : Prop := Iword w = 1

lemma Qword_nil : Qword ([] : List R) = 1 := rfl
lemma Qword_cons (a : R) (ws : List R) : Qword (a :: ws) = matT (C a * X) * Qword ws := rfl

lemma Qword_append (u v : List R) : Qword (u ++ v) = Qword u * Qword v := by
  induction u with
  | nil => simp [Qword]
  | cons a as ih => simp [Qword, ih, Matrix.mul_assoc]

lemma det_Qword (w : List R) :
    (Qword w).det = (-X) ^ w.length * C w.prod := by
  induction w with
  | nil => simp [Qword]
  | cons a as ih =>
    rw [Qword_cons, Matrix.det_mul, det_matT, ih, List.length_cons, List.prod_cons,
        map_mul, pow_succ']
    ring

lemma Qword_coeff_zero_of_gt (w : List R) (i j : Fin 2) (d : ℕ) (hd : w.length < d) :
    (Qword w i j).coeff d = 0 := by
  induction w generalizing i j d with
  | nil =>
    fin_cases i <;> fin_cases j <;> simp [Qword, Nat.ne_of_gt hd]
  | cons a ws ih =>
    simp only [List.length_cons] at hd
    rw [Qword_cons]
    fin_cases i
    · simp only [matT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, coeff_add]
      rw [ih 0 j d (by omega), zero_add, mul_assoc, coeff_C_mul, mul_comm X]
      cases d with
      | zero => omega
      | succ d' => rw [coeff_mul_X, ih 1 j d' (by omega), mul_zero]
    · simp only [matT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, zero_mul, add_zero]
      exact ih 0 j d (by omega)

/-- Product of odd-indexed (`0, 2, ...`) and even-indexed (`1, 3, ...`) entries of a list. -/
def prodEvenIdx : List R → R
  | [] => 1
  | [a] => a
  | a :: _ :: rest => a * prodEvenIdx rest

def prodOddIdx : List R → R
  | [] => 1
  | [_] => 1
  | _ :: b :: rest => b * prodOddIdx rest

/-- For an even-length word `w` of length `2m`, the coefficient of `X^m` in `I_w(X)` is
`prodEvenIdx w + prodOddIdx w`! -/
lemma Qword_even_top_coeffs (m : ℕ) :
    ∀ (w : List R), w.length = 2 * m →
      (Qword w 0 0).coeff m = prodEvenIdx w ∧
      (Qword w 1 1).coeff m = prodOddIdx w ∧
      (∀ d > m, (Qword w 0 0).coeff d = 0) ∧
      (∀ d > m, (Qword w 0 1).coeff d = 0) ∧
      (∀ d ≥ m, m ≥ 1 → (Qword w 1 0).coeff d = 0) ∧
      (∀ d > m, (Qword w 1 1).coeff d = 0) := by
  induction m with
  | zero =>
    intro w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨by simp [Qword, prodEvenIdx], by simp [Qword, prodOddIdx], ?_, ?_, ?_, ?_⟩
    · intro d hd; simp [Qword, Nat.ne_of_gt hd]
    · intro d _; simp [Qword]
    · intro d _ hm; omega
    · intro d hd; simp [Qword, Nat.ne_of_gt hd]
  | succ m ih =>
    intro w hw
    rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hw
    · simp at hw
    · have hlen : rest.length = 2 * m := by simp at hw; omega
      obtain ⟨h00, h11, d00, d01, d10, d11⟩ := ih rest hlen
      have hpair : matT (C a * X) * matT (C b * X) =
          !![1 + C a * X, C b * X; 1, C b * X] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matT, Matrix.mul_apply, Fin.sum_univ_two]
      have hQ : Qword (a :: b :: rest) =
          !![1 + C a * X, C b * X; 1, C b * X] * Qword rest := by
        rw [Qword_cons, Qword_cons, ← Matrix.mul_assoc, hpair]
      have hQ00 : Qword (a :: b :: rest) 0 0 =
          Qword rest 0 0 + C a * X * Qword rest 0 0 + C b * X * Qword rest 1 0 := by
        rw [hQ]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hQ01 : Qword (a :: b :: rest) 0 1 =
          Qword rest 0 1 + C a * X * Qword rest 0 1 + C b * X * Qword rest 1 1 := by
        rw [hQ]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hQ10 : Qword (a :: b :: rest) 1 0 =
          Qword rest 0 0 + C b * X * Qword rest 1 0 := by
        rw [hQ]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hQ11 : Qword (a :: b :: rest) 1 1 =
          Qword rest 0 1 + C b * X * Qword rest 1 1 := by
        rw [hQ]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10_m : (Qword rest 1 0).coeff m = 0 := by
        cases m with
        | zero =>
          have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; simp [Qword]
        | succ m' => exact d10 (m' + 1) le_rfl (by omega)
      have h10_gt : ∀ d ≥ m, (Qword rest 1 0).coeff d = 0 := by
        intro d hd
        cases m with
        | zero =>
          have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; simp [Qword]
        | succ m' => exact d10 d hd (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hQ00, prodEvenIdx, coeff_add, coeff_add, d00 (m + 1) (by omega), zero_add,
            mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h00,
            mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h10_m, mul_zero, add_zero]
      · rw [hQ11, prodOddIdx, coeff_add, d01 (m + 1) (by omega), zero_add,
            mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h11]
      · intro d hd
        rw [hQ00, coeff_add, coeff_add, d00 d (by omega), zero_add]
        cases d with
        | zero => omega
        | succ d' =>
          rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, d00 d' (by omega), mul_zero,
              zero_add, mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h10_gt d' (by omega),
              mul_zero]
      · intro d hd
        rw [hQ01, coeff_add, coeff_add, d01 d (by omega), zero_add]
        cases d with
        | zero => omega
        | succ d' =>
          rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, d01 d' (by omega), mul_zero,
              zero_add, mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, d11 d' (by omega),
              mul_zero]
      · intro d hd _
        rw [hQ10, coeff_add, d00 d (by omega), zero_add]
        cases d with
        | zero => omega
        | succ d' =>
          rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h10_gt d' (by omega), mul_zero]
      · intro d hd
        rw [hQ11, coeff_add, d01 d (by omega), zero_add]
        cases d with
        | zero => omega
        | succ d' =>
          rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, d11 d' (by omega), mul_zero]

lemma Iword_even_top_coeff {m : ℕ} {w : List R} (hw : w.length = 2 * m) :
    (Iword w).coeff m = prodEvenIdx w + prodOddIdx w := by
  obtain ⟨h00, h11, _⟩ := Qword_even_top_coeffs m w hw
  simp only [Iword, Matrix.trace, Fin.sum_univ_two, coeff_add, h00, h11]

/-- Homogenized transfer matrix `T̃(a) = [[X², a], [X², 0]] ∈ M₂(R[X])`. -/
def matTtilde (a : R) : Matrix (Fin 2) (Fin 2) R[X] :=
  !![X ^ 2, C a; X ^ 2, 0]

/-- Homogenized transfer product `Q̃_w(X) = ∏ T̃(w_i)`. -/
def Qtilde : List R → Matrix (Fin 2) (Fin 2) R[X]
  | [] => 1
  | a :: as => matTtilde a * Qtilde as

/-- Exact coefficient correspondence between `Q̃_w(X)` and `Q_w(Y)` in pure `R[X]`. -/
lemma Qtilde_coeff (w : List R) (i j : Fin 2) (m : ℕ) :
    (Qtilde w i j).coeff m =
      if m % 2 = 0 ∧ m ≤ 2 * w.length then (Qword w i j).coeff (w.length - m / 2) else 0 := by
  induction w generalizing i j m with
  | nil =>
    simp only [Qtilde, Qword, List.length_nil, mul_zero]
    fin_cases i <;> fin_cases j <;> cases m with
    | zero => simp
    | succ m' => simp
  | cons a ws ih =>
    have hT : Qtilde (a :: ws) = matTtilde a * Qtilde ws := rfl
    have hQ : Qword (a :: ws) = matT (C a * X) * Qword ws := rfl
    rw [hT, hQ]
    fin_cases i
    · simp only [matTtilde, matT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, coeff_add,
        coeff_C_mul, List.length_cons]
      have hX2 : (X ^ 2 * Qtilde ws 0 j).coeff m =
          if 2 ≤ m then (Qtilde ws 0 j).coeff (m - 2) else 0 := by
        rw [mul_comm, coeff_mul_X_pow']
      have hX1 : (C a * X * Qword ws 1 j).coeff (ws.length + 1 - m / 2) =
          a * (if 1 ≤ ws.length + 1 - m / 2 then (Qword ws 1 j).coeff (ws.length + 1 - m / 2 - 1) else 0) := by
        rw [mul_assoc, coeff_C_mul, mul_comm X]
        cases hsub : ws.length + 1 - m / 2 with
        | zero => simp
        | succ d => simp [coeff_mul_X]
      rw [hX2, ih 1 j m]
      by_cases hcond : m % 2 = 0 ∧ m ≤ 2 * (ws.length + 1)
      · rw [if_pos hcond, hX1]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [show ¬(2 ≤ (0 : ℕ)) by omega, show (0 : ℕ) % 2 = 0 by omega,
            show 0 ≤ 2 * ws.length by omega, true_and, ↓reduceIte, Nat.zero_div, Nat.sub_zero,
            show 1 ≤ ws.length + 1 by omega, show ws.length + 1 - 1 = ws.length by omega,
            zero_add, Qword_coeff_zero_of_gt ws 0 j (ws.length + 1) (by omega)]
        · have hm2 : 2 ≤ m := by omega
          rw [if_pos hm2, ih 0 j (m - 2), if_pos (by omega)]
          have hsub1 : ws.length - (m - 2) / 2 = ws.length + 1 - m / 2 := by omega
          rw [hsub1]
          by_cases hmtop : m ≤ 2 * ws.length
          · rw [if_pos ⟨hcond.1, hmtop⟩, if_pos (by omega : 1 ≤ ws.length + 1 - m / 2)]
            have hsub2 : ws.length + 1 - m / 2 - 1 = ws.length - m / 2 := by omega
            rw [hsub2]
          · rw [if_neg (by omega), if_neg (by omega)]; ring
      · rw [if_neg hcond]
        have h1 : (if 2 ≤ m then (Qtilde ws 0 j).coeff (m - 2) else 0) = 0 := by
          split_ifs with hm2
          · rw [ih 0 j (m - 2), if_neg (by omega)]
          · rfl
        rw [h1, if_neg (by omega)]; ring
    · simp only [matTtilde, matT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, zero_mul,
        add_zero, List.length_cons]
      rw [mul_comm, coeff_mul_X_pow']
      by_cases hcond : m % 2 = 0 ∧ m ≤ 2 * (ws.length + 1)
      · rw [if_pos hcond]
        by_cases hm0 : m = 0
        · subst hm0
          rw [if_neg (by omega : ¬(2 ≤ 0)), Nat.zero_div, Nat.sub_zero]
          exact (Qword_coeff_zero_of_gt ws 0 j (ws.length + 1) (by omega)).symm
        · rw [if_pos (by omega : 2 ≤ m), ih 0 j (m - 2), if_pos (by omega)]
          have hsub : ws.length - (m - 2) / 2 = ws.length + 1 - m / 2 := by omega
          rw [hsub]
      · rw [if_neg hcond]
        split_ifs with hm2
        · rw [ih 0 j (m - 2), if_neg (by omega)]
        · rfl

/-- If `w` is good (`I_w(x) = 1`), then `tr(Q̃_w(X)) = X^{2 |w|}`! -/
lemma trace_Qtilde_of_isGood {w : List R} (hgood : IsGood w) :
    (Qtilde w).trace = X ^ (2 * w.length) := by
  ext m
  rw [Matrix.trace, Fin.sum_univ_two, coeff_add, Qtilde_coeff, Qtilde_coeff, coeff_X_pow]
  have htr : (Qword w 0 0).coeff (w.length - m / 2) + (Qword w 1 1).coeff (w.length - m / 2) =
      (Iword w).coeff (w.length - m / 2) := by
    simp [Iword, Matrix.trace, Fin.sum_univ_two]
  by_cases hcond : m % 2 = 0 ∧ m ≤ 2 * w.length
  · rw [if_pos hcond, if_pos hcond, htr, hgood, coeff_one]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  · rw [if_neg hcond, if_neg hcond, add_zero, if_neg (by omega)]

/-- Scaling invariance of goodness: `I_{λ w}(x) = I_w(λ x)`. -/
lemma Qword_scale (lam : R) (w : List R) :
    Qword (w.map (lam * ·)) = (Qword w).map (Polynomial.comp · (C lam * X)) := by
  induction w with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qword]
  | cons a as ih =>
    have hmul_comp : ∀ (M N : Matrix (Fin 2) (Fin 2) R[X]),
        (M * N).map (Polynomial.comp · (C lam * X)) =
          M.map (Polynomial.comp · (C lam * X)) * N.map (Polynomial.comp · (C lam * X)) := by
      intro M N; ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp, Polynomial.mul_comp]
    rw [List.map_cons, Qword_cons, Qword_cons, ih, hmul_comp]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matT, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, map_mul, mul_assoc]

lemma isGood_scale {lam : R} {w : List R} (h : IsGood w) : IsGood (w.map (lam * ·)) := by
  unfold IsGood Iword at h ⊢
  rw [Qword_scale, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.map_apply]
  rw [← Polynomial.add_comp]
  have : Qword w 0 0 + Qword w 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using h
  rw [this, Polynomial.one_comp]

end TransferMatrix

section GoodWordToCircuit

variable {F : Type*} [Field F]

/-- Diagonal matrix `S(a) = diag(a X, 1) ∈ M₂(F[X])`. -/
def matS (a : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![C a * X, 0; 0, 1]

/-- Sign matrix `E = diag(1, -1) ∈ M₂(F[X])`. -/
def matE : Matrix (Fin 2) (Fin 2) F[X] :=
  !![1, 0; 0, -1]

/-- One-step polynomial conjugation identity:
`X * M(a X) * diag(b X, 1) = b * diag(a X, 1) * T̃((ab)⁻¹)`. -/
lemma step_conj_Ttilde {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    X • (matM a * matS b) = C b • (matS a * matTtilde (a * b)⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [matM, matS, matTtilde, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp only [matM, matS, matTtilde, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hinv : b * (a * (a * b)⁻¹) = 1 := by field_simp [ha, hb]
    calc X * 1 = C (b * (a * (a * b)⁻¹)) * X := by rw [hinv, map_one, one_mul]
      _ = C b * (C a * X * C (a * b)⁻¹) := by simp only [map_mul]; ring
  · simp [matM, matS, matTtilde, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [matM, matS, matTtilde, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic/twisted adjacent inverse-product weights attached to `α`. -/
def pairWeights (b : F) : List F → List F
  | [] => []
  | [a] => [(a * b)⁻¹]
  | a₁ :: a₂ :: rest => (a₁ * a₂)⁻¹ :: pairWeights b (a₂ :: rest)

lemma pairWeights_length (b : F) (α : List F) : (pairWeights b α).length = α.length := by
  induction α with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons a₂ rs => simp [pairWeights, ih]

lemma prodM_conj_Qtilde (b : F) (hb : b ≠ 0) :
    ∀ (a₁ : F) (rest : List F), a₁ ≠ 0 → (∀ c ∈ rest, c ≠ 0) →
      X ^ (rest.length + 1) • (prodM (a₁ :: rest) * matS b) =
        C (rest.prod * b) • (matS a₁ * Qtilde (pairWeights b (a₁ :: rest))) := by
  intro a₁ rest
  induction rest generalizing a₁ with
  | nil =>
    intro ha₁ _
    simp only [List.length_nil, zero_add, pow_one, prodM_cons, prodM_nil, mul_one,
      List.prod_nil, one_mul, pairWeights, Qtilde, mul_one]
    exact step_conj_Ttilde ha₁ hb
  | cons a₂ rs ih =>
    intro ha₁ hne
    have ha₂ : a₂ ≠ 0 := hne a₂ (List.mem_cons_self _ _)
    have hrs : ∀ c ∈ rs, c ≠ 0 := fun c hc => hne c (List.mem_cons_of_mem _ hc)
    have hstep := step_conj_Ttilde ha₁ ha₂
    have hrec := ih a₂ ha₂ hrs
    simp only [List.length_cons, List.prod_cons, pairWeights, Qtilde]
    calc X ^ (rs.length + 1 + 1) • (prodM (a₁ :: a₂ :: rs) * matS b)
        = X • (matM a₁ * (X ^ (rs.length + 1) • (prodM (a₂ :: rs) * matS b))) := by
          rw [prodM_cons, Matrix.mul_assoc, Matrix.mul_smul, smul_smul, pow_succ']
      _ = X • (matM a₁ * (C (rs.prod * b) • (matS a₂ * Qtilde (pairWeights b (a₂ :: rs))))) := by
          rw [hrec]
      _ = C (rs.prod * b) • ((X • (matM a₁ * matS a₂)) * Qtilde (pairWeights b (a₂ :: rs))) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_mul, smul_comm]
      _ = C (rs.prod * b) • ((C a₂ • (matS a₁ * matTtilde (a₁ * a₂)⁻¹)) * Qtilde (pairWeights b (a₂ :: rs))) := by
          rw [hstep]
      _ = C (a₂ * rs.prod * b) • (matS a₁ * (matTtilde (a₁ * a₂)⁻¹ * Qtilde (pairWeights b (a₂ :: rs)))) := by
          rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ← map_mul]
          congr 2; ring

lemma trace_prodM_of_good {a₁ : F} {rest : List F} (ha₁ : a₁ ≠ 0) (hrest : ∀ c ∈ rest, c ≠ 0)
    (hgood : IsGood (pairWeights a₁ (a₁ :: rest))) :
    (prodM (a₁ :: rest)).trace = C (a₁ * rest.prod) * X ^ (rest.length + 1) := by
  have hconj := prodM_conj_Qtilde a₁ ha₁ a₁ rest ha₁ hrest
  have h00 := congrArg (fun M => M 0 0) hconj
  have h11 := congrArg (fun M => M 1 1) hconj
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, matS,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h00 h11
  have htr_Q := trace_Qtilde_of_isGood hgood
  rw [pairWeights_length, List.length_cons, Matrix.trace, Fin.sum_univ_two] at htr_Q
  have haX_ne : C a₁ * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha₁) X_ne_zero
  have h00' : X ^ (rest.length + 1) * prodM (a₁ :: rest) 0 0 =
      C (rest.prod * a₁) * Qtilde (pairWeights a₁ (a₁ :: rest)) 0 0 := by
    apply mul_left_cancel₀ haX_ne
    linear_combination h00
  have hsum : X ^ (rest.length + 1) * (prodM (a₁ :: rest)).trace =
      C (a₁ * rest.prod) * X ^ (2 * (rest.length + 1)) := by
    rw [Matrix.trace, Fin.sum_univ_two, mul_add, h00', h11, ← mul_add, htr_Q]
    congr 1; ring
  have hXn_ne : (X : F[X]) ^ (rest.length + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  apply mul_left_cancel₀ hXn_ne
  rw [hsum]
  calc C (a₁ * rest.prod) * X ^ (2 * (rest.length + 1))
      = C (a₁ * rest.prod) * (X ^ (rest.length + 1) * X ^ (rest.length + 1)) := by
        rw [← pow_add, two_mul]
    _ = X ^ (rest.length + 1) * (C (a₁ * rest.prod) * X ^ (rest.length + 1)) := by ring

lemma trace_prodM_mul_E_of_good {a₁ : F} {rest : List F} (ha₁ : a₁ ≠ 0) (hrest : ∀ c ∈ rest, c ≠ 0)
    (hgood : IsGood (pairWeights (-a₁) (a₁ :: rest))) :
    (prodM (a₁ :: rest) * matE).trace = C (a₁ * rest.prod) * X ^ (rest.length + 1) := by
  have hna₁ : -a₁ ≠ 0 := neg_ne_zero.mpr ha₁
  have hconj := prodM_conj_Qtilde (-a₁) hna₁ a₁ rest ha₁ hrest
  have h00 := congrArg (fun M => M 0 0) hconj
  have h11 := congrArg (fun M => M 1 1) hconj
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, matS,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, map_neg] at h00 h11
  have htr_Q := trace_Qtilde_of_isGood hgood
  rw [pairWeights_length, List.length_cons, Matrix.trace, Fin.sum_univ_two] at htr_Q
  have haX_ne : C a₁ * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha₁) X_ne_zero
  have hm : C (rest.prod * -a₁) = -C (rest.prod * a₁) := by rw [mul_neg, map_neg]
  rw [hm] at h00 h11
  have h00' : X ^ (rest.length + 1) * prodM (a₁ :: rest) 0 0 =
      C (rest.prod * a₁) * Qtilde (pairWeights (-a₁) (a₁ :: rest)) 0 0 := by
    apply mul_left_cancel₀ haX_ne
    linear_combination -h00
  have h11' : X ^ (rest.length + 1) * (-prodM (a₁ :: rest) 1 1) =
      C (rest.prod * a₁) * Qtilde (pairWeights (-a₁) (a₁ :: rest)) 1 1 := by
    linear_combination -h11
  have htrE : (prodM (a₁ :: rest) * matE).trace =
      prodM (a₁ :: rest) 0 0 + (-prodM (a₁ :: rest) 1 1) := by
    simp [Matrix.trace, Fin.sum_univ_two, matE, Matrix.mul_apply]
  have hsum : X ^ (rest.length + 1) * (prodM (a₁ :: rest) * matE).trace =
      C (a₁ * rest.prod) * X ^ (2 * (rest.length + 1)) := by
    rw [htrE, mul_add, h00', h11', ← mul_add, htr_Q]
    congr 1; ring
  have hXn_ne : (X : F[X]) ^ (rest.length + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  apply mul_left_cancel₀ hXn_ne
  rw [hsum]
  calc C (a₁ * rest.prod) * X ^ (2 * (rest.length + 1))
      = C (a₁ * rest.prod) * (X ^ (rest.length + 1) * X ^ (rest.length + 1)) := by
        rw [← pow_add, two_mul]
    _ = X ^ (rest.length + 1) * (C (a₁ * rest.prod) * X ^ (rest.length + 1)) := by ring

/-- 2×2 Cayley–Hamilton identity: `M² = (tr M) • M - (det M) • I`. -/
lemma cayley_hamilton_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Negating an even-length word conjugates `P_α` by `E`: `P_{-α} = E * P_α * E`. -/
lemma prodM_neg_even (α : List F) (heven : Even α.length) :
    prodM (α.map (-·)) = matE * prodM α * matE := by
  rcases heven with ⟨m, hm⟩
  induction m generalizing α with
  | zero =>
    have hnil : α = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    ext i j; fin_cases i <;> fin_cases j <;> simp [prodM, matE, Matrix.mul_apply, Fin.sum_univ_two]
  | succ m ih =>
    rcases α with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hm
    · simp at hm
    · have hrest : rest.length = m + m := by simp at hm; omega
      have hstep : matM (-a) * matM (-b) = matE * (matM a * matM b) * matE := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matM, matE, Matrix.mul_apply, Fin.sum_univ_two, map_neg] <;> ring
      have hE2 : matE * matE = (1 : Matrix (Fin 2) (Fin 2) F[X]) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matE, Matrix.mul_apply, Fin.sum_univ_two]
      calc prodM ((a :: b :: rest).map (-·))
          = (matM (-a) * matM (-b)) * prodM (rest.map (-·)) := by
            simp [prodM_cons, Matrix.mul_assoc]
        _ = (matE * (matM a * matM b) * matE) * (matE * prodM rest * matE) := by
            rw [hstep, ih rest hrest]
        _ = matE * (matM a * matM b) * (matE * matE) * prodM rest * matE := by
            simp only [Matrix.mul_assoc]
        _ = matE * prodM (a :: b :: rest) * matE := by
            rw [hE2, mul_one]; simp only [prodM_cons, Matrix.mul_assoc]

/-- Doubling an odd-length word `α` with `tr P_α = c X^n` gives `P_{(α, α)} ≡ I (mod X^n)`. -/
lemma doubled_odd_gives_circuit {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (α : List F) (hlen : α.length = n) (hne : ∀ c ∈ α, c ≠ 0)
    (γ : F) (htr : (prodM α).trace = C γ * X ^ n) :
    Nonempty (BacktracklessCircuit F (2 * n - 4) n) := by
  have hdet : (prodM α).det = -1 := by
    rw [det_prodM, hlen]; exact Odd.neg_one_pow hodd
  have hsq : prodM (α ++ α) = (C γ * X ^ n) • prodM α + 1 := by
    rw [prodM_append, cayley_hamilton_two, htr, hdet]
    simp [sub_eq_add_neg]
  apply circuit_of_P_congr_one hn (α ++ α) (by simp [hlen]; omega)
    (by intro c hc; rcases List.mem_append.mp hc with h | h <;> exact hne c h)
  · intro j hj0 hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      coeff_add, coeff_one, if_neg (by omega : j ≠ 0), add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]
  · intro j hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      show (0 : Fin 2) ≠ 1 by decide, Matrix.one_apply_ne, add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]
  · intro j hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      show (1 : Fin 2) ≠ 0 by decide, Matrix.one_apply_ne, add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]
  · intro j hj0 hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      coeff_add, coeff_one, if_neg (by omega : j ≠ 0), add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]

/-- Twisted doubling of an even-length word `α` with `tr(P_α E) = c X^n` gives `P_{(α, -α)} ≡ I (mod X^n)`. -/
lemma doubled_even_gives_circuit {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (α : List F) (hlen : α.length = n) (hne : ∀ c ∈ α, c ≠ 0)
    (γ : F) (htr : (prodM α * matE).trace = C γ * X ^ n) :
    Nonempty (BacktracklessCircuit F (2 * n - 4) n) := by
  have hdetE : (matE : Matrix (Fin 2) (Fin 2) F[X]).det = -1 := by
    simp [matE, Matrix.det_fin_two]
  have hdet : (prodM α * matE).det = -1 := by
    rw [Matrix.det_mul, det_prodM, hlen, Even.neg_one_pow heven, hdetE, one_mul]
  have hsq : prodM (α ++ α.map (-·)) = (C γ * X ^ n) • (prodM α * matE) + 1 := by
    rw [prodM_append, prodM_neg_even α (by rw [hlen]; exact heven)]
    have hE : prodM α * (matE * prodM α * matE) = (prodM α * matE) * (prodM α * matE) := by
      simp only [Matrix.mul_assoc]
    rw [hE, cayley_hamilton_two, htr, hdet]
    simp [sub_eq_add_neg]
  apply circuit_of_P_congr_one hn (α ++ α.map (-·)) (by simp [hlen]; omega)
    (by
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact hne c h
      · rcases List.mem_map.mp h with ⟨d, hd, rfl⟩
        exact neg_ne_zero.mpr (hne d hd))
  · intro j hj0 hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      coeff_add, coeff_one, if_neg (by omega : j ≠ 0), add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]
  · intro j hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      show (0 : Fin 2) ≠ 1 by decide, Matrix.one_apply_ne, add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]
  · intro j hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      show (1 : Fin 2) ≠ 0 by decide, Matrix.one_apply_ne, add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]
  · intro j hj0 hjn
    rw [hsq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      coeff_add, coeff_one, if_neg (by omega : j ≠ 0), add_zero]
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ n), coeff_mul_X_pow', if_neg (by omega), mul_zero]

/-- Build `α = [s, (u_1 s)⁻¹, ...]` of length `u.length + 1` whose adjacent inverse products
match `u`. -/
def buildAlphaChain (s : F) : List F → List F
  | [] => [s]
  | w :: ws => s :: buildAlphaChain (w * s)⁻¹ ws

lemma buildAlphaChain_length (s : F) (ws : List F) :
    (buildAlphaChain s ws).length = ws.length + 1 := by
  induction ws generalizing s with
  | nil => rfl
  | cons w rs ih => simp [buildAlphaChain, ih]

lemma buildAlphaChain_ne_zero (s : F) (hs : s ≠ 0) (ws : List F) (hws : ∀ c ∈ ws, c ≠ 0) :
    ∀ c ∈ buildAlphaChain s ws, c ≠ 0 := by
  induction ws generalizing s with
  | nil => intro c hc; simp [buildAlphaChain] at hc; subst hc; exact hs
  | cons w rs ih =>
    intro c hc
    simp only [buildAlphaChain, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact hs
    · exact ih (w * s)⁻¹ (inv_ne_zero (mul_ne_zero (hws w (List.mem_cons_self _ _)) hs))
        (fun x hx => hws x (List.mem_cons_of_mem _ hx)) c hmem

lemma pairWeights_buildAlphaChain (b : F) :
    ∀ (ws : List F) (s : F), s ≠ 0 → (∀ c ∈ ws, c ≠ 0) →
      ∃ last : F,
        pairWeights b (buildAlphaChain s ws) = ws ++ [(last * b)⁻¹] ∧
        (ws.length % 2 = 0 → last = s * prodEvenIdx ws * (prodOddIdx ws)⁻¹) ∧
        (ws.length % 2 = 1 → last = s⁻¹ * (prodEvenIdx ws)⁻¹ * prodOddIdx ws) := by
  intro ws
  induction ws with
  | nil =>
    intro s _ _
    refine ⟨s, by simp [buildAlphaChain, pairWeights], ?_, ?_⟩
    · intro _; simp [prodEvenIdx, prodOddIdx]
    · intro h; simp at h
  | cons w rs ih =>
    intro s hs hne
    have hw : w ≠ 0 := hne w (List.mem_cons_self _ _)
    have hrs : ∀ c ∈ rs, c ≠ 0 := fun c hc => hne c (List.mem_cons_of_mem _ hc)
    have hs' : (w * s)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hw hs)
    obtain ⟨last, hpw, hev, hodd⟩ := ih (w * s)⁻¹ hs' hrs
    have hhead : ∃ a rest', buildAlphaChain (w * s)⁻¹ rs = a :: rest' ∧ a = (w * s)⁻¹ := by
      cases rs with
      | nil => exact ⟨(w * s)⁻¹, [], rfl, rfl⟩
      | cons w₂ rs₂ => exact ⟨(w * s)⁻¹, buildAlphaChain (w₂ * (w * s)⁻¹)⁻¹ rs₂, rfl, rfl⟩
    rcases hhead with ⟨a, rest', hEq, rfl⟩
    have hpw_cons : pairWeights b (buildAlphaChain s (w :: rs)) =
        w :: pairWeights b (buildAlphaChain (w * s)⁻¹ rs) := by
      simp only [buildAlphaChain]
      rw [hEq, pairWeights]
      congr 1
      field_simp [hs, hw]
    refine ⟨last, by rw [hpw_cons, hpw]; rfl, ?_, ?_⟩
    · intro hpar
      have hrs_odd : rs.length % 2 = 1 := by simp at hpar; omega
      have hlast := hodd hrs_odd
      rw [hlast]
      have hpe : prodEvenIdx (w :: rs) = w * prodOddIdx rs := by
        cases rs with
        | nil => simp at hrs_odd
        | cons w₂ rs₂ => simp [prodEvenIdx, prodOddIdx]
      have hpo : prodOddIdx (w :: rs) = prodEvenIdx rs := by
        cases rs with
        | nil => simp at hrs_odd
        | cons w₂ rs₂ => simp [prodEvenIdx, prodOddIdx]
      rw [hpe, hpo]
      have hpe_ne : prodEvenIdx rs ≠ 0 := by
        clear hpw hev hodd hEq hpw_cons hlast hpe hpo hpar
        induction rs with
        | nil => simp [prodEvenIdx]
        | cons x xs ihx =>
          cases xs with
          | nil => simpa [prodEvenIdx] using hrs x (List.mem_cons_self _ _)
          | cons y ys =>
            exact mul_ne_zero (hrs x (List.mem_cons_self _ _))
              (ihx (fun z hz => hrs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))))
      field_simp [hs, hw, hpe_ne]
    · intro hpar
      have hrs_ev : rs.length % 2 = 0 := by simp at hpar; omega
      have hlast := hev hrs_ev
      rw [hlast]
      cases rs with
      | nil => simp [prodEvenIdx, prodOddIdx]; field_simp [hs, hw]
      | cons w₂ rs₂ =>
        simp only [prodEvenIdx, prodOddIdx]
        have hpo_ne : prodOddIdx (w₂ :: rs₂) ≠ 0 := by
          clear hpw hev hodd hEq hpw_cons hlast hpar
          generalize hL : (w₂ :: rs₂) = L at hrs ⊢
          induction L with
          | nil => simp [prodOddIdx]
          | cons x xs ihx =>
            cases xs with
            | nil => simp [prodOddIdx]
            | cons y ys =>
              exact mul_ne_zero (hrs y (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
                (ihx (fun z hz => hrs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))))
        have hpe_ne : prodEvenIdx (w₂ :: rs₂) ≠ 0 := by
          clear hpw hev hodd hEq hpw_cons hlast hpar hpo_ne
          generalize hL : (w₂ :: rs₂) = L at hrs ⊢
          induction L with
          | nil => simp [prodEvenIdx]
          | cons x xs ihx =>
            cases xs with
            | nil => simpa [prodEvenIdx] using hrs x (List.mem_cons_self _ _)
            | cons y ys =>
              exact mul_ne_zero (hrs x (List.mem_cons_self _ _))
                (ihx (fun z hz => hrs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))))
        have : prodEvenIdx (w₂ :: rs₂) = w₂ * prodEvenIdx rs₂ := by
          cases rs₂ <;> simp [prodEvenIdx]
        have h1 : prodEvenIdx (w :: w₂ :: rs₂) = w * prodEvenIdx rs₂ := rfl
        have h2 : prodOddIdx (w :: w₂ :: rs₂) = w₂ * prodOddIdx rs₂ := rfl
        -- Direct identity using `prodEvenIdx (w₂ :: rs₂)` and `prodOddIdx (w₂ :: rs₂)`:
        -- wait: `prodEvenIdx (w :: rs) = w * prodOddIdx rs` and `prodOddIdx (w :: rs) = prodEvenIdx rs`!
        have hp1 : prodEvenIdx (w :: w₂ :: rs₂) = w * prodOddIdx (w₂ :: rs₂) := by
          clear * -
          induction rs₂ generalizing w w₂ with
          | nil => simp [prodEvenIdx, prodOddIdx]
          | cons w₃ rs₃ ih3 =>
            cases rs₃ with
            | nil => simp [prodEvenIdx, prodOddIdx]
            | cons w₄ rs₄ => simp [prodEvenIdx, prodOddIdx, ih3]
        have hp2 : prodOddIdx (w :: w₂ :: rs₂) = prodEvenIdx (w₂ :: rs₂) := by
          clear * -
          induction rs₂ generalizing w w₂ with
          | nil => simp [prodEvenIdx, prodOddIdx]
          | cons w₃ rs₃ ih3 =>
            cases rs₃ with
            | nil => simp [prodEvenIdx, prodOddIdx]
            | cons w₄ rs₄ => simp [prodEvenIdx, prodOddIdx, ih3]
        rw [← prodEvenIdx, ← prodOddIdx] at *
        have : (w * s)⁻¹ * prodEvenIdx (w₂ :: rs₂) * (prodOddIdx (w₂ :: rs₂))⁻¹ =
            s⁻¹ * (w * prodOddIdx (w₂ :: rs₂))⁻¹ * prodEvenIdx (w₂ :: rs₂) := by
          field_simp [hs, hw, hpo_ne, hpe_ne]
        simpa [hp1, hp2] using this

/-- Helper: nonzero product of `prodEvenIdx` and `prodOddIdx` for nonzero words. -/
lemma prodEvenIdx_ne_zero {w : List F} (hw : ∀ c ∈ w, c ≠ 0) : prodEvenIdx w ≠ 0 := by
  induction w with
  | nil => simp [prodEvenIdx]
  | cons a rest ih =>
    cases rest with
    | nil => simpa [prodEvenIdx] using hw a (List.mem_cons_self _ _)
    | cons b rs =>
      exact mul_ne_zero (hw a (List.mem_cons_self _ _))
        (ih (fun x hx => hw x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))

lemma prodOddIdx_ne_zero {w : List F} (hw : ∀ c ∈ w, c ≠ 0) : prodOddIdx w ≠ 0 := by
  induction w with
  | nil => simp [prodOddIdx]
  | cons a rest ih =>
    cases rest with
    | nil => simp [prodOddIdx]
    | cons b rs =>
      exact mul_ne_zero (hw b (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
        (ih (fun x hx => hw x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))

/-- **Good Word Reduction Theorem (`good_word_gives_circuit`)**:
Every good word `w ∈ (F^*)^n` (`n ≥ 3`) yields a backtrackless circuit of length `2n` in
`Λ_{2n - 4, F}`! -/
theorem good_word_gives_circuit {n : ℕ} (hn : 3 ≤ n) (w : List F)
    (hlen : w.length = n) (hne : ∀ c ∈ w, c ≠ 0) (hgood : IsGood w) :
    Nonempty (BacktracklessCircuit F (2 * n - 4) n) := by
  have hw_ne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  let init := w.dropLast
  let wn := w.getLast hw_ne
  have hw_eq : w = init ++ [wn] := (List.dropLast_append_getLast hw_ne).symm
  have hinit_len : init.length = n - 1 := by simp [init, hlen]
  have hinit_ne : ∀ c ∈ init, c ≠ 0 := fun c hc => hne c (List.mem_of_mem_dropLast hc)
  have hwn_ne : wn ≠ 0 := hne wn (List.getLast_mem hw_ne)
  by_cases hpar : n % 2 = 1
  · -- Odd `n`: scale `w` by `λ = prodOddIdx w / prodEvenIdx w`
    let lam : F := prodOddIdx w * (prodEvenIdx w)⁻¹
    have hlam_ne : lam ≠ 0 := mul_ne_zero (prodOddIdx_ne_zero hne) (inv_ne_zero (prodEvenIdx_ne_zero hne))
    let w' := w.map (lam * ·)
    have hgood' : IsGood w' := isGood_scale hgood
    let init' := init.map (lam * ·)
    have hinit'_ne : ∀ c ∈ init', c ≠ 0 := by
      intro c hc; rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact mul_ne_zero hlam_ne (hinit_ne x hx)
    obtain ⟨last, hpw, hev, _⟩ := pairWeights_buildAlphaChain (1 : F) init' 1 one_ne_zero hinit'_ne
    have hlast := hev (by simp [init', hinit_len]; omega)
    -- Compute `prodEvenIdx init'` and `prodOddIdx init'` vs `prodEvenIdx w` and `prodOddIdx w`:
    have hpe_init : ∀ (u : List F), u.length % 2 = 0 →
        prodEvenIdx (u ++ [wn]) = prodEvenIdx u * wn ∧ prodOddIdx (u ++ [wn]) = prodOddIdx u := by
      intro u hu
      induction u with
      | nil => simp [prodEvenIdx, prodOddIdx]
      | cons a rest ih =>
        cases rest with
        | nil => simp at hu
        | cons b rs =>
          have ⟨h1, h2⟩ := ih (by simp at hu; omega)
          simp only [List.cons_append, prodEvenIdx, prodOddIdx, h1, h2]
          exact ⟨by ring, rfl⟩
    have hscale_even : ∀ (u : List F), u.length % 2 = 0 →
        prodEvenIdx (u.map (lam * ·)) = lam ^ (u.length / 2) * prodEvenIdx u ∧
        prodOddIdx (u.map (lam * ·)) = lam ^ (u.length / 2) * prodOddIdx u := by
      intro u hu
      induction u with
      | nil => simp [prodEvenIdx, prodOddIdx]
      | cons a rest ih =>
        cases rest with
        | nil => simp at hu
        | cons b rs =>
          have ⟨h1, h2⟩ := ih (by simp at hu; omega)
          simp only [List.map_cons, prodEvenIdx, prodOddIdx, List.length_cons, h1, h2]
          have hdiv : (rs.length + 1 + 1) / 2 = rs.length / 2 + 1 := by omega
          rw [hdiv, pow_succ]
          exact ⟨by ring, by ring⟩
    obtain ⟨hw_pe, hw_po⟩ := hpe_init init (by omega)
    rw [← hw_eq] at hw_pe hw_po
    obtain ⟨hs_pe, hs_po⟩ := hscale_even init (by omega)
    have hlast_inv : (last * 1)⁻¹ = lam * wn := by
      rw [mul_one, hlast, one_mul, hs_pe, hs_po]
      have hpe_ne : prodEvenIdx init ≠ 0 := prodEvenIdx_ne_zero hinit_ne
      have hpo_ne : prodOddIdx init ≠ 0 := prodOddIdx_ne_zero hinit_ne
      have hpow_ne : lam ^ (init.length / 2) ≠ 0 := pow_ne_zero _ hlam_ne
      have hlam_eq : lam = prodOddIdx init * (prodEvenIdx init * wn)⁻¹ := by
        simp only [lam, hw_pe, hw_po]
      rw [hlam_eq]
      field_simp [hpe_ne, hpo_ne, hwn_ne, hpow_ne]
    have hpw_eq : pairWeights (1 : F) (buildAlphaChain 1 init') = w' := by
      rw [hpw, hlast_inv, show w' = init' ++ [lam * wn] by
        simp only [w', init', hw_eq, List.map_append, List.map_cons, List.map_nil]]
    have hα_cons : ∃ rest', buildAlphaChain (1 : F) init' = 1 :: rest' := by
      cases init' <;> exact ⟨_, rfl⟩
    rcases hα_cons with ⟨rest', hα_eq⟩
    have hα_ne := buildAlphaChain_ne_zero (1 : F) one_ne_zero init' hinit'_ne
    have hrest'_ne : ∀ c ∈ rest', c ≠ 0 := fun c hc => hα_ne c (by rw [hα_eq]; exact List.mem_cons_of_mem _ hc)
    have hα_len : (1 :: rest').length = n := by
      rw [← hα_eq, buildAlphaChain_length]; simp [init', hinit_len]; omega
    have htr := trace_prodM_of_good one_ne_zero hrest'_ne (by rw [← hα_eq, hpw_eq]; exact hgood')
    have htr' : (prodM (1 :: rest')).trace = C (1 * rest'.prod) * X ^ n := by
      rw [htr]; congr 2; simp at hα_len; omega
    exact doubled_odd_gives_circuit hn ⟨n / 2, by omega⟩ (1 :: rest') hα_len
      (by rw [← hα_eq]; exact hα_ne) (1 * rest'.prod) htr'
  · -- Even `n = 2m`: no scaling needed, `prodEvenIdx w + prodOddIdx w = 0` from `[X^m] I_w = 0`!
    have hm_ge : 2 ≤ n / 2 := by omega
    have htop := Iword_even_top_coeff (m := n / 2) (by omega : w.length = 2 * (n / 2))
    rw [hgood, coeff_one, if_neg (by omega : n / 2 ≠ 0)] at htop
    have hsum0 : prodEvenIdx w + prodOddIdx w = 0 := htop.symm
    obtain ⟨last, hpw, _, hodd⟩ := pairWeights_buildAlphaChain (-1 : F) init 1 one_ne_zero hinit_ne
    have hlast := hodd (by omega)
    have hpe_init : ∀ (u : List F), u.length % 2 = 1 →
        prodEvenIdx (u ++ [wn]) = prodEvenIdx u ∧ prodOddIdx (u ++ [wn]) = prodOddIdx u * wn := by
      intro u hu
      induction u with
      | nil => simp at hu
      | cons a rest ih =>
        cases rest with
        | nil => simp [prodEvenIdx, prodOddIdx]
        | cons b rs =>
          have ⟨h1, h2⟩ := ih (by simp at hu; omega)
          simp only [List.cons_append, prodEvenIdx, prodOddIdx, h1, h2]
          exact ⟨rfl, by ring⟩
    obtain ⟨hw_pe, hw_po⟩ := hpe_init init (by omega)
    rw [← hw_eq] at hw_pe hw_po
    have hlast_inv : (last * (-1 : F))⁻¹ = wn := by
      rw [hlast, inv_one, one_mul]
      have hpe_ne : prodEvenIdx init ≠ 0 := prodEvenIdx_ne_zero hinit_ne
      have hpo_ne : prodOddIdx init ≠ 0 := prodOddIdx_ne_zero hinit_ne
      rw [hw_pe, hw_po] at hsum0
      have hwn_eq : prodOddIdx init * wn = -prodEvenIdx init := eq_neg_of_add_eq_zero_right hsum0
      field_simp [hpe_ne, hpo_ne]
      linear_combination -hwn_eq
    have hpw_eq : pairWeights (-1 : F) (buildAlphaChain 1 init) = w := by
      rw [hpw, hlast_inv, ← hw_eq]
    have hα_cons : ∃ rest', buildAlphaChain (1 : F) init = 1 :: rest' := by
      cases init <;> exact ⟨_, rfl⟩
    rcases hα_cons with ⟨rest', hα_eq⟩
    have hα_ne := buildAlphaChain_ne_zero (1 : F) one_ne_zero init hinit_ne
    have hrest'_ne : ∀ c ∈ rest', c ≠ 0 := fun c hc => hα_ne c (by rw [hα_eq]; exact List.mem_cons_of_mem _ hc)
    have hα_len : (1 :: rest').length = n := by
      rw [← hα_eq, buildAlphaChain_length]; simp [hinit_len]; omega
    have htr := trace_prodM_mul_E_of_good one_ne_zero hrest'_ne (by rw [← hα_eq, hpw_eq]; exact hgood)
    have htr' : (prodM (1 :: rest') * matE).trace = C (1 * rest'.prod) * X ^ n := by
      rw [htr]; congr 2; simp at hα_len; omega
    exact doubled_even_gives_circuit hn ⟨n / 2, by omega⟩ (1 :: rest') hα_len
      (by rw [← hα_eq]; exact hα_ne) (1 * rest'.prod) htr'

/-! ### The Continuant Converse (Both Odd and Even `n`) -/

/-- **Continuant Converse (Odd `n = 2m + 1`)**:
Suppose `β ∈ (F^*)^{2m+1}` has `A = (P_β)_{0,0}`, `B = (P_β)_{1,0}` with `deg B = 2m`,
and `d_t ∈ F[X]` has `deg d_t < 2m`, `A = γ X^{2m+1} - d_t`, and `B ∣ (1 + d_t * A)`.
Then `(P_β)_{1,1} = d_t`, so `tr P_β = γ X^{2m+1}`, yielding a backtrackless `(4m+2)`-circuit
in `Λ_{4m - 2, F}`! -/
theorem continuant_converse_odd {m : ℕ} (hm : 1 ≤ m) (β : List F)
    (hlen : β.length = 2 * m + 1) (hne : ∀ c ∈ β, c ≠ 0)
    (γ : F) (d_t : F[X])
    (hdegB : (prodM β 1 0).natDegree = 2 * m) (hBne : prodM β 1 0 ≠ 0)
    (hdegd : ∀ j ≥ 2 * m, d_t.coeff j = 0)
    (hA : prodM β 0 0 = C γ * X ^ (2 * m + 1) - d_t)
    (hdvd : prodM β 1 0 ∣ 1 + d_t * prodM β 0 0) :
    Nonempty (BacktracklessCircuit F (2 * (2 * m + 1) - 4) (2 * m + 1)) := by
  let A := prodM β 0 0
  let B := prodM β 1 0
  let C_p := prodM β 0 1
  let D := prodM β 1 1
  have hdet : A * D - C_p * B = -1 := by
    have hd := det_prodM β
    rw [Matrix.det_fin_two, hlen, Odd.neg_one_pow ⟨m, rfl⟩] at hd
    exact hd
  -- `B ∣ A * (D - d_t)` and `A * D - C_p * B = -1`, hence `B ∣ (D - d_t)`!
  have hB_dvd_Adiff : B ∣ A * (D - d_t) := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨C_p - q, ?_⟩
    linear_combination hdet + hq
  have hB_dvd_diff : B ∣ (D - d_t) := by
    rcases hB_dvd_Adiff with ⟨r, hr⟩
    refine ⟨-D * r - C_p * (D - d_t), ?_⟩
    linear_combination -(D - d_t) * hdet - D * hr
  -- Show `D - d_t = 0` because every coeff of degree `≥ 2m` vanishes while `deg B = 2m`!
  have hlead := prodM_leading_and_deg β hne
  have hβ_ne : β ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hD_deg : ∀ j ≥ 2 * m, D.coeff j = 0 := by
    intro j hj
    exact hlead.2.2.2.2 hβ_ne j (by omega)
  have hdiff_zero : D - d_t = 0 := by
    by_contra hnz
    rcases hB_dvd_diff with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hnz hq
    have hdeg_ge : 2 * m ≤ (D - d_t).natDegree := by
      rw [hq, natDegree_mul hBne hq_ne, hdegB]; omega
    have hlc_ne : (D - d_t).coeff (D - d_t).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr hnz
    have hlc_zero : (D - d_t).coeff (D - d_t).natDegree = 0 := by
      rw [coeff_sub, hD_deg _ hdeg_ge, hdegd _ hdeg_ge, sub_zero]
    exact hlc_ne hlc_zero
  have hD_eq : D = d_t := sub_eq_zero.mp hdiff_zero
  have htr : (prodM β).trace = C γ * X ^ (2 * m + 1) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    change A + D = C γ * X ^ (2 * m + 1)
    rw [hA, hD_eq]; ring
  exact doubled_odd_gives_circuit (by omega) ⟨m, rfl⟩ β hlen hne γ htr

/-- **Continuant Converse (Even `n = 2m`)**:
Suppose `β ∈ (F^*)^{2m}` (`m ≥ 2`) has `A = (P_β)_{0,0}`, `B = (P_β)_{1,0}` with `deg B = 2m - 1`,
and `d_t ∈ F[X]` has `deg d_t < 2m - 1`, `A = γ X^{2m} + d_t`, and `B ∣ (d_t * A - 1)`.
Then `(P_β)_{1,1} = d_t`, so `tr (P_β E) = γ X^{2m}`, yielding a backtrackless `4m`-circuit
in `Λ_{4m - 4, F}`! -/
theorem continuant_converse_even {m : ℕ} (hm : 2 ≤ m) (β : List F)
    (hlen : β.length = 2 * m) (hne : ∀ c ∈ β, c ≠ 0)
    (γ : F) (d_t : F[X])
    (hdegB : (prodM β 1 0).natDegree = 2 * m - 1) (hBne : prodM β 1 0 ≠ 0)
    (hdegd : ∀ j ≥ 2 * m - 1, d_t.coeff j = 0)
    (hA : prodM β 0 0 = C γ * X ^ (2 * m) + d_t)
    (hdvd : prodM β 1 0 ∣ d_t * prodM β 0 0 - 1) :
    Nonempty (BacktracklessCircuit F (2 * (2 * m) - 4) (2 * m)) := by
  let A := prodM β 0 0
  let B := prodM β 1 0
  let C_p := prodM β 0 1
  let D := prodM β 1 1
  have hdet : A * D - C_p * B = 1 := by
    have hd := det_prodM β
    rw [Matrix.det_fin_two, hlen, Even.neg_one_pow ⟨m, by omega⟩] at hd
    exact hd
  have hB_dvd_Adiff : B ∣ A * (D - d_t) := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨C_p - q, ?_⟩
    linear_combination hdet - hq
  have hB_dvd_diff : B ∣ (D - d_t) := by
    rcases hB_dvd_Adiff with ⟨r, hr⟩
    refine ⟨D * r - C_p * (D - d_t), ?_⟩
    linear_combination (D - d_t) * hdet + D * hr
  have hlead := prodM_leading_and_deg β hne
  have hβ_ne : β ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hD_deg : ∀ j ≥ 2 * m - 1, D.coeff j = 0 := by
    intro j hj
    exact hlead.2.2.2.2 hβ_ne j (by omega)
  have hdiff_zero : D - d_t = 0 := by
    by_contra hnz
    rcases hB_dvd_diff with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hnz hq
    have hdeg_ge : 2 * m - 1 ≤ (D - d_t).natDegree := by
      rw [hq, natDegree_mul hBne hq_ne, hdegB]; omega
    have hlc_ne : (D - d_t).coeff (D - d_t).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr hnz
    have hlc_zero : (D - d_t).coeff (D - d_t).natDegree = 0 := by
      rw [coeff_sub, hD_deg _ hdeg_ge, hdegd _ hdeg_ge, sub_zero]
    exact hlc_ne hlc_zero
  have hD_eq : D = d_t := sub_eq_zero.mp hdiff_zero
  have htr : (prodM β * matE).trace = C γ * X ^ (2 * m) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [matE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, add_zero, zero_add, mul_neg]
    change A + -D = C γ * X ^ (2 * m)
    rw [hA, hD_eq]; ring
  exact doubled_even_gives_circuit (by omega) ⟨m, by omega⟩ β hlen hne γ htr

end GoodWordToCircuit

end DkqOddGirth
