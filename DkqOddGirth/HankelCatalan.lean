module

public import DkqOddGirth.Continuant
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Stieltjes–Hankel Equivalence, Exact Binomial Hankel Product Formula, and Catalan Identity

This module supplies the three algebraic pillars for Breakthrough A1 (and A2):
1. **One-step Hankel Shift Identities (`hankelDet_shift_one`, `hankelDet_shift_zero`)**
   via explicit unit-triangular matrix factorizations, and the resulting
   **Stieltjes–Hankel Equivalence (`stieltjes_hankel_general`, `stieltjes_hankel_odd`,
   `stieltjes_hankel_even`)** with the exact corrected Hankel index bounds:
   - Odd `n = 2m + 1`: `h_0 ≠ 0`, `H_k^{(1)} ≠ 0` (`1 ≤ k ≤ m`), `H_k^{(2)} ≠ 0` (`1 ≤ k ≤ m - 1`).
   - Even `n = 2m`: `h_0 ≠ 0`, `H_k^{(1)} ≠ 0` (`1 ≤ k ≤ m - 1`), `H_k^{(2)} ≠ 0` (`1 ≤ k ≤ m - 1`).
2. **Exact Binomial Hankel Determinant Product Formula (`binomial_hankel_det`)**:
   For `h_j = (-1)^j C(N - 1 + j, N - 1)` (the Taylor series of `(1 + w)^{-N}`),
   `H_k^{(r)} = (-1)^{k r + k(k-1)/2} ∏_{i=0}^{k-1} ((N - 1 + r + i)! i!) / ((N - 1 - i)! (r + k - 1 + i)!)`
   for `1 ≤ k ≤ N`, proved via column forward-differences + Vandermonde determinant.
   Consequence (`binomial_hankel_det_ne_zero`): nonzero in characteristic `0` and every prime `p > N + r + k - 2`.
3. **Pure-Integer Catalan Square Identity (`catalan_poly_sq_mod`)**:
   In `ℤ[X]`, `(1 - 2 X ∑_{j=0}^{m-1} C_j X^j)² ≡ 1 - 4 X (mod X^{m+1})`.
-/

@[expose] public section

noncomputable section

namespace DkqOddGirth

open Polynomial Matrix Finset

section HankelBasics

variable {R : Type*} [CommRing R]

/-- The `k × k` Hankel matrix `H_k^{(r)}(h) = (h_{r + i + j})_{0 ≤ i, j < k}`. -/
def hankelMat (h : ℕ → R) (r k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => h (r + i.1 + j.1)

/-- The `k × k` Hankel determinant `H_k^{(r)}(h)`. -/
def hankelDet (h : ℕ → R) (r k : ℕ) : R :=
  (hankelMat h r k).det

/-- Ring-hom functoriality of `hankelDet`. -/
lemma map_hankelDet {S : Type*} [CommRing S] (φ : R →+* S) (h : ℕ → R) (r k : ℕ) :
    φ (hankelDet h r k) = hankelDet (fun j => φ (h j)) r k := by
  unfold hankelDet hankelMat
  rw [RingHom.map_det]
  rfl

/-- Scaling a sequence by a constant `c` multiplies `H_k^{(r)}` by `c^k`. -/
lemma hankelDet_smul (c : R) (h : ℕ → R) (r k : ℕ) :
    hankelDet (fun j => c * h j) r k = c ^ k * hankelDet h r k := by
  unfold hankelDet hankelMat
  have : Matrix.of (fun (i j : Fin k) => c * h (r + i.1 + j.1)) =
      c • Matrix.of (fun (i j : Fin k) => h (r + i.1 + j.1)) := by
    ext i j; simp
  rw [this, Matrix.det_smul, Fintype.card_fin]

/-- Anti-diagonal permutation matrix `J_n` with `1` on `i + j + 1 = n` and `0` elsewhere. -/
def antiId (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = n then 1 else 0

/-- Exact determinant of the anti-diagonal matrix `J_n`: `det(J_n) = (-1)^{n(n-1)/2}`. -/
lemma det_antiId (R : Type*) [CommRing R] :
    ∀ n : ℕ, (antiId R n).det = (-1 : R) ^ (n * (n - 1) / 2) := by
  intro n
  induction n with
  | zero => simp [antiId]
  | succ n ih =>
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last n)]
    · have hval : antiId R (n + 1) (Fin.last n) 0 = 1 := by
        simp [antiId]
      have hsub : (antiId R (n + 1)).submatrix (Fin.last n).succAbove Fin.succ = antiId R n := by
        ext i j
        simp only [Matrix.submatrix_apply, antiId, Matrix.of_apply, Fin.succAbove_last,
          Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      rw [hval, hsub, ih, mul_one, Fin.val_last, ← pow_add]
      congr 1
      have htri : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
        cases n with
        | zero => rfl
        | succ m =>
          have h2 : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |>.two_dvd
          rcases h2 with ⟨q, hq⟩
          have hq1 : (m + 1) * m / 2 = q := by omega
          have hq2 : (m + 2) * (m + 1) / 2 = (m + 1) + q := by
            have : (m + 2) * (m + 1) = 2 * ((m + 1) + q) := by linarith
            omega
          simp only [Nat.add_sub_cancel, hq1, hq2]
      simp only [Nat.add_sub_cancel]; exact htri
    · intro i _ hi
      have hzero : antiId R (n + 1) i 0 = 0 := by
        simp only [antiId, Matrix.of_apply, Fin.val_zero, add_zero]
        rw [if_neg]
        intro h; apply hi; ext; simp; omega
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Unit lower-triangular Toeplitz matrix `T_g`: diagonal `1`, subdiagonal `(i, j) ↦ g (i - 1 - j)`. -/
def lowerToeplitzOne (g : ℕ → R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => if i = j then 1 else if j < i then g (i.1 - 1 - j.1) else 0

/-- Upper-triangular Toeplitz matrix `U_f`: `(i, j) ↦ f (j - i)` for `i ≤ j`, else `0`. -/
def upperToeplitz (f : ℕ → R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => if i ≤ j then f (j.1 - i.1) else 0

lemma det_lowerToeplitzOne (g : ℕ → R) (k : ℕ) :
    (lowerToeplitzOne g k).det = 1 := by
  have hlt : (lowerToeplitzOne g k).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := by simpa using hij
    simp only [lowerToeplitzOne, Matrix.of_apply]
    rw [if_neg (ne_of_lt hij'), if_neg (not_lt.mpr (le_of_lt hij'))]
  rw [Matrix.det_of_lowerTriangular _ hlt]
  apply Finset.prod_eq_one
  intro i _
  simp [lowerToeplitzOne]

lemma det_upperToeplitz (f : ℕ → R) (k : ℕ) :
    (upperToeplitz f k).det = f 0 ^ k := by
  have hut : (upperToeplitz f k).BlockTriangular id := by
    intro i j hij
    have hlt : j < i := hij
    simp only [upperToeplitz, Matrix.of_apply]
    rw [if_neg (not_le.mpr hlt)]
  rw [Matrix.det_of_upperTriangular hut]
  simp [upperToeplitz]

/-- **One-Step Hankel Shift Identity I**:
If `f, g : ℕ → R` satisfy `f n + ∑_{a < n} g a * f (n - 1 - a) = 0` for all `n ≥ 1`, then
`H_k^{(1)}(f) = (-1)^k * f 0 ^ k * H_k^{(0)}(g)`. -/
theorem hankelDet_shift_one {f g : ℕ → R}
    (hconv : ∀ n ≥ 1, f n + ∑ a ∈ Finset.range n, g a * f (n - 1 - a) = 0) (k : ℕ) :
    hankelDet f 1 k = (-1) ^ k * f 0 ^ k * hankelDet g 0 k := by
  have hmat : lowerToeplitzOne g k * hankelMat f 1 k =
      -(hankelMat g 0 k * upperToeplitz f k) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.neg_apply, lowerToeplitzOne, hankelMat, upperToeplitz,
      Matrix.of_apply, zero_add]
    have hLHS : ∑ x : Fin k,
        (if i = x then (1 : R) else if x < i then g (i.1 - 1 - x.1) else 0) * f (1 + x.1 + j.1) =
        f (1 + i.1 + j.1) + ∑ a ∈ Finset.range i.1, g a * f (i.1 + j.1 - a) := by
      have hsplit : ∑ x : Fin k,
          (if i = x then (1 : R) else if x < i then g (i.1 - 1 - x.1) else 0) * f (1 + x.1 + j.1) =
          f (1 + i.1 + j.1) +
            ∑ x ∈ Finset.univ.filter (fun x : Fin k => x < i), g (i.1 - 1 - x.1) * f (1 + x.1 + j.1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, one_mul]
        congr 1
        have h1 : ∑ x ∈ Finset.univ.erase i,
            (if i = x then (1 : R) else if x < i then g (i.1 - 1 - x.1) else 0) * f (1 + x.1 + j.1) =
            ∑ x ∈ (Finset.univ.erase i).filter (fun x : Fin k => x < i),
              g (i.1 - 1 - x.1) * f (1 + x.1 + j.1) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          have hne : i ≠ x := (Finset.mem_erase.mp hx).1.symm
          rw [if_neg hne]
          split_ifs <;> simp
        rw [h1]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [hsplit]
      congr 1
      apply Finset.sum_bij (fun x _ => i.1 - 1 - x.1)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact Fin.ext (by omega)
      · intro a ha
        have ha' := Finset.mem_range.mp ha
        refine ⟨⟨i.1 - 1 - a, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.mk_lt_mk.mpr (by omega)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        congr 2; omega
    have hRHS : ∑ x : Fin k, g (i.1 + x.1) * (if x ≤ j then f (j.1 - x.1) else 0) =
        ∑ b ∈ Finset.range (j.1 + 1), g (i.1 + b) * f (j.1 - b) := by
      have hf : ∑ x : Fin k, g (i.1 + x.1) * (if x ≤ j then f (j.1 - x.1) else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin k => x ≤ j), g (i.1 + x.1) * f (j.1 - x.1) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _; split_ifs <;> simp
      rw [hf]
      apply Finset.sum_bij (fun x _ => x.1)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ _ x₂ _ hEq; exact Fin.ext hEq
      · intro b hb
        have hb' := Finset.mem_range.mp hb
        exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.mk_le_mk.mpr (by omega), rfl⟩
      · intro _ _; rfl
    rw [hLHS, hRHS]
    have hc := hconv (1 + i.1 + j.1) (by omega)
    have hsplit_range :
        ∑ a ∈ Finset.range (1 + i.1 + j.1), g a * f (1 + i.1 + j.1 - 1 - a) =
        (∑ a ∈ Finset.range i.1, g a * f (i.1 + j.1 - a)) +
        ∑ b ∈ Finset.range (j.1 + 1), g (i.1 + b) * f (j.1 - b) := by
      rw [show 1 + i.1 + j.1 = i.1 + (j.1 + 1) by omega, Finset.sum_range_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro a _; rfl
      · apply Finset.sum_congr rfl; intro b _; congr 2; omega
    rw [hsplit_range] at hc
    linear_combination hc
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, det_lowerToeplitzOne, one_mul, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_mul, det_upperToeplitz] at hdet
  unfold hankelDet
  linear_combination hdet

/-- **One-Step Hankel Shift Identity II**:
Under the same convolution hypothesis,
`H_{k+1}^{(0)}(f) = (-1)^k * f 0 ^ (k + 1) * H_k^{(1)}(g)`. -/
theorem hankelDet_shift_zero {f g : ℕ → R}
    (hconv : ∀ n ≥ 1, f n + ∑ a ∈ Finset.range n, g a * f (n - 1 - a) = 0) (k : ℕ) :
    hankelDet f 0 (k + 1) = (-1) ^ k * f 0 ^ (k + 1) * hankelDet g 1 k := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    lowerToeplitzOne g (k + 1) * hankelMat f 0 (k + 1)
  have hcol0 : ∀ i : Fin (k + 1), M i 0 = if i = 0 then f 0 else 0 := by
    intro i
    simp only [M, Matrix.mul_apply, lowerToeplitzOne, hankelMat, Matrix.of_apply, zero_add]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro x _ hx; rw [if_neg hx.symm, if_neg (not_lt.mpr (Fin.zero_le x)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi]
      have hLHS : ∑ x : Fin (k + 1),
          (if i = x then (1 : R) else if x < i then g (i.1 - 1 - x.1) else 0) * f (x.1 + 0) =
          f i.1 + ∑ a ∈ Finset.range i.1, g a * f (i.1 - 1 - a) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, one_mul, add_zero]
        congr 1
        have hf : ∑ x ∈ Finset.univ.erase i,
            (if i = x then (1 : R) else if x < i then g (i.1 - 1 - x.1) else 0) * f x.1 =
            ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => x < i), g (i.1 - 1 - x.1) * f x.1 := by
          have h1 : ∑ x ∈ Finset.univ.erase i,
              (if i = x then (1 : R) else if x < i then g (i.1 - 1 - x.1) else 0) * f x.1 =
              ∑ x ∈ (Finset.univ.erase i).filter (fun x : Fin (k + 1) => x < i),
                g (i.1 - 1 - x.1) * f x.1 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro x hx
            have hne : i ≠ x := (Finset.mem_erase.mp hx).1.symm
            rw [if_neg hne]
            split_ifs <;> simp
          rw [h1]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_lt h, h⟩⟩
        rw [hf]
        apply Finset.sum_bij (fun x _ => i.1 - 1 - x.1)
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_range.mpr (by omega)
        · intro x₁ hx₁ x₂ hx₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          exact Fin.ext (by omega)
        · intro a ha
          have ha' := Finset.mem_range.mp ha
          refine ⟨⟨i.1 - 1 - a, by omega⟩, ?_, by simp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.mk_lt_mk.mpr (by omega)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          congr 2; omega
      simp only [Fin.val_zero]
      rw [hLHS]
      have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      exact hconv i.1 hi_pos
  have hsub : M.submatrix Fin.succ Fin.succ = -(hankelMat g 1 k * upperToeplitz f k) := by
    ext i j
    simp only [Matrix.submatrix_apply, M, Matrix.mul_apply, Matrix.neg_apply,
      lowerToeplitzOne, hankelMat, upperToeplitz, Matrix.of_apply, zero_add]
    have hLHS : ∑ x : Fin (k + 1),
        (if i.succ = x then (1 : R) else if x < i.succ then g (i.succ.1 - 1 - x.1) else 0) *
          f (x.1 + j.succ.1) =
        f (i.1 + 1 + j.1 + 1) + ∑ a ∈ Finset.range (i.1 + 1), g a * f (i.1 + j.1 + 1 - a) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
      simp only [↓reduceIte, one_mul, Fin.val_succ]
      have h1 : i.1 + 1 + (j.1 + 1) = i.1 + 1 + j.1 + 1 := by omega
      rw [h1]; congr 1
      have hf : ∑ x ∈ Finset.univ.erase i.succ,
          (if i.succ = x then (1 : R) else if x < i.succ then g (i.1 + 1 - 1 - x.1) else 0) *
            f (x.1 + (j.1 + 1)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) => x < i.succ),
            g (i.1 - x.1) * f (x.1 + j.1 + 1) := by
        have h1 : ∑ x ∈ Finset.univ.erase i.succ,
            (if i.succ = x then (1 : R) else if x < i.succ then g (i.1 + 1 - 1 - x.1) else 0) *
              f (x.1 + (j.1 + 1)) =
            ∑ x ∈ (Finset.univ.erase i.succ).filter (fun x : Fin (k + 1) => x < i.succ),
              g (i.1 - x.1) * f (x.1 + j.1 + 1) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          have hne : i.succ ≠ x := (Finset.mem_erase.mp hx).1.symm
          rw [if_neg hne]
          split_ifs
          · congr 2 <;> omega
          · simp
        rw [h1]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [hf]
      apply Finset.sum_bij (fun x _ => i.1 - x.1)
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have : x.1 < i.1 + 1 := hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have h1' : x₁.1 < i.1 + 1 := hx₁; have h2' : x₂.1 < i.1 + 1 := hx₂
        exact Fin.ext (by omega)
      · intro a ha
        have ha' := Finset.mem_range.mp ha
        refine ⟨⟨i.1 - a, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.mk_lt_mk.mpr (by omega)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have : x.1 < i.1 + 1 := hx
        congr 2; omega
    have hRHS : ∑ x : Fin k, g (1 + i.1 + x.1) * (if x ≤ j then f (j.1 - x.1) else 0) =
        ∑ b ∈ Finset.range (j.1 + 1), g (i.1 + 1 + b) * f (j.1 - b) := by
      have hf : ∑ x : Fin k, g (1 + i.1 + x.1) * (if x ≤ j then f (j.1 - x.1) else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin k => x ≤ j), g (1 + i.1 + x.1) * f (j.1 - x.1) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
      rw [hf]
      apply Finset.sum_bij (fun x _ => x.1)
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ _ x₂ _ hEq; exact Fin.ext hEq
      · intro b hb; have hb' := Finset.mem_range.mp hb
        exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.mk_le_mk.mpr (by omega), rfl⟩
      · intro x _; congr 2; omega
    rw [hLHS, hRHS]
    have hc := hconv (i.1 + 1 + j.1 + 1) (by omega)
    have hsplit_range :
        ∑ a ∈ Finset.range (i.1 + 1 + j.1 + 1), g a * f (i.1 + 1 + j.1 + 1 - 1 - a) =
        (∑ a ∈ Finset.range (i.1 + 1), g a * f (i.1 + j.1 + 1 - a)) +
        ∑ b ∈ Finset.range (j.1 + 1), g (i.1 + 1 + b) * f (j.1 - b) := by
      rw [show i.1 + 1 + j.1 + 1 = (i.1 + 1) + (j.1 + 1) by omega, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro a _; congr 2; omega
      · apply Finset.sum_congr rfl; intro b _; congr 2; omega
    rw [hsplit_range] at hc
    linear_combination hc
  have hdetM : M.det = f 0 * (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [hcol0 0, Matrix.submatrix]
    · intro i _ hi; simp [hcol0 i, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdetM1 : M.det = hankelDet f 0 (k + 1) := by
    simp only [M, Matrix.det_mul, det_lowerToeplitzOne, one_mul, hankelDet]
  rw [hdetM1, hsub, Matrix.det_neg, Fintype.card_fin, Matrix.det_mul, det_upperToeplitz] at hdetM
  unfold hankelDet at hdetM ⊢
  rw [hdetM, pow_succ]; ring

/-! ### Formal Power-Series Division `P(w) / Q(w)` Over Any Commutative Ring -/

/-- Exact recursive formal series coefficients of `P(w) / Q(w)` when `Q.coeff 0 = 1`. -/
def seriesDivUnit (P Q : R[X]) : ℕ → R
  | 0 => P.coeff 0
  | j + 1 => P.coeff (j + 1) -
      ∑ i ∈ Finset.range (j + 1), Q.coeff (i + 1) * seriesDivUnit P Q (j - i)

lemma seriesDivUnit_conv (P Q : R[X]) (hQ0 : Q.coeff 0 = 1) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), Q.coeff i * seriesDivUnit P Q (j - i) = P.coeff j := by
  cases j with
  | zero => simp [seriesDivUnit, hQ0]
  | succ j' =>
    rw [Finset.sum_range_succ', hQ0, one_mul, Nat.sub_zero, seriesDivUnit]
    have hcongr : ∑ x ∈ Finset.range (j' + 1), Q.coeff (x + 1) * seriesDivUnit P Q (j' + 1 - (x + 1)) =
        ∑ x ∈ Finset.range (j' + 1), Q.coeff (x + 1) * seriesDivUnit P Q (j' - x) := by
      apply Finset.sum_congr rfl; intro x _; congr 2; omega
    rw [hcongr]; ring

/-- Ring-hom functoriality of `seriesDivUnit`. -/
lemma map_seriesDivUnit {S : Type*} [CommRing S] (φ : R →+* S) (P Q : R[X]) (j : ℕ) :
    φ (seriesDivUnit P Q j) = seriesDivUnit (P.map φ) (Q.map φ) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp [seriesDivUnit]
    | succ j' =>
      simp only [seriesDivUnit, map_sub, map_sum, map_mul, coeff_map]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (j' - i) (by have := Finset.mem_range.mp hi; omega)]

/-- Uniqueness of formal series division. -/
lemma eq_seriesDivUnit_of_conv {P Q : R[X]} (hQ0 : Q.coeff 0 = 1) {h : ℕ → R}
    (hconv : ∀ j, ∑ i ∈ Finset.range (j + 1), Q.coeff i * h (j - i) = P.coeff j) :
    h = seriesDivUnit P Q := by
  funext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hc1 := hconv j
    have hc2 := seriesDivUnit_conv P Q hQ0 j
    cases j with
    | zero => simpa [hQ0] using hc1.trans hc2.symm
    | succ j' =>
      rw [Finset.sum_range_succ', hQ0, one_mul, Nat.sub_zero] at hc1 hc2
      have hsum : ∑ x ∈ Finset.range (j' + 1), Q.coeff (x + 1) * h (j' + 1 - (x + 1)) =
          ∑ x ∈ Finset.range (j' + 1), Q.coeff (x + 1) * seriesDivUnit P Q (j' + 1 - (x + 1)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' := Finset.mem_range.mp hx
        rw [ih (j' + 1 - (x + 1)) (by omega)]
      rw [hsum] at hc1
      exact add_left_cancel (hc1.trans hc2.symm)

/-- Cauchy product associativity for formal sequences `ℕ → R`. -/
lemma cauchy_conv_assoc (a b c : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a i * (∑ j ∈ Finset.range (n - i + 1), b j * c (n - i - j)) =
    ∑ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * c (n - k) := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩)
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ _ p₂ _ hEq
    rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
    rcases hEq with ⟨h1, rfl⟩
    have hb : b₁ = b₂ := by omega
    subst hb; rfl
  · intro q hq
    rcases q with ⟨k, i⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨i, k - i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [show i + (k - i) = k by omega]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : p.1 + p.2 - p.1 = p.2 := by omega
    have h2 : n - (p.1 + p.2) = n - p.1 - p.2 := by omega
    rw [h1, h2, mul_assoc]

end HankelBasics

section StieltjesHankel

variable {F : Type*} [Field F]

/-- Polynomial `P_u(t^2)` multiplied by `t^ε` (`ε ∈ {0, 1}`). -/
def expandEvenOdd (ε : ℕ) (p : F[X]) : F[X] :=
  X ^ ε * p.comp (X ^ 2)

/-- Reverse of a polynomial `p` of formal degree `d`: `∑_{i=0}^d p_i w^{d - i}`. -/
def revPoly (d : ℕ) (p : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i)

private lemma coeff_finset_sum' {S : Type*} [Semiring S] {ι : Type*} (s : Finset ι) (f : ι → S[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, coeff_add, ih]

lemma revPoly_coeff (d : ℕ) (p : F[X]) (j : ℕ) :
    (revPoly d p).coeff j = if j ≤ d then p.coeff (d - j) else 0 := by
  unfold revPoly
  rw [coeff_finset_sum']
  by_cases hj : j ≤ d
  · rw [if_pos hj, Finset.sum_eq_single (d - j)]
    · simp [coeff_C_mul, show d - (d - j) = j by omega]
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      simp [coeff_C_mul, coeff_X_pow, show j ≠ d - i by omega]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [coeff_C_mul, coeff_X_pow, show j ≠ d - i by omega]

lemma expandEvenOdd_coeff (ε : ℕ) (hε : ε ≤ 1) (p : F[X]) (k : ℕ) :
    (expandEvenOdd ε p).coeff k =
      if k ≥ ε ∧ (k - ε) % 2 = 0 then p.coeff ((k - ε) / 2) else 0 := by
  unfold expandEvenOdd
  rw [mul_comm, coeff_mul_X_pow']
  by_cases hk : ε ≤ k
  · rw [if_pos hk]
    have hcomp : ∀ (q : F[X]) (m : ℕ),
        (q.comp (X ^ 2)).coeff m = if m % 2 = 0 then q.coeff (m / 2) else 0 := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        intro m; rw [Polynomial.add_comp, coeff_add, coeff_add, ih₁ m, ih₂ m]
        split_ifs <;> simp
      | monomial d a =>
        intro m
        rw [Polynomial.monomial_comp, coeff_C_mul, ← pow_mul, coeff_X_pow, Polynomial.coeff_monomial]
        by_cases hm : m % 2 = 0
        · rw [if_pos hm]
          by_cases hdm : m / 2 = d
          · rw [Finsupp.single_apply, if_pos (show m = 2 * d by omega), if_pos (show d = m / 2 by omega), mul_one]
          · rw [Finsupp.single_apply, if_neg (show m ≠ 2 * d by omega), if_neg (show d ≠ m / 2 by omega), mul_zero]
        · rw [if_neg hm, if_neg (show m ≠ 2 * d by omega), mul_zero]
    rw [hcomp p (k - ε)]
    by_cases hpar : (k - ε) % 2 = 0
    · simp [hk, hpar]
    · simp [hk, hpar]
  · rw [if_neg hk, if_neg (fun h => hk h.1)]

/-- Formal series `h_j` of `P(w) / Q(w)` over a field `F` when `Q.coeff 0 ≠ 0`. -/
noncomputable def seriesDivField (P Q : F[X]) : ℕ → F :=
  seriesDivUnit (C (Q.coeff 0)⁻¹ * P) (C (Q.coeff 0)⁻¹ * Q)

lemma seriesDivField_conv {P Q : F[X]} (hQ0 : Q.coeff 0 ≠ 0) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), Q.coeff i * seriesDivField P Q (j - i) = P.coeff j := by
  have hQ0' : (C (Q.coeff 0)⁻¹ * Q).coeff 0 = 1 := by
    rw [coeff_C_mul]; exact inv_mul_cancel₀ hQ0
  have hc := seriesDivUnit_conv (C (Q.coeff 0)⁻¹ * P) (C (Q.coeff 0)⁻¹ * Q) hQ0' j
  have hscale : Q.coeff 0 * ∑ i ∈ Finset.range (j + 1),
      (C (Q.coeff 0)⁻¹ * Q).coeff i * seriesDivField P Q (j - i) =
      Q.coeff 0 * (C (Q.coeff 0)⁻¹ * P).coeff j := congrArg (Q.coeff 0 * ·) hc
  rw [Finset.mul_sum] at hscale
  have hL : ∑ i ∈ Finset.range (j + 1), Q.coeff 0 *
      ((C (Q.coeff 0)⁻¹ * Q).coeff i * seriesDivField P Q (j - i)) =
      ∑ i ∈ Finset.range (j + 1), Q.coeff i * seriesDivField P Q (j - i) := by
    apply Finset.sum_congr rfl; intro i _
    rw [coeff_C_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hQ0, one_mul]
  have hR : Q.coeff 0 * (C (Q.coeff 0)⁻¹ * P).coeff j = P.coeff j := by
    rw [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hQ0, one_mul]
  rw [hL, hR] at hscale
  exact hscale

lemma seriesDivField_eq_unit {P Q : F[X]} (hQ0 : Q.coeff 0 = 1) :
    seriesDivField P Q = seriesDivUnit P Q := by
  simp [seriesDivField, hQ0]

set_option maxHeartbeats 600000 in
/-- **Core Unified Stieltjes–Hankel Induction (`stieltjes_hankel_general`)**. -/
theorem stieltjes_hankel_general :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (Au Bu : F[X]),
      let m := n / 2
      let degB := (n - 1) / 2
      (∀ j > m, Au.coeff j = 0) →
      (∀ j > degB, Bu.coeff j = 0) →
      Bu.coeff degB ≠ 0 →
      (if n % 2 = 1 then Bu.coeff 0 ≠ 0 else Au.coeff 0 ≠ 0) →
      let h := seriesDivField (revPoly m Au) (revPoly degB Bu)
      h 0 ≠ 0 →
      (∀ k, 1 ≤ k → k ≤ (n - 1) / 2 → hankelDet h 1 k ≠ 0) →
      (∀ k, 1 ≤ k → k ≤ n / 2 - 1 → hankelDet h 2 k ≠ 0) →
      ∃ β : List F, β.length = n ∧ (∀ b ∈ β, b ≠ 0) ∧
        let c₀ := if n % 2 = 1 then Bu.coeff 0 else Au.coeff 0
        expandEvenOdd (n % 2) Au = C c₀ * prodM β 0 0 ∧
        expandEvenOdd (1 - n % 2) Bu = C c₀ * prodM β 1 0 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n' ih =>
    intro _ Au Bu m degB hdegA hdegB hlcB hc0_ne h hh0 hH1 hH2
    by_cases hn1 : n' = 0
    · subst hn1
      have hQ0 : (revPoly 0 Bu).coeff 0 = Bu.coeff 0 := by simp [revPoly_coeff]
      have hP0 : (revPoly 0 Au).coeff 0 = Au.coeff 0 := by simp [revPoly_coeff]
      have hconv0 := seriesDivField_conv (P := revPoly 0 Au) (Q := revPoly 0 Bu) (by rw [hQ0]; exact hlcB) 0
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hQ0, hP0] at hconv0
      have ha0_ne : Au.coeff 0 ≠ 0 := by
        intro ha0; rw [ha0] at hconv0
        exact hh0 ((mul_eq_zero.mp hconv0).resolve_left hlcB)
      let β1 := Au.coeff 0 * (Bu.coeff 0)⁻¹
      have hβ1_ne : β1 ≠ 0 := mul_ne_zero ha0_ne (inv_ne_zero hlcB)
      refine ⟨[β1], rfl, fun b hb => by rw [List.mem_singleton.mp hb]; exact hβ1_ne, ?_, ?_⟩
      · ext k
        rw [expandEvenOdd_coeff 1 (by omega), prodM_cons, prodM_nil, mul_one]
        simp only [matM, Matrix.of_apply, Matrix.cons_val_zero, coeff_C_mul]
        cases k with
        | zero => simp
        | succ k' =>
          cases k' with
          | zero =>
            simp only [show (1 : ℕ) ≥ 1 by omega, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega,
              and_self, ↓reduceIte, Nat.zero_div, coeff_C_mul, coeff_X, mul_one, β1]
            have hB0_ne : Bu.coeff 0 ≠ 0 := hlcB
            rw [mul_comm (Bu.coeff 0), mul_assoc, inv_mul_cancel₀ hB0_ne, mul_one]
          | succ k'' =>
            rw [coeff_X, show (if (1 : ℕ) = k'' + 1 + 1 then (1 : F) else 0) = 0 from if_neg (by omega),
              mul_zero, mul_zero]
            split_ifs with hc
            · exact hdegA _ (by omega)
            · rfl
      · ext k
        rw [expandEvenOdd_coeff 0 (by omega), prodM_cons, prodM_nil, mul_one]
        simp only [matM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, coeff_C_mul, coeff_one]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [show k' + 1 ≠ 0 by omega, ↓reduceIte, mul_zero]
          split_ifs with hc
          · exact hdegB _ (by omega)
          · rfl
    · have hn_ge2 : 2 ≤ n' + 1 := by omega
      have hQ0 : (revPoly degB Bu).coeff 0 = Bu.coeff degB := by simp [revPoly_coeff]
      have hP0 : (revPoly m Au).coeff 0 = Au.coeff m := by simp [revPoly_coeff]
      have hQ0_ne : (revPoly degB Bu).coeff 0 ≠ 0 := by rw [hQ0]; exact hlcB
      have hconv0 := seriesDivField_conv (P := revPoly m Au) (Q := revPoly degB Bu) hQ0_ne 0
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hQ0, hP0] at hconv0
      let β1 : F := h 0
      have hβ1_ne : β1 ≠ 0 := hh0
      let Ru : F[X] :=
        if (n' + 1) % 2 = 1 then Au - C β1 * Bu else Au - C β1 * X * Bu
      have hrem_poly : expandEvenOdd ((n' + 1) % 2) Au - C β1 * X * expandEvenOdd (1 - (n' + 1) % 2) Bu =
          expandEvenOdd ((n' + 1) % 2) Ru := by
        by_cases hpar : (n' + 1) % 2 = 1
        · simp only [Ru, hpar, ↓reduceIte, Nat.sub_self, expandEvenOdd, pow_one, pow_zero,
            one_mul, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
          ring
        · have hpar0 : (n' + 1) % 2 = 0 := by omega
          simp only [Ru, hpar0, show ¬((0 : ℕ) = 1) by omega, ↓reduceIte, Nat.sub_zero,
            expandEvenOdd, pow_zero, pow_one, one_mul, Polynomial.sub_comp,
            Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
          ring
      have hdegR : ∀ j > m - 1, Ru.coeff j = 0 := by
        intro j hj
        by_cases hpar : (n' + 1) % 2 = 1
        · simp only [Ru, hpar, ↓reduceIte, coeff_sub, coeff_C_mul]
          by_cases hjm : j = m
          · subst hjm
            have hmd : m = degB := by omega
            dsimp only [β1, h]
            rw [← hmd] at hconv0 ⊢; linear_combination -hconv0
          · rw [hdegA j (by omega), hdegB j (by omega), mul_zero, sub_zero]
        · simp only [Ru, hpar, ↓reduceIte, coeff_sub, mul_assoc, coeff_C_mul, mul_comm X]
          cases j with
          | zero => omega
          | succ j' =>
            rw [coeff_mul_X]
            by_cases hjm : j' + 1 = m
            · have hmd : j' = degB := by omega
              rw [hjm, hmd]; linear_combination -hconv0
            · rw [hdegA (j' + 1) (by omega), hdegB j' (by omega), mul_zero, sub_zero]
      have hrev_Ru : revPoly m Au - C β1 * revPoly degB Bu = X * revPoly (m - 1) Ru := by
        ext j
        rw [coeff_sub, coeff_C_mul, revPoly_coeff, revPoly_coeff, mul_comm X]
        cases j with
        | zero =>
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, coeff_mul_X_zero]
          linear_combination -hconv0
        | succ j' =>
          rw [coeff_mul_X, revPoly_coeff]
          by_cases hpar : (n' + 1) % 2 = 1
          · have hm_eq : m = degB := by omega
            have hm_pos : 1 ≤ m := by omega
            simp only [Ru, hpar, ↓reduceIte]
            by_cases hj : j' ≤ m - 1
            · rw [if_pos (by omega), if_pos (by omega), if_pos hj, coeff_sub, coeff_C_mul,
                  show m - (j' + 1) = m - 1 - j' by omega, show degB - (j' + 1) = m - 1 - j' by omega]
            · rw [if_neg (by omega), if_neg (by omega), if_neg hj]; ring
          · have hdegB_eq : degB = m - 1 := by omega
            have hm_pos : 1 ≤ m := by omega
            simp only [Ru, hpar, ↓reduceIte]
            by_cases hj : j' ≤ m - 1
            · by_cases hjtop : j' = m - 1
              · subst hjtop
                rw [if_pos (by omega), if_neg (by omega), if_pos le_rfl,
                    show m - (m - 1 + 1) = 0 by omega, show m - 1 - (m - 1) = 0 by omega,
                    coeff_sub, mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X_zero]
              · rw [if_pos (by omega), if_pos (by omega), if_pos hj, coeff_sub, mul_assoc,
                    coeff_C_mul, mul_comm X, show m - 1 - j' = (degB - (j' + 1)) + 1 by omega,
                    coeff_mul_X, show m - (j' + 1) = degB - (j' + 1) + 1 by omega]
            · rw [if_neg (by omega), if_neg (by omega), if_neg hj]; ring
      let f : ℕ → F := fun j => h (j + 1)
      have hf_conv : ∀ j, ∑ i ∈ Finset.range (j + 1), (revPoly degB Bu).coeff i * f (j - i) =
          (revPoly (m - 1) Ru).coeff j := by
        intro j
        have hc := seriesDivField_conv (P := revPoly m Au) (Q := revPoly degB Bu) hQ0_ne (j + 1)
        have hstep : ∑ i ∈ Finset.range (j + 2), (revPoly degB Bu).coeff i * h (j + 1 - i) =
            (revPoly degB Bu).coeff (j + 1) * h 0 +
            ∑ i ∈ Finset.range (j + 1), (revPoly degB Bu).coeff i * f (j - i) := by
          rw [Finset.sum_range_succ, Nat.sub_self, add_comm]
          congr 1; apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          have hsub : j + 1 - i = (j - i) + 1 := by omega
          rw [hsub]
        have hrev_j := congrArg (fun p => p.coeff (j + 1)) hrev_Ru
        rw [coeff_sub, coeff_C_mul, mul_comm X, coeff_mul_X] at hrev_j
        change (revPoly m Au).coeff (j + 1) - h 0 * (revPoly degB Bu).coeff (j + 1) =
          (revPoly (m - 1) Ru).coeff j at hrev_j
        rw [hstep] at hc
        linear_combination hc + hrev_j
      have hRlc_eq : Ru.coeff (m - 1) = Bu.coeff degB * f 0 := by
        have hc0 := hf_conv 0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hQ0, revPoly_coeff, Nat.zero_le,
          ↓reduceIte] at hc0
        exact hc0.symm
      have hf0_ne : f 0 ≠ 0 := by
        by_cases hn2 : n' = 1
        · subst hn2
          have hAu0 : Au.coeff 0 ≠ 0 := by simpa using hc0_ne
          have hRu0 : Ru.coeff 0 = Au.coeff 0 := by
            simp [Ru, coeff_sub, mul_assoc, coeff_C_mul, mul_comm X]
          intro hf0
          rw [hf0, mul_zero, show (1 + 1) / 2 - 1 = 0 by omega, hRu0] at hRlc_eq
          exact hAu0 hRlc_eq
        · have h1 := hH1 1 le_rfl (by omega)
          simpa [hankelDet, hankelMat, f] using h1
      have hRlc_ne : Ru.coeff (m - 1) ≠ 0 := by
        rw [hRlc_eq]; exact mul_ne_zero hlcB hf0_ne
      let m' := n' / 2
      let degR := (n' - 1) / 2
      have hm'_eq : m' = degB := by omega
      have hdegR_eq : degR = m - 1 := by omega
      have hR0_ne : (revPoly degR Ru).coeff 0 ≠ 0 := by
        rw [revPoly_coeff, if_pos (Nat.zero_le _), Nat.sub_zero, hdegR_eq]; exact hRlc_ne
      let h' := seriesDivField (revPoly m' Bu) (revPoly degR Ru)
      have hfh' : ∀ j, ∑ i ∈ Finset.range (j + 1), f i * h' (j - i) = if j = 0 then 1 else 0 := by
        have hQ_conv : ∀ j, ∑ i ∈ Finset.range (j + 1), (revPoly degB Bu).coeff i *
            (∑ r ∈ Finset.range (j - i + 1), f r * h' (j - i - r)) =
            (revPoly degB Bu).coeff j := by
          intro j
          rw [cauchy_conv_assoc]
          have hinner : ∀ k ∈ Finset.range (j + 1),
              ∑ i ∈ Finset.range (k + 1), (revPoly degB Bu).coeff i * f (k - i) =
              (revPoly degR Ru).coeff k := by
            intro k _; rw [hdegR_eq]; exact hf_conv k
          calc ∑ k ∈ Finset.range (j + 1),
                  (∑ i ∈ Finset.range (k + 1), (revPoly degB Bu).coeff i * f (k - i)) * h' (j - k)
              = ∑ k ∈ Finset.range (j + 1), (revPoly degR Ru).coeff k * h' (j - k) := by
                apply Finset.sum_congr rfl; intro k hk; rw [hinner k hk]
            _ = (revPoly m' Bu).coeff j := seriesDivField_conv hR0_ne j
            _ = (revPoly degB Bu).coeff j := by rw [hm'_eq]
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ihj =>
          have hq := hQ_conv j
          cases j with
          | zero =>
            simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, ↓reduceIte] at hq ⊢
            apply mul_left_cancel₀ hQ0_ne; rw [mul_one]; exact hq
          | succ j' =>
            simp only [show j' + 1 ≠ 0 by omega, ↓reduceIte]
            rw [Finset.sum_range_succ'] at hq
            have htail : ∑ x ∈ Finset.range (j' + 1), (revPoly degB Bu).coeff (x + 1) *
                (∑ r ∈ Finset.range (j' + 1 - (x + 1) + 1), f r * h' (j' + 1 - (x + 1) - r)) =
                (revPoly degB Bu).coeff (j' + 1) := by
              have hcongr : ∑ x ∈ Finset.range (j' + 1), (revPoly degB Bu).coeff (x + 1) *
                  (∑ r ∈ Finset.range (j' + 1 - (x + 1) + 1), f r * h' (j' + 1 - (x + 1) - r)) =
                  ∑ x ∈ Finset.range (j' + 1), (revPoly degB Bu).coeff (x + 1) *
                    (if j' - x = 0 then 1 else 0) := by
                apply Finset.sum_congr rfl; intro x hx
                have hx' := Finset.mem_range.mp hx
                have hsub : j' + 1 - (x + 1) = j' - x := by omega
                rw [hsub, ihj (j' - x) (by omega)]
              rw [hcongr, Finset.sum_eq_single j']
              · simp
              · intro x hx hne; have hx' := Finset.mem_range.mp hx
                rw [if_neg (by omega), mul_zero]
              · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
            rw [htail, Nat.sub_zero] at hq
            apply mul_left_cancel₀ hQ0_ne; rw [mul_zero]; linear_combination hq
      have hh'0_mul : f 0 * h' 0 = 1 := by simpa using hfh' 0
      have hh'0_ne : h' 0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hh'0_mul; exact zero_ne_one hh'0_mul
      let g : ℕ → F := fun j => f 0 * h' (j + 1)
      have hfg_conv : ∀ r ≥ 1, f r + ∑ a ∈ Finset.range r, g a * f (r - 1 - a) = 0 := by
        intro r hr
        have hc := hfh' r
        rw [if_neg (by omega)] at hc
        have hmul := congrArg (f 0 * ·) hc
        rw [mul_zero, Finset.mul_sum, Finset.sum_range_succ, Nat.sub_self] at hmul
        have hterm : f 0 * (f r * h' 0) = f r := by
          calc f 0 * (f r * h' 0) = f r * (f 0 * h' 0) := by ring
            _ = f r := by rw [hh'0_mul, mul_one]
        rw [hterm, add_comm] at hmul
        have hbij : ∑ i ∈ Finset.range r, f 0 * (f i * h' (r - i)) =
            ∑ a ∈ Finset.range r, g a * f (r - 1 - a) := by
          apply Finset.sum_bij (fun i _ => r - 1 - i)
          · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
          · intro i₁ hi₁ i₂ hi₂ hEq
            have h1 := Finset.mem_range.mp hi₁; have h2 := Finset.mem_range.mp hi₂; omega
          · intro a ha; have ha' := Finset.mem_range.mp ha
            exact ⟨r - 1 - a, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; have hi' := Finset.mem_range.mp hi
            have hsub : r - i = (r - 1 - i) + 1 := by omega
            have hsub2 : r - 1 - (r - 1 - i) = i := by omega
            simp only [g, hsub, hsub2]; ring
        rw [hbij] at hmul
        exact hmul
      have hH1' : ∀ k, 1 ≤ k → k ≤ (n' - 1) / 2 → hankelDet h' 1 k ≠ 0 := by
        intro k hk1 hk2
        have hsh := hankelDet_shift_one hfg_conv k
        have hscale : hankelDet g 0 k = f 0 ^ k * hankelDet h' 1 k := by
          have h1 : hankelDet g 0 k = hankelDet (fun j => f 0 * h' (j + 1)) 0 k := rfl
          rw [h1, hankelDet_smul]
          congr 1; unfold hankelDet hankelMat; congr 1; ext i j
          simp only [Matrix.of_apply, zero_add]; congr 1; omega
        have hf1_eq : hankelDet f 1 k = hankelDet h 2 k := by
          unfold hankelDet hankelMat; congr 1; ext i j
          simp only [Matrix.of_apply, f]; congr 1; omega
        rw [hscale, hf1_eq] at hsh
        have hne_lhs : hankelDet h 2 k ≠ 0 := hH2 k hk1 (by omega)
        intro h0; rw [h0, mul_zero, mul_zero] at hsh; exact hne_lhs hsh
      have hH2' : ∀ k, 1 ≤ k → k ≤ n' / 2 - 1 → hankelDet h' 2 k ≠ 0 := by
        intro k hk1 hk2
        have hsh := hankelDet_shift_zero hfg_conv k
        have hscale : hankelDet g 1 k = f 0 ^ k * hankelDet h' 2 k := by
          have h1 : hankelDet g 1 k = hankelDet (fun j => f 0 * h' (j + 1)) 1 k := rfl
          rw [h1, hankelDet_smul]
          congr 1; unfold hankelDet hankelMat; congr 1; ext i j
          simp only [Matrix.of_apply]; congr 1; omega
        have hf0_eq : hankelDet f 0 (k + 1) = hankelDet h 1 (k + 1) := by
          unfold hankelDet hankelMat; congr 1; ext i j
          simp only [Matrix.of_apply, f, zero_add]; congr 1; omega
        rw [hscale, hf0_eq] at hsh
        have hne_lhs : hankelDet h 1 (k + 1) ≠ 0 := hH1 (k + 1) (by omega) (by omega)
        intro h0; rw [h0, mul_zero, mul_zero] at hsh; exact hne_lhs hsh
      have hc0_eq : (if n' % 2 = 1 then Ru.coeff 0 else Bu.coeff 0) =
          (if (n' + 1) % 2 = 1 then Bu.coeff 0 else Au.coeff 0) := by
        by_cases hpar : (n' + 1) % 2 = 1
        · have hpar' : n' % 2 = 0 := by omega
          simp [hpar, hpar']
        · have hpar' : n' % 2 = 1 := by omega
          simp only [hpar, hpar', ↓reduceIte, Ru, coeff_sub, mul_assoc, coeff_C_mul,
            mul_comm X, coeff_mul_X_zero, mul_zero, sub_zero]
      have hc0'_ne : if n' % 2 = 1 then Ru.coeff 0 ≠ 0 else Bu.coeff 0 ≠ 0 := by
        by_cases hpar : n' % 2 = 1
        · have hpar1 : (n' + 1) % 2 = 0 := by omega
          simp only [hpar, ↓reduceIte]
          simp only [hpar1, show ¬((0 : ℕ) = 1) by omega, ↓reduceIte] at hc0_ne
          have hR0 : Ru.coeff 0 = Au.coeff 0 := by
            simp [Ru, hpar1, coeff_sub, mul_assoc, coeff_C_mul, mul_comm X]
          rw [hR0]; exact hc0_ne
        · have hpar1 : (n' + 1) % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte]; simpa [hpar1] using hc0_ne
      obtain ⟨β_tail, hlen_t, hne_t, hB_eq, hR_eq⟩ :=
        ih (by omega) Bu Ru
          (by intro j hj; exact hdegB j (by omega))
          (by intro j hj; exact hdegR j (by omega))
          (by rw [show (n' - 1) / 2 = m - 1 by omega]; exact hRlc_ne)
          hc0'_ne hh'0_ne hH1' hH2'
      clear hQ0 hP0 hQ0_ne hconv0 hdegR hrev_Ru hf_conv hRlc_eq hf0_ne hRlc_ne hm'_eq hdegR_eq hR0_ne hfh' hh'0_mul hh'0_ne hfg_conv hH1' hH2' hc0'_ne hdegA hdegB hlcB hc0_ne hh0 hH1 hH2
      refine ⟨β1 :: β_tail, by simp [hlen_t], fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact hβ1_ne
        · exact hne_t b hmem, ?_, ?_⟩
      · have hpar_flip1 : 1 - n' % 2 = (n' + 1) % 2 := by omega
        have hpar_flip2 : n' % 2 = 1 - (n' + 1) % 2 := by omega
        rw [hc0_eq, hpar_flip1] at hR_eq
        rw [hc0_eq, hpar_flip2] at hB_eq
        have hP00 : prodM (β1 :: β_tail) 0 0 = C β1 * X * prodM β_tail 0 0 + prodM β_tail 1 0 := by
          simp [prodM_cons, matM, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hP00, mul_add]
        have h1 : expandEvenOdd ((n' + 1) % 2) Au =
            C β1 * X * expandEvenOdd (1 - (n' + 1) % 2) Bu + expandEvenOdd ((n' + 1) % 2) Ru := by
          linear_combination hrem_poly
        rw [h1, hB_eq, hR_eq]; ring
      · have hpar_flip2 : n' % 2 = 1 - (n' + 1) % 2 := by omega
        rw [hc0_eq, hpar_flip2] at hB_eq
        have hP10 : prodM (β1 :: β_tail) 1 0 = prodM β_tail 0 0 := by
          simp [prodM_cons, matM, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hP10]; exact hB_eq

/-- **Stieltjes–Hankel Equivalence (Odd `n = 2m + 1`)** with exact indices
`h_0 ≠ 0`, `H_k^{(1)} ≠ 0` (`1 ≤ k ≤ m`), `H_k^{(2)} ≠ 0` (`1 ≤ k ≤ m - 1`). -/
theorem stieltjes_hankel_odd {m : ℕ} (hm : 1 ≤ m) (Au Bu : F[X])
    (hdegA : ∀ j > m, Au.coeff j = 0) (hdegB : ∀ j > m, Bu.coeff j = 0)
    (hlcB : Bu.coeff m = 1) (hB0 : Bu.coeff 0 = 1)
    (hh0 : seriesDivUnit (revPoly m Au) (revPoly m Bu) 0 ≠ 0)
    (hH1 : ∀ k, 1 ≤ k → k ≤ m → hankelDet (seriesDivUnit (revPoly m Au) (revPoly m Bu)) 1 k ≠ 0)
    (hH2 : ∀ k, 1 ≤ k → k ≤ m - 1 → hankelDet (seriesDivUnit (revPoly m Au) (revPoly m Bu)) 2 k ≠ 0) :
    ∃ β : List F, β.length = 2 * m + 1 ∧ (∀ b ∈ β, b ≠ 0) ∧
      expandEvenOdd 1 Au = prodM β 0 0 ∧ expandEvenOdd 0 Bu = prodM β 1 0 := by
  have hQ0 : (revPoly m Bu).coeff 0 = 1 := by simp [revPoly_coeff, hlcB]
  have hser : seriesDivField (revPoly ((2 * m + 1) / 2) Au) (revPoly ((2 * m + 1 - 1) / 2) Bu) =
      seriesDivUnit (revPoly m Au) (revPoly m Bu) := by
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 - 1) / 2 = m := by omega
    rw [h1, h2, seriesDivField_eq_unit hQ0]
  obtain ⟨β, hlen, hne, hA, hB⟩ :=
    stieltjes_hankel_general (2 * m + 1) (by omega) Au Bu
      (by intro j hj; exact hdegA j (by omega))
      (by intro j hj; exact hdegB j (by omega))
      (by rw [show (2 * m + 1 - 1) / 2 = m by omega, hlcB]; exact one_ne_zero)
      (by simp [show (2 * m + 1) % 2 = 1 by omega, hB0])
      (by rw [hser]; exact hh0)
      (by intro k hk1 hk2; rw [hser]; exact hH1 k hk1 (by omega))
      (by intro k hk1 hk2; rw [hser]; exact hH2 k hk1 (by omega))
  simp only [show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte, hB0, map_one, one_mul, Nat.sub_self] at hA hB
  exact ⟨β, hlen, hne, hA, hB⟩

/-- **Stieltjes–Hankel Equivalence (Even `n = 2m`)** with exact indices
`h_0 ≠ 0`, `H_k^{(1)} ≠ 0` (`1 ≤ k ≤ m - 1`), `H_k^{(2)} ≠ 0` (`1 ≤ k ≤ m - 1`). -/
theorem stieltjes_hankel_even {m : ℕ} (hm : 2 ≤ m) (Au Bu : F[X])
    (hdegA : ∀ j > m, Au.coeff j = 0) (hdegB : ∀ j > m - 1, Bu.coeff j = 0)
    (hlcB : Bu.coeff (m - 1) = 1) (hA0 : Au.coeff 0 = 1)
    (hh0 : seriesDivUnit (revPoly m Au) (revPoly (m - 1) Bu) 0 ≠ 0)
    (hH1 : ∀ k, 1 ≤ k → k ≤ m - 1 → hankelDet (seriesDivUnit (revPoly m Au) (revPoly (m - 1) Bu)) 1 k ≠ 0)
    (hH2 : ∀ k, 1 ≤ k → k ≤ m - 1 → hankelDet (seriesDivUnit (revPoly m Au) (revPoly (m - 1) Bu)) 2 k ≠ 0) :
    ∃ β : List F, β.length = 2 * m ∧ (∀ b ∈ β, b ≠ 0) ∧
      expandEvenOdd 0 Au = prodM β 0 0 ∧ expandEvenOdd 1 Bu = prodM β 1 0 := by
  have hQ0 : (revPoly (m - 1) Bu).coeff 0 = 1 := by simp [revPoly_coeff, hlcB]
  have hser : seriesDivField (revPoly ((2 * m) / 2) Au) (revPoly ((2 * m - 1) / 2) Bu) =
      seriesDivUnit (revPoly m Au) (revPoly (m - 1) Bu) := by
    have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m - 1) / 2 = m - 1 := by omega
    rw [h1, h2, seriesDivField_eq_unit hQ0]
  obtain ⟨β, hlen, hne, hA, hB⟩ :=
    stieltjes_hankel_general (2 * m) (by omega) Au Bu
      (by intro j hj; exact hdegA j (by omega))
      (by intro j hj; exact hdegB j (by omega))
      (by rw [show (2 * m - 1) / 2 = m - 1 by omega, hlcB]; exact one_ne_zero)
      (by simp [show (2 * m) % 2 = 0 by omega, hA0])
      (by rw [hser]; exact hh0)
      (by intro k hk1 hk2; rw [hser]; exact hH1 k hk1 (by omega))
      (by intro k hk1 hk2; rw [hser]; exact hH2 k hk1 (by omega))
  simp only [show (2 * m) % 2 = 0 by omega, show ¬((0 : ℕ) = 1) by omega, ↓reduceIte,
    hA0, map_one, one_mul, Nat.sub_zero] at hA hB
  exact ⟨β, hlen, hne, hA, hB⟩

end StieltjesHankel

section BinomialHankel

/-- Taylor sequence of `(1 + w)^{-N}` in `ℤ`: `h_j = (-1)^j C(N - 1 + j, N - 1)`. -/
def binomNegSeq (N : ℕ) (j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (Nat.choose (N - 1 + j) (N - 1) : ℤ)

/-- `seriesDivUnit 1 ((1 + X)^N) = binomNegSeq N` in `ℤ`. -/
lemma seriesDivUnit_one_pow (N : ℕ) (hN : 1 ≤ N) :
    seriesDivUnit (1 : ℤ[X]) ((1 + X) ^ N) = binomNegSeq N := by
  symm
  have hQ0 : ((1 + X : ℤ[X]) ^ N).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]; simp
  apply eq_seriesDivUnit_of_conv hQ0
  have hpow_coeff : ∀ (M i : ℕ), ((1 + X : ℤ[X]) ^ M).coeff i = (Nat.choose M i : ℤ) := by
    intro M
    induction M with
    | zero => intro i; cases i <;> simp [coeff_one]
    | succ M ih =>
      intro i
      rw [pow_succ, mul_add, mul_one, coeff_add]
      cases i with
      | zero => simp [coeff_mul_X_zero, ih 0]
      | succ i' =>
        rw [coeff_mul_X, ih (i' + 1), ih i', Nat.choose_succ_succ, Nat.cast_add, add_comm]
  intro j
  simp only [hpow_coeff, coeff_one]
  suffices hgen : ∀ (M : ℕ) (hM : 1 ≤ M) (j : ℕ),
      ∑ i ∈ Finset.range (j + 1), (Nat.choose M i : ℤ) * binomNegSeq M (j - i) =
        if j = 0 then 1 else 0 from hgen N hN j
  intro M hM
  induction M with
  | zero => omega
  | succ M' ih =>
    intro j
    by_cases hM0 : M' = 0
    · subst hM0
      cases j with
      | zero => simp [binomNegSeq]
      | succ j' =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ x ∈ Finset.range j',
            (Nat.choose 1 (x + 1 + 1) : ℤ) * binomNegSeq 1 (j' + 1 - (x + 1 + 1)) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        rw [htail, zero_add]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
          show j' + 1 - 1 = j' by omega, binomNegSeq, Nat.sub_self,
          Nat.cast_one, mul_one, one_mul, pow_succ, show j' + 1 ≠ 0 by omega, ↓reduceIte]
        ring
    · have hhockey : ∀ k, binomNegSeq (M' + 1) k =
          ∑ r ∈ Finset.range (k + 1), binomNegSeq 1 (k - r) * binomNegSeq M' r := by
        intro k
        induction k with
        | zero => simp [binomNegSeq]
        | succ k' ihk =>
          rw [Finset.sum_range_succ]
          have hshift : ∑ r ∈ Finset.range (k' + 1), binomNegSeq 1 (k' + 1 - r) * binomNegSeq M' r =
              (-1) * ∑ r ∈ Finset.range (k' + 1), binomNegSeq 1 (k' - r) * binomNegSeq M' r := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r hr
            have hr' := Finset.mem_range.mp hr
            simp only [binomNegSeq, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
            rw [show k' + 1 - r = (k' - r) + 1 by omega, pow_succ]; ring
          rw [hshift, ← ihk]
          simp only [binomNegSeq, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
            pow_zero, one_mul, Nat.add_sub_cancel]
          have hpas : Nat.choose (M' + (k' + 1)) M' =
              Nat.choose (M' + k') M' + Nat.choose (M' - 1 + (k' + 1)) (M' - 1) := by
            have h1 : M' + (k' + 1) = (M' + k') + 1 := by omega
            have h2 : M' = (M' - 1) + 1 := by omega
            have h3 : M' - 1 + (k' + 1) = M' + k' := by omega
            have h4 : (M' - 1).succ = M' := by omega
            rw [h1, h3]; conv_lhs => rw [h2]
            rw [Nat.choose_succ_succ, ← h2, h4, add_comm]
          rw [hpas, Nat.cast_add, pow_succ]; ring
      have hhockey' : ∀ k, binomNegSeq (M' + 1) k =
          ∑ r ∈ Finset.range (k + 1), binomNegSeq 1 r * binomNegSeq M' (k - r) := by
        intro k
        rw [hhockey k]
        apply Finset.sum_bij (fun r _ => k - r)
        · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
        · intro r₁ hr₁ r₂ hr₂ hEq
          have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂; omega
        · intro r hr; have hr' := Finset.mem_range.mp hr
          exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr; have hr' := Finset.mem_range.mp hr
          rw [show k - (k - r) = r by omega]
      have hpas_sum : ∀ i, (Nat.choose (M' + 1) i : ℤ) =
          ∑ b ∈ Finset.range (i + 1), (Nat.choose M' b : ℤ) * (Nat.choose 1 (i - b) : ℤ) := by
        intro i
        cases i with
        | zero => simp
        | succ i' =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have htail : ∑ x ∈ Finset.range i',
              (Nat.choose M' x : ℤ) * (Nat.choose 1 (i' + 1 - x) : ℤ) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hx' := Finset.mem_range.mp hx
            rw [Nat.choose_eq_zero_of_lt (show 1 < i' + 1 - x by omega)]; simp
          rw [htail, zero_add]
          simp only [Nat.sub_self, Nat.choose_zero_right, show i' + 1 - i' = 1 by omega,
            Nat.choose_one_right, Nat.cast_one, mul_one]
          rw [Nat.choose_succ_succ, Nat.cast_add]
      have hbase1 : ∀ k, ∑ i ∈ Finset.range (k + 1), (Nat.choose 1 i : ℤ) * binomNegSeq 1 (k - i) =
          if k = 0 then 1 else 0 := by
        intro k
        cases k with
        | zero => simp [binomNegSeq]
        | succ k' =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have htail : ∑ x ∈ Finset.range k',
              (Nat.choose 1 (x + 1 + 1) : ℤ) * binomNegSeq 1 (k' + 1 - (x + 1 + 1)) = 0 := by
            apply Finset.sum_eq_zero; intro x _
            rw [Nat.choose_eq_zero_of_lt (show 1 < x + 1 + 1 by omega)]; simp
          rw [htail, zero_add]
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
            show k' + 1 - 1 = k' by omega, binomNegSeq, Nat.sub_self,
            Nat.cast_one, mul_one, one_mul, pow_succ, show k' + 1 ≠ 0 by omega, ↓reduceIte]
          ring
      have hinner : ∀ k, ∑ i ∈ Finset.range (k + 1), (Nat.choose (M' + 1) i : ℤ) * binomNegSeq 1 (k - i) =
          (Nat.choose M' k : ℤ) := by
        intro k
        simp_rw [hpas_sum]
        rw [← cauchy_conv_assoc (fun b => (Nat.choose M' b : ℤ)) (fun r => (Nat.choose 1 r : ℤ)) (binomNegSeq 1) k]
        simp_rw [hbase1]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b hb hne; have hb' := Finset.mem_range.mp hb
          rw [if_neg (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      calc ∑ i ∈ Finset.range (j + 1), (Nat.choose (M' + 1) i : ℤ) * binomNegSeq (M' + 1) (j - i)
          = ∑ i ∈ Finset.range (j + 1), (Nat.choose (M' + 1) i : ℤ) *
              (∑ r ∈ Finset.range (j - i + 1), binomNegSeq 1 r * binomNegSeq M' (j - i - r)) := by
            apply Finset.sum_congr rfl; intro i _; rw [hhockey']
        _ = ∑ k ∈ Finset.range (j + 1),
              (∑ i ∈ Finset.range (k + 1), (Nat.choose (M' + 1) i : ℤ) * binomNegSeq 1 (k - i)) *
              binomNegSeq M' (j - k) := cauchy_conv_assoc _ _ _ j
        _ = ∑ k ∈ Finset.range (j + 1), (Nat.choose M' k : ℤ) * binomNegSeq M' (j - k) := by
            apply Finset.sum_congr rfl; intro k _; rw [hinner k]
        _ = if j = 0 then 1 else 0 := ih (by omega) j

/-- Forward-difference binomial identity:
`∑_{s=0}^j (-1)^{j - s} C(j, s) C(a + s, b) = C(a, b - j)` for `j ≤ b`. -/
lemma binom_forward_diff :
    ∀ (j a b : ℕ), j ≤ b →
      ∑ s ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - s) * (Nat.choose j s : ℚ) *
        (Nat.choose (a + s) b : ℚ) = (Nat.choose a (b - j) : ℚ) := by
  intro j
  induction j with
  | zero => intro a b _; simp
  | succ j ih =>
    intro a b hjb
    have hsplit : ∑ s ∈ Finset.range (j + 2), (-1 : ℚ) ^ (j + 1 - s) * (Nat.choose (j + 1) s : ℚ) *
        (Nat.choose (a + s) b : ℚ) =
        ∑ s ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - s) * (Nat.choose j s : ℚ) *
          ((Nat.choose (a + 1 + s) b : ℚ) - (Nat.choose (a + s) b : ℚ)) := by
      have h1 : ∑ s ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - s) * (Nat.choose j s : ℚ) *
          (Nat.choose (a + 1 + s) b : ℚ) =
          ∑ s ∈ Finset.range (j + 2),
            (if 1 ≤ s then (-1 : ℚ) ^ (j + 1 - s) * (Nat.choose j (s - 1) : ℚ) * (Nat.choose (a + s) b : ℚ) else 0) := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [show ¬(1 ≤ (0 : ℕ)) by omega, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro s _
        simp only [show 1 ≤ s + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [show j + 1 - (s + 1) = j - s by omega, show a + (s + 1) = a + 1 + s by omega]
      have h2 : ∑ s ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - s) * (Nat.choose j s : ℚ) *
          (Nat.choose (a + s) b : ℚ) =
          ∑ s ∈ Finset.range (j + 2),
            (if s ≤ j then (-1 : ℚ) ^ (j - s) * (Nat.choose j s : ℚ) * (Nat.choose (a + s) b : ℚ) else 0) := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [show ¬(j + 1 ≤ j) by omega, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro s hs
        rw [if_pos (by have := Finset.mem_range.mp hs; omega)]
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro s hs
      have hs' := Finset.mem_range.mp hs
      cases s with
      | zero =>
        simp only [show ¬(1 ≤ (0 : ℕ)) by omega, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right,
          Nat.sub_zero, pow_succ]
        ring
      | succ s' =>
        by_cases htop : s' + 1 = j + 1
        · have hsj : s' = j := by omega
          rw [hsj]
          simp only [show 1 ≤ j + 1 by omega, show ¬(j + 1 ≤ j) by omega, ↓reduceIte,
            Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self, pow_zero, sub_zero]
        · have hle : s' + 1 ≤ j := by omega
          simp only [show 1 ≤ s' + 1 by omega, hle, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.choose_succ_succ, Nat.cast_add, show j + 1 - (s' + 1) = j - s' by omega,
              show j - s' = (j - (s' + 1)) + 1 by omega, pow_succ]
          ring
    rw [hsplit]
    have hpas : ∀ s, (Nat.choose (a + 1 + s) b : ℚ) - (Nat.choose (a + s) b : ℚ) =
        (Nat.choose (a + s) (b - 1) : ℚ) := by
      intro s
      have h1 : a + 1 + s = (a + s) + 1 := by omega
      have h2 : (b - 1) + 1 = b := by omega
      have h3 : Nat.choose (a + s + 1) b = Nat.choose (a + s) (b - 1) + Nat.choose (a + s) b := by
        rw [← h2, Nat.choose_succ_succ]; simp
      rw [h1, h3, Nat.cast_add]; ring
    simp_rw [hpas]
    rw [ih a (b - 1) (by omega), show b - 1 - j = b - (j + 1) by omega]

/-- Monic falling-factorial polynomial `∏_{t < d} (X + (r + k - 1 - t))` of degree `d`. -/
noncomputable def fallPoly (r k d : ℕ) : ℚ[X] :=
  ∏ t ∈ Finset.range d, (X + C ((r + k - 1 - t : ℕ) : ℚ))

lemma fallPoly_monic (r k d : ℕ) : (fallPoly r k d).Monic := by
  unfold fallPoly
  exact Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C _)

lemma fallPoly_natDegree (r k d : ℕ) : (fallPoly r k d).natDegree = d := by
  unfold fallPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma fallPoly_eval (r k d i : ℕ) (hd : d ≤ k - 1) (hk : 1 ≤ k) :
    (fallPoly r k d).eval (i : ℚ) =
      ((r + k - 1 + i).factorial : ℚ) / ((r + k - 1 + i - d).factorial : ℚ) := by
  unfold fallPoly
  rw [Polynomial.eval_prod]
  induction d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.sub_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  | succ d ih =>
    rw [Finset.prod_range_succ, ih (by omega), Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
    have hfac : ((r + k - 1 + i - d).factorial : ℚ) =
        ((r + k - 1 + i - d : ℕ) : ℚ) * ((r + k - 1 + i - (d + 1)).factorial : ℚ) := by
      have hsub : r + k - 1 + i - d = (r + k - 1 + i - (d + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub]
    have hsum : (i : ℚ) + ((r + k - 1 - d : ℕ) : ℚ) = ((r + k - 1 + i - d : ℕ) : ℚ) := by
      norm_cast; omega
    have hne0 : ((r + k - 1 + i - d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show r + k - 1 + i - d ≠ 0 by omega)
    have hne1 : ((r + k - 1 + i - d).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((r + k - 1 + i - (d + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsum, hfac]
    field_simp [hne0, hne1, hne2]

/-- Vandermonde determinant of `(0, 1, ..., k - 1)` equals `∏_{i=0}^{k-1} i!`. -/
lemma det_vandermonde_nat (k : ℕ) :
    (Matrix.vandermonde (fun i : Fin k => (i.1 : ℚ))).det =
      ∏ i ∈ Finset.range k, (i.factorial : ℚ) := by
  rw [Matrix.det_vandermonde]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- Split `∏_{i < j < k + 1} (j - i)` into `(j < k)` and `(j = k)`!
    have hsplit : ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, ((j.1 : ℚ) - (i.1 : ℚ)) =
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j.1 : ℚ) - (i.1 : ℚ))) *
        (∏ i : Fin k, ((k : ℚ) - (i.1 : ℚ))) := by
      rw [Fin.prod_univ_castSucc]
      have hlast : (∏ j ∈ Finset.Ioi (Fin.last k), ((j.1 : ℚ) - ((Fin.last k).1 : ℚ))) = 1 := by
        have : Finset.Ioi (Fin.last k) = ∅ := by
          ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
          exact Fin.le_last j
        rw [this, Finset.prod_empty]
      rw [hlast, mul_one, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      -- Split `Ioi i.castSucc` into `{Fin.last k}` and `Ioi i` mapped by `Fin.castSucc`!
      have hIoi : Finset.Ioi i.castSucc =
          insert (Fin.last k) ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          by_cases hlast : j = Fin.last k
          · exact Or.inl hlast
          · refine Or.inr ⟨⟨j.1, by have := j.2; have : j.1 ≠ k := fun h => hlast (Fin.ext h); omega⟩, ?_, ?_⟩
            · exact Fin.mk_lt_mk.mpr hj
            · ext; rfl
        · rintro (rfl | ⟨j', hj', rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact Fin.castSucc_lt_castSucc_iff.mpr hj'
      have hnotmem : Fin.last k ∉ (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro j' _ h; exact (Fin.castSucc_lt_last j').ne h
      rw [hIoi, Finset.prod_insert hnotmem, Finset.prod_map]
      simp [mul_comm]
    rw [hsplit]
    congr 1
    -- `∏ i : Fin k, (k - i) = k!`
    have hfac : ∏ i : Fin k, ((k : ℚ) - (i.1 : ℚ)) = (k.factorial : ℚ) := by
      have h1 : ∏ i : Fin k, ((k : ℚ) - (i.1 : ℚ)) = ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℚ) := by
        rw [← Fin.prod_univ_eq_prod_range]
        apply Finset.prod_congr rfl; intro i _
        rw [Nat.cast_sub (Nat.le_of_lt i.2)]
      rw [h1]
      have h2 : ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℚ) = ∏ t ∈ Finset.range k, ((t + 1 : ℕ) : ℚ) := by
        apply Finset.prod_bij (fun i _ => k - 1 - i)
        · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
        · intro i₁ hi₁ i₂ hi₂ hEq
          have h1' := Finset.mem_range.mp hi₁; have h2' := Finset.mem_range.mp hi₂; omega
        · intro t ht; have ht' := Finset.mem_range.mp ht
          exact ⟨k - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi; have hi' := Finset.mem_range.mp hi; congr 1; omega
      rw [h2]
      clear h1 h2 hsplit ih
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, Nat.cast_mul, mul_comm]
    exact hfac

/-- **Exact Binomial Hankel Determinant Product Formula (`binomial_hankel_det`)**:
For every `N ≥ 1`, `r : ℕ`, and `1 ≤ k ≤ N`, in `ℚ`:
`H_k^{(r)}((1+w)^{-N}) * ∏_{i=0}^{k-1} ((N-1-i)! * (r+k-1+i)!)`
`= (-1)^{k r + k(k-1)/2} * ∏_{i=0}^{k-1} ((N-1+r+i)! * i!)`. -/
theorem binomial_hankel_det {N r k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ((hankelDet (binomNegSeq N) r k : ℤ) : ℚ) *
      (∏ i ∈ Finset.range k, (((N - 1 - i).factorial : ℚ) * ((r + k - 1 + i).factorial : ℚ))) =
    (-1 : ℚ) ^ (k * r + k * (k - 1) / 2) *
      (∏ i ∈ Finset.range k, (((N - 1 + r + i).factorial : ℚ) * (i.factorial : ℚ))) := by
  have hcast : ((hankelDet (binomNegSeq N) r k : ℤ) : ℚ) =
      hankelDet (fun j => (binomNegSeq N j : ℚ)) r k := by
    simpa using map_hankelDet (Int.castRingHom ℚ) (binomNegSeq N) r k
  rw [hcast]
  let B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => (Nat.choose (N - 1 + r + i.1 + j.1) (N - 1) : ℚ)
  have hsign : hankelDet (fun j => (binomNegSeq N j : ℚ)) r k = (-1 : ℚ) ^ (k * r) * B.det := by
    let D1 : Matrix (Fin k) (Fin k) ℚ := Matrix.diagonal fun i => (-1 : ℚ) ^ (r + i.1)
    let D2 : Matrix (Fin k) (Fin k) ℚ := Matrix.diagonal fun j => (-1 : ℚ) ^ j.1
    have hM : hankelMat (fun j => (binomNegSeq N j : ℚ)) r k = D1 * B * D2 := by
      ext i j
      simp only [hankelMat, D1, D2, B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        binomNegSeq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]; rw [pow_add, pow_add]; ring
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold hankelDet
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod : (∏ i : Fin k, (-1 : ℚ) ^ (r + i.1)) * (∏ j : Fin k, (-1 : ℚ) ^ j.1) = (-1 : ℚ) ^ (k * r) := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ i : Fin k, (-1 : ℚ) ^ (r + i.1) * (-1 : ℚ) ^ i.1
          = ∏ i : Fin k, (-1 : ℚ) ^ r := by
            apply Finset.prod_congr rfl; intro i _
            rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        _ = (-1 : ℚ) ^ (k * r) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    calc (∏ i : Fin k, (-1 : ℚ) ^ (r + i.1)) * B.det * (∏ j : Fin k, (-1 : ℚ) ^ j.1)
        = ((∏ i : Fin k, (-1 : ℚ) ^ (r + i.1)) * (∏ j : Fin k, (-1 : ℚ) ^ j.1)) * B.det := by ring
      _ = (-1 : ℚ) ^ (k * r) * B.det := by rw [hprod]
  rw [hsign]
  -- Step 2: column forward differences `B * Cmat = BC`
  let Cmat : Matrix (Fin k) (Fin k) ℚ :=
    Matrix.of fun s j => if s ≤ j then (-1 : ℚ) ^ (j.1 - s.1) * (Nat.choose j.1 s.1 : ℚ) else 0
  have hdetC : Cmat.det = 1 := by
    have hut : Cmat.BlockTriangular id := by
      intro s j hlt; simp [Cmat, not_le.mpr (show j < s from hlt)]
    rw [Matrix.det_of_upperTriangular hut]
    apply Finset.prod_eq_one; intro j _; simp [Cmat]
  let BC : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => (Nat.choose (N - 1 + r + i.1) (N - 1 - j.1) : ℚ)
  have hBC : B * Cmat = BC := by
    ext i j
    simp only [Matrix.mul_apply, B, Cmat, BC, Matrix.of_apply]
    have hfilt : ∑ s : Fin k, (Nat.choose (N - 1 + r + i.1 + s.1) (N - 1) : ℚ) *
        (if s ≤ j then (-1 : ℚ) ^ (j.1 - s.1) * (Nat.choose j.1 s.1 : ℚ) else 0) =
        ∑ s ∈ Finset.range (j.1 + 1), (-1 : ℚ) ^ (j.1 - s) * (Nat.choose j.1 s : ℚ) *
          (Nat.choose (N - 1 + r + i.1 + s) (N - 1) : ℚ) := by
      have hf : ∑ s : Fin k, (Nat.choose (N - 1 + r + i.1 + s.1) (N - 1) : ℚ) *
          (if s ≤ j then (-1 : ℚ) ^ (j.1 - s.1) * (Nat.choose j.1 s.1 : ℚ) else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin k => s ≤ j),
            (-1 : ℚ) ^ (j.1 - s.1) * (Nat.choose j.1 s.1 : ℚ) * (Nat.choose (N - 1 + r + i.1 + s.1) (N - 1) : ℚ) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
        split_ifs <;> ring
      rw [hf]
      apply Finset.sum_bij (fun s _ => s.1)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_range.mpr (by omega)
      · intro s₁ _ s₂ _ hEq; exact Fin.ext hEq
      · intro s hs; have hs' := Finset.mem_range.mp hs
        exact ⟨⟨s, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.mk_le_mk.mpr (by omega), rfl⟩
      · intro _ _; rfl
    rw [hfilt]
    exact binom_forward_diff j.1 (N - 1 + r + i.1) (N - 1) (by omega)
  -- Step 3: multiply on right by `antiId ℚ k` (reversing columns) and factor via Vandermonde `V * U`!
  let DR : Matrix (Fin k) (Fin k) ℚ :=
    Matrix.diagonal fun i => ((N - 1 + r + i.1).factorial : ℚ) / ((r + k - 1 + i.1).factorial : ℚ)
  let DC : Matrix (Fin k) (Fin k) ℚ :=
    Matrix.diagonal fun d => (1 : ℚ) / ((N - 1 - (k - 1 - d.1)).factorial : ℚ)
  let V : Matrix (Fin k) (Fin k) ℚ := Matrix.vandermonde fun i : Fin k => (i.1 : ℚ)
  let U : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun c d => (fallPoly r k d.1).coeff c.1
  have hdetU : U.det = 1 := by
    have hut : U.BlockTriangular id := by
      intro c d hlt
      simp only [U, Matrix.of_apply]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [fallPoly_natDegree]; exact hlt
    rw [Matrix.det_of_upperTriangular hut]
    apply Finset.prod_eq_one; intro d _
    simp only [U, Matrix.of_apply]
    have hmon := fallPoly_monic r k d.1
    rw [Polynomial.Monic, Polynomial.leadingCoeff, fallPoly_natDegree] at hmon
    exact hmon
  have hVU : ∀ (i d : Fin k), (V * U) i d = (fallPoly r k d.1).eval (i.1 : ℚ) := by
    intro i d
    simp only [Matrix.mul_apply, V, U, Matrix.vandermonde_apply, Matrix.of_apply]
    rw [Polynomial.eval_eq_sum_range' (n := k) (by rw [fallPoly_natDegree]; exact d.2)]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro c _; ring
  have hfact : BC * antiId ℚ k = DR * (V * U) * DC := by
    ext i d
    have hLHS : (BC * antiId ℚ k) i d = (Nat.choose (N - 1 + r + i.1) (N - 1 - (k - 1 - d.1)) : ℚ) := by
      simp only [Matrix.mul_apply, BC, antiId, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨k - 1 - d.1, by omega⟩]
      · simp [show k - 1 - d.1 + d.1 + 1 = k by omega]
      · intro j _ hj; rw [if_neg]; · simp
        intro h; apply hj; ext; simp; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRHS : (DR * (V * U) * DC) i d =
        (((N - 1 + r + i.1).factorial : ℚ) / ((r + k - 1 + i.1).factorial : ℚ)) *
        ((fallPoly r k d.1).eval (i.1 : ℚ)) *
        ((1 : ℚ) / ((N - 1 - (k - 1 - d.1)).factorial : ℚ)) := by
      simp only [Matrix.mul_apply, DR, DC, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single d]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · have hVU' := hVU i d
          simp only [Matrix.mul_apply] at hVU'
          simp only [↓reduceIte, hVU']
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS, hRHS, fallPoly_eval r k d.1 i.1 (by omega) hk1]
    -- Compare `C(a, b) = a! / (b! * (a - b)!)` where `a = N - 1 + r + i`, `b = N - 1 - (k - 1 - d)`, `a - b = r + k - 1 + i - d`!
    have hle : N - 1 - (k - 1 - d.1) ≤ N - 1 + r + i.1 := by omega
    have hsub : N - 1 + r + i.1 - (N - 1 - (k - 1 - d.1)) = r + k - 1 + i.1 - d.1 := by omega
    have hch := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hch
    have hchQ : (Nat.choose (N - 1 + r + i.1) (N - 1 - (k - 1 - d.1)) : ℚ) *
        ((N - 1 - (k - 1 - d.1)).factorial : ℚ) * ((r + k - 1 + i.1 - d.1).factorial : ℚ) =
        ((N - 1 + r + i.1).factorial : ℚ) := by exact_mod_cast hch
    have hf1 : ((r + k - 1 + i.1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((r + k - 1 + i.1 - d.1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((N - 1 - (k - 1 - d.1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2, hf3]
    linear_combination hchQ
  -- Take determinants of `B * Cmat * antiId = DR * (V * U) * DC`!
  have hdet_eq := congrArg Matrix.det hfact
  rw [← hBC, Matrix.det_mul, Matrix.det_mul, hdetC, mul_one, det_antiId ℚ k,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdetU, mul_one,
      Matrix.det_diagonal, Matrix.det_diagonal, det_vandermonde_nat k] at hdet_eq
  -- Clear the denominators in `DR` and `DC`!
  have hprod_DR : ∏ i : Fin k, (((N - 1 + r + i.1).factorial : ℚ) / ((r + k - 1 + i.1).factorial : ℚ)) =
      (∏ i ∈ Finset.range k, ((N - 1 + r + i).factorial : ℚ)) /
      (∏ i ∈ Finset.range k, ((r + k - 1 + i).factorial : ℚ)) := by
    rw [Finset.prod_div_distrib,
      Fin.prod_univ_eq_prod_range (fun i => ((N - 1 + r + i).factorial : ℚ)),
      Fin.prod_univ_eq_prod_range (fun i => ((r + k - 1 + i).factorial : ℚ))]
  have hprod_DC : ∏ d : Fin k, ((1 : ℚ) / ((N - 1 - (k - 1 - d.1)).factorial : ℚ)) =
      (1 : ℚ) / (∏ i ∈ Finset.range k, ((N - 1 - i).factorial : ℚ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun d => ((N - 1 - (k - 1 - d)).factorial : ℚ))]
    apply Finset.prod_bij (fun d _ => k - 1 - d)
    · intro d hd; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega)
    · intro d₁ hd₁ d₂ hd₂ hEq
      have h1 := Finset.mem_range.mp hd₁; have h2 := Finset.mem_range.mp hd₂; omega
    · intro i hi; have hi' := Finset.mem_range.mp hi
      exact ⟨k - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hprod_DR, hprod_DC] at hdet_eq
  have hden1 : (∏ i ∈ Finset.range k, ((r + k - 1 + i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hden2 : (∏ i ∈ Finset.range k, ((N - 1 - i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hsign_sq : (-1 : ℚ) ^ (k * (k - 1) / 2) * (-1 : ℚ) ^ (k * (k - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hBdet : B.det *
      (∏ i ∈ Finset.range k, (((N - 1 - i).factorial : ℚ) * ((r + k - 1 + i).factorial : ℚ))) =
      (-1 : ℚ) ^ (k * (k - 1) / 2) *
      (∏ i ∈ Finset.range k, (((N - 1 + r + i).factorial : ℚ) * (i.factorial : ℚ))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    set s : ℚ := (-1 : ℚ) ^ (k * (k - 1) / 2)
    set d1 : ℚ := ∏ i ∈ Finset.range k, ((r + k - 1 + i).factorial : ℚ)
    set d2 : ℚ := ∏ i ∈ Finset.range k, ((N - 1 - i).factorial : ℚ)
    set n1 : ℚ := ∏ i ∈ Finset.range k, ((N - 1 + r + i).factorial : ℚ)
    set n2 : ℚ := ∏ i ∈ Finset.range k, (i.factorial : ℚ)
    have hmul : B.det * s * (d2 * d1) = n1 * n2 := by
      rw [hdet_eq]; field_simp [hden1, hden2]
    calc B.det * (d2 * d1) = s * (B.det * s * (d2 * d1)) := by
          linear_combination -(B.det * (d2 * d1)) * hsign_sq
      _ = s * (n1 * n2) := by rw [hmul]
  rw [pow_add]
  calc (-1 : ℚ) ^ (k * r) * B.det *
        ∏ i ∈ Finset.range k, (((N - 1 - i).factorial : ℚ) * ((r + k - 1 + i).factorial : ℚ))
      = (-1 : ℚ) ^ (k * r) * (B.det *
          ∏ i ∈ Finset.range k, (((N - 1 - i).factorial : ℚ) * ((r + k - 1 + i).factorial : ℚ))) := by ring
    _ = (-1 : ℚ) ^ (k * r) * ((-1 : ℚ) ^ (k * (k - 1) / 2) *
          ∏ i ∈ Finset.range k, (((N - 1 + r + i).factorial : ℚ) * (i.factorial : ℚ))) := by rw [hBdet]
    _ = (-1 : ℚ) ^ (k * r) * (-1 : ℚ) ^ (k * (k - 1) / 2) *
          ∏ i ∈ Finset.range k, (((N - 1 + r + i).factorial : ℚ) * (i.factorial : ℚ)) := by ring

/-- **Nonvanishing of `H_k^{(r)}((1+w)^{-N})` in Char `0` and Every Prime `p > N + r + k - 2`**! -/
theorem binomial_hankel_det_ne_zero {F : Type*} [Field F]
    {N r k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hchar : CharZero F ∨ ∃ p : ℕ, Nat.Prime p ∧ CharP F p ∧ N + r + k - 2 < p) :
    ((hankelDet (binomNegSeq N) r k : ℤ) : F) ≠ 0 := by
  have hQ := binomial_hankel_det (r := r) hN hk1 hkN
  let den : ℕ := ∏ i ∈ Finset.range k, ((N - 1 - i).factorial * (r + k - 1 + i).factorial)
  let num : ℕ := ∏ i ∈ Finset.range k, ((N - 1 + r + i).factorial * i.factorial)
  have hZ : hankelDet (binomNegSeq N) r k * (den : ℤ) =
      (-1 : ℤ) ^ (k * r + k * (k - 1) / 2) * (num : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast [den, num]
    exact hQ
  intro h0
  have hcastF := congrArg (Int.cast (R := F)) hZ
  push_cast [h0] at hcastF
  simp only [zero_mul] at hcastF
  have hnumF : (num : F) = 0 := by
    have hpm : ((-1 : F) ^ (k * r + k * (k - 1) / 2)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_eq_zero.mp hcastF.symm).resolve_left hpm
  rcases hchar with hcz | ⟨p, hp, hcp, hlt⟩
  · have hnum_pos : 0 < num :=
      Finset.prod_pos (fun i _ => Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnum_pos) hnumF
  · have hdvd : p ∣ num := (CharP.cast_eq_zero_iff F p num).mp hnumF
    have hdvd_prod : ∀ (s : Finset ℕ) (f : ℕ → ℕ), p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := by
      intro s f
      induction s using Finset.induction with
      | empty => simp [hp.not_dvd_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, hp.dvd_mul]
        rintro (h | h)
        · exact ⟨a, Finset.mem_insert_self a s, h⟩
        · obtain ⟨i, hi, hid⟩ := ih h
          exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
    obtain ⟨i, hi, hid⟩ := hdvd_prod (Finset.range k) (fun i => (N - 1 + r + i).factorial * i.factorial) hdvd
    have hi' := Finset.mem_range.mp hi
    have hdvd_fac : ∀ n, p ∣ n.factorial → p ≤ n := by
      intro n; induction n with
      | zero => intro h; exact absurd h hp.not_dvd_one
      | succ n ih =>
        rw [Nat.factorial_succ, hp.dvd_mul]
        rintro (h | h)
        · exact Nat.le_of_dvd (Nat.succ_pos n) h
        · exact Nat.le_succ_of_le (ih h)
    rw [hp.dvd_mul] at hid
    rcases hid with h1 | h2
    · have := hdvd_fac _ h1; omega
    · have := hdvd_fac _ h2; omega

end BinomialHankel

section CatalanIdentity

/-- Catalan numbers defined via Segner's recurrence `C_0 = 1`, `C_{n+1} = ∑_{i=0}^n C_i C_{n-i}`. -/
def catalan : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), catalan i.1 * catalan (n - i.1)
decreasing_by
  all_goals (have := i.isLt; omega)

lemma catalan_zero : catalan 0 = 1 := by simp [catalan]

lemma catalan_succ' (n : ℕ) :
    catalan (n + 1) = ∑ i : Fin (n + 1), catalan i.1 * catalan (n - i.1) := by
  simp [catalan]

/-- Truncated Catalan generating polynomial `T_m(X) = ∑_{j=0}^{m-1} C_j X^j ∈ ℤ[X]`. -/
def catalanPoly (m : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range m, C (catalan j : ℤ) * X ^ j

lemma catalanPoly_coeff (m j : ℕ) :
    (catalanPoly m).coeff j = if j < m then (catalan j : ℤ) else 0 := by
  unfold catalanPoly
  rw [coeff_finset_sum']
  by_cases hj : j < m
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp [coeff_C_mul]
    · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [if_neg hj]
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [coeff_C_mul, coeff_X_pow, show j ≠ i by omega]

/-- **Pure-Integer Catalan Square Identity (`catalan_poly_sq_mod`)**:
In `ℤ[X]`, `(1 - 2 X T_m(X))² ≡ 1 - 4 X (mod X^{m+1})`! -/
theorem catalan_poly_sq_mod (m : ℕ) :
    ∀ d ≤ m, ((1 - 2 * X * catalanPoly m) ^ 2).coeff d = (1 - 4 * X : ℤ[X]).coeff d := by
  intro d hd
  have hexp : (1 - 2 * X * catalanPoly m) ^ 2 =
      1 - 4 * X * (catalanPoly m - X * catalanPoly m ^ 2) := by ring
  rw [hexp]
  -- Prove `(catalanPoly m - X * catalanPoly m ^ 2).coeff k = if k = 0 then 1 else 0` for all `k < m`!
  have hcat_rec : ∀ k < m, (catalanPoly m - X * catalanPoly m ^ 2).coeff k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [coeff_sub, catalanPoly_coeff, if_pos hk]
    cases k with
    | zero =>
      simp [catalan_zero]
    | succ k' =>
      rw [if_neg (by omega), sq, mul_comm X, coeff_mul_X, coeff_mul]
      have hconv : ∑ p ∈ Finset.antidiagonal k',
          (catalanPoly m).coeff p.1 * (catalanPoly m).coeff p.2 =
          ∑ i : Fin (k' + 1), (catalan i.1 : ℤ) * (catalan (k' - i.1) : ℤ) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (catalanPoly m).coeff a * (catalanPoly m).coeff b)]
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro i _
        rw [catalanPoly_coeff, catalanPoly_coeff, if_pos (by omega), if_pos (by omega)]
      rw [hconv]
      have hcs : (catalan (k' + 1) : ℤ) =
          ∑ i : Fin (k' + 1), (catalan i.1 : ℤ) * (catalan (k' - i.1) : ℤ) := by
        have hnat := catalan_succ' k'
        have hcast := congrArg (Nat.cast (R := ℤ)) hnat
        push_cast at hcast
        exact hcast
      rw [hcs, sub_self]
  cases d with
  | zero => simp [coeff_sub, mul_assoc]
  | succ d' =>
    rw [coeff_sub, coeff_sub, mul_assoc, show (4 : ℤ[X]) = C 4 from rfl, coeff_C_mul,
        mul_comm X, coeff_mul_X, coeff_C_mul, coeff_X]
    rw [hcat_rec d' (by omega)]
    cases d' with
    | zero => simp
    | succ d'' => simp

end CatalanIdentity

end DkqOddGirth
