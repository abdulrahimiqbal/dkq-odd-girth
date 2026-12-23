import DkqOddGirth.HankelCatalan
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Breakthrough A1: Explicit Catalan Taylor–Hensel Resolution (Characteristic `0` and Polynomial Threshold)

This module proves **Theorem 1** completely end-to-end in Lean 4:
1. Pure integer Catalan polynomial families `D_odd(s) A_u^{odd}(u; s), D_even(s) A_u^{even}(u; s) ∈ ℤ[s, u]`
   with uniform branch sign `(-1)^m` as `s → ∞`.
2. Exact divisibility `(1 + u)^m ∣ (1 + u d(u) A_u(u))` (odd `n = 2m + 1`) and
   `u (1 + u)^{m-1} ∣ (d(u) A_u(u) - 1)` (even `n = 2m`) via our pure-integer Catalan square identity.
3. Exact `s`-degree and leading `s`-coefficient of every scaled Hankel polynomial
   `H_k^{(r)}(h̃)(s) ∈ ℤ[s]` matching `H_k^{(r)}((1 + w)^{-N})`.
4. 1-variable polynomial root counting over `F` yielding:
   - **`theorem1_charZero`**: For EVERY `k ≥ 2` and EVERY characteristic-`0` field `F`
     (including `ℚ` and `ℝ`), `Λ_{k, F}` has a backtrackless circuit of length `g_k` and no shorter circuit!
   - **`theorem1_finite_field`**: For EVERY `k ≥ 2` and EVERY finite field `F` of characteristic
     `p ≥ g_k / 2` and `16 * |F| > g_k^3` (equivalently `|F| > n^3 / 2`), `Λ_{k, F}` has a
     backtrackless circuit of length `g_k` and no shorter circuit!
-/

namespace DkqOddGirth

noncomputable section

open Polynomial Matrix Finset

section PolyTopCoeff

/-- Polynomial truncation modulo `X^m`: keeps only degrees `< m`. -/
def truncPoly {R : Type*} [CommRing R] (m : ℕ) (p : R[X]) : R[X] :=
  ∑ i ∈ Finset.range m, C (p.coeff i) * X ^ i

lemma truncPoly_coeff {R : Type*} [CommRing R] (m : ℕ) (p : R[X]) (j : ℕ) :
    (truncPoly m p).coeff j = if j < m then p.coeff j else 0 := by
  unfold truncPoly
  rw [finset_sum_coeff]
  by_cases hj : j < m
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp [coeff_C_mul]
    · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [if_neg hj]
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [coeff_C_mul, coeff_X_pow, show i ≠ j by omega]

/-- If `∀ i < m, p.coeff i = q.coeff i` and `∀ i < m, r.coeff i = s.coeff i`, then `(p * r)` and `(q * s)` agree below `m`. -/
lemma mul_coeff_congr_mod {R : Type*} [CommRing R] {m : ℕ} {p q r s : R[X]}
    (hpq : ∀ i < m, p.coeff i = q.coeff i) (hrs : ∀ i < m, r.coeff i = s.coeff i) :
    ∀ i < m, (p * r).coeff i = (q * s).coeff i := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  rw [hpq x.1 (by omega), hrs x.2 (by omega)]

/-- If `∀ i < m, p.coeff i = q.coeff i`, then `p^k` and `q^k` agree below `m`. -/
lemma pow_coeff_congr_mod {R : Type*} [CommRing R] {m : ℕ} {p q : R[X]}
    (hpq : ∀ i < m, p.coeff i = q.coeff i) (k : ℕ) :
    ∀ i < m, (p ^ k).coeff i = (q ^ k).coeff i := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_coeff_congr_mod ih hpq

/-- If `Y.coeff 0 = 0`, then `(Y^k).coeff i = 0` for all `i < k`. -/
lemma pow_coeff_zero_of_const_zero {R : Type*} [CommRing R] {Y : R[X]} (h0 : Y.coeff 0 = 0) :
    ∀ k i, i < k → (Y ^ k).coeff i = 0 := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, h0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

/-- Substitution mod `X^m`: if `Y.coeff 0 = 0` and `P, Q` agree on coefficients `< m`,
then `P.comp Y` and `Q.comp Y` agree on coefficients `< m`! -/
lemma comp_coeff_congr_mod {R : Type*} [CommRing R] {m : ℕ} {P Q Y : R[X]}
    (hY0 : Y.coeff 0 = 0) (hPQ : ∀ k < m, P.coeff k = Q.coeff k) :
    ∀ i < m, (P.comp Y).coeff i = (Q.comp Y).coeff i := by
  have hcomp_eq : ∀ (A : R[X]) (i : ℕ), i < m →
      (A.comp Y).coeff i = ∑ k ∈ Finset.range m, A.coeff k * (Y ^ k).coeff i := by
    intro A i hi
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finset_sum_coeff]
    have hsplit : ∀ k ∈ A.support, (C (A.coeff k) * Y ^ k).coeff i = A.coeff k * (Y ^ k).coeff i := by
      intro k _; rw [coeff_C_mul]
    rw [Finset.sum_congr rfl hsplit]
    have hsub : ∀ k, k ∉ Finset.range m → A.coeff k * (Y ^ k).coeff i = 0 := by
      intro k hk
      have hkm : m ≤ k := by simpa [Finset.mem_range] using hk
      rw [pow_coeff_zero_of_const_zero hY0 k i (by omega), mul_zero]
    have h1 := Finset.sum_subset (Finset.subset_union_left (s₁ := A.support) (s₂ := Finset.range m))
      (fun k _ hna => by
        have : A.coeff k = 0 := Polynomial.notMem_support_iff.mp hna
        rw [this, zero_mul])
    have h2 := Finset.sum_subset (Finset.subset_union_right (s₁ := A.support) (s₂ := Finset.range m))
      (fun k _ hnm => hsub k hnm)
    rw [h1, ← h2]
  intro i hi
  rw [hcomp_eq P i hi, hcomp_eq Q i hi]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hPQ k (Finset.mem_range.mp hk)]

/-- Polynomial product top coefficient: if `deg p ≤ a` and `deg q ≤ b`, then `deg (p*q) ≤ a+b`
and `(p*q).coeff (a+b) = p.coeff a * q.coeff b`. -/
lemma poly_mul_bound_and_top {R : Type*} [CommRing R] {p q : R[X]} {a b : ℕ}
    (hp : ∀ d > a, p.coeff d = 0) (hq : ∀ d > b, q.coeff d = 0) :
    (∀ d > a + b, (p * q).coeff d = 0) ∧ (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  constructor
  · intro d hd
    rw [coeff_mul]
    apply Finset.sum_eq_zero; intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 > a
    · rw [hp x.1 h1, zero_mul]
    · rw [hq x.2 (by omega), mul_zero]
  · rw [coeff_mul, Finset.sum_eq_single (a, b)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 > a
      · rw [hp x.1 h1, zero_mul]
      · have h2 : x.2 > b := by
          by_contra hle; apply hne; ext <;> dsimp <;> omega
        rw [hq x.2 h2, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr rfl) h

/-- Polynomial finite product top coefficient. -/
lemma poly_finset_prod_bound_and_top {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (D : ℕ) (hf : ∀ i ∈ s, ∀ d > D, (f i).coeff d = 0) :
    (∀ d > s.card * D, (∏ i ∈ s, f i).coeff d = 0) ∧
    (∏ i ∈ s, f i).coeff (s.card * D) = ∏ i ∈ s, (f i).coeff D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun d hd => by simp [Nat.ne_of_gt hd], by simp⟩
  | @insert a s ha ih =>
    have hfa : ∀ d > D, (f a).coeff d = 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ∀ d > D, (f i).coeff d = 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hdeg, htop⟩ := ih hfs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
        add_mul, one_mul, add_comm]
    have hmul := poly_mul_bound_and_top hfa hdeg
    exact ⟨hmul.1, by rw [hmul.2, htop]⟩

/-- **Top-Coefficient Lemma for Determinants of Polynomial Matrices (`det_poly_top_coeff`)**:
If every entry `M i j ∈ R[X]` has `coeff d = 0` for `d > D`, then `M.det` has `coeff d = 0`
for `d > k * D`, AND `M.det.coeff (k * D) = (M.map (fun p => p.coeff D)).det`! -/
theorem det_poly_top_coeff {R : Type*} [CommRing R] {k D : ℕ}
    (M : Matrix (Fin k) (Fin k) R[X])
    (hdeg : ∀ i j : Fin k, ∀ d > D, (M i j).coeff d = 0) :
    (∀ d > k * D, M.det.coeff d = 0) ∧
    M.det.coeff (k * D) = (M.map (fun p => p.coeff D)).det := by
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∀ d > k * D, (∏ i : Fin k, M (σ i) i).coeff d = 0) ∧
      (∏ i : Fin k, M (σ i) i).coeff (k * D) = ∏ i : Fin k, (M (σ i) i).coeff D := by
    intro σ
    have h := poly_finset_prod_bound_and_top (Finset.univ : Finset (Fin k))
      (fun i => M (σ i) i) D (fun i _ => hdeg (σ i) i)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  constructor
  · intro d hd
    rw [Matrix.det_apply, finset_sum_coeff]
    apply Finset.sum_eq_zero; intro σ _
    rw [Units.smul_def, zsmul_eq_mul, coeff_intCast_mul, (hterm σ).1 d hd, mul_zero]
  · rw [Matrix.det_apply, Matrix.det_apply, finset_sum_coeff]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul, coeff_intCast_mul, (hterm σ).2]
    simp [Units.smul_def, zsmul_eq_mul]

/-- Reverse polynomial over any commutative ring `R`. -/
def revPolyR {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i)

lemma revPolyR_coeff {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) (j : ℕ) :
    (revPolyR d p).coeff j = if j ≤ d then p.coeff (d - j) else 0 := by
  unfold revPolyR
  rw [finset_sum_coeff]
  by_cases hj : j ≤ d
  · rw [if_pos hj, Finset.sum_eq_single (d - j)]
    · simp [coeff_C_mul, show d - (d - j) = j by omega]
    · intro i hi hne; have hi' := Finset.mem_range.mp hi
      simp [coeff_C_mul, coeff_X_pow, show d - i ≠ j by omega]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hj]
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [coeff_C_mul, coeff_X_pow, show d - i ≠ j by omega]

lemma map_revPolyR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) (p : R[X]) :
    (revPolyR d p).map φ = revPolyR d (p.map φ) := by
  ext j; simp [revPolyR_coeff, coeff_map]; split_ifs <;> simp

/-- Exact degree and leading coefficient of `seriesDivUnit P ((1+X)^N)` in `ℤ[s]` when
`P` has `s`-degree `≤ D` and `[s^D] P = 1`! -/
lemma seriesDivUnit_poly_top {N D : ℕ} (hN : 1 ≤ N) (P : Polynomial ℤ[X])
    (hdeg : ∀ j, ∀ d > D, (P.coeff j).coeff d = 0)
    (htop : ∀ j, (P.coeff j).coeff D = if j = 0 then 1 else 0) :
    (∀ j, ∀ d > D, (seriesDivUnit P ((1 + X) ^ N) j).coeff d = 0) ∧
    (∀ j, (seriesDivUnit P ((1 + X) ^ N) j).coeff D = binomNegSeq N j) := by
  let Q : Polynomial ℤ[X] := (1 + X) ^ N
  have hQ_coeff : ∀ i, Q.coeff i = C (Nat.choose N i : ℤ) := by
    intro i
    have h1 : Q = ((1 + X : ℤ[X]) ^ N).map C := by simp [Q]
    rw [h1, coeff_map]
    congr 1
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, finset_sum_coeff, coeff_X_pow_mul_C]
    rw [Finset.sum_eq_single i]
    · by_cases hi : i ≤ N
      · simp [coeff_X_pow, hi]
      · simp [Nat.choose_eq_zero_of_lt (by omega)]
    · intro b _ hne; simp [coeff_X_pow, hne.symm]
    · intro hnot
      have hgt : N < i := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  have hdeg_all : ∀ j, ∀ d > D, (seriesDivUnit P Q j).coeff d = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro d hd
      cases j with
      | zero => simpa [seriesDivUnit] using hdeg 0 d hd
      | succ j' =>
        simp only [seriesDivUnit, coeff_sub, finset_sum_coeff]
        rw [hdeg (j' + 1) d hd, zero_sub, neg_eq_zero]
        apply Finset.sum_eq_zero; intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [hQ_coeff (i + 1), coeff_C_mul, ih (j' - i) (by omega) d hd, mul_zero]
  refine ⟨hdeg_all, ?_⟩
  -- For `[s^D]`, apply the ring hom `coeff D`? Wait: `coeff D` is additive and commutes with `C c * _`!
  have hconv : ∀ j, ∑ i ∈ Finset.range (j + 1),
      ((1 + X : ℤ[X]) ^ N).coeff i * (seriesDivUnit P Q (j - i)).coeff D = (1 : ℤ[X]).coeff j := by
    intro j
    have hQ0 : Q.coeff 0 = 1 := by rw [hQ_coeff 0]; simp
    have hc := congrArg (fun p => p.coeff D) (seriesDivUnit_conv P Q hQ0 j)
    rw [finset_sum_coeff, htop j] at hc
    rw [coeff_one]
    rw [← hc]
    apply Finset.sum_congr rfl; intro i _
    rw [hQ_coeff i, coeff_C_mul]
    congr 1
    have h1 : ((1 + X : ℤ[X]) ^ N).coeff i = (Nat.choose N i : ℤ) := by
      have h2 := hQ_coeff i
      have h3 : Q = ((1 + X : ℤ[X]) ^ N).map C := by simp [Q]
      rw [h3, coeff_map] at h2
      exact Polynomial.C_injective h2
    exact h1
  have hQ0Z : ((1 + X : ℤ[X]) ^ N).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp
  have heq := eq_seriesDivUnit_of_conv hQ0Z hconv
  rw [seriesDivUnit_one_pow N hN] at heq
  intro j; exact congrFun heq j

end PolyTopCoeff

section OddCatalanFamily

/-- `Q_odd_v m = ∑_{k=1}^{m-1} C(2m + k, k) v^k ∈ ℤ[v]` (truncation of `(1 - v)^{-(2m+1)} - 1`). -/
def QoddV (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Ico 1 m, C (Nat.choose (2 * m + k) k : ℤ) * X ^ k

lemma QoddV_coeff (m k : ℕ) :
    (QoddV m).coeff k = if 1 ≤ k ∧ k < m then (Nat.choose (2 * m + k) k : ℤ) else 0 := by
  unfold QoddV
  rw [finset_sum_coeff]
  by_cases hk : 1 ≤ k ∧ k < m
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [coeff_C_mul]
    · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_Ico.mpr hk) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_Ico.mp hi
    simp [coeff_C_mul, coeff_X_pow, show i ≠ k by intro heq; subst heq; exact hk hi']

/-- Key inverse identity mod `v^m`: `(1 - v)^{2m + 1} * (1 + Q_odd_v m) ≡ 1 (mod v^m)`. -/
lemma QoddV_inv_mod (m : ℕ) :
    ∀ d < m, ((1 - X : ℤ[X]) ^ (2 * m + 1) * (1 + QoddV m)).coeff d = (1 : ℤ[X]).coeff d := by
  -- Use `seriesDivUnit_one_pow (2 * m + 1)` evaluated under `X ↦ -X`!
  have hQ0 : ((1 + X : ℤ[X]) ^ (2 * m + 1)).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp
  have hconv := seriesDivUnit_conv (1 : ℤ[X]) ((1 + X) ^ (2 * m + 1)) hQ0
  rw [seriesDivUnit_one_pow (2 * m + 1) (by omega)] at hconv
  intro d hd
  rw [coeff_mul]
  have hneg : ∀ k, ((1 - X : ℤ[X]) ^ (2 * m + 1)).coeff k =
      (-1 : ℤ) ^ k * ((1 + X : ℤ[X]) ^ (2 * m + 1)).coeff k := by
    intro k
    have hcomp : (1 - X : ℤ[X]) ^ (2 * m + 1) = ((1 + X : ℤ[X]) ^ (2 * m + 1)).comp (-X) := by
      simp [sub_eq_add_neg]
    rw [hcomp]
    have hcoeff_neg : ∀ (P : ℤ[X]) (k : ℕ), (P.comp (-X)).coeff k = (-1 : ℤ) ^ k * P.coeff k := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        intro k; rw [Polynomial.add_comp, coeff_add, coeff_add, ih₁ k, ih₂ k]; ring
      | monomial r a =>
        intro k
        rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow, ← mul_assoc,
            show C a * (-1 : ℤ[X]) ^ r = C (a * (-1 : ℤ) ^ r) by simp, coeff_C_mul,
            coeff_X_pow, coeff_monomial]
        split_ifs with h
        · subst h; ring
        · simp
    exact hcoeff_neg _ k
  have h1Q : ∀ k < m, (1 + QoddV m).coeff k = (-1 : ℤ) ^ k * binomNegSeq (2 * m + 1) k := by
    intro k hk
    rw [coeff_add, coeff_one, QoddV_coeff]
    unfold binomNegSeq
    have hsign : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hch : Nat.choose (2 * m + 1 - 1 + k) (2 * m + 1 - 1) = Nat.choose (2 * m + k) k := by
      have h1 : 2 * m + 1 - 1 = 2 * m := by omega
      rw [h1, ← Nat.choose_symm_add, add_comm]
    rw [← mul_assoc, hsign, one_mul, hch]
    cases k with
    | zero => simp
    | succ k' => simp [show 1 ≤ k' + 1 ∧ k' + 1 < m by omega]
  have hsum : ∑ x ∈ Finset.antidiagonal d,
      ((1 - X : ℤ[X]) ^ (2 * m + 1)).coeff x.1 * (1 + QoddV m).coeff x.2 =
      (-1 : ℤ) ^ d * ∑ i ∈ Finset.range (d + 1),
        ((1 + X : ℤ[X]) ^ (2 * m + 1)).coeff i * binomNegSeq (2 * m + 1) (d - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((1 - X : ℤ[X]) ^ (2 * m + 1)).coeff a * (1 + QoddV m).coeff b), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hneg i, h1Q (d - i) (by omega)]
    have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (d - i) = (-1 : ℤ) ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc (-1 : ℤ) ^ i * ((1 + X : ℤ[X]) ^ (2 * m + 1)).coeff i *
          ((-1 : ℤ) ^ (d - i) * binomNegSeq (2 * m + 1) (d - i))
        = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (d - i)) *
          (((1 + X : ℤ[X]) ^ (2 * m + 1)).coeff i * binomNegSeq (2 * m + 1) (d - i)) := by ring
      _ = (-1 : ℤ) ^ d * (((1 + X : ℤ[X]) ^ (2 * m + 1)).coeff i * binomNegSeq (2 * m + 1) (d - i)) := by
          rw [hpow]
  rw [hsum, hconv d]
  cases d with
  | zero => simp
  | succ d' => simp

/-- Denominator exponent `e_odd m = 2m - 3` (equals `0` for `m = 1`). -/
def expOdd (m : ℕ) : ℕ := 2 * m - 3

/-- Top `s`-degree `d_odd m = 2 + 2 * (2m - 3)` (`2` for `m = 1`, `4m - 4` for `m ≥ 2`). -/
def sDegOdd (m : ℕ) : ℕ := 2 + 2 * expOdd m

/-- Integer polynomial denominator `D_odd(s) = s * (s^2 - 1)^{e_odd m} ∈ ℤ[s]`. -/
def DenOdd (m : ℕ) : ℤ[X] := X * (X ^ 2 - 1) ^ expOdd m

/-- Pure-integer Catalan polynomial `d_v(v; s) ∈ ℤ[s][v]` (truncated mod `v^m`),
with uniform branch sign `(-1)^m` so `D_odd(s) A_u(u; s) ∈ ℤ[s][u]` has leading `s`-term `s^{d_odd m} u^m`! -/
def dvOddZ (m : ℕ) : Polynomial ℤ[X] :=
  let s : ℤ[X] := X
  let s2m1 : ℤ[X] := s ^ 2 - 1
  let e : ℕ := expOdd m
  let Qv : Polynomial ℤ[X] := (QoddV m).map C
  let series : Polynomial ℤ[X] :=
    C (s2m1 ^ e) +
    ∑ j ∈ Finset.Ico 1 m,
      C (C (catalan (j - 1) : ℤ) * s ^ (2 * j) * s2m1 ^ (2 * m - 2 - 2 * j)) * Qv ^ j
  truncPoly m (C ((-1 : ℤ[X]) ^ m) * ((1 - X : ℤ[X]).map C) ^ m * series)

/-- Pure-integer polynomial `d_u(u; s) = d_v(1 + u; s) ∈ ℤ[s][u]`. -/
def duOddZ (m : ℕ) : Polynomial ℤ[X] :=
  (dvOddZ m).comp (1 + X)

/-- Pure-integer Catalan polynomial `D_odd(s) A_u(u; s) ∈ ℤ[s][u]`. -/
def AuOddZ (m : ℕ) : Polynomial ℤ[X] :=
  C ((X ^ 2 + 1) * (X ^ 2 - 1) ^ expOdd m) * X ^ m - duOddZ m

/-- Degree bound in `u`: `duOddZ m` has `u`-degree `< m`, and `AuOddZ m` has `u`-degree `≤ m`. -/
lemma duOddZ_u_deg (m : ℕ) : ∀ j ≥ m, (duOddZ m).coeff j = 0 := by
  intro j hj
  unfold duOddZ
  have hcomp : ∀ (P : Polynomial ℤ[X]), (∀ k ≥ m, P.coeff k = 0) →
      ∀ j ≥ m, (P.comp (1 + X)).coeff j = 0 := by
    intro P hP
    have hPeq : P = ∑ k ∈ Finset.range m, C (P.coeff k) * X ^ k := by
      ext k
      rw [finset_sum_coeff]
      by_cases hk : k < m
      · rw [Finset.sum_eq_single k]
        · simp [coeff_C_mul]
        · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [hP k (by omega)]
        symm; apply Finset.sum_eq_zero; intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [coeff_C_mul, coeff_X_pow, show i ≠ k by omega]
    rw [hPeq, Polynomial.sum_comp]
    intro j hj
    rw [finset_sum_coeff]
    apply Finset.sum_eq_zero; intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, coeff_C_mul]
    have hdeg_le : ((1 + X : Polynomial ℤ[X]) ^ k).natDegree ≤ k := by
      calc ((1 + X : Polynomial ℤ[X]) ^ k).natDegree
          ≤ k * (1 + X : Polynomial ℤ[X]).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 1 := by
          apply Nat.mul_le_mul_left
          rw [add_comm]; exact Polynomial.natDegree_X_add_C_le 1
        _ = k := mul_one k
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  apply hcomp (dvOddZ m) (fun k hk => by rw [dvOddZ, truncPoly_coeff, if_neg (by omega)]) j hj

lemma AuOddZ_u_deg (m : ℕ) : ∀ j > m, (AuOddZ m).coeff j = 0 := by
  intro j hj
  unfold AuOddZ
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero,
      duOddZ_u_deg m j (by omega), sub_zero]

/-- Exact `s`-degree bound: EVERY `u`-coefficient of `duOddZ m` has `s`-degree `< sDegOdd m`! -/
lemma duOddZ_s_deg (m : ℕ) (hm : 1 ≤ m) :
    ∀ j, ∀ d ≥ sDegOdd m, ((duOddZ m).coeff j).coeff d = 0 := by
  -- First show every `v`-coefficient of `dvOddZ m` has `s`-degree `< sDegOdd m`!
  have hdv : ∀ k, ∀ d ≥ sDegOdd m, ((dvOddZ m).coeff k).coeff d = 0 := by
    have hpoly_deg_lt : ∀ (P : Polynomial ℤ[X]) (B : ℕ),
        (∀ k, ∀ d ≥ B, (P.coeff k).coeff d = 0) →
        ∀ (Q : ℤ[X]) (k : ℕ), ∀ d ≥ B, ((Q.map C * P).coeff k).coeff d = 0 := by
      intro P B hP Q k d hd
      rw [coeff_mul, finset_sum_coeff]
      apply Finset.sum_eq_zero; intro x _
      rw [coeff_map, coeff_C_mul, hP x.2 d hd, mul_zero]
    have hs2m1_deg : ∀ r : ℕ, ∀ d > 2 * r, (((X : ℤ[X]) ^ 2 - 1) ^ r).coeff d = 0 := by
      intro r d hd
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (((X : ℤ[X]) ^ 2 - 1) ^ r).natDegree
          ≤ r * ((X : ℤ[X]) ^ 2 - 1).natDegree := Polynomial.natDegree_pow_le
        _ ≤ r * 2 := by
          apply Nat.mul_le_mul_left
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_pow_le (by simp))
        _ < d := by omega
    have hser : ∀ k, ∀ d ≥ sDegOdd m,
        (((C (((X : ℤ[X]) ^ 2 - 1) ^ expOdd m) +
          ∑ j ∈ Finset.Ico 1 m,
            C (C (catalan (j - 1) : ℤ) * X ^ (2 * j) * ((X : ℤ[X]) ^ 2 - 1) ^ (2 * m - 2 - 2 * j)) *
              ((QoddV m).map C) ^ j : Polynomial ℤ[X]).coeff k).coeff d) = 0 := by
      intro k d hd
      rw [coeff_add, finset_sum_coeff, coeff_add, finset_sum_coeff]
      have h1 : ((C (((X : ℤ[X]) ^ 2 - 1) ^ expOdd m) : Polynomial ℤ[X]).coeff k).coeff d = 0 := by
        rw [coeff_C]; split_ifs
        · exact hs2m1_deg (expOdd m) d (by unfold sDegOdd at hd; omega)
        · simp
      rw [h1, zero_add]
      apply Finset.sum_eq_zero; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hm2 : 2 ≤ m := by omega
      have hQpow : (((QoddV m).map C) ^ j : Polynomial ℤ[X]) = ((QoddV m) ^ j).map C := by
        simp [Polynomial.map_pow]
      rw [hQpow, coeff_C_mul, coeff_map, coeff_mul_C]
      have hdeg_s : ((C (catalan (j - 1) : ℤ) * X ^ (2 * j) *
          ((X : ℤ[X]) ^ 2 - 1) ^ (2 * m - 2 - 2 * j) : ℤ[X]).coeff d) = 0 := by
        have hlt : (C (catalan (j - 1) : ℤ) * X ^ (2 * j) *
            ((X : ℤ[X]) ^ 2 - 1) ^ (2 * m - 2 - 2 * j) : ℤ[X]).natDegree < d := by
          calc (C (catalan (j - 1) : ℤ) * X ^ (2 * j) *
                ((X : ℤ[X]) ^ 2 - 1) ^ (2 * m - 2 - 2 * j) : ℤ[X]).natDegree
              ≤ (C (catalan (j - 1) : ℤ) * X ^ (2 * j)).natDegree +
                (((X : ℤ[X]) ^ 2 - 1) ^ (2 * m - 2 - 2 * j)).natDegree := Polynomial.natDegree_mul_le
            _ ≤ (0 + 2 * j) + (2 * m - 2 - 2 * j) * 2 := by
                apply Nat.add_le_add
                · exact Polynomial.natDegree_mul_le.trans
                    (Nat.add_le_add (by simp) Polynomial.natDegree_X_pow_le)
                · exact Polynomial.natDegree_pow_le.trans
                    (Nat.mul_le_mul_left _ ((Polynomial.natDegree_sub_le _ _).trans
                      (max_le Polynomial.natDegree_X_pow_le (by simp))))
            _ < d := by unfold sDegOdd expOdd at hd; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hdeg_s, zero_mul]
    intro k d hd
    unfold dvOddZ
    rw [truncPoly_coeff]
    split_ifs with hkm
    · have hfac : C ((-1 : ℤ[X]) ^ m) * ((1 - X : ℤ[X]).map C) ^ m =
          (((-1 : ℤ) ^ m • (1 - X : ℤ[X]) ^ m)).map C := by
        simp [Polynomial.map_pow, zsmul_eq_mul, Polynomial.map_mul, map_pow]
      rw [hfac]
      exact hpoly_deg_lt _ (sDegOdd m) hser _ k d hd
    · simp
  -- Substituting `v = 1 + u` only takes `ℤ`-linear combinations of `dvOddZ`'s `v`-coefficients!
  intro j d hd
  unfold duOddZ
  have hPeq : dvOddZ m = ∑ k ∈ Finset.range m, C ((dvOddZ m).coeff k) * X ^ k := by
    ext k
    rw [finset_sum_coeff]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single k]
      · simp [coeff_C_mul]
      · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [dvOddZ, truncPoly_coeff, if_neg hk]
      symm; apply Finset.sum_eq_zero; intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [coeff_C_mul, coeff_X_pow, show i ≠ k by omega]
  rw [hPeq, Polynomial.sum_comp, finset_sum_coeff, finset_sum_coeff]
  apply Finset.sum_eq_zero; intro k _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, coeff_C_mul]
  have h1X : ((1 + X : Polynomial ℤ[X]) ^ k).coeff j = C (Nat.choose k j : ℤ) := by
    have : ((1 + X : Polynomial ℤ[X]) ^ k) = ((1 + X : ℤ[X]) ^ k).map C := by simp
    rw [this, coeff_map]; congr 1
    rw [add_comm, add_pow]; simp only [one_pow, mul_one, finset_sum_coeff, coeff_X_pow_mul_C]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j ≤ k
      · simp [coeff_X_pow, hj]
      · simp [Nat.choose_eq_zero_of_lt (by omega)]
    · intro b _ hne; simp [coeff_X_pow, hne.symm]
    · intro hnot
      have hgt : k < j := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  rw [h1X, coeff_mul_C, hdv k d hd, zero_mul]

/-- Exact `s`-degree and top coefficient of `revPolyR m (AuOddZ m)`! -/
lemma rev_AuOddZ_s_top (m : ℕ) (hm : 1 ≤ m) :
    (∀ j, ∀ d > sDegOdd m, ((revPolyR m (AuOddZ m)).coeff j).coeff d = 0) ∧
    (∀ j, ((revPolyR m (AuOddZ m)).coeff j).coeff (sDegOdd m) = if j = 0 then 1 else 0) := by
  have htop_lead : (((X : ℤ[X]) ^ 2 + 1) * ((X : ℤ[X]) ^ 2 - 1) ^ expOdd m).coeff (sDegOdd m) = 1 ∧
      ∀ d > sDegOdd m, (((X : ℤ[X]) ^ 2 + 1) * ((X : ℤ[X]) ^ 2 - 1) ^ expOdd m).coeff d = 0 := by
    have hmon1 : ((X : ℤ[X]) ^ 2 + 1).Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
    have hdeg1 : ((X : ℤ[X]) ^ 2 + 1).natDegree = 2 := Polynomial.natDegree_X_pow_add_C
    have hmon2 : (((X : ℤ[X]) ^ 2 - 1) ^ expOdd m).Monic := by
      have : ((X : ℤ[X]) ^ 2 - 1) = (X : ℤ[X]) ^ 2 + C (-1 : ℤ) := by simp [sub_eq_add_neg]
      rw [this]; exact (Polynomial.monic_X_pow_add_C (-1) (by omega)).pow _
    have hdeg2 : (((X : ℤ[X]) ^ 2 - 1) ^ expOdd m).natDegree = 2 * expOdd m := by
      have hbase : ((X : ℤ[X]) ^ 2 - 1).Monic := by
        have : ((X : ℤ[X]) ^ 2 - 1) = (X : ℤ[X]) ^ 2 + C (-1 : ℤ) := by simp [sub_eq_add_neg]
        rw [this]; exact Polynomial.monic_X_pow_add_C (-1) (by omega)
      have hd : ((X : ℤ[X]) ^ 2 - 1).natDegree = 2 := by
        have : ((X : ℤ[X]) ^ 2 - 1) = (X : ℤ[X]) ^ 2 + C (-1 : ℤ) := by simp [sub_eq_add_neg]
        rw [this]; exact Polynomial.natDegree_X_pow_add_C
      rw [Polynomial.Monic.natDegree_pow hbase, hd, mul_comm]
    have hmon : (((X : ℤ[X]) ^ 2 + 1) * ((X : ℤ[X]) ^ 2 - 1) ^ expOdd m).Monic := hmon1.mul hmon2
    have hdeg : (((X : ℤ[X]) ^ 2 + 1) * ((X : ℤ[X]) ^ 2 - 1) ^ expOdd m).natDegree = sDegOdd m := by
      rw [hmon1.natDegree_mul hmon2, hdeg1, hdeg2]; rfl
    refine ⟨?_, fun d hd => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
    rw [← hdeg]; exact hmon.leadingCoeff
  constructor
  · intro j d hd
    rw [revPolyR_coeff]
    split_ifs with hjm
    · unfold AuOddZ
      rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_sub, duOddZ_s_deg m hm _ d (by omega), sub_zero]
      split_ifs
      · rw [mul_one]; exact htop_lead.2 d hd
      · simp
    · simp
  · intro j
    rw [revPolyR_coeff]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos (Nat.zero_le m), Nat.sub_zero, if_pos rfl]
      unfold AuOddZ
      rw [coeff_sub, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_sub,
          duOddZ_s_deg m hm m (sDegOdd m) le_rfl, sub_zero]
      exact htop_lead.1
    · rw [if_neg hj0]
      split_ifs with hjm
      · unfold AuOddZ
        rw [coeff_sub, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, zero_sub, coeff_neg,
            duOddZ_s_deg m hm _ (sDegOdd m) le_rfl, neg_zero]
      · simp

/-- **Odd Taylor–Hensel Divisibility**: For any field `F` with `2 ≠ 0` and any `s ∈ F` with
`s ≠ 0` and `s^2 - 1 ≠ 0`, let `D = DenOdd m` evaluated at `s`. Then `(1 + u)^m` divides
`1 + u * (D⁻¹ d_u(u; s)) * (D⁻¹ A_u(u; s))` in `F[u]`! -/
theorem odd_taylor_hensel_dvd {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (s : F) (hs0 : s ≠ 0) (hs2 : s ^ 2 - 1 ≠ 0) :
    let ev : ℤ[X] →+* F := Polynomial.evalRingHom s
    let D : F := ev (DenOdd m)
    let du : F[X] := C D⁻¹ * (duOddZ m).map ev
    let Au : F[X] := C D⁻¹ * (AuOddZ m).map ev
    (1 + X : F[X]) ^ m ∣ 1 + X * du * Au := by
  intro ev D du Au
  have hD_ne : D ≠ 0 := by
    simp only [D, DenOdd, ev, map_mul, map_pow, map_sub, map_one, Polynomial.evalRingHom_apply,
      eval_X]
    exact mul_ne_zero hs0 (pow_ne_zero _ hs2)
  -- Equivalent to showing `(1 + (v - 1) * dv * Av)` has vanishing coefficients for all `d < m`!
  let dv : F[X] := C D⁻¹ * (dvOddZ m).map ev
  let γ : F := (s ^ 2 + 1) * s⁻¹
  let s0 : F := (s ^ 2 - 1) * (2 * s)⁻¹
  have hs0_ne : s0 ≠ 0 := mul_ne_zero hs2 (inv_ne_zero (mul_ne_zero h2 hs0))
  have hγ_s0 : (γ * (2 : F)⁻¹) ^ 2 - s0 ^ 2 = 1 := by
    simp only [γ, s0]; field_simp [h2, hs0]; ring
  let Av : F[X] := C γ * (X - 1 : F[X]) ^ m - dv
  have hdu_eq : du = dv.comp (1 + X) := by
    simp only [du, dv, duOddZ, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp]
  have hAu_eq : Au = Av.comp (1 + X) := by
    simp only [Au, Av, AuOddZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, sub_add_cancel_right]
    rw [← hdu_eq]
    have hcoeff : D⁻¹ * ev ((X ^ 2 + 1) * (X ^ 2 - 1) ^ expOdd m) = γ := by
      simp only [D, DenOdd, γ, ev, map_mul, map_add, map_sub, map_pow, map_one,
        Polynomial.evalRingHom_apply, eval_X]
      have hpow_ne : (s ^ 2 - 1) ^ expOdd m ≠ 0 := pow_ne_zero _ hs2
      field_simp [hs0, hpow_ne]
    simp only [mul_sub, ← mul_assoc, ← map_mul, hcoeff]
    have h1X : (1 + X - 1 : F[X]) = X := by ring
    rw [h1X]
  -- Define `Y_v = C (s^2 / (s^2 - 1)^2) * Q_odd_v` in `F[v]` and `S_v = (1 - 2 X T_{m-1}(X)).comp Y_v`!
  let Yv : F[X] := C (s ^ 2 * ((s ^ 2 - 1) ^ 2)⁻¹) * (QoddV m).map (Int.castRingHom F)
  have hYv0 : Yv.coeff 0 = 0 := by
    simp [Yv, coeff_C_mul, coeff_map, QoddV_coeff]
  let Sv : F[X] := ((1 - 2 * X * catalanPoly (m - 1)).map (Int.castRingHom F)).comp Yv
  -- Check `dv ≡ C ((-1)^m) * (1 - X)^m * (C (γ / 2) - C s0 * Sv) (mod X^m)`!
  have hdv_mod : ∀ d < m, dv.coeff d =
      (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C (γ * (2 : F)⁻¹) - C s0 * Sv)).coeff d := by
    -- Express `C (γ / 2) - C s0 * Sv` explicitly as a polynomial in `Yv`!
    have hlin : C (γ * (2 : F)⁻¹) - C s0 * Sv =
        C s⁻¹ + ∑ j ∈ Finset.Ico 1 m,
          C ((catalan (j - 1) : F) * s ^ (2 * j - 1) * ((s ^ 2 - 1) ^ (2 * j - 1))⁻¹) *
            ((QoddV m).map (Int.castRingHom F)) ^ j := by
      -- Expand `Sv = 1 - 2 * Yv * ∑_{i < m - 1} C_i Yv^i`!
      have hSv_exp : Sv = 1 - ∑ j ∈ Finset.Ico 1 m, C (2 * (catalan (j - 1) : F)) * Yv ^ j := by
        unfold Sv catalanPoly
        rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_sum]
        rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.mul_comp,
            Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.sum_comp, Finset.mul_sum]
        congr 1
        apply Finset.sum_bij (fun i _ => i + 1)
        · intro i hi; exact Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hi; omega)
        · intro i₁ _ i₂ _ hEq; omega
        · intro j hj; have hj' := Finset.mem_Ico.mp hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
          simp only [Nat.add_sub_cancel, eq_intCast, Int.cast_natCast, map_mul, map_ofNat]
          rw [pow_succ']; ring
      rw [hSv_exp, mul_sub, mul_one, sub_sub_eq_add_sub, Finset.mul_sum]
      have hconst : C (γ * (2 : F)⁻¹) - C s0 = C s⁻¹ := by
        rw [← map_sub]; congr 1
        simp only [γ, s0]; field_simp [h2, hs0]; ring
      rw [show C (γ * (2 : F)⁻¹) - C s0 + ∑ j ∈ Finset.Ico 1 m, C s0 * (C (2 * (catalan (j - 1) : F)) * Yv ^ j) =
          (C (γ * (2 : F)⁻¹) - C s0) + ∑ j ∈ Finset.Ico 1 m, C s0 * (C (2 * (catalan (j - 1) : F)) * Yv ^ j) by ring]
      rw [hconst]; congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      simp only [Yv, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
      congr 2
      simp only [s0]
      have hpow1 : s ^ (2 * j) = s * s ^ (2 * j - 1) := by
        rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      have hpow2 : ((s ^ 2 - 1) ^ 2) ^ j = (s ^ 2 - 1) * (s ^ 2 - 1) ^ (2 * j - 1) := by
        rw [← pow_mul, ← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      rw [inv_pow, hpow1, hpow2]
      have hne_p : (s ^ 2 - 1) ^ (2 * j - 1) ≠ 0 := pow_ne_zero _ hs2
      field_simp [h2, hs0, hs2, hne_p]
    -- Compare `dv = C D⁻¹ * (dvOddZ m).map ev` with `truncPoly m (C ((-1)^m) * (1 - X)^m * (C (γ/2) - C s0 * Sv))`!
    intro d hd
    have hmap_trunc : (dvOddZ m).map ev =
        truncPoly m (C (ev ((-1 : ℤ[X]) ^ m)) * (1 - X : F[X]) ^ m *
          (C (ev ((X ^ 2 - 1) ^ expOdd m)) +
            ∑ j ∈ Finset.Ico 1 m,
              C (ev (C (catalan (j - 1) : ℤ) * X ^ (2 * j) * (X ^ 2 - 1) ^ (2 * m - 2 - 2 * j))) *
                ((QoddV m).map (Int.castRingHom F)) ^ j)) := by
      unfold dvOddZ
      have hmt : ∀ (P : Polynomial ℤ[X]), (truncPoly m P).map ev = truncPoly m (P.map ev) := by
        intro P; ext k; rw [coeff_map, truncPoly_coeff, truncPoly_coeff]
        split_ifs <;> simp
      rw [hmt]
      congr 1
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_sum, Polynomial.map_map]
      have h1X : (1 - X : ℤ[X]).map (ev.comp C) = (1 - X : F[X]) := by simp
      have hQ : (QoddV m).map (ev.comp C) = (QoddV m).map (Int.castRingHom F) := by
        congr 1; ext; simp
      rw [h1X, hQ]
    rw [show dv = C D⁻¹ * (dvOddZ m).map ev from rfl, hmap_trunc, coeff_C_mul, truncPoly_coeff,
        if_pos hd, ← coeff_C_mul, hlin]
    congr 2
    rw [show C D⁻¹ * (C (ev ((-1 : ℤ[X]) ^ m)) * (1 - X : F[X]) ^ m * _) =
        C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C D⁻¹ * _) by
      have hsign : ev ((-1 : ℤ[X]) ^ m) = (-1 : F) ^ m := by simp [ev]
      rw [hsign]; ring]
    congr 1
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [← map_mul]; congr 1
      simp only [D, DenOdd, ev, map_mul, map_pow, map_sub, map_one, Polynomial.evalRingHom_apply, eval_X]
      have hne_p : (s ^ 2 - 1) ^ expOdd m ≠ 0 := pow_ne_zero _ hs2
      field_simp [hs0, hne_p]
    · apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hm2 : 2 ≤ m := by omega
      rw [← mul_assoc, ← map_mul]; congr 2
      simp only [D, DenOdd, ev, map_mul, map_pow, map_sub, map_one, map_intCast,
        Polynomial.evalRingHom_apply, eval_X, eval_C]
      have hpow1 : s ^ (2 * j) = s * s ^ (2 * j - 1) := by
        rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      have hpow2 : (s ^ 2 - 1) ^ expOdd m = (s ^ 2 - 1) ^ (2 * m - 2 - 2 * j) * (s ^ 2 - 1) ^ (2 * j - 1) := by
        rw [← pow_add]; congr 1; unfold expOdd; omega
      rw [hpow1, hpow2]
      have hne1 : (s ^ 2 - 1) ^ (2 * m - 2 - 2 * j) ≠ 0 := pow_ne_zero _ hs2
      have hne2 : (s ^ 2 - 1) ^ (2 * j - 1) ≠ 0 := pow_ne_zero _ hs2
      field_simp [hs0, hne1, hne2]
  -- Now prove `(1 + (X - 1) * dv * Av).coeff d = 0` for all `d < m`!
  have hAv_mod : ∀ d < m, Av.coeff d =
      (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C (γ * (2 : F)⁻¹) + C s0 * Sv)).coeff d := by
    intro d hd
    have hsign_pow : (X - 1 : F[X]) ^ m = C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m := by
      have : (X - 1 : F[X]) = C (-1 : F) * (1 - X : F[X]) := by simp; ring
      rw [this, mul_pow, ← map_pow]
    have hγ2 : C γ = C (γ * (2 : F)⁻¹) + C (γ * (2 : F)⁻¹) := by
      rw [← map_add]; congr 1; field_simp [h2]; ring
    simp only [Av, coeff_sub, hdv_mod d hd]
    rw [hsign_pow, ← coeff_sub]
    congr 1
    rw [hγ2]; ring
  have hSv_sq : ∀ d < m, (Sv ^ 2).coeff d = (1 - 4 * Yv).coeff d := by
    intro d hd
    have hsq : Sv ^ 2 = (((1 - 2 * X * catalanPoly (m - 1)) ^ 2).map (Int.castRingHom F)).comp Yv := by
      unfold Sv
      rw [Polynomial.map_pow, Polynomial.pow_comp]
    rw [hsq]
    have hagree : ∀ k < m, (((1 - 2 * X * catalanPoly (m - 1)) ^ 2).map (Int.castRingHom F)).coeff k =
        ((1 - 4 * X : ℤ[X]).map (Int.castRingHom F)).coeff k := by
      intro k hk
      rw [coeff_map, coeff_map, catalan_poly_sq_mod (m - 1) k (by omega)]
    rw [comp_coeff_congr_mod hYv0 hagree d hd]
    simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_X, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp]
  have hprod_mod : ∀ d < m, (dv * Av).coeff d =
      ((1 - X : F[X]) ^ (2 * m) * (1 + (QoddV m).map (Int.castRingHom F))).coeff d := by
    intro d hd
    rw [mul_coeff_congr_mod hdv_mod hAv_mod d hd]
    have halg : (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C (γ * (2 : F)⁻¹) - C s0 * Sv)) *
        (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C (γ * (2 : F)⁻¹) + C s0 * Sv)) =
        (1 - X : F[X]) ^ (2 * m) * (C ((γ * (2 : F)⁻¹) ^ 2) - C (s0 ^ 2) * Sv ^ 2) := by
      have hs2' : C ((-1 : F) ^ m) * C ((-1 : F) ^ m) = (1 : F[X]) := by
        rw [← map_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
      have h2m : (1 - X : F[X]) ^ m * (1 - X : F[X]) ^ m = (1 - X : F[X]) ^ (2 * m) := by
        rw [← pow_add, two_mul]
      calc _ = (C ((-1 : F) ^ m) * C ((-1 : F) ^ m)) * ((1 - X : F[X]) ^ m * (1 - X : F[X]) ^ m) *
                ((C (γ * (2 : F)⁻¹)) ^ 2 - (C s0) ^ 2 * Sv ^ 2) := by ring
        _ = (1 - X : F[X]) ^ (2 * m) * (C ((γ * (2 : F)⁻¹) ^ 2) - C (s0 ^ 2) * Sv ^ 2) := by
            rw [hs2', one_mul, h2m, ← map_pow, ← map_pow]
    rw [halg]
    apply mul_coeff_congr_mod (fun _ _ => rfl) _ d hd
    intro i hi
    rw [coeff_sub, coeff_C_mul, hSv_sq i hi, ← coeff_C_mul, ← coeff_sub]
    congr 1
    have h4 : C (s0 ^ 2) * (4 * Yv) = (QoddV m).map (Int.castRingHom F) := by
      simp only [Yv, s0, ← mul_assoc, ← map_mul]
      have h1 : s0 ^ 2 * 4 * (s ^ 2 * ((s ^ 2 - 1) ^ 2)⁻¹) = 1 := by
        simp only [s0]; field_simp [h2, hs0, hs2]
      calc C (s0 ^ 2) * (4 * (C (s ^ 2 * ((s ^ 2 - 1) ^ 2)⁻¹) * (QoddV m).map (Int.castRingHom F)))
          = C (s0 ^ 2 * 4 * (s ^ 2 * ((s ^ 2 - 1) ^ 2)⁻¹)) * (QoddV m).map (Int.castRingHom F) := by
            simp only [map_mul, map_ofNat]; ring
        _ = (QoddV m).map (Int.castRingHom F) := by rw [h1, map_one, one_mul]
    calc C ((γ * (2 : F)⁻¹) ^ 2) - C (s0 ^ 2) * (1 - 4 * Yv)
        = C ((γ * (2 : F)⁻¹) ^ 2 - s0 ^ 2) + C (s0 ^ 2) * (4 * Yv) := by rw [map_sub]; ring
      _ = 1 + (QoddV m).map (Int.castRingHom F) := by rw [hγ_s0, map_one, h4]
  have hvanish : ∀ d < m, (1 + (X - 1 : F[X]) * dv * Av).coeff d = 0 := by
    intro d hd
    rw [coeff_add, mul_assoc, mul_coeff_congr_mod (fun _ _ => rfl) hprod_mod d hd]
    have hneg : (X - 1 : F[X]) * ((1 - X : F[X]) ^ (2 * m) * (1 + (QoddV m).map (Int.castRingHom F))) =
        -(((1 - X : ℤ[X]) ^ (2 * m + 1) * (1 + QoddV m)).map (Int.castRingHom F)) := by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X, pow_succ']
      ring
    rw [hneg, coeff_neg, coeff_map, QoddV_inv_mod m d hd]
    cases d with
    | zero => simp
    | succ d' => simp
  -- Since `∀ d < m, (1 + (X - 1) * dv * Av).coeff d = 0`, `X^m ∣ 1 + (X - 1) * dv * Av`,
  -- and composing with `X ↦ 1 + X` yields `(1 + X)^m ∣ 1 + X * du * Au`!
  have hXm_dvd : (X : F[X]) ^ m ∣ 1 + (X - 1 : F[X]) * dv * Av := by
    rw [Polynomial.X_pow_dvd_iff]; exact hvanish
  rcases hXm_dvd with ⟨q, hq⟩
  refine ⟨q.comp (1 + X), ?_⟩
  have hc := congrArg (Polynomial.comp · (1 + X)) hq
  simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.pow_comp, add_sub_cancel_left] at hc
  rw [← hdu_eq, ← hAu_eq] at hc
  exact hc

end OddCatalanFamily

section EvenCatalanFamily

/-- `Q_even_v m = ∑_{k=1}^{m-2} C(2m - 1 + k, k) v^k ∈ ℤ[v]` (truncation of `(1 - v)^{-2m} - 1`). -/
def QevenV (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Ico 1 (m - 1), C (Nat.choose (2 * m - 1 + k) k : ℤ) * X ^ k

lemma QevenV_coeff (m k : ℕ) :
    (QevenV m).coeff k = if 1 ≤ k ∧ k < m - 1 then (Nat.choose (2 * m - 1 + k) k : ℤ) else 0 := by
  unfold QevenV
  rw [finset_sum_coeff]
  by_cases hk : 1 ≤ k ∧ k < m - 1
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [coeff_C_mul]
    · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_Ico.mpr hk) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_Ico.mp hi
    simp [coeff_C_mul, coeff_X_pow, show i ≠ k by intro heq; subst heq; exact hk hi']

/-- Key inverse identity mod `v^{m-1}`: `(1 - v)^{2m} * (1 + Q_even_v m) ≡ 1 (mod v^{m-1})`. -/
lemma QevenV_inv_mod (m : ℕ) (hm : 2 ≤ m) :
    ∀ d < m - 1, ((1 - X : ℤ[X]) ^ (2 * m) * (1 + QevenV m)).coeff d = (1 : ℤ[X]).coeff d := by
  have hQ0 : ((1 + X : ℤ[X]) ^ (2 * m)).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp
  have hconv := seriesDivUnit_conv (1 : ℤ[X]) ((1 + X) ^ (2 * m)) hQ0
  rw [seriesDivUnit_one_pow (2 * m) (by omega)] at hconv
  intro d hd
  rw [coeff_mul]
  have hneg : ∀ k, ((1 - X : ℤ[X]) ^ (2 * m)).coeff k =
      (-1 : ℤ) ^ k * ((1 + X : ℤ[X]) ^ (2 * m)).coeff k := by
    intro k
    have hcomp : (1 - X : ℤ[X]) ^ (2 * m) = ((1 + X : ℤ[X]) ^ (2 * m)).comp (-X) := by
      simp [sub_eq_add_neg]
    rw [hcomp]
    have hcoeff_neg : ∀ (P : ℤ[X]) (k : ℕ), (P.comp (-X)).coeff k = (-1 : ℤ) ^ k * P.coeff k := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        intro k; rw [Polynomial.add_comp, coeff_add, coeff_add, ih₁ k, ih₂ k]; ring
      | monomial r a =>
        intro k
        rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow, ← mul_assoc,
            show C a * (-1 : ℤ[X]) ^ r = C (a * (-1 : ℤ) ^ r) by simp, coeff_C_mul,
            coeff_X_pow, coeff_monomial]
        split_ifs with h
        · subst h; ring
        · simp
    exact hcoeff_neg _ k
  have h1Q : ∀ k < m - 1, (1 + QevenV m).coeff k = (-1 : ℤ) ^ k * binomNegSeq (2 * m) k := by
    intro k hk
    rw [coeff_add, coeff_one, QevenV_coeff]
    unfold binomNegSeq
    have hsign : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hch : Nat.choose (2 * m - 1 + k) (2 * m - 1) = Nat.choose (2 * m - 1 + k) k := by
      rw [← Nat.choose_symm_add, add_comm]
    rw [← mul_assoc, hsign, one_mul, hch]
    cases k with
    | zero => simp
    | succ k' => simp [show 1 ≤ k' + 1 ∧ k' + 1 < m - 1 by omega]
  have hsum : ∑ x ∈ Finset.antidiagonal d,
      ((1 - X : ℤ[X]) ^ (2 * m)).coeff x.1 * (1 + QevenV m).coeff x.2 =
      (-1 : ℤ) ^ d * ∑ i ∈ Finset.range (d + 1),
        ((1 + X : ℤ[X]) ^ (2 * m)).coeff i * binomNegSeq (2 * m) (d - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((1 - X : ℤ[X]) ^ (2 * m)).coeff a * (1 + QevenV m).coeff b), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hneg i, h1Q (d - i) (by omega)]
    have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (d - i) = (-1 : ℤ) ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc (-1 : ℤ) ^ i * ((1 + X : ℤ[X]) ^ (2 * m)).coeff i *
          ((-1 : ℤ) ^ (d - i) * binomNegSeq (2 * m) (d - i))
        = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (d - i)) *
          (((1 + X : ℤ[X]) ^ (2 * m)).coeff i * binomNegSeq (2 * m) (d - i)) := by ring
      _ = (-1 : ℤ) ^ d * (((1 + X : ℤ[X]) ^ (2 * m)).coeff i * binomNegSeq (2 * m) (d - i)) := by
          rw [hpow]
  rw [hsum, hconv d]
  cases d with
  | zero => simp
  | succ d' => simp

/-- Denominator exponent `e_even m = 2*(m - 1) - 3` (`0` for `m = 2`, `2m - 5` for `m ≥ 3`). -/
def expEven (m : ℕ) : ℕ := 2 * (m - 1) - 3

/-- Top `s`-degree `d_even m = 2 + 2 * expEven m` (`2` for `m = 2`, `4m - 8` for `m ≥ 3`). -/
def sDegEven (m : ℕ) : ℕ := 2 + 2 * expEven m

/-- Integer polynomial denominator `D_even(s) = s * (s^2 + 1)^{e_even m} ∈ ℤ[s]`. -/
def DenEven (m : ℕ) : ℤ[X] := X * (X ^ 2 + 1) ^ expEven m

/-- Pure-integer Catalan polynomial `d0_v(v; s) ∈ ℤ[s][v]` (truncated mod `v^{m-1}`). -/
def d0vEvenZ (m : ℕ) : Polynomial ℤ[X] :=
  let s : ℤ[X] := X
  let s2p1 : ℤ[X] := s ^ 2 + 1
  let r : ℕ := m - 1
  let e : ℕ := expEven m
  let Qv : Polynomial ℤ[X] := (QevenV m).map C
  let series : Polynomial ℤ[X] :=
    C (s2p1 ^ e) +
    ∑ j ∈ Finset.Ico 1 r,
      C (C ((-1 : ℤ) ^ (j - 1) * (catalan (j - 1) : ℤ)) * s ^ (2 * j) *
        s2p1 ^ (2 * r - 2 - 2 * j)) * Qv ^ j
  truncPoly r (C ((-1 : ℤ[X]) ^ m) * ((1 - X : ℤ[X]).map C) ^ m * series)

def d0uEvenZ (m : ℕ) : Polynomial ℤ[X] :=
  (d0vEvenZ m).comp (1 + X)

/-- Pure-integer `D_even(s) d_u(u; s) ∈ ℤ[s][u]` with constant term `D_even(s)`. -/
def duEvenZ (m : ℕ) : Polynomial ℤ[X] :=
  d0uEvenZ m + C (DenEven m - (d0uEvenZ m).coeff 0) * (1 + X) ^ (m - 1)

/-- Pure-integer Catalan polynomial `D_even(s) A_u(u; s) ∈ ℤ[s][u]`. -/
def AuEvenZ (m : ℕ) : Polynomial ℤ[X] :=
  C ((X ^ 2 - 1) * (X ^ 2 + 1) ^ expEven m) * X ^ m + duEvenZ m

lemma duEvenZ_coeff_zero (m : ℕ) : (duEvenZ m).coeff 0 = DenEven m := by
  unfold duEvenZ
  rw [coeff_add, coeff_C_mul]
  have h0 : ((1 + X : Polynomial ℤ[X]) ^ (m - 1)).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]; simp
  rw [h0, mul_one]; ring

lemma AuEvenZ_coeff_zero (m : ℕ) (hm : 2 ≤ m) : (AuEvenZ m).coeff 0 = DenEven m := by
  unfold AuEvenZ
  rw [coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, zero_add, duEvenZ_coeff_zero]

lemma duEvenZ_u_deg (m : ℕ) (hm : 2 ≤ m) : ∀ j ≥ m, (duEvenZ m).coeff j = 0 := by
  have hd0 : ∀ j ≥ m - 1, (d0uEvenZ m).coeff j = 0 := by
    intro j hj
    unfold d0uEvenZ
    have hPeq : d0vEvenZ m = ∑ k ∈ Finset.range (m - 1), C ((d0vEvenZ m).coeff k) * X ^ k := by
      ext k; rw [finset_sum_coeff]
      by_cases hk : k < m - 1
      · rw [Finset.sum_eq_single k]
        · simp [coeff_C_mul]
        · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [d0vEvenZ, truncPoly_coeff, if_neg hk]
        symm; apply Finset.sum_eq_zero; intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [coeff_C_mul, coeff_X_pow, show i ≠ k by omega]
    rw [hPeq, Polynomial.sum_comp, finset_sum_coeff]
    apply Finset.sum_eq_zero; intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, coeff_C_mul]
    have hdeg_le : ((1 + X : Polynomial ℤ[X]) ^ k).natDegree ≤ k := by
      calc ((1 + X : Polynomial ℤ[X]) ^ k).natDegree
          ≤ k * (1 + X : Polynomial ℤ[X]).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 1 := Nat.mul_le_mul_left _ (by rw [add_comm]; exact Polynomial.natDegree_X_add_C_le 1)
        _ = k := mul_one k
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  intro j hj
  unfold duEvenZ
  rw [coeff_add, hd0 j (by omega), zero_add, coeff_C_mul]
  have hdeg_le : ((1 + X : Polynomial ℤ[X]) ^ (m - 1)).natDegree ≤ m - 1 := by
    calc ((1 + X : Polynomial ℤ[X]) ^ (m - 1)).natDegree
        ≤ (m - 1) * (1 + X : Polynomial ℤ[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (m - 1) * 1 := Nat.mul_le_mul_left _ (by rw [add_comm]; exact Polynomial.natDegree_X_add_C_le 1)
      _ = m - 1 := mul_one _
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

lemma AuEvenZ_u_deg (m : ℕ) (hm : 2 ≤ m) : ∀ j > m, (AuEvenZ m).coeff j = 0 := by
  intro j hj
  unfold AuEvenZ
  rw [coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero,
      duEvenZ_u_deg m hm j (by omega), add_zero]

/-- Exact `s`-degree bound: EVERY `u`-coefficient of `duEvenZ m` has `s`-degree `< sDegEven m`! -/
lemma duEvenZ_s_deg (m : ℕ) (hm : 2 ≤ m) :
    ∀ j, ∀ d ≥ sDegEven m, ((duEvenZ m).coeff j).coeff d = 0 := by
  have hs2p1_deg : ∀ r : ℕ, ∀ d > 2 * r, (((X : ℤ[X]) ^ 2 + 1) ^ r).coeff d = 0 := by
    intro r d hd
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (((X : ℤ[X]) ^ 2 + 1) ^ r).natDegree
        ≤ r * ((X : ℤ[X]) ^ 2 + 1).natDegree := Polynomial.natDegree_pow_le
      _ ≤ r * 2 := Nat.mul_le_mul_left _ ((Polynomial.natDegree_add_le _ _).trans
          (max_le Polynomial.natDegree_X_pow_le (by simp)))
      _ < d := by omega
  have hd0v : ∀ k, ∀ d ≥ sDegEven m, ((d0vEvenZ m).coeff k).coeff d = 0 := by
    have hpoly_deg_lt : ∀ (P : Polynomial ℤ[X]) (B : ℕ),
        (∀ k, ∀ d ≥ B, (P.coeff k).coeff d = 0) →
        ∀ (Q : ℤ[X]) (k : ℕ), ∀ d ≥ B, ((Q.map C * P).coeff k).coeff d = 0 := by
      intro P B hP Q k d hd
      rw [coeff_mul, finset_sum_coeff]
      apply Finset.sum_eq_zero; intro x _
      rw [coeff_map, coeff_C_mul, hP x.2 d hd, mul_zero]
    have hser : ∀ k, ∀ d ≥ sDegEven m,
        (((C (((X : ℤ[X]) ^ 2 + 1) ^ expEven m) +
          ∑ j ∈ Finset.Ico 1 (m - 1),
            C (C ((-1 : ℤ) ^ (j - 1) * (catalan (j - 1) : ℤ)) * X ^ (2 * j) *
              ((X : ℤ[X]) ^ 2 + 1) ^ (2 * (m - 1) - 2 - 2 * j)) *
              ((QevenV m).map C) ^ j : Polynomial ℤ[X]).coeff k).coeff d) = 0 := by
      intro k d hd
      rw [coeff_add, finset_sum_coeff, coeff_add, finset_sum_coeff]
      have h1 : ((C (((X : ℤ[X]) ^ 2 + 1) ^ expEven m) : Polynomial ℤ[X]).coeff k).coeff d = 0 := by
        rw [coeff_C]; split_ifs
        · exact hs2p1_deg (expEven m) d (by unfold sDegEven at hd; omega)
        · simp
      rw [h1, zero_add]
      apply Finset.sum_eq_zero; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hm3 : 3 ≤ m := by omega
      have hQpow : (((QevenV m).map C) ^ j : Polynomial ℤ[X]) = ((QevenV m) ^ j).map C := by
        simp [Polynomial.map_pow]
      rw [hQpow, coeff_C_mul, coeff_map, coeff_mul_C]
      have hdeg_s : ((C ((-1 : ℤ) ^ (j - 1) * (catalan (j - 1) : ℤ)) * X ^ (2 * j) *
          ((X : ℤ[X]) ^ 2 + 1) ^ (2 * (m - 1) - 2 - 2 * j) : ℤ[X]).coeff d) = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (C ((-1 : ℤ) ^ (j - 1) * (catalan (j - 1) : ℤ)) * X ^ (2 * j) *
              ((X : ℤ[X]) ^ 2 + 1) ^ (2 * (m - 1) - 2 - 2 * j) : ℤ[X]).natDegree
            ≤ (0 + 2 * j) + (2 * (m - 1) - 2 - 2 * j) * 2 := by
              refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
              · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (by simp) Polynomial.natDegree_X_pow_le)
              · exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
                  ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_pow_le (by simp))))
          _ < d := by unfold sDegEven expEven at hd; omega
      rw [hdeg_s, zero_mul]
    intro k d hd
    unfold d0vEvenZ
    rw [truncPoly_coeff]
    split_ifs with hkm
    · have hfac : C ((-1 : ℤ[X]) ^ m) * ((1 - X : ℤ[X]).map C) ^ m =
          (((-1 : ℤ) ^ m • (1 - X : ℤ[X]) ^ m)).map C := by
        simp [Polynomial.map_pow, zsmul_eq_mul, Polynomial.map_mul, map_pow]
      rw [hfac]
      exact hpoly_deg_lt _ (sDegEven m) hser _ k d hd
    · simp
  have hd0u : ∀ j, ∀ d ≥ sDegEven m, ((d0uEvenZ m).coeff j).coeff d = 0 := by
    intro j d hd
    unfold d0uEvenZ
    have hPeq : d0vEvenZ m = ∑ k ∈ Finset.range (m - 1), C ((d0vEvenZ m).coeff k) * X ^ k := by
      ext k; rw [finset_sum_coeff]
      by_cases hk : k < m - 1
      · rw [Finset.sum_eq_single k]
        · simp [coeff_C_mul]
        · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, hne]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [d0vEvenZ, truncPoly_coeff, if_neg hk]
        symm; apply Finset.sum_eq_zero; intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [coeff_C_mul, coeff_X_pow, show i ≠ k by omega]
    rw [hPeq, Polynomial.sum_comp, finset_sum_coeff, finset_sum_coeff]
    apply Finset.sum_eq_zero; intro k _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, coeff_C_mul]
    have h1X : ((1 + X : Polynomial ℤ[X]) ^ k).coeff j = C (Nat.choose k j : ℤ) := by
      have : ((1 + X : Polynomial ℤ[X]) ^ k) = ((1 + X : ℤ[X]) ^ k).map C := by simp
      rw [this, coeff_map]; congr 1
      rw [add_comm, add_pow]; simp only [one_pow, mul_one, finset_sum_coeff, coeff_X_pow_mul_C]
      rw [Finset.sum_eq_single j]
      · by_cases hj : j ≤ k
        · simp [coeff_X_pow, hj]
        · simp [Nat.choose_eq_zero_of_lt (by omega)]
      · intro b _ hne; simp [coeff_X_pow, hne.symm]
      · intro hnot
        have hgt : k < j := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
    rw [h1X, coeff_mul_C, hd0v k d hd, zero_mul]
  have hDen_deg : ∀ d ≥ sDegEven m, (DenEven m).coeff d = 0 := by
    intro d hd
    unfold DenEven
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (X * ((X : ℤ[X]) ^ 2 + 1) ^ expEven m).natDegree
        ≤ (X : ℤ[X]).natDegree + (((X : ℤ[X]) ^ 2 + 1) ^ expEven m).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + expEven m * 2 := Nat.add_le_add Polynomial.natDegree_X_le
          (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
            ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_pow_le (by simp)))))
      _ < d := by unfold sDegEven at hd; omega
  intro j d hd
  unfold duEvenZ
  rw [coeff_add, coeff_add, hd0u j d hd, zero_add, coeff_C_mul]
  have h1X : ((1 + X : Polynomial ℤ[X]) ^ (m - 1)).coeff j = C (Nat.choose (m - 1) j : ℤ) := by
    have : ((1 + X : Polynomial ℤ[X]) ^ (m - 1)) = ((1 + X : ℤ[X]) ^ (m - 1)).map C := by simp
    rw [this, coeff_map]; congr 1
    rw [add_comm, add_pow]; simp only [one_pow, mul_one, finset_sum_coeff, coeff_X_pow_mul_C]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j ≤ m - 1
      · simp [coeff_X_pow, hj]
      · simp [Nat.choose_eq_zero_of_lt (by omega)]
    · intro b _ hne; simp [coeff_X_pow, hne.symm]
    · intro hnot
      have hgt : m - 1 < j := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  rw [h1X, coeff_mul_C, coeff_sub, hDen_deg d hd, hd0u 0 d hd, sub_self, zero_mul]

lemma rev_AuEvenZ_s_top (m : ℕ) (hm : 2 ≤ m) :
    (∀ j, ∀ d > sDegEven m, ((revPolyR m (AuEvenZ m)).coeff j).coeff d = 0) ∧
    (∀ j, ((revPolyR m (AuEvenZ m)).coeff j).coeff (sDegEven m) = if j = 0 then 1 else 0) := by
  have htop_lead : (((X : ℤ[X]) ^ 2 - 1) * ((X : ℤ[X]) ^ 2 + 1) ^ expEven m).coeff (sDegEven m) = 1 ∧
      ∀ d > sDegEven m, (((X : ℤ[X]) ^ 2 - 1) * ((X : ℤ[X]) ^ 2 + 1) ^ expEven m).coeff d = 0 := by
    have hmon1 : ((X : ℤ[X]) ^ 2 - 1).Monic := by
      have : ((X : ℤ[X]) ^ 2 - 1) = (X : ℤ[X]) ^ 2 + C (-1 : ℤ) := by simp [sub_eq_add_neg]
      rw [this]; exact Polynomial.monic_X_pow_add_C (-1) (by omega)
    have hdeg1 : ((X : ℤ[X]) ^ 2 - 1).natDegree = 2 := by
      have : ((X : ℤ[X]) ^ 2 - 1) = (X : ℤ[X]) ^ 2 + C (-1 : ℤ) := by simp [sub_eq_add_neg]
      rw [this]; exact Polynomial.natDegree_X_pow_add_C
    have hmon2 : (((X : ℤ[X]) ^ 2 + 1) ^ expEven m).Monic :=
      (Polynomial.monic_X_pow_add_C 1 (by omega)).pow _
    have hdeg2 : (((X : ℤ[X]) ^ 2 + 1) ^ expEven m).natDegree = 2 * expEven m := by
      rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_pow_add_C 1 (by omega)),
          Polynomial.natDegree_X_pow_add_C, mul_comm]
    have hmon : (((X : ℤ[X]) ^ 2 - 1) * ((X : ℤ[X]) ^ 2 + 1) ^ expEven m).Monic := hmon1.mul hmon2
    have hdeg : (((X : ℤ[X]) ^ 2 - 1) * ((X : ℤ[X]) ^ 2 + 1) ^ expEven m).natDegree = sDegEven m := by
      rw [hmon1.natDegree_mul hmon2, hdeg1, hdeg2]; rfl
    refine ⟨?_, fun d hd => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
    rw [← hdeg]; exact hmon.leadingCoeff
  constructor
  · intro j d hd
    rw [revPolyR_coeff]
    split_ifs with hjm
    · unfold AuEvenZ
      rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_add, duEvenZ_s_deg m hm _ d (by omega), add_zero]
      split_ifs
      · rw [mul_one]; exact htop_lead.2 d hd
      · simp
    · simp
  · intro j
    rw [revPolyR_coeff]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos (Nat.zero_le m), Nat.sub_zero, if_pos rfl]
      unfold AuEvenZ
      rw [coeff_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_add,
          duEvenZ_s_deg m hm m (sDegEven m) le_rfl, add_zero]
      exact htop_lead.1
    · rw [if_neg hj0]
      split_ifs with hjm
      · unfold AuEvenZ
        rw [coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, zero_add,
            duEvenZ_s_deg m hm _ (sDegEven m) le_rfl]
      · simp

/-- **Even Taylor–Hensel Divisibility**: For any field `F` with `2 ≠ 0` and any `s ∈ F` with
`s ≠ 0` and `s^2 + 1 ≠ 0`, let `D = DenEven m` evaluated at `s`. Then `X * (1 + X^2)^{m-1}`
divides `d(X^2) * A_u(X^2) - 1` in `F[X]`! -/
theorem even_taylor_hensel_dvd {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (s : F) (hs0 : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) :
    let ev : ℤ[X] →+* F := Polynomial.evalRingHom s
    let D : F := ev (DenEven m)
    let du : F[X] := C D⁻¹ * (duEvenZ m).map ev
    let Au : F[X] := C D⁻¹ * (AuEvenZ m).map ev
    expandEvenOdd 1 ((1 + X : F[X]) ^ (m - 1)) ∣ expandEvenOdd 0 du * expandEvenOdd 0 Au - 1 := by
  intro ev D du Au
  have hD_ne : D ≠ 0 := by
    simp only [D, DenEven, ev, map_mul, map_pow, map_add, map_one, Polynomial.evalRingHom_apply,
      eval_X]
    exact mul_ne_zero hs0 (pow_ne_zero _ hs2)
  let r := m - 1
  let d0v : F[X] := C D⁻¹ * (d0vEvenZ m).map ev
  let γ : F := (s ^ 2 - 1) * s⁻¹
  let s0 : F := (s ^ 2 + 1) * (2 * s)⁻¹
  have hs0_ne : s0 ≠ 0 := mul_ne_zero hs2 (inv_ne_zero (mul_ne_zero h2 hs0))
  have hs0_γ : s0 ^ 2 - (γ * (2 : F)⁻¹) ^ 2 = 1 := by
    simp only [γ, s0]; field_simp [h2, hs0]; ring
  let Yv : F[X] := C (-(s ^ 2 * ((s ^ 2 + 1) ^ 2)⁻¹)) * (QevenV m).map (Int.castRingHom F)
  have hYv0 : Yv.coeff 0 = 0 := by
    simp [Yv, coeff_C_mul, coeff_map, QevenV_coeff]
  let Sv : F[X] := ((1 - 2 * X * catalanPoly (r - 1)).map (Int.castRingHom F)).comp Yv
  have hd0v_mod : ∀ d < r, d0v.coeff d =
      (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C s0 * Sv - C (γ * (2 : F)⁻¹))).coeff d := by
    have hlin : C s0 * Sv - C (γ * (2 : F)⁻¹) =
        C s⁻¹ + ∑ j ∈ Finset.Ico 1 r,
          C ((-1 : F) ^ (j - 1) * (catalan (j - 1) : F) * s ^ (2 * j - 1) * ((s ^ 2 + 1) ^ (2 * j - 1))⁻¹) *
            ((QevenV m).map (Int.castRingHom F)) ^ j := by
      have hSv_exp : Sv = 1 - ∑ j ∈ Finset.Ico 1 r, C (2 * (catalan (j - 1) : F)) * Yv ^ j := by
        unfold Sv catalanPoly
        rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_sum]
        rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.mul_comp,
            Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.sum_comp, Finset.mul_sum]
        congr 1
        apply Finset.sum_bij (fun i _ => i + 1)
        · intro i hi; exact Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hi; omega)
        · intro i₁ _ i₂ _ hEq; omega
        · intro j hj; have hj' := Finset.mem_Ico.mp hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
          simp only [Nat.add_sub_cancel, eq_intCast, Int.cast_natCast, map_mul, map_ofNat]
          rw [pow_succ']; ring
      rw [hSv_exp, mul_sub, mul_one, Finset.mul_sum]
      have hconst : C s0 - C (γ * (2 : F)⁻¹) = C s⁻¹ := by
        rw [← map_sub]; congr 1
        simp only [γ, s0]; field_simp [h2, hs0]; ring
      rw [show C s0 - (∑ j ∈ Finset.Ico 1 r, C s0 * (C (2 * (catalan (j - 1) : F)) * Yv ^ j)) - C (γ * (2 : F)⁻¹) =
          (C s0 - C (γ * (2 : F)⁻¹)) + ∑ j ∈ Finset.Ico 1 r, -(C s0 * (C (2 * (catalan (j - 1) : F)) * Yv ^ j)) by
        rw [Finset.sum_neg_distrib]; ring]
      rw [hconst]; congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      simp only [Yv, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, neg_mul_eq_neg_mul]
      rw [← map_neg]; congr 2
      have hneg_pow : (-(s ^ 2 * ((s ^ 2 + 1) ^ 2)⁻¹)) ^ j =
          (-1 : F) ^ j * (s ^ (2 * j) * (((s ^ 2 + 1) ^ 2) ^ j)⁻¹) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, inv_pow]
      rw [hneg_pow]
      have hpow1 : s ^ (2 * j) = s * s ^ (2 * j - 1) := by
        rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      have hpow2 : ((s ^ 2 + 1) ^ 2) ^ j = (s ^ 2 + 1) * (s ^ 2 + 1) ^ (2 * j - 1) := by
        rw [← pow_mul, ← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      have hsign_j : -((-1 : F) ^ j) = (-1 : F) ^ (j - 1) := by
        have : (-1 : F) ^ j = -((-1 : F) ^ (j - 1)) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]; ring
        rw [this, neg_neg]
      rw [hpow1, hpow2]
      have hne_p : (s ^ 2 + 1) ^ (2 * j - 1) ≠ 0 := pow_ne_zero _ hs2
      simp only [s0]
      field_simp [h2, hs0, hs2, hne_p]
      linear_combination (catalan (j - 1) : F) * s ^ (2 * j - 1) * hsign_j
    intro d hd
    have hmap_trunc : (d0vEvenZ m).map ev =
        truncPoly r (C (ev ((-1 : ℤ[X]) ^ m)) * (1 - X : F[X]) ^ m *
          (C (ev ((X ^ 2 + 1) ^ expEven m)) +
            ∑ j ∈ Finset.Ico 1 r,
              C (ev (C ((-1 : ℤ) ^ (j - 1) * (catalan (j - 1) : ℤ)) * X ^ (2 * j) *
                (X ^ 2 + 1) ^ (2 * r - 2 - 2 * j))) *
                ((QevenV m).map (Int.castRingHom F)) ^ j)) := by
      unfold d0vEvenZ
      have hmt : ∀ (P : Polynomial ℤ[X]), (truncPoly r P).map ev = truncPoly r (P.map ev) := by
        intro P; ext k; rw [coeff_map, truncPoly_coeff, truncPoly_coeff]
        split_ifs <;> simp
      rw [hmt]
      congr 1
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_sum, Polynomial.map_map]
      have h1X : (1 - X : ℤ[X]).map (ev.comp C) = (1 - X : F[X]) := by simp
      have hQ : (QevenV m).map (ev.comp C) = (QevenV m).map (Int.castRingHom F) := by
        congr 1; ext; simp
      rw [h1X, hQ]
    rw [show d0v = C D⁻¹ * (d0vEvenZ m).map ev from rfl, hmap_trunc, coeff_C_mul, truncPoly_coeff,
        if_pos hd, ← coeff_C_mul, hlin]
    congr 2
    rw [show C D⁻¹ * (C (ev ((-1 : ℤ[X]) ^ m)) * (1 - X : F[X]) ^ m * _) =
        C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C D⁻¹ * _) by
      have hsign : ev ((-1 : ℤ[X]) ^ m) = (-1 : F) ^ m := by simp [ev]
      rw [hsign]; ring]
    congr 1
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [← map_mul]; congr 1
      simp only [D, DenEven, ev, map_mul, map_pow, map_add, map_one, Polynomial.evalRingHom_apply, eval_X]
      have hne_p : (s ^ 2 + 1) ^ expEven m ≠ 0 := pow_ne_zero _ hs2
      field_simp [hs0, hne_p]
    · apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hm3 : 3 ≤ m := by omega
      rw [← mul_assoc, ← map_mul]; congr 2
      simp only [D, DenEven, ev, map_mul, map_pow, map_add, map_one, map_intCast,
        Polynomial.evalRingHom_apply, eval_X, eval_C, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast]
      have hpow1 : s ^ (2 * j) = s * s ^ (2 * j - 1) := by
        rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      have hpow2 : (s ^ 2 + 1) ^ expEven m = (s ^ 2 + 1) ^ (2 * r - 2 - 2 * j) * (s ^ 2 + 1) ^ (2 * j - 1) := by
        rw [← pow_add]; congr 1; unfold expEven; omega
      rw [hpow1, hpow2]
      have hne1 : (s ^ 2 + 1) ^ (2 * r - 2 - 2 * j) ≠ 0 := pow_ne_zero _ hs2
      have hne2 : (s ^ 2 + 1) ^ (2 * j - 1) ≠ 0 := pow_ne_zero _ hs2
      field_simp [hs0, hne1, hne2]
  -- Let `dv = du.comp (X - 1)` and `Av = Au.comp (X - 1)`. Notice `dv ≡ d0v (mod X^r)`!
  let ctop : F := D⁻¹ * ev (DenEven m - (d0uEvenZ m).coeff 0)
  let dv : F[X] := d0v + C ctop * X ^ r
  let Av : F[X] := C γ * (X - 1 : F[X]) ^ m + dv
  have hdu_eq : du = dv.comp (1 + X) := by
    simp only [du, dv, d0v, duEvenZ, d0uEvenZ, ctop, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hAu_eq : Au = Av.comp (1 + X) := by
    simp only [Au, Av, AuEvenZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sub_comp,
      Polynomial.one_comp, add_sub_cancel_left]
    rw [← hdu_eq]
    have hcoeff : D⁻¹ * ev ((X ^ 2 - 1) * (X ^ 2 + 1) ^ expEven m) = γ := by
      simp only [D, DenEven, γ, ev, map_mul, map_add, map_sub, map_pow, map_one,
        Polynomial.evalRingHom_apply, eval_X]
      have hpow_ne : (s ^ 2 + 1) ^ expEven m ≠ 0 := pow_ne_zero _ hs2
      field_simp [hs0, hpow_ne]
    simp only [mul_add, ← mul_assoc, ← map_mul, hcoeff]
  have hdv_mod : ∀ d < r, dv.coeff d =
      (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C s0 * Sv - C (γ * (2 : F)⁻¹))).coeff d := by
    intro d hd
    simp only [dv, coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, add_zero]
    exact hd0v_mod d hd
  have hAv_mod : ∀ d < r, Av.coeff d =
      (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C s0 * Sv + C (γ * (2 : F)⁻¹))).coeff d := by
    intro d hd
    have hsign_pow : (X - 1 : F[X]) ^ m = C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m := by
      have : (X - 1 : F[X]) = C (-1 : F) * (1 - X : F[X]) := by simp; ring
      rw [this, mul_pow, ← map_pow]
    have hγ2 : C γ = C (γ * (2 : F)⁻¹) + C (γ * (2 : F)⁻¹) := by
      rw [← map_add]; congr 1; field_simp [h2]; ring
    simp only [Av, coeff_add, hdv_mod d hd]
    rw [hsign_pow, ← coeff_add]
    congr 1; rw [hγ2]; ring
  have hSv_sq : ∀ d < r, (Sv ^ 2).coeff d = (1 - 4 * Yv).coeff d := by
    intro d hd
    have hsq : Sv ^ 2 = (((1 - 2 * X * catalanPoly (r - 1)) ^ 2).map (Int.castRingHom F)).comp Yv := by
      unfold Sv; rw [Polynomial.map_pow, Polynomial.pow_comp]
    rw [hsq]
    have hagree : ∀ k < r, (((1 - 2 * X * catalanPoly (r - 1)) ^ 2).map (Int.castRingHom F)).coeff k =
        ((1 - 4 * X : ℤ[X]).map (Int.castRingHom F)).coeff k := by
      intro k hk
      rw [coeff_map, coeff_map, catalan_poly_sq_mod (r - 1) k (by omega)]
    rw [comp_coeff_congr_mod hYv0 hagree d hd]
    simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_X, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp]
  have hprod_mod : ∀ d < r, (dv * Av).coeff d =
      (((1 - X : ℤ[X]) ^ (2 * m) * (1 + QevenV m)).map (Int.castRingHom F)).coeff d := by
    intro d hd
    rw [mul_coeff_congr_mod hdv_mod hAv_mod d hd]
    have halg : (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C s0 * Sv - C (γ * (2 : F)⁻¹))) *
        (C ((-1 : F) ^ m) * (1 - X : F[X]) ^ m * (C s0 * Sv + C (γ * (2 : F)⁻¹))) =
        (1 - X : F[X]) ^ (2 * m) * (C (s0 ^ 2) * Sv ^ 2 - C ((γ * (2 : F)⁻¹) ^ 2)) := by
      have hs2' : C ((-1 : F) ^ m) * C ((-1 : F) ^ m) = (1 : F[X]) := by
        rw [← map_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
      have h2m : (1 - X : F[X]) ^ m * (1 - X : F[X]) ^ m = (1 - X : F[X]) ^ (2 * m) := by
        rw [← pow_add, two_mul]
      calc _ = (C ((-1 : F) ^ m) * C ((-1 : F) ^ m)) * ((1 - X : F[X]) ^ m * (1 - X : F[X]) ^ m) *
                ((C s0) ^ 2 * Sv ^ 2 - (C (γ * (2 : F)⁻¹)) ^ 2) := by ring
        _ = (1 - X : F[X]) ^ (2 * m) * (C (s0 ^ 2) * Sv ^ 2 - C ((γ * (2 : F)⁻¹) ^ 2)) := by
            rw [hs2', one_mul, h2m, ← map_pow, ← map_pow]
    rw [halg]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X]
    apply mul_coeff_congr_mod (fun _ _ => rfl) _ d hd
    intro i hi
    rw [coeff_sub, coeff_C_mul, hSv_sq i hi, ← coeff_C_mul, ← coeff_sub]
    congr 1
    have h4 : -(C (s0 ^ 2) * (4 * Yv)) = (QevenV m).map (Int.castRingHom F) := by
      simp only [Yv, s0]
      have h1 : -(s0 ^ 2 * 4 * -(s ^ 2 * ((s ^ 2 + 1) ^ 2)⁻¹)) = 1 := by
        simp only [s0]; field_simp [h2, hs0, hs2]
      calc -(C (s0 ^ 2) * (4 * (C (-(s ^ 2 * ((s ^ 2 + 1) ^ 2)⁻¹)) * (QevenV m).map (Int.castRingHom F))))
          = C (-(s0 ^ 2 * 4 * -(s ^ 2 * ((s ^ 2 + 1) ^ 2)⁻¹))) * (QevenV m).map (Int.castRingHom F) := by
            simp only [map_neg, map_mul, map_ofNat]; ring
        _ = (QevenV m).map (Int.castRingHom F) := by rw [h1, map_one, one_mul]
    calc C (s0 ^ 2) * (1 - 4 * Yv) - C ((γ * (2 : F)⁻¹) ^ 2)
        = C (s0 ^ 2 - (γ * (2 : F)⁻¹) ^ 2) + -(C (s0 ^ 2) * (4 * Yv)) := by rw [map_sub]; ring
      _ = 1 + (QevenV m).map (Int.castRingHom F) := by rw [hs0_γ, map_one, h4]
  have hdvd_v : (X : F[X]) ^ r ∣ dv * Av - 1 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, hprod_mod d hd, coeff_map, QevenV_inv_mod m hm d hd]
    cases d with
    | zero => simp
    | succ d' => simp
  rcases hdvd_v with ⟨q, hq⟩
  have hdvd_u : (1 + X : F[X]) ^ r ∣ du * Au - 1 := by
    refine ⟨q.comp (1 + X), ?_⟩
    have hc := congrArg (Polynomial.comp · (1 + X)) hq
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp, Polynomial.pow_comp,
      Polynomial.X_comp] at hc
    rw [← hdu_eq, ← hAu_eq] at hc
    exact hc
  -- Since `du(0) = 1` and `Au(0) = 1`, `X ∣ du * Au - 1` too! And `X` and `(1 + X)^r` are coprime,
  -- so `X * (1 + X)^r ∣ du * Au - 1`; finally compose with `X^2`!
  have hdu0 : du.coeff 0 = 1 := by
    simp only [du, coeff_C_mul, coeff_map, duEvenZ_coeff_zero]; exact inv_mul_cancel₀ hD_ne
  have hAu0 : Au.coeff 0 = 1 := by
    simp only [Au, coeff_C_mul, coeff_map, AuEvenZ_coeff_zero m hm]; exact inv_mul_cancel₀ hD_ne
  have hX_dvd : (X : F[X]) ∣ du * Au - 1 := by
    rw [Polynomial.X_dvd_iff, coeff_sub, coeff_mul_zero, hdu0, hAu0, coeff_one_zero]; ring
  rcases hdvd_u with ⟨q₁, hq₁⟩
  -- Since `(1 + X)^r` has constant term `1`, `q₁.coeff 0 = 0`, so `X ∣ q₁`!
  have hq1_0 : q₁.coeff 0 = 0 := by
    have hc0 := congrArg (fun p => p.coeff 0) hq₁
    rw [coeff_sub, coeff_mul_zero, hdu0, hAu0, coeff_one_zero, coeff_mul_zero] at hc0
    have h1r : ((1 + X : F[X]) ^ r).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp
    rw [h1r, one_mul, mul_one, sub_self] at hc0
    exact hc0.symm
  rcases Polynomial.X_dvd_iff.mpr hq1_0 with ⟨q₂, hq₂⟩
  -- Now compose `du * Au - 1 = (1 + X)^r * (X * q₂)` with `X^2`!
  refine ⟨X * q₂.comp (X ^ 2), ?_⟩
  have hcomp := congrArg (Polynomial.comp · (X ^ 2)) hq₁
  rw [hq₂] at hcomp
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp, Polynomial.pow_comp,
    Polynomial.add_comp, Polynomial.X_comp] at hcomp
  simp only [expandEvenOdd, pow_zero, pow_one, one_mul, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  linear_combination hcomp

end EvenCatalanFamily

section MainTheorem1

/-- Helper: a nonzero polynomial `P ∈ F[X]` over a field `F` of cardinality `> P.natDegree`
(or an infinite field) has a non-root `s ∈ F`! -/
lemma exists_eval_ne_zero_of_natDegree_lt {F : Type*} [Field F] [Fintype F]
    {P : F[X]} (hP : P ≠ 0) (hlt : P.natDegree < Fintype.card F) :
    ∃ s : F, P.eval s ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hcard : Fintype.card F ≤ P.roots.card := by
    have hsub : (Finset.univ : Finset F).val ≤ P.roots := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Finset.count_val, if_pos (Finset.mem_univ a)]
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hP).mpr (hall a))
    exact (Multiset.card_le_card hsub)
  have hle := Polynomial.card_roots' P
  omega

lemma exists_eval_ne_zero_infinite {F : Type*} [Field F] [Infinite F]
    {P : F[X]} (hP : P ≠ 0) :
    ∃ s : F, P.eval s ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hsub : (Set.univ : Set F) ⊆ (P.roots.toFinset : Set F) := by
    intro a _
    simp [(Polynomial.mem_roots hP).mpr (hall a)]
  exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)

/-- Master Theorem 1 (Odd `n = 2m + 1`): works simultaneously for `CharZero F` and finite fields
with `char F = p ≥ n` and `2 * |F| > n^3`! -/
theorem odd_circuit_of_taylor_hensel {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    (hchar : CharZero F ∨ ∃ p : ℕ, Nat.Prime p ∧ CharP F p ∧ 2 * m + 1 ≤ p)
    (hsize : Infinite F ∨ ∃ (_ : Fintype F), (2 * m + 1) ^ 3 < 2 * Fintype.card F) :
    Nonempty (BacktracklessCircuit F (2 * (2 * m + 1) - 4) (2 * m + 1)) := by
  have h2 : (2 : F) ≠ 0 := by
    rcases hchar with hcz | ⟨p, hp, hcp, hle⟩
    · exact two_ne_zero
    · intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  -- Define the master bad-locus polynomial `MasterPoly ∈ ℤ[s]`:
  -- `MasterPoly = s * (s^2 - 1) * (s^2 + 1) * (∏_{k=1}^m H_k^{(1)}(h̃)) * (∏_{k=1}^{m-1} H_k^{(2)}(h̃))`
  let Q_b : Polynomial ℤ[X] := (1 + X) ^ m
  let P_t : Polynomial ℤ[X] := revPolyR m (AuOddZ m)
  let h_t : ℕ → ℤ[X] := seriesDivUnit P_t Q_b
  let H1 (k : ℕ) : ℤ[X] := hankelDet h_t 1 k
  let H2 (k : ℕ) : ℤ[X] := hankelDet h_t 2 k
  let D := sDegOdd m
  have hht := seriesDivUnit_poly_top hm P_t (rev_AuOddZ_s_top m hm).1 (rev_AuOddZ_s_top m hm).2
  have hH1_top : ∀ k, 1 ≤ k → k ≤ m →
      (∀ d > k * D, (H1 k).coeff d = 0) ∧ (H1 k).coeff (k * D) = hankelDet (binomNegSeq m) 1 k := by
    intro k hk1 hkm
    have hM := det_poly_top_coeff (D := D) (hankelMat h_t 1 k) (fun i j d hd => hht.1 _ d hd)
    refine ⟨hM.1, ?_⟩
    rw [hM.2]; unfold hankelDet hankelMat; congr 1; ext i j
    simp [hht.2]
  have hH2_top : ∀ k, 1 ≤ k → k ≤ m - 1 →
      (∀ d > k * D, (H2 k).coeff d = 0) ∧ (H2 k).coeff (k * D) = hankelDet (binomNegSeq m) 2 k := by
    intro k hk1 hkm
    have hM := det_poly_top_coeff (D := D) (hankelMat h_t 2 k) (fun i j d hd => hht.1 _ d hd)
    refine ⟨hM.1, ?_⟩
    rw [hM.2]; unfold hankelDet hankelMat; congr 1; ext i j
    simp [hht.2]
  -- Map every factor into `F[s]` and prove each is NONZERO with exact `natDegree`!
  let iF : ℤ →+* F := Int.castRingHom F
  let P1F : F[X] := ∏ k ∈ Finset.Icc 1 m, (H1 k).map iF
  let P2F : F[X] := ∏ k ∈ Finset.Icc 1 (m - 1), (H2 k).map iF
  let baseF : F[X] := X * (X ^ 2 - 1) * (X ^ 2 + 1)
  let MasterF : F[X] := baseF * P1F * P2F
  have hH1F_ne : ∀ k ∈ Finset.Icc 1 m, (H1 k).map iF ≠ 0 ∧ ((H1 k).map iF).natDegree ≤ k * D := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨hdeg, hlead⟩ := hH1_top k hk'.1 hk'.2
    have hne_c : ((H1 k).map iF).coeff (k * D) ≠ 0 := by
      rw [coeff_map, hlead]
      apply binomial_hankel_det_ne_zero hm hk'.1 hk'.2
      rcases hchar with hcz | ⟨p, hp, hcp, hle⟩
      · exact Or.inl hcz
      · exact Or.inr ⟨p, hp, hcp, by omega⟩
    refine ⟨fun h0 => hne_c (by rw [h0, coeff_zero]), ?_⟩
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun d hd => by rw [coeff_map, hdeg d hd, map_zero])
  have hH2F_ne : ∀ k ∈ Finset.Icc 1 (m - 1), (H2 k).map iF ≠ 0 ∧ ((H2 k).map iF).natDegree ≤ k * D := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨hdeg, hlead⟩ := hH2_top k hk'.1 hk'.2
    have hne_c : ((H2 k).map iF).coeff (k * D) ≠ 0 := by
      rw [coeff_map, hlead]
      apply binomial_hankel_det_ne_zero hm hk'.1 (by omega)
      rcases hchar with hcz | ⟨p, hp, hcp, hle⟩
      · exact Or.inl hcz
      · exact Or.inr ⟨p, hp, hcp, by omega⟩
    refine ⟨fun h0 => hne_c (by rw [h0, coeff_zero]), ?_⟩
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun d hd => by rw [coeff_map, hdeg d hd, map_zero])
  have hbase_ne : baseF ≠ 0 := by
    have h1 : (X : F[X]) ^ 2 - 1 ≠ 0 := by
      intro h0; have := congrArg (eval 0) h0; simp at this
    have h2' : (X : F[X]) ^ 2 + 1 ≠ 0 := by
      intro h0; have := congrArg (eval 0) h0; simp at this
    exact mul_ne_zero (mul_ne_zero X_ne_zero h1) h2'
  have hP1F_ne : P1F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k hk => (hH1F_ne k hk).1)
  have hP2F_ne : P2F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k hk => (hH2F_ne k hk).1)
  have hMaster_ne : MasterF ≠ 0 := mul_ne_zero (mul_ne_zero hbase_ne hP1F_ne) hP2F_ne
  -- Degree bound: `MasterF.natDegree ≤ 5 + m^2 * D`, and `2 * (5 + m^2 * D) < (2m + 1)^3`!
  have hMaster_deg : MasterF.natDegree ≤ 5 + m ^ 2 * D := by
    have hdeg_base : baseF.natDegree ≤ 5 := by
      unfold baseF
      refine Polynomial.natDegree_mul_le.trans ?_
      have hb1 : (X * ((X : F[X]) ^ 2 - 1)).natDegree ≤ 3 :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_pow_le (by simp))))
      have hb2 : ((X : F[X]) ^ 2 + 1).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_pow_le (by simp))
      omega
    have hdeg_P1 : P1F.natDegree ≤ ∑ k ∈ Finset.Icc 1 m, k * D :=
      Polynomial.natDegree_prod_le.trans (Finset.sum_le_sum (fun k hk => (hH1F_ne k hk).2))
    have hdeg_P2 : P2F.natDegree ≤ ∑ k ∈ Finset.Icc 1 (m - 1), k * D :=
      Polynomial.natDegree_prod_le.trans (Finset.sum_le_sum (fun k hk => (hH2F_ne k hk).2))
    have hsum_k : (∑ k ∈ Finset.Icc 1 m, k) + (∑ k ∈ Finset.Icc 1 (m - 1), k) = m ^ 2 := by
      clear * - hm
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm0 : m' = 0
        · subst hm0; simp
        · have ih' := ih (by omega)
          have h1 : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h2 : Finset.Icc 1 m' = insert m' (Finset.Icc 1 (m' - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp), Nat.add_sub_cancel, h2, Finset.sum_insert (by simp)]
          have : ∑ k ∈ Finset.Icc 1 m', k = m' + ∑ k ∈ Finset.Icc 1 (m' - 1), k := by
            rw [h2, Finset.sum_insert (by simp)]
          nlinarith
    have hsum_D : (∑ k ∈ Finset.Icc 1 m, k * D) + (∑ k ∈ Finset.Icc 1 (m - 1), k * D) = m ^ 2 * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum_k]
    calc MasterF.natDegree
        ≤ (baseF * P1F).natDegree + P2F.natDegree := Polynomial.natDegree_mul_le
      _ ≤ baseF.natDegree + P1F.natDegree + P2F.natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ 5 + m ^ 2 * D := by omega
  -- Extract a non-root `s ∈ F` of `MasterF`!
  have hs_ex : ∃ s : F, MasterF.eval s ≠ 0 := by
    rcases hsize with hinf | ⟨hfin, hcard⟩
    · exact exists_eval_ne_zero_infinite hMaster_ne
    · refine exists_eval_ne_zero_of_natDegree_lt hMaster_ne ?_
      have hbound : 2 * (5 + m ^ 2 * D) ≤ (2 * m + 1) ^ 3 := by
        by_cases hm1 : m = 1
        · subst hm1; simp [D, sDegOdd, expOdd]
        · have hm2 : 2 ≤ m := by omega
          have hD : D = 4 * m - 4 := by unfold D sDegOdd expOdd; omega
          rw [hD]
          have h4m : 4 * m - 4 + 4 = 4 * m := by omega
          nlinarith
      omega
  obtain ⟨s, hs_ne⟩ := hs_ex
  -- Unpack nonvanishing at `s`!
  simp only [MasterF, baseF, P1F, P2F, eval_mul, eval_X, eval_sub, eval_add, eval_pow, eval_one,
    eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hs_ne
  obtain ⟨⟨⟨⟨hs0, hs2m1⟩, hs2p1⟩, hH1s⟩, hH2s⟩ := hs_ne
  -- Instantiate `Au`, `du`, `Bu = (1 + u)^m` at `s`!
  let ev : ℤ[X] →+* F := Polynomial.evalRingHom s
  let Dval : F := ev (DenOdd m)
  have hDval_ne : Dval ≠ 0 := by
    simp only [Dval, DenOdd, ev, map_mul, map_pow, map_sub, map_one, Polynomial.evalRingHom_apply, eval_X]
    exact mul_ne_zero hs0 (pow_ne_zero _ hs2m1)
  let du : F[X] := C Dval⁻¹ * (duOddZ m).map ev
  let Au : F[X] := C Dval⁻¹ * (AuOddZ m).map ev
  let Bu : F[X] := (1 + X) ^ m
  have hQ_rev : revPoly m Bu = (1 + X : F[X]) ^ m := by
    ext j
    rw [revPoly_coeff]
    have hc : ∀ k, ((1 + X : F[X]) ^ m).coeff k = (Nat.choose m k : F) := by
      intro k; rw [add_comm, add_pow]; simp only [one_pow, mul_one, finset_sum_coeff, coeff_X_pow_mul_C]
      rw [Finset.sum_eq_single k]
      · by_cases hk : k ≤ m
        · simp [coeff_X_pow, hk]
        · simp [Nat.choose_eq_zero_of_lt (by omega)]
      · intro b _ hne; simp [coeff_X_pow, hne.symm]
      · intro hnot
        have hgt : m < k := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
    rw [hc j]
    split_ifs with hjm
    · rw [hc (m - j), Nat.choose_symm hjm]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  -- Connect `seriesDivUnit (revPoly m Au) (revPoly m Bu)` to `Dval⁻¹ * ev (h_t j)`!
  have hser_eq : seriesDivUnit (revPoly m Au) (revPoly m Bu) = fun j => Dval⁻¹ * ev (h_t j) := by
    have hrev_eq : revPoly m Au = C Dval⁻¹ * P_t.map ev := by
      ext j
      rw [revPoly_coeff, coeff_C_mul, coeff_map, revPolyR_coeff]
      split_ifs with hjm
      · simp [Au, coeff_C_mul, coeff_map]
      · simp
    have hQb_map : Q_b.map ev = revPoly m Bu := by
      rw [hQ_rev]; simp [Q_b]
    rw [hrev_eq, ← hQb_map]
    have hQ0F : (Q_b.map ev).coeff 0 = 1 := by rw [hQb_map, hQ_rev, coeff_zero_eq_eval_zero]; simp
    symm
    apply eq_seriesDivUnit_of_conv hQ0F
    intro j
    have hQ0Z : Q_b.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [Q_b]
    have hc := congrArg (fun x => Dval⁻¹ * ev x) (seriesDivUnit_conv P_t Q_b hQ0Z j)
    rw [map_sum, Finset.mul_sum] at hc
    rw [coeff_C_mul, coeff_map, ← hc]
    apply Finset.sum_congr rfl; intro i _
    rw [coeff_map, map_mul]; ring
  -- Apply `stieltjes_hankel_odd`!
  have hBu_deg : ∀ j > m, Bu.coeff j = 0 := by
    intro j hj
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc Bu.natDegree ≤ m * (1 + X : F[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left _ (by rw [add_comm]; exact Polynomial.natDegree_X_add_C_le 1)
      _ < j := by omega
  have hBu_lc : Bu.coeff m = 1 := by
    have hmon : Bu.Monic := by
      unfold Bu; rw [add_comm]; exact (Polynomial.monic_X_add_C (1 : F)).pow m
    have hdeg : Bu.natDegree = m := by
      unfold Bu; rw [add_comm, Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C 1),
        Polynomial.natDegree_X_add_C, mul_one]
    rw [← hdeg]; exact hmon.leadingCoeff
  have hBu_0 : Bu.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [Bu]
  have hAu_deg : ∀ j > m, Au.coeff j = 0 := by
    intro j hj; simp [Au, coeff_C_mul, coeff_map, AuOddZ_u_deg m j hj]
  have hh0_ne : seriesDivUnit (revPoly m Au) (revPoly m Bu) 0 ≠ 0 := by
    rw [hser_eq]
    have h0 : h_t 0 = (X ^ 2 + 1) * (X ^ 2 - 1) ^ expOdd m := by
      simp [h_t, seriesDivUnit, P_t, revPolyR_coeff, AuOddZ, duOddZ_u_deg m m le_rfl]
    rw [h0]
    simp only [ev, map_mul, map_add, map_sub, map_pow, map_one, Polynomial.evalRingHom_apply, eval_X]
    exact mul_ne_zero (inv_ne_zero hDval_ne) (mul_ne_zero hs2p1 (pow_ne_zero _ hs2m1))
  have hH1_ne : ∀ k, 1 ≤ k → k ≤ m →
      hankelDet (seriesDivUnit (revPoly m Au) (revPoly m Bu)) 1 k ≠ 0 := by
    intro k hk1 hkm
    rw [hser_eq, hankelDet_smul, ← map_hankelDet ev h_t 1 k]
    have heval : ev (H1 k) = ((H1 k).map iF).eval s := by
      simp [ev, iF, Polynomial.eval_map]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hDval_ne)) (by rw [heval]; exact hH1s k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩))
  have hH2_ne : ∀ k, 1 ≤ k → k ≤ m - 1 →
      hankelDet (seriesDivUnit (revPoly m Au) (revPoly m Bu)) 2 k ≠ 0 := by
    intro k hk1 hkm
    rw [hser_eq, hankelDet_smul, ← map_hankelDet ev h_t 2 k]
    have heval : ev (H2 k) = ((H2 k).map iF).eval s := by
      simp [ev, iF, Polynomial.eval_map]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hDval_ne)) (by rw [heval]; exact hH2s k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩))
  obtain ⟨β, hlen, hne, hA_eq, hB_eq⟩ :=
    stieltjes_hankel_odd hm Au Bu hAu_deg hBu_deg hBu_lc hBu_0 hh0_ne hH1_ne hH2_ne
  -- Apply `continuant_converse_odd`!
  let γ : F := (s ^ 2 + 1) * s⁻¹
  let d_t : F[X] := expandEvenOdd 1 du
  have hA_form : prodM β 0 0 = C γ * X ^ (2 * m + 1) - d_t := by
    rw [← hA_eq]
    have hAu_form : Au = C γ * X ^ m - du := by
      simp only [Au, du, AuOddZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, mul_sub, ← mul_assoc, ← map_mul]
      congr 2
      simp only [Dval, DenOdd, γ, ev, map_mul, map_add, map_sub, map_pow, map_one,
        Polynomial.evalRingHom_apply, eval_X]
      have hne_p : (s ^ 2 - 1) ^ expOdd m ≠ 0 := pow_ne_zero _ hs2m1
      field_simp [hs0, hne_p]
    rw [hAu_form]
    simp only [d_t, expandEvenOdd, pow_one, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    rw [mul_sub, show X * (C γ * X ^ (2 * m)) = C γ * X ^ (2 * m + 1) by rw [pow_succ]; ring]
  have hd_deg : ∀ j ≥ 2 * m, d_t.coeff j = 0 := by
    intro j hj
    rw [expandEvenOdd_coeff 1 le_rfl]
    split_ifs with hc
    · simp [du, coeff_C_mul, coeff_map, duOddZ_u_deg m ((j - 1) / 2) (by omega)]
    · rfl
  have hB_deg : (prodM β 1 0).natDegree = 2 * m ∧ prodM β 1 0 ≠ 0 := by
    rw [← hB_eq]
    have hcoeff2m : (expandEvenOdd 0 Bu).coeff (2 * m) = 1 := by
      rw [expandEvenOdd_coeff 0 (by omega), if_pos (by omega), Nat.sub_zero,
          show 2 * m / 2 = m by omega, hBu_lc]
    have hneB : expandEvenOdd 0 Bu ≠ 0 := fun h0 => one_ne_zero (by rw [← hcoeff2m, h0, coeff_zero])
    refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2m]; exact one_ne_zero)), hneB⟩
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [expandEvenOdd_coeff 0 (by omega)]
    split_ifs with hc
    · exact hBu_deg (j / 2) (by omega)
    · rfl
  have hdvd : prodM β 1 0 ∣ 1 + d_t * prodM β 0 0 := by
    rw [← hB_eq, ← hA_eq]
    rcases odd_taylor_hensel_dvd h2 m hm s hs0 hs2m1 with ⟨q, hq⟩
    refine ⟨q.comp (X ^ 2), ?_⟩
    have hc := congrArg (Polynomial.comp · (X ^ 2)) hq
    simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.X_comp] at hc
    simp only [d_t, expandEvenOdd, pow_zero, pow_one, one_mul, Bu]
    linear_combination hc
  exact continuant_converse_odd hm β hlen hne γ d_t hB_deg.1 hB_deg.2 hd_deg hA_form hdvd

/-- Master Theorem 1 (Even `n = 2m`): works simultaneously for `CharZero F` and finite fields
with `char F = p ≥ n` and `2 * |F| > n^3`! -/
theorem even_circuit_of_taylor_hensel {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m)
    (hchar : CharZero F ∨ ∃ p : ℕ, Nat.Prime p ∧ CharP F p ∧ 2 * m ≤ p)
    (hsize : Infinite F ∨ ∃ (_ : Fintype F), (2 * m) ^ 3 < 2 * Fintype.card F) :
    Nonempty (BacktracklessCircuit F (2 * (2 * m) - 4) (2 * m)) := by
  have h2 : (2 : F) ≠ 0 := by
    rcases hchar with hcz | ⟨p, hp, hcp, hle⟩
    · exact two_ne_zero
    · intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  let r := m - 1
  have hr : 1 ≤ r := by omega
  let Q_b : Polynomial ℤ[X] := (1 + X) ^ r
  let P_t : Polynomial ℤ[X] := revPolyR m (AuEvenZ m)
  let h_t : ℕ → ℤ[X] := seriesDivUnit P_t Q_b
  let H1 (k : ℕ) : ℤ[X] := hankelDet h_t 1 k
  let H2 (k : ℕ) : ℤ[X] := hankelDet h_t 2 k
  let D := sDegEven m
  have hht := seriesDivUnit_poly_top hr P_t (rev_AuEvenZ_s_top m hm).1 (rev_AuEvenZ_s_top m hm).2
  have hH1_top : ∀ k, 1 ≤ k → k ≤ r →
      (∀ d > k * D, (H1 k).coeff d = 0) ∧ (H1 k).coeff (k * D) = hankelDet (binomNegSeq r) 1 k := by
    intro k hk1 hkr
    have hM := det_poly_top_coeff (D := D) (hankelMat h_t 1 k) (fun i j d hd => hht.1 _ d hd)
    refine ⟨hM.1, ?_⟩
    rw [hM.2]; unfold hankelDet hankelMat; congr 1; ext i j; simp [hht.2]
  have hH2_top : ∀ k, 1 ≤ k → k ≤ r →
      (∀ d > k * D, (H2 k).coeff d = 0) ∧ (H2 k).coeff (k * D) = hankelDet (binomNegSeq r) 2 k := by
    intro k hk1 hkr
    have hM := det_poly_top_coeff (D := D) (hankelMat h_t 2 k) (fun i j d hd => hht.1 _ d hd)
    refine ⟨hM.1, ?_⟩
    rw [hM.2]; unfold hankelDet hankelMat; congr 1; ext i j; simp [hht.2]
  let iF : ℤ →+* F := Int.castRingHom F
  let P1F : F[X] := ∏ k ∈ Finset.Icc 1 r, (H1 k).map iF
  let P2F : F[X] := ∏ k ∈ Finset.Icc 1 r, (H2 k).map iF
  let baseF : F[X] := X * (X ^ 2 + 1) * (X ^ 2 - 1)
  let MasterF : F[X] := baseF * P1F * P2F
  have hH1F_ne : ∀ k ∈ Finset.Icc 1 r, (H1 k).map iF ≠ 0 ∧ ((H1 k).map iF).natDegree ≤ k * D := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨hdeg, hlead⟩ := hH1_top k hk'.1 hk'.2
    have hne_c : ((H1 k).map iF).coeff (k * D) ≠ 0 := by
      rw [coeff_map, hlead]
      apply binomial_hankel_det_ne_zero hr hk'.1 hk'.2
      rcases hchar with hcz | ⟨p, hp, hcp, hle⟩
      · exact Or.inl hcz
      · exact Or.inr ⟨p, hp, hcp, by omega⟩
    refine ⟨fun h0 => hne_c (by rw [h0, coeff_zero]), ?_⟩
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun d hd => by rw [coeff_map, hdeg d hd, map_zero])
  have hH2F_ne : ∀ k ∈ Finset.Icc 1 r, (H2 k).map iF ≠ 0 ∧ ((H2 k).map iF).natDegree ≤ k * D := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨hdeg, hlead⟩ := hH2_top k hk'.1 hk'.2
    have hne_c : ((H2 k).map iF).coeff (k * D) ≠ 0 := by
      rw [coeff_map, hlead]
      apply binomial_hankel_det_ne_zero hr hk'.1 hk'.2
      rcases hchar with hcz | ⟨p, hp, hcp, hle⟩
      · exact Or.inl hcz
      · exact Or.inr ⟨p, hp, hcp, by omega⟩
    refine ⟨fun h0 => hne_c (by rw [h0, coeff_zero]), ?_⟩
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun d hd => by rw [coeff_map, hdeg d hd, map_zero])
  have hbase_ne : baseF ≠ 0 := by
    have h1 : (X : F[X]) ^ 2 + 1 ≠ 0 := fun h0 => by have := congrArg (eval 0) h0; simp at this
    have h2' : (X : F[X]) ^ 2 - 1 ≠ 0 := fun h0 => by have := congrArg (eval 0) h0; simp at this
    exact mul_ne_zero (mul_ne_zero X_ne_zero h1) h2'
  have hMaster_ne : MasterF ≠ 0 :=
    mul_ne_zero (mul_ne_zero hbase_ne (Finset.prod_ne_zero_iff.mpr (fun k hk => (hH1F_ne k hk).1)))
      (Finset.prod_ne_zero_iff.mpr (fun k hk => (hH2F_ne k hk).1))
  have hMaster_deg : MasterF.natDegree ≤ 5 + m * (m - 1) * D := by
    have hdeg_base : baseF.natDegree ≤ 5 := by
      unfold baseF
      refine Polynomial.natDegree_mul_le.trans ?_
      have hb1 : (X * ((X : F[X]) ^ 2 + 1)).natDegree ≤ 3 :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_pow_le (by simp))))
      have hb2 : ((X : F[X]) ^ 2 - 1).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_pow_le (by simp))
      omega
    have hdeg_P1 : P1F.natDegree ≤ ∑ k ∈ Finset.Icc 1 r, k * D :=
      Polynomial.natDegree_prod_le.trans (Finset.sum_le_sum (fun k hk => (hH1F_ne k hk).2))
    have hdeg_P2 : P2F.natDegree ≤ ∑ k ∈ Finset.Icc 1 r, k * D :=
      Polynomial.natDegree_prod_le.trans (Finset.sum_le_sum (fun k hk => (hH2F_ne k hk).2))
    have hsum_r : 2 * (∑ k ∈ Finset.Icc 1 r, k) = r * (r + 1) := by
      clear * -
      induction r with
      | zero => simp
      | succ r' ihr =>
        have h1 : Finset.Icc 1 (r' + 1) = insert (r' + 1) (Finset.Icc 1 r') := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)]
        linarith
    have hsum_D : (∑ k ∈ Finset.Icc 1 r, k * D) + (∑ k ∈ Finset.Icc 1 r, k * D) = m * (m - 1) * D := by
      rw [← Finset.sum_mul, ← two_mul, ← mul_assoc, hsum_r]
      have : r * (r + 1) = m * (m - 1) := by
        have : r + 1 = m := by omega
        rw [this, mul_comm]
      rw [this]
    calc MasterF.natDegree
        ≤ (baseF * P1F).natDegree + P2F.natDegree := Polynomial.natDegree_mul_le
      _ ≤ baseF.natDegree + P1F.natDegree + P2F.natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ 5 + m * (m - 1) * D := by omega
  have hs_ex : ∃ s : F, MasterF.eval s ≠ 0 := by
    rcases hsize with hinf | ⟨hfin, hcard⟩
    · exact exists_eval_ne_zero_infinite hMaster_ne
    · refine exists_eval_ne_zero_of_natDegree_lt hMaster_ne ?_
      have hbound : 2 * (5 + m * (m - 1) * D) ≤ (2 * m) ^ 3 := by
        by_cases hm2 : m = 2
        · subst hm2; simp [D, sDegEven, expEven]
        · have hm3 : 3 ≤ m := by omega
          have hD : D = 4 * m - 8 := by unfold D sDegEven expEven; omega
          rw [hD]
          have hsub1 : m - 1 + 1 = m := by omega
          have hsub2 : 4 * m - 8 + 8 = 4 * m := by omega
          nlinarith
      omega
  obtain ⟨s, hs_ne⟩ := hs_ex
  simp only [MasterF, baseF, P1F, P2F, eval_mul, eval_X, eval_sub, eval_add, eval_pow, eval_one,
    eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hs_ne
  obtain ⟨⟨⟨⟨hs0, hs2p1⟩, hs2m1⟩, hH1s⟩, hH2s⟩ := hs_ne
  let ev : ℤ[X] →+* F := Polynomial.evalRingHom s
  let Dval : F := ev (DenEven m)
  have hDval_ne : Dval ≠ 0 := by
    simp only [Dval, DenEven, ev, map_mul, map_pow, map_add, map_one, Polynomial.evalRingHom_apply, eval_X]
    exact mul_ne_zero hs0 (pow_ne_zero _ hs2p1)
  let du : F[X] := C Dval⁻¹ * (duEvenZ m).map ev
  let Au : F[X] := C Dval⁻¹ * (AuEvenZ m).map ev
  let Bu : F[X] := (1 + X) ^ r
  have hQ_rev : revPoly r Bu = (1 + X : F[X]) ^ r := by
    ext j
    rw [revPoly_coeff]
    have hc : ∀ k, ((1 + X : F[X]) ^ r).coeff k = (Nat.choose r k : F) := by
      intro k; rw [add_comm, add_pow]; simp only [one_pow, mul_one, finset_sum_coeff, coeff_X_pow_mul_C]
      rw [Finset.sum_eq_single k]
      · by_cases hk : k ≤ r
        · simp [coeff_X_pow, hk]
        · simp [Nat.choose_eq_zero_of_lt (by omega)]
      · intro b _ hne; simp [coeff_X_pow, hne.symm]
      · intro hnot
        have hgt : r < k := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
    rw [hc j]
    split_ifs with hjr
    · rw [hc (r - j), Nat.choose_symm hjr]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hser_eq : seriesDivUnit (revPoly m Au) (revPoly r Bu) = fun j => Dval⁻¹ * ev (h_t j) := by
    have hrev_eq : revPoly m Au = C Dval⁻¹ * P_t.map ev := by
      ext j
      rw [revPoly_coeff, coeff_C_mul, coeff_map, revPolyR_coeff]
      split_ifs with hjm
      · simp [Au, coeff_C_mul, coeff_map]
      · simp
    have hQb_map : Q_b.map ev = revPoly r Bu := by rw [hQ_rev]; simp [Q_b]
    rw [hrev_eq, ← hQb_map]
    have hQ0F : (Q_b.map ev).coeff 0 = 1 := by rw [hQb_map, hQ_rev, coeff_zero_eq_eval_zero]; simp
    symm
    apply eq_seriesDivUnit_of_conv hQ0F
    intro j
    have hQ0Z : Q_b.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [Q_b]
    have hc := congrArg (fun x => Dval⁻¹ * ev x) (seriesDivUnit_conv P_t Q_b hQ0Z j)
    rw [map_sum, Finset.mul_sum] at hc
    rw [coeff_C_mul, coeff_map, ← hc]
    apply Finset.sum_congr rfl; intro i _
    rw [coeff_map, map_mul]; ring
  have hBu_deg : ∀ j > r, Bu.coeff j = 0 := by
    intro j hj
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc Bu.natDegree ≤ r * (1 + X : F[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ r * 1 := Nat.mul_le_mul_left _ (by rw [add_comm]; exact Polynomial.natDegree_X_add_C_le 1)
      _ < j := by omega
  have hBu_lc : Bu.coeff r = 1 := by
    have hmon : Bu.Monic := by
      unfold Bu; rw [add_comm]; exact (Polynomial.monic_X_add_C (1 : F)).pow r
    have hdeg : Bu.natDegree = r := by
      unfold Bu; rw [add_comm, Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C 1),
        Polynomial.natDegree_X_add_C, mul_one]
    rw [← hdeg]; exact hmon.leadingCoeff
  have hAu_0 : Au.coeff 0 = 1 := by
    simp only [Au, coeff_C_mul, coeff_map, AuEvenZ_coeff_zero m hm]; exact inv_mul_cancel₀ hDval_ne
  have hAu_deg : ∀ j > m, Au.coeff j = 0 := by
    intro j hj; simp [Au, coeff_C_mul, coeff_map, AuEvenZ_u_deg m hm j hj]
  have hh0_ne : seriesDivUnit (revPoly m Au) (revPoly r Bu) 0 ≠ 0 := by
    rw [hser_eq]
    have h0 : h_t 0 = (X ^ 2 - 1) * (X ^ 2 + 1) ^ expEven m := by
      simp [h_t, seriesDivUnit, P_t, revPolyR_coeff, AuEvenZ, duEvenZ_u_deg m hm m le_rfl]
    rw [h0]
    simp only [ev, map_mul, map_add, map_sub, map_pow, map_one, Polynomial.evalRingHom_apply, eval_X]
    exact mul_ne_zero (inv_ne_zero hDval_ne) (mul_ne_zero hs2m1 (pow_ne_zero _ hs2p1))
  have hH1_ne : ∀ k, 1 ≤ k → k ≤ r →
      hankelDet (seriesDivUnit (revPoly m Au) (revPoly r Bu)) 1 k ≠ 0 := by
    intro k hk1 hkr
    rw [hser_eq, hankelDet_smul, ← map_hankelDet ev h_t 1 k]
    have heval : ev (H1 k) = ((H1 k).map iF).eval s := by simp [ev, iF, Polynomial.eval_map]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hDval_ne)) (by rw [heval]; exact hH1s k (Finset.mem_Icc.mpr ⟨hk1, hkr⟩))
  have hH2_ne : ∀ k, 1 ≤ k → k ≤ r →
      hankelDet (seriesDivUnit (revPoly m Au) (revPoly r Bu)) 2 k ≠ 0 := by
    intro k hk1 hkr
    rw [hser_eq, hankelDet_smul, ← map_hankelDet ev h_t 2 k]
    have heval : ev (H2 k) = ((H2 k).map iF).eval s := by simp [ev, iF, Polynomial.eval_map]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hDval_ne)) (by rw [heval]; exact hH2s k (Finset.mem_Icc.mpr ⟨hk1, hkr⟩))
  obtain ⟨β, hlen, hne, hA_eq, hB_eq⟩ :=
    stieltjes_hankel_even hm Au Bu hAu_deg hBu_deg hBu_lc hAu_0 hh0_ne hH1_ne hH2_ne
  let γ : F := (s ^ 2 - 1) * s⁻¹
  let d_t : F[X] := expandEvenOdd 0 du
  have hA_form : prodM β 0 0 = C γ * X ^ (2 * m) + d_t := by
    rw [← hA_eq]
    have hAu_form : Au = C γ * X ^ m + du := by
      simp only [Au, du, AuEvenZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, mul_add, ← mul_assoc, ← map_mul]
      congr 2
      simp only [Dval, DenEven, γ, ev, map_mul, map_add, map_sub, map_pow, map_one,
        Polynomial.evalRingHom_apply, eval_X]
      have hne_p : (s ^ 2 + 1) ^ expEven m ≠ 0 := pow_ne_zero _ hs2p1
      field_simp [hs0, hne_p]
    rw [hAu_form]
    simp only [d_t, expandEvenOdd, pow_zero, one_mul, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hd_deg : ∀ j ≥ 2 * m - 1, d_t.coeff j = 0 := by
    intro j hj
    rw [expandEvenOdd_coeff 0 (by omega)]
    split_ifs with hc
    · simp [du, coeff_C_mul, coeff_map, duEvenZ_u_deg m hm (j / 2) (by omega)]
    · rfl
  have hB_deg : (prodM β 1 0).natDegree = 2 * m - 1 ∧ prodM β 1 0 ≠ 0 := by
    rw [← hB_eq]
    have hcoeff : (expandEvenOdd 1 Bu).coeff (2 * m - 1) = 1 := by
      rw [expandEvenOdd_coeff 1 le_rfl, if_pos (by omega), show (2 * m - 1 - 1) / 2 = r by omega, hBu_lc]
    have hneB : expandEvenOdd 1 Bu ≠ 0 := fun h0 => one_ne_zero (by rw [← hcoeff, h0, coeff_zero])
    refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)), hneB⟩
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [expandEvenOdd_coeff 1 le_rfl]
    split_ifs with hc
    · exact hBu_deg ((j - 1) / 2) (by omega)
    · rfl
  have hdvd : prodM β 1 0 ∣ d_t * prodM β 0 0 - 1 := by
    rw [← hB_eq, ← hA_eq]
    exact even_taylor_hensel_dvd h2 m hm s hs0 hs2p1
  exact continuant_converse_even hm β hlen hne γ d_t hB_deg.1 hB_deg.2 hd_deg hA_form hdvd

/-- **THEOREM 1 (Characteristic 0, including `ℚ` and `ℝ`)**:
For every integer `k ≥ 2` and every field `F` of characteristic `0`, `Λ_{k, F}` has exact girth `g_k`:
it admits a backtrackless circuit of length `g_k`, and every backtrackless circuit has length `≥ g_k`! -/
theorem theorem1_charZero {F : Type*} [Field F] [CharZero F] {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (BacktracklessCircuit F k (gk k / 2)) ∧
    (∀ s, BacktracklessCircuit F k s → gk k ≤ 2 * s) := by
  refine ⟨?_, fun s C => girth_lower_bound hk C⟩
  let n := gk k / 2
  have hn3 : 3 ≤ n := gk_div_two_ge_three hk
  have hkn : k ≤ 2 * n - 4 := le_two_mul_gk_div_two_sub_four k
  have hcirc : Nonempty (BacktracklessCircuit F (2 * n - 4) n) := by
    by_cases hpar : n % 2 = 1
    · have hne : n = 2 * (n / 2) + 1 := by omega
      rw [hne]
      exact odd_circuit_of_taylor_hensel (by omega) (Or.inl inferInstance) (Or.inl inferInstance)
    · have hne : n = 2 * (n / 2) := by omega
      rw [hne]
      exact even_circuit_of_taylor_hensel (by omega) (Or.inl inferInstance) (Or.inl inferInstance)
  obtain ⟨C⟩ := hcirc
  exact ⟨C.proj hk hkn⟩

/-- **THEOREM 1 (Finite Fields — Explicit Polynomial Threshold)**:
For every integer `k ≥ 2`, every prime `p ≥ g_k / 2`, and every finite field `F` of
characteristic `p` satisfying `16 * |F| > g_k ^ 3` (equivalently `|F| > n^3 / 2` with `n = g_k / 2`),
`Λ_{k, F}` (isomorphic to `D(k, |F|)`) has exact girth `g_k`! -/
theorem theorem1_finite_field {F : Type*} [Field F] [Fintype F] {p k : ℕ}
    (hp : Nat.Prime p) (hcp : CharP F p) (hk : 2 ≤ k)
    (hp_ge : gk k / 2 ≤ p) (hq : (gk k) ^ 3 < 16 * Fintype.card F) :
    Nonempty (BacktracklessCircuit F k (gk k / 2)) ∧
    (∀ s, BacktracklessCircuit F k s → gk k ≤ 2 * s) := by
  refine ⟨?_, fun s C => girth_lower_bound hk C⟩
  let n := gk k / 2
  have hn3 : 3 ≤ n := gk_div_two_ge_three hk
  have hkn : k ≤ 2 * n - 4 := le_two_mul_gk_div_two_sub_four k
  have hq_n : n ^ 3 < 2 * Fintype.card F := by
    have hgk2 : gk k = 2 * n := gk_eq_two_mul k
    rw [hgk2] at hq
    have : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
    omega
  have hcirc : Nonempty (BacktracklessCircuit F (2 * n - 4) n) := by
    by_cases hpar : n % 2 = 1
    · have hne : n = 2 * (n / 2) + 1 := by omega
      rw [hne] at hp_ge hq_n ⊢
      exact odd_circuit_of_taylor_hensel (by omega)
        (Or.inr ⟨p, hp, hcp, hp_ge⟩) (Or.inr ⟨inferInstance, hq_n⟩)
    · have hne : n = 2 * (n / 2) := by omega
      rw [hne] at hp_ge hq_n ⊢
      exact even_circuit_of_taylor_hensel (by omega)
        (Or.inr ⟨p, hp, hcp, hp_ge⟩) (Or.inr ⟨inferInstance, hq_n⟩)
  obtain ⟨C⟩ := hcirc
  exact ⟨C.proj hk hkn⟩

end MainTheorem1

end DkqOddGirth
