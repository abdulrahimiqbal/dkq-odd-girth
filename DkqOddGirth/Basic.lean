module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# The Lazebnik–Ustimenko Graph Model `Λ_{k, F}`, Edge-Transitivity, XCT Walk Formula,
and the 5-Line Self-Contained Girth Lower Bound

Over an arbitrary field `F` and integer `k ≥ 2`, we define the algebraic bipartite graph
`Λ_{k, F}` (isomorphic to `D(k, q)` when `F = 𝔽_q`), and prove:
1. **Explicit edge-transitivity (`exists_endo_to_origin`)**: every edge `[a] ~ ⟨b⟩` can be mapped
   to `[0] ~ ⟨0⟩` by an injective graph endomorphism preserving all backtrackless circuits.
2. **Matrix-recurrence proof of the Xu–Cheng–Tang walk formula (`xct_walk_formula`)**:
   for `P_ω(t) = ∏ M(c_j t) ∈ M₂(F[t])`, every step of the backtrackless walk `γ_k(ω)` from
   `[0] ~ ⟨0⟩` is given directly by the polynomial coefficients of `P_ω(t)`.
3. **5-line self-contained girth lower bound (`girth_lower_bound`)**:
   Every backtrackless circuit of length `2s` in `Λ_{k, F}` satisfies `2s ≥ g_k`,
   where `g_k = k + 4` for even `k` and `g_k = k + 5` for odd `k`, proved over EVERY field `F`
   purely from `det P_ω(t) = 1`.
4. **Circuit construction (`circuit_of_P_congr_one`)**:
   If `ω ∈ (F^*)^{2n}` (`n ≥ 3`) satisfies `P_ω(t) ≡ I (mod t^n)`, then `Λ_{2n-4, F}`
   admits a backtrackless circuit of length `2n` (and `Λ_{k, F}` does for all `2 ≤ k ≤ 2n-4`).
-/

@[expose] public section

noncomputable section

namespace DkqOddGirth

open Polynomial Matrix

/-- The conjectured girth value `g_k = k + 4` (even `k`) or `k + 5` (odd `k`). -/
def gk (k : ℕ) : ℕ :=
  if k % 2 = 0 then k + 4 else k + 5

lemma gk_even (m : ℕ) : gk (2 * m) = 2 * m + 4 := by
  unfold gk; simp

lemma gk_odd (m : ℕ) : gk (2 * m + 1) = 2 * m + 6 := by
  unfold gk; have : (2 * m + 1) % 2 = 1 := by omega
  simp [this]

lemma gk_eq_two_mul (k : ℕ) : gk k = 2 * (gk k / 2) := by
  unfold gk; split_ifs <;> omega

lemma gk_div_two_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ gk k / 2 := by
  unfold gk; split_ifs <;> omega

lemma le_two_mul_gk_div_two_sub_four (k : ℕ) : k ≤ 2 * (gk k / 2) - 4 := by
  unfold gk; split_ifs <;> omega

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

lemma LeftVertex.ext_get {k : ℕ} {l₁ l₂ : LeftVertex F k}
    (h : ∀ i ≤ k, l₁.get i = l₂.get i) : l₁ = l₂ := by
  ext ⟨i, hi⟩
  have hle : i ≤ k := Nat.lt_succ_iff.mp hi
  have := h i hle
  simpa [LeftVertex.get, hle] using this

lemma RightVertex.ext_get {k : ℕ} {r₁ r₂ : RightVertex F k}
    (h : ∀ i ≤ k, r₁.get i = r₂.get i) : r₁ = r₂ := by
  ext ⟨i, hi⟩
  have hle : i ≤ k := Nat.lt_succ_iff.mp hi
  have := h i hle
  simpa [RightVertex.get, hle] using this

lemma LeftVertex.get_one_eq_two {k : ℕ} (hk : 2 ≤ k) (l : LeftVertex F k) :
    l.get 1 = l.get 2 := by
  have h1 : 1 ≤ k := by omega
  simp [LeftVertex.get, h1, hk, l.h12 hk]

lemma RightVertex.get_one_eq_zero {k : ℕ} (hk : 1 ≤ k) (r : RightVertex F k) :
    r.get 1 = 0 := by
  simp [RightVertex.get, hk, r.h1 hk]

/-- All-zero left vertex `[0]`. -/
def zeroL (k : ℕ) : LeftVertex F k :=
  ⟨fun _ => 0, fun _ => rfl⟩

/-- All-zero right vertex `⟨0⟩`. -/
def zeroR (k : ℕ) : RightVertex F k :=
  ⟨fun _ => 0, fun _ => rfl⟩

@[simp] lemma zeroL_get {k : ℕ} (i : ℕ) : (zeroL (F := F) k).get i = 0 := by
  simp [zeroL, LeftVertex.get]

@[simp] lemma zeroR_get {k : ℕ} (i : ℕ) : (zeroR (F := F) k).get i = 0 := by
  simp [zeroR, RightVertex.get]

/-- Adjacency relation `[l] ~ ⟨r⟩` in `Λ_{k, F}`. -/
def Adj {k : ℕ} (l : LeftVertex F k) (r : RightVertex F k) : Prop :=
  ∀ i, 2 ≤ i → i ≤ k →
    l.get i + r.get i =
      if i % 4 = 2 ∨ i % 4 = 3 then r.get 0 * l.get (i - 2) else l.get 0 * r.get (i - 2)

lemma adj_zero (k : ℕ) : Adj (zeroL (F := F) k) (zeroR (F := F) k) := by
  intro i _ _; simp

/-- Projection of vertices from `Λ_{k', F}` to `Λ_{k, F}` for `k ≤ k'`. -/
def projL {k k' : ℕ} (h : k ≤ k') (l : LeftVertex F k') : LeftVertex F k :=
  ⟨fun i => l.coord ⟨i.1, by omega⟩, fun h2 => l.h12 (by omega)⟩

def projR {k k' : ℕ} (h : k ≤ k') (r : RightVertex F k') : RightVertex F k :=
  ⟨fun i => r.coord ⟨i.1, by omega⟩, fun h1 => r.h1 (by omega)⟩

lemma projL_get {k k' : ℕ} (h : k ≤ k') (l : LeftVertex F k') {i : ℕ} (hi : i ≤ k) :
    (projL h l).get i = l.get i := by
  have hi' : i ≤ k' := le_trans hi h
  simp [projL, LeftVertex.get, hi, hi']

lemma projR_get {k k' : ℕ} (h : k ≤ k') (r : RightVertex F k') {i : ℕ} (hi : i ≤ k) :
    (projR h r).get i = r.get i := by
  have hi' : i ≤ k' := le_trans hi h
  simp [projR, RightVertex.get, hi, hi']

lemma proj_adj {k k' : ℕ} (h : k ≤ k') {l : LeftVertex F k'} {r : RightVertex F k'}
    (hadj : Adj l r) : Adj (projL h l) (projR h r) := by
  intro i hi2 hik
  rw [projL_get h l hik, projR_get h r hik,
      projL_get h l (by omega), projR_get h r (by omega),
      projL_get h l (by omega), projR_get h r (by omega)]
  exact hadj i hi2 (le_trans hik h)

/-- Uniqueness of a left neighbor given its `0`-th coordinate. -/
lemma left_unique_of_adj {k : ℕ} (hk : 2 ≤ k) {l₁ l₂ : LeftVertex F k} {r : RightVertex F k}
    (h1 : Adj l₁ r) (h2 : Adj l₂ r) (h0 : l₁.get 0 = l₂.get 0) : l₁ = l₂ := by
  apply LeftVertex.ext_get
  intro i hik
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi0 : i = 0
    · subst hi0; exact h0
    · by_cases hi1 : i = 1
      · subst hi1
        rw [l₁.get_one_eq_two hk, l₂.get_one_eq_two hk]
        have e1 := h1 2 (by omega) hk
        have e2 := h2 2 (by omega) hk
        simp only [show 2 % 4 = 2 by omega, true_or, ↓reduceIte, Nat.sub_self] at e1 e2
        rw [h0] at e1
        exact add_right_cancel (e1.trans e2.symm)
      · have hi2 : 2 ≤ i := by omega
        have e1 := h1 i hi2 hik
        have e2 := h2 i hi2 hik
        have him2 : l₁.get (i - 2) = l₂.get (i - 2) := ih (i - 2) (by omega) (by omega)
        split_ifs at e1 e2 with hmod
        · rw [him2] at e1; exact add_right_cancel (e1.trans e2.symm)
        · rw [h0] at e1; exact add_right_cancel (e1.trans e2.symm)

/-- Uniqueness of a right neighbor given its `0`-th coordinate. -/
lemma right_unique_of_adj {k : ℕ} (hk : 2 ≤ k) {l : LeftVertex F k} {r₁ r₂ : RightVertex F k}
    (h1 : Adj l r₁) (h2 : Adj l r₂) (h0 : r₁.get 0 = r₂.get 0) : r₁ = r₂ := by
  apply RightVertex.ext_get
  intro i hik
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi0 : i = 0
    · subst hi0; exact h0
    · by_cases hi1 : i = 1
      · subst hi1
        rw [r₁.get_one_eq_zero (by omega), r₂.get_one_eq_zero (by omega)]
      · have hi2 : 2 ≤ i := by omega
        have e1 := h1 i hi2 hik
        have e2 := h2 i hi2 hik
        have him2 : r₁.get (i - 2) = r₂.get (i - 2) := ih (i - 2) (by omega) (by omega)
        split_ifs at e1 e2 with hmod
        · rw [h0] at e1; exact add_left_cancel (e1.trans e2.symm)
        · rw [him2] at e1; exact add_left_cancel (e1.trans e2.symm)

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

/-- Projection preserves backtrackless circuits from `Λ_{k', F}` to `Λ_{k, F}` (for `2 ≤ k ≤ k'`). -/
def BacktracklessCircuit.proj {k k' s : ℕ} (hk : 2 ≤ k) (hle : k ≤ k')
    (C : BacktracklessCircuit F k' s) : BacktracklessCircuit F k s where
  hs := C.hs
  L j := projL hle (C.L j)
  R j := projR hle (C.R j)
  adj_LR j := proj_adj hle (C.adj_LR j)
  adj_RL j := proj_adj hle (C.adj_RL j)
  ne_L j h := by
    apply C.ne_L j
    apply left_unique_of_adj (by omega) (C.adj_LR j) (C.adj_RL j)
    have h0 := congrArg (fun v => v.get 0) h
    simpa [projL_get hle _ (Nat.zero_le k)] using h0
  ne_R j h := by
    let j1 : Fin s := ⟨(j.1 + 1) % s, Nat.mod_lt _ (by have := C.hs; omega)⟩
    apply C.ne_R j
    apply right_unique_of_adj (by omega) (C.adj_RL j) (C.adj_LR j1)
    have h0 := congrArg (fun v => v.get 0) h
    simpa [projR_get hle _ (Nat.zero_le k)] using h0

/-! ### Explicit Edge-Transitivity of `Λ_{k, F}` over Every Field `F` -/

/-- A circuit-preserving injective endomorphism of `Λ_{k, F}`. -/
structure GraphEndo (F : Type*) [Field F] (k : ℕ) where
  mapL : LeftVertex F k → LeftVertex F k
  mapR : RightVertex F k → RightVertex F k
  map_adj : ∀ {l r}, Adj l r → Adj (mapL l) (mapR r)
  injL : Function.Injective mapL
  injR : Function.Injective mapR

def GraphEndo.id (k : ℕ) : GraphEndo F k where
  mapL := _root_.id
  mapR := _root_.id
  map_adj h := h
  injL := Function.injective_id
  injR := Function.injective_id

def GraphEndo.comp {k : ℕ} (g f : GraphEndo F k) : GraphEndo F k where
  mapL := g.mapL ∘ f.mapL
  mapR := g.mapR ∘ f.mapR
  map_adj h := g.map_adj (f.map_adj h)
  injL := g.injL.comp f.injL
  injR := g.injR.comp f.injR

def GraphEndo.mapCircuit {k s : ℕ} (f : GraphEndo F k) (C : BacktracklessCircuit F k s) :
    BacktracklessCircuit F k s where
  hs := C.hs
  L j := f.mapL (C.L j)
  R j := f.mapR (C.R j)
  adj_LR j := f.map_adj (C.adj_LR j)
  adj_RL j := f.map_adj (C.adj_RL j)
  ne_L j h := C.ne_L j (f.injL h)
  ne_R j h := C.ne_R j (f.injR h)

/-- Helper: build `LeftVertex F k` from a function `f : ℕ → F` with `f 1 = f 2`. -/
def mkLeft {k : ℕ} (f : ℕ → F) (h12 : ∀ _ : 2 ≤ k, f 1 = f 2) : LeftVertex F k :=
  ⟨fun i => f i.1, fun h2 => h12 h2⟩

/-- Helper: build `RightVertex F k` from a function `f : ℕ → F` with `f 1 = 0`. -/
def mkRight {k : ℕ} (f : ℕ → F) (h1 : ∀ _ : 1 ≤ k, f 1 = 0) : RightVertex F k :=
  ⟨fun i => f i.1, fun h => h1 h⟩

lemma mkLeft_get {k : ℕ} (f : ℕ → F) (h12 : ∀ _ : 2 ≤ k, f 1 = f 2) {i : ℕ} (hi : i ≤ k) :
    (mkLeft f h12).get i = f i := by
  simp [mkLeft, LeftVertex.get, hi]

lemma mkRight_get {k : ℕ} (f : ℕ → F) (h1 : ∀ _ : 1 ≤ k, f 1 = 0) {i : ℕ} (hi : i ≤ k) :
    (mkRight f h1).get i = f i := by
  simp [mkRight, RightVertex.get, hi]

/-- Left `0`-th coordinate shift `τ_L(c)`: sends `l_0 ↦ l_0 + c`, `r_0 ↦ r_0`. -/
def tauLCoordL {k : ℕ} (c : F) (l : LeftVertex F k) (i : ℕ) : F :=
  if i = 0 then l.get 0 + c
  else if i = 4 then l.get 4 + c * l.get 2
  else if i ≥ 6 ∧ i % 2 = 0 then l.get i + c * l.get (i - 3)
  else l.get i

def tauLCoordR {k : ℕ} (c : F) (r : RightVertex F k) (i : ℕ) : F :=
  if i = 2 then r.get 2 + c * r.get 0
  else if i = 4 then r.get 4 + 2 * c * r.get 2 + c ^ 2 * r.get 0
  else if i = 5 then r.get 5 + c * r.get 3
  else if i ≥ 6 ∧ i % 4 = 0 then
    r.get i + c * r.get (i - 2) + c * r.get (i - 3) + c ^ 2 * r.get (i - 5)
  else if i ≥ 6 ∧ i % 4 = 1 then r.get i + c * r.get (i - 2)
  else if i ≥ 6 ∧ i % 4 = 2 then r.get i + c * r.get (i - 3)
  else r.get i

def tauL {k : ℕ} (hk : 2 ≤ k) (c : F) : GraphEndo F k where
  mapL l := mkLeft (tauLCoordL c l) (fun h2 => by
    simp only [tauLCoordL, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 4 by omega,
      show ¬(1 ≥ 6 ∧ 1 % 2 = 0) by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 4 by omega,
      show ¬(2 ≥ 6 ∧ 2 % 2 = 0) by omega, ↓reduceIte]
    exact l.get_one_eq_two h2)
  mapR r := mkRight (tauLCoordR c r) (fun h1 => by
    simp only [tauLCoordR, show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 4 by omega,
      show (1 : ℕ) ≠ 5 by omega, show ¬(1 ≥ 6 ∧ 1 % 4 = 0) by omega,
      show ¬(1 ≥ 6 ∧ 1 % 4 = 1) by omega, show ¬(1 ≥ 6 ∧ 1 % 4 = 2) by omega, ↓reduceIte]
    exact r.get_one_eq_zero h1)
  map_adj := by
    intro l r hadj i hi2 hik
    rw [mkLeft_get _ _ hik, mkRight_get _ _ hik,
        mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega),
        mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega)]
    have hcases : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i ≥ 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | hi8
    · have e2 := hadj 2 (by omega) hik
      simp only [show 2 % 4 = 2 by omega, true_or, ↓reduceIte, Nat.sub_self] at e2 ⊢
      simp [tauLCoordL, tauLCoordR]; linear_combination e2
    · have e3 := hadj 3 (by omega) hik
      simp only [show 3 % 4 = 3 by omega, or_true, ↓reduceIte] at e3 ⊢
      simp [tauLCoordL, tauLCoordR]; exact e3
    · have e4 := hadj 4 (by omega) hik
      have e2 := hadj 2 (by omega) (by omega)
      simp only [show 4 % 4 = 0 by omega, show 2 % 4 = 2 by omega, true_or, ↓reduceIte,
        show ¬(0 = 2 ∨ 0 = 3) by omega, Nat.sub_self] at e4 e2 ⊢
      simp [tauLCoordL, tauLCoordR]; linear_combination e4 + c * e2
    · have e5 := hadj 5 (by omega) hik
      simp only [show 5 % 4 = 1 by omega, show ¬(1 = 2 ∨ 1 = 3) by omega, ↓reduceIte] at e5 ⊢
      simp [tauLCoordL, tauLCoordR]; linear_combination e5
    · have e6 := hadj 6 (by omega) hik
      have e3 := hadj 3 (by omega) (by omega)
      have h12 := l.get_one_eq_two hk
      simp only [show 6 % 4 = 2 by omega, show 3 % 4 = 3 by omega, true_or, or_true, ↓reduceIte] at e6 e3 ⊢
      simp [tauLCoordL, tauLCoordR]; linear_combination e6 + c * e3 + c * r.get 0 * h12
    · have e7 := hadj 7 (by omega) hik
      simp only [show 7 % 4 = 3 by omega, or_true, ↓reduceIte] at e7 ⊢
      simp [tauLCoordL, tauLCoordR]; exact e7
    · have hres : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hres with hr | hr | hr | hr
      · have ei := hadj i (by omega) hik
        have eim3 := hadj (i - 3) (by omega) (by omega)
        have hsub : (i - 3) % 4 = 1 := by omega
        simp only [hr, hsub, show ¬(0 = 2 ∨ 0 = 3) by omega, show ¬(1 = 2 ∨ 1 = 3) by omega,
          ↓reduceIte] at ei eim3 ⊢
        have hLi : tauLCoordL c l i = l.get i + c * l.get (i - 3) := by
          unfold tauLCoordL; split_ifs <;> first | rfl | omega
        have hL0 : tauLCoordL c l 0 = l.get 0 + c := by simp [tauLCoordL]
        have hRi : tauLCoordR c r i =
            r.get i + c * r.get (i - 2) + c * r.get (i - 3) + c ^ 2 * r.get (i - 5) := by
          unfold tauLCoordR; split_ifs <;> first | rfl | omega
        have hRm : tauLCoordR c r (i - 2) = r.get (i - 2) + c * r.get (i - 2 - 3) := by
          unfold tauLCoordR; split_ifs <;> first | rfl | omega
        rw [hLi, hL0, hRi, hRm]
        have hidx1 : i - 2 - 3 = i - 5 := by omega
        have hidx2 : i - 3 - 2 = i - 5 := by omega
        rw [hidx1]; rw [hidx2] at eim3
        linear_combination ei + c * eim3
      · have ei := hadj i (by omega) hik
        simp only [hr, show ¬(1 = 2 ∨ 1 = 3) by omega, ↓reduceIte] at ei ⊢
        have hLi : tauLCoordL c l i = l.get i := by
          unfold tauLCoordL; split_ifs <;> first | rfl | omega
        have hL0 : tauLCoordL c l 0 = l.get 0 + c := by simp [tauLCoordL]
        have hRi : tauLCoordR c r i = r.get i + c * r.get (i - 2) := by
          unfold tauLCoordR; split_ifs <;> first | rfl | omega
        have hRm : tauLCoordR c r (i - 2) = r.get (i - 2) := by
          unfold tauLCoordR; split_ifs <;> first | rfl | omega
        rw [hLi, hL0, hRi, hRm]
        linear_combination ei
      · have ei := hadj i (by omega) hik
        have eim3 := hadj (i - 3) (by omega) (by omega)
        have hsub : (i - 3) % 4 = 3 := by omega
        simp only [hr, hsub, true_or, or_true, ↓reduceIte] at ei eim3 ⊢
        have hLi : tauLCoordL c l i = l.get i + c * l.get (i - 3) := by
          unfold tauLCoordL; split_ifs <;> first | rfl | omega
        have hRi : tauLCoordR c r i = r.get i + c * r.get (i - 3) := by
          unfold tauLCoordR; split_ifs <;> first | rfl | omega
        have hR0 : tauLCoordR c r 0 = r.get 0 := by simp [tauLCoordR]
        have hLm : tauLCoordL c l (i - 2) = l.get (i - 2) + c * l.get (i - 2 - 3) := by
          unfold tauLCoordL; split_ifs <;> first | rfl | omega
        rw [hLi, hRi, hR0, hLm]
        have hidx1 : i - 2 - 3 = i - 5 := by omega
        have hidx2 : i - 3 - 2 = i - 5 := by omega
        rw [hidx1]; rw [hidx2] at eim3
        linear_combination ei + c * eim3
      · have ei := hadj i (by omega) hik
        simp only [hr, or_true, ↓reduceIte] at ei ⊢
        have hLi : tauLCoordL c l i = l.get i := by
          unfold tauLCoordL; split_ifs <;> first | rfl | omega
        have hRi : tauLCoordR c r i = r.get i := by
          unfold tauLCoordR; split_ifs <;> first | rfl | omega
        have hR0 : tauLCoordR c r 0 = r.get 0 := by simp [tauLCoordR]
        have hLm : tauLCoordL c l (i - 2) = l.get (i - 2) := by
          unfold tauLCoordL; split_ifs <;> first | rfl | omega
        rw [hLi, hRi, hR0, hLm]
        exact ei
  injL := by
    intro l₁ l₂ h
    apply LeftVertex.ext_get
    intro i hik
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hi := congrArg (fun v => v.get i) h
      rw [mkLeft_get _ _ hik, mkLeft_get _ _ hik] at hi
      unfold tauLCoordL at hi
      split_ifs at hi with h0 h4 h6
      · rw [h0]; exact add_right_cancel hi
      · rw [h4]; have h2 := ih 2 (by omega) (by omega)
        rw [h2] at hi; exact add_right_cancel hi
      · have hm := ih (i - 3) (by omega) (by omega)
        rw [hm] at hi; exact add_right_cancel hi
      · exact hi
  injR := by
    intro r₁ r₂ h
    apply RightVertex.ext_get
    intro i hik
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hi := congrArg (fun v => v.get i) h
      rw [mkRight_get _ _ hik, mkRight_get _ _ hik] at hi
      unfold tauLCoordR at hi
      split_ifs at hi with h2 h4 h5 h0 h1 hm2
      · rw [h2]; have h0' := ih 0 (by omega) (by omega)
        rw [h0'] at hi; exact add_right_cancel hi
      · rw [h4]; have h0' := ih 0 (by omega) (by omega)
        have h2' := ih 2 (by omega) (by omega)
        rw [h0', h2'] at hi; linear_combination hi
      · rw [h5]; have h3' := ih 3 (by omega) (by omega)
        rw [h3'] at hi; exact add_right_cancel hi
      · have h2' := ih (i - 2) (by omega) (by omega)
        have h3' := ih (i - 3) (by omega) (by omega)
        have h5' := ih (i - 5) (by omega) (by omega)
        rw [h2', h3', h5'] at hi; linear_combination hi
      · have h2' := ih (i - 2) (by omega) (by omega)
        rw [h2'] at hi; exact add_right_cancel hi
      · have h3' := ih (i - 3) (by omega) (by omega)
        rw [h3'] at hi; exact add_right_cancel hi
      · exact hi

/-- Right `0`-th coordinate shift `τ_R(d)`: sends `l_0 ↦ l_0`, `r_0 ↦ r_0 + d`. -/
def tauRCoordL {k : ℕ} (d : F) (l : LeftVertex F k) (i : ℕ) : F :=
  if i = 1 then l.get 1 + d * l.get 0
  else if i = 2 then l.get 2 + d * l.get 0
  else if i = 3 then l.get 3 + 2 * d * l.get 2 + d ^ 2 * l.get 0
  else if i = 5 then l.get 5 + d * l.get 4
  else if i ≥ 6 ∧ i % 4 = 1 then l.get i + d * l.get (i - 1)
  else if i ≥ 6 ∧ i % 4 = 2 then l.get i + d * l.get (i - 2)
  else if i ≥ 6 ∧ i % 4 = 3 then
    l.get i + d * l.get (i - 1) + d * l.get (i - 2) + d ^ 2 * l.get (i - 3)
  else l.get i

def tauRCoordR {k : ℕ} (d : F) (r : RightVertex F k) (i : ℕ) : F :=
  if i = 0 then r.get 0 + d
  else if i = 3 then r.get 3 + d * r.get 2
  else if i ≥ 5 ∧ i % 2 = 1 then r.get i + d * r.get (i - 1)
  else r.get i

def tauR {k : ℕ} (hk : 2 ≤ k) (d : F) : GraphEndo F k where
  mapL l := mkLeft (tauRCoordL d l) (fun h2 => by
    simp only [tauRCoordL, show (1 : ℕ) = 1 from rfl, show (2 : ℕ) ≠ 1 by omega,
      show (2 : ℕ) = 2 from rfl, ↓reduceIte]
    rw [l.get_one_eq_two h2])
  mapR r := mkRight (tauRCoordR d r) (fun h1 => by
    simp only [tauRCoordR, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 3 by omega,
      show ¬(1 ≥ 5 ∧ 1 % 2 = 1) by omega, ↓reduceIte]
    exact r.get_one_eq_zero h1)
  map_adj := by
    intro l r hadj i hi2 hik
    rw [mkLeft_get _ _ hik, mkRight_get _ _ hik,
        mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega),
        mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega)]
    have hcases : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i ≥ 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | hi8
    · have e2 := hadj 2 (by omega) hik
      simp only [show 2 % 4 = 2 by omega, true_or, ↓reduceIte, Nat.sub_self] at e2 ⊢
      simp [tauRCoordL, tauRCoordR]; linear_combination e2
    · have e3 := hadj 3 (by omega) hik
      have e2 := hadj 2 (by omega) (by omega)
      have h12 := l.get_one_eq_two hk
      simp only [show 3 % 4 = 3 by omega, show 2 % 4 = 2 by omega, true_or, or_true, ↓reduceIte,
        Nat.sub_self] at e3 e2 ⊢
      simp [tauRCoordL, tauRCoordR]; linear_combination e3 + d * e2 - d * h12
    · have e4 := hadj 4 (by omega) hik
      simp only [show 4 % 4 = 0 by omega, show ¬(0 = 2 ∨ 0 = 3) by omega, ↓reduceIte] at e4 ⊢
      simp [tauRCoordL, tauRCoordR]; exact e4
    · have e5 := hadj 5 (by omega) hik
      have e4 := hadj 4 (by omega) (by omega)
      simp only [show 5 % 4 = 1 by omega, show 4 % 4 = 0 by omega,
        show ¬(1 = 2 ∨ 1 = 3) by omega, show ¬(0 = 2 ∨ 0 = 3) by omega, ↓reduceIte] at e5 e4 ⊢
      simp [tauRCoordL, tauRCoordR]; linear_combination e5 + d * e4
    · have e6 := hadj 6 (by omega) hik
      simp only [show 6 % 4 = 2 by omega, true_or, ↓reduceIte] at e6 ⊢
      simp [tauRCoordL, tauRCoordR]; linear_combination e6
    · have e7 := hadj 7 (by omega) hik
      have e6 := hadj 6 (by omega) (by omega)
      simp only [show 7 % 4 = 3 by omega, show 6 % 4 = 2 by omega, true_or, or_true, ↓reduceIte] at e7 e6 ⊢
      simp [tauRCoordL, tauRCoordR]; linear_combination e7 + d * e6
    · have hres : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hres with hr | hr | hr | hr
      · have ei := hadj i (by omega) hik
        simp only [hr, show ¬(0 = 2 ∨ 0 = 3) by omega, ↓reduceIte] at ei ⊢
        have hLi : tauRCoordL d l i = l.get i := by
          unfold tauRCoordL; split_ifs <;> first | rfl | omega
        have hRi : tauRCoordR d r i = r.get i := by
          unfold tauRCoordR; split_ifs <;> first | rfl | omega
        have hL0 : tauRCoordL d l 0 = l.get 0 := by simp [tauRCoordL]
        have hRm : tauRCoordR d r (i - 2) = r.get (i - 2) := by
          unfold tauRCoordR; split_ifs <;> first | rfl | omega
        rw [hLi, hRi, hL0, hRm]
        exact ei
      · have ei := hadj i (by omega) hik
        have eim1 := hadj (i - 1) (by omega) (by omega)
        have hsub : (i - 1) % 4 = 0 := by omega
        simp only [hr, hsub, show ¬(1 = 2 ∨ 1 = 3) by omega, show ¬(0 = 2 ∨ 0 = 3) by omega,
          ↓reduceIte] at ei eim1 ⊢
        have hLi : tauRCoordL d l i = l.get i + d * l.get (i - 1) := by
          unfold tauRCoordL; split_ifs <;> first | rfl | omega
        have hRi : tauRCoordR d r i = r.get i + d * r.get (i - 1) := by
          unfold tauRCoordR; split_ifs <;> first | rfl | omega
        have hL0 : tauRCoordL d l 0 = l.get 0 := by simp [tauRCoordL]
        have hRm : tauRCoordR d r (i - 2) = r.get (i - 2) + d * r.get (i - 2 - 1) := by
          unfold tauRCoordR; split_ifs <;> first | rfl | omega
        rw [hLi, hRi, hL0, hRm]
        have hidx1 : i - 2 - 1 = i - 3 := by omega
        have hidx2 : i - 1 - 2 = i - 3 := by omega
        rw [hidx1]; rw [hidx2] at eim1
        linear_combination ei + d * eim1
      · have ei := hadj i (by omega) hik
        simp only [hr, true_or, ↓reduceIte] at ei ⊢
        have hLi : tauRCoordL d l i = l.get i + d * l.get (i - 2) := by
          unfold tauRCoordL; split_ifs <;> first | rfl | omega
        have hRi : tauRCoordR d r i = r.get i := by
          unfold tauRCoordR; split_ifs <;> first | rfl | omega
        have hR0 : tauRCoordR d r 0 = r.get 0 + d := by simp [tauRCoordR]
        have hLm : tauRCoordL d l (i - 2) = l.get (i - 2) := by
          unfold tauRCoordL; split_ifs <;> first | rfl | omega
        rw [hLi, hRi, hR0, hLm]
        linear_combination ei
      · have ei := hadj i (by omega) hik
        have eim1 := hadj (i - 1) (by omega) (by omega)
        have hsub : (i - 1) % 4 = 2 := by omega
        simp only [hr, hsub, true_or, or_true, ↓reduceIte] at ei eim1 ⊢
        have hLi : tauRCoordL d l i =
            l.get i + d * l.get (i - 1) + d * l.get (i - 2) + d ^ 2 * l.get (i - 3) := by
          unfold tauRCoordL; split_ifs <;> first | rfl | omega
        have hRi : tauRCoordR d r i = r.get i + d * r.get (i - 1) := by
          unfold tauRCoordR; split_ifs <;> first | rfl | omega
        have hR0 : tauRCoordR d r 0 = r.get 0 + d := by simp [tauRCoordR]
        have hLm : tauRCoordL d l (i - 2) = l.get (i - 2) + d * l.get (i - 2 - 1) := by
          unfold tauRCoordL; split_ifs <;> first | rfl | omega
        rw [hLi, hRi, hR0, hLm]
        have hidx1 : i - 2 - 1 = i - 3 := by omega
        have hidx2 : i - 1 - 2 = i - 3 := by omega
        rw [hidx1]; rw [hidx2] at eim1
        linear_combination ei + d * eim1
  injL := by
    intro l₁ l₂ h
    apply LeftVertex.ext_get
    intro i hik
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hi := congrArg (fun v => v.get i) h
      rw [mkLeft_get _ _ hik, mkLeft_get _ _ hik] at hi
      unfold tauRCoordL at hi
      split_ifs at hi with h1 h2 h3 h5 hm1 hm2 hm3
      · rw [h1]; have h0 := ih 0 (by omega) (by omega); rw [h0] at hi; exact add_right_cancel hi
      · rw [h2]; have h0 := ih 0 (by omega) (by omega); rw [h0] at hi; exact add_right_cancel hi
      · rw [h3]; have h0 := ih 0 (by omega) (by omega); have h2' := ih 2 (by omega) (by omega)
        rw [h0, h2'] at hi; linear_combination hi
      · rw [h5]; have h4 := ih 4 (by omega) (by omega); rw [h4] at hi; exact add_right_cancel hi
      · have hm := ih (i - 1) (by omega) (by omega); rw [hm] at hi; exact add_right_cancel hi
      · have hm := ih (i - 2) (by omega) (by omega); rw [hm] at hi; exact add_right_cancel hi
      · have hm1' := ih (i - 1) (by omega) (by omega)
        have hm2' := ih (i - 2) (by omega) (by omega)
        have hm3' := ih (i - 3) (by omega) (by omega)
        rw [hm1', hm2', hm3'] at hi; linear_combination hi
      · exact hi
  injR := by
    intro r₁ r₂ h
    apply RightVertex.ext_get
    intro i hik
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hi := congrArg (fun v => v.get i) h
      rw [mkRight_get _ _ hik, mkRight_get _ _ hik] at hi
      unfold tauRCoordR at hi
      split_ifs at hi with h0 h3 h5
      · rw [h0]; exact add_right_cancel hi
      · rw [h3]; have h2 := ih 2 (by omega) (by omega); rw [h2] at hi; exact add_right_cancel hi
      · have hm := ih (i - 1) (by omega) (by omega); rw [hm] at hi; exact add_right_cancel hi
      · exact hi

/-- Coordinate shift `ψ_m(u)` (`m ≥ 2`): fixes coordinates `< m` (except `l_1` when `m = 2`) and
shifts `l_m ↦ l_m + u`, `r_m ↦ r_m - u`. -/
def psiMCoordL {k : ℕ} (m : ℕ) (u : F) (l : LeftVertex F k) (i : ℕ) : F :=
  if m = 2 then
    if i = 1 ∨ i = 2 then l.get i + u
    else if i = 4 then l.get 4 - u * l.get 0
    else if i = 5 then l.get 5 + u * l.get 2
    else if i ≥ 6 ∧ i % 2 = 0 then l.get i - u * l.get (i - 4)
    else if i ≥ 6 ∧ i % 2 = 1 then l.get i + u * l.get (i - 4)
    else l.get i
  else if m % 4 = 2 ∨ m % 4 = 3 then
    if i = m then l.get m + u
    else if i = m + 2 then l.get (m + 2) - u * l.get 0
    else if i ≥ m + 4 ∧ (i - m) % 2 = 0 then l.get i - u * l.get (i - m - 2)
    else l.get i
  else
    if i = m then l.get m + u
    else if i = m + 4 then l.get (m + 4) + u * l.get 2
    else if i ≥ m + 6 ∧ (i - m) % 2 = 0 then l.get i + u * l.get (i - m - 3)
    else l.get i

def psiMCoordR {k : ℕ} (m : ℕ) (u : F) (r : RightVertex F k) (i : ℕ) : F :=
  if m = 2 then
    if i = 2 then r.get 2 - u
    else if i = 3 then r.get 3 + u * r.get 0
    else if i = 5 then r.get 5 + u * r.get 2
    else if i ≥ 6 ∧ i % 2 = 0 then r.get i - u * r.get (i - 4)
    else if i ≥ 6 ∧ i % 2 = 1 then r.get i + u * r.get (i - 4)
    else r.get i
  else if m % 4 = 2 ∨ m % 4 = 3 then
    if i = m then r.get m - u
    else if i ≥ m + 4 ∧ (i - m) % 2 = 0 then r.get i - u * r.get (i - m - 2)
    else r.get i
  else
    if i = m then r.get m - u
    else if i = m + 2 then r.get (m + 2) + u * r.get 0
    else if i = m + 4 then r.get (m + 4) + u * r.get 2
    else if i ≥ m + 6 ∧ (i - m) % 2 = 0 then r.get i + u * r.get (i - m - 3)
    else r.get i

def psiMMapL {k : ℕ} (m : ℕ) (hm : 2 ≤ m) (u : F) (l : LeftVertex F k) : LeftVertex F k :=
  mkLeft (psiMCoordL m u l) (fun h2 => by
    unfold psiMCoordL
    by_cases hm2 : m = 2
    · subst hm2; simp [l.get_one_eq_two h2]
    · have hm3 : 3 ≤ m := by omega
      split_ifs <;> first | exact l.get_one_eq_two h2 | contradiction | omega)

def psiMMapR {k : ℕ} (m : ℕ) (hm : 2 ≤ m) (u : F) (r : RightVertex F k) : RightVertex F k :=
  mkRight (psiMCoordR m u r) (fun h1 => by
    unfold psiMCoordR
    split_ifs <;> first | exact r.get_one_eq_zero h1 | contradiction | omega)

lemma psiM_map_adj {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (hm : 2 ≤ m) (u : F)
    {l : LeftVertex F k} {r : RightVertex F k} (hadj : Adj l r) :
    Adj (psiMMapL m hm u l) (psiMMapR m hm u r) := by
    intro i hi2 hik
    dsimp only [psiMMapL, psiMMapR]
    rw [mkLeft_get _ _ hik, mkRight_get _ _ hik,
        mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega),
        mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega)]
    have h0L : psiMCoordL m u l 0 = l.get 0 := by
      unfold psiMCoordL; split_ifs <;> first | rfl | contradiction | omega
    have h0R : psiMCoordR m u r 0 = r.get 0 := by
      unfold psiMCoordR; split_ifs <;> first | rfl | contradiction | omega
    rw [h0L, h0R]
    by_cases hm2 : m = 2
    · subst hm2
      have hcases : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i ≥ 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | hi8
      · have e2 := hadj 2 (by omega) hik
        simp only [show 2 % 4 = 2 by omega, true_or, ↓reduceIte, Nat.sub_self] at e2 ⊢
        simp [psiMCoordL, psiMCoordR]; linear_combination e2
      · have e3 := hadj 3 (by omega) hik
        simp only [show 3 % 4 = 3 by omega, or_true, ↓reduceIte] at e3 ⊢
        simp [psiMCoordL, psiMCoordR]; linear_combination e3
      · have e4 := hadj 4 (by omega) hik
        simp only [show 4 % 4 = 0 by omega, show ¬(0 = 2 ∨ 0 = 3) by omega, ↓reduceIte] at e4 ⊢
        simp [psiMCoordL, psiMCoordR]; linear_combination e4
      · have e5 := hadj 5 (by omega) hik
        have e2 := hadj 2 (by omega) (by omega)
        simp only [show 5 % 4 = 1 by omega, show 2 % 4 = 2 by omega, true_or,
          show ¬(1 = 2 ∨ 1 = 3) by omega, ↓reduceIte, Nat.sub_self] at e5 e2 ⊢
        simp [psiMCoordL, psiMCoordR]; linear_combination e5 + u * e2
      · have e6 := hadj 6 (by omega) hik
        have e2 := hadj 2 (by omega) (by omega)
        simp only [show 6 % 4 = 2 by omega, show 2 % 4 = 2 by omega, true_or, ↓reduceIte,
          Nat.sub_self] at e6 e2 ⊢
        simp [psiMCoordL, psiMCoordR]; linear_combination e6 - u * e2
      · have e7 := hadj 7 (by omega) hik
        have e3 := hadj 3 (by omega) (by omega)
        have h12 := l.get_one_eq_two hk
        simp only [show 7 % 4 = 3 by omega, show 3 % 4 = 3 by omega, or_true, ↓reduceIte] at e7 e3 ⊢
        simp [psiMCoordL, psiMCoordR]; linear_combination e7 + u * e3 + u * r.get 0 * h12
      · have hres : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
        rcases hres with hr | hr | hr | hr
        · have ei := hadj i (by omega) hik
          have e4 := hadj (i - 4) (by omega) (by omega)
          have hsub : (i - 4) % 4 = 0 := by omega
          simp only [hr, hsub, show ¬(0 = 2 ∨ 0 = 3) by omega, ↓reduceIte] at ei e4 ⊢
          have hLi : psiMCoordL 2 u l i = l.get i - u * l.get (i - 4) := by
            simp only [psiMCoordL, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRi : psiMCoordR 2 u r i = r.get i - u * r.get (i - 4) := by
            simp only [psiMCoordR, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRm : psiMCoordR 2 u r (i - 2) = r.get (i - 2) - u * r.get (i - 2 - 4) := by
            simp only [psiMCoordR, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hLi, hRi, hRm]
          have hidx : i - 2 - 4 = i - 4 - 2 := by omega
          rw [hidx]; linear_combination ei - u * e4
        · have ei := hadj i (by omega) hik
          have e4 := hadj (i - 4) (by omega) (by omega)
          have hsub : (i - 4) % 4 = 1 := by omega
          simp only [hr, hsub, show ¬(1 = 2 ∨ 1 = 3) by omega, ↓reduceIte] at ei e4 ⊢
          have hLi : psiMCoordL 2 u l i = l.get i + u * l.get (i - 4) := by
            simp only [psiMCoordL, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRi : psiMCoordR 2 u r i = r.get i + u * r.get (i - 4) := by
            simp only [psiMCoordR, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRm : psiMCoordR 2 u r (i - 2) = r.get (i - 2) + u * r.get (i - 2 - 4) := by
            simp only [psiMCoordR, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hLi, hRi, hRm]
          have hidx : i - 2 - 4 = i - 4 - 2 := by omega
          rw [hidx]; linear_combination ei + u * e4
        · have ei := hadj i (by omega) hik
          have e4 := hadj (i - 4) (by omega) (by omega)
          have hsub : (i - 4) % 4 = 2 := by omega
          simp only [hr, hsub, true_or, ↓reduceIte] at ei e4 ⊢
          have hLi : psiMCoordL 2 u l i = l.get i - u * l.get (i - 4) := by
            simp only [psiMCoordL, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRi : psiMCoordR 2 u r i = r.get i - u * r.get (i - 4) := by
            simp only [psiMCoordR, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hLm : psiMCoordL 2 u l (i - 2) = l.get (i - 2) - u * l.get (i - 2 - 4) := by
            simp only [psiMCoordL, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hLi, hRi, hLm]
          have hidx : i - 2 - 4 = i - 4 - 2 := by omega
          rw [hidx]; linear_combination ei - u * e4
        · have ei := hadj i (by omega) hik
          have e4 := hadj (i - 4) (by omega) (by omega)
          have hsub : (i - 4) % 4 = 3 := by omega
          simp only [hr, hsub, or_true, ↓reduceIte] at ei e4 ⊢
          have hLi : psiMCoordL 2 u l i = l.get i + u * l.get (i - 4) := by
            simp only [psiMCoordL, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRi : psiMCoordR 2 u r i = r.get i + u * r.get (i - 4) := by
            simp only [psiMCoordR, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hLm : psiMCoordL 2 u l (i - 2) = l.get (i - 2) + u * l.get (i - 2 - 4) := by
            simp only [psiMCoordL, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hLi, hRi, hLm]
          have hidx : i - 2 - 4 = i - 4 - 2 := by omega
          rw [hidx]; linear_combination ei + u * e4
    · have hm3 : 3 ≤ m := by omega
      have ei := hadj i hi2 hik
      by_cases hmod : m % 4 = 2 ∨ m % 4 = 3
      · by_cases hi_lt : i < m
        · have hL : psiMCoordL m u l i = l.get i := by
            simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hR : psiMCoordR m u r i = r.get i := by
            simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hLm : psiMCoordL m u l (i - 2) = l.get (i - 2) := by
            simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRm : psiMCoordR m u r (i - 2) = r.get (i - 2) := by
            simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hL, hR, hLm, hRm]; exact ei
        · by_cases hpar : (i - m) % 2 = 1
          · have hL : psiMCoordL m u l i = l.get i := by
              simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            have hR : psiMCoordR m u r i = r.get i := by
              simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            have hLm : psiMCoordL m u l (i - 2) = l.get (i - 2) := by
              simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            have hRm : psiMCoordR m u r (i - 2) = r.get (i - 2) := by
              simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            rw [hL, hR, hLm, hRm]; exact ei
          · have hcases : i = m ∨ i = m + 2 ∨ i = m + 4 ∨ i ≥ m + 6 := by omega
            rcases hcases with him | rfl | rfl | hi6
            · rw [him] at ei ⊢
              have hL : psiMCoordL m u l m = l.get m + u := by
                unfold psiMCoordL; simp [hm2, hmod]
              have hR : psiMCoordR m u r m = r.get m - u := by
                unfold psiMCoordR; simp [hm2, hmod]
              have hLm : psiMCoordL m u l (m - 2) = l.get (m - 2) := by
                simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
              have hRm : psiMCoordR m u r (m - 2) = r.get (m - 2) := by
                simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
              rw [hL, hR, hLm, hRm]; linear_combination ei
            · have hL : psiMCoordL m u l (m + 2) = l.get (m + 2) - u * l.get 0 := by
                unfold psiMCoordL; simp [hm2, hmod]
              have hR : psiMCoordR m u r (m + 2) = r.get (m + 2) := by
                simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
              have hRm : psiMCoordR m u r (m + 2 - 2) = r.get m - u := by
                have hsub : m + 2 - 2 = m := by omega
                rw [hsub]; unfold psiMCoordR; simp [hm2, hmod]
              have hni : ¬((m + 2) % 4 = 2 ∨ (m + 2) % 4 = 3) := by omega
              simp only [hni, ↓reduceIte] at ei ⊢
              have hsub : m + 2 - 2 = m := by omega
              rw [hL, hR, hRm]
              rw [hsub] at ei
              linear_combination ei
            · have e2 := hadj 2 (by omega) (by omega)
              have hL : psiMCoordL m u l (m + 4) = l.get (m + 4) - u * l.get 2 := by
                unfold psiMCoordL; simp [hm2, hmod]
              have hR : psiMCoordR m u r (m + 4) = r.get (m + 4) - u * r.get 2 := by
                unfold psiMCoordR; simp [hm2, hmod]
              have hLm : psiMCoordL m u l (m + 4 - 2) = l.get (m + 2) - u * l.get 0 := by
                have hsub : m + 4 - 2 = m + 2 := by omega
                rw [hsub]; unfold psiMCoordL; simp [hm2, hmod]
              have hi4 : (m + 4) % 4 = 2 ∨ (m + 4) % 4 = 3 := by omega
              simp only [hi4, show 2 % 4 = 2 by omega, true_or, ↓reduceIte, Nat.sub_self] at ei e2 ⊢
              have hsub : m + 4 - 2 = m + 2 := by omega
              rw [hL, hR, hLm]
              rw [hsub] at ei
              linear_combination ei - u * e2
            · have e_shift := hadj (i - m - 2) (by omega) (by omega)
              have hL : psiMCoordL m u l i = l.get i - u * l.get (i - m - 2) := by
                unfold psiMCoordL; simp [hm2, hmod, show i ≠ m by omega, show i ≠ m + 2 by omega,
                  show i ≥ m + 4 ∧ (i - m) % 2 = 0 by omega]
              have hR : psiMCoordR m u r i = r.get i - u * r.get (i - m - 2) := by
                unfold psiMCoordR; simp [hm2, hmod, show i ≠ m by omega,
                  show i ≥ m + 4 ∧ (i - m) % 2 = 0 by omega]
              have hLm : psiMCoordL m u l (i - 2) = l.get (i - 2) - u * l.get (i - m - 4) := by
                unfold psiMCoordL
                simp [hm2, hmod, show i - 2 ≠ m by omega, show i - 2 ≠ m + 2 by omega,
                  show i - 2 ≥ m + 4 ∧ (i - 2 - m) % 2 = 0 by omega,
                  show i - 2 - m - 2 = i - m - 4 by omega]
              have hRm : psiMCoordR m u r (i - 2) = r.get (i - 2) - u * r.get (i - m - 4) := by
                unfold psiMCoordR
                simp [hm2, hmod, show i - 2 ≠ m by omega,
                  show i - 2 ≥ m + 4 ∧ (i - 2 - m) % 2 = 0 by omega,
                  show i - 2 - m - 2 = i - m - 4 by omega]
              have hmod_eq : (i % 4 = 2 ∨ i % 4 = 3) ↔ ((i - m - 2) % 4 = 2 ∨ (i - m - 2) % 4 = 3) := by
                omega
              have hidx : i - m - 2 - 2 = i - m - 4 := by omega
              rw [hidx] at e_shift
              rw [hL, hR, hLm, hRm]
              by_cases hcond : i % 4 = 2 ∨ i % 4 = 3
              · have hcond' := hmod_eq.mp hcond
                simp only [hcond, hcond', ↓reduceIte] at ei e_shift ⊢
                linear_combination ei - u * e_shift
              · have hcond' : ¬((i - m - 2) % 4 = 2 ∨ (i - m - 2) % 4 = 3) := mt hmod_eq.mpr hcond
                simp only [hcond, hcond', ↓reduceIte] at ei e_shift ⊢
                linear_combination ei - u * e_shift
      · -- Case `m ≥ 4` and `m % 4 = 0 ∨ m % 4 = 1`
        have hm4 : 4 ≤ m := by omega
        by_cases hi_lt : i < m
        · have hL : psiMCoordL m u l i = l.get i := by
            simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hR : psiMCoordR m u r i = r.get i := by
            simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hLm : psiMCoordL m u l (i - 2) = l.get (i - 2) := by
            simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          have hRm : psiMCoordR m u r (i - 2) = r.get (i - 2) := by
            simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
          rw [hL, hR, hLm, hRm]; exact ei
        · by_cases hpar : (i - m) % 2 = 1
          · have hL : psiMCoordL m u l i = l.get i := by
              simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            have hR : psiMCoordR m u r i = r.get i := by
              simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            have hLm : psiMCoordL m u l (i - 2) = l.get (i - 2) := by
              simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            have hRm : psiMCoordR m u r (i - 2) = r.get (i - 2) := by
              simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
            rw [hL, hR, hLm, hRm]; exact ei
          · have hcases : i = m ∨ i = m + 2 ∨ i = m + 4 ∨ i = m + 6 ∨ i ≥ m + 8 := by omega
            rcases hcases with him | rfl | rfl | rfl | hi8
            · rw [him] at ei ⊢
              have hL : psiMCoordL m u l m = l.get m + u := by
                unfold psiMCoordL; simp [hm2, hmod]
              have hR : psiMCoordR m u r m = r.get m - u := by
                unfold psiMCoordR; simp [hm2, hmod]
              have hLm : psiMCoordL m u l (m - 2) = l.get (m - 2) := by
                simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
              have hRm : psiMCoordR m u r (m - 2) = r.get (m - 2) := by
                simp only [psiMCoordR, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
              rw [hL, hR, hLm, hRm]; linear_combination ei
            · have hL : psiMCoordL m u l (m + 2) = l.get (m + 2) := by
                simp only [psiMCoordL, hm2, hmod, ↓reduceIte]; split_ifs <;> first | rfl | omega
              have hR : psiMCoordR m u r (m + 2) = r.get (m + 2) + u * r.get 0 := by
                unfold psiMCoordR; simp [hm2, hmod]
              have hLm : psiMCoordL m u l (m + 2 - 2) = l.get m + u := by
                have hsub : m + 2 - 2 = m := by omega
                rw [hsub]; unfold psiMCoordL; simp [hm2, hmod]
              have hi2' : (m + 2) % 4 = 2 ∨ (m + 2) % 4 = 3 := by omega
              simp only [hi2', ↓reduceIte] at ei ⊢
              have hsub : m + 2 - 2 = m := by omega
              rw [hL, hR, hLm]
              rw [hsub] at ei
              linear_combination ei
            · have e2 := hadj 2 (by omega) (by omega)
              have hL : psiMCoordL m u l (m + 4) = l.get (m + 4) + u * l.get 2 := by
                unfold psiMCoordL; simp [hm2, hmod]
              have hR : psiMCoordR m u r (m + 4) = r.get (m + 4) + u * r.get 2 := by
                unfold psiMCoordR; simp [hm2, hmod]
              have hRm : psiMCoordR m u r (m + 4 - 2) = r.get (m + 2) + u * r.get 0 := by
                have hsub : m + 4 - 2 = m + 2 := by omega
                rw [hsub]; unfold psiMCoordR; simp [hm2, hmod]
              have hni : ¬((m + 4) % 4 = 2 ∨ (m + 4) % 4 = 3) := by omega
              simp only [hni, show 2 % 4 = 2 by omega, true_or, ↓reduceIte, Nat.sub_self] at ei e2 ⊢
              have hsub : m + 4 - 2 = m + 2 := by omega
              rw [hL, hR, hRm]
              rw [hsub] at ei
              linear_combination ei + u * e2
            · have e3 := hadj 3 (by omega) (by omega)
              have h12 := l.get_one_eq_two hk
              have hL : psiMCoordL m u l (m + 6) = l.get (m + 6) + u * l.get 3 := by
                unfold psiMCoordL; simp [hm2, hmod]
              have hR : psiMCoordR m u r (m + 6) = r.get (m + 6) + u * r.get 3 := by
                unfold psiMCoordR; simp [hm2, hmod]
              have hLm : psiMCoordL m u l (m + 6 - 2) = l.get (m + 4) + u * l.get 2 := by
                have hsub : m + 6 - 2 = m + 4 := by omega
                rw [hsub]; unfold psiMCoordL; simp [hm2, hmod]
              have hi6' : (m + 6) % 4 = 2 ∨ (m + 6) % 4 = 3 := by omega
              simp only [hi6', show 3 % 4 = 3 by omega, or_true, ↓reduceIte] at ei e3 ⊢
              have hsub : m + 6 - 2 = m + 4 := by omega
              rw [hL, hR, hLm]
              rw [hsub] at ei
              linear_combination ei + u * e3 + u * r.get 0 * h12
            · have e_shift := hadj (i - m - 3) (by omega) (by omega)
              have hL : psiMCoordL m u l i = l.get i + u * l.get (i - m - 3) := by
                unfold psiMCoordL; simp [hm2, hmod, show i ≠ m by omega, show i ≠ m + 4 by omega,
                  show i ≥ m + 6 ∧ (i - m) % 2 = 0 by omega]
              have hR : psiMCoordR m u r i = r.get i + u * r.get (i - m - 3) := by
                unfold psiMCoordR; simp [hm2, hmod, show i ≠ m by omega, show i ≠ m + 2 by omega,
                  show i ≠ m + 4 by omega, show i ≥ m + 6 ∧ (i - m) % 2 = 0 by omega]
              have hLm : psiMCoordL m u l (i - 2) = l.get (i - 2) + u * l.get (i - m - 5) := by
                unfold psiMCoordL
                simp [hm2, hmod, show i - 2 ≠ m by omega, show i - 2 ≠ m + 4 by omega,
                  show i - 2 ≥ m + 6 ∧ (i - 2 - m) % 2 = 0 by omega,
                  show i - 2 - m - 3 = i - m - 5 by omega]
              have hRm : psiMCoordR m u r (i - 2) = r.get (i - 2) + u * r.get (i - m - 5) := by
                unfold psiMCoordR
                simp [hm2, hmod, show i - 2 ≠ m by omega, show i - 2 ≠ m + 2 by omega,
                  show i - 2 ≠ m + 4 by omega, show i - 2 ≥ m + 6 ∧ (i - 2 - m) % 2 = 0 by omega,
                  show i - 2 - m - 3 = i - m - 5 by omega]
              have hmod_eq : (i % 4 = 2 ∨ i % 4 = 3) ↔ ((i - m - 3) % 4 = 2 ∨ (i - m - 3) % 4 = 3) := by
                omega
              have hidx : i - m - 3 - 2 = i - m - 5 := by omega
              rw [hidx] at e_shift
              rw [hL, hR, hLm, hRm]
              by_cases hcond : i % 4 = 2 ∨ i % 4 = 3
              · have hcond' := hmod_eq.mp hcond
                simp only [hcond, hcond', ↓reduceIte] at ei e_shift ⊢
                linear_combination ei + u * e_shift
              · have hcond' : ¬((i - m - 3) % 4 = 2 ∨ (i - m - 3) % 4 = 3) := mt hmod_eq.mpr hcond
                simp only [hcond, hcond', ↓reduceIte] at ei e_shift ⊢
                linear_combination ei + u * e_shift
lemma psiM_injL {k : ℕ} (m : ℕ) (hm : 2 ≤ m) (u : F) :
    Function.Injective (psiMMapL (k := k) m hm u) := by
    intro l₁ l₂ h
    apply LeftVertex.ext_get
    intro i hik
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hi := congrArg (fun v => v.get i) h
      dsimp only [psiMMapL] at hi
      rw [mkLeft_get _ _ hik, mkLeft_get _ _ hik] at hi
      by_cases hm2 : m = 2
      · simp only [psiMCoordL, hm2, ↓reduceIte] at hi
        split_ifs at hi with h12 h4 h5 h6e h6o
        · exact add_right_cancel hi
        · rw [h4]; have h0 := ih 0 (by omega) (by omega); rw [h0] at hi; linear_combination hi
        · rw [h5]; have h2 := ih 2 (by omega) (by omega); rw [h2] at hi; linear_combination hi
        · have h4' := ih (i - 4) (by omega) (by omega); rw [h4'] at hi; linear_combination hi
        · have h4' := ih (i - 4) (by omega) (by omega); rw [h4'] at hi; linear_combination hi
        · exact hi
      · by_cases hmod : m % 4 = 2 ∨ m % 4 = 3
        · simp only [psiMCoordL, hm2, hmod, ↓reduceIte] at hi
          split_ifs at hi with hm_eq hm2_eq hm4
          · rw [hm_eq]; exact add_right_cancel hi
          · rw [hm2_eq]; have h0 := ih 0 (by omega) (by omega); rw [h0] at hi; linear_combination hi
          · have hsub := ih (i - m - 2) (by omega) (by omega); rw [hsub] at hi; linear_combination hi
          · exact hi
        · simp only [psiMCoordL, hm2, hmod, ↓reduceIte] at hi
          split_ifs at hi with hm_eq hm4_eq hm6
          · rw [hm_eq]; exact add_right_cancel hi
          · rw [hm4_eq]; have h2 := ih 2 (by omega) (by omega); rw [h2] at hi; linear_combination hi
          · have hsub := ih (i - m - 3) (by omega) (by omega); rw [hsub] at hi; linear_combination hi
          · exact hi

lemma psiM_injR {k : ℕ} (m : ℕ) (hm : 2 ≤ m) (u : F) :
    Function.Injective (psiMMapR (k := k) m hm u) := by
    intro r₁ r₂ h
    apply RightVertex.ext_get
    intro i hik
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hi := congrArg (fun v => v.get i) h
      dsimp only [psiMMapR] at hi
      rw [mkRight_get _ _ hik, mkRight_get _ _ hik] at hi
      by_cases hm2 : m = 2
      · simp only [psiMCoordR, hm2, ↓reduceIte] at hi
        split_ifs at hi with h2 h3 h5 h6e h6o
        · rw [h2]; exact sub_left_inj.mp hi
        · rw [h3]; have h0 := ih 0 (by omega) (by omega); rw [h0] at hi; linear_combination hi
        · rw [h5]; have h2' := ih 2 (by omega) (by omega); rw [h2'] at hi; linear_combination hi
        · have h4' := ih (i - 4) (by omega) (by omega); rw [h4'] at hi; linear_combination hi
        · have h4' := ih (i - 4) (by omega) (by omega); rw [h4'] at hi; linear_combination hi
        · exact hi
      · by_cases hmod : m % 4 = 2 ∨ m % 4 = 3
        · simp only [psiMCoordR, hm2, hmod, ↓reduceIte] at hi
          split_ifs at hi with hm_eq hm4
          · rw [hm_eq]; exact sub_left_inj.mp hi
          · have hsub := ih (i - m - 2) (by omega) (by omega); rw [hsub] at hi; linear_combination hi
          · exact hi
        · simp only [psiMCoordR, hm2, hmod, ↓reduceIte] at hi
          split_ifs at hi with hm_eq hm2_eq hm4_eq hm6
          · rw [hm_eq]; exact sub_left_inj.mp hi
          · rw [hm2_eq]; have h0 := ih 0 (by omega) (by omega); rw [h0] at hi; linear_combination hi
          · rw [hm4_eq]; have h2 := ih 2 (by omega) (by omega); rw [h2] at hi; linear_combination hi
          · have hsub := ih (i - m - 3) (by omega) (by omega); rw [hsub] at hi; linear_combination hi
          · exact hi

def psiM {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (hm : 2 ≤ m) (u : F) : GraphEndo F k where
  mapL := psiMMapL m hm u
  mapR := psiMMapR m hm u
  map_adj := fun hadj => psiM_map_adj hk m hm u hadj
  injL := psiM_injL m hm u
  injR := psiM_injR m hm u

/-- **Edge-Transitivity of `Λ_{k, F}` over Every Field `F`**:
Given any adjacent pair `[a] ~ ⟨b⟩` in `Λ_{k, F}` (`k ≥ 2`), there exists an injective
graph endomorphism `φ` mapping `[a] ↦ [0]` and `⟨b⟩ ↦ ⟨0⟩`. -/
theorem exists_endo_to_origin {k : ℕ} (hk : 2 ≤ k) {a : LeftVertex F k} {b : RightVertex F k}
    (hab : Adj a b) :
    ∃ φ : GraphEndo F k, φ.mapL a = zeroL k ∧ φ.mapR b = zeroR k := by
  -- Step 1: clear `0`-th coordinates using `τ_L(-a_0)` and `τ_R(-b_0)`
  let φ₀ : GraphEndo F k := (tauR hk (-(b.get 0))).comp (tauL hk (-(a.get 0)))
  have h0L : (φ₀.mapL a).get 0 = 0 := by
    simp only [φ₀, GraphEndo.comp, Function.comp_apply, tauR, tauL]
    rw [mkLeft_get _ _ (Nat.zero_le k)]
    unfold tauRCoordL
    simp only [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 3 by omega,
      show (0 : ℕ) ≠ 5 by omega, show ¬(0 ≥ 6 ∧ 0 % 4 = 1) by omega,
      show ¬(0 ≥ 6 ∧ 0 % 4 = 2) by omega, show ¬(0 ≥ 6 ∧ 0 % 4 = 3) by omega, ↓reduceIte]
    rw [mkLeft_get _ _ (Nat.zero_le k)]
    simp [tauLCoordL]
  have h0R : (φ₀.mapR b).get 0 = 0 := by
    simp only [φ₀, GraphEndo.comp, Function.comp_apply, tauR, tauL]
    rw [mkRight_get _ _ (Nat.zero_le k)]
    unfold tauRCoordR
    simp only [↓reduceIte]
    rw [mkRight_get _ _ (Nat.zero_le k)]
    simp [tauLCoordR]
  -- Step 2: by induction on `t`, clear coordinates `0, 2, 3, ..., t` of `a'` (and `b'` follows by `Adj`)
  have hclear : ∀ t, 1 ≤ t → t ≤ k →
      ∃ ψ : GraphEndo F k,
        (ψ.mapL (φ₀.mapL a)).get 0 = 0 ∧
        (ψ.mapR (φ₀.mapR b)).get 0 = 0 ∧
        (∀ i, 2 ≤ i → i ≤ t → (ψ.mapL (φ₀.mapL a)).get i = 0) := by
    intro t ht htk
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht1 : t = 0
      · subst ht1
        exact ⟨GraphEndo.id k, h0L, h0R, fun i hi2 hi1 => by omega⟩
      · obtain ⟨ψ, hψ0L, hψ0R, hψ⟩ := ih (by omega) (by omega)
        let a' := ψ.mapL (φ₀.mapL a)
        let b' := ψ.mapR (φ₀.mapR b)
        let step := psiM hk (t + 1) (by omega) (-(a'.get (t + 1)))
        refine ⟨step.comp ψ, ?_, ?_, ?_⟩
        · simp only [GraphEndo.comp, Function.comp_apply, step, psiM, psiMMapL]
          rw [mkLeft_get _ _ (Nat.zero_le k)]
          unfold psiMCoordL
          split_ifs <;> first | exact hψ0L | contradiction | omega
        · simp only [GraphEndo.comp, Function.comp_apply, step, psiM, psiMMapR]
          rw [mkRight_get _ _ (Nat.zero_le k)]
          unfold psiMCoordR
          split_ifs <;> first | exact hψ0R | contradiction | omega
        · intro i hi2 hit
          simp only [GraphEndo.comp, Function.comp_apply, step, psiM, psiMMapL]
          rw [mkLeft_get _ _ (by omega)]
          unfold psiMCoordL
          by_cases hit' : i = t + 1
          · subst hit'
            by_cases hm2 : t + 1 = 2
            · simp [hm2, a']
            · by_cases hmod : (t + 1) % 4 = 2 ∨ (t + 1) % 4 = 3
              · simp [hm2, hmod, a']
              · simp [hm2, hmod, a']
          · have hlt : i ≤ t := by omega
            have hzero := hψ i hi2 hlt
            by_cases hm2 : t + 1 = 2
            · omega
            · simp only [hm2, ↓reduceIte]
              split_ifs <;> first | exact hzero | contradiction | omega
  obtain ⟨ψ, hψ0L, hψ0R, hψL⟩ := hclear k (by omega) le_rfl
  refine ⟨ψ.comp φ₀, ?_, ?_⟩
  · have hL : (ψ.comp φ₀).mapL a = zeroL k := by
      apply LeftVertex.ext_get
      intro i hik
      rw [zeroL_get]
      by_cases hi0 : i = 0
      · subst hi0; exact hψ0L
      · by_cases hi1 : i = 1
        · subst hi1
          rw [((ψ.comp φ₀).mapL a).get_one_eq_two hk]
          exact hψL 2 (by omega) hk
        · exact hψL i (by omega) hik
    exact hL
  · have hadj' : Adj ((ψ.comp φ₀).mapL a) ((ψ.comp φ₀).mapR b) :=
      (ψ.comp φ₀).map_adj hab
    have hL : (ψ.comp φ₀).mapL a = zeroL k := by
      apply LeftVertex.ext_get
      intro i hik
      rw [zeroL_get]
      by_cases hi0 : i = 0
      · subst hi0; exact hψ0L
      · by_cases hi1 : i = 1
        · subst hi1
          rw [((ψ.comp φ₀).mapL a).get_one_eq_two hk]
          exact hψL 2 (by omega) hk
        · exact hψL i (by omega) hik
    rw [hL] at hadj'
    exact right_unique_of_adj hk hadj' (adj_zero k) (by simpa [GraphEndo.comp, zeroR_get] using hψ0R)

/-! ### Continuant Matrices `P_ω(t)` and the Matrix Proof of the XCT Walk Formula -/

/-- Continuant step matrix `M(c t) = [[c t, 1], [1, 0]] ∈ M₂(F[t])`. -/
def matM (c : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![C c * X, 1; 1, 0]

/-- Product of continuant matrices `P_ω(t) = M(c_1 t) ⋯ M(c_m t)`. -/
def prodM : List F → Matrix (Fin 2) (Fin 2) F[X]
  | [] => 1
  | c :: cs => matM c * prodM cs

lemma prodM_nil : prodM ([] : List F) = 1 := rfl
lemma prodM_cons (c : F) (cs : List F) : prodM (c :: cs) = matM c * prodM cs := rfl

lemma prodM_append (l₁ l₂ : List F) : prodM (l₁ ++ l₂) = prodM l₁ * prodM l₂ := by
  induction l₁ with
  | nil => simp [prodM]
  | cons c cs ih => simp [prodM, ih, Matrix.mul_assoc]

lemma det_matM (c : F) : (matM c).det = -1 := by
  simp [matM, Matrix.det_fin_two]

lemma det_prodM (ω : List F) : (prodM ω).det = (-1 : F[X]) ^ ω.length := by
  induction ω with
  | nil => simp [prodM]
  | cons c cs ih =>
    rw [prodM_cons, Matrix.det_mul, det_matM, ih, List.length_cons, pow_succ']

/-- `∇_m(ω)` extracted directly from the polynomial matrix `P_ω(t)`. -/
def nabla (ω : List F) (m : ℕ) : F :=
  if m % 2 = 0 then (prodM ω 0 0).coeff m else (prodM ω 0 1).coeff m

/-- `Δ_m(ω)` extracted directly from the polynomial matrix `P_ω(t)`. -/
def delta (ω : List F) (m : ℕ) : F :=
  if m % 2 = 0 then (prodM ω 1 1).coeff m else (prodM ω 1 0).coeff m

/-- Parity invariant of `P_ω(t)` for even-length words `ω`. -/
lemma prodM_even_parity (ω : List F) (heven : Even ω.length) :
    (∀ j, (prodM ω 0 0).coeff (2 * j + 1) = 0) ∧
    (∀ j, (prodM ω 0 1).coeff (2 * j) = 0) ∧
    (∀ j, (prodM ω 1 0).coeff (2 * j) = 0) ∧
    (∀ j, (prodM ω 1 1).coeff (2 * j + 1) = 0) := by
  rcases heven with ⟨s, hs⟩
  induction s generalizing ω with
  | zero =>
    have hnil : ω = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [prodM, coeff_one]
  | succ s ih =>
    rcases ω with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hs
    · simp at hs; omega
    · have hrest : rest.length = s + s := by simp at hs; omega
      obtain ⟨h00, h01, h10, h11⟩ := ih rest hrest
      have hmul : prodM (a :: b :: rest) =
          !![C a * C b * X ^ 2 + 1, C a * X; C b * X, 1] * prodM rest := by
        rw [prodM_cons, prodM_cons, ← Matrix.mul_assoc]
        congr 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [matM] <;> ring
      rw [hmul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, coeff_add, coeff_mul_X, coeff_C_mul]
        have h1 : ((C a * C b * X ^ 2 + 1) * prodM rest 0 0).coeff (2 * j + 1) = 0 := by
          rw [add_mul, one_mul, coeff_add, h00 j, add_zero,
              show C a * C b * X ^ 2 * prodM rest 0 0 = C a * (C b * (prodM rest 0 0 * X ^ 2)) by ring,
              coeff_C_mul, coeff_C_mul]
          cases j with
          | zero => simp [coeff_mul_X_pow']
          | succ j' =>
            rw [show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega, coeff_mul_X_pow, h00 j']
            ring
        have h2 : (C a * X * prodM rest 1 0).coeff (2 * j + 1) = 0 := by
          rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h10 j, mul_zero]
        rw [h1, h2, add_zero]
      · intro j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, coeff_add]
        have h1 : ((C a * C b * X ^ 2 + 1) * prodM rest 0 1).coeff (2 * j) = 0 := by
          rw [add_mul, one_mul, coeff_add, h01 j, add_zero,
              show C a * C b * X ^ 2 * prodM rest 0 1 = C a * (C b * (prodM rest 0 1 * X ^ 2)) by ring,
              coeff_C_mul, coeff_C_mul]
          cases j with
          | zero => simp [coeff_mul_X_pow']
          | succ j' =>
            rw [show 2 * (j' + 1) = 2 * j' + 2 by omega, coeff_mul_X_pow, h01 j']
            ring
        have h2 : (C a * X * prodM rest 1 1).coeff (2 * j) = 0 := by
          cases j with
          | zero => simp [mul_assoc]
          | succ j' =>
            rw [mul_assoc, coeff_C_mul, mul_comm X,
                show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, coeff_mul_X, h11 j', mul_zero]
        rw [h1, h2, add_zero]
      · intro j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, coeff_add, one_mul, h10 j, add_zero]
        cases j with
        | zero => simp [mul_assoc]
        | succ j' =>
          rw [mul_assoc, coeff_C_mul, mul_comm X,
              show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, coeff_mul_X, h00 j', mul_zero]
      · intro j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, coeff_add, one_mul, h11 j, add_zero]
        rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h01 j, mul_zero]

/-- Constant terms of `P_ω(t)` for even-length words: `∇_0 = 1`, `Δ_0 = 1`. -/
lemma prodM_even_coeff_zero (ω : List F) (heven : Even ω.length) :
    (prodM ω 0 0).coeff 0 = 1 ∧ (prodM ω 1 1).coeff 0 = 1 := by
  rcases heven with ⟨s, hs⟩
  induction s generalizing ω with
  | zero =>
    have hnil : ω = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [prodM]
  | succ s ih =>
    rcases ω with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hs
    · simp at hs; omega
    · have hrest : rest.length = s + s := by simp at hs; omega
      obtain ⟨h00, h11⟩ := ih rest hrest
      have hmul : prodM (a :: b :: rest) =
          !![C a * C b * X ^ 2 + 1, C a * X; C b * X, 1] * prodM rest := by
        rw [prodM_cons, prodM_cons, ← Matrix.mul_assoc]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [matM] <;> ring
      rw [hmul]
      constructor
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, add_mul, mul_assoc]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h11, mul_assoc]

/-- Exact leading coefficient of `(P_ω)_{0,0}` and degree bound on `(P_ω)_{1,1}` for even-length words. -/
lemma prodM_leading_and_deg (ω : List F) (hpos : ∀ c ∈ ω, c ≠ 0) :
    (prodM ω 0 0).coeff ω.length = ω.prod ∧
    (∀ d > ω.length, (prodM ω 0 0).coeff d = 0) ∧
    (∀ d ≥ ω.length, (prodM ω 0 1).coeff d = 0) ∧
    (∀ d ≥ ω.length, (prodM ω 1 0).coeff d = 0) ∧
    (ω ≠ [] → ∀ d ≥ ω.length - 1, (prodM ω 1 1).coeff d = 0) := by
  induction ω with
  | nil =>
    refine ⟨by simp [prodM], ?_, ?_, ?_, ?_⟩
    · intro d hd; simp only [List.length_nil] at hd; simp [prodM, coeff_one, show d ≠ 0 by omega]
    · intro d _; simp [prodM]
    · intro d _; simp [prodM]
    · intro h; exact absurd rfl h
  | cons c cs ih =>
    have hc : c ≠ 0 := hpos c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x ≠ 0 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    obtain ⟨hlead, h00, h01, h10, h11⟩ := ih hcs
    have hmul : ∀ i j, prodM (c :: cs) i j = (matM c * prodM cs) i j := fun _ _ => rfl
    have h00_eq : prodM (c :: cs) 0 0 = C c * X * prodM cs 0 0 + prodM cs 1 0 := by
      simp [prodM_cons, matM, Matrix.mul_apply, Fin.sum_univ_two]
    have h01_eq : prodM (c :: cs) 0 1 = C c * X * prodM cs 0 1 + prodM cs 1 1 := by
      simp [prodM_cons, matM, Matrix.mul_apply, Fin.sum_univ_two]
    have h10_eq : prodM (c :: cs) 1 0 = prodM cs 0 0 := by
      simp [prodM_cons, matM, Matrix.mul_apply, Fin.sum_univ_two]
    have h11_eq : prodM (c :: cs) 1 1 = prodM cs 0 1 := by
      simp [prodM_cons, matM, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h00_eq, List.length_cons, List.prod_cons, coeff_add, mul_assoc, coeff_C_mul,
          mul_comm X, coeff_mul_X, hlead, h10 (cs.length + 1) (by omega), add_zero]
    · intro d hd
      rw [h00_eq, coeff_add, h10 d (by simp at hd; omega), add_zero]
      cases d with
      | zero => simp at hd
      | succ d' =>
        rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h00 d' (by simp at hd; omega), mul_zero]
    · intro d hd
      rw [h01_eq, coeff_add]
      have ha : (C c * X * prodM cs 0 1).coeff d = 0 := by
        cases d with
        | zero => simp [mul_assoc]
        | succ d' =>
          rw [mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X, h01 d' (by simp at hd; omega), mul_zero]
      have hb : (prodM cs 1 1).coeff d = 0 := by
        cases cs with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hd
          simp [prodM, coeff_one, show d ≠ 0 by omega]
        | cons c' cs' =>
          exact h11 (List.cons_ne_nil _ _) d (by simp only [List.length_cons] at hd ⊢; omega)
      rw [ha, hb, add_zero]
    · intro d hd
      rw [h10_eq]; exact h00 d (by simp at hd; omega)
    · intro _ d hd
      rw [h11_eq]; exact h01 d (by simp at hd; omega)

/-- Two-step append recurrences for `nabla` and `delta` under `ω ↦ ω ++ [a, b]`. -/
lemma nabla_delta_append_two (ω : List F) (a b : F) :
    (∀ j, nabla (ω ++ [a, b]) (2 * j + 1) = a * nabla ω (2 * j) + nabla ω (2 * j + 1)) ∧
    (∀ j, delta (ω ++ [a, b]) (2 * j + 2) = a * delta ω (2 * j + 1) + delta ω (2 * j + 2)) ∧
    (∀ j, nabla (ω ++ [a, b]) (2 * j + 2) =
      b * nabla (ω ++ [a, b]) (2 * j + 1) + nabla ω (2 * j + 2)) ∧
    (∀ j, delta (ω ++ [a, b]) (2 * j + 1) =
      b * delta (ω ++ [a, b]) (2 * j) + delta ω (2 * j + 1)) := by
  have hP : prodM (ω ++ [a, b]) = prodM ω * !![C a * C b * X ^ 2 + 1, C a * X; C b * X, 1] := by
    rw [prodM_append]
    congr 1
    simp only [prodM_cons, prodM_nil, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matM] <;> ring
  have h01 : prodM (ω ++ [a, b]) 0 1 = prodM ω 0 0 * (C a * X) + prodM ω 0 1 := by
    rw [hP]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : prodM (ω ++ [a, b]) 1 1 = prodM ω 1 0 * (C a * X) + prodM ω 1 1 := by
    rw [hP]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : prodM (ω ++ [a, b]) 0 0 =
      prodM (ω ++ [a, b]) 0 1 * (C b * X) + prodM ω 0 0 := by
    rw [h01, hP]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h10 : prodM (ω ++ [a, b]) 1 0 =
      prodM (ω ++ [a, b]) 1 1 * (C b * X) + prodM ω 1 0 := by
    rw [h11, hP]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    simp only [nabla, show (2 * j + 1) % 2 = 1 by omega, show (2 * j) % 2 = 0 by omega,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, h01, coeff_add]
    rw [show prodM ω 0 0 * (C a * X) = C a * (prodM ω 0 0 * X) by ring, coeff_C_mul, coeff_mul_X]
  · intro j
    simp only [delta, show (2 * j + 2) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, h11, coeff_add]
    rw [show prodM ω 1 0 * (C a * X) = C a * (prodM ω 1 0 * X) by ring, coeff_C_mul, coeff_mul_X]
  · intro j
    simp only [nabla, show (2 * j + 2) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, h00, coeff_add]
    rw [show prodM (ω ++ [a, b]) 0 1 * (C b * X) = C b * (prodM (ω ++ [a, b]) 0 1 * X) by ring,
        coeff_C_mul, coeff_mul_X]
  · intro j
    simp only [delta, show (2 * j + 1) % 2 = 1 by omega, show (2 * j) % 2 = 0 by omega,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, h10, coeff_add]
    rw [show prodM (ω ++ [a, b]) 1 1 * (C b * X) = C b * (prodM (ω ++ [a, b]) 1 1 * X) by ring,
        coeff_C_mul, coeff_mul_X]

/-- Explicit XCT left vertex coordinates from `P_ω(t)`. -/
def xctLeftCoord (ω : List F) (i : ℕ) : F :=
  if i % 4 = 0 then nabla ω (2 * (i / 4) + 1)
  else if i % 4 = 1 then delta ω (2 * (i / 4) + 2)
  else if i % 4 = 2 then delta ω 1 * nabla ω (2 * (i / 4) + 1) - nabla ω (2 * (i / 4) + 2)
  else delta ω 1 * delta ω (2 * (i / 4) + 2) - delta ω (2 * (i / 4) + 3)

/-- Explicit XCT right vertex coordinates from `P_ω(t)`. -/
def xctRightCoord (ω : List F) (i : ℕ) : F :=
  if i = 0 then delta ω 1
  else if i = 1 then 0
  else if i % 4 = 0 then nabla ω 1 * nabla ω (2 * (i / 4)) - nabla ω (2 * (i / 4) + 1)
  else if i % 4 = 1 then nabla ω 1 * delta ω (2 * (i / 4) + 1) - delta ω (2 * (i / 4) + 2)
  else if i % 4 = 2 then nabla ω (2 * (i / 4) + 2)
  else delta ω (2 * (i / 4) + 3)

/-- For every even-length word `ω`, `Δ_2(ω) = Δ_1(ω) ∇_1(ω) - ∇_2(ω)` (so `l_1 = l_2`). -/
lemma xct_l1_eq_l2 (ω : List F) (heven : Even ω.length) :
    delta ω 2 = delta ω 1 * nabla ω 1 - nabla ω 2 := by
  have hdet := congrArg (fun p => p.coeff 2) (det_prodM ω)
  rcases heven with ⟨s, hs⟩
  have hpow : ((-1 : F[X]) ^ ω.length).coeff 2 = 0 := by
    rw [hs, ← two_mul, pow_mul]; simp [coeff_one]
  rw [hpow] at hdet
  rw [Matrix.det_fin_two, coeff_sub] at hdet
  have hpar := prodM_even_parity ω ⟨s, hs⟩
  have hc0 := prodM_even_coeff_zero ω ⟨s, hs⟩
  have h00_1 : (prodM ω 0 0).coeff 1 = 0 := hpar.1 0
  have h11_1 : (prodM ω 1 1).coeff 1 = 0 := hpar.2.2.2 0
  have h01_0 : (prodM ω 0 1).coeff 0 = 0 := hpar.2.1 0
  have h10_0 : (prodM ω 1 0).coeff 0 = 0 := hpar.2.2.1 0
  have hm1 : (prodM ω 0 0 * prodM ω 1 1).coeff 2 =
      (prodM ω 0 0).coeff 2 + (prodM ω 1 1).coeff 2 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (prodM ω 0 0).coeff a * (prodM ω 1 1).coeff b)]
    simp [Finset.sum_range_succ, hc0.1, hc0.2, h00_1, h11_1]; ring
  have hm2 : (prodM ω 0 1 * prodM ω 1 0).coeff 2 =
      (prodM ω 0 1).coeff 1 * (prodM ω 1 0).coeff 1 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (prodM ω 0 1).coeff a * (prodM ω 1 0).coeff b)]
    simp [Finset.sum_range_succ, h01_0, h10_0]
  rw [hm1, hm2] at hdet
  simp only [delta, nabla, show (2 : ℕ) % 2 = 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  linear_combination hdet

def xctLeft (k : ℕ) (ω : List F) (heven : Even ω.length) : LeftVertex F k :=
  mkLeft (xctLeftCoord ω) (fun _ => by
    simp only [xctLeftCoord, show (1 : ℕ) % 4 = 1 by omega, show (2 : ℕ) % 4 = 2 by omega,
      show (1 : ℕ) / 4 = 0 by omega, show (2 : ℕ) / 4 = 0 by omega, ↓reduceIte]
    exact xct_l1_eq_l2 ω heven)

def xctRight (k : ℕ) (ω : List F) : RightVertex F k :=
  mkRight (xctRightCoord ω) (fun _ => by simp [xctRightCoord])

lemma xctLeft_nil (k : ℕ) : xctLeft (F := F) k [] ⟨0, rfl⟩ = zeroL k := by
  apply LeftVertex.ext_get
  intro i hik
  dsimp only [xctLeft]
  rw [zeroL_get, mkLeft_get _ _ hik]
  unfold xctLeftCoord nabla delta
  split_ifs <;> simp [prodM, coeff_one]

lemma xctRight_nil (k : ℕ) : xctRight (F := F) k [] = zeroR k := by
  apply RightVertex.ext_get
  intro i hik
  dsimp only [xctRight]
  rw [zeroR_get, mkRight_get _ _ hik]
  unfold xctRightCoord nabla delta
  split_ifs <;> simp [prodM, coeff_one]

/-- **XCT Walk Adjacency Step 1**: `[l(ω)] ~ ⟨r(ω)⟩` for every even-length word `ω`. -/
lemma xct_adj_same (k : ℕ) (ω : List F) (heven : Even ω.length) :
    Adj (xctLeft k ω heven) (xctRight k ω) := by
  intro i hi2 hik
  dsimp only [xctLeft, xctRight]
  rw [mkLeft_get _ _ hik, mkRight_get _ _ hik,
      mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega),
      mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega)]
  have hres : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hres with hr | hr | hr | hr
  · simp only [hr, show ¬(0 = 2 ∨ 0 = 3) by omega, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega, show (0 : ℕ) % 4 = 0 by omega,
      show (0 : ℕ) / 4 = 0 by omega, show i - 2 ≠ 0 by omega, show i - 2 ≠ 1 by omega,
      show (i - 2) % 4 = 2 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
    have hdiv : 2 * ((i - 2) / 4) + 2 = 2 * (i / 4) := by omega
    rw [hdiv]; ring
  · simp only [hr, show ¬(1 = 2 ∨ 1 = 3) by omega, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega, show (0 : ℕ) % 4 = 0 by omega,
      show (0 : ℕ) / 4 = 0 by omega, show i - 2 ≠ 0 by omega, show i - 2 ≠ 1 by omega,
      show (i - 2) % 4 = 3 by omega, show (1 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
    have hdiv : 2 * ((i - 2) / 4) + 3 = 2 * (i / 4) + 1 := by omega
    rw [hdiv]; ring
  · simp only [hr, true_or, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega,
      show (i - 2) % 4 = 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
    have hdiv : (i - 2) / 4 = i / 4 := by omega
    rw [hdiv]; ring
  · simp only [hr, or_true, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega,
      show (i - 2) % 4 = 1 by omega, show (1 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
    have hdiv : (i - 2) / 4 = i / 4 := by omega
    rw [hdiv]; ring

/-- **XCT Walk Adjacency Step 2**: `[l(ω ++ [a, b])] ~ ⟨r(ω)⟩` for every even-length `ω` and `a, b`. -/
lemma xct_adj_step (k : ℕ) (ω : List F) (heven : Even ω.length) (a b : F) :
    Adj (xctLeft k (ω ++ [a, b]) (by
      rcases heven with ⟨s, hs⟩; exact ⟨s + 1, by simp [hs]; omega⟩)) (xctRight k ω) := by
  have heven' : Even (ω ++ [a, b]).length := by
    rcases heven with ⟨s, hs⟩; exact ⟨s + 1, by simp [hs]; omega⟩
  obtain ⟨hN1, hD2, hN2, hD1⟩ := nabla_delta_append_two ω a b
  have hc0 := prodM_even_coeff_zero ω heven
  have hN0 : nabla ω 0 = 1 := by simp [nabla, hc0.1]
  have hD0 : delta ω 0 = 1 := by simp [delta, hc0.2]
  have hD0' : delta (ω ++ [a, b]) 0 = 1 := by
    simp [delta, (prodM_even_coeff_zero (ω ++ [a, b]) heven').2]
  have hx' : nabla (ω ++ [a, b]) 1 = a + nabla ω 1 := by
    have := hN1 0; simp [hN0] at this; exact this
  have hy' : delta (ω ++ [a, b]) 1 = b + delta ω 1 := by
    have := hD1 0; simp [hD0'] at this; exact this
  intro i hi2 hik
  dsimp only [xctLeft, xctRight]
  rw [mkLeft_get _ _ hik, mkRight_get _ _ hik,
      mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega),
      mkLeft_get _ _ (by omega), mkRight_get _ _ (by omega)]
  have hres : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hres with hr | hr | hr | hr
  · simp only [hr, show ¬(0 = 2 ∨ 0 = 3) by omega, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega, show (0 : ℕ) % 4 = 0 by omega,
      show (0 : ℕ) / 4 = 0 by omega, show i - 2 ≠ 0 by omega, show i - 2 ≠ 1 by omega,
      show (i - 2) % 4 = 2 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
    have hdiv : 2 * ((i - 2) / 4) + 2 = 2 * (i / 4) := by omega
    rw [hdiv, hN1 (i / 4), hx']; ring
  · simp only [hr, show ¬(1 = 2 ∨ 1 = 3) by omega, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega, show (0 : ℕ) % 4 = 0 by omega,
      show (0 : ℕ) / 4 = 0 by omega, show i - 2 ≠ 0 by omega, show i - 2 ≠ 1 by omega,
      show (i - 2) % 4 = 3 by omega, show (1 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
    have hdiv : 2 * ((i - 2) / 4) + 3 = 2 * (i / 4) + 1 := by omega
    rw [hdiv, hD2 (i / 4), hx']; ring
  · simp only [hr, true_or, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega,
      show (i - 2) % 4 = 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
    have hdiv : (i - 2) / 4 = i / 4 := by omega
    rw [hdiv, hN2 (i / 4), hy']; ring
  · simp only [hr, or_true, ↓reduceIte, xctLeftCoord, xctRightCoord,
      show i ≠ 0 by omega, show i ≠ 1 by omega,
      show (i - 2) % 4 = 1 by omega, show (1 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
    have hdiv : (i - 2) / 4 = i / 4 := by omega
    rw [hdiv, show 2 * (i / 4) + 3 = 2 * (i / 4 + 1) + 1 by omega, hD1 (i / 4 + 1),
        show 2 * (i / 4 + 1) = 2 * (i / 4) + 2 by omega, hy']; ring

private def buildWord {F : Type*} (stepA stepB : ℕ → F) : ℕ → List F
  | 0 => []
  | j + 1 => buildWord stepA stepB j ++ [stepA j, stepB j]

/-- **Matrix-Recurrence Proof of the XCT Walk Formula**:
If a backtrackless circuit `(L, R)` of length `2s` in `Λ_{k, F}` (`k ≥ 2`) starts at
`L 0 = [0], R 0 = ⟨0⟩`, then there exists a word `ω ∈ (F^*)^{2s}` such that
`xctLeft k ω = [0]` and `xctRight k ω = ⟨0⟩`. -/
theorem xct_walk_formula {k s : ℕ} (hk : 2 ≤ k) (C : BacktracklessCircuit F k s)
    (hL0 : C.L ⟨0, by have := C.hs; omega⟩ = zeroL k)
    (hR0 : C.R ⟨0, by have := C.hs; omega⟩ = zeroR k) :
    ∃ (ω : List F) (hlen : ω.length = 2 * s), (∀ c ∈ ω, c ≠ 0) ∧
      xctLeft k ω ⟨s, by omega⟩ = zeroL k ∧ xctRight k ω = zeroR k := by
  have hs := C.hs
  let nextIdx (j : ℕ) : Fin s := ⟨(j + 1) % s, Nat.mod_lt _ (by omega)⟩
  let curIdx (j : ℕ) : Fin s := ⟨j % s, Nat.mod_lt _ (by omega)⟩
  let stepA (j : ℕ) : F := (C.L (nextIdx j)).get 0 - (C.L (curIdx j)).get 0
  let stepB (j : ℕ) : F := (C.R (nextIdx j)).get 0 - (C.R (curIdx j)).get 0
  have hstepA_ne : ∀ j, stepA j ≠ 0 := by
    intro j h0
    apply C.ne_L (curIdx j)
    have hidx : (⟨((curIdx j).1 + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = nextIdx j := by
      ext; simp [curIdx, nextIdx, Nat.add_mod]
    rw [hidx]
    exact left_unique_of_adj hk (C.adj_LR (curIdx j)) (by rw [← hidx]; exact C.adj_RL (curIdx j))
      (sub_eq_zero.mp h0).symm
  have hstepB_ne : ∀ j, stepB j ≠ 0 := by
    intro j h0
    apply C.ne_R (curIdx j)
    have hidx : (⟨((curIdx j).1 + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = nextIdx j := by
      ext; simp [curIdx, nextIdx, Nat.add_mod]
    rw [hidx]
    exact right_unique_of_adj hk (by rw [← hidx]; exact C.adj_RL (curIdx j)) (C.adj_LR (nextIdx j))
      (sub_eq_zero.mp h0).symm
  let prefixWord : ℕ → List F := buildWord stepA stepB
  have hlen : ∀ j, (prefixWord j).length = 2 * j := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => simp [prefixWord, buildWord, ih]; omega
  have hne : ∀ j, ∀ c ∈ prefixWord j, c ≠ 0 := by
    intro j; induction j with
    | zero => intro c hc; simp [prefixWord, buildWord] at hc
    | succ j ih =>
      intro c hc
      simp only [prefixWord, buildWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | rfl | rfl
      · exact ih c h
      · exact hstepA_ne j
      · exact hstepB_ne j
  have hmatch : ∀ j,
      xctLeft k (prefixWord j) ⟨j, by rw [hlen j]; omega⟩ = C.L (curIdx j) ∧
      xctRight k (prefixWord j) = C.R (curIdx j) := by
    intro j
    induction j with
    | zero =>
      have hc0 : curIdx 0 = ⟨0, by omega⟩ := by ext; simp [curIdx]
      rw [hc0, hL0, hR0]
      exact ⟨xctLeft_nil k, xctRight_nil k⟩
    | succ j ih =>
      obtain ⟨ihL, ihR⟩ := ih
      have hheven : Even (prefixWord j).length := ⟨j, by rw [hlen j]; omega⟩
      have hheven' : Even (prefixWord (j + 1)).length := ⟨j + 1, by rw [hlen (j + 1)]; omega⟩
      have hadj1 : Adj (xctLeft k (prefixWord (j + 1)) hheven') (C.R (curIdx j)) := by
        rw [← ihR]; exact xct_adj_step k (prefixWord j) hheven (stepA j) (stepB j)
      have hidx : (⟨((curIdx j).1 + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = curIdx (j + 1) := by
        ext; simp [curIdx, Nat.add_mod]
      have hadj2 : Adj (C.L (curIdx (j + 1))) (C.R (curIdx j)) := by
        rw [← hidx]; exact C.adj_RL (curIdx j)
      have hN0 : nabla (prefixWord j) 0 = 1 := by
        simp [nabla, (prodM_even_coeff_zero (prefixWord j) hheven).1]
      have hD0' : delta (prefixWord (j + 1)) 0 = 1 := by
        simp [delta, (prodM_even_coeff_zero (prefixWord (j + 1)) hheven').2]
      have hL0_eq : (xctLeft k (prefixWord (j + 1)) hheven').get 0 = (C.L (curIdx (j + 1))).get 0 := by
        dsimp only [xctLeft]
        rw [mkLeft_get _ _ (Nat.zero_le k)]
        simp only [xctLeftCoord, show (0 : ℕ) % 4 = 0 by omega, show (0 : ℕ) / 4 = 0 by omega,
          ↓reduceIte]
        have hN1 := (nabla_delta_append_two (prefixWord j) (stepA j) (stepB j)).1 0
        simp only [mul_zero, zero_add, hN0, mul_one] at hN1
        have hprev : nabla (prefixWord j) 1 = (C.L (curIdx j)).get 0 := by
          have := congrArg (fun v => v.get 0) ihL
          dsimp only [xctLeft] at this
          rw [mkLeft_get _ _ (Nat.zero_le k)] at this
          simpa [xctLeftCoord] using this
        have hnext_eq : nextIdx j = curIdx (j + 1) := by ext; simp [nextIdx, curIdx]
        change nabla (prefixWord j ++ [stepA j, stepB j]) 1 = _
        rw [hN1, hprev, show stepA j = (C.L (curIdx (j + 1))).get 0 - (C.L (curIdx j)).get 0 by
          simp [stepA, hnext_eq]]
        ring
      have hL_eq : xctLeft k (prefixWord (j + 1)) hheven' = C.L (curIdx (j + 1)) :=
        left_unique_of_adj hk hadj1 hadj2 hL0_eq
      have hadjR1 : Adj (C.L (curIdx (j + 1))) (xctRight k (prefixWord (j + 1))) := by
        rw [← hL_eq]; exact xct_adj_same k (prefixWord (j + 1)) hheven'
      have hadjR2 : Adj (C.L (curIdx (j + 1))) (C.R (curIdx (j + 1))) := C.adj_LR (curIdx (j + 1))
      have hR0_eq : (xctRight k (prefixWord (j + 1))).get 0 = (C.R (curIdx (j + 1))).get 0 := by
        dsimp only [xctRight]
        rw [mkRight_get _ _ (Nat.zero_le k)]
        simp only [xctRightCoord, ↓reduceIte]
        have hD1 := (nabla_delta_append_two (prefixWord j) (stepA j) (stepB j)).2.2.2 0
        simp only [mul_zero, zero_add] at hD1
        have hD0_eq : delta (prefixWord j ++ [stepA j, stepB j]) 0 = 1 := hD0'
        rw [hD0_eq, mul_one] at hD1
        have hprev : delta (prefixWord j) 1 = (C.R (curIdx j)).get 0 := by
          have := congrArg (fun v => v.get 0) ihR
          dsimp only [xctRight] at this
          rw [mkRight_get _ _ (Nat.zero_le k)] at this
          simpa [xctRightCoord] using this
        have hnext_eq : nextIdx j = curIdx (j + 1) := by ext; simp [nextIdx, curIdx]
        change delta (prefixWord j ++ [stepA j, stepB j]) 1 = _
        rw [hD1, hprev, show stepB j = (C.R (curIdx (j + 1))).get 0 - (C.R (curIdx j)).get 0 by
          simp [stepB, hnext_eq]]
        ring
      exact ⟨hL_eq, right_unique_of_adj hk hadjR1 hadjR2 hR0_eq⟩
  obtain ⟨hLs, hRs⟩ := hmatch s
  have hcs : curIdx s = ⟨0, by omega⟩ := by ext; simp [curIdx]
  rw [hcs, hL0] at hLs
  rw [hcs, hR0] at hRs
  exact ⟨prefixWord s, hlen s, hne s, hLs, hRs⟩

/-! ### 5-Line Self-Contained Proof of the Girth Lower Bound `g(Λ_{k, F}) ≥ g_k` -/

/-- **5-Line Self-Contained Girth Lower Bound (Every Field `F`, Every `k ≥ 2`)**:
Every backtrackless circuit of length `2s` in `Λ_{k, F}` satisfies `2s ≥ g_k`. -/
theorem girth_lower_bound {k s : ℕ} (hk : 2 ≤ k) (C : BacktracklessCircuit F k s) :
    gk k ≤ 2 * s := by
  -- Move starting edge `L 0 ~ R 0` to `[0] ~ ⟨0⟩` by edge-transitivity
  have hs := C.hs
  obtain ⟨φ, hφL, hφR⟩ := exists_endo_to_origin hk (C.adj_LR ⟨0, by omega⟩)
  let C' := φ.mapCircuit C
  have hL0 : C'.L ⟨0, by omega⟩ = zeroL k := hφL
  have hR0 : C'.R ⟨0, by omega⟩ = zeroR k := hφR
  obtain ⟨ω, hlen, hne, hL_end, hR_end⟩ := xct_walk_formula hk C' hL0 hR0
  have heven : Even ω.length := ⟨s, by omega⟩
  -- Extract vanishing of `∇_m`, `Δ_m` from `xctLeft = [0]` and `xctRight = ⟨0⟩`
  have hy0 : delta ω 1 = 0 := by
    have := congrArg (fun v => v.get 0) hR_end
    dsimp only [xctRight] at this
    rw [mkRight_get _ _ (Nat.zero_le k), zeroR_get] at this
    simpa [xctRightCoord] using this
  have hN_odd : ∀ j, 4 * j ≤ k → nabla ω (2 * j + 1) = 0 := by
    intro j hj
    have := congrArg (fun v => v.get (4 * j)) hL_end
    dsimp only [xctLeft] at this
    rw [mkLeft_get _ _ hj, zeroL_get] at this
    simpa [xctLeftCoord, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
  have hD_even : ∀ j, 4 * j + 1 ≤ k → delta ω (2 * j + 2) = 0 := by
    intro j hj
    have := congrArg (fun v => v.get (4 * j + 1)) hL_end
    dsimp only [xctLeft] at this
    rw [mkLeft_get _ _ hj, zeroL_get] at this
    simpa [xctLeftCoord, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
  have hN_even : ∀ j, 4 * j + 2 ≤ k → nabla ω (2 * j + 2) = 0 := by
    intro j hj
    have := congrArg (fun v => v.get (4 * j + 2)) hL_end
    dsimp only [xctLeft] at this
    rw [mkLeft_get _ _ hj, zeroL_get] at this
    simp only [xctLeftCoord, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega,
      hy0, zero_mul, zero_sub, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega] at this
    exact neg_eq_zero.mp this
  have hD_odd : ∀ j, 4 * j + 3 ≤ k → delta ω (2 * j + 3) = 0 := by
    intro j hj
    have := congrArg (fun v => v.get (4 * j + 3)) hL_end
    dsimp only [xctLeft] at this
    rw [mkLeft_get _ _ hj, zeroL_get] at this
    simp only [xctLeftCoord, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega,
      hy0, zero_mul, zero_sub, ↓reduceIte, show (3 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega] at this
    exact neg_eq_zero.mp this
  -- Write `P_ω(t) = [[1 + A₁, B], [C, 1 + D₁]]`; show `coeff (2*s)` of `A₁ * D₁ - B * C` is `0` when `2*s < g_k`!
  by_contra hlt
  push Not at hlt
  let A₁ : F[X] := prodM ω 0 0 - 1
  let D₁ : F[X] := prodM ω 1 1 - 1
  let B : F[X] := prodM ω 0 1
  let C_p : F[X] := prodM ω 1 0
  have hpar := prodM_even_parity ω heven
  have hc0 := prodM_even_coeff_zero ω heven
  have hA1_zero : ∀ d < 2 * ((k - 2) / 4) + 4, A₁.coeff d = 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; simp [A₁, hc0.1]
    · by_cases hodd : d % 2 = 1
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
        simp only [A₁, coeff_sub, coeff_one, show 2 * j + 1 ≠ 0 by omega, ↓reduceIte, sub_zero]
        exact hpar.1 j
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 2 := ⟨d / 2 - 1, by omega⟩
        have h4 : 4 * j + 2 ≤ k := by omega
        have hne_val := hN_even j h4
        simp only [A₁, coeff_sub, coeff_one, show 2 * j + 2 ≠ 0 by omega, ↓reduceIte, sub_zero]
        simpa [nabla, show (2 * j + 2) % 2 = 0 by omega] using hne_val
  have hD1_zero : ∀ d < 2 * ((k - 1) / 4) + 4, D₁.coeff d = 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; simp [D₁, hc0.2]
    · by_cases hodd : d % 2 = 1
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
        simp only [D₁, coeff_sub, coeff_one, show 2 * j + 1 ≠ 0 by omega, ↓reduceIte, sub_zero]
        exact hpar.2.2.2 j
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 2 := ⟨d / 2 - 1, by omega⟩
        have h4 : 4 * j + 1 ≤ k := by omega
        have hde_val := hD_even j h4
        simp only [D₁, coeff_sub, coeff_one, show 2 * j + 2 ≠ 0 by omega, ↓reduceIte, sub_zero]
        simpa [delta, show (2 * j + 2) % 2 = 0 by omega] using hde_val
  have hB_zero : ∀ d < 2 * (k / 4) + 3, B.coeff d = 0 := by
    intro d hd
    by_cases hodd : d % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j := ⟨d / 2, by omega⟩
      exact hpar.2.1 j
    · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
      have h4 : 4 * j ≤ k := by omega
      have := hN_odd j h4
      simpa [B, nabla, show (2 * j + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega] using this
  have hC_zero : ∀ d < 2 * ((k + 1) / 4) + 3, C_p.coeff d = 0 := by
    intro d hd
    by_cases hodd : d % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j := ⟨d / 2, by omega⟩
      exact hpar.2.2.1 j
    · by_cases hd1 : d = 1
      · subst hd1
        simpa [C_p, delta, show (1 : ℕ) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega] using hy0
      · obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j + 3 := ⟨d / 2 - 1, by omega⟩
        have h4 : 4 * j + 3 ≤ k := by omega
        have := hD_odd j h4
        simpa [C_p, delta, show (2 * j + 3) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega] using this
  -- Key degree bounds: both products have valuation ≥ g_k > 2*s!
  have hsum1 : 2 * s < (2 * ((k - 2) / 4) + 4) + (2 * ((k - 1) / 4) + 4) := by
    unfold gk at hlt; split_ifs at hlt <;> omega
  have hsum2 : 2 * s < (2 * (k / 4) + 3) + (2 * ((k + 1) / 4) + 3) := by
    unfold gk at hlt; split_ifs at hlt <;> omega
  have hAD : (A₁ * D₁).coeff (2 * s) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 < 2 * ((k - 2) / 4) + 4
    · rw [hA1_zero p.1 h1, zero_mul]
    · rw [hD1_zero p.2 (by omega), mul_zero]
  have hBC : (B * C_p).coeff (2 * s) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 < 2 * (k / 4) + 3
    · rw [hB_zero p.1 h1, zero_mul]
    · rw [hC_zero p.2 (by omega), mul_zero]
  -- Now compare `[t^{2s}]` in `det P_ω(t) - 1 = A₁ + D₁ + A₁*D₁ - B*C = 0`!
  have hdet0 : (A₁ + D₁ + A₁ * D₁ - B * C_p) = 0 := by
    have hd : (prodM ω).det = 1 := by
      rw [det_prodM, hlen, pow_mul]; norm_num
    have hdet2 : (prodM ω).det = (1 + A₁) * (1 + D₁) - B * C_p := by
      rw [Matrix.det_fin_two]; simp [A₁, D₁, B, C_p]
    linear_combination hdet2.symm.trans hd
  have hcoeff := congrArg (fun p => p.coeff (2 * s)) hdet0
  simp only [coeff_sub, coeff_add, coeff_zero, hAD, hBC, add_zero, sub_zero] at hcoeff
  have hlead := prodM_leading_and_deg ω hne
  have hA1_2s : A₁.coeff (2 * s) = ω.prod := by
    simp only [A₁, coeff_sub, coeff_one, show 2 * s ≠ 0 by omega, ↓reduceIte, sub_zero]
    rw [← hlen]; exact hlead.1
  have hD1_2s : D₁.coeff (2 * s) = 0 := by
    have hwnil : ω ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    simp only [D₁, coeff_sub, coeff_one, show 2 * s ≠ 0 by omega, ↓reduceIte, sub_zero]
    exact hlead.2.2.2.2 hwnil (2 * s) (by omega)
  rw [hA1_2s, hD1_2s, add_zero] at hcoeff
  have hprod_ne : ω.prod ≠ 0 := List.prod_ne_zero (fun h => hne 0 h rfl)
  exact hprod_ne hcoeff

/-! ### Circuit Construction from `P_ω(t) ≡ I (mod t^n)` -/

/-- **Proposition (`circuit_of_P_congr_one`)**:
Let `n ≥ 3` and `ω ∈ (F^*)^{2n}`. If every entry of `P_ω(t) - I` has vanishing coefficients
for all degrees `< n`, then `Λ_{2n - 4, F}` admits a backtrackless circuit of length `2n`! -/
theorem circuit_of_P_congr_one {n : ℕ} (hn : 3 ≤ n) (ω : List F)
    (hlen : ω.length = 2 * n) (hne : ∀ c ∈ ω, c ≠ 0)
    (h00 : ∀ j, 0 < j → j < n → (prodM ω 0 0).coeff j = 0)
    (h01 : ∀ j, j < n → (prodM ω 0 1).coeff j = 0)
    (h10 : ∀ j, j < n → (prodM ω 1 0).coeff j = 0)
    (h11 : ∀ j, 0 < j → j < n → (prodM ω 1 1).coeff j = 0) :
    Nonempty (BacktracklessCircuit F (2 * n - 4) n) := by
  let k := 2 * n - 4
  have hk : 2 ≤ k := by omega
  let pref (j : ℕ) : List F := ω.take (2 * j)
  have hpref_len : ∀ j ≤ n, (pref j).length = 2 * j := by
    intro j hj; simp [pref, hlen]; omega
  have hpref_even : ∀ j ≤ n, Even (pref j).length := fun j hj => ⟨j, by rw [hpref_len j hj]; omega⟩
  have hpref_step : ∀ (j : ℕ) (hj : j < n),
      pref (j + 1) = pref j ++ [ω.get ⟨2 * j, by rw [hlen]; omega⟩, ω.get ⟨2 * j + 1, by rw [hlen]; omega⟩] := by
    intro j hj
    apply List.ext_getElem
    · simp [pref, hlen]; omega
    · intro i hi1 hi2
      simp only [pref, List.getElem_take, List.getElem_append, List.length_take, hlen]
      have hmin : min (2 * j) (2 * n) = 2 * j := Nat.min_eq_left (by omega)
      split_ifs with hlt
      · rfl
      · have hi1' : i < 2 * (j + 1) := by rw [hpref_len (j + 1) (by omega)] at hi1; exact hi1
        have hi_cases : i = 2 * j ∨ i = 2 * j + 1 := by rw [hmin] at hlt; omega
        rcases hi_cases with rfl | rfl
        · simp [hmin]
        · simp [hmin, show 2 * j + 1 - 2 * j = 1 by omega]
  have hpref_n : pref n = ω := by
    simp [pref, List.take_of_length_le (by omega : ω.length ≤ 2 * n)]
  have hEndL : xctLeft k ω (by rw [hlen]; exact ⟨n, by omega⟩) = zeroL k := by
    apply LeftVertex.ext_get
    intro i hik
    dsimp only [xctLeft]
    rw [zeroL_get, mkLeft_get _ _ hik]
    unfold xctLeftCoord nabla delta
    have hD1 : (prodM ω 1 0).coeff 1 = 0 := h10 1 (by omega)
    have hres : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hres with hr | hr | hr | hr
    · have hlt : 2 * (i / 4) + 1 < n := by omega
      simp [hr, show (2 * (i / 4) + 1) % 2 = 1 by omega, h01 _ hlt]
    · have hlt : 2 * (i / 4) + 2 < n := by omega
      simp [hr, show (2 * (i / 4) + 2) % 2 = 0 by omega, h11 _ (by omega) hlt]
    · have hlt : 2 * (i / 4) + 2 < n := by omega
      simp [hr, show (2 * (i / 4) + 2) % 2 = 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
        hD1, h00 _ (by omega) hlt]
    · have hlt : 2 * (i / 4) + 3 < n := by omega
      simp [hr, show (2 * (i / 4) + 3) % 2 = 1 by omega, show (1 : ℕ) % 2 = 1 by omega,
        hD1, h10 _ hlt]
  have hEndR : xctRight k ω = zeroR k := by
    have hadj_end : Adj (zeroL k) (xctRight k ω) := by
      rw [← hEndL]; exact xct_adj_same k ω (by rw [hlen]; exact ⟨n, by omega⟩)
    have h0 : (xctRight k ω).get 0 = 0 := by
      dsimp only [xctRight]
      rw [mkRight_get _ _ (Nat.zero_le k)]
      simp only [xctRightCoord, ↓reduceIte, delta, show (1 : ℕ) % 2 = 1 by omega,
        show (1 : ℕ) ≠ 0 by omega]
      exact h10 1 (by omega)
    exact right_unique_of_adj hk hadj_end (adj_zero k) (by simpa [zeroR_get] using h0)
  refine ⟨{
    hs := by omega
    L := fun j => xctLeft k (pref j.1) (hpref_even j.1 (Nat.le_of_lt j.2))
    R := fun j => xctRight k (pref j.1)
    adj_LR := fun j => xct_adj_same k (pref j.1) (hpref_even j.1 (Nat.le_of_lt j.2))
    adj_RL := fun j => by
      by_cases hlast : j.1 + 1 = n
      · have hL_eq : xctLeft k (pref ((j.1 + 1) % n)) (hpref_even _ (Nat.le_of_lt (Nat.mod_lt _ (by omega)))) =
            xctLeft k (pref (j.1 + 1)) (hpref_even (j.1 + 1) (by omega)) := by
          simp only [hlast, Nat.mod_self, hpref_n]
          simp only [pref, mul_zero, List.take_zero]
          rw [xctLeft_nil, hEndL]
        rw [hL_eq]
        have := xct_adj_step k (pref j.1) (hpref_even j.1 (Nat.le_of_lt j.2))
          (ω.get ⟨2 * j.1, by rw [hlen]; omega⟩) (ω.get ⟨2 * j.1 + 1, by rw [hlen]; omega⟩)
        simpa [hpref_step j.1 j.2] using this
      · have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have := xct_adj_step k (pref j.1) (hpref_even j.1 (Nat.le_of_lt j.2))
          (ω.get ⟨2 * j.1, by rw [hlen]; omega⟩) (ω.get ⟨2 * j.1 + 1, by rw [hlen]; omega⟩)
        simpa [hmod, hpref_step j.1 j.2] using this
    ne_L := fun j hEq => by
      have h0 := congrArg (fun v => v.get 0) hEq
      have hL_next : (xctLeft k (pref ((j.1 + 1) % n))
          (hpref_even _ (Nat.le_of_lt (Nat.mod_lt _ (by omega))))).get 0 =
          (xctLeft k (pref (j.1 + 1)) (hpref_even (j.1 + 1) (by omega))).get 0 := by
        by_cases hlast : j.1 + 1 = n
        · simp only [hlast, Nat.mod_self, hpref_n]
          simp only [pref, mul_zero, List.take_zero]
          rw [xctLeft_nil, hEndL]
        · have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
      rw [hL_next] at h0
      dsimp only [xctLeft] at h0
      rw [mkLeft_get _ _ (Nat.zero_le k), mkLeft_get _ _ (Nat.zero_le k)] at h0
      simp only [xctLeftCoord, show (0 : ℕ) % 4 = 0 by omega, show (0 : ℕ) / 4 = 0 by omega,
        ↓reduceIte] at h0
      rw [hpref_step j.1 j.2] at h0
      have hN1 := (nabla_delta_append_two (pref j.1) (ω.get ⟨2 * j.1, by rw [hlen]; omega⟩)
        (ω.get ⟨2 * j.1 + 1, by rw [hlen]; omega⟩)).1 0
      have hN0 : nabla (pref j.1) 0 = 1 := by
        simp [nabla, (prodM_even_coeff_zero (pref j.1) (hpref_even j.1 (Nat.le_of_lt j.2))).1]
      simp only [mul_zero, zero_add, hN0, mul_one] at hN1
      rw [hN1] at h0
      have hcz : ω.get ⟨2 * j.1, by rw [hlen]; omega⟩ = 0 := by linear_combination -h0
      exact hne _ (List.get_mem _ _) hcz
    ne_R := fun j hEq => by
      have h0 := congrArg (fun v => v.get 0) hEq
      have hR_next : (xctRight k (pref ((j.1 + 1) % n))).get 0 =
          (xctRight k (pref (j.1 + 1))).get 0 := by
        by_cases hlast : j.1 + 1 = n
        · simp only [hlast, Nat.mod_self, hpref_n]
          simp only [pref, mul_zero, List.take_zero]
          rw [xctRight_nil, hEndR]
        · have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
      rw [hR_next] at h0
      dsimp only [xctRight] at h0
      rw [mkRight_get _ _ (Nat.zero_le k), mkRight_get _ _ (Nat.zero_le k)] at h0
      simp only [xctRightCoord, ↓reduceIte] at h0
      rw [hpref_step j.1 j.2] at h0
      have hD1 := (nabla_delta_append_two (pref j.1) (ω.get ⟨2 * j.1, by rw [hlen]; omega⟩)
        (ω.get ⟨2 * j.1 + 1, by rw [hlen]; omega⟩)).2.2.2 0
      have hD0' : delta (pref j.1 ++ [ω.get ⟨2 * j.1, by rw [hlen]; omega⟩, ω.get ⟨2 * j.1 + 1, by rw [hlen]; omega⟩]) 0 = 1 := by
        rw [← hpref_step j.1 j.2]
        simp [delta, (prodM_even_coeff_zero (pref (j.1 + 1)) (hpref_even (j.1 + 1) (by omega))).2]
      simp only [mul_zero, zero_add, hD0', mul_one] at hD1
      rw [hD1] at h0
      have hcz : ω.get ⟨2 * j.1 + 1, by rw [hlen]; omega⟩ = 0 := by linear_combination -h0
      exact hne _ (List.get_mem _ _) hcz
  }⟩

/-- Corollary: A backtrackless `2n`-circuit in `Λ_{2n-4, F}` yields one in `Λ_{k, F}` for all
`2 ≤ k ≤ 2n - 4` (in particular for both `k = 2n - 4` and `k = 2n - 5` when `n ≥ 4`). -/
theorem circuit_of_P_congr_one_le {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ 2 * n - 4)
    (ω : List F) (hlen : ω.length = 2 * n) (hne : ∀ c ∈ ω, c ≠ 0)
    (h00 : ∀ j, 0 < j → j < n → (prodM ω 0 0).coeff j = 0)
    (h01 : ∀ j, j < n → (prodM ω 0 1).coeff j = 0)
    (h10 : ∀ j, j < n → (prodM ω 1 0).coeff j = 0)
    (h11 : ∀ j, 0 < j → j < n → (prodM ω 1 1).coeff j = 0) :
    Nonempty (BacktracklessCircuit F k n) := by
  obtain ⟨C⟩ := circuit_of_P_congr_one hn ω hlen hne h00 h01 h10 h11
  exact ⟨C.proj hk hkn⟩

end GraphModel

end DkqOddGirth
