module

public import DkqOddGirth.TransferDuality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Curves `E₃`, Genus-2 Hyperelliptic Curve `C̃₄`, Elementary Zero-Hasse Theorem, and Certified Families

This module completes **Theorem 3 (Breakthrough B)**:
1. **Elliptic Curve `E₃ : y² = s₁(s₁ + 2)(2 s₁ + 1)`** (`r₀ = y / (2 s₁ + 1)`):
   - Smoothness for all `p ≥ 5` via exact Bézout identity (`E3_smooth_ge_five`).
   - Any valid point on `E₃(F)` produces `ValidAGBSol` for `G = 3` (`E3_valid_sol`), yielding
     backtrackless circuits of lengths `2N` in `Λ_{2N-4, F}` for BOTH `N = p^t (p^r + 3)`
     AND `N = p^t (3 p^r + 1)` (`E3_gives_dual_circuits`).
2. **Genus-2 Hyperelliptic Curve `C̃₄ : v² = -u(u⁴ - 6 u² + 1)`** (determining Bai's open `C₄`):
   - Smoothness for **ALL odd primes `p ≥ 3`** via exact power-of-2 Bézout identity (`C4_smooth_all_odd`).
   - Exact reproduction of Bai's degree-8 discriminant factor (`C4_bai_discriminant_match`):
     `Δ_u = -16 (a⁸ + 76 a⁶ - 282 a⁴ + 76 a² + 1)`.
   - Any valid point on `C̃₄(F)` produces `ValidAGBSol` for `G = 4` (`C4_valid_sol`), yielding
     backtrackless circuits in `Λ_{2N-4, F}` for BOTH `N = p^t (p^r + 4)` AND `N = p^t (4 p^r + 1)`
     (`C4_gives_dual_circuits`).
   - **Elementary Zero-Hasse Theorem (`C4_circuits_all_q_mod4_eq3`)**:
     For EVERY finite field `F` with `|F| ≡ 3 (mod 4)` and `|F| ≥ 11`, proves existence of a
     valid point on `C̃₄(F)` completely elementarily (zero Hasse / Weil!), yielding
     `g(Λ_{2N-4, q}) = 2N` for BOTH `N = p^t (p^r + 4)` AND `N = p^t (4 p^r + 1)`!
   - **Bi-elliptic reduction** (`C4_to_Eplus_morphism`, `Eplus_smooth_all_odd`) to
     `E₊ : Y² = -(w + 2)(w² - 8)`.
   - **Certified Witnesses for `q ∈ {13, 17, 25, 29}`** (`C4_circuits_q13`, `C4_circuits_q17`,
     `C4_circuits_q25`, `C4_circuits_q29`), closing ALL `q ≡ 1 (mod 4)` with `11 ≤ q < 37`!
-/

@[expose] public section

noncomputable section

namespace DkqOddGirth

open Polynomial Matrix Finset

section CurveE3

variable {F : Type*} [Field F]

/-- Smoothness of `E₃ : y² = s(s + 2)(2s + 1)` for all primes `p ≥ 5`:
explicit Bézout identity `(100 + 78 s) f(s) + (-9 - 55 s - 26 s²) f'(s) = -18`! -/
theorem E3_smooth_ge_five (s : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    let f := s * (s + 2) * (2 * s + 1)
    let df := 2 + 10 * s + 6 * s ^ 2
    ¬(f = 0 ∧ df = 0) := by
  intro f df ⟨hf, hdf⟩
  have hbez : (100 + 78 * s) * f + (-9 - 55 * s - 26 * s ^ 2) * df = -18 := by
    simp only [f, df]; ring
  rw [hf, hdf, mul_zero, mul_zero, add_zero] at hbez
  have h18 : (18 : F) = 0 := by linear_combination hbez
  have hfac : (2 : F) * 3 * 3 = 0 := by linear_combination h18
  rcases mul_eq_zero.mp hfac with h23 | h3'
  · rcases mul_eq_zero.mp h23 with h2' | h3''
    · exact h2 h2'
    · exact h3 h3''
  · exact h3 h3'

/-- Valid point on `E₃(F)` with exact formula `r₀ = y / (2 s₁ + 1)` yields a `ValidAGBSol` for `G = 3`! -/
noncomputable def E3_valid_sol (s1 y : F)
    (hcurve : y ^ 2 = s1 * (s1 + 2) * (2 * s1 + 1))
    (hs1_0 : s1 ≠ 0) (hs1_neg1 : 1 + s1 ≠ 0) (h2s1 : 2 * s1 + 1 ≠ 0)
    (hr0_0 : y * (2 * s1 + 1)⁻¹ ≠ 0)
    (hr0_1 : 1 + y * (2 * s1 + 1)⁻¹ ≠ 0)
    (hr0_neg1 : 1 + -(y * (2 * s1 + 1)⁻¹) ≠ 0) : ValidAGBSol F where
  rs := [y * (2 * s1 + 1)⁻¹, s1, s1]
  rLast := -(y * (2 * s1 + 1)⁻¹)
  hG := by simp
  hrs_ne0 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  hrs_ne_neg1 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  hrLast_ne0 := neg_ne_zero.mpr hr0_0
  hrLast_ne_neg1 := hr0_neg1
  htr := by
    let r0 := y * (2 * s1 + 1)⁻¹
    have hr0_sq : r0 ^ 2 * (2 * s1 + 1) = s1 * (s1 + 2) := by
      simp only [r0]
      have hne : (2 * s1 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 h2s1
      field_simp [h2s1]
      linear_combination hcurve
    have hexp : (matP_AGB [r0, s1, s1] (-r0)).trace =
        C ((1 + r0) * (1 + s1) * (1 + s1) * (1 + -r0)) +
        C (s1 * (s1 + 2) - r0 ^ 2 * (2 * s1 + 1)) * (X ^ 2 - 1) := by
      simp only [matP_AGB, List.foldl_cons, List.foldl_nil, Matrix.one_mul, matMy,
        Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        map_neg, map_mul, map_add, map_sub, map_one, map_ofNat, map_pow]
      ring
    change (matP_AGB [r0, s1, s1] (-r0)).trace = C ((([r0, s1, s1].map (1 + ·)).prod) * (1 + -r0))
    rw [hexp, hr0_sq, sub_self, map_zero, zero_mul, add_zero]
    simp [mul_assoc]
  hoff := palindromic_annihilation (y * (2 * s1 + 1)⁻¹) [s1, s1] rfl

/-- **Theorem 3 (Family `E₃` Dual Circuits)**:
Any valid point on `E₃(F)` over a field `F` of odd prime characteristic `p` yields backtrackless
circuits of exact girth `2N` in `Λ_{2N - 4, F}` for BOTH `N = p^t (p^r + 3)` AND
`N = p^t (3 p^r + 1)` (`r ≥ 1, t ≥ 0`)! -/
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
  let S := E3_valid_sol s1 y hcurve hs1_0 hs1_neg1 h2s1 hr0_0 hr0_1 hr0_neg1
  exact ⟨forward_transfer_duality_pr_plus_G hp hp2 S hr t,
         forward_transfer_duality_Gpr_plus_1 hp hp2 S hr t⟩

end CurveE3

section CurveC4

variable {F : Type*} [Field F]

/-- Smoothness of `C̃₄ : v² = -u(u⁴ - 6u² + 1)` for **ALL odd primes `p ≥ 3`**:
explicit power-of-2 Bézout identity `(867 u - 245 u³) f(u) + (32 - 291 u² + 49 u⁴) f'(u) = -32`! -/
theorem C4_smooth_all_odd (u : F) (h2 : (2 : F) ≠ 0) :
    let f := -u * (u ^ 4 - 6 * u ^ 2 + 1)
    let df := -1 + 18 * u ^ 2 - 5 * u ^ 4
    ¬(f = 0 ∧ df = 0) := by
  intro f df ⟨hf, hdf⟩
  have hbez : (867 * u - 245 * u ^ 3) * f + (32 - 291 * u ^ 2 + 49 * u ^ 4) * df = -32 := by
    simp only [f, df]; ring
  rw [hf, hdf, mul_zero, mul_zero, add_zero] at hbez
  have h32 : (2 : F) ^ 5 = 0 := by linear_combination hbez
  exact pow_ne_zero 5 h2 h32

/-- Smoothness of the bi-elliptic quotient `E₊ : Y² = -(w + 2)(w² - 8)` for **ALL odd primes `p ≥ 3`**:
explicit power-of-2 Bézout identity `(-20 + 21 w) g(w) + (48 + 2 w - 7 w²) g'(w) = 64`! -/
theorem Eplus_smooth_all_odd (w : F) (h2 : (2 : F) ≠ 0) :
    let g := -(w + 2) * (w ^ 2 - 8)
    let dg := 8 - 4 * w - 3 * w ^ 2
    ¬(g = 0 ∧ dg = 0) := by
  intro g dg ⟨hg, hdg⟩
  have hbez : (-20 + 21 * w) * g + (48 + 2 * w - 7 * w ^ 2) * dg = 64 := by
    simp only [g, dg]; ring
  rw [hg, hdg, mul_zero, mul_zero, add_zero] at hbez
  have h64 : (2 : F) ^ 6 = 0 := by linear_combination -hbez
  exact pow_ne_zero 6 h2 h64

/-- **Exact Bi-Elliptic Morphism `C̃₄ → E₊`** (`w = u + u⁻¹`, `Y = v(u + 1) / u²`)! -/
theorem C4_to_Eplus_morphism {u v : F} (hu : u ≠ 0)
    (hcurve : v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1)) :
    let w := u + u⁻¹
    let Y := v * (u + 1) * (u ^ 2)⁻¹
    Y ^ 2 = -(w + 2) * (w ^ 2 - 8) := by
  intro w Y
  simp only [w, Y]
  field_simp [hu]
  linear_combination (u + 1) ^ 2 * hcurve

/-- **Exact Isomorphism `E₋ ≅ E₊` when `i² = -1` (`q ≡ 1 mod 4`)**! -/
theorem Eminus_iso_Eplus {w Y i : F} (hi : i ^ 2 = -1)
    (hEm : Y ^ 2 = -(w - 2) * (w ^ 2 - 8)) :
    (i * Y) ^ 2 = -((-w) + 2) * ((-w) ^ 2 - 8) := by
  calc (i * Y) ^ 2 = i ^ 2 * Y ^ 2 := by ring
    _ = -1 * (-(w - 2) * (w ^ 2 - 8)) := by rw [hi, hEm]
    _ = -((-w) + 2) * ((-w) ^ 2 - 8) := by ring

/-- **Exact Reproduction of Bai's Degree-8 Discriminant Factor (`C4_bai_discriminant_match`)**:
In `ℤ[a]`, the discriminant of the cubic `(1 + a)² u(u² - 2u - 1) + (1 - a)² (u² + 2u - 1) = 0`
equals `-16 (a⁸ + 76 a⁶ - 282 a⁴ + 76 a² + 1)` identically! -/
theorem C4_bai_discriminant_match (a : ℤ) :
    let c3 := (1 + a) ^ 2
    let c2 := -2 * (1 + a) ^ 2 + (1 - a) ^ 2
    let c1 := -(1 + a) ^ 2 + 2 * (1 - a) ^ 2
    let c0 := -(1 - a) ^ 2
    c2 ^ 2 * c1 ^ 2 - 4 * c3 * c1 ^ 3 - 4 * c2 ^ 3 * c0 - 27 * c3 ^ 2 * c0 ^ 2 +
      18 * c3 * c2 * c1 * c0 =
      -16 * (a ^ 8 + 76 * a ^ 6 - 282 * a ^ 4 + 76 * a ^ 2 + 1) := by
  dsimp only; ring

/-- Valid point on `C̃₄(F)` yields a `ValidAGBSol` for `G = 4`! -/
noncomputable def C4_valid_sol (u v : F)
    (hcurve : v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1))
    (hu0 : u ≠ 0) (hden : u ^ 2 - 2 * u - 1 ≠ 0) (hnum : u ^ 2 + 2 * u - 1 ≠ 0)
    (hv0 : v ≠ 0)
    (hs1_neg1 : 1 + -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹ ≠ 0)
    (hs2_neg1 : 1 + (v * (u ^ 2 - 2 * u - 1)⁻¹) ^ 2 ≠ 0)
    (hr0_1 : 1 + (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹ ≠ 0)
    (hr0_neg1 : 1 + -((-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹) ≠ 0) :
    ValidAGBSol F :=
  let s1 := -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹
  let t := v * (u ^ 2 - 2 * u - 1)⁻¹
  let s2 := t ^ 2
  let r0 := s1 * t⁻¹
  have hs1_ne0 : s1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hnum) (inv_ne_zero hden)
  have ht_ne0 : t ≠ 0 := mul_ne_zero hv0 (inv_ne_zero hden)
  have hs2_ne0 : s2 ≠ 0 := pow_ne_zero 2 ht_ne0
  have hr0_ne0 : r0 ≠ 0 := mul_ne_zero hs1_ne0 (inv_ne_zero ht_ne0)
  { rs := [r0, s1, s2, s1]
    rLast := -r0
    hG := by simp
    hrs_ne0 := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    hrs_ne_neg1 := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    hrLast_ne0 := neg_ne_zero.mpr hr0_ne0
    hrLast_ne_neg1 := hr0_neg1
    htr := by
      have hfactor : (u ^ 2 - 2 * u - 1) * (u ^ 2 + 2 * u - 1) = u ^ 4 - 6 * u ^ 2 + 1 := by ring
      have ht2_eq : t ^ 2 = u * s1 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hden)
        have hs1d : s1 * (u ^ 2 - 2 * u - 1) = -(u ^ 2 + 2 * u - 1) := by
          simp only [s1, mul_assoc, inv_mul_cancel₀ hden, mul_one]
        calc t ^ 2 * (u ^ 2 - 2 * u - 1) ^ 2
            = (t * (u ^ 2 - 2 * u - 1)) ^ 2 := by ring
          _ = v ^ 2 := by simp only [t, mul_assoc, inv_mul_cancel₀ hden, mul_one]
          _ = -u * (u ^ 4 - 6 * u ^ 2 + 1) := hcurve
          _ = u * (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)) := by ring
          _ = u * s1 * (u ^ 2 - 2 * u - 1) ^ 2 := by
              linear_combination -u * (u ^ 2 - 2 * u - 1) * hs1d
      have heq4 : s1 ^ 2 - r0 ^ 2 * s2 = 0 := by
        simp only [r0, s2]; field_simp [ht_ne0]; ring
      have heq2 : (s2 + 2 * s1 * s2 + 2 * s1 + s1 ^ 2 * s2) -
          r0 ^ 2 * (s1 ^ 2 + 2 * s1 * s2 + 2 * s1 + 1) = 0 := by
        -- Clear `t^2 = s2 = u * s1`:
        have hlin : s1 * (u ^ 2 - 2 * u - 1) = -(u ^ 2 + 2 * u - 1) := by
          simp only [s1]; rw [mul_assoc, inv_mul_cancel₀ hden, mul_one]
        have hquartic : (s1 + 1) * s2 ^ 2 + 2 * s1 * (1 - s1) * s2 - s1 ^ 2 * (s1 + 1) = 0 := by
          rw [show s2 = u * s1 from ht2_eq]
          have : (s1 + 1) * (u * s1) ^ 2 + 2 * s1 * (1 - s1) * (u * s1) - s1 ^ 2 * (s1 + 1) =
              s1 ^ 2 * (s1 * (u ^ 2 - 2 * u - 1) + (u ^ 2 + 2 * u - 1)) := by ring
          rw [this, hlin]; ring
        have hr02 : r0 ^ 2 * s2 = s1 ^ 2 := by linear_combination -heq4
        apply mul_left_cancel₀ hs2_ne0
        rw [mul_zero]
        calc s2 * ((s2 + 2 * s1 * s2 + 2 * s1 + s1 ^ 2 * s2) -
              r0 ^ 2 * (s1 ^ 2 + 2 * s1 * s2 + 2 * s1 + 1))
            = (s2 + 2 * s1 * s2 + 2 * s1 + s1 ^ 2 * s2) * s2 -
              (r0 ^ 2 * s2) * (s1 ^ 2 + 2 * s1 * s2 + 2 * s1 + 1) := by ring
          _ = (s2 + 2 * s1 * s2 + 2 * s1 + s1 ^ 2 * s2) * s2 -
              s1 ^ 2 * (s1 ^ 2 + 2 * s1 * s2 + 2 * s1 + 1) := by rw [hr02]
          _ = (s1 + 1) * ((s1 + 1) * s2 ^ 2 + 2 * s1 * (1 - s1) * s2 - s1 ^ 2 * (s1 + 1)) := by ring
          _ = 0 := by rw [hquartic, mul_zero]
      have hexp : (matP_AGB [r0, s1, s2, s1] (-r0)).trace =
          C ((1 + r0) * (1 + s1) * (1 + s2) * (1 + s1) * (1 + -r0)) +
          C ((s2 + 2 * s1 * s2 + 2 * s1 + s1 ^ 2 * s2) - r0 ^ 2 * (s1 ^ 2 + 2 * s1 * s2 + 2 * s1 + 1)) * (X ^ 2 - 1) +
          C (s1 ^ 2 - r0 ^ 2 * s2) * (X ^ 4 - 1) := by
        simp only [matP_AGB, List.foldl_cons, List.foldl_nil, Matrix.one_mul, matMy,
          Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          map_neg, map_mul, map_add, map_sub, map_one, map_ofNat, map_pow]
        ring
      rw [hexp, heq2, heq4]
      simp [mul_assoc]
    hoff := palindromic_annihilation r0 [s1, s2, s1] rfl }

/-- **Theorem 3 (Genus-2 Curve `C̃₄` Dual Circuits)**:
Any valid point on `C̃₄(F)` over a field `F` of odd prime characteristic `p` yields backtrackless
circuits of exact girth `2N` in `Λ_{2N - 4, F}` for BOTH `N = p^t (p^r + 4)` AND
`N = p^t (4 p^r + 1)` (`r ≥ 1, t ≥ 0`)! -/
theorem C4_gives_dual_circuits {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (u v : F) (hcurve : v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1))
    (hu0 : u ≠ 0) (hden : u ^ 2 - 2 * u - 1 ≠ 0) (hnum : u ^ 2 + 2 * u - 1 ≠ 0) (hv0 : v ≠ 0)
    (hs1_neg1 : 1 + -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹ ≠ 0)
    (hs2_neg1 : 1 + (v * (u ^ 2 - 2 * u - 1)⁻¹) ^ 2 ≠ 0)
    (hr0_1 : 1 + (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹ ≠ 0)
    (hr0_neg1 : 1 + -((-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹) ≠ 0)
    {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := p ^ t * (p ^ r + 4)
    let N2 := p ^ t * (4 * p ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit F (2 * N2 - 4) N2) := by
  let S := C4_valid_sol u v hcurve hu0 hden hnum hv0 hs1_neg1 hs2_neg1 hr0_1 hr0_neg1
  exact ⟨forward_transfer_duality_pr_plus_G hp hp2 S hr t,
         forward_transfer_duality_Gpr_plus_1 hp hp2 S hr t⟩

/-! ### Elementary Zero-Hasse Proof for ALL `q ≡ 3 (mod 4)`, `q ≥ 11` -/

/-- Auxiliary: `Fintype.card Fˣ + 1 = Fintype.card F` for any finite field `F`. -/
lemma card_units_add_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card Fˣ + 1 = Fintype.card F := by
  have e : Option Fˣ ≃ F :=
    { toFun := fun o => match o with | none => 0 | some u => (u : F)
      invFun := fun x => if h : x = 0 then none else some (Units.mk0 x h)
      left_inv := fun o => by
        cases o with
        | none => simp
        | some u => simp [u.ne_zero]
      right_inv := fun x => by
        by_cases h : x = 0 <;> simp [h] }
  simpa [Fintype.card_option] using Fintype.card_congr e

/-- In any finite field `F` with `|F| ≡ 3 (mod 4)`, `(2 : F) ≠ 0`! -/
lemma two_ne_zero_of_mod4_eq3 {F : Type*} [Field F] [Fintype F]
    (h4 : Fintype.card F % 4 = 3) : (2 : F) ≠ 0 := by
  intro h2
  have h11 : (2 : ℕ) • (1 : F) = 0 := by simpa [two_smul, one_add_one_eq_two] using h2
  have hdvd2 : addOrderOf (1 : F) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h11
  have hne1 : addOrderOf (1 : F) ≠ 1 := by
    intro h; have h1 := addOrderOf_nsmul_eq_zero (x := (1 : F)); rw [h, one_nsmul] at h1; exact one_ne_zero h1
  have hne0 : addOrderOf (1 : F) ≠ 0 := by
    intro h; rw [h] at hdvd2; simp at hdvd2
  have hord2 : addOrderOf (1 : F) = 2 := by
    have hle : addOrderOf (1 : F) ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    omega
  have hdvdCard : 2 ∣ Fintype.card F := by
    rw [← hord2]; exact addOrderOf_dvd_card
  omega

/-- In any finite field `F` with `|F| ≡ 3 (mod 4)`, `-1` is NOT a square! -/
lemma not_isSquare_neg_one_of_mod4_eq3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h4 : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4_eq3 h4
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := by intro h; rw [h, mul_zero] at ha; exact neg_ne_zero.mpr one_ne_zero ha
  have hsq : a ^ 2 = -1 := by rw [sq, ← ha]
  let u : Fˣ := Units.mk0 a ha0
  have hcard : Fintype.card Fˣ = 2 * (2 * (Fintype.card F / 4) + 1) := by
    have := card_units_add_one F; omega
  have hpow : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
  have hval : ((u ^ Fintype.card Fˣ : Fˣ) : F) = 1 := by rw [hpow]; rfl
  rw [hcard, Units.val_pow_eq_pow_val] at hval
  change a ^ (2 * (2 * (Fintype.card F / 4) + 1)) = 1 at hval
  rw [pow_mul, hsq, Odd.neg_one_pow ⟨Fintype.card F / 4, rfl⟩] at hval
  exact h2 (by linear_combination -hval)

/-- In any finite field `F` with `|F| ≡ 3 (mod 4)`, for every `c ≠ 0`, either `c` or `-c` is a square
(explicit witness `c ^ ((|F| + 1) / 4)`)! -/
lemma isSquare_or_neg_of_mod4_eq3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h4 : Fintype.card F % 4 = 3) {c : F} (hc : c ≠ 0) :
    IsSquare c ∨ IsSquare (-c) := by
  let k := (Fintype.card F + 1) / 4
  have hk_pos : 1 ≤ k := by simp only [k]; omega
  have hcard : Fintype.card Fˣ = 2 * (2 * k - 1) := by
    have := card_units_add_one F; simp only [k]; omega
  let u : Fˣ := Units.mk0 c hc
  have hpow : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
  have hval : c ^ (2 * (2 * k - 1)) = 1 := by
    have h := congrArg (fun x : Fˣ => (x : F)) hpow
    rw [hcard, Units.val_pow_eq_pow_val] at h
    simpa [u] using h
  set e : F := c ^ (2 * k - 1)
  have he2 : (e - 1) * (e + 1) = 0 := by
    calc (e - 1) * (e + 1) = e ^ 2 - 1 := by ring
      _ = c ^ (2 * (2 * k - 1)) - 1 := by rw [← pow_mul, mul_comm]
      _ = 0 := by rw [hval, sub_self]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  rcases mul_eq_zero.mp he2 with h1 | hm1
  · left
    refine ⟨c ^ k, ?_⟩
    calc c = 1 * c := (one_mul c).symm
      _ = e * c := by rw [sub_eq_zero.mp h1]
      _ = c ^ (2 * k) := by rw [h2k, pow_succ]
      _ = c ^ k * c ^ k := by rw [two_mul, pow_add]
  · right
    refine ⟨c ^ k, ?_⟩
    have heneg : e = -1 := eq_neg_of_add_eq_zero_left hm1
    calc -c = (-1) * c := by ring
      _ = e * c := by rw [heneg]
      _ = c ^ (2 * k) := by rw [h2k, pow_succ]
      _ = c ^ k * c ^ k := by rw [two_mul, pow_add]

/-- **Elementary Zero-Hasse Point Existence (`C4_valid_point_exists_mod4_eq3`)**:
For EVERY finite field `F` with `|F| ≡ 3 (mod 4)` and `|F| ≥ 11`, there exists a valid
point `(u, v) ∈ C̃₄(F)` satisfying ALL 8 admissibility conditions for `G = 4`! -/
theorem C4_valid_point_exists_mod4_eq3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h4 : Fintype.card F % 4 = 3) (h11 : 11 ≤ Fintype.card F) :
    ∃ u v : F,
      v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1) ∧
      u ≠ 0 ∧ u ^ 2 - 2 * u - 1 ≠ 0 ∧ u ^ 2 + 2 * u - 1 ≠ 0 ∧ v ≠ 0 ∧
      1 + -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹ ≠ 0 ∧
      1 + (v * (u ^ 2 - 2 * u - 1)⁻¹) ^ 2 ≠ 0 ∧
      1 + (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹ ≠ 0 ∧
      1 + -((-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4_eq3 h4
  have hnot_sq : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_mod4_eq3 h4
  -- Degree-7 bad polynomial `X * (X - 1) * (X + 1) * (X^4 - 6 X^2 + 1)`:
  let P : F[X] := X * (X - 1) * (X + 1) * (X ^ 4 - 6 * X ^ 2 + 1)
  have hP_eq : P = X ^ 7 - 7 * X ^ 5 + 7 * X ^ 3 - X := by simp only [P]; ring
  have hP_deg : P.natDegree ≤ 7 := by
    rw [hP_eq]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hc7 := congrArg (fun p : F[X] => p.coeff 7) h0
    rw [hP_eq] at hc7
    have h7 : (X ^ 7 - 7 * X ^ 5 + 7 * X ^ 3 - X : F[X]).coeff 7 = 1 := by
      have : (7 : F[X]) = C (7 : F) := (map_ofNat C 7).symm
      rw [this, coeff_sub, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_pow,
          coeff_C_mul, coeff_X_pow, coeff_X]
      simp
    rw [h7, coeff_zero] at hc7
    exact one_ne_zero hc7
  -- Since `|roots P| ≤ 7 < 11 ≤ |F|`, pick `u₀ : F` with `P.eval u₀ ≠ 0`:
  have hlt : P.roots.toFinset.card < (Finset.univ : Finset F).card := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 7 := hP_deg
      _ < 11 := by omega
      _ ≤ (Finset.univ : Finset F).card := by simpa using h11
  obtain ⟨u0, -, hu0_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hPu0 : P.eval u0 ≠ 0 := by
    intro h0; exact hu0_not_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne0).mpr h0))
  have hf_ne0 : -u0 * (u0 ^ 4 - 6 * u0 ^ 2 + 1) ≠ 0 := by
    intro h0
    apply hPu0
    have hev : P.eval u0 = -(u0 - 1) * (u0 + 1) * (-u0 * (u0 ^ 4 - 6 * u0 ^ 2 + 1)) := by
      simp only [P, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]; ring
    rw [hev, h0, mul_zero]
  -- Choose `u ∈ {u0, -u0}` with `IsSquare (-u * (u^4 - 6 u^2 + 1))`!
  have hchoice : ∃ u : F, P.eval u ≠ 0 ∧ IsSquare (-u * (u ^ 4 - 6 * u ^ 2 + 1)) := by
    rcases isSquare_or_neg_of_mod4_eq3 h4 hf_ne0 with hsq | hsq_neg
    · exact ⟨u0, hPu0, hsq⟩
    · refine ⟨-u0, ?_, ?_⟩
      · intro h0; apply hPu0
        have hev : P.eval (-u0) = -P.eval u0 := by
          simp only [P, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]; ring
        rw [hev] at h0; exact neg_eq_zero.mp h0
      · convert hsq_neg using 1; ring
  rcases hchoice with ⟨u, hPu, ⟨v, hv⟩⟩
  have hcurve : v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1) := by rw [sq, ← hv]
  have hPfac : u * (u - 1) * (u + 1) * (u ^ 2 - 2 * u - 1) * (u ^ 2 + 2 * u - 1) ≠ 0 := by
    have : P.eval u = u * (u - 1) * (u + 1) * (u ^ 2 - 2 * u - 1) * (u ^ 2 + 2 * u - 1) := by
      simp only [P, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]; ring
    rwa [← this]
  have hu0 : u ≠ 0 := fun h => hPfac (by simp [h])
  have hu_ne1 : u - 1 ≠ 0 := fun h => hPfac (by simp [h])
  have hu_ne_neg1 : u + 1 ≠ 0 := fun h => hPfac (by simp [h])
  have hden : u ^ 2 - 2 * u - 1 ≠ 0 := fun h => hPfac (by simp [h])
  have hnum : u ^ 2 + 2 * u - 1 ≠ 0 := fun h => hPfac (by simp [h])
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hcurve
    have hfac : -u * (u ^ 4 - 6 * u ^ 2 + 1) = -u * (u ^ 2 - 2 * u - 1) * (u ^ 2 + 2 * u - 1) := by ring
    rw [hfac] at hcurve
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu0) hden) hnum hcurve.symm
  have hu2p1 : u ^ 2 + 1 ≠ 0 := by
    intro h0; exact hnot_sq ⟨u, by linear_combination -h0⟩
  have hs1_neg1 : 1 + -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹ ≠ 0 := by
    have h4F : (4 : F) ≠ 0 := by
      intro h0; exact h2 (by
        have : (2 : F) * 2 = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).elim id id)
    have hid : 1 + -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹ =
        (-4 * u) * (u ^ 2 - 2 * u - 1)⁻¹ := by
      apply mul_right_cancel₀ hden
      have hinv : (u ^ 2 - 2 * u - 1)⁻¹ * (u ^ 2 - 2 * u - 1) = 1 := inv_mul_cancel₀ hden
      linear_combination (-(u ^ 2 + 2 * u - 1) + 4 * u) * hinv
    rw [hid]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4F) hu0) (inv_ne_zero hden)
  have hs2_neg1 : 1 + (v * (u ^ 2 - 2 * u - 1)⁻¹) ^ 2 ≠ 0 := by
    have hid : 1 + (v * (u ^ 2 - 2 * u - 1)⁻¹) ^ 2 =
        (-(u + 1) * (u ^ 2 + 1)) * (u ^ 2 - 2 * u - 1)⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hden)
      have hinv : (u ^ 2 - 2 * u - 1)⁻¹ * (u ^ 2 - 2 * u - 1) = 1 := inv_mul_cancel₀ hden
      have hinv2 : ((u ^ 2 - 2 * u - 1)⁻¹) ^ 2 * (u ^ 2 - 2 * u - 1) ^ 2 = 1 := by
        calc _ = ((u ^ 2 - 2 * u - 1)⁻¹ * (u ^ 2 - 2 * u - 1)) ^ 2 := by ring
          _ = 1 := by rw [hinv, one_pow]
      linear_combination v ^ 2 * hinv2 + (u + 1) * (u ^ 2 + 1) * (u ^ 2 - 2 * u - 1) * hinv + hcurve
    rw [hid]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu_ne_neg1) hu2p1) (inv_ne_zero hden)
  set r0 : F := (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹
  have hr0_sq_ne1 : 1 - r0 ^ 2 ≠ 0 := by
    have hr0_simp : r0 = -(u ^ 2 + 2 * u - 1) * v⁻¹ := by
      simp only [r0, mul_inv, inv_inv]
      have hinv : (u ^ 2 - 2 * u - 1)⁻¹ * (u ^ 2 - 2 * u - 1) = 1 := inv_mul_cancel₀ hden
      linear_combination -(u ^ 2 + 2 * u - 1) * v⁻¹ * hinv
    have hid : 1 - r0 ^ 2 = ((u - 1) * (u ^ 2 + 1)) * (u * (u ^ 2 - 2 * u - 1))⁻¹ := by
      rw [hr0_simp]
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hv0) (mul_ne_zero hu0 hden))
      have hinv_v : (v⁻¹) ^ 2 * v ^ 2 = 1 := by
        calc _ = (v⁻¹ * v) ^ 2 := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hv0, one_pow]
      have hinv_ud : (u * (u ^ 2 - 2 * u - 1))⁻¹ * (u * (u ^ 2 - 2 * u - 1)) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero hu0 hden)
      linear_combination (u * (u ^ 2 - 2 * u - 1)) * hcurve -
        (u ^ 2 + 2 * u - 1) ^ 2 * (u * (u ^ 2 - 2 * u - 1)) * hinv_v -
        (u - 1) * (u ^ 2 + 1) * v ^ 2 * hinv_ud -
        ((u - 1) * (u ^ 2 + 1)) * hcurve
    rw [hid]
    exact mul_ne_zero (mul_ne_zero hu_ne1 hu2p1) (inv_ne_zero (mul_ne_zero hu0 hden))
  have hr0_1 : 1 + r0 ≠ 0 := fun h0 => hr0_sq_ne1 (by
    calc 1 - r0 ^ 2 = (1 + r0) * (1 - r0) := by ring
      _ = 0 := by rw [h0, zero_mul])
  have hr0_neg1 : 1 + -r0 ≠ 0 := fun h0 => hr0_sq_ne1 (by
    calc 1 - r0 ^ 2 = (1 + r0) * (1 + -r0) := by ring
      _ = 0 := by rw [h0, mul_zero])
  exact ⟨u, v, hcurve, hu0, hden, hnum, hv0, hs1_neg1, hs2_neg1, hr0_1, hr0_neg1⟩

/-- **Theorem 3 (Unconditional Infinite Families for ALL `q ≡ 3 mod 4`, `q ≥ 11`)**:
Over EVERY finite field `F` of odd characteristic `p` with `|F| ≡ 3 (mod 4)` and `|F| ≥ 11`,
for EVERY `r ≥ 1` and `t ≥ 0`:
- `Λ_{2 N₁ - 4, F}` has exact girth `2 N₁` for `N₁ = p^t (p^r + 4)`, AND
- `Λ_{2 N₂ - 4, F}` has exact girth `2 N₂` for `N₂ = p^t (4 p^r + 1)`! -/
theorem C4_circuits_all_q_mod4_eq3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) [CharP F p]
    (h4 : Fintype.card F % 4 = 3) (h11 : 11 ≤ Fintype.card F)
    {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := p ^ t * (p ^ r + 4)
    let N2 := p ^ t * (4 * p ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit F (2 * N2 - 4) N2) := by
  obtain ⟨u, v, hcurve, hu0, hden, hnum, hv0, hs1, hs2, hr01, hr0n⟩ :=
    C4_valid_point_exists_mod4_eq3 h4 h11
  exact C4_gives_dual_circuits hp hp2 u v hcurve hu0 hden hnum hv0 hs1 hs2 hr01 hr0n hr t

/-! ### Certified Witnesses Closing ALL Remaining Small `q ≡ 1 (mod 4)` (`q ∈ {13, 17, 25, 29}`) -/

instance instFactPrime13 : Fact (Nat.Prime 13) :=
  ⟨@of_decide_eq_true (Nat.Prime 13) (Nat.decidablePrime 13) rfl⟩
instance instFactPrime17 : Fact (Nat.Prime 17) :=
  ⟨@of_decide_eq_true (Nat.Prime 17) (Nat.decidablePrime 17) rfl⟩
instance instFactPrime29 : Fact (Nat.Prime 29) :=
  ⟨@of_decide_eq_true (Nat.Prime 29) (Nat.decidablePrime 29) rfl⟩

/-- Certified dual circuits over `𝔽₁₃` (`q = 13`), witness `(u, v) = (2, 1)` on `C̃₄(𝔽₁₃)`. -/
theorem C4_circuits_q13 {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 13 ^ t * (13 ^ r + 4)
    let N2 := 13 ^ t * (4 * 13 ^ r + 1)
    Nonempty (BacktracklessCircuit (ZMod 13) (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit (ZMod 13) (2 * N2 - 4) N2) := by
  have hi1 : ((2 : ZMod 13) ^ 2 - 2 * 2 - 1)⁻¹ = (12 : ZMod 13) :=
    inv_eq_of_mul_eq_one_right (by decide)
  have hi2 : ((1 : ZMod 13) * 12)⁻¹ = (12 : ZMod 13) :=
    inv_eq_of_mul_eq_one_right (by decide)
  exact C4_gives_dual_circuits (F := ZMod 13) (p := 13) (by decide) (by decide)
    (2 : ZMod 13) (1 : ZMod 13)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hi1]; decide) (by rw [hi1]; decide)
    (by rw [hi1, hi2]; decide) (by rw [hi1, hi2]; decide) hr t

/-- Certified dual circuits over `𝔽₁₇` (`q = 17`), witness `(u, v) = (3, 1)` on `C̃₄(𝔽₁₇)`. -/
theorem C4_circuits_q17 {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 17 ^ t * (17 ^ r + 4)
    let N2 := 17 ^ t * (4 * 17 ^ r + 1)
    Nonempty (BacktracklessCircuit (ZMod 17) (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit (ZMod 17) (2 * N2 - 4) N2) := by
  have hi1 : ((3 : ZMod 17) ^ 2 - 2 * 3 - 1)⁻¹ = (9 : ZMod 17) :=
    inv_eq_of_mul_eq_one_right (by decide)
  have hi2 : ((1 : ZMod 17) * 9)⁻¹ = (2 : ZMod 17) :=
    inv_eq_of_mul_eq_one_right (by decide)
  exact C4_gives_dual_circuits (F := ZMod 17) (p := 17) (by decide) (by decide)
    (3 : ZMod 17) (1 : ZMod 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hi1]; decide) (by rw [hi1]; decide)
    (by rw [hi1, hi2]; decide) (by rw [hi1, hi2]; decide) hr t

/-- Certified dual circuits over `𝔽₂₉` (`q = 29`), witness `(u, v) = (4, 9)` on `C̃₄(𝔽₂₉)`. -/
theorem C4_circuits_q29 {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 29 ^ t * (29 ^ r + 4)
    let N2 := 29 ^ t * (4 * 29 ^ r + 1)
    Nonempty (BacktracklessCircuit (ZMod 29) (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit (ZMod 29) (2 * N2 - 4) N2) := by
  have hi1 : ((4 : ZMod 29) ^ 2 - 2 * 4 - 1)⁻¹ = (25 : ZMod 29) :=
    inv_eq_of_mul_eq_one_right (by decide)
  have hi2 : ((9 : ZMod 29) * 25)⁻¹ = (4 : ZMod 29) :=
    inv_eq_of_mul_eq_one_right (by decide)
  exact C4_gives_dual_circuits (F := ZMod 29) (p := 29) (by decide) (by decide)
    (4 : ZMod 29) (9 : ZMod 29)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hi1]; decide) (by rw [hi1]; decide)
    (by rw [hi1, hi2]; decide) (by rw [hi1, hi2]; decide) hr t

/-- Helper: in any finite field `F` of cardinality `25` and characteristic `5`, `2` is a square! -/
lemma exists_sqrt_two_of_card_25 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 5] (h25 : Fintype.card F = 25) : ∃ α : F, α ^ 2 = 2 := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  have h2ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ 2 := (CharP.cast_eq_zero_iff F 5 2).mp (by simpa using h0)
    omega
  have hcard : Fintype.card Fˣ = 24 := by have := card_units_add_one F; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let u2 : Fˣ := Units.mk0 (2 : F) h2ne
  obtain ⟨k, hk⟩ := hg u2
  have hu2_pow4 : u2 ^ (4 : ℤ) = 1 := by
    apply Units.ext
    change (2 : F) ^ 4 = 1
    linear_combination 3 * h5
  have hg_pow : g ^ (4 * k) = 1 := by
    dsimp only at hk
    rw [mul_comm, zpow_mul, hk]; exact hu2_pow4
  have hord : orderOf g = 24 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hdvd : (24 : ℤ) ∣ 4 * k := by
    have hordZ : (orderOf g : ℤ) = 24 := by exact_mod_cast hord
    rw [← hordZ]; exact orderOf_dvd_iff_zpow_eq_one.mpr hg_pow
  obtain ⟨m, hm⟩ : (2 : ℤ) ∣ k := by
    rcases hdvd with ⟨q, hq⟩; exact ⟨3 * q, by omega⟩
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  have hsq : (g ^ m) ^ (2 : ℤ) = u2 := by rw [← zpow_mul, mul_comm, ← hm]; exact hk
  have := congrArg (fun x : Fˣ => (x : F)) hsq
  simpa [u2] using this

/-- Certified dual circuits over ANY finite field `F` of cardinality `25` (`𝔽₂₅`),
witness `(u, v) = (1 + 2α, 1 + α)` with `α² = 2`! -/
theorem C4_circuits_q25 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 5] (h25 : Fintype.card F = 25) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    let N1 := 5 ^ t * (5 ^ r + 4)
    let N2 := 5 ^ t * (4 * 5 ^ r + 1)
    Nonempty (BacktracklessCircuit F (2 * N1 - 4) N1) ∧
    Nonempty (BacktracklessCircuit F (2 * N2 - 4) N2) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  have hne_of_5 : ∀ c : ℕ, 0 < c → c < 5 → (c : F) ≠ 0 := by
    intro c hc0 hc5 h0
    have hdvd : 5 ∣ c := (CharP.cast_eq_zero_iff F 5 c).mp h0
    have := Nat.le_of_dvd hc0 hdvd; omega
  have h3ne : (3 : F) ≠ 0 := by simpa using hne_of_5 3 (by omega) (by omega)
  have h4ne : (4 : F) ≠ 0 := by simpa using hne_of_5 4 (by omega) (by omega)
  obtain ⟨α, hα⟩ := exists_sqrt_two_of_card_25 h25
  let u : F := 1 + 2 * α
  let v : F := 1 + α
  have hden_eq : u ^ 2 - 2 * u - 1 = 1 := by
    simp only [u]; linear_combination 4 * hα + h5
  have hnum_eq : u ^ 2 + 2 * u - 1 = 3 * α := by
    simp only [u]; linear_combination 4 * hα + (2 + α) * h5
  have hcurve : v ^ 2 = -u * (u ^ 4 - 6 * u ^ 2 + 1) := by
    have hfac : u ^ 4 - 6 * u ^ 2 + 1 = (u ^ 2 - 2 * u - 1) * (u ^ 2 + 2 * u - 1) := by ring
    rw [hfac, hden_eq, hnum_eq]
    simp only [u, v]; linear_combination 7 * hα + (3 + α) * h5
  have hu0 : u ≠ 0 := by
    intro h0; apply h3ne
    calc (3 : F) = (1 - 2 * α) * u + (4 * (α ^ 2 - 2) + 2 * (5 : F)) := by simp only [u]; ring
      _ = 0 := by rw [h0, hα, h5]; ring
  have hden : u ^ 2 - 2 * u - 1 ≠ 0 := by rw [hden_eq]; exact one_ne_zero
  have hnum : u ^ 2 + 2 * u - 1 ≠ 0 := by
    rw [hnum_eq]; intro h0; apply h3ne
    calc (3 : F) = (3 * α) * (3 * α) - 9 * (α ^ 2 - 2) - 3 * (5 : F) := by ring
      _ = 0 := by rw [h0, hα, h5]; ring
  have hv0 : v ≠ 0 := by
    intro h0; apply h4ne
    calc (4 : F) = (1 - α) * v + (α ^ 2 - 2) + (5 : F) := by simp only [v]; ring
      _ = 0 := by rw [h0, hα, h5]; ring
  have hs1_neg1 : 1 + -(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹ ≠ 0 := by
    rw [hden_eq, inv_one, mul_one, hnum_eq]
    intro h0; apply h3ne
    calc (3 : F) = (1 + 3 * α) * (1 + -(3 * α)) + 9 * (α ^ 2 - 2) + 4 * (5 : F) := by ring
      _ = 0 := by rw [h0, hα, h5]; ring
  have hs2_neg1 : 1 + (v * (u ^ 2 - 2 * u - 1)⁻¹) ^ 2 ≠ 0 := by
    rw [hden_eq, inv_one, mul_one]
    have hv2 : 1 + v ^ 2 = 4 + 2 * α := by simp only [v]; linear_combination hα
    rw [hv2]
    intro h0; apply h3ne
    calc (3 : F) = (4 - 2 * α) * (4 + 2 * α) + 4 * (α ^ 2 - 2) - (5 : F) := by ring
      _ = 0 := by rw [h0, hα, h5]; ring
  have hv_inv : v⁻¹ = 4 + α := by
    apply inv_eq_of_mul_eq_one_right
    simp only [v]; linear_combination hα + (1 + α) * h5
  have hr0_eq : (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹ = 4 + 3 * α := by
    rw [hden_eq, inv_one, mul_one, mul_one, hnum_eq, hv_inv]
    linear_combination -3 * hα + (-2 - 3 * α) * h5
  have hr0_1 : 1 + (-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹ ≠ 0 := by
    rw [hr0_eq]
    intro h0; apply h3ne
    calc (3 : F) = (1 + (4 + 3 * α)) * (3 * α) - 9 * (α ^ 2 - 2) - (3 + 3 * α) * (5 : F) := by ring
      _ = 0 := by rw [h0, hα, h5]; ring
  have hr0_neg1 : 1 + -((-(u ^ 2 + 2 * u - 1) * (u ^ 2 - 2 * u - 1)⁻¹) * (v * (u ^ 2 - 2 * u - 1)⁻¹)⁻¹) ≠ 0 := by
    rw [hr0_eq]
    intro h0; apply one_ne_zero (α := F)
    calc (1 : F) = (2 - 2 * α) * (1 + -(4 + 3 * α)) - 6 * (α ^ 2 - 2) - (5 : F) := by ring
      _ = 0 := by rw [h0, hα, h5]; ring
  exact C4_gives_dual_circuits (by decide) (by decide) u v hcurve hu0 hden hnum hv0
    hs1_neg1 hs2_neg1 hr0_1 hr0_neg1 hr t

end CurveC4
end DkqOddGirth
