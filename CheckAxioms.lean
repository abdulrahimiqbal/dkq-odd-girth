module

public import DkqOddGirth

/-!
# Axiom Audit for `DkqOddGirth`

Verifies that EVERY headline theorem across all seven modules depends ONLY on the
standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- Section 2: Model Λ_{k,F}, Edge-Transitivity, XCT Matrix Formula & 5-Line Lower Bound
#print axioms DkqOddGirth.exists_endo_to_origin
#print axioms DkqOddGirth.xct_walk_formula
#print axioms DkqOddGirth.girth_lower_bound
#print axioms DkqOddGirth.circuit_of_P_congr_one
#print axioms DkqOddGirth.circuit_of_P_congr_one_le

-- Section 3: Continuant Converse & Stieltjes–Hankel Equivalence
#print axioms DkqOddGirth.good_word_gives_circuit
#print axioms DkqOddGirth.continuant_converse_odd
#print axioms DkqOddGirth.continuant_converse_even
#print axioms DkqOddGirth.stieltjes_hankel_odd
#print axioms DkqOddGirth.stieltjes_hankel_even

-- Section 4: Theorem 1 (Breakthrough A1) — Exact Binomial Hankel, Catalan Taylor–Hensel, Char 0 & Finite Fields
#print axioms DkqOddGirth.binomial_hankel_det
#print axioms DkqOddGirth.binomial_hankel_det_ne_zero
#print axioms DkqOddGirth.catalan_poly_sq_mod
#print axioms DkqOddGirth.odd_taylor_hensel_dvd
#print axioms DkqOddGirth.even_taylor_hensel_dvd
#print axioms DkqOddGirth.theorem1_charZero
#print axioms DkqOddGirth.theorem1_finite_field

-- Section 5: Theorem 2 (Breakthrough A2 Algebraic Core) — Sylvester Jacobian, Hankel Specializations & Point-to-Circuit
#print axioms DkqOddGirth.sylvester_jacobian_odd_det
#print axioms DkqOddGirth.sylvester_jacobian_even_det
#print axioms DkqOddGirth.hankel_special_1
#print axioms DkqOddGirth.hankel_special_2
#print axioms DkqOddGirth.variety_point_gives_circuit_odd
#print axioms DkqOddGirth.variety_point_gives_circuit_even

-- Section 6: Theorem 3 (Breakthrough B) — Transfer Duality, Palindromic Annihilation & Curves E₃, C̃₄
#print axioms DkqOddGirth.frob_pow_odd_char
#print axioms DkqOddGirth.isGood_replicate_pow
#print axioms DkqOddGirth.U_tilde_conj_A
#print axioms DkqOddGirth.U_tilde_conj_block
#print axioms DkqOddGirth.T_absorption
#print axioms DkqOddGirth.U_tilde_conj_diag_lam
#print axioms DkqOddGirth.forward_transfer_duality_pr_plus_G
#print axioms DkqOddGirth.forward_transfer_duality_Gpr_plus_1
#print axioms DkqOddGirth.forward_transfer_duality_general
#print axioms DkqOddGirth.converse_transfer_duality_pole_free
#print axioms DkqOddGirth.palindromic_annihilation
#print axioms DkqOddGirth.completeness_G3
#print axioms DkqOddGirth.completeness_G4
#print axioms DkqOddGirth.E3_smooth_ge_five
#print axioms DkqOddGirth.E3_gives_dual_circuits
#print axioms DkqOddGirth.C4_smooth_all_odd
#print axioms DkqOddGirth.Eplus_smooth_all_odd
#print axioms DkqOddGirth.C4_to_Eplus_morphism
#print axioms DkqOddGirth.Eminus_iso_Eplus
#print axioms DkqOddGirth.C4_bai_discriminant_match
#print axioms DkqOddGirth.C4_valid_point_exists_mod4_eq3
#print axioms DkqOddGirth.C4_circuits_all_q_mod4_eq3
#print axioms DkqOddGirth.C4_circuits_q13
#print axioms DkqOddGirth.C4_circuits_q17
#print axioms DkqOddGirth.C4_circuits_q25
#print axioms DkqOddGirth.C4_circuits_q29
