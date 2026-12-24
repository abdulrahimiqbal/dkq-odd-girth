module

public import Mathlib
public import DkqOddGirth

/-!
# Solution Module for `DkqOddGirth`

Imports the sorry-free proof development in `DkqOddGirth` covering all declarations in
`Challenge.lean` and `comparator.json`:

- `DkqOddGirth.Basic`: Algebraic bipartite graph model `Λ_{k, F}`, explicit edge-transitivity,
  matrix-recurrence walk formula, and the universal lower bound `girth_lower_bound` (Theorem 1.2(a)).
- `DkqOddGirth.Continuant` & `DkqOddGirth.HankelCatalan`: Transfer matrices, good-word circuit
  construction, odd/even Continuant Converse, Stieltjes–Hankel equivalence, exact binomial Hankel
  determinant product formula (`binomial_hankel_det`), and pure-integer Catalan congruence.
- `DkqOddGirth.TaylorHensel`: Pure-integer Catalan Taylor–Hensel continuant families, proving
  `theorem1_charZero` (Theorem 1.2(b)) and `theorem1_finite_field` (Theorem 1.2(c)).
- `DkqOddGirth.SylvesterCore`: Selected algebraic and combinatorial components supporting
  Theorem 1.4 — Sylvester Jacobian determinants (`sylvester_jacobian_odd_det`,
  `sylvester_jacobian_even_det`), characteristic-free Hankel specializations for the auxiliary
  series `(1 + a w^k)^{-1}` (`hankel_special_1`, `hankel_special_2`), and the conditional
  point-to-circuit bridge (`variety_point_gives_circuit_odd`, `variety_point_gives_circuit_even`).
  Descent of a geometrically irreducible component to `𝔽_p` (Proposition 5.2), generic Hankel
  nonvanishing in the constrained monic polynomial family (Corollary 5.4), and the Lang–Weil
  point-counting bound for small odd primes `3 ≤ p < g_k / 2` (plus characteristic 2) live in
  the companion preprint (`doi:10.5281/zenodo.25576879`) outside `Challenge.lean`.
- `DkqOddGirth.TransferDuality` & `DkqOddGirth.CurvesAndFamilies`: Forward and pole-free converse
  Diagonal-Flip Transfer Duality, Palindromic Annihilation and `G ∈ {3, 4}` Completeness, affine
  common-root exclusion for the defining polynomials of `E₃`, `C̃₄`, and `E₊`, the affine
  coordinate identity on `u ≠ 0` from `C̃₄` to `E₊`, the integer cubic discriminant identity
  matching Bai's degree-8 factor, unconditional elementary zero-Hasse existence & dual circuits
  for all `q ≡ 3 (mod 4), q ≥ 11`, and certified dual circuits for `q ∈ {13, 17, 25, 29}`. The
  birational inverse map/identities, smooth projective curve models and genus identifications,
  projective degree-2 bi-elliptic quotient and Jacobian isogeny, mod-8 excluded-point counts, and
  Hasse–Weil point-count bounds for `E₃` (`q ∉ {3, 5, 7, 11}`) and `E₊` (`q ≡ 1 (mod 4), q ≥ 37`)
  live in the companion preprint outside `Challenge.lean`.
-/
