# PrimeLeaf2Lean

Self-contained, zero-`sorry`, zero-warning Lean 4 (`v4.36.0`, core `Init`/`Std` only — no Mathlib) formalization of the finite combinatorial, algebraic, and differential-ring steps supporting **Paper 2** (*Catalan Criticality in the Prime-Leaf Tree Gas: Entanglement Scaling, Quantum Bush Collapse, and Complex Airy Universality*).

> **Scope note:** `PrimeLeaf2Lean` checks finite algebraic, combinatorial, and differential-ring identities over abstract `EntropyField` and `DiffRing` structures. Analytic limits, real-number `Real.log` instantiation, divisor/Schmidt identification, spectral inequalities, and computer-assisted Arb/Schur certificates are established separately in the manuscript and verification scripts.

## Modules

- [`PrimeLeaf2Lean/Basic.lean`](PrimeLeaf2Lean/Basic.lean) (67 public theorems):
  - Planar binary trees (`PTree`), multiplicative shadow `val`, `leaves`, `internals`, Euler relation (`internals_add_one`), external path length `ipl` (`ipl_eq_leafDepthSum_zero`), global mirror involution `mirror` (`mirror_involutive`, `mirror_ipl`, `mirror_leafWord`).
  - Factorials, binomial coefficients `choose` (`succ_mul_choose_eq`, `choose_succ_right_eq`, `choose_mul_factorial_mul_factorial`, `choose_symm`, `sum_choose_eq_pow`, `vandermonde_choose`).
  - Catalan recurrence `catalan` proved equal to the closed-form binomial difference (`catalan_eq_choose_sub`, `catalan_mul_succ`, `catalan_eq_choose_div`, `catalan_ratio_recurrence`, `catalan_pos`).
- [`PrimeLeaf2Lean/Entanglement.lean`](PrimeLeaf2Lean/Entanglement.lean) (85 public theorems — finite algebraic & telescoping ingredients for Section 2):
  - Abstract `EntropyField` (a commutative ring equipped with a positivity predicate `Pos`, multiplicative inverses on `Pos` elements, and multiplicative-to-additive logarithm laws — not a field in the usual sense).
  - **Hypergeometric Root-Cut Ratios**: denominator-free integer identities (`hypergeom_multinomial_identity`, `hypergeom_rootCut_factorization_nat`), `EntropyField` and logarithmic factorizations for defined multiset degrees (`hypergeom_rootCut_factorization`, `hypergeom_rootCut_log_factorization`), and multi-pile Vandermonde sums (`multiset_hypergeom_normalization`).
  - **Abstract Grouped Shannon Chain Rule**: `entanglement_chain_rule` for grouped positive lists with normalized inner fibers, singleton inner-list invariance (`bosonic_entanglement_specialization`), and constructed Catalan groups with uniform inner lists (`squarefree_entanglement_specialization`, `catProb_sum_eq_one`).
  - **Finite-$M$ Catalan Telescoping (Lemma 2.3)**: integer identities (`catalan_telescoping_nat`, `catalan_a_step_nat`, `catalan_a_sum_nat`), `EntropyField` identities `q_j = a_j - a_{j+1}` (`catalan_q_eq_a_sub_a`), `∑_{j=1}^M a_j = 2 M a_{M+1}` (`catalan_a_sum_eq_two_mul`), `∑_{j=1}^M j q_j = M a_{M+1}` (`catalan_jq_sum_eq`), general summation by parts (`catalan_stirling_telescoping`, `catalan_stirling_telescoping_interior`), algebraic linear-drift extraction (`catalan_stirling_drift_decomposition`), and the exact finite-$M$ log-factorial specialization `∑_{j=1}^M q_j (log(j!) - 2 j log j + 2 j) = a_{M+1} (2 M - log(M!))` (`catalan_log_factorial_telescoping`).
- [`PrimeLeaf2Lean/FiberDynamics.lean`](PrimeLeaf2Lean/FiberDynamics.lean) (57 public theorems — finite tree/orbit/NNI ingredients for Section 3):
  - **External Path Length & Chirality Kernel**: structural induction proving pathwise child-swap invariance (`ipl_swap_invariant`, `ipl_swapStep_invariant`, `ipl_swapEquiv_invariant`) and exact integer kernel membership `L_σ(IPL) = 0` (`ipl_in_ker_chiralityLaplacian`).
  - **Signed Pachner Rotation Jump**: `ipl_rot_delta` and context-independent `ipl_rotStepWith_delta` proving a rotation shifts `ipl` by `c.leaves - a.leaves`.
  - **Mirror-Odd Orthogonality**: duplicate-free orbit enumeration (`embeddings_nodup`), orbit size identity `|Emb(b)| · 2^{symNodes(b)} = 2^{k-1}` (`feynman_symmetry_factor_identity`), and zero integer/field pairing of mirror-odd functions against bush-constant functions (`odd_mirror_orthog_bush`, `odd_mirror_orthog_bush_inner`, `odd_mirror_orthog_bush_field`).
  - **Cleared Bush-Quotient NNI Orbit Identities**: 4-orientation canonical-tree 2:2 pairing (`nni_four_orientation_identity`), orbit-stabilizer group average (`orbit_stabilizer_sum_identity`), orientation-averaged rotation-to-NNI sum (`allOrientations_rotNeighbors_eq_nni`), and cleared orbit identities `2 ∑_{Emb(b)} L_α φ = |Emb(b)| L_NNI φ` (`bush_nni_orbit_identity`, `bush_nni_feynman_weighted`).
- [`PrimeLeaf2Lean/AiryLaguerre.lean`](PrimeLeaf2Lean/AiryLaguerre.lean) (45 public theorems — differential-ring identities for Section 5):
  - Abstract commutative `DiffRing` (matching Paper 1's `Bridge3_Loops.lean`).
  - **Laguerre Turning-Point ODE ↔ Loop DSE**: polynomial residual equivalences under explicit scaling and unit hypotheses (`laguerre_logderiv_ode`, `laguerre_logderiv_ode_P`, `laguerre_logderiv_ode_iff`).
  - **Scaled Turning-Point ODE & Deformed Riccati**: `(1 + 4 η² t) V'' = t V ↔ 4 X Y'' = (X - 4 N) Y` (`scaled_turning_point_ode_residual`, `scaled_turning_point_ode`) and cleared residual `4 X η (Z' + Z² - Z + P) = (1 + 4 η² t)(U² - U') - t` (`scaled_loop_riccati_exact`).
  - **Linearized Loop–Redshift & Second-Order Taylor Identities**: cleared Airy identity `V(U² - U' - X) = V'' - X V` (`airy_ode_riccati_equivalence`), linearized redshift substitution (`redshift_boundary_layer_residual`), equivalence of linearized redshift and frozen-`P²` loop residuals with `U² - U' = X` under `16 N q z = 1` (`airy_riccati_unification`), first-order Taylor-square residual (`redshift_first_subleading_residual`), and the complete second-order Taylor shift residual `4(F - P_lin - (F + z F' + h₂)²) = -4 η²(U² - U' - X) + η³(2 U'' - 8 U U') - 4 η⁴ U U'' - 4 δ²` (`redshift_second_order_subleading_residual`).

## Verification & Audit

Requires Lean 4 (`v4.36.0`, specified in [`lean-toolchain`](lean-toolchain)):

```sh
cd lean
lake build
grep -rnE "\b(sorry|axiom|admit)\b" PrimeLeaf2Lean/ PrimeLeaf2Lean.lean
```

The complete theorem-by-theorem inventory and verbatim `#print axioms` audit of all 254 public theorems (with 9 additional private helper lemmas checked by `lake build`, 0 errors, 0 warnings, standard Lean axioms only) is recorded in [`LEDGER.md`](LEDGER.md).
