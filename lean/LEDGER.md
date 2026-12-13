# PrimeLeaf2Lean Theorem Ledger & Verbatim Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (core `Init`/`Std` only, zero external dependencies)
- **Build status:** `lake build` exits `0` with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom `axiom`.
- **Declaration inventory:** **254** public theorems (`Basic`: 67, `Entanglement`: 85, `FiberDynamics`: 57, `AiryLaguerre`: 45) plus **9 private helper** lemmas (`Basic`: 6, `FiberDynamics`: 3).
- **Scope:** Finite combinatorial, algebraic (`EntropyField` ring with `Pos` inverses & log laws), and differential-ring (`DiffRing`) identities supporting Sections 2, 3, and 5 of Paper 2. Analytic limits, `Real.log` instantiation, divisor/Schmidt identifications, spectral inequalities, and computer-assisted Arb/Schur certificates are proved on paper and verified by separate scripts.

## Complete Public Theorem Inventory & `#print axioms` Output

| # | Module | Line | Declaration | Axioms |
| ---: | :--- | ---: | :--- | :--- |
| 1 | `Basic.lean` | 44 | `PrimeLeaf2.wordProd_append` | `[propext]` |
| 2 | `Basic.lean` | 50 | `PrimeLeaf2.PTree.leaves_pos` | `[propext, Quot.sound]` |
| 3 | `Basic.lean` | 58 | `PrimeLeaf2.PTree.internals_add_one` | `[propext, Quot.sound]` |
| 4 | `Basic.lean` | 65 | `PrimeLeaf2.PTree.val_eq_wordProd` | `[propext]` |
| 5 | `Basic.lean` | 70 | `PrimeLeaf2.PTree.leafWord_length` | `[propext]` |
| 6 | `Basic.lean` | 75 | `PrimeLeaf2.PTree.leafWord_ne_nil` | `[propext, Quot.sound]` |
| 7 | `Basic.lean` | 96 | `PrimeLeaf2.PTree.leafDepthSum_shift` | `[propext, Quot.sound]` |
| 8 | `Basic.lean` | 105 | `PrimeLeaf2.PTree.ipl_eq_leafDepthSum_zero` | `[propext, Quot.sound]` |
| 9 | `Basic.lean` | 117 | `PrimeLeaf2.PTree.mirror_involutive` | `[propext]` |
| 10 | `Basic.lean` | 122 | `PrimeLeaf2.PTree.mirror_leaves` | `[propext]` |
| 11 | `Basic.lean` | 128 | `PrimeLeaf2.PTree.mirror_internals` | `[propext, Quot.sound]` |
| 12 | `Basic.lean` | 135 | `PrimeLeaf2.PTree.mirror_val` | `[propext]` |
| 13 | `Basic.lean` | 141 | `PrimeLeaf2.PTree.mirror_ipl` | `[propext, Quot.sound]` |
| 14 | `Basic.lean` | 148 | `PrimeLeaf2.PTree.mirror_leafWord` | `[propext]` |
| 15 | `Basic.lean` | 176 | `PrimeLeaf2.listSum_append` | `[propext]` |
| 16 | `Basic.lean` | 182 | `PrimeLeaf2.listProd_append` | `[propext]` |
| 17 | `Basic.lean` | 188 | `PrimeLeaf2.intListSum_append` | `[propext]` |
| 18 | `Basic.lean` | 194 | `PrimeLeaf2.listSum_map_congr` | `[propext]` |
| 19 | `Basic.lean` | 203 | `PrimeLeaf2.intListSum_map_congr` | `[propext]` |
| 20 | `Basic.lean` | 212 | `PrimeLeaf2.listSum_mul_left` | `[propext]` |
| 21 | `Basic.lean` | 218 | `PrimeLeaf2.intListSum_mul_left` | `[propext]` |
| 22 | `Basic.lean` | 224 | `PrimeLeaf2.intListSum_neg` | `[propext, Quot.sound]` |
| 23 | `Basic.lean` | 232 | `PrimeLeaf2.intListSum_perm` | `[propext, Quot.sound]` |
| 24 | `Basic.lean` | 242 | `PrimeLeaf2.intListSum_map_const` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `Basic.lean` | 250 | `PrimeLeaf2.intListSum_flatMap` | `[propext]` |
| 26 | `Basic.lean` | 257 | `PrimeLeaf2.length_flatMap_eq_listSum` | `[propext]` |
| 27 | `Basic.lean` | 263 | `PrimeLeaf2.length_flatMap_const` | `[propext]` |
| 28 | `Basic.lean` | 272 | `PrimeLeaf2.intSumRange_congr` | `[propext, Quot.sound]` |
| 29 | `Basic.lean` | 281 | `PrimeLeaf2.intSumRange_add` | `[propext, Quot.sound]` |
| 30 | `Basic.lean` | 289 | `PrimeLeaf2.intSumRange_sub` | `[propext, Quot.sound]` |
| 31 | `Basic.lean` | 297 | `PrimeLeaf2.intSumRange_mul_left` | `[propext]` |
| 32 | `Basic.lean` | 304 | `PrimeLeaf2.intSumRange_shift` | `[propext, Quot.sound]` |
| 33 | `Basic.lean` | 313 | `PrimeLeaf2.intSumRange_rev` | `[propext, Quot.sound]` |
| 34 | `Basic.lean` | 328 | `PrimeLeaf2.natCast_listSum_finRange` | `[propext, Quot.sound]` |
| 35 | `Basic.lean` | 348 | `PrimeLeaf2.factorial_zero` | `[]` |
| 36 | `Basic.lean` | 349 | `PrimeLeaf2.factorial_succ` | `[]` |
| 37 | `Basic.lean` | 351 | `PrimeLeaf2.factorial_pos` | `[]` |
| 38 | `Basic.lean` | 364 | `PrimeLeaf2.choose_zero_right` | `[]` |
| 39 | `Basic.lean` | 367 | `PrimeLeaf2.choose_zero_succ` | `[]` |
| 40 | `Basic.lean` | 369 | `PrimeLeaf2.choose_succ_succ` | `[]` |
| 41 | `Basic.lean` | 372 | `PrimeLeaf2.choose_eq_zero_of_lt` | `[propext, Quot.sound]` |
| 42 | `Basic.lean` | 384 | `PrimeLeaf2.choose_self` | `[propext, Quot.sound]` |
| 43 | `Basic.lean` | 390 | `PrimeLeaf2.choose_one_right` | `[propext, Quot.sound]` |
| 44 | `Basic.lean` | 397 | `PrimeLeaf2.choose_pos` | `[propext, Quot.sound]` |
| 45 | `Basic.lean` | 411 | `PrimeLeaf2.succ_mul_choose_eq` | `[propext, Classical.choice, Quot.sound]` |
| 46 | `Basic.lean` | 436 | `PrimeLeaf2.choose_succ_right_eq` | `[propext, Classical.choice, Quot.sound]` |
| 47 | `Basic.lean` | 466 | `PrimeLeaf2.choose_mul_factorial_mul_factorial` | `[propext, Classical.choice, Quot.sound]` |
| 48 | `Basic.lean` | 488 | `PrimeLeaf2.choose_symm` | `[propext, Classical.choice, Quot.sound]` |
| 49 | `Basic.lean` | 503 | `PrimeLeaf2.choose_two_mul_succ` | `[propext, Classical.choice, Quot.sound]` |
| 50 | `Basic.lean` | 510 | `PrimeLeaf2.choose_two_mul_ge` | `[propext, Classical.choice, Quot.sound]` |
| 51 | `Basic.lean` | 522 | `PrimeLeaf2.choose_two_mul_step` | `[propext, Classical.choice, Quot.sound]` |
| 52 | `Basic.lean` | 547 | `PrimeLeaf2.listSum_finRange_succ_last` | `[propext, Quot.sound]` |
| 53 | `Basic.lean` | 556 | `PrimeLeaf2.listSum_finRange_succ_first` | `[propext, Quot.sound]` |
| 54 | `Basic.lean` | 563 | `PrimeLeaf2.sum_choose_eq_pow` | `[propext, Quot.sound]` |
| 55 | `Basic.lean` | 599 | `PrimeLeaf2.vandermonde_choose` | `[propext, Quot.sound]` |
| 56 | `Basic.lean` | 674 | `PrimeLeaf2.catalan_zero` | `[propext, Quot.sound]` |
| 57 | `Basic.lean` | 675 | `PrimeLeaf2.catalan_succ` | `[propext, Quot.sound]` |
| 58 | `Basic.lean` | 680 | `PrimeLeaf2.catalan_one` | `[propext, Quot.sound]` |
| 59 | `Basic.lean` | 682 | `PrimeLeaf2.catalan_two` | `[propext, Quot.sound]` |
| 60 | `Basic.lean` | 684 | `PrimeLeaf2.catalan_three` | `[propext, Quot.sound]` |
| 61 | `Basic.lean` | 686 | `PrimeLeaf2.catalan_four` | `[propext, Quot.sound]` |
| 62 | `Basic.lean` | 690 | `PrimeLeaf2.catalan_five` | `[propext, Quot.sound]` |
| 63 | `Basic.lean` | 866 | `PrimeLeaf2.catalan_eq_choose_sub` | `[propext, Classical.choice, Quot.sound]` |
| 64 | `Basic.lean` | 882 | `PrimeLeaf2.catalan_mul_succ` | `[propext, Classical.choice, Quot.sound]` |
| 65 | `Basic.lean` | 887 | `PrimeLeaf2.catalan_eq_choose_div` | `[propext, Classical.choice, Quot.sound]` |
| 66 | `Basic.lean` | 891 | `PrimeLeaf2.catalan_ratio_recurrence` | `[propext, Classical.choice, Quot.sound]` |
| 67 | `Basic.lean` | 897 | `PrimeLeaf2.catalan_pos` | `[propext, Classical.choice, Quot.sound]` |
| 68 | `Entanglement.lean` | 59 | `PrimeLeaf2.EntropyField.zero_add` | `[]` |
| 69 | `Entanglement.lean` | 62 | `PrimeLeaf2.EntropyField.neg_add_cancel` | `[]` |
| 70 | `Entanglement.lean` | 65 | `PrimeLeaf2.EntropyField.mul_one` | `[]` |
| 71 | `Entanglement.lean` | 68 | `PrimeLeaf2.EntropyField.mul_zero` | `[]` |
| 72 | `Entanglement.lean` | 71 | `PrimeLeaf2.EntropyField.add_mul` | `[]` |
| 73 | `Entanglement.lean` | 75 | `PrimeLeaf2.EntropyField.eq_neg_of_add_eq_zero` | `[]` |
| 74 | `Entanglement.lean` | 83 | `PrimeLeaf2.EntropyField.neg_zero` | `[]` |
| 75 | `Entanglement.lean` | 86 | `PrimeLeaf2.EntropyField.neg_neg` | `[]` |
| 76 | `Entanglement.lean` | 89 | `PrimeLeaf2.EntropyField.neg_add` | `[]` |
| 77 | `Entanglement.lean` | 99 | `PrimeLeaf2.EntropyField.mul_neg` | `[]` |
| 78 | `Entanglement.lean` | 104 | `PrimeLeaf2.EntropyField.neg_mul` | `[]` |
| 79 | `Entanglement.lean` | 108 | `PrimeLeaf2.EntropyField.mul_sub` | `[]` |
| 80 | `Entanglement.lean` | 112 | `PrimeLeaf2.EntropyField.sub_mul` | `[]` |
| 81 | `Entanglement.lean` | 116 | `PrimeLeaf2.EntropyField.sub_self` | `[]` |
| 82 | `Entanglement.lean` | 119 | `PrimeLeaf2.EntropyField.sub_zero` | `[]` |
| 83 | `Entanglement.lean` | 122 | `PrimeLeaf2.EntropyField.add_sub_cancel` | `[]` |
| 84 | `Entanglement.lean` | 125 | `PrimeLeaf2.EntropyField.sub_add_cancel` | `[]` |
| 85 | `Entanglement.lean` | 128 | `PrimeLeaf2.EntropyField.ofNat_zero` | `[]` |
| 86 | `Entanglement.lean` | 130 | `PrimeLeaf2.EntropyField.ofNat_one` | `[propext]` |
| 87 | `Entanglement.lean` | 133 | `PrimeLeaf2.EntropyField.ofNat_add` | `[propext]` |
| 88 | `Entanglement.lean` | 140 | `PrimeLeaf2.EntropyField.ofNat_mul` | `[propext]` |
| 89 | `Entanglement.lean` | 147 | `PrimeLeaf2.EntropyField.pos_ofNat` | `[propext, Classical.choice, Quot.sound]` |
| 90 | `Entanglement.lean` | 159 | `PrimeLeaf2.EntropyField.inv_mul_cancel` | `[]` |
| 91 | `Entanglement.lean` | 163 | `PrimeLeaf2.EntropyField.pos_div` | `[]` |
| 92 | `Entanglement.lean` | 167 | `PrimeLeaf2.EntropyField.mul_left_cancel_of_pos` | `[]` |
| 93 | `Entanglement.lean` | 177 | `PrimeLeaf2.EntropyField.mul_right_cancel_of_pos` | `[]` |
| 94 | `Entanglement.lean` | 182 | `PrimeLeaf2.EntropyField.div_mul_cancel` | `[]` |
| 95 | `Entanglement.lean` | 187 | `PrimeLeaf2.EntropyField.inv_mul` | `[]` |
| 96 | `Entanglement.lean` | 198 | `PrimeLeaf2.EntropyField.div_mul_div` | `[]` |
| 97 | `Entanglement.lean` | 204 | `PrimeLeaf2.EntropyField.div_eq_div_of_mul_eq` | `[]` |
| 98 | `Entanglement.lean` | 216 | `PrimeLeaf2.EntropyField.div_add_div_same` | `[]` |
| 99 | `Entanglement.lean` | 221 | `PrimeLeaf2.EntropyField.div_sub_div_same` | `[]` |
| 100 | `Entanglement.lean` | 226 | `PrimeLeaf2.EntropyField.div_self` | `[]` |
| 101 | `Entanglement.lean` | 229 | `PrimeLeaf2.EntropyField.log_one` | `[]` |
| 102 | `Entanglement.lean` | 238 | `PrimeLeaf2.EntropyField.log_inv` | `[]` |
| 103 | `Entanglement.lean` | 243 | `PrimeLeaf2.EntropyField.log_div` | `[]` |
| 104 | `Entanglement.lean` | 260 | `PrimeLeaf2.efSum_append` | `[propext]` |
| 105 | `Entanglement.lean` | 266 | `PrimeLeaf2.efSum_neg` | `[propext]` |
| 106 | `Entanglement.lean` | 272 | `PrimeLeaf2.efSum_mul_left` | `[propext]` |
| 107 | `Entanglement.lean` | 278 | `PrimeLeaf2.efSum_mul_right` | `[propext]` |
| 108 | `Entanglement.lean` | 284 | `PrimeLeaf2.efSum_map_congr` | `[propext]` |
| 109 | `Entanglement.lean` | 293 | `PrimeLeaf2.efSum_map_add` | `[propext]` |
| 110 | `Entanglement.lean` | 304 | `PrimeLeaf2.efSum_flatMap` | `[propext]` |
| 111 | `Entanglement.lean` | 311 | `PrimeLeaf2.efSum_replicate` | `[propext]` |
| 112 | `Entanglement.lean` | 318 | `PrimeLeaf2.efSum_ofNat_map` | `[propext]` |
| 113 | `Entanglement.lean` | 325 | `PrimeLeaf2.efSumRange_congr` | `[propext, Quot.sound]` |
| 114 | `Entanglement.lean` | 334 | `PrimeLeaf2.efSumRange_add` | `[propext]` |
| 115 | `Entanglement.lean` | 345 | `PrimeLeaf2.efSumRange_mul_right` | `[propext]` |
| 116 | `Entanglement.lean` | 351 | `PrimeLeaf2.efSumRange_eq_efSum_finRange` | `[propext, Quot.sound]` |
| 117 | `Entanglement.lean` | 376 | `PrimeLeaf2.factProd_pos` | `[]` |
| 118 | `Entanglement.lean` | 383 | `PrimeLeaf2.factProd_dvd_factorial_sum` | `[propext, Classical.choice, Quot.sound]` |
| 119 | `Entanglement.lean` | 402 | `PrimeLeaf2.multinomial_mul_factProd` | `[propext, Classical.choice, Quot.sound]` |
| 120 | `Entanglement.lean` | 407 | `PrimeLeaf2.multinomial_pos` | `[propext, Classical.choice, Quot.sound]` |
| 121 | `Entanglement.lean` | 414 | `PrimeLeaf2.multinomial_singleton` | `[propext, Classical.choice, Quot.sound]` |
| 122 | `Entanglement.lean` | 421 | `PrimeLeaf2.multinomial_ones` | `[propext, Quot.sound]` |
| 123 | `Entanglement.lean` | 439 | `PrimeLeaf2.treeDeg_pos` | `[propext, Classical.choice, Quot.sound]` |
| 124 | `Entanglement.lean` | 455 | `PrimeLeaf2.chooseProd_pos` | `[propext, Quot.sound]` |
| 125 | `Entanglement.lean` | 463 | `PrimeLeaf2.sum_profB_add_profRem` | `[propext, Quot.sound]` |
| 126 | `Entanglement.lean` | 473 | `PrimeLeaf2.chooseProd_mul_factProd` | `[propext, Classical.choice, Quot.sound]` |
| 127 | `Entanglement.lean` | 494 | `PrimeLeaf2.hypergeom_multinomial_identity` | `[propext, Classical.choice, Quot.sound]` |
| 128 | `Entanglement.lean` | 529 | `PrimeLeaf2.hypergeom_rootCut_factorization_nat` | `[propext, Classical.choice, Quot.sound]` |
| 129 | `Entanglement.lean` | 560 | `PrimeLeaf2.hypergeom_rootCut_factorization` | `[propext, Classical.choice, Quot.sound]` |
| 130 | `Entanglement.lean` | 583 | `PrimeLeaf2.hypergeom_rootCut_log_factorization` | `[propext, Classical.choice, Quot.sound]` |
| 131 | `Entanglement.lean` | 613 | `PrimeLeaf2.subProfiles_valid` | `[propext, Quot.sound]` |
| 132 | `Entanglement.lean` | 648 | `PrimeLeaf2.multiset_hypergeom_normalization` | `[propext, Quot.sound]` |
| 133 | `Entanglement.lean` | 694 | `PrimeLeaf2.entanglement_chain_rule` | `[propext]` |
| 134 | `Entanglement.lean` | 738 | `PrimeLeaf2.uniform_shannon_entropy` | `[propext, Classical.choice, Quot.sound]` |
| 135 | `Entanglement.lean` | 747 | `PrimeLeaf2.bosonic_entanglement_specialization` | `[propext, Quot.sound]` |
| 136 | `Entanglement.lean` | 789 | `PrimeLeaf2.catProb_pos` | `[propext, Classical.choice, Quot.sound]` |
| 137 | `Entanglement.lean` | 795 | `PrimeLeaf2.catProb_sum_eq_one` | `[propext, Classical.choice, Quot.sound]` |
| 138 | `Entanglement.lean` | 822 | `PrimeLeaf2.squarefree_entanglement_specialization` | `[propext, Classical.choice, Quot.sound]` |
| 139 | `Entanglement.lean` | 869 | `PrimeLeaf2.catalan_telescoping_nat` | `[propext, Classical.choice, Quot.sound]` |
| 140 | `Entanglement.lean` | 878 | `PrimeLeaf2.catalan_a_step_nat` | `[propext, Classical.choice, Quot.sound]` |
| 141 | `Entanglement.lean` | 888 | `PrimeLeaf2.catalan_a_sum_nat` | `[propext, Classical.choice, Quot.sound]` |
| 142 | `Entanglement.lean` | 920 | `PrimeLeaf2.pow4_pos` | `[propext, Quot.sound]` |
| 143 | `Entanglement.lean` | 925 | `PrimeLeaf2.catA_eq_two_mul_catQ` | `[propext, Quot.sound]` |
| 144 | `Entanglement.lean` | 930 | `PrimeLeaf2.catA_one` | `[propext, Classical.choice, Quot.sound]` |
| 145 | `Entanglement.lean` | 944 | `PrimeLeaf2.catalan_q_eq_a_sub_a` | `[propext, Classical.choice, Quot.sound]` |
| 146 | `Entanglement.lean` | 977 | `PrimeLeaf2.catalan_q_sum_telescope` | `[propext, Classical.choice, Quot.sound]` |
| 147 | `Entanglement.lean` | 994 | `PrimeLeaf2.catalan_a_sum_eq_two_mul` | `[propext, Classical.choice, Quot.sound]` |
| 148 | `Entanglement.lean` | 1025 | `PrimeLeaf2.catalan_jq_sum_eq` | `[propext, Classical.choice, Quot.sound]` |
| 149 | `Entanglement.lean` | 1043 | `PrimeLeaf2.catalan_stirling_telescoping` | `[propext, Classical.choice, Quot.sound]` |
| 150 | `Entanglement.lean` | 1082 | `PrimeLeaf2.catalan_stirling_telescoping_interior` | `[propext, Classical.choice, Quot.sound]` |
| 151 | `Entanglement.lean` | 1113 | `PrimeLeaf2.catalan_stirling_drift_decomposition` | `[propext, Classical.choice, Quot.sound]` |
| 152 | `Entanglement.lean` | 1135 | `PrimeLeaf2.catalan_log_factorial_telescoping` | `[propext, Classical.choice, Quot.sound]` |
| 153 | `FiberDynamics.lean` | 25 | `PrimeLeaf2.SwapStep.symm` | `[]` |
| 154 | `FiberDynamics.lean` | 31 | `PrimeLeaf2.swapStep_preserves_leaves` | `[propext]` |
| 155 | `FiberDynamics.lean` | 38 | `PrimeLeaf2.swapStep_preserves_internals` | `[propext, Quot.sound]` |
| 156 | `FiberDynamics.lean` | 50 | `PrimeLeaf2.SwapEquiv.single` | `[]` |
| 157 | `FiberDynamics.lean` | 53 | `PrimeLeaf2.SwapEquiv.trans` | `[]` |
| 158 | `FiberDynamics.lean` | 59 | `PrimeLeaf2.SwapEquiv.symm` | `[]` |
| 159 | `FiberDynamics.lean` | 64 | `PrimeLeaf2.SwapEquiv.left` | `[]` |
| 160 | `FiberDynamics.lean` | 70 | `PrimeLeaf2.SwapEquiv.right` | `[]` |
| 161 | `FiberDynamics.lean` | 76 | `PrimeLeaf2.swapEquiv_preserves_internals` | `[propext, Quot.sound]` |
| 162 | `FiberDynamics.lean` | 96 | `PrimeLeaf2.PTree.intPaths_length` | `[propext, Quot.sound]` |
| 163 | `FiberDynamics.lean` | 103 | `PrimeLeaf2.PTree.swapAt_involutive` | `[propext]` |
| 164 | `FiberDynamics.lean` | 114 | `PrimeLeaf2.PTree.swapAt_leaves` | `[propext]` |
| 165 | `FiberDynamics.lean` | 127 | `PrimeLeaf2.PTree.swapAt_swapEquiv` | `[]` |
| 166 | `FiberDynamics.lean` | 144 | `PrimeLeaf2.ipl_swapStep_invariant` | `[propext, Quot.sound]` |
| 167 | `FiberDynamics.lean` | 157 | `PrimeLeaf2.ipl_swapEquiv_invariant` | `[propext, Quot.sound]` |
| 168 | `FiberDynamics.lean` | 165 | `PrimeLeaf2.ipl_swap_invariant` | `[propext, Quot.sound]` |
| 169 | `FiberDynamics.lean` | 190 | `PrimeLeaf2.ipl_in_ker_chiralityLaplacian` | `[propext, Classical.choice, Quot.sound]` |
| 170 | `FiberDynamics.lean` | 217 | `PrimeLeaf2.rotStepWith_preserves_leaves` | `[propext, Quot.sound]` |
| 171 | `FiberDynamics.lean` | 227 | `PrimeLeaf2.ipl_rot_delta` | `[propext, Quot.sound]` |
| 172 | `FiberDynamics.lean` | 234 | `PrimeLeaf2.ipl_rot_delta_symm` | `[propext, Quot.sound]` |
| 173 | `FiberDynamics.lean` | 243 | `PrimeLeaf2.ipl_rotStepWith_delta` | `[propext, Quot.sound]` |
| 174 | `FiberDynamics.lean` | 268 | `PrimeLeaf2.PTree.cmp_refl` | `[propext]` |
| 175 | `FiberDynamics.lean` | 273 | `PrimeLeaf2.PTree.cmp_eq_iff` | `[propext, Quot.sound]` |
| 176 | `FiberDynamics.lean` | 306 | `PrimeLeaf2.PTree.cmp_swap` | `[propext, Quot.sound]` |
| 177 | `FiberDynamics.lean` | 337 | `PrimeLeaf2.canonBush_node_comm` | `[propext, Quot.sound]` |
| 178 | `FiberDynamics.lean` | 347 | `PrimeLeaf2.canonBush_node_congr` | `[propext]` |
| 179 | `FiberDynamics.lean` | 352 | `PrimeLeaf2.swapStep_preserves_canonBush` | `[propext, Quot.sound]` |
| 180 | `FiberDynamics.lean` | 359 | `PrimeLeaf2.swapEquiv_preserves_canonBush` | `[propext, Quot.sound]` |
| 181 | `FiberDynamics.lean` | 365 | `PrimeLeaf2.swapEquiv_canonBush` | `[propext]` |
| 182 | `FiberDynamics.lean` | 376 | `PrimeLeaf2.swapEquiv_iff_canonBush_eq` | `[propext, Quot.sound]` |
| 183 | `FiberDynamics.lean` | 386 | `PrimeLeaf2.mirror_swapEquiv` | `[]` |
| 184 | `FiberDynamics.lean` | 393 | `PrimeLeaf2.canonBush_mirror` | `[propext, Quot.sound]` |
| 185 | `FiberDynamics.lean` | 408 | `PrimeLeaf2.symNodes_add_asymNodes` | `[propext, Quot.sound]` |
| 186 | `FiberDynamics.lean` | 415 | `PrimeLeaf2.symNodes_swapStep` | `[propext, Quot.sound]` |
| 187 | `FiberDynamics.lean` | 429 | `PrimeLeaf2.asymNodes_swapStep` | `[propext, Quot.sound]` |
| 188 | `FiberDynamics.lean` | 437 | `PrimeLeaf2.asymNodes_eq_of_canonBush_eq` | `[propext, Quot.sound]` |
| 189 | `FiberDynamics.lean` | 445 | `PrimeLeaf2.symNodes_eq_of_canonBush_eq` | `[propext, Quot.sound]` |
| 190 | `FiberDynamics.lean` | 465 | `PrimeLeaf2.embeddings_length_eq_pow_asym` | `[propext, Quot.sound]` |
| 191 | `FiberDynamics.lean` | 489 | `PrimeLeaf2.feynman_symmetry_factor_identity` | `[propext, Quot.sound]` |
| 192 | `FiberDynamics.lean` | 493 | `PrimeLeaf2.mem_embeddings_swapEquiv` | `[propext, Quot.sound]` |
| 193 | `FiberDynamics.lean` | 513 | `PrimeLeaf2.swapEquiv_mem_embeddings` | `[propext, Quot.sound]` |
| 194 | `FiberDynamics.lean` | 554 | `PrimeLeaf2.mem_embeddings_iff` | `[propext, Quot.sound]` |
| 195 | `FiberDynamics.lean` | 598 | `PrimeLeaf2.embeddings_nodup` | `[propext, Quot.sound]` |
| 196 | `FiberDynamics.lean` | 621 | `PrimeLeaf2.embeddings_perm_of_canonBush_eq` | `[propext, Classical.choice, Quot.sound]` |
| 197 | `FiberDynamics.lean` | 628 | `PrimeLeaf2.embeddings_map_mirror_perm` | `[propext, Classical.choice, Quot.sound]` |
| 198 | `FiberDynamics.lean` | 652 | `PrimeLeaf2.odd_mirror_orthog_bush` | `[propext, Classical.choice, Quot.sound]` |
| 199 | `FiberDynamics.lean` | 675 | `PrimeLeaf2.odd_mirror_orthog_bush_inner` | `[propext, Classical.choice, Quot.sound]` |
| 200 | `FiberDynamics.lean` | 690 | `PrimeLeaf2.odd_mirror_orthog_bush_field` | `[propext, Classical.choice, Quot.sound]` |
| 201 | `FiberDynamics.lean` | 739 | `PrimeLeaf2.nni_four_orientation_identity` | `[propext, Quot.sound]` |
| 202 | `FiberDynamics.lean` | 760 | `PrimeLeaf2.allOrientations_length` | `[propext]` |
| 203 | `FiberDynamics.lean` | 773 | `PrimeLeaf2.mem_allOrientations_canonBush` | `[propext, Quot.sound]` |
| 204 | `FiberDynamics.lean` | 788 | `PrimeLeaf2.orbit_stabilizer_sum_identity` | `[propext, Classical.choice, Quot.sound]` |
| 205 | `FiberDynamics.lean` | 913 | `PrimeLeaf2.rotNeighbors_length` | `[propext, Quot.sound]` |
| 206 | `FiberDynamics.lean` | 940 | `PrimeLeaf2.nniNeighbors_length` | `[propext, Quot.sound]` |
| 207 | `FiberDynamics.lean` | 1119 | `PrimeLeaf2.allOrientations_rotNeighbors_eq_nni` | `[propext, Classical.choice, Quot.sound]` |
| 208 | `FiberDynamics.lean` | 1330 | `PrimeLeaf2.bush_nni_orbit_identity` | `[propext, Classical.choice, Quot.sound]` |
| 209 | `FiberDynamics.lean` | 1408 | `PrimeLeaf2.bush_nni_feynman_weighted` | `[propext, Classical.choice, Quot.sound]` |
| 210 | `AiryLaguerre.lean` | 49 | `PrimeLeaf2.DiffRing.zero_add` | `[]` |
| 211 | `AiryLaguerre.lean` | 52 | `PrimeLeaf2.DiffRing.neg_add_cancel` | `[]` |
| 212 | `AiryLaguerre.lean` | 55 | `PrimeLeaf2.DiffRing.add_left_comm` | `[]` |
| 213 | `AiryLaguerre.lean` | 59 | `PrimeLeaf2.DiffRing.mul_one` | `[]` |
| 214 | `AiryLaguerre.lean` | 62 | `PrimeLeaf2.DiffRing.mul_zero` | `[]` |
| 215 | `AiryLaguerre.lean` | 65 | `PrimeLeaf2.DiffRing.add_mul` | `[]` |
| 216 | `AiryLaguerre.lean` | 69 | `PrimeLeaf2.DiffRing.mul_left_comm` | `[]` |
| 217 | `AiryLaguerre.lean` | 73 | `PrimeLeaf2.DiffRing.eq_neg_of_add_eq_zero` | `[]` |
| 218 | `AiryLaguerre.lean` | 81 | `PrimeLeaf2.DiffRing.neg_zero` | `[]` |
| 219 | `AiryLaguerre.lean` | 84 | `PrimeLeaf2.DiffRing.neg_neg` | `[]` |
| 220 | `AiryLaguerre.lean` | 87 | `PrimeLeaf2.DiffRing.neg_add` | `[]` |
| 221 | `AiryLaguerre.lean` | 97 | `PrimeLeaf2.DiffRing.mul_neg` | `[]` |
| 222 | `AiryLaguerre.lean` | 102 | `PrimeLeaf2.DiffRing.neg_mul` | `[]` |
| 223 | `AiryLaguerre.lean` | 106 | `PrimeLeaf2.DiffRing.mul_sub` | `[]` |
| 224 | `AiryLaguerre.lean` | 110 | `PrimeLeaf2.DiffRing.sub_mul` | `[]` |
| 225 | `AiryLaguerre.lean` | 114 | `PrimeLeaf2.DiffRing.sub_self` | `[]` |
| 226 | `AiryLaguerre.lean` | 117 | `PrimeLeaf2.DiffRing.sub_eq_zero_iff` | `[]` |
| 227 | `AiryLaguerre.lean` | 129 | `PrimeLeaf2.DiffRing.neg_eq_zero_iff` | `[]` |
| 228 | `AiryLaguerre.lean` | 138 | `PrimeLeaf2.DiffRing.add_cancel_left` | `[]` |
| 229 | `AiryLaguerre.lean` | 146 | `PrimeLeaf2.DiffRing.add_cancel_right` | `[]` |
| 230 | `AiryLaguerre.lean` | 151 | `PrimeLeaf2.DiffRing.unit_left_cancel` | `[]` |
| 231 | `AiryLaguerre.lean` | 161 | `PrimeLeaf2.DiffRing.unit_mul_eq_zero_iff` | `[]` |
| 232 | `AiryLaguerre.lean` | 169 | `PrimeLeaf2.DiffRing.ofNat_add` | `[propext]` |
| 233 | `AiryLaguerre.lean` | 175 | `PrimeLeaf2.DiffRing.ofNat_mul` | `[propext]` |
| 234 | `AiryLaguerre.lean` | 181 | `PrimeLeaf2.DiffRing.ofNat_one` | `[propext]` |
| 235 | `AiryLaguerre.lean` | 184 | `PrimeLeaf2.DiffRing.ofNat_two` | `[propext]` |
| 236 | `AiryLaguerre.lean` | 187 | `PrimeLeaf2.DiffRing.two_mul` | `[propext]` |
| 237 | `AiryLaguerre.lean` | 190 | `PrimeLeaf2.DiffRing.four_eq_two_mul_two` | `[propext]` |
| 238 | `AiryLaguerre.lean` | 193 | `PrimeLeaf2.DiffRing.sixteen_eq_four_mul_four` | `[propext]` |
| 239 | `AiryLaguerre.lean` | 196 | `PrimeLeaf2.DiffRing.D_zero` | `[]` |
| 240 | `AiryLaguerre.lean` | 203 | `PrimeLeaf2.DiffRing.D_one` | `[]` |
| 241 | `AiryLaguerre.lean` | 210 | `PrimeLeaf2.DiffRing.D_ofNat` | `[propext]` |
| 242 | `AiryLaguerre.lean` | 215 | `PrimeLeaf2.DiffRing.D_sub` | `[]` |
| 243 | `AiryLaguerre.lean` | 228 | `PrimeLeaf2.laguerre_logderiv_ode` | `[propext]` |
| 244 | `AiryLaguerre.lean` | 344 | `PrimeLeaf2.laguerre_logderiv_ode_P` | `[propext]` |
| 245 | `AiryLaguerre.lean` | 386 | `PrimeLeaf2.laguerre_logderiv_ode_iff` | `[propext]` |
| 246 | `AiryLaguerre.lean` | 402 | `PrimeLeaf2.chain_rule_second_deriv` | `[]` |
| 247 | `AiryLaguerre.lean` | 415 | `PrimeLeaf2.scaled_turning_point_ode_residual` | `[propext]` |
| 248 | `AiryLaguerre.lean` | 468 | `PrimeLeaf2.scaled_turning_point_ode` | `[propext]` |
| 249 | `AiryLaguerre.lean` | 497 | `PrimeLeaf2.scaled_loop_riccati_exact` | `[propext]` |
| 250 | `AiryLaguerre.lean` | 624 | `PrimeLeaf2.airy_ode_riccati_equivalence` | `[]` |
| 251 | `AiryLaguerre.lean` | 645 | `PrimeLeaf2.redshift_boundary_layer_residual` | `[propext]` |
| 252 | `AiryLaguerre.lean` | 742 | `PrimeLeaf2.airy_riccati_unification` | `[propext]` |
| 253 | `AiryLaguerre.lean` | 811 | `PrimeLeaf2.redshift_first_subleading_residual` | `[propext]` |
| 254 | `AiryLaguerre.lean` | 908 | `PrimeLeaf2.redshift_second_order_subleading_residual` | `[propext]` |
