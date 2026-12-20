# Semantic correspondence with the article

This file records how the Lean statements correspond to the results of *Quantitative bounds for
restricted $`k`$-term progressions* (Burgin, Fragkos, Kruzel, Lacey and Stokolosa, manuscript of
December 3, 2026, not included in this repository; line numbers below refer to its LaTeX source,
SHA-256 `567eda51ec60a06aa6e36e464204bfa9df055414f91417ebc43dc4e644300810`). Every statement and definition listed here is in
[`RestrictedAP/Frozen/`](RestrictedAP/Frozen) in the exact form the author approved before any proof
used it (the theorems one per file, the definitions together in `Definitions.lean`), and is restated
verbatim in [`Challenge.lean`](Challenge.lean) (the theorems also in
[`Solution.lean`](Solution.lean)). Intentional differences from the paper are collected in
[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md).

The three results of the revision of December 17, 2026 (LaTeX source SHA-256
`7690e1bbb24fd81c44af51d2c882a1b0ec5a18c29a9d6b4dccb2a4616bd80d2b`) and of hexagon 2612.01742v1
([PIT26]) are listed in [their own section](#the-revision-of-december-17-2026); their statements
await the author's approval.

## Headline results

| Paper | Lean | Hypotheses and conclusion |
|---|---|---|
| Theorem 1.1 (`thm:main-k3`, lines 104-110) | `RestrictedAP.restricted_three_ap_bound` | `p` prime, `3 ≤ p`; `∃ C, ∀ n ≥ 2, restrictedAPDensity p 3 n ≤ C * (log n) ^ (-1/17)`. No external input. |
| Theorem 1.2 (`thm:main-general`, lines 112-123) | `RestrictedAP.restricted_kap_bound_quasipoly` | `p` prime, `4 ≤ k ≤ p`, `1 ≤ A`, any real `C₀`, and `hinv : HasInverseBound p (k-1) (t ↦ exp(-(C₀ (log(2/t))^A)))`, the inverse theorem of lines 1968-1975; `∃ C c, 0 < C ∧ 0 < c ∧` eventually `r_{p,k}(n) ≤ C exp(-(c (log log log n)^(1/A)))`. |
| Results table, `k = 4` row (lines 148, 2203-2205) | `RestrictedAP.restricted_four_ap_bound_polynomial` | `p` prime, `4 ≤ p`, `0 < c`, `0 ≤ B`, `hinv : HasInverseBound p 3 (t ↦ c min(t,1/2)^B)` (the Gowers–Green–Manners–Tao bound in the form of lines 1958-1963); `∃ C,` eventually `r_{p,4}(n) ≤ C (log log n)^(-1/(31+4B))`. |
| Results table, fixed-height row (lines 149, 2206-2210) | `RestrictedAP.restricted_kap_bound_tower` | `p` prime, `4 ≤ k ≤ p`, `1 ≤ h`, any real `C₀`, `hinv : HasInverseBound p (k-1) (t ↦ (exp^[h](C₀ t^(-C₀)))⁻¹)` (lines 2129-2144); `∃ C c, 0 < c ∧` eventually `r_{p,k}(n) ≤ C (log^[h+2] n)^(-c)`. |
| Theorem 1.2 without `hinv` (lines 112-123; the inverse theorem of lines 1968-1975 proved) | `RestrictedAP.restricted_kap_bound_quasipoly_unconditional` | `p` prime, `4 ≤ k ≤ p`; `∃ A, 1 ≤ A ∧ ∃ C c, 0 < C ∧ 0 < c ∧` eventually `r_{p,k}(n) ≤ C exp(-(c (log log log n)^(1/A)))`. `A` is the exponent of the inverse theorem; `hinv` is discharged by `RestrictedAPInverse.uk_inverse_quasipoly` (Milićević, Theorem 2) for `U^{k-1}`. |
| Results table, `k = 4` row, without `hinv` (lines 148, 1951-1963, 2203-2205) | `RestrictedAP.restricted_four_ap_bound_polynomial_unconditional` | `∃ B₀, 0 < B₀ ∧ ∀ p` prime, `4 ≤ p → ∃ C,` eventually `r_{p,4}(n) ≤ C (log log n)^(-1/(31+4 B₀ p³))`: the exponent `B_p = B₀ p³ = O(p³)` of lines 1955-1956, with `B₀` absolute. `hinv` is discharged by `RestrictedAPInverse.u3_inverse_odd` (Gowers–Green–Manners–Tao, Corollary 1.2). |
| Results table, fixed-height row, without `hinv` (lines 149, 2206-2210) | `RestrictedAP.restricted_kap_bound_tower_unconditional` | `p` prime, `4 ≤ k ≤ p`, `1 ≤ h`; `∃ C c, 0 < c ∧` eventually `r_{p,k}(n) ≤ C (log^[h+2] n)^(-c)`, for every fixed height `h`. Derived from the unconditional Theorem 1.2 bound (`RestrictedAP.tower_of_quasipoly`); no tower inverse theorem is used. |
| Theorem 3.1 (`thm:general-local-cube`, lines 605-615) | `RestrictedAP.local_cube_inequality` | `p` prime, `3 ≤ k ≤ p`, every `n`, every index `i`, every 1-bounded tuple `f`; `‖Λ_{k,n}(f)‖^(2^(k-1)) ≤ faceGowersMass p n (k-1) θ_{p,k} (f i)`. The empty face and `p = k` are included. |
| Theorem 4.5 (`thm:partition`, lines 1224-1248) | `RestrictedAP.polynomial_constant_partition` | `p` prime, `1 ≤ R`, `1 ≤ d`; `1/(8(pR)²) < c_{p,R,d}` and, for `n ≥ N_{p,R,d}` and formal polynomials `P_1, …, P_R` of total degree `≤ d`, a partition of `𝔽_p^n` into affine combinatorial subspaces of dimension `≥ c_{p,R,d} n^(1/d!)` on each of which every `P_ℓ` is constant. |
| Proposition 8.2 (`prop:small-alphabet-obstruction`, lines 2280-2303) | `RestrictedAP.small_alphabet_obstruction` | `p` prime, `3 ≤ k ≤ p`, `D ⊆ 𝔽_p` nonempty with `|D| < k`; the three printed claims: a nontrivial integer embedding; for every `r ≥ 2`, `θ ∈ (0,1]` unit-modulus inputs with correlation 1 and face mass tending to 0; and the failure of every analogue of the local cube inequality with any positive power. |

The quantifier order follows the paper: the constants `C`, `c` (and in Theorem 4.5 `c_{p,R,d}`,
`N_{p,R,d}`) depend only on the fixed parameters and precede `n`, the sets and the functions. "For
all sufficiently large `n`" is `∀ᶠ n in atTop`.

## Lean-level representation conventions

- **Ambient space.** `𝔽_p^n` is `Fin n → ZMod p`; every average is a normalized finite sum
  (`Finset.expect`), as in the paper's conventions (lines 184-216).
- **Step alphabet and density.** `stepAlphabet p k` is the image of `{0, …, k-1}` in `ZMod p`
  (injective because `k ≤ p`). `IsRestrictedAPFree` forbids `x + j·d ∈ A` for all `j < k` with
  `d ≠ 0` and `d ∈ D_k^n`. `restrictedAPDensity p k n` is the maximum of `|A|` over free sets
  (`Finset.sup`), divided by `p^n`; it is attained and positive
  (`RestrictedAP.exists_isRestrictedAPFree_eq_restrictedAPDensity`, `RestrictedAP.restrictedAPDensity_pos`).
- **Characters.** `ep p t = exp(2πi t.val / p)`, which is Mathlib's `ZMod.stdAddChar`
  (`RestrictedAP.ep_eq_stdAddChar`).
- **Gowers norms.** `gowersCubeAvg s f` is the defining average of lines 194-201 (`ω ∈ {0,1}^s`,
  conjugation iterated `|ω|` times), and `gowersNorm s f` is the `2^s`-th root of its complex
  modulus. For `s ≥ 1` the average is a nonnegative real number, proved as
  `RestrictedAP.gowersCubeAvg_eq_ofReal` (Lemma 2.1), so `gowersNorm` is the paper's norm. On the
  one-point group (an empty face) it is `|f(0)|`, the convention of lines 205-207.
- **Faces and masks.** `faceRestrict S z f` is `f_{S,z}`; `bernoulliMaskExpect n θ F` is the
  expectation over `S ⊆ [n]` with weight `θ^|S| (1-θ)^(n-|S|)`; `faceGowersMass` is the right side
  of the local cube inequality. `progressionAvg` takes the step alphabet as a parameter: `D = D_k`
  gives `Λ_{k,n}`, and a general `D` gives the averages of Proposition 8.2.
- **Parameters.** `tauK`, `qP`, `thetaPK` are `τ_k`, `q_p = sin²(π/p)` and `θ_{p,k} = τ_k q_p^{k-1}`
  of lines 218-226.
- **Inverse bounds.** `HasInverseBound p s I` is the paper's dimension-independent inverse bound
  (lines 1377-1386): every 1-bounded `h` on every `𝔽_p^m` with `m ≥ 1` and `‖h‖_{U^s} > t`,
  `0 < t ≤ 1`, has correlation at least `I(t)` with `e_p(-P)` for a polynomial `P` over `𝔽_p` of
  total degree at most `s-1`. Monotonicity and `I(t) ≤ t`, which the paper's consumers assume, are
  not part of the definition; `I(t) ≤ t` on `(0,1)` is a consequence (`RestrictedAP.HasInverseBound.le_self`).
- **Definitions of the inverse-theorem modules.** The modules `RestrictedAPInverse.*` state their inverse
  theorems with their own copies of `ep`, `gowersCubeAvg` and `gowersNorm`, whose bodies are the same
  text; `RestrictedAP.ep_eq_inverse` and `RestrictedAP.gowersNorm_eq_inverse` hold by `rfl`.
  `RestrictedAP.hinv_kap` and `RestrictedAP.hinv_four` turn its two theorems into the hypotheses
  `hinv` of the conditional Theorem 1.2 (at `s = k - 1`) and of the `k = 4` row.
- **Affine combinatorial subspaces.** Definition 4.1 is encoded by the predicate
  `IsCombDirections v` (each `v_j ∈ {0,1}^n` nonzero, disjoint supports) and the map
  `affineCombMap a v t = a + Σ t_j v_j`. A partition is a family of such maps, indexed by a type,
  with every point in exactly one image (`∃!`).
- **Constants of Theorem 4.5.** `partitionConst` and `partitionThreshold` are the printed formulas
  for `c_{p,R,d}` (lines 1236-1239) and the recursion for `N_{p,R,d}` (lines 1240-1244).

## The revision of December 17, 2026

| Source | Lean | Hypotheses and conclusion |
|---|---|---|
| Revision, Theorem 1.2 (`thm:main`, lines 111-131), rows `4 ≤ k ≤ p` | `RestrictedAP.restricted_kap_bound_polynomial_unconditional` | `p` prime, `4 ≤ k ≤ p`; `∃ B, 0 ≤ B ∧ ∃ C,` eventually `r_{p,k}(n) ≤ C (log log n)^(-(1/(k (2^(k-1) + B) - 1)))`. `B` is the exponent `C_{p,k-1}` of [PIT26], Theorem 1.1 (deviation 14). |
| [PIT26], Theorem 1.1 (`main`, lines 57-67) | `RestrictedAP.polynomial_inverse_theorem` | `3 ≤ s`, `p` prime, `s - 1 < p`; `∃ c C, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧` for every `n`, every `f : (Fin n → ZMod p) → ℂ` with `‖f x‖ ≤ 1` and every `0 < δ ≤ 1` with `δ ≤ gowersNorm s f`, some `P : MvPolynomial (Fin n) (ZMod p)` with `P.totalDegree ≤ s - 1` has `c δ^C ≤ ‖𝔼 x, f x * ep p (-eval x P)‖` (deviation 15). |
| [PIT26], Theorem 1.3, `Det_d` (`pencil`, lines 130-139) | `RestrictedAP.common_physical_factors_det` | `p` prime, `5 ≤ p`, `2 ≤ d < p`; `∃ C > 0,` for all finite `𝔽_p`-spaces `G : Fin d → Type`, `Λ` and every `T : Λ → (∏ᵢ Gᵢ) → ZMod p` additive in `a` with each `T a` a `d`-linear form (`IsCoordForm p univ`), there are `m ≤ C 𝔼_a partitionRank p (T a)` forms `φ_j` on supports `J_j` with `∅ ≠ J_j ≠ univ` and `InFormIdeal p J φ (T a)` for every `a` (deviation 16). |

The four definitions these statements add, appended to `RestrictedAP/Frozen/Definitions.lean`:

- `IsCoordForm p I f`: `f` depends only on the coordinates in `I` and is additive in each of them;
  the same body as `RestrictedAPInverse.IsFormOn`.
- `PartitionRankAtMost p α r`: `α = Σ_{j < r'} β_j γ_j` with `r' ≤ r`, `β_j` a form on `I_j` and `γ_j` a
  form on its complement, `∅ ≠ I_j ≠ ι`; the same body as `RestrictedAPInverse.PartitionRankLE`.
- `partitionRank p α`: the least such `r` (`0` if there is none); the same body as
  `RestrictedKAP.PIT.prank`.
- `InFormIdeal p J φ α`: `α = Σ_j φ_j ψ_j` with `ψ_j` a form on the complement of `J_j`; the same body as
  `RestrictedKAP.PIT.InIdealOf`.

The proofs in `RestrictedAP/Proof/` (`KAPBoundPolynomialUnconditional.lean`,
`PolynomialInverseTheorem.lean`, `CommonPhysicalFactorsDet.lean`) apply the `RestrictedKAP` theorems
of the same names, whose statements unfold to the frozen ones. The supporting results:

| Source | Lean (file) |
|---|---|
| Revision, Corollary 6.5(a) | `RestrictedKAP.restricted_kap_bound_polynomial` (`RestrictedKAP/Bounds/Polynomial.lean`) |
| Revision, Section 7 | `RestrictedKAP.hasInverseBound_of_inverseHolds` (`RestrictedKAP/Bounds/Unconditional.lean`), `RestrictedKAP.main_bounds` (`RestrictedKAP/MainBounds.lean`) |
| [PIT26], the base case `s = 3` | `RestrictedKAP.PIT.inverseHolds_three` (`RestrictedKAP/PIT/Induction.lean`), from `RestrictedAPInverse.u3_inverse_odd` |
| [PIT26], Proposition 1.2 and the induction step | `RestrictedKAP.PIT.inverseHolds_succ`, `RestrictedKAP.PIT.polynomial_inverse_theorem` (`RestrictedKAP/PIT/RanFinalProved.lean`) |
| [PIT26], Theorem 1.3, `Ran_d`, and the ledger halving | `RestrictedKAP.PIT.CommonFactors.common_physical_factors_ran`, `RestrictedKAP.PIT.RanSteps.Raw.ledger_halving` (`RestrictedKAP/PIT/RanFinalProved.lean`) |
| [PIT26], Section 1.2 (Chen–Ye) | `RestrictedKAP.PIT.chen_ye` (`RestrictedKAP/PIT/ChenYeFinal.lean`) |
| [PIT26], Appendices A and B | `RestrictedKAP.PIT.matrix_stability` (`RestrictedKAP/PIT/MatrixStabilityFinal.lean`) |

## Other article-facing declarations

| Paper | Lean (file) |
|---|---|
| Lemma 2.1 | `gowersCubeAvg_eq_ofReal`, `gowersCubeAvg_succ_eq_expect`, `gowersNorm_le_of_norm_le` (`Basic/GowersNorm.lean`, `Toolbox/GowersRecursion.lean`) |
| Lemmas 2.2, 2.3 | `fourier_inversion`, `sum_norm_fourierCoeff_sq`, `gowersNorm_two_pow_four`, `hasInverseBound_two` (`Fourier/`) |
| Lemmas 2.4, 2.5 | `one_step_cs`, `box_cs`, `box_cs_fin` (`Toolbox/BoxCS.lean`) |
| Lemma 2.6 | `bernoulliMaskExpect_card_lt_half_le_exp`, `bernoulliMaskExpect_card_le_half_le_exp` (`Prob/Chernoff.lean`) |
| Lemma 2.7 and the parameters | `tauK_mem_Ioo`, `exists_mixture`, `qP_pos`, `qP_le_one`, `thetaPK_mem_Ioo` (`Prob/`) |
| Lemmas 2.8-2.12 | `hockey_stick`, `IsMultilinear.eq_zero_of_eval_cube`, `exists_multilinear_reduction`, `multilinear_telescope`, `log_le_rpow_sub_one_div` (`Comb/Toolbox.lean`, `Toolbox/`) |
| Lemmas 3.2, 3.3 | `localCubeForm_update_le`, `localCubeForm_le_of_forall`, `localCubeForm_unifSub_le`, `localCubeForm_unifSub` (`LocalCube/`) |
| Lemma 4.2 | `affineCombMap_comp_isComb`, `IsCombDirections.progression_image`, `IsCombDirections.isRestrictedAPFree_pullback` (`Comb/Embedding.lean`) |
| Lemmas 4.3, 4.4 | `exists_boolean_common_zero`, `exists_comb_directions_annihilating` (`Comb/`) |
| Proposition 5.1 | `density_increment_of_localCube_free`, `incrThreshold_le` (`Transfer/`), with the hypothesis `LocalCubeConclusion` discharged by Theorem 3.1 |
| Propositions 6.1, 6.2 | `iteration_loglog_bound`, `iteration_log_bound`, `refined_loglog_bound`, `refined_log_bound` (`Iteration/`), for an abstract set of achievable (dimension, density) pairs |
| Propositions 6.3, 6.5, 6.6 | `polynomial_density_bound_of_kappa_eq_one`, `polynomial_density_bound_of_kappa_lt_one`, `quasipolynomial_density_bound_of_kappa_lt_one`, `tower_density_bound_of_kappa_lt_one` (`Conversion/`) |
| Proofs of Theorems 1.1, 1.2 and Remark 7.2 | `iterationHyp_of_increment`, `partitionHyp_of_partition` and the regime lemmas (`Assembly/`) |
| The unconditional versions | `hasInverseBound_of_quasipoly`, `hasInverseBound_three_of_u3`, `hinv_kap`, `hinv_four` (`Unconditional/Glue.lean`); `tower_of_quasipoly`, `log_iterate_add_two_le` (`Unconditional/TowerCompare.lean`) |

Paths are relative to [`RestrictedAP/`](RestrictedAP); all names are in the namespace `RestrictedAP`.

## Verification boundary

- The three external inverse theorems are hypotheses of the conditional Lean theorems, as in the
  paper, which uses them only through their stated conclusions (lines 125-135). The unconditional
  versions use Milićević's Theorem 2 and Gowers–Green–Manners–Tao's Corollary 1.2 as proved in the
  `RestrictedAPInverse` modules of this repository (which builds on the formalization of Marton's
  conjecture for bounded torsion in PFR); every build of this repository checks their proofs. The Gowers–Milićević theorem is used by no unconditional theorem.
  Theorem 1.1, Theorem 3.1, Theorem 4.5 and Proposition 8.2 use no external input.
- The paper calls its constants effective; the Lean statements assert their existence only.
- The checks run locally, including a local Comparator run with NanoDa, are listed in the
  [verification report](verification-report.md). No registry verification is claimed.
