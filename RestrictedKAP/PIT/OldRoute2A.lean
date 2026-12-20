module

public import RestrictedKAP.PIT.RanCross
public import RestrictedKAP.PIT.RanFinalProved

/-!
# Old-route statements of [PIT26]: the random matrix-space lemma

`random_matrix_space_vanishes_on_restrictions_proved`: the statement
`CommonFactors.random_matrix_space_vanishes_on_restrictions` ([PIT26, L218-L220]; `sorry` in
`CommonFactors.lean`, used by nothing), proved from `Ran_2` (`Raw.combined_two`): the pencil of
matrices is a pencil of bilinear forms on two slots, matrix rank bounds the partition rank, and a
bilinear form in the ideal of a list of unary forms vanishes on the box cut out by the list.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace RestrictedKAP.PIT.OldRoute2
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.Cross
  RestrictedKAP.PIT.RanSteps.Raw RestrictedAPInverse

/-- The two slot spaces `𝔽_pⁿ`, `𝔽_pⁿ'`. -/
abbrev GM (p n n' : ℕ) : Fin 2 → Type := fun i => Fin (![n, n'] i) → ZMod p

/-- A bilinear form is a sum of `rank` products of linear forms. -/
theorem exists_decomp_range {F : Type*} [Field F] {L R : Type*} [AddCommGroup L] [Module F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R] (β : L →ₗ[F] R →ₗ[F] F) (r : ℕ)
    (hr : finrank F (LinearMap.range β) = r) :
    ∃ (c : Fin r → L →ₗ[F] F) (g : Fin r → R →ₗ[F] F),
      ∀ u w, β u w = ∑ i, c i u * g i w := by
  classical
  subst hr
  set W := LinearMap.range β with hW
  haveI : Module.Free F W := Module.Free.of_divisionRing F W
  set b := Module.finBasis F W with hb
  refine ⟨fun i => (b.coord i) ∘ₗ β.rangeRestrict, fun i => (b i : R →ₗ[F] F), fun u w => ?_⟩
  have h1 := congrArg (Submodule.subtype W) (b.sum_repr (β.rangeRestrict u))
  rw [map_sum] at h1
  simp only [map_smul, Submodule.subtype_apply] at h1
  have h2 : β u = ∑ i, (b.coord i (β.rangeRestrict u)) • (b i : R →ₗ[F] F) := h1.symm
  rw [h2]
  simp [LinearMap.sum_apply]

variable {p : ℕ} [Fact p.Prime]

/-- The pencil of bilinear forms of a matrix pencil. -/
def TM {b n n' : ℕ} (M : Fin b → Matrix (Fin n) (Fin n') (ZMod p)) :
    (Fin b → ZMod p) → (∀ i, GM p n n' i) → ZMod p :=
  fun a x => bil p (pencilAt p M a) (x 0) (x 1)

theorem TM_pencil {b n n' : ℕ} (M : Fin b → Matrix (Fin n) (Fin n') (ZMod p)) :
    IsTensorPencil p (TM M) := by
  refine ⟨fun a c x => ?_, fun a => isFormOn_bilin (G := GM p n n') (bil p (pencilAt p M a))⟩
  have h := pencilAt_lin p M 1 a c
  rw [one_smul, one_smul] at h
  have key : ∀ (u : Fin n → ZMod p) (w : Fin n' → ZMod p),
      bil p (pencilAt p M (a + c)) u w = bil p (pencilAt p M a) u w + bil p (pencilAt p M c) u w := by
    intro u w
    rw [h, bil_apply, bil_apply, bil_apply, Matrix.add_mulVec, dotProduct_add]
  exact key (x 0) (x 1)

theorem TM_prank {b n n' : ℕ} (M : Fin b → Matrix (Fin n) (Fin n') (ZMod p))
    (a : Fin b → ZMod p) : prank p (TM M a) ≤ (pencilAt p M a).rank := by
  apply Bridge.prank_le_of_PRLE
  obtain ⟨c, g, hcg⟩ := exists_decomp_range (bil p (pencilAt p M a)) _ (rank_toLinearMap₂' p _)
  refine ⟨(pencilAt p M a).rank, le_rfl, fun _ => {0},
    fun j (x : ∀ i, GM p n n' i) => c j (x 0), fun j (x : ∀ i, GM p n n' i) => g j (x 1),
    fun j => ⟨by simp, by rw [compl_zero]; simp, ?_, ?_⟩, fun x => hcg (x 0) (x 1)⟩
  · exact CFProofs.isFormOn_slot (G := GM p n n') 0 (c j)
  · rw [compl_zero]
    exact CFProofs.isFormOn_slot (G := GM p n n') 1 (g j)

theorem codim_ker_le {n m : ℕ} (f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)) :
    codim p (LinearMap.ker f) ≤ m := by
  unfold codim
  rw [f.quotKerEquivRange.finrank_eq]
  have := Submodule.finrank_le (LinearMap.range f)
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this

/-- **A random subspace of maximum rank `R` in a fixed `b`-dimensional pencil vanishes on one
such pair of total codimension `O_p(1 + R)` with probability `p^{-O_p(1+b)}`** ([PIT26,
L218-L220]). The pencil is indexed by the label space `𝔽_pᵇ`; "maximum rank `R`" is
`rank T_a ≤ R` for `a ∈ K` for every `K` in the support. The pair `(A, B)` is chosen before
`K` is drawn. Proved from `Ran_2` (moved here from `CommonFactors.lean`). -/
theorem _root_.RestrictedKAP.PIT.CommonFactors.random_matrix_space_vanishes_on_restrictions
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b n n' : ℕ) (M : Fin b → Matrix (Fin n) (Fin n') (ZMod p))
      (μ : RandomSubspace p (Fin b → ZMod p)) (R : ℕ),
      (∀ K ∈ μ.supp, ∀ a ∈ K, (pencilAt p M a).rank ≤ R) →
      ∃ (A : Submodule (ZMod p) (Fin n → ZMod p)) (B : Submodule (ZMod p) (Fin n' → ZMod p)),
        ((codim p A + codim p B : ℕ) : ℝ) ≤ C * (1 + R) ∧
        (p : ℝ) ^ (-(C * (1 + (b : ℝ)))) ≤
          μ.prob {K | ∀ a ∈ K, ∀ u ∈ A, ∀ w ∈ B, u ⬝ᵥ (pencilAt p M a).mulVec w = 0} := by
  obtain ⟨C, hC, hR⟩ := (Raw.combined_two p hp).1
  refine ⟨2 * C, by positivity, ?_⟩
  intro b n n' M μ R hrank
  obtain ⟨m, J, φ, hm, hP, hprob⟩ := hR (GM p n n') (Fin b → ZMod p) (TM M) (TM_pencil M) μ R
    (fun K hK a ha => (TM_prank M a).trans (hrank K hK a ha))
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine ⟨LinearMap.ker (boxL (G := GM p n n') φ 0), LinearMap.ker (boxL (G := GM p n n') φ 1),
    ?_, ?_⟩
  · have h0 := codim_ker_le (p := p) (n := n) (boxL (G := GM p n n') φ 0)
    have h1 := codim_ker_le (p := p) (n := n') (boxL (G := GM p n n') φ 1)
    have h2n : codim p (LinearMap.ker (boxL (G := GM p n n') φ 0)) +
        codim p (LinearMap.ker (boxL (G := GM p n n') φ 1)) ≤ m + m := Nat.add_le_add h0 h1
    have h2 : ((codim p (LinearMap.ker (boxL (G := GM p n n') φ 0)) +
        codim p (LinearMap.ker (boxL (G := GM p n n') φ 1)) : ℕ) : ℝ) ≤ m + m := by
      exact_mod_cast h2n
    refine h2.trans ?_
    linarith
  · have hfin : (Module.finrank (ZMod p) (Fin b → ZMod p) : ℝ) = b := by simp
    rw [hfin] at hprob
    have hle : (p : ℝ) ^ (-(2 * C * (1 + (b : ℝ)))) ≤ (p : ℝ) ^ (-(C * (1 + (b : ℝ)))) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      nlinarith
    refine hle.trans (hprob.trans (prob_mono μ ?_))
    intro K hK a ha u hu w hw
    have hx := vanish_of_ideal' (G := GM p n n') hP (hK a ha) (fun i => match i with
      | 0 => u
      | 1 => w) hu hw
    have e : TM M a (fun i => match i with
      | 0 => u
      | 1 => w) = u ⬝ᵥ (pencilAt p M a).mulVec w := bil_apply p _ u w
    rw [← e]
    exact hx

theorem random_matrix_space_vanishes_on_restrictions_proved :
    type_of% @RestrictedKAP.PIT.CommonFactors.random_matrix_space_vanishes_on_restrictions :=
  @RestrictedKAP.PIT.CommonFactors.random_matrix_space_vanishes_on_restrictions

end RestrictedKAP.PIT.OldRoute2
