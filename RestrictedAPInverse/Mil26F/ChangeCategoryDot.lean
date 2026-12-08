module

public import RestrictedAPInverse.Mil26F.Phase2OneShotMain
public import RestrictedAPInverse.Mil26F.Phase1Step1Prop
public import RestrictedAPInverse.Rank.LinAlg

/-!
# [Mil26] Phase 2: `changecategorystep` without the explicit pairing

Proposition `changecategorystep` of [Mil26] (arXiv:2609.33733v2/multihom2.tex L1404-L1408, with an amendment to the
printed statement).

`changecategorystep_unconditional` is `changecategorystep_oneshot` with the pairing `dot : H × H → F_p` produced by
`Rank.exists_dot` (H is a finite `F_p`-space, so it is finite dimensional: no extra premise is needed), and with the printed
count: for `1 ≤ d ≤ D` at least `(1 - ε)|G₀|^{2d-1}` additive `2d`-tuples are variety-respected
(`card_additiveTuples`).

Deviations from the printed statement are those of `changecategorystep_oneshot` (the constants `A` before `p` and `C`
depending on `p, k, D`; `ε ≤ 1`; one system for all `d ≤ D`; the codimension bound is for the number `r` of components), plus
the statement of the `ε`-bound both as a bound on the non-respected tuples (valid for `d = 0` too) and as the printed count
of respected tuples for `d ≥ 1`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

/-- Every finite `F_p`-space carries a left non-degenerate additive pairing `H →+ H →+ F_p`. -/
lemma exists_addPairing (p : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] :
    ∃ dot : H →+ H →+ ZMod p, ∀ v, (∀ h, dot v h = 0) → v = 0 := by
  have : FiniteDimensional (ZMod p) H := Module.Finite.of_finite
  obtain ⟨d, hd, -⟩ := Rank.exists_dot (ZMod p) H
  refine ⟨AddMonoidHom.mk' (fun a => (d a).toAddMonoidHom) (fun a b => by ext; simp), fun v hv => hd v fun y => ?_⟩
  simpa using hv y

open Classical in
/-- **`Mil26.changecategorystep`, unconditional form** ([Mil26] L1404-L1408, `B10-ccs` with the pairing obtained from
`exists_dot`).  For `k ≥ 1` and `D`: an exponent `A > 0` depending on `k, D`; then for every prime `p` a constant `C > 0`; then
for finite `F_p`-spaces `G_i` (`i ∈ ι`, `|ι| = k`) and `H`, a finite abelian group `G₀`, global multilinear maps
`φ_x : G_{[k]} → H` such that every additive quadruple is `c`-respected, and `0 < ε ≤ 1`: there are `r ≤ C log(2/(εc))^A`
and homogeneous mixed-linear maps `V_x` of `r` components with `V_x`'s function equal to `φ_x`, such that for every `d ≤ D` at
most `ε` times the number of additive `2d`-tuples are not variety-respected, and for `1 ≤ d ≤ D` at least `(1 - ε)|G₀|^{2d-1}`
additive `2d`-tuples are variety-respected. -/
theorem changecategorystep_unconditional (k D : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] (φ : G₀ → (∀ i, G i) → H),
        (∀ x, IsMultilinearOn Set.univ (φ x)) → ∀ c : ℝ, 0 < c →
        (∀ x : Fin 4 → G₀, IsAdditiveTuple x → IsCRespected φ c x) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / (ε * c)) ^ A ∧
          ∃ V : G₀ → MMMap p G H r, (∀ x, (V x).dom.IsHomogeneous) ∧ (∀ x, (V x).toFun = φ x) ∧
            (∀ d : ℕ, d ≤ D →
              ((Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q ∧ ¬ IsVarietyRespected V q).card :
                ℝ) ≤ ε * (Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q).card) ∧
            (∀ d : ℕ, 1 ≤ d → d ≤ D →
              (1 - ε) * (Fintype.card G₀ : ℝ) ^ (2 * d - 1) ≤
                ((Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q ∧ IsVarietyRespected V q).card :
                  ℝ)) := by
  obtain ⟨A, hA, H1⟩ := changecategorystep_oneshot k D hk
  refine ⟨A, hA, fun p _ => ?_⟩
  obtain ⟨C, hC, H2⟩ := H1 p
  refine ⟨C, hC, fun {ι} _ _ hι G _ _ _ H _ _ _ G₀ _ _ φ hφ c hc hquad ε hε0 hε1 => ?_⟩
  obtain ⟨dot, hdot⟩ := exists_addPairing p H
  obtain ⟨r, hr, V, hV1, hV2, hV3⟩ := H2 hι G H dot hdot φ hφ c hc hquad ε hε0 hε1
  refine ⟨r, hr, V, hV1, hV2, hV3, fun d hd1 hd => ?_⟩
  have hcard := card_additiveTuples (G₀ := G₀) (n := 2 * d) (by omega)
  have h2 : Fintype.card G₀ ^ (2 * d) = Fintype.card G₀ ^ (2 * d - 1) * Fintype.card G₀ := by
    rw [← pow_succ]; congr 1; omega
  rw [h2] at hcard
  have hadd := Nat.eq_of_mul_eq_mul_right Fintype.card_pos hcard
  have hsplit : (Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q).card =
      (Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q ∧ ¬ IsVarietyRespected V q).card +
      (Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q ∧ IsVarietyRespected V q).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_filter]
      intro q _ h1 h2
      exact h1.2 h2.2
  have hb := hV3 d hd
  have hadd' : ((Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q).card : ℝ) =
      (Fintype.card G₀ : ℝ) ^ (2 * d - 1) := by exact_mod_cast hadd
  have hsplit' := congrArg (fun n : ℕ => (n : ℝ)) hsplit
  simp only [Nat.cast_add] at hsplit'
  rw [hadd'] at hb hsplit'
  nlinarith

end RestrictedAPInverse.Mil26F
