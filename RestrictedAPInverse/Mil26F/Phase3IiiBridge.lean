module

public import RestrictedAPInverse.Mil26F.Phase3IiiMain

/-!
# [Mil26] §7, the biased structure claim: the (ii) case as a `BiasedSystemHyp`

`bsh_of_ii`: the output of `MLBogData.claim_biased_structure_ii_explicit` (forms `T, T', T'' : G₀ × G_I → F_p`, `Γ`, vectors
`μ, μ', ν, ν'`, and the count of triples `(a, x, y)` with `‖bias(M + T_a + T'_x + T''_y + Γ)‖ ≥ η^{2^{|I|}}/2`) is the
hypothesis `BiasedSystemHyp` of `biasedsystemmm` on the index type `I` (`I ≠ ∅`): the maps are restricted to `G_I`
(`restrI`: the coordinates outside `I` set to `0`; all the forms depend on `I` only), the bias of a form on `I ≠ ∅` is a
nonnegative real so its modulus is its real part (`norm_bias_eq_re`), the order of the triple `(a, x, y)` becomes `(x, y, a)`,
and `θ₁ = T'`, `θ₂ = T''`, `θ₃ = T`, `γ = Γ`. The module structure on the spaces `G i` is an instance argument of the
bridge, not part of `MLBogData`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E

section Bridge2

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [Fintype G₀] [∀ i, Fintype (G i)] [∀ i, Module (ZMod p) (G i)]

/-- The restriction to `G_I` (the coordinates outside `I` set to `0`) of a function on `G_{[k]}`. -/
def restrI (I : Finset (Fin k)) (f : (∀ i, G i) → ZMod p) : (∀ i : I, G i) → ZMod p :=
  fun u => f (sliceI I 0 u)

lemma bias_restrI {I : Finset (Fin k)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    bias p f = bias p (restrI I f) := by
  have h : f = fun w => restrI I f (I.restrict w) := funext fun w =>
    hf.1 _ _ fun i hi => by simp [sliceI, hi]
  calc bias p f = bias p (fun w => restrI I f (I.restrict w)) := congrArg (bias p) h
    _ = _ := bias_restrict I _

lemma norm_bias_eq_re {I : Finset (Fin k)} (hI : I.Nonempty) {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    ‖bias p f‖ = (bias p (restrI I f)).re := by
  obtain ⟨b, hb0, hb⟩ := bias_form_nonneg (I := (Finset.univ : Finset I))
    (Finset.univ_nonempty_iff.2 hI.to_subtype)
    (MLBogData.isFormOn_sliceUniv (AddOnI.of_isFormOn subset_rfl hf) 0)
  rw [bias_restrI hf]
  have : bias p (restrI I f) = (b : ℂ) := hb
  rw [this, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg hb0]

lemma isFormOn_restrI {I : Finset (Fin k)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    IsFormOn p (Finset.univ : Finset I) (restrI I f) :=
  MLBogData.isFormOn_sliceUniv (AddOnI.of_isFormOn subset_rfl hf) 0

namespace MLBogData

variable {d : MLBogData p k m r G₀ G}

open Classical in
/-- **The (ii) case as a `BiasedSystemHyp`** (`I ≠ ∅`): the output of
`claim_biased_structure_ii_explicit` is the hypothesis of `biasedsystemmm` on the index type `I`, with
`α₁ = μ·α` on `X₁ = {v ∈ X : μ ∉ Λ_v}`, `α₂ = μ'·α`, `α₃ = ν·α`, `α₄ = ν'·α` (restricted to `G_I`), `θ₁ = T'`, `θ₂ = T''`,
`θ₃ = T`, `γ = Γ` (the triple `(a, x, y)` of the output is the triple `(x, y, a)` of `BiasedSystemHyp`), and the constant
`min (clsConst, η^{2^{|I|}}/2)` (the output bounds the modulus of the bias, which for a form on `I ≠ ∅` is its real part). -/
theorem bsh_of_ii (hI : d.I.Nonempty) (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ)
    (hη : 0 < η) (hfail : ¬ d.CondII X Λ η) :
    ∃ (μ μ' ν ν' : Fin r → ZMod p) (T T' T'' : G₀ → (∀ i : d.I, G i) → ZMod p) (Γ : (∀ i : d.I, G i) → ZMod p),
      (∀ a, IsFormOn p (Finset.univ : Finset d.I) (T a)) ∧ (∀ a, IsFormOn p (Finset.univ : Finset d.I) (T' a)) ∧
      (∀ a, IsFormOn p (Finset.univ : Finset d.I) (T'' a)) ∧ IsFormOn p (Finset.univ : Finset d.I) Γ ∧
      (∀ a a' u, T (a + a') u = T a u + T a' u) ∧ 0 < min (clsConst p k m r d.I.card η) (η ^ 2 ^ d.I.card / 2) ∧
      BiasedSystemHyp (ι := d.I) (G := fun i => G i.1) p
        (min (clsConst p k m r d.I.card η) (η ^ 2 ^ d.I.card / 2))
        (X.filter fun v => μ ∉ Λ v) X X X
        (fun v u => comb (d.α v) μ (sliceI d.I 0 u)) (fun v u => comb (d.α v) μ' (sliceI d.I 0 u))
        (fun v u => comb (d.α v) ν (sliceI d.I 0 u)) (fun v u => comb (d.α v) ν' (sliceI d.I 0 u))
        T' T'' T Γ := by
  obtain ⟨T, T', T'', Γ, μ, μ', ν, ν', hT, hT', hT'', hΓ, aT, -, -, hcnt⟩ :=
    claim_biased_structure_ii_explicit X Λ η hη hfail
  have hk : 0 < k := by
    obtain ⟨i, -⟩ := hI
    exact Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcpos : 0 < clsConst p k m r d.I.card η := by
    unfold clsConst
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hmin : 0 < min (clsConst p k m r d.I.card η) (η ^ 2 ^ d.I.card / 2) := lt_min hcpos (by positivity)
  refine ⟨μ, μ', ν, ν', fun a u => T a (sliceI d.I 0 u), fun a u => T' a (sliceI d.I 0 u),
    fun a u => T'' a (sliceI d.I 0 u), fun u => Γ (sliceI d.I 0 u),
    fun a => isFormOn_restrI (hT a), fun a => isFormOn_restrI (hT' a), fun a => isFormOn_restrI (hT'' a),
    isFormOn_restrI hΓ, fun a a' u => aT a a' _, hmin, ?_⟩
  unfold BiasedSystemHyp
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hcnt.trans
    (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun τ => (τ.2.1, τ.2.2, τ.1)) ?_ ?_)))
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨⟨?_, h2, h3, h4⟩, ?_⟩
    · exact Finset.mem_filter.2 ⟨by simpa [add_comm] using h1, h5⟩
    · set F : (∀ i, G i) → ZMod p := fun w => d.Mform μ μ' ν ν' τ.1 τ.2.1 τ.2.2 w + T τ.1 w + T' τ.2.1 w +
        T'' τ.2.2 w + Γ w with hF
      have hFform : IsFormOn p d.I F :=
        Rank.isFormOn_add (Rank.isFormOn_add (Rank.isFormOn_add (Rank.isFormOn_add
          (isFormOn_Mform μ μ' ν ν' _ _ _) (hT _)) (hT' _)) (hT'' _)) hΓ
      have key : (fun z : ∀ i : d.I, G i.1 => comb (d.α (τ.2.1 + τ.1)) μ (sliceI d.I 0 z) +
          comb (d.α τ.2.1) μ' (sliceI d.I 0 z) + comb (d.α (τ.2.2 + τ.1)) ν (sliceI d.I 0 z) +
          comb (d.α τ.2.2) ν' (sliceI d.I 0 z) + T' τ.2.1 (sliceI d.I 0 z) + T'' τ.2.2 (sliceI d.I 0 z) +
          T τ.1 (sliceI d.I 0 z) + Γ (sliceI d.I 0 z)) = restrI d.I F := by
        funext u
        simp only [restrI, hF, Mform]
        ring
      exact ((min_le_right _ _).trans (h6.trans (norm_bias_eq_re hI hFform).le)).trans
        (le_of_eq (congrArg (fun f => (bias p f).re) key.symm))
  · intro τ _ τ' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)

end MLBogData

end Bridge2

end RestrictedAPInverse.Mil26F
