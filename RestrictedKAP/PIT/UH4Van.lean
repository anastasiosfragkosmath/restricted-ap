module

public import RestrictedKAP.PIT.UH4Tri

/-!
# The moving ideals of the native quotient at `d = 4` ([U, (1)] and [U, §6.1])

[U] = `halving_UH.tex`.  No `sorry`.

For a block `A = {a, b}` of size two the moving ideals of [U, §6.1] are the spaces
`I_A(N) = van N₁ N₂` of the forms vanishing on a sub-box (there are no forms `𝔫` on strict
subsets of `A` of size `≥ 2`).

* `van_inf`: `van (N₁ ⊓ N₁') (N₂ ⊓ N₂') = van N₁ N₂ ⊔ van N₁' N₂'`   ([U, (1)]:
  `I_A(N ∩ N') = I_A(N) + I_A(N')`).
* `vanFam 𝒬 Y₁ Y₂`, `vanCost 𝒬 Y₁ Y₂`: the family `{⊥} ∪ {𝒬 + van N : N ≤ Y}` (`𝒬` the fixed
  forms on `A`: the quotient `Q_A = W_A(Y) / (𝔏)_A` of [U] is replaced by adding `𝒬` to the
  moving ideals) with the cost `b(𝔪) = min codim(N ≤ Y)`.
* `vanFam_bot`, `vanCost_bot`, `vanFam_sup`: the hypotheses `hbot`, `hb0`, `hsup` of
  `train_ideals` ([H, Lemma 9.2]) for this family; `vanFam_mem`, `vanCost_le`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.UH4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14

section Van

variable {F : Type} [Field F]
  {A B : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]

/-- The forms vanishing for the first argument in `N`. -/
def vL (N : Submodule F A) : Submodule F (Bil F A B) where
  carrier := {q | ∀ a ∈ N, q a = 0}
  add_mem' := fun {q q'} h h' a ha => by simp [h a ha, h' a ha]
  zero_mem' := fun a _ => rfl
  smul_mem' := fun r q h a ha => by simp [h a ha]

/-- The forms vanishing for the second argument in `N`. -/
def vR (N : Submodule F B) : Submodule F (Bil F A B) where
  carrier := {q | ∀ a, ∀ b ∈ N, q a b = 0}
  add_mem' := fun {q q'} h h' a b hb => by simp [h a b hb, h' a b hb]
  zero_mem' := fun a b _ => rfl
  smul_mem' := fun r q h a b hb => by simp [h a b hb]

/-- A projection onto a subspace. -/
theorem exists_proj (N : Submodule F A) :
    ∃ π : A →ₗ[F] A, (∀ x, π x ∈ N) ∧ ∀ x ∈ N, π x = x := by
  obtain ⟨π, h1, h2, -⟩ := exists_proj_along (C := N) (G0 := ⊥) (inf_bot_eq N)
  exact ⟨π, h1, h2⟩

/-- For subspaces `N, N'` there is an endomorphism `g` with `g = 0` on `N'` and
`a - g a ∈ N ⊓ N'` for `a ∈ N`. -/
theorem exists_split_inf (N N' : Submodule F A) :
    ∃ g : A →ₗ[F] A, (∀ a ∈ N', g a = 0) ∧ ∀ a ∈ N, a - g a ∈ N ⊓ N' := by
  obtain ⟨C, hCN, hbot, hsup⟩ := exists_rel_compl (Z := N ⊓ N') (𝒯 := N) inf_le_left
  have hd : C ⊓ N' = ⊥ := by
    rw [eq_bot_iff, ← hbot]
    exact fun x hx => ⟨hx.1, hCN hx.1, hx.2⟩
  obtain ⟨π, h1, h2, h3⟩ := exists_proj_along hd
  refine ⟨π, h3, fun a ha => ?_⟩
  obtain ⟨c, hc, d, hd', rfl⟩ := Submodule.mem_sup.1 (hsup ha)
  rw [map_add, h2 c hc, h3 d hd'.2, add_zero, add_sub_cancel_left]
  exact hd'

theorem van_eq (N1 : Submodule F A) (N2 : Submodule F B) :
    van N1 N2 = (vL N1 : Submodule F (Bil F A B)) ⊔ vR N2 := by
  apply le_antisymm
  · intro q hq
    obtain ⟨π, h1, h2⟩ := exists_proj N1
    have e : q = q ∘ₗ (LinearMap.id - π) + q ∘ₗ π := by
      ext a b
      simp
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_left fun a ha => ?_)
      (Submodule.mem_sup_right fun a b hb => ?_)
    · simp [h2 a ha]
    · exact hq (π a) (h1 a) b hb
  · exact sup_le (fun q hq a ha b _ => by rw [hq a ha]; rfl) (fun q hq a _ b hb => hq a b hb)

theorem vL_inf (N N' : Submodule F A) :
    (vL (N ⊓ N') : Submodule F (Bil F A B)) = vL N ⊔ vL N' := by
  apply le_antisymm
  · intro q hq
    obtain ⟨g, h1, h2⟩ := exists_split_inf N N'
    have e : q = q ∘ₗ (LinearMap.id - g) + q ∘ₗ g := by
      ext a b
      simp
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_left fun a ha => ?_)
      (Submodule.mem_sup_right fun a ha => ?_)
    · exact hq _ (h2 a ha)
    · simp [h1 a ha]
  · exact sup_le (fun q hq a ha => hq a ha.1) (fun q hq a ha => hq a ha.2)

theorem vR_inf (N N' : Submodule F B) :
    (vR (N ⊓ N') : Submodule F (Bil F A B)) = vR N ⊔ vR N' := by
  apply le_antisymm
  · intro q hq
    obtain ⟨g, h1, h2⟩ := exists_split_inf N N'
    have e : q = q.compl₂ (LinearMap.id - g) + q.compl₂ g := by
      ext a b
      simp
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_left fun a b hb => ?_)
      (Submodule.mem_sup_right fun a b hb => ?_)
    · exact hq a _ (h2 b hb)
    · simp [h1 b hb]
  · exact sup_le (fun q hq a b hb => hq a b hb.1) (fun q hq a b hb => hq a b hb.2)

/-- **[U, (1)] for a block of size two**: `I_A(N ∩ N') = I_A(N) + I_A(N')`. -/
theorem van_inf (N1 N1' : Submodule F A) (N2 N2' : Submodule F B) :
    van (N1 ⊓ N1') (N2 ⊓ N2') = van N1 N2 ⊔ van N1' N2' := by
  rw [van_eq, van_eq, van_eq, vL_inf, vR_inf]
  apply le_antisymm
  · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))

/-- The moving ideals of the native quotient of a block of size two: `⊥` and the spaces
`𝒬 + van N`, `N ≤ Y`. -/
def vanFam (𝒬 : Submodule F (Bil F A B)) (Y1 : Submodule F A) (Y2 : Submodule F B) :
    Set (Submodule F (Bil F A B)) :=
  {𝔪 | 𝔪 = ⊥ ∨ ∃ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ Y1 ∧ N2 ≤ Y2 ∧
    𝔪 = 𝒬 ⊔ van N1 N2}

/-- The set of the costs of the presentations of a moving ideal. -/
def vanCostSet (𝒬 : Submodule F (Bil F A B)) (Y1 : Submodule F A) (Y2 : Submodule F B)
    (𝔪 : Submodule F (Bil F A B)) : Set ℕ :=
  {c | (𝔪 = ⊥ ∧ c = 0) ∨ ∃ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ Y1 ∧ N2 ≤ Y2 ∧
    𝔪 = 𝒬 ⊔ van N1 N2 ∧ c = cdim Y1 N1 + cdim Y2 N2}

/-- The cost `b(𝔪)` of a moving ideal: the least codimension of a box presenting it. -/
def vanCost (𝒬 : Submodule F (Bil F A B)) (Y1 : Submodule F A) (Y2 : Submodule F B)
    (𝔪 : Submodule F (Bil F A B)) : ℕ := sInf (vanCostSet 𝒬 Y1 Y2 𝔪)

variable {𝒬 : Submodule F (Bil F A B)} {Y1 : Submodule F A} {Y2 : Submodule F B}

theorem vanFam_bot : (⊥ : Submodule F (Bil F A B)) ∈ vanFam 𝒬 Y1 Y2 := Or.inl rfl

theorem vanCost_bot : vanCost 𝒬 Y1 Y2 ⊥ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inl ⟨rfl, rfl⟩))

theorem vanFam_mem {N1 : Submodule F A} {N2 : Submodule F B} (h1 : N1 ≤ Y1) (h2 : N2 ≤ Y2) :
    𝒬 ⊔ van N1 N2 ∈ vanFam 𝒬 Y1 Y2 := Or.inr ⟨N1, N2, h1, h2, rfl⟩

theorem vanCost_le {N1 : Submodule F A} {N2 : Submodule F B} (h1 : N1 ≤ Y1) (h2 : N2 ≤ Y2) :
    vanCost 𝒬 Y1 Y2 (𝒬 ⊔ van N1 N2) ≤ cdim Y1 N1 + cdim Y2 N2 :=
  Nat.sInf_le (Or.inr ⟨N1, N2, h1, h2, rfl, rfl⟩)

theorem vanCost_spec {𝔪 : Submodule F (Bil F A B)} (h : 𝔪 ∈ vanFam 𝒬 Y1 Y2) :
    (𝔪 = ⊥ ∧ vanCost 𝒬 Y1 Y2 𝔪 = 0) ∨ ∃ (N1 : Submodule F A) (N2 : Submodule F B),
      N1 ≤ Y1 ∧ N2 ≤ Y2 ∧ 𝔪 = 𝒬 ⊔ van N1 N2 ∧
      vanCost 𝒬 Y1 Y2 𝔪 = cdim Y1 N1 + cdim Y2 N2 := by
  have hne : (vanCostSet 𝒬 Y1 Y2 𝔪).Nonempty := by
    rcases h with h | ⟨N1, N2, h1, h2, e⟩
    · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨N1, N2, h1, h2, e, rfl⟩⟩
  exact Nat.sInf_mem hne

/-- **The family of the moving ideals is closed under sums, with a subadditive cost**
(the hypothesis `hsup` of `train_ideals`; [U, §6.1], from [U, (1)]). -/
theorem vanFam_sup {𝔪 𝔪' : Submodule F (Bil F A B)} (h : 𝔪 ∈ vanFam 𝒬 Y1 Y2)
    (h' : 𝔪' ∈ vanFam 𝒬 Y1 Y2) :
    𝔪 ⊔ 𝔪' ∈ vanFam 𝒬 Y1 Y2 ∧
      vanCost 𝒬 Y1 Y2 (𝔪 ⊔ 𝔪') ≤ vanCost 𝒬 Y1 Y2 𝔪 + vanCost 𝒬 Y1 Y2 𝔪' := by
  rcases vanCost_spec h with ⟨rfl, -⟩ | ⟨N1, N2, h1, h2, rfl, e⟩
  · rw [bot_sup_eq]
    exact ⟨h', Nat.le_add_left _ _⟩
  rcases vanCost_spec h' with ⟨rfl, -⟩ | ⟨N1', N2', h1', h2', rfl, e'⟩
  · rw [sup_bot_eq]
    exact ⟨h, Nat.le_add_right _ _⟩
  have es : 𝒬 ⊔ van N1 N2 ⊔ (𝒬 ⊔ van N1' N2') = 𝒬 ⊔ van (N1 ⊓ N1') (N2 ⊓ N2') := by
    rw [van_inf]
    apply le_antisymm
    · exact sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
        (sup_le le_sup_left (le_sup_right.trans le_sup_right))
    · exact sup_le (le_sup_left.trans le_sup_left)
        (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  rw [es, e, e']
  refine ⟨vanFam_mem (inf_le_left.trans h1) (inf_le_left.trans h2), ?_⟩
  have c1 := cdim_inf_le Y1 N1 N1'
  have c2 := cdim_inf_le Y2 N2 N2'
  have c3 := vanCost_le (𝒬 := 𝒬) (inf_le_left.trans h1 : N1 ⊓ N1' ≤ Y1)
    (inf_le_left.trans h2 : N2 ⊓ N2' ≤ Y2)
  omega

/-- A moving ideal lies in `𝒬 + van N` for a box `N ≤ Y` of codimension `b(𝔪)`. -/
theorem vanFam_le {𝔪 : Submodule F (Bil F A B)} (h : 𝔪 ∈ vanFam 𝒬 Y1 Y2) :
    ∃ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ Y1 ∧ N2 ≤ Y2 ∧ 𝔪 ≤ 𝒬 ⊔ van N1 N2 ∧
      cdim Y1 N1 + cdim Y2 N2 = vanCost 𝒬 Y1 Y2 𝔪 := by
  rcases vanCost_spec h with ⟨rfl, e⟩ | ⟨N1, N2, h1, h2, rfl, e⟩
  · exact ⟨Y1, Y2, le_rfl, le_rfl, bot_le, by rw [e, cdim_self, cdim_self]⟩
  · exact ⟨N1, N2, h1, h2, le_rfl, e.symm⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The training of [U, Corollary 6.2] for a block of size two** (`train_ideals` for the
family `vanFam`).  `U i` are the moving supports on the block, `𝒬` the fixed forms on the block,
`X i j ≤ Y` the boxes of the triangles `(i, j - i, j)` (codimension `≤ D`).  There are a set `s`
of at most `⌈1/β⌉` training labels and boxes `N i ≤ Y` of codimension `≤ |s| D` (the
minimizers) such that `∑_{i,j} 𝔤(i, j) ≤ β R |ι|²`, where `𝔤(i, j) = dim (Ū_i ∩ Ū_j)` modulo
`W_{ij} = Z + 𝔪_i + 𝒬 + van (X i j)`, `Z = ∑_{k ∈ s} U_k`, `𝔪_i ≤ 𝒬 + van (N i)`. -/
theorem train_van (𝒬 : Submodule F (Bil F A B)) (Y1 : Submodule F A) (Y2 : Submodule F B)
    (U : ι → Submodule F (Bil F A B)) (R : ℕ) (hR : ∀ i, finrank F (U i) ≤ R) (β : ℝ)
    (hβ : 0 < β) (D : ℕ) (X1 : ι → ι → Submodule F A) (X2 : ι → ι → Submodule F B)
    (hX1 : ∀ i j, X1 i j ≤ Y1) (hX2 : ∀ i j, X2 i j ≤ Y2)
    (hD : ∀ i j, cdim Y1 (X1 i j) + cdim Y2 (X2 i j) ≤ D) :
    ∃ (s : Finset ι) (N1 : ι → Submodule F A) (N2 : ι → Submodule F B)
      (mh : ι → Submodule F (Bil F A B)), s.card ≤ ⌈1 / β⌉₊ ∧
      (∀ i, N1 i ≤ Y1 ∧ N2 i ≤ Y2 ∧ cdim Y1 (N1 i) + cdim Y2 (N2 i) ≤ s.card * D ∧
        mh i ≤ 𝒬 ⊔ van (N1 i) (N2 i)) ∧
      ∑ i, ∑ j, (((finrank F ↥((U i ⊔ ((⨆ k ∈ s, U k) ⊔ mh i ⊔ (𝒬 ⊔ van (X1 i j) (X2 i j)))) ⊓
            (U j ⊔ ((⨆ k ∈ s, U k) ⊔ mh i ⊔ (𝒬 ⊔ van (X1 i j) (X2 i j))))) -
          finrank F ↥((⨆ k ∈ s, U k) ⊔ mh i ⊔ (𝒬 ⊔ van (X1 i j) (X2 i j))) : ℕ)) : ℝ) ≤
          β * R * (Fintype.card ι : ℝ) ^ 2 := by
  obtain ⟨s, mh, hs, hmh, hsum⟩ := train_ideals (vanFam 𝒬 Y1 Y2) (vanCost 𝒬 Y1 Y2) vanFam_bot
    vanCost_bot (fun m hm m' hm' => vanFam_sup hm hm') U R hR β hβ D
  choose N1 N2 h1 h2 h3 h4 using fun i => vanFam_le (hmh i).1
  refine ⟨s, N1, N2, mh, hs, fun i => ⟨h1 i, h2 i, by rw [h4 i]; exact (hmh i).2.1, h3 i⟩, ?_⟩
  exact hsum (fun i j => 𝒬 ⊔ van (X1 i j) (X2 i j)) (fun i j =>
    ⟨vanFam_mem (hX1 i j) (hX2 i j), (vanCost_le (hX1 i j) (hX2 i j)).trans (hD i j)⟩)

end Van

end RestrictedKAP.PIT.Thm14.UH4
