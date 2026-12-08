module

public import RestrictedAPInverse.Rank.ColumnsAux

/-!
# `Inner ⇒ Columns`: the layers of `(α', β, Γ)` sandwich the dense columns ([LukaRank] L583-L605)

Abstract form of the argument: `Ω` finite, `A_m : Ω → Y^*` (`m < r`), `a : Ω → F^r` (the `α'`), a set `S ⊆ F^r`;
`β` internally approximates every `{∑ λ_m A_m = 0}` with error `ε₀` (`Inner`), `Γ` externally (`BohrApproxSim`).
Then the set `X = {x | ε |Y| ≤ #{y | a x + (A_m x y)_m ∈ S}}` is sandwiched by `(a, β, Γ)`-measurable sets with excess `ε`
when `ε = 2 p^{r²+r} ε₀`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {Ω Y : Type} [Fintype Ω] [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {r s t : ℕ}

omit [Fintype Y] in
/-- The union bound over the subspaces `M` of `F_p^r` and over `μ ∈ M`: the points where the two approximations of the
`W_M = {M ≤ T}` disagree are at most `ε |Ω|`. -/
theorem columns_bad_bound (A : Fin r → Ω → Module.Dual (ZMod p) Y) (ε ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
    (hε : ε = ε₀ * (2 * (p : ℝ) ^ (r ^ 2 + r))) (β : Ω → Fin s → ZMod p)
    (L : (Fin r → ZMod p) → Finset (Fin s → ZMod p)) (hL1 : ∀ lam x, β x ∈ L lam → ∑ m, lam m • A m x = 0)
    (hL2 : ∀ lam, ((Finset.univ.filter fun x : Ω => ∑ m, lam m • A m x = 0 ∧ β x ∉ L lam).card : ℝ) ≤
      ε₀ * Fintype.card Ω)
    (Γ : Fin r → Ω → Fin t → ZMod p)
    (hsim : ∀ lam : Fin r → ZMod p, {x | ∑ m, lam m • A m x = 0} ⊆ {x | ∑ m, lam m • Γ m x = 0} ∧
      ((Finset.univ.filter fun x : Ω => ∑ m, lam m • Γ m x = 0 ∧ ∑ m, lam m • A m x ≠ 0).card : ℝ) ≤
        ε₀ * Fintype.card Ω)
    [Fintype (Submodule (ZMod p) (Fin r → ZMod p))] :
    ((Finset.univ.filter fun x : Ω => ∃ M : Submodule (ZMod p) (Fin r → ZMod p),
      ¬ ((β x ∈ {v | ∀ μ ∈ M, v ∈ L μ} ↔ M ≤ Tsub (fun m => A m x)) ∧
        (M ≤ Tsub (fun m => A m x) ↔ (fun m => Γ m x) ∈ {v : Fin r → Fin t → ZMod p | ∀ μ ∈ M, ∑ m, μ m • v m = 0}))).card : ℝ) ≤
      ε * Fintype.card Ω := by
  let T : Ω → Submodule (ZMod p) (Fin r → ZMod p) := fun x => Tsub (fun m => A m x)
  let SI : Submodule (ZMod p) (Fin r → ZMod p) → Set (Fin s → ZMod p) := fun M => {v | ∀ μ ∈ M, v ∈ L μ}
  let SE : Submodule (ZMod p) (Fin r → ZMod p) → Set (Fin r → Fin t → ZMod p) :=
    fun M => {v | ∀ μ ∈ M, ∑ m, μ m • v m = 0}
  have hIb : ∀ M x, β x ∈ SI M → M ≤ T x := fun M x h μ hμ => hL1 μ x (h μ hμ)
  have hEx : ∀ M x, M ≤ T x → (fun m => Γ m x) ∈ SE M := fun M x hM μ hμ => (hsim μ).1 (hM hμ)
  have hpr : (Fintype.card (Submodule (ZMod p) (Fin r → ZMod p)) : ℝ) ≤ (p : ℝ) ^ (r * r) := by
    exact_mod_cast card_submodule_le
  have hMcard : ∀ M : Submodule (ZMod p) (Fin r → ZMod p),
      ((Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).card : ℝ) ≤ (p : ℝ) ^ r := by
    intro M
    have : (Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).card ≤ p ^ r := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [ZMod.card]
    exact_mod_cast this
  let D1 : Submodule (ZMod p) (Fin r → ZMod p) → Finset Ω :=
    fun M => Finset.univ.filter fun x => M ≤ T x ∧ β x ∉ SI M
  let D2 : Submodule (ZMod p) (Fin r → ZMod p) → Finset Ω :=
    fun M => Finset.univ.filter fun x => (fun m => Γ m x) ∈ SE M ∧ ¬ M ≤ T x
  have hsub : (Finset.univ.filter fun x : Ω => ∃ M : Submodule (ZMod p) (Fin r → ZMod p),
      ¬ ((β x ∈ SI M ↔ M ≤ T x) ∧ (M ≤ T x ↔ (fun m => Γ m x) ∈ SE M))) ⊆
      Finset.univ.biUnion fun M => D1 M ∪ D2 M := by
    intro x hx
    obtain ⟨M, hM⟩ := (Finset.mem_filter.1 hx).2
    refine Finset.mem_biUnion.2 ⟨M, Finset.mem_univ _, ?_⟩
    have i1 := hIb M x
    have i2 := hEx M x
    simp only [D1, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hD1 : ∀ M, ((D1 M).card : ℝ) ≤ (p : ℝ) ^ r * (ε₀ * Fintype.card Ω) := by
    intro M
    let E1 : (Fin r → ZMod p) → Finset Ω := fun μ =>
      Finset.univ.filter fun x => ∑ m, μ m • A m x = 0 ∧ β x ∉ L μ
    have hsub1 : D1 M ⊆ (Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).biUnion E1 := by
      intro x hx
      obtain ⟨hW, hb⟩ := (Finset.mem_filter.1 hx).2
      simp only [SI, Set.mem_ofPred_eq, not_forall] at hb
      obtain ⟨μ, hμ, hbμ⟩ := hb
      exact Finset.mem_biUnion.2 ⟨μ, by simpa using hμ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hW hμ, hbμ⟩⟩
    calc ((D1 M).card : ℝ) ≤ (((Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).biUnion E1).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hsub1
      _ ≤ (Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).card * (ε₀ * Fintype.card Ω) :=
          card_biUnion_le_real _ _ _ fun μ _ => hL2 μ
      _ ≤ _ := mul_le_mul_of_nonneg_right (hMcard M) (by positivity)
  have hD2 : ∀ M, ((D2 M).card : ℝ) ≤ (p : ℝ) ^ r * (ε₀ * Fintype.card Ω) := by
    intro M
    let E2 : (Fin r → ZMod p) → Finset Ω := fun μ =>
      Finset.univ.filter fun x => ∑ m, μ m • Γ m x = 0 ∧ ∑ m, μ m • A m x ≠ 0
    have hsub2 : D2 M ⊆ (Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).biUnion E2 := by
      intro x hx
      obtain ⟨hc, hW⟩ := (Finset.mem_filter.1 hx).2
      have hW' : ¬ ∀ μ ∈ M, ∑ m, μ m • A m x = 0 := hW
      push Not at hW'
      obtain ⟨μ, hμ, hne⟩ := hW'
      exact Finset.mem_biUnion.2 ⟨μ, by simpa using hμ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc μ hμ, hne⟩⟩
    calc ((D2 M).card : ℝ) ≤ (((Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).biUnion E2).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hsub2
      _ ≤ (Finset.univ.filter fun μ : Fin r → ZMod p => μ ∈ M).card * (ε₀ * Fintype.card Ω) :=
          card_biUnion_le_real _ _ _ fun μ _ => (hsim μ).2
      _ ≤ _ := mul_le_mul_of_nonneg_right (hMcard M) (by positivity)
  calc _ ≤ (((Finset.univ : Finset (Submodule (ZMod p) (Fin r → ZMod p))).biUnion fun M => D1 M ∪ D2 M).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Submodule (ZMod p) (Fin r → ZMod p))).card *
          (2 * ((p : ℝ) ^ r * (ε₀ * Fintype.card Ω))) := by
        refine card_biUnion_le_real _ _ _ fun M _ => ?_
        calc (((D1 M ∪ D2 M).card : ℕ) : ℝ) ≤ ((D1 M).card + (D2 M).card : ℕ) := by
              exact_mod_cast Finset.card_union_le _ _
          _ ≤ _ := by push_cast; linarith [hD1 M, hD2 M]
    _ ≤ (p : ℝ) ^ (r * r) * (2 * ((p : ℝ) ^ r * (ε₀ * Fintype.card Ω))) := by
        rw [Finset.card_univ]
        exact mul_le_mul_of_nonneg_right hpr (by positivity)
    _ = ε * Fintype.card Ω := by
        rw [hε]
        have : (p : ℝ) ^ (r ^ 2 + r) = (p : ℝ) ^ (r * r) * (p : ℝ) ^ r := by rw [← pow_add, sq]
        rw [this]
        ring

/-- The sandwich of the dense columns by sets measurable with respect to `(a, β, Γ)` (`eq.eqSubspaceCombs` and
the profile lemma). -/
theorem columns_sets (A : Fin r → Ω → Module.Dual (ZMod p) Y) (a : Ω → Fin r → ZMod p) (S : Set (Fin r → ZMod p))
    (ε ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) (hε : ε = ε₀ * (2 * (p : ℝ) ^ (r ^ 2 + r))) (β : Ω → Fin s → ZMod p)
    (L : (Fin r → ZMod p) → Finset (Fin s → ZMod p)) (hL1 : ∀ lam x, β x ∈ L lam → ∑ m, lam m • A m x = 0)
    (hL2 : ∀ lam, ((Finset.univ.filter fun x : Ω => ∑ m, lam m • A m x = 0 ∧ β x ∉ L lam).card : ℝ) ≤
      ε₀ * Fintype.card Ω)
    (Γ : Fin r → Ω → Fin t → ZMod p)
    (hsim : ∀ lam : Fin r → ZMod p, {x | ∑ m, lam m • A m x = 0} ⊆ {x | ∑ m, lam m • Γ m x = 0} ∧
      ((Finset.univ.filter fun x : Ω => ∑ m, lam m • Γ m x = 0 ∧ ∑ m, lam m • A m x ≠ 0).card : ℝ) ≤
        ε₀ * Fintype.card Ω) :
    ∃ S1 S2 : Set ((Fin r → ZMod p) × (Fin s → ZMod p) × (Fin r → Fin t → ZMod p)),
      (∀ x, (a x, β x, fun m => Γ m x) ∈ S1 →
        ε * Fintype.card Y ≤ ((Finset.univ.filter fun y : Y => a x + (fun m => A m x y) ∈ S).card : ℝ)) ∧
      (∀ x, ε * Fintype.card Y ≤ ((Finset.univ.filter fun y : Y => a x + (fun m => A m x y) ∈ S).card : ℝ) →
        (a x, β x, fun m => Γ m x) ∈ S2) ∧
      ((Finset.univ.filter fun x => ε * Fintype.card Y ≤
          ((Finset.univ.filter fun y : Y => a x + (fun m => A m x y) ∈ S).card : ℝ) ∧
        (a x, β x, fun m => Γ m x) ∉ S1).card : ℝ) ≤ ε * Fintype.card Ω ∧
      ((Finset.univ.filter fun x => (a x, β x, fun m => Γ m x) ∈ S2 ∧
        ¬ ε * Fintype.card Y ≤ ((Finset.univ.filter fun y : Y => a x + (fun m => A m x y) ∈ S).card : ℝ)).card : ℝ) ≤
        ε * Fintype.card Ω := by
  have : Fintype (Submodule (ZMod p) (Fin r → ZMod p)) := Fintype.ofFinite _
  have hbad := columns_bad_bound A ε ε₀ hε₀ hε β L hL1 hL2 Γ hsim
  let T : Ω → Submodule (ZMod p) (Fin r → ZMod p) := fun x => Tsub (fun m => A m x)
  let X : Ω → Prop := fun x => ε * Fintype.card Y ≤
    ((Finset.univ.filter fun y : Y => a x + (fun m => A m x y) ∈ S).card : ℝ)
  have hcnt : ∀ x x', T x = T x' → a x = a x' →
      (Finset.univ.filter fun y : Y => a x + (fun m => A m x y) ∈ S).card =
        (Finset.univ.filter fun y : Y => a x' + (fun m => A m x' y) ∈ S).card := by
    intro x x' hT ha
    rw [ha]
    exact card_filter_eq_of_profile (fun m => A m x) (fun m => A m x') (a x') S hT
  let P : Submodule (ZMod p) (Fin r → ZMod p) → Set (Fin r → ZMod p) :=
    fun M => {v | ∃ x, T x = M ∧ a x = v ∧ X x}
  have hX : ∀ x, X x ↔ a x ∈ P (T x) := by
    intro x
    constructor
    · intro hx; exact ⟨x, rfl, rfl, hx⟩
    · rintro ⟨x', hT, hav, hx'⟩
      have := hcnt x' x hT hav
      have hx'' : ε * Fintype.card Y ≤
        ((Finset.univ.filter fun y : Y => a x' + (fun m => A m x' y) ∈ S).card : ℝ) := hx'
      rw [this] at hx''
      exact hx''
  let SI : Submodule (ZMod p) (Fin r → ZMod p) → Set (Fin s → ZMod p) := fun M => {v | ∀ μ ∈ M, v ∈ L μ}
  let SE : Submodule (ZMod p) (Fin r → ZMod p) → Set (Fin r → Fin t → ZMod p) :=
    fun M => {v | ∀ μ ∈ M, ∑ m, μ m • v m = 0}
  have hIb : ∀ M x, β x ∈ SI M → M ≤ T x := fun M x h μ hμ => hL1 μ x (h μ hμ)
  have hEx : ∀ M x, M ≤ T x → (fun m => Γ m x) ∈ SE M := fun M x hM μ hμ => (hsim μ).1 (hM hμ)
  have k1 := profile_approx a β (fun x m => Γ m x) T (· < ·)
  have k2 := k1 (fun M x => M ≤ T x) (fun x M => tsub_eq_iff (T x) M)
  have k3 := k2 SI SE hIb hEx
  have k4 := k3 P X hX
  have k5 := k4 (ε * Fintype.card Ω) (by convert hbad)
  exact k5

end RestrictedAPInverse.Rank
