module

public import RestrictedAPInverse.Mil26F.Phase4Step1Defs
public import RestrictedAPInverse.Mil26E.LinSysVanishTuple

/-!
# [Mil26] Phase 4, `ph4step1`: the nested chain of varieties `W_1 ⊇ W_2 ⊇ ⋯`

Choice of the chain `W` in `ph4step1` (arXiv:2609.33733v2/multihom2.tex L1758-L1759), with a repair of the printed text: the chain
is nested, `W_{n+1} = W_n ∩ Z_{n+1}`.

* `qformV φ q = φ_{q₁} - φ_{q₂} - φ_{q₃} + φ_{q₄}`; `QV α φ X S`: the collection `𝒬` of additive quadruples in `X` with
  `qformV φ q = 0` on `S ∩ V_{q₁} ∩ ⋯ ∩ V_{q₄}` (L1755-L1756, with `S = W_i`).
* `TransVan α φ X c' S S'`: the weak-transitivity statement of the proof (L1763-L1767) from `S` to `S'`: if `c' |G_0|` values `y`
  have the quadruple form vanishing on `S ∩ V_{a₁..a₄} ∩ V_y`, it vanishes on `S' ∩ V_{a₁..a₄}`.
* `ph4s1_step`: one step of the chain: from `lin-sys-vanishing` for the system `α`, with the codimension parameter
  `σ + 4r` where `σ` is the codimension of the current variety (the variety `S ∩ V_{a₁} ∩ ⋯ ∩ V_{a₄}` has exactly this
  codimension, so no padding is needed); the variety `Z` depends on `σ` only (not on the quadruple, the set `X` or the maps).
* `ph4s1_chain`: the sequence `W_1 = W`, `W_{n+1} = W_n ∩ Z_{n+1}`.
* `ph4s1_iter_bound`: the polynomial bound `(r + log c'⁻¹)^{O(1)}` for the codimensions after `n` steps.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Defs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] {H : Type} [AddCommGroup H] {r : ℕ}

/-- The quadruple map `φ_{q₁} - φ_{q₂} - φ_{q₃} + φ_{q₄}`. -/
def qformV (φ : G₀ → (∀ i, G i) → H) (q : G₀ × G₀ × G₀ × G₀) (z : ∀ i, G i) : H :=
  φ q.1 z - φ q.2.1 z - φ q.2.2.1 z + φ q.2.2.2 z

/-- **The collection `𝒬`** of the hypotheses of the BSG theorem in `Mil26.ph4step1` ([Mil26] L1755-L1756): the additive quadruples
`(ȧ₁, a₂, a₃, ȧ₄)` (`a₁ + a₄ = a₂ + a₃`) in `X` with `φ_{a₁} - φ_{a₂} - φ_{a₃} + φ_{a₄} = 0` on `S ∩ V_{a₁} ∩ ⋯ ∩ V_{a₄}`. -/
def QV (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (S : Set (∀ i, G i)) :
    Set (G₀ × G₀ × G₀ × G₀) :=
  {q | q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1 ∧
    ∀ z ∈ S, z ∈ α.zeroSet q.1 → z ∈ α.zeroSet q.2.1 → z ∈ α.zeroSet q.2.2.1 → z ∈ α.zeroSet q.2.2.2 →
      qformV φ q z = 0}

open Classical in
/-- The weak transitivity from `S` to `S'` ([Mil26] L1763-L1767): for an additive quadruple `(a₁, a₂, a₃, a₄)` in `X`, if at
least `c' |G_0|` elements `y` have `qformV φ (a₁,…,a₄) = 0` on `S ∩ V_{a₁} ∩ ⋯ ∩ V_{a₄} ∩ V_y`, then it vanishes on
`S' ∩ V_{a₁} ∩ ⋯ ∩ V_{a₄}`. -/
def TransVan [Fintype G₀] (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (c' : ℝ)
    (S S' : Set (∀ i, G i)) : Prop :=
  ∀ a₁ a₂ a₃ a₄ : G₀, a₁ ∈ X → a₂ ∈ X → a₃ ∈ X → a₄ ∈ X → a₁ + a₄ = a₂ + a₃ →
    c' * (Fintype.card G₀ : ℝ) ≤ ((Finset.univ.filter fun y : G₀ => ∀ z ∈ S, z ∈ α.zeroSet a₁ →
      z ∈ α.zeroSet a₂ → z ∈ α.zeroSet a₃ → z ∈ α.zeroSet a₄ → z ∈ α.zeroSet y →
        qformV φ (a₁, a₂, a₃, a₄) z = 0).card : ℝ) →
    ∀ z ∈ S', z ∈ α.zeroSet a₁ → z ∈ α.zeroSet a₂ → z ∈ α.zeroSet a₃ → z ∈ α.zeroSet a₄ →
      qformV φ (a₁, a₂, a₃, a₄) z = 0

end Defs

lemma ph4s1_isHomogeneous_append {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {r s : ℕ}
    {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} (hβ : β.IsHomogeneous) (hγ : γ.IsHomogeneous) :
    (β.append γ).IsHomogeneous := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

section Step

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {G₀ : Type} [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H] {r : ℕ}

open Classical in
/-- **One step of `Mil26.ph4step1#choose-W-chain`** ([Mil26] L1758-L1759, L1763-L1767). There are constants `C, D`
(depending on `ι`, `p`) such that for a linear system `α` of codimension `r`, `0 < c' ≤ 1` and `σ` there are a homogeneous
variety `Z` of codimension `t ≤ C (r + (σ + 4r) + log c'⁻¹)^D`, depending on `σ` only, such that for every homogeneous
`M` of codimension `σ`, every `X` and every system multilinear on `M ∩ V_x` (`x ∈ X`), the weak transitivity holds from `M`
to `M ∩ Z`. -/
theorem ph4s1_step (ι : Type) [DecidableEq ι] [Fintype ι] (p : ℕ) [Fact p.Prime] :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (H : Type) [AddCommGroup H]
        [Module (ZMod p) H] {r : ℕ} (α : LinSys p G₀ G r) (c' : ℝ), 0 < c' → c' ≤ 1 → ∀ σ : ℕ,
        ∃ (t : ℕ) (Z : MixedLinearMap p G t), Z.IsHomogeneous ∧
          (t : ℝ) ≤ C * ((r : ℝ) + ((σ + r + r + r + r : ℕ) : ℝ) + Real.log c'⁻¹) ^ D ∧
          ∀ M : MixedLinearMap p G σ, M.IsHomogeneous → ∀ (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H),
            (∀ x ∈ X, IsMultilinearOn (M.zeroSet ∩ α.zeroSet x) (φ x)) →
              TransVan α φ X c' M.zeroSet (M.append Z).zeroSet := by
  obtain ⟨C, D, hC, hD, h⟩ := lin_sys_vanishing ι p
  refine ⟨C, D, hC, hD, ?_⟩
  intro G _ _ _ G₀ _ _ _ H _ _ r α c' hc' hc'1 σ
  obtain ⟨t, Z, hZ, ht, hZv⟩ := h G G₀ r α (σ + r + r + r + r) c' hc' hc'1
  refine ⟨t, Z, hZ, ht, ?_⟩
  intro M hM X φ hφ a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄ hadd hcount z hz hz1 hz2 hz3 hz4
  set B : MixedLinearMap p G (σ + r + r + r + r) :=
    ((((M.append (linSysAt α a₁)).append (linSysAt α a₂)).append (linSysAt α a₃)).append (linSysAt α a₄)) with hB
  have hBz : B.zeroSet = M.zeroSet ∩ α.zeroSet a₁ ∩ α.zeroSet a₂ ∩ α.zeroSet a₃ ∩ α.zeroSet a₄ := by
    simp [hB, MixedLinearMap.zeroSet_append]
  have hBh : B.IsHomogeneous :=
    ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append hM
      (isHomogeneous_linSysAt α a₁)) (isHomogeneous_linSysAt α a₂)) (isHomogeneous_linSysAt α a₃))
      (isHomogeneous_linSysAt α a₄)
  have hmem : ∀ x ∈ B.zeroSet, x ∈ M.zeroSet ∧ x ∈ α.zeroSet a₁ ∧ x ∈ α.zeroSet a₂ ∧ x ∈ α.zeroSet a₃ ∧
      x ∈ α.zeroSet a₄ := by
    intro x hx
    rw [hBz] at hx
    exact ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2, hx.2⟩
  have hml : IsMultilinearOn B.zeroSet (qformV φ (a₁, a₂, a₃, a₄)) := by
    have e : ∀ (a : G₀), a ∈ X → (hx : ∀ x ∈ B.zeroSet, x ∈ M.zeroSet ∧ x ∈ α.zeroSet a) →
        IsMultilinearOn B.zeroSet (φ a) := fun a ha hx =>
      (hφ a ha).mono fun x hxB => ⟨(hx x hxB).1, (hx x hxB).2⟩
    have m1 := e a₁ h₁ fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.1⟩
    have m2 := e a₂ h₂ fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.2.1⟩
    have m3 := e a₃ h₃ fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.2.2.1⟩
    have m4 := e a₄ h₄ fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.2.2.2⟩
    exact mlonS_add (mlonS_sub (mlonS_sub m1 m2) m3) m4
  have hsub : (Finset.univ.filter fun y : G₀ => ∀ z ∈ M.zeroSet, z ∈ α.zeroSet a₁ → z ∈ α.zeroSet a₂ →
      z ∈ α.zeroSet a₃ → z ∈ α.zeroSet a₄ → z ∈ α.zeroSet y → qformV φ (a₁, a₂, a₃, a₄) z = 0) ⊆
      (Finset.univ.filter fun a : G₀ => ∀ x ∈ B.zeroSet, x ∈ α.zeroSet a →
        qformV φ (a₁, a₂, a₃, a₄) x = 0) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro x hx hxy
    obtain ⟨h0, h1, h2, h3, h4⟩ := hmem x hx
    exact hy x h0 h1 h2 h3 h4 hxy
  have hvan := hZv B hBh H (qformV φ (a₁, a₂, a₃, a₄)) hml
    (le_trans hcount (by
      have hc := Finset.card_le_card hsub
      have hc' : ((Finset.univ.filter fun y : G₀ => ∀ z ∈ M.zeroSet, z ∈ α.zeroSet a₁ → z ∈ α.zeroSet a₂ →
          z ∈ α.zeroSet a₃ → z ∈ α.zeroSet a₄ → z ∈ α.zeroSet y → qformV φ (a₁, a₂, a₃, a₄) z = 0).card : ℝ) ≤
          ((Finset.univ.filter fun a : G₀ => ∀ x ∈ B.zeroSet, x ∈ α.zeroSet a →
            qformV φ (a₁, a₂, a₃, a₄) x = 0).card : ℝ) := by exact_mod_cast hc
      convert hc'))
  rw [MixedLinearMap.zeroSet_append] at hz
  exact hvan z (by rw [hBz]; exact ⟨⟨⟨⟨hz.1, hz1⟩, hz2⟩, hz3⟩, hz4⟩) hz.2

end Step

section Chain

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {G₀ : Type} [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H] {r : ℕ}

/-- **The choice of the chain `W` in `ph4step1`** ([Mil26] L1758-L1759) with a repair of the printed text: from the steps of `ph4s1_step` there is a
sequence `W_0 = W`, `W_{n+1} = W_n ∩ Z_{n+1}` of homogeneous varieties (the printed `W_{n+1}` of `lin-sys-vanishing` is not
a subvariety of `W_n`; the chain must be nested), with the codimension recursion and the weak transitivity from `W_n` to
`W_{n+1}` for every `X` and every system multilinear on `W_n ∩ V_x`. -/
theorem ph4s1_chain {s₀ : ℕ} (C D : ℝ) (α : LinSys p G₀ G r) (c' : ℝ) (W : MixedLinearMap p G s₀)
    (hW : W.IsHomogeneous)
    (hstep : ∀ σ : ℕ, ∃ (t : ℕ) (Z : MixedLinearMap p G t), Z.IsHomogeneous ∧
      (t : ℝ) ≤ C * ((r : ℝ) + ((σ + r + r + r + r : ℕ) : ℝ) + Real.log c'⁻¹) ^ D ∧
      ∀ M : MixedLinearMap p G σ, M.IsHomogeneous → ∀ (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H),
        (∀ x ∈ X, IsMultilinearOn (M.zeroSet ∩ α.zeroSet x) (φ x)) →
          TransVan α φ X c' M.zeroSet (M.append Z).zeroSet) :
    ∃ f : ℕ → Σ s, MixedLinearMap p G s, f 0 = ⟨s₀, W⟩ ∧ ∀ n, (f n).2.IsHomogeneous ∧
      (f (n + 1)).2.zeroSet ⊆ (f n).2.zeroSet ∧
      (((f (n + 1)).1 : ℕ) : ℝ) ≤ ((f n).1 : ℝ) +
        C * ((r : ℝ) + (((f n).1 + r + r + r + r : ℕ) : ℝ) + Real.log c'⁻¹) ^ D ∧
      ∀ (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H),
        (∀ x ∈ X, IsMultilinearOn ((f n).2.zeroSet ∩ α.zeroSet x) (φ x)) →
          TransVan α φ X c' (f n).2.zeroSet (f (n + 1)).2.zeroSet := by
  choose t Z hZh hZb hZv using hstep
  let f : ℕ → Σ s, MixedLinearMap p G s := fun n =>
    Nat.rec (⟨s₀, W⟩ : Σ s, MixedLinearMap p G s) (fun _ m => ⟨m.1 + t m.1, m.2.append (Z m.1)⟩) n
  have hf0 : f 0 = ⟨s₀, W⟩ := rfl
  have hfs : ∀ n, f (n + 1) = ⟨(f n).1 + t (f n).1, (f n).2.append (Z (f n).1)⟩ := fun n => rfl
  have hhom : ∀ n, (f n).2.IsHomogeneous := by
    intro n
    induction n with
    | zero => exact hW
    | succ n ih =>
      rw [hfs]
      exact ph4s1_isHomogeneous_append ih (hZh _)
  refine ⟨f, hf0, fun n => ⟨hhom n, ?_, ?_, ?_⟩⟩
  · rw [hfs]
    show ((f n).2.append (Z (f n).1)).zeroSet ⊆ _
    rw [MixedLinearMap.zeroSet_append]
    exact Set.inter_subset_left
  · rw [hfs]
    have := hZb (f n).1
    push_cast at this ⊢
    linarith
  · intro X φ hφ
    rw [hfs]
    exact hZv (f n).1 (f n).2 (hhom n) X φ hφ

end Chain

section Bound

/-- Iterating `σ_{m+1} ≤ σ_m + C (r + (σ_m + 4r) + L)^D` gives `σ_n ≤ K (r + 1 + L)^E` (`K, E` depend on `C, D, n` only). -/
theorem ph4s1_iter_bound (C D : ℝ) (hC : 0 < C) (hD : 0 < D) (n : ℕ) :
    ∃ K E : ℝ, 0 < K ∧ 1 ≤ E ∧ ∀ (r : ℕ) (L : ℝ), 0 ≤ L → ∀ σ : ℕ → ℕ, σ 0 = r →
      (∀ m, (σ (m + 1) : ℝ) ≤ σ m + C * ((r : ℝ) + ((σ m + r + r + r + r : ℕ) : ℝ) + L) ^ D) →
        (σ n : ℝ) ≤ K * ((r : ℝ) + 1 + L) ^ E := by
  set M : ℝ := max D 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hDM : D ≤ M := le_max_left _ _
  have hA : 0 < 1 + C := by linarith
  induction n with
  | zero =>
    refine ⟨1, 1, one_pos, le_refl _, fun r L hL σ h0 _ => ?_⟩
    rw [h0, Real.rpow_one]
    simp only [one_mul]
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  | succ n ih =>
    obtain ⟨K, E, hK, hE, hbound⟩ := ih
    refine ⟨(1 + C) * (K + 5) ^ M, E * M, by positivity, ?_, fun r L hL σ h0 hrec => ?_⟩
    · nlinarith
    · have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hb1 : (1 : ℝ) ≤ (r : ℝ) + 1 + L := by linarith
      have hb0 : (0 : ℝ) ≤ (r : ℝ) + 1 + L := by linarith
      have hσn := hbound r L hL σ h0 (fun m => hrec m)
      have hσ0 : (0 : ℝ) ≤ σ n := Nat.cast_nonneg _
      have hbE : (r : ℝ) + 1 + L ≤ ((r : ℝ) + 1 + L) ^ E := by
        have := Real.rpow_le_rpow_of_exponent_le hb1 hE
        simpa using this
      have hbE1 : 1 ≤ ((r : ℝ) + 1 + L) ^ E := le_trans hb1 hbE
      set y : ℝ := σ n + 5 * r + L + 1 with hy
      have hy1 : 1 ≤ y := by rw [hy]; linarith
      have hy0 : 0 ≤ y := by linarith
      have hyle : y ≤ (K + 5) * ((r : ℝ) + 1 + L) ^ E := by
        rw [hy]
        nlinarith
      have hr := hrec n
      have hcast : (((σ n + r + r + r + r : ℕ) : ℝ)) = σ n + 4 * r := by push_cast; ring
      have hbase : (r : ℝ) + (((σ n + r + r + r + r : ℕ) : ℝ)) + L = y - 1 := by rw [hcast, hy]; ring
      rw [hbase] at hr
      have h1 : (y - 1) ^ D ≤ y ^ D := Real.rpow_le_rpow (by linarith) (by linarith) hD.le
      have h2 : y ^ D ≤ y ^ M := Real.rpow_le_rpow_of_exponent_le hy1 hDM
      have h3 : y ≤ y ^ M := by
        have := Real.rpow_le_rpow_of_exponent_le hy1 hM1
        simpa using this
      have h4 : (σ (n + 1) : ℝ) ≤ (1 + C) * y ^ M := by
        have hσy : (σ n : ℝ) ≤ y := by rw [hy]; linarith
        have := mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
        nlinarith
      have h5 : y ^ M ≤ ((K + 5) * ((r : ℝ) + 1 + L) ^ E) ^ M :=
        Real.rpow_le_rpow hy0 hyle (by linarith)
      have h6 : ((K + 5) * ((r : ℝ) + 1 + L) ^ E) ^ M = (K + 5) ^ M * ((r : ℝ) + 1 + L) ^ (E * M) := by
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hb0 _), ← Real.rpow_mul hb0]
      calc (σ (n + 1) : ℝ) ≤ (1 + C) * y ^ M := h4
        _ ≤ (1 + C) * ((K + 5) ^ M * ((r : ℝ) + 1 + L) ^ (E * M)) := by
            rw [← h6]; exact mul_le_mul_of_nonneg_left h5 hA.le
        _ = _ := by ring

end Bound

end RestrictedAPInverse.Mil26F
