module

public import RestrictedKAP.PIT.Thm14S4TDict

/-!
# (S4): the bridge to the crossing lemma (`RanCross.crossing_four_box`) in the dual language

`crossing_four_box` is stated for forms `(∀ i, G i) → ZMod p` on a family `G : Fin 4 → Type`
(`IsFormOn`, `CutRankLE`, `PartitionRankOffCutLE`).  Here it is restated for bilinear forms on four
spaces `X₁, …, X₄` and a box `M` (`cross12`, no `sorry`):

if `∑_{e ∈ E₂} A_e(x₁,x₂) B_e(x₃,x₄) = ∑_{e ∈ E₃} A_e(x₁,x₃) B_e(x₂,x₄) + ∑_{e ∈ E₄} A_e(x₁,x₄) B_e(x₂,x₃)`
for `x ∈ M`, then the left side vanishes on a sub-box `N ≤ M`, every side of codimension
`≤ Cx (1 + |E₂| + |E₃| + |E₄|)` in `M`; `Cx` depends on `p` only.

Bridge: the constant family `G i = E = X₁ × X₂ × X₃ × X₄`; the forms are composed with
`P_i = π_i ∘ pr_i : E → M_i` (`π_i` a linear projection of `X_i` onto `M_i`), so that the relation
(which is assumed on `M` only) holds on all of `E⁴`; the box `Y` of the crossing lemma is pulled
back to `X_i` by the coordinate embeddings.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S4T
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
  RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4

section Forms

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)]

/-- A bilinear form in two different slots is a form on the pair. -/
theorem isFormOn_pair {i j : Fin d} (hij : i ≠ j) (q : G i →ₗ[ZMod p] G j →ₗ[ZMod p] ZMod p) :
    IsFormOn p {i, j} (fun x : ∀ i, G i => q (x i) (x j)) := by
  refine ⟨fun x y h => ?_, fun k hk x a b => ?_⟩
  · show q (x i) (x j) = q (y i) (y j)
    rw [h i (by simp), h j (by simp)]
  · obtain rfl | rfl : k = i ∨ k = j := by simpa using hk
    · simp only [Function.update_self, Function.update_of_ne hij.symm, map_add,
        LinearMap.add_apply]
    · simp only [Function.update_self, Function.update_of_ne hij, map_add]

/-- A sum of products of forms on `I` and on `Iᶜ` is a form on all slots. -/
theorem isFormOn_univ_cut {κ : Type} [Fintype κ] {I : Finset (Fin d)}
    (β γ : κ → (∀ i, G i) → ZMod p) (hβ : ∀ j, IsFormOn p I (β j))
    (hγ : ∀ j, IsFormOn p Iᶜ (γ j)) :
    IsFormOn p Finset.univ (fun x => ∑ j, β j x * γ j x) := by
  refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ I
    · have e : ∀ v : G i, γ j (Function.update x i v) = γ j x := fun v =>
        (hγ j).1 _ _ fun k hk => by
          have : k ≠ i := by rintro rfl; exact (Finset.mem_compl.1 hk) hi
          rw [Function.update_of_ne this]
      rw [e, e, e, (hβ j).2 i hi]
      ring
    · have e : ∀ v : G i, β j (Function.update x i v) = β j x := fun v =>
        (hβ j).1 _ _ fun k hk => by
          have : k ≠ i := by rintro rfl; exact hi hk
          rw [Function.update_of_ne this]
      rw [e, e, e, (hγ j).2 i (Finset.mem_compl.2 hi)]
      ring

end Forms

section Cross

variable {p : ℕ} [Fact p.Prime]

/-- **The crossing lemma at arity four, dual language** (cut `12|34`).  See the file
docstring. -/
theorem cross12 (hp : 3 ≤ p) : ∃ Cx : ℕ,
    ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module (ZMod p) X1] [FiniteDimensional (ZMod p) X1]
      [AddCommGroup X2] [Module (ZMod p) X2] [FiniteDimensional (ZMod p) X2]
      [AddCommGroup X3] [Module (ZMod p) X3] [FiniteDimensional (ZMod p) X3]
      [AddCommGroup X4] [Module (ZMod p) X4] [FiniteDimensional (ZMod p) X4]
      (M : Box4 (ZMod p) X1 X2 X3 X4) (E2 E3 E4 : Type) [Fintype E2] [Fintype E3] [Fintype E4]
      (A2 : E2 → Bil (ZMod p) X1 X2) (B2 : E2 → Bil (ZMod p) X3 X4)
      (A3 : E3 → Bil (ZMod p) X1 X3) (B3 : E3 → Bil (ZMod p) X2 X4)
      (A4 : E4 → Bil (ZMod p) X1 X4) (B4 : E4 → Bil (ZMod p) X2 X3),
      (∀ x1 ∈ M.s1, ∀ x2 ∈ M.s2, ∀ x3 ∈ M.s3, ∀ x4 ∈ M.s4,
        ∑ e, A2 e x1 x2 * B2 e x3 x4 =
          ∑ e, A3 e x1 x3 * B3 e x2 x4 + ∑ e, A4 e x1 x4 * B4 e x2 x3) →
      ∃ N : Box4 (ZMod p) X1 X2 X3 X4, N.le M ∧
        (cdim M.s1 N.s1 ≤ Cx * (1 + Fintype.card E2 + Fintype.card E3 + Fintype.card E4) ∧
          cdim M.s2 N.s2 ≤ Cx * (1 + Fintype.card E2 + Fintype.card E3 + Fintype.card E4) ∧
          cdim M.s3 N.s3 ≤ Cx * (1 + Fintype.card E2 + Fintype.card E3 + Fintype.card E4) ∧
          cdim M.s4 N.s4 ≤ Cx * (1 + Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) ∧
        ∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
          ∑ e, A2 e x1 x2 * B2 e x3 x4 = 0 := by
  classical
  obtain ⟨C, hC, hB⟩ := RestrictedKAP.PIT.RanSteps.Cross.crossing_four_box p hp
  refine ⟨⌈C⌉₊, ?_⟩
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ M E2 E3 E4 _ _ _ A2 B2 A3 B3 A4 B4 h
  let E : Type := X1 × X2 × X3 × X4
  haveI : Finite E := Module.finite_of_finite (ZMod p)
  letI : Fintype E := Fintype.ofFinite E
  obtain ⟨π1, hπ1, hπ1'⟩ := exists_proj' M.s1
  obtain ⟨π2, hπ2, hπ2'⟩ := exists_proj' M.s2
  obtain ⟨π3, hπ3, hπ3'⟩ := exists_proj' M.s3
  obtain ⟨π4, hπ4, hπ4'⟩ := exists_proj' M.s4
  let P1 : E →ₗ[ZMod p] X1 := π1 ∘ₗ LinearMap.fst (ZMod p) X1 (X2 × X3 × X4)
  let P2 : E →ₗ[ZMod p] X2 := π2 ∘ₗ LinearMap.fst (ZMod p) X2 (X3 × X4) ∘ₗ
    LinearMap.snd (ZMod p) X1 (X2 × X3 × X4)
  let P3 : E →ₗ[ZMod p] X3 := π3 ∘ₗ LinearMap.fst (ZMod p) X3 X4 ∘ₗ
    LinearMap.snd (ZMod p) X2 (X3 × X4) ∘ₗ LinearMap.snd (ZMod p) X1 (X2 × X3 × X4)
  let P4 : E →ₗ[ZMod p] X4 := π4 ∘ₗ LinearMap.snd (ZMod p) X3 X4 ∘ₗ
    LinearMap.snd (ZMod p) X2 (X3 × X4) ∘ₗ LinearMap.snd (ZMod p) X1 (X2 × X3 × X4)
  let ι1 : X1 →ₗ[ZMod p] E := LinearMap.inl (ZMod p) X1 (X2 × X3 × X4)
  let ι2 : X2 →ₗ[ZMod p] E := LinearMap.inr (ZMod p) X1 (X2 × X3 × X4) ∘ₗ
    LinearMap.inl (ZMod p) X2 (X3 × X4)
  let ι3 : X3 →ₗ[ZMod p] E := LinearMap.inr (ZMod p) X1 (X2 × X3 × X4) ∘ₗ
    LinearMap.inr (ZMod p) X2 (X3 × X4) ∘ₗ LinearMap.inl (ZMod p) X3 X4
  let ι4 : X4 →ₗ[ZMod p] E := LinearMap.inr (ZMod p) X1 (X2 × X3 × X4) ∘ₗ
    LinearMap.inr (ZMod p) X2 (X3 × X4) ∘ₗ LinearMap.inr (ZMod p) X3 X4
  have hP1 : ∀ x, P1 (ι1 x) = π1 x := fun x => rfl
  have hP2 : ∀ x, P2 (ι2 x) = π2 x := fun x => rfl
  have hP3 : ∀ x, P3 (ι3 x) = π3 x := fun x => rfl
  have hP4 : ∀ x, P4 (ι4 x) = π4 x := fun x => rfl
  let G : Fin 4 → Type := fun _ => E
  let β2 : E2 → (Fin 4 → E) → ZMod p := fun e x => A2 e (P1 (x 0)) (P2 (x 1))
  let γ2 : E2 → (Fin 4 → E) → ZMod p := fun e x => B2 e (P3 (x 2)) (P4 (x 3))
  let β3 : E3 → (Fin 4 → E) → ZMod p := fun e x => A3 e (P1 (x 0)) (P3 (x 2))
  let γ3 : E3 → (Fin 4 → E) → ZMod p := fun e x => B3 e (P2 (x 1)) (P4 (x 3))
  let β4 : E4 → (Fin 4 → E) → ZMod p := fun e x => A4 e (P1 (x 0)) (P4 (x 3))
  let γ4 : E4 → (Fin 4 → E) → ZMod p := fun e x => B4 e (P2 (x 1)) (P3 (x 2))
  let α : (Fin 4 → E) → ZMod p := fun x => ∑ e, β2 e x * γ2 e x
  have hrel : ∀ x, α x = ∑ e, β3 e x * γ3 e x + ∑ e, β4 e x * γ4 e x := fun x =>
    h _ (hπ1 _) _ (hπ2 _) _ (hπ3 _) _ (hπ4 _)
  have c01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  have c02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
  have c03 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  have fβ2 : ∀ e, IsFormOn p ({0, 1} : Finset (Fin 4)) (β2 e) := fun e =>
    isFormOn_pair (G := G) (i := 0) (j := 1) (by decide) ((A2 e).compl₁₂ P1 P2)
  have fγ2 : ∀ e, IsFormOn p ({0, 1} : Finset (Fin 4))ᶜ (γ2 e) := fun e => by
    rw [c01]
    exact isFormOn_pair (G := G) (i := 2) (j := 3) (by decide) ((B2 e).compl₁₂ P3 P4)
  have fβ3 : ∀ e, IsFormOn p ({0, 2} : Finset (Fin 4)) (β3 e) := fun e =>
    isFormOn_pair (G := G) (i := 0) (j := 2) (by decide) ((A3 e).compl₁₂ P1 P3)
  have fγ3 : ∀ e, IsFormOn p ({0, 2} : Finset (Fin 4))ᶜ (γ3 e) := fun e => by
    rw [c02]
    exact isFormOn_pair (G := G) (i := 1) (j := 3) (by decide) ((B3 e).compl₁₂ P2 P4)
  have fβ4 : ∀ e, IsFormOn p ({0, 3} : Finset (Fin 4)) (β4 e) := fun e =>
    isFormOn_pair (G := G) (i := 0) (j := 3) (by decide) ((A4 e).compl₁₂ P1 P4)
  have fγ4 : ∀ e, IsFormOn p ({0, 3} : Finset (Fin 4))ᶜ (γ4 e) := fun e => by
    rw [c03]
    exact isFormOn_pair (G := G) (i := 1) (j := 2) (by decide) ((B4 e).compl₁₂ P2 P3)
  have hα : IsFormOn p (Finset.univ : Finset (Fin 4)) α := isFormOn_univ_cut (G := G) β2 γ2 fβ2 fγ2
  let e2 : Fin (Fintype.card E2) ≃ E2 := (Fintype.equivFin E2).symm
  let e34 : Fin (Fintype.card (E3 ⊕ E4)) ≃ E3 ⊕ E4 := (Fintype.equivFin (E3 ⊕ E4)).symm
  have hcut : CutRankLE p ({0, 1} : Finset (Fin 4)) α (Fintype.card E2) :=
    ⟨Fintype.card E2, le_rfl, fun j => β2 (e2 j), fun j => γ2 (e2 j),
      fun j => ⟨fβ2 _, fγ2 _⟩, fun x => (Equiv.sum_comp e2 fun e => β2 e x * γ2 e x).symm⟩
  have hoff : PartitionRankOffCutLE p ({0, 1} : Finset (Fin 4)) α
      (Fintype.card E3 + Fintype.card E4) := by
    refine ⟨Fintype.card (E3 ⊕ E4), by simp [Fintype.card_sum],
      fun j => Sum.elim (fun _ => {0, 2}) (fun _ => {0, 3}) (e34 j),
      fun j => Sum.elim β3 β4 (e34 j), fun j => Sum.elim γ3 γ4 (e34 j), fun j => ?_, fun x => ?_⟩
    · have hd : ∀ s : E3 ⊕ E4,
          (Sum.elim (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => {0, 3}) s).Nonempty ∧
          (Sum.elim (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => {0, 3}) s)ᶜ.Nonempty ∧
          Sum.elim (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => {0, 3}) s ≠ {0, 1} ∧
          Sum.elim (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => {0, 3}) s ≠ {0, 1}ᶜ ∧
          IsFormOn p (Sum.elim (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => {0, 3}) s)
            (Sum.elim β3 β4 s) ∧
          IsFormOn p (Sum.elim (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ => {0, 3}) s)ᶜ
            (Sum.elim γ3 γ4 s) := by
        rintro (e | e)
        · refine ⟨?_, ?_, ?_, ?_, fβ3 e, fγ3 e⟩ <;> simp only [Sum.elim_inl] <;> decide
        · refine ⟨?_, ?_, ?_, ?_, fβ4 e, fγ4 e⟩ <;> simp only [Sum.elim_inr] <;> decide
      exact hd (e34 j)
    · rw [hrel x, Equiv.sum_comp e34 fun s => Sum.elim β3 β4 s x * Sum.elim γ3 γ4 s x,
        Fintype.sum_sum_type]
      rfl
  obtain ⟨Y, hv, hcd⟩ := hB G α hα {0, 1} (by decide) (by decide) (Fintype.card E2)
    (Fintype.card E3 + Fintype.card E4) hcut hoff
  have hcd' : ∀ i, cdim ⊤ (Y i) ≤
      ⌈C⌉₊ * (1 + Fintype.card E2 + Fintype.card E3 + Fintype.card E4) := by
    intro i
    have h1 := hcd i
    have h2 : (C : ℝ) ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h3 : (cdim ⊤ (Y i) : ℝ) ≤
        (⌈C⌉₊ : ℝ) * (1 + Fintype.card E2 + (Fintype.card E3 + Fintype.card E4 : ℕ)) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h4 : (cdim ⊤ (Y i) : ℝ) ≤
        ((⌈C⌉₊ * (1 + Fintype.card E2 + Fintype.card E3 + Fintype.card E4) : ℕ) : ℝ) := by
      push_cast at h3 ⊢
      linarith
    exact_mod_cast h4
  have hside : ∀ {X : Type} [AddCommGroup X] [Module (ZMod p) X] [FiniteDimensional (ZMod p) X]
      (V : Submodule (ZMod p) X) (ι : X →ₗ[ZMod p] E) (W : Submodule (ZMod p) E),
      cdim V (V ⊓ W.comap ι) ≤ cdim ⊤ W := by
    intro X _ _ _ V ι W
    rw [cdim_inf_self', ← cdim_map_eq]
    exact cdim_mono_left le_top W
  refine ⟨⟨M.s1 ⊓ (Y 0).comap ι1, M.s2 ⊓ (Y 1).comap ι2, M.s3 ⊓ (Y 2).comap ι3,
    M.s4 ⊓ (Y 3).comap ι4⟩, ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩,
    ⟨(hside _ _ _).trans (hcd' 0), (hside _ _ _).trans (hcd' 1), (hside _ _ _).trans (hcd' 2),
      (hside _ _ _).trans (hcd' 3)⟩, fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_⟩
  have key := hv ![ι1 x1, ι2 x2, ι3 x3, ι4 x4] (fun i => by
    fin_cases i
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h4.2)
  have k : α ![ι1 x1, ι2 x2, ι3 x3, ι4 x4] = ∑ e, A2 e x1 x2 * B2 e x3 x4 := by
    show ∑ e, A2 e (P1 (ι1 x1)) (P2 (ι2 x2)) * B2 e (P3 (ι3 x3)) (P4 (ι4 x4)) = _
    rw [hP1, hP2, hP3, hP4, hπ1' x1 h1.1, hπ2' x2 h2.1, hπ3' x3 h3.1, hπ4' x4 h4.1]
  rw [← k]
  exact key

end Cross

end RestrictedKAP.PIT.Thm14.S4T
