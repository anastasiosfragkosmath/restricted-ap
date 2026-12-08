module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Data.Fintype.Prod
public import RestrictedAPInverse.Marton.Subgroups

/-!
# [Mil26] `invhomm`: a popular affine fibre from a covering of the graph by translates of a subspace

For `V ≤ G × H` (different `𝔽_p`-spaces `G`, `H`) there is a linear `M : G → H` with
`(x, y) ∈ V → (0, y - M x) ∈ V` (`exists_linear_shear`, any prime `p`, no `2 M` trick).  Hence if the graph of
`φ` over `D` is covered by `L` translates of `V` with `|V| ≤ |D|`, then `φ = M + ξ` on at least `|D| / L²`
points of `D` (`popular_affine`).  This replaces `Marton.exists_linear_map_two_mul`, which needs `p ≠ 2`
and `G = H`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset Classical
open scoped Pointwise

namespace RestrictedAPInverse.Marton

section weak

variable {p : ℕ} [Fact p.Prime] {G H : Type} [AddCommGroup G] [Module (ZMod p) G]
  [AddCommGroup H] [Module (ZMod p) H]

lemma exists_linear_shear (V : Submodule (ZMod p) (G × H)) :
    ∃ M : G →ₗ[ZMod p] H, ∀ x y, (x, y) ∈ V → ((0 : G), y - M x) ∈ V := by
  let π : V →ₗ[ZMod p] G := (LinearMap.fst (ZMod p) G H).comp V.subtype
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π.rangeRestrict
    (LinearMap.range_rangeRestrict π)
  let M₀ : LinearMap.range π →ₗ[ZMod p] H :=
    (LinearMap.snd (ZMod p) G H).comp (V.subtype.comp s)
  obtain ⟨M, hM⟩ := LinearMap.exists_extend M₀
  refine ⟨M, fun x y hxy => ?_⟩
  have hx : x ∈ LinearMap.range π := ⟨⟨(x, y), hxy⟩, rfl⟩
  let r : LinearMap.range π := ⟨x, hx⟩
  have h1 : ((s r : V) : G × H).1 = x := by
    have h0 : π.rangeRestrict (s r) = r := LinearMap.congr_fun hs r
    have := congrArg (fun z : LinearMap.range π => (z : G)) h0
    simpa [π] using this
  have h2 : M x = ((s r : V) : G × H).2 := by
    have := LinearMap.congr_fun hM r
    simpa [M₀] using this
  have h3 : ((x, y) : G × H) - ((s r : V) : G × H) ∈ V := V.sub_mem hxy (s r).2
  convert h3 using 1
  ext
  · simp [h1]
  · simp [h2]

/-- A graph of `φ` over `D` covered by `c + V` has a popular affine agreement. -/
theorem popular_affine [Finite G] [Finite H] (φ : G → H) (D : Finset G)
    (V : Submodule (ZMod p) (G × H)) (c : Set (G × H)) (hc : c.Finite)
    (hcov : ((D.image fun x => (x, φ x) : Finset (G × H)) : Set (G × H)) ⊆
      c + (V : Set (G × H)))
    (hV : Nat.card V ≤ D.card) (hD : D.Nonempty) :
    ∃ (M : G →ₗ[ZMod p] H) (ξ : H),
      D.card ≤ c.ncard ^ 2 * #(D.filter fun x => φ x = M x + ξ) := by
  obtain ⟨M, hM⟩ := exists_linear_shear V
  let V₀ : Submodule (ZMod p) G := V.map (LinearMap.fst (ZMod p) G H)
  let H₁ : Submodule (ZMod p) H := V.comap (LinearMap.inr (ZMod p) G H)
  have hV₀ : ∀ x, x ∈ V₀ ↔ ∃ y, (x, y) ∈ V := by
    intro x; simp [V₀, Submodule.mem_map]
  have hH₁ : ∀ y, y ∈ H₁ ↔ ((0 : G), y) ∈ V := fun y => Iff.rfl
  -- (b) |H₁| ≤ |c|
  have hinj : Nat.card (V₀ × H₁) ≤ Nat.card V := by
    refine Nat.card_le_card_of_injective
      (fun z : V₀ × H₁ => (⟨(z.1.1, M z.1.1 + z.2.1), ?_⟩ : V)) ?_
    · obtain ⟨y, hy⟩ := (hV₀ _).1 z.1.2
      have h1 := hM _ _ hy
      have h2 := (hH₁ _).1 z.2.2
      have h3 := V.add_mem (V.sub_mem hy h1) h2
      convert h3 using 1
      ext <;> simp
    · intro z z' h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have : z.1 = z'.1 := Subtype.ext h1
      refine Prod.ext this (Subtype.ext ?_)
      rw [← this] at h2
      exact add_left_cancel h2
  rw [Nat.card_prod] at hinj
  have hDV₀ : D.card ≤ c.ncard * Nat.card V₀ := by
    have hsub : ((D : Finset G) : Set G) ⊆ Prod.fst '' c + (V₀ : Set G) := by
      intro x hx
      have hx' : (x, φ x) ∈ ((D.image fun x => (x, φ x) : Finset (G × H)) : Set (G × H)) := by
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨x, hx, rfl⟩
      obtain ⟨a, ha, v, hv, hav⟩ := hcov hx'
      refine ⟨a.1, ⟨a, ha, rfl⟩, v.1, (hV₀ _).2 ⟨v.2, hv⟩, ?_⟩
      have := congrArg Prod.fst hav
      simpa using this
    have h1 := ncard_le_of_subset_add (Set.toFinite (Prod.fst '' c))
      (Set.toFinite (V₀ : Set G)) hsub
    rw [Set.ncard_coe_finset] at h1
    have h3 : (Prod.fst '' c).ncard ≤ c.ncard := Set.ncard_image_le hc
    rw [← Nat.card_coe_set_eq (V₀ : Set G)] at h1
    exact h1.trans (Nat.mul_le_mul_right _ h3)
  have hV₀pos : 0 < Nat.card V₀ := Nat.card_pos
  have hH1c : Nat.card H₁ ≤ c.ncard := by
    have : Nat.card V₀ * Nat.card H₁ ≤ Nat.card V₀ * c.ncard := by
      calc Nat.card V₀ * Nat.card H₁ ≤ Nat.card V := hinj
        _ ≤ D.card := hV
        _ ≤ c.ncard * Nat.card V₀ := hDV₀
        _ = _ := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left this hV₀pos
  -- (c) the image Ξ
  let Ξ : Finset H := D.image fun x => φ x - M x
  have hΞ : (Ξ : Set H) ⊆ ((fun i : G × H => i.2 - M i.1) '' c) + (H₁ : Set H) := by
    intro y hy
    simp only [Ξ, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : (x, φ x) ∈ ((D.image fun x => (x, φ x) : Finset (G × H)) : Set (G × H)) := by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨x, hx, rfl⟩
    obtain ⟨a, ha, v, hv, hav⟩ := hcov hx'
    refine ⟨a.2 - M a.1, ⟨a, ha, rfl⟩, v.2 - M v.1, (hH₁ _).2 (hM _ _ (by
      have : v = (v.1, v.2) := rfl
      rw [← this]; exact hv)), ?_⟩
    have e1 := congrArg Prod.fst hav
    have e2 := congrArg Prod.snd hav
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2
    show (a.2 - M a.1) + (v.2 - M v.1) = φ x - M x
    rw [← e2, ← e1, map_add]
    abel
  have hΞcard : Ξ.card ≤ c.ncard ^ 2 := by
    have h1 := ncard_le_of_subset_add (Set.toFinite _) (Set.toFinite (H₁ : Set H)) hΞ
    rw [Set.ncard_coe_finset] at h1
    have h3 : ((fun i : G × H => i.2 - M i.1) '' c).ncard ≤ c.ncard := Set.ncard_image_le hc
    rw [← Nat.card_coe_set_eq (H₁ : Set H)] at h1
    calc Ξ.card ≤ _ := h1
      _ ≤ c.ncard * c.ncard := Nat.mul_le_mul h3 hH1c
      _ = _ := (sq _).symm
  -- (d) pigeonhole
  have hΞne : Ξ.Nonempty := hD.image _
  obtain ⟨ξ, hξΞ, hmax⟩ := Finset.exists_max_image Ξ
    (fun a => #(D.filter fun x => φ x - M x = a)) hΞne
  have hfib := Finset.card_le_mul_card_image (f := fun x => φ x - M x) D
    (#(D.filter fun x => φ x - M x = ξ)) hmax
  refine ⟨M, ξ, ?_⟩
  have hfeq : (D.filter fun x => φ x - M x = ξ) = D.filter fun x => φ x = M x + ξ := by
    refine Finset.filter_congr fun x _ => ?_
    rw [sub_eq_iff_eq_add']
  rw [hfeq] at hfib
  calc D.card ≤ _ := hfib
    _ ≤ #(D.filter fun x => φ x = M x + ξ) * c.ncard ^ 2 := Nat.mul_le_mul_left _ hΞcard
    _ = _ := mul_comm _ _

end weak


end RestrictedAPInverse.Marton
