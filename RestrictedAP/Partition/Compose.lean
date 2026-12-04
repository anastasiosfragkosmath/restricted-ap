module

public import RestrictedAP.Comb.Embedding
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Assembling a partition from partitions of each coset

If `v` are combinatorial directions and, for every base point `a`, the parameter space `𝔽_p^h`
is partitioned into combinatorial parts on which `P_ℓ ∘ φ_{a,v}` is constant, then `𝔽_p^n` is
partitioned into combinatorial parts on which each `P_ℓ` is constant (Step 4 of Theorem 4.5).
-/

@[expose] public section

open MvPolynomial

namespace RestrictedAP.Partition

variable {p n h : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem mem_range_affineCombMap_iff (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p)
    (x : Fin n → ZMod p) :
    x ∈ Set.range (affineCombMap a v) ↔ x - a ∈ Submodule.span (ZMod p) (Set.range v) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [affineCombMap]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simp [affineCombMap, ht]⟩

/-- Step 4 of Theorem 4.5: composing the partitions of the cosets of `span v`. -/
theorem exists_partition_of_cosets {R : ℕ} (v : Fin h → Fin n → ZMod p) (hv : IsCombDirections v)
    (P : Fin R → MvPolynomial (Fin n) (ZMod p)) (r : ℝ)
    (hIH : ∀ a : Fin n → ZMod p, ∃ (ι : Type) (dim : ι → ℕ) (b : ι → Fin h → ZMod p)
      (w : ∀ c, Fin (dim c) → Fin h → ZMod p),
        (∀ c, IsCombDirections (w c)) ∧
        (∀ s, ∃! c, s ∈ Set.range (affineCombMap (b c) (w c))) ∧
        (∀ c, r ≤ dim c) ∧
        ∀ c ℓ t t', eval (affineCombMap a v (affineCombMap (b c) (w c) t)) (P ℓ) =
          eval (affineCombMap a v (affineCombMap (b c) (w c) t')) (P ℓ)) :
    ∃ (ι : Type) (dim : ι → ℕ) (a : ι → Fin n → ZMod p)
        (v' : ∀ c, Fin (dim c) → Fin n → ZMod p),
      (∀ c, IsCombDirections (v' c)) ∧
      (∀ x : Fin n → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v' c))) ∧
      (∀ c, r ≤ dim c) ∧
      ∀ c ℓ t t', eval (affineCombMap (a c) (v' c) t) (P ℓ) =
        eval (affineCombMap (a c) (v' c) t') (P ℓ) := by
  choose ι dim b w hw hpart hdim hconst using hIH
  set W : Submodule (ZMod p) (Fin n → ZMod p) := Submodule.span (ZMod p) (Set.range v) with hW
  have hrep : ∀ q : (Fin n → ZMod p) ⧸ W, ∃ a, Submodule.Quotient.mk a = q :=
    fun q => Submodule.Quotient.mk_surjective W q
  choose rep hrep using hrep
  have hmk : ∀ x a : Fin n → ZMod p, Submodule.Quotient.mk (p := W) x = Submodule.Quotient.mk a ↔
      x ∈ Set.range (affineCombMap a v) := by
    intro x a
    rw [mem_range_affineCombMap_iff, Submodule.Quotient.eq]
  have hcomp : ∀ (q : (Fin n → ZMod p) ⧸ W) (c : ι (rep q)),
      affineCombMap (rep q) v ∘ affineCombMap (b (rep q) c) (w (rep q) c) =
        affineCombMap (affineCombMap (rep q) v (b (rep q) c))
          (compDirections (w (rep q) c) v) := fun q c =>
    affineCombMap_comp_eq _ _ _ _
  refine ⟨Σ q : (Fin n → ZMod p) ⧸ W, ι (rep q), fun c => dim (rep c.1) c.2,
    fun c => affineCombMap (rep c.1) v (b (rep c.1) c.2),
    fun c => compDirections (w (rep c.1) c.2) v, ?_, ?_, ?_, ?_⟩
  · intro c
    exact hv.compDirections (hw _ _)
  · intro x
    have hmem : ∀ (q : (Fin n → ZMod p) ⧸ W) (c : ι (rep q)),
        x ∈ Set.range (affineCombMap (affineCombMap (rep q) v (b (rep q) c))
          (compDirections (w (rep q) c) v)) ↔
        ∃ s, affineCombMap (rep q) v s = x ∧
          s ∈ Set.range (affineCombMap (b (rep q) c) (w (rep q) c)) := by
      intro q c
      rw [← hcomp]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨_, hu, u, rfl⟩
      · rintro ⟨s, hs, u, rfl⟩
        exact ⟨u, hs⟩
    obtain ⟨t, ht⟩ : ∃ t, affineCombMap (rep (Submodule.Quotient.mk x)) v t = x := by
      have := (hmk x (rep (Submodule.Quotient.mk x))).1 (hrep _).symm
      exact this
    obtain ⟨c, hc, hcu⟩ := hpart (rep (Submodule.Quotient.mk x)) t
    refine ⟨⟨Submodule.Quotient.mk x, c⟩, (hmem _ _).2 ⟨t, ht, hc⟩, ?_⟩
    rintro ⟨q', c'⟩ hx
    obtain ⟨s, hs, hsr⟩ := (hmem q' c').1 hx
    have hq : q' = Submodule.Quotient.mk x := by
      rw [← hrep q']
      exact ((hmk x (rep q')).2 ⟨s, hs⟩).symm
    subst hq
    have hst : s = t := by
      refine hv.affineCombMap_injective (rep (Submodule.Quotient.mk x)) ?_
      rw [hs, ht]
    subst hst
    have := hcu c' hsr
    subst this
    rfl
  · intro c
    exact hdim _ _
  · intro c ℓ t t'
    have := hconst (rep c.1) c.2 ℓ t t'
    rw [← hcomp c.1 c.2] at *
    simpa using this

end RestrictedAP.Partition
