module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Group.Pointwise.Set.Card

/-!
# [GGMT2] Appendix C: the subgroups `H₀`, `H₁` and the linear map `M`

Steps of [GGMT2] Appendix C: the subgroups `H₀, H₁`, the linear map `2M`, and the cover by a graph.

For a `ZMod p`-submodule `V` of `E × E` (every additive subgroup of `E × E` is one, see
`AddSubgroup.toZModSubmodule`), `E` a finite `ZMod p`-module (e.g. `𝔽_pⁿ = Fin n → ZMod p`):

* `H₁ V = {y | (0, y) ∈ V}` and `H₀ V =` first projection of `V`;
* `card_eq_card_H₀_mul_card_H₁`: `|V| = |H₀| |H₁|`;
* `ncard_proj_le_mul`, `card_H₁_mul_ncard_proj_le`: the covering consequences;
* `exists_linear_map_two_mul`: a linear `M : E →ₗ E` with
  `V = {(x, y) | x ∈ H₀, y - 2 M x ∈ H₁}` (needs `p ≠ 2`);
* `cover_by_graph`: a set covered by `L` translates of `V` is covered by `L |H₁|` translates of
  the graph `{(x, 2 M x)}`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open scoped Pointwise

namespace RestrictedAPInverse.Marton

variable {p : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod p) E]

/-- `H₁ = {y | (0, y) ∈ V}`. -/
def H₁ (V : Submodule (ZMod p) (E × E)) : Submodule (ZMod p) E :=
  V.comap (LinearMap.inr (ZMod p) E E)

/-- `H₀ = {x | ∃ y, (x, y) ∈ V}`, the first projection of `V`. -/
def H₀ (V : Submodule (ZMod p) (E × E)) : Submodule (ZMod p) E :=
  V.map (LinearMap.fst (ZMod p) E E)

lemma mem_H₁ {V : Submodule (ZMod p) (E × E)} {y : E} : y ∈ H₁ V ↔ ((0 : E), y) ∈ V := Iff.rfl

lemma mem_H₀ {V : Submodule (ZMod p) (E × E)} {x : E} : x ∈ H₀ V ↔ ∃ y, (x, y) ∈ V := by
  simp [H₀, Submodule.mem_map]

/-- **`|H| = |H₀| |H₁|`.** -/
theorem card_eq_card_H₀_mul_card_H₁ [Finite E] (V : Submodule (ZMod p) (E × E)) :
    Nat.card V = Nat.card (H₀ V) * Nat.card (H₁ V) := by
  let f : V →+ E := (AddMonoidHom.fst E E).comp V.toAddSubgroup.subtype
  have h := AddSubgroup.card_ker_mul_card_range f
  have e1 : Nat.card f.ker = Nat.card (H₁ V) := by
    refine Nat.card_congr
      { toFun := fun z => ⟨(z.1.1).2, ?_⟩
        invFun := fun y => ⟨⟨((0 : E), y.1), y.2⟩, rfl⟩
        left_inv := ?_
        right_inv := fun y => rfl }
    · have hz : (z.1.1).1 = 0 := z.2
      rw [mem_H₁]
      have e : ((0 : E), (z.1.1).2) = z.1.1 := Prod.ext hz.symm rfl
      rw [e]
      exact z.1.2
    · rintro ⟨⟨⟨a, b⟩, hv⟩, hk⟩
      have hz : a = 0 := hk
      subst hz
      rfl
  have e2 : Nat.card f.range = Nat.card (H₀ V) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [mem_H₀]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hv⟩, rfl⟩
      exact ⟨b, hv⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  rw [e1, e2] at h
  rw [← h, mul_comm]

/-- A set covered by `c + T` has at most `|c| |T|` elements. -/
lemma ncard_le_of_subset_add {G : Type*} [AddCommGroup G] {S c T : Set G} (hc : c.Finite)
    (hT : T.Finite) (h : S ⊆ c + T) : S.ncard ≤ c.ncard * T.ncard := by
  have h1 : (c + T).ncard ≤ c.ncard * T.ncard := by
    rw [← Set.image2_add]
    exact Set.ncard_image2_le hc hT
  exact (Set.ncard_le_ncard h (hc.add hT)).trans h1

/-- Covering by translates of `V` pushes to a covering by translates of `H₀`. -/
lemma image_fst_subset_add_H₀ {V : Submodule (ZMod p) (E × E)} {Γ c : Set (E × E)}
    (h : Γ ⊆ c + (V : Set (E × E))) :
    Prod.fst '' Γ ⊆ Prod.fst '' c + (H₀ V : Set E) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, ha, v, hv, rfl⟩ := h hz
  refine ⟨a.1, ⟨a, ha, rfl⟩, v.1, ?_, rfl⟩
  exact (mem_H₀).2 ⟨v.2, hv⟩

/-- If `Γ` is covered by `|c|` translates of `V`, its projection `H'` is covered by `|c|`
translates of `H₀`, hence `|H'| ≤ |c| |H₀|` (i.e. `|H₀| ≥ |H'|/K`). -/
theorem ncard_proj_le_mul [Finite E] {V : Submodule (ZMod p) (E × E)} {Γ c : Set (E × E)}
    (h : Γ ⊆ c + (V : Set (E × E))) :
    (Prod.fst '' Γ).ncard ≤ c.ncard * Nat.card (H₀ V) := by
  have h2 := ncard_le_of_subset_add (Set.toFinite (Prod.fst '' c)) (Set.toFinite (H₀ V : Set E))
    (image_fst_subset_add_H₀ h)
  have h3 : (Prod.fst '' c).ncard ≤ c.ncard := Set.ncard_image_le (Set.toFinite c)
  rw [← Nat.card_coe_set_eq (H₀ V : Set E)] at h2
  exact h2.trans (Nat.mul_le_mul_right _ h3)

/-- `|H₁| = |H|/|H₀| ≤ |H| K / |H'|`, in the form `|H₁| |H'| ≤ |H| K`. -/
theorem card_H₁_mul_ncard_proj_le [Finite E] {V : Submodule (ZMod p) (E × E)}
    {Γ c : Set (E × E)} (h : Γ ⊆ c + (V : Set (E × E))) :
    Nat.card (H₁ V) * (Prod.fst '' Γ).ncard ≤ Nat.card V * c.ncard := by
  calc Nat.card (H₁ V) * (Prod.fst '' Γ).ncard
      ≤ Nat.card (H₁ V) * (c.ncard * Nat.card (H₀ V)) :=
        Nat.mul_le_mul_left _ (ncard_proj_le_mul h)
    _ = Nat.card V * c.ncard := by
        rw [card_eq_card_H₀_mul_card_H₁]; ring

/-- `2 ≠ 0` in `ZMod p` for odd `p`. -/
lemma two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h'
  exact hp this

/-- **Linear map `M`**: `V = {(x, y) | x ∈ H₀, y - 2 M x ∈ H₁}` for some linear `M : E → E`
(a complement of `0 × H₁` in `V` gives `M₀ = 2M` on `H₀`; extend it, and halve, `p` odd). -/
theorem exists_linear_map_two_mul (hp : p ≠ 2) (V : Submodule (ZMod p) (E × E)) :
    ∃ M : E →ₗ[ZMod p] E, ∀ x y, (x, y) ∈ V ↔ x ∈ H₀ V ∧ y - (2 : ZMod p) • M x ∈ H₁ V := by
  let f : V →ₗ[ZMod p] H₀ V :=
    LinearMap.codRestrict (H₀ V) ((LinearMap.fst (ZMod p) E E).comp V.subtype)
      (fun v => (mem_H₀).2 ⟨v.1.2, v.2⟩)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := (mem_H₀).1 x.2
    exact ⟨⟨(x.1, y), hy⟩, Subtype.ext rfl⟩
  have : Module.Free (ZMod p) (H₀ V) := Module.Free.of_divisionRing (ZMod p) (H₀ V)
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  let M₀ : H₀ V →ₗ[ZMod p] E := ((LinearMap.snd (ZMod p) E E).comp V.subtype).comp s
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (K := ZMod p) (p := H₀ V) M₀
  have hinv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ (two_ne_zero_zmod hp)
  refine ⟨(2 : ZMod p)⁻¹ • g, ?_⟩
  have hM : ∀ x, (2 : ZMod p) • ((2 : ZMod p)⁻¹ • g) x = g x := by
    intro x
    simp only [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (two_ne_zero_zmod hp), one_smul]
  -- key facts about the section
  have key : ∀ x : H₀ V, ((s x : V) : E × E).1 = x.1 ∧ ((s x : V) : E × E).2 = g x.1 := by
    intro x
    refine ⟨?_, ?_⟩
    · have := congrArg Subtype.val (LinearMap.congr_fun hs x)
      simpa [f] using this
    · have := LinearMap.congr_fun hg x
      simpa [M₀] using this.symm
  intro x y
  simp only [hM]
  constructor
  · intro hxy
    have hx : x ∈ H₀ V := (mem_H₀).2 ⟨y, hxy⟩
    refine ⟨hx, ?_⟩
    obtain ⟨k1, k2⟩ := key ⟨x, hx⟩
    have hv := (s ⟨x, hx⟩).2
    have : (x, y) - ((s ⟨x, hx⟩ : V) : E × E) ∈ V := V.sub_mem hxy hv
    rw [mem_H₁]
    have e : (x, y) - ((s ⟨x, hx⟩ : V) : E × E) = ((0 : E), y - g x) := by
      ext
      · simp [k1]
      · simp [k2]
    rwa [e] at this
  · rintro ⟨hx, hy⟩
    obtain ⟨k1, k2⟩ := key ⟨x, hx⟩
    have hv := (s ⟨x, hx⟩).2
    have e : (x, y) = ((s ⟨x, hx⟩ : V) : E × E) + ((0 : E), y - g x) := by
      ext
      · simp [k1]
      · simp [k2]
    rw [e]
    exact V.add_mem hv hy

/-- The graph `{(x, 2 M x) | x ∈ E}`. -/
def graph2 (M : E →ₗ[ZMod p] E) : Set (E × E) :=
  Set.range fun x => (x, (2 : ZMod p) • M x)

/-- **`V` is covered by `|H₁|` translates of the graph of `2M`**, and hence a set covered by
`L` translates of `V` is covered by `L |H₁|` translates of the graph. -/
theorem cover_by_graph [Finite E] {V : Submodule (ZMod p) (E × E)} {M : E →ₗ[ZMod p] E}
    (hM : ∀ x y, (x, y) ∈ V ↔ x ∈ H₀ V ∧ y - (2 : ZMod p) • M x ∈ H₁ V)
    {S c : Set (E × E)} (h : S ⊆ c + (V : Set (E × E))) :
    ∃ c' : Set (E × E), c'.ncard ≤ c.ncard * Nat.card (H₁ V) ∧ S ⊆ c' + graph2 M := by
  let c₁ : Set (E × E) := (fun y => ((0 : E), y)) '' (H₁ V : Set E)
  refine ⟨c + c₁, ?_, ?_⟩
  · have h1 : c₁.ncard ≤ Nat.card (H₁ V) := by
      exact (Set.ncard_image_le (Set.toFinite _)).trans
        (le_of_eq (Nat.card_coe_set_eq (H₁ V : Set E)).symm)
    have h2 : (c + c₁).ncard ≤ c.ncard * c₁.ncard := by
      rw [← Set.image2_add]
      exact Set.ncard_image2_le (Set.toFinite c) (Set.toFinite c₁)
    exact h2.trans (Nat.mul_le_mul_left _ h1)
  · intro z hz
    obtain ⟨a, ha, v, hv, rfl⟩ := h hz
    obtain ⟨hx, hy⟩ := (hM v.1 v.2).1 hv
    refine ⟨a + ((0 : E), v.2 - (2 : ZMod p) • M v.1), ⟨a, ha, _, ⟨_, hy, rfl⟩, rfl⟩,
      (v.1, (2 : ZMod p) • M v.1), ⟨v.1, rfl⟩, ?_⟩
    ext <;> simp [add_assoc]

end RestrictedAPInverse.Marton
