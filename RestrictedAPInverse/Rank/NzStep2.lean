module

public import RestrictedAPInverse.Rank.NzStep

/-!
# `nonzeroConn`: density of `S_0` and extension to `S` (continuation of `NzStep`)
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

section Step2

variable {J : Finset ι} {a : ∀ i, G i} {i₀ : ι} {ρ : (∀ i, G i) → ZMod p} {I : Fin r → Finset ι}
  {γ : Fin r → (∀ i, G i) → ZMod p}

/-- `S_0 = {x' : γ_i(x') = 0 for i ∉ R}` has at least `p^{-(k-1)r}|G_{[k-1]}|` points (`basicDensityL`, [LukaRank]
L382), when `S ≠ ∅` (so that `S_0 ≠ ∅`). -/
theorem card_Szero_ge (hi₀ : i₀ ∈ J) (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hne : (Sset J a ρ γ).Nonempty) :
    ((p : ℝ) ^ ((J.card - 1) * r))⁻¹ * (slab (J.erase i₀) a).card ≤
      (((slab (J.erase i₀) a).filter fun u => ∀ i, i ∉ depSet I i₀ → γ i u = 0).card : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := hne
  set R := depSet I i₀ with hR
  set x₀ := Function.update s₀ i₀ (a i₀) with hx₀
  have hx₀slab : x₀ ∈ slab (J.erase i₀) a := by
    rw [mem_slab]
    intro j hj
    by_cases hji : j = i₀
    · subst hji; simp [hx₀]
    · have : j ∉ J := fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
      rw [hx₀, Function.update_of_ne hji]
      exact mem_slab.1 hs₀.1 j this
  let β : (∀ i, G i) → (Fin r → ZMod p) := fun y i => if i ∈ R then 0 else γ i y
  have hβ : IsMultiaffine β := by
    refine isMultiaffine_pi fun i => ?_
    intro d y u v w
    by_cases hi : i ∈ R
    · simp [β, hi]
    · simp only [β, hi, if_false]
      exact isMultiaffine_of_isFormOn (hγ i) d y u v w
  have hβ0 : β x₀ = 0 := by
    funext i
    by_cases hi : i ∈ R
    · simp [β, hi]
    · have hi' : i₀ ∉ I i := by simpa [hR, depSet] using hi
      have : γ i x₀ = γ i s₀ := isFormOn_update_notMem (hγ i) hi' s₀ _
      simp [β, hi, this, hs₀.2.1 i]
  have hH : Module.finrank (ZMod p) (Fin r → ZMod p) ≤ r := by simp
  have key := basicDensity_slab_real β hβ hH hβ0 (J.erase i₀)
  have hslab : slab (J.erase i₀) x₀ = slab (J.erase i₀) a := by
    ext y
    simp only [mem_slab]
    exact forall_congr' fun j => imp_congr_right fun hj => by rw [mem_slab.1 hx₀slab j hj]
  rw [hslab, Finset.card_erase_of_mem hi₀] at key
  refine key.trans ?_
  refine Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)
  simp only [mem_filter] at hy ⊢
  refine ⟨hy.1, fun i hi => ?_⟩
  have := congrFun hy.2.1 i
  simpa [β, hi] using this

/-- **Extension to `S`** ([LukaRank] L384): every `x ∈ S` is joined inside `S` by at most `k`
single-coordinate moves to a point `y ∈ S` whose `P`-part `y[i₀ := a_{i₀}]` lies in `X`, provided `|P ∖ X| ≤ (δ/2)|P|`.
The variety `{γ = 0, ρ = ρ(x)} ⊆ S` has codimension `r + 1` (`ρ ≠ 0` is the union of the cosets `ρ = λ`, `λ ≠ 0`). -/
theorem exists_near (hi₀ : i₀ ∈ J) (hJ2 : 2 ≤ J.card) (hρ : IsFormOn p J ρ)
    (hγ : ∀ i, IsFormOn p (I i) (γ i)) {X : Finset (∀ i, G i)} (hX : X ⊆ slab (J.erase i₀) a)
    (hXc : ((((slab (J.erase i₀) a) \ X).card : ℕ) : ℝ) ≤ delta p J.card r / 2 * (slab (J.erase i₀) a).card)
    {x : ∀ i, G i} (hx : x ∈ Sset J a ρ γ) :
    ∃ y ∈ Sset J a ρ γ, Function.update y i₀ (a i₀) ∈ X ∧ NearIn (Sset J a ρ γ) J.card x y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let β : (∀ i, G i) → (Fin r → ZMod p) × ZMod p := fun y => ((fun i => γ i y), ρ y - ρ x)
  have hβ : IsMultiaffine β := by
    intro d y u v w
    refine Prod.ext (funext fun i => ?_) ?_
    · show γ i (Function.update y d (u + v - w)) = γ i (Function.update y d u) +
        γ i (Function.update y d v) - γ i (Function.update y d w)
      exact isMultiaffine_of_isFormOn (hγ i) d y u v w
    · have := isMultiaffine_of_isFormOn hρ d y u v w
      show ρ (Function.update y d (u + v - w)) - ρ x = (ρ (Function.update y d u) - ρ x) +
        (ρ (Function.update y d v) - ρ x) - (ρ (Function.update y d w) - ρ x)
      rw [this]; ring
  have hβ0 : β x = 0 := by
    refine Prod.ext (funext fun i => ?_) (sub_self (ρ x))
    exact hx.2.1 i
  have hH : Module.finrank (ZMod p) ((Fin r → ZMod p) × ZMod p) ≤ r + 1 := by
    rw [Module.finrank_prod]; simp
  have key := basicDensity_slab_real β hβ hH hβ0 J
  have hslab : slab J x = slab J a := by
    ext y
    simp only [mem_slab]
    exact forall_congr' fun j => imp_congr_right fun hj => by rw [mem_slab.1 hx.1 j hj]
  obtain ⟨C, hCm, key⟩ : ∃ C : Finset (∀ i, G i), (∀ y, y ∈ C ↔ y ∈ slab J x ∧ β y = 0 ∧
      NearIn {z | β z = 0 ∧ z ∈ slab J x} J.card x y) ∧
      ((p : ℝ) ^ (J.card * (r + 1)))⁻¹ * (slab J x).card ≤ C.card := by
    refine ⟨_, fun y => ?_, key⟩
    simp only [Finset.mem_filter]
  have hmem : ∀ y, y ∈ C → y ∈ slab J x ∧ β y = 0 ∧
      NearIn {z | β z = 0 ∧ z ∈ slab J x} J.card x y := fun y hy => (hCm y).1 hy
  have hCS : ∀ z, β z = 0 → z ∈ slab J x → z ∈ Sset J a ρ γ := by
    intro z hz hzs
    refine ⟨hslab ▸ hzs, fun i => congrFun (congrArg Prod.fst hz) i, ?_⟩
    have := congrArg Prod.snd hz
    simp only [Prod.snd_zero, β] at this
    rw [sub_eq_zero.1 this]; exact hx.2.2
  by_contra hcon
  push Not at hcon
  have hCsub : C ⊆ (slab J a).filter fun y => Function.update y i₀ (a i₀) ∈ (slab (J.erase i₀) a) \ X := by
    intro y hy
    obtain ⟨hys, hy0, hyN⟩ := hmem y hy
    rw [mem_filter]
    have hys' : y ∈ slab J a := hslab ▸ hys
    refine ⟨hys', ?_⟩
    have hyS := hCS y hy0 hys
    have hyP : Function.update y i₀ (a i₀) ∈ slab (J.erase i₀) a := by
      rw [mem_slab]
      intro j hj
      by_cases hji : j = i₀
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact mem_slab.1 hys' j (fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩))
    refine mem_sdiff.2 ⟨hyP, fun hX' => ?_⟩
    exact hcon y hyS hX' (NearIn.mono_set hyN fun z hz => hCS z hz.1 hz.2)
  have hcard := Finset.card_le_card hCsub
  rw [card_slab_update_mem hi₀ a (sdiff_subset)] at hcard
  have h1 : (C.card : ℝ) ≤ ((slab (J.erase i₀) a \ X).card : ℝ) * Fintype.card (G i₀) := by
    exact_mod_cast hcard
  have hg : (0 : ℝ) < Fintype.card (G i₀) := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < (slab (J.erase i₀) a).card := by exact_mod_cast card_slab_pos _ a
  have hslabcard : ((slab J x).card : ℝ) = (slab (J.erase i₀) a).card * Fintype.card (G i₀) := by
    rw [hslab]; exact_mod_cast card_slab_split a hi₀
  have h3 := half_delta_lt (p := p) (Fact.out : p.Prime).two_le J.card r
  rw [hslabcard] at key
  have h4 : ((p : ℝ) ^ (J.card * (r + 1)))⁻¹ * ((slab (J.erase i₀) a).card * Fintype.card (G i₀)) >
      delta p J.card r / 2 * (slab (J.erase i₀) a).card * Fintype.card (G i₀) := by
    have : delta p J.card r / 2 < ((p : ℝ) ^ (J.card * (r + 1)))⁻¹ := h3
    have h5 : delta p J.card r / 2 * ((slab (J.erase i₀) a).card * Fintype.card (G i₀)) <
        ((p : ℝ) ^ (J.card * (r + 1)))⁻¹ * ((slab (J.erase i₀) a).card * Fintype.card (G i₀)) :=
      mul_lt_mul_of_pos_right this (by positivity)
    calc _ = delta p J.card r / 2 * ((slab (J.erase i₀) a).card * Fintype.card (G i₀)) := by ring
      _ < _ := h5
  have h6 : ((slab (J.erase i₀) a \ X).card : ℝ) * Fintype.card (G i₀) ≤
      delta p J.card r / 2 * (slab (J.erase i₀) a).card * Fintype.card (G i₀) :=
    mul_le_mul_of_nonneg_right hXc hg.le
  have h7 : delta p J.card r / 2 * (slab (J.erase i₀) a).card * Fintype.card (G i₀) < C.card :=
    lt_of_lt_of_le h4 key
  exact absurd (h1.trans h6) (not_le.2 h7)

end Step2

end RestrictedAPInverse.Rank
