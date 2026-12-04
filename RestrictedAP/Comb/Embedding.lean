module

public import RestrictedAP.Frozen.IsCombDirections
public import RestrictedAP.Frozen.AffineCombMap
public import RestrictedAP.Frozen.StepAlphabet
public import RestrictedAP.Frozen.IsRestrictedAPFree
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Affine combinatorial embeddings: independence, injectivity, composition, restricted directions

Definition 4.1 discussion (lines 1004-1011) and Lemma 4.2 (`lem:comb-composition`).
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP

variable {p n h r : ℕ} [Fact p.Prime]

/-- If `v j i = 1` for a family of combinatorial directions, coordinate `i` of any linear
combination is the coefficient of `v j`. -/
theorem IsCombDirections.sum_smul_apply {v : Fin h → Fin n → ZMod p} (hv : IsCombDirections v)
    {j : Fin h} {i : Fin n} (hji : v j i = 1) (c : Fin h → ZMod p) :
    (∑ j', c j' • v j') i = c j := by
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [hji]
  · intro j' _ hne
    have := hv.2.2 j' j hne i
    rcases this with h0 | h0
    · simp [h0]
    · rw [hji] at h0; exact absurd h0 one_ne_zero
  · simp

/-- Each coordinate is either untouched by all directions, or owned by exactly one `v j₀`. -/
theorem IsCombDirections.coord_cases {v : Fin h → Fin n → ZMod p} (hv : IsCombDirections v)
    (i : Fin n) :
    (∀ j, v j i = 0) ∨ ∃ j₀, v j₀ i = 1 ∧ ∀ j, j ≠ j₀ → v j i = 0 := by
  by_cases hex : ∃ j₀, v j₀ i = 1
  · obtain ⟨j₀, hj₀⟩ := hex
    refine Or.inr ⟨j₀, hj₀, fun j hj => ?_⟩
    rcases hv.2.2 j j₀ hj i with h | h
    · exact h
    · rw [hj₀] at h; exact absurd h one_ne_zero
  · push Not at hex
    exact Or.inl fun j => (hv.1 j i).resolve_right (hex j)

omit [Fact p.Prime] in
/-- Every direction has a coordinate equal to `1`. -/
theorem IsCombDirections.exists_one {v : Fin h → Fin n → ZMod p} (hv : IsCombDirections v)
    (j : Fin h) : ∃ i, v j i = 1 := by
  by_contra hcon
  push Not at hcon
  exact hv.2.1 j (funext fun i => (hv.1 j i).resolve_right (hcon i))

/-- Definition 4.1 discussion: the directions of an affine combinatorial embedding are linearly
independent. -/
theorem IsCombDirections.linearIndependent {v : Fin h → Fin n → ZMod p}
    (hv : IsCombDirections v) : LinearIndependent (ZMod p) v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨i, hi⟩ := hv.exists_one j
  have := hv.sum_smul_apply hi g
  rw [hg] at this
  simpa using this.symm

/-- Definition 4.1 discussion: an affine combinatorial embedding is injective. -/
theorem IsCombDirections.affineCombMap_injective (a : Fin n → ZMod p)
    {v : Fin h → Fin n → ZMod p} (hv : IsCombDirections v) :
    Function.Injective (affineCombMap a v) := by
  intro t t' htt
  have hli := hv.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h1 : ∑ j, (t j - t' j) • v j = 0 := by
    simp only [affineCombMap, add_right_inj] at htt
    simp only [sub_smul, Finset.sum_sub_distrib, htt, sub_self]
  funext j
  exact sub_eq_zero.mp (hli _ h1 j)

/-- The directions of a composite. -/
def compDirections (w : Fin r → Fin h → ZMod p) (v : Fin h → Fin n → ZMod p) :
    Fin r → Fin n → ZMod p := fun ℓ => ∑ j, w ℓ j • v j

theorem IsCombDirections.compDirections {v : Fin h → Fin n → ZMod p}
    {w : Fin r → Fin h → ZMod p} (hv : IsCombDirections v) (hw : IsCombDirections w) :
    IsCombDirections (RestrictedAP.compDirections w v) := by
  refine ⟨fun ℓ i => ?_, fun ℓ => ?_, fun ℓ ℓ' hne i => ?_⟩
  · rcases hv.coord_cases i with h0 | ⟨j₀, hj₀, hrest⟩
    · left; simp [RestrictedAP.compDirections, h0]
    · have := hv.sum_smul_apply hj₀ (w ℓ)
      unfold RestrictedAP.compDirections
      rw [this]; exact hw.1 ℓ j₀
  · obtain ⟨j, hj⟩ : ∃ j, w ℓ j = 1 := by
      by_contra hcon
      push Not at hcon
      exact hw.2.1 ℓ (funext fun j => (hw.1 ℓ j).resolve_right (hcon j))
    obtain ⟨i, hi⟩ := hv.exists_one j
    intro h0
    have := hv.sum_smul_apply hi (w ℓ)
    have h1 : (RestrictedAP.compDirections w v ℓ) i = 0 := by rw [h0]; rfl
    unfold RestrictedAP.compDirections at h1
    rw [this, hj] at h1
    exact one_ne_zero h1
  · rcases hv.coord_cases i with h0 | ⟨j₀, hj₀, hrest⟩
    · left; simp [RestrictedAP.compDirections, h0]
    · unfold RestrictedAP.compDirections
      rw [hv.sum_smul_apply hj₀ (w ℓ), hv.sum_smul_apply hj₀ (w ℓ')]
      exact hw.2.2 ℓ ℓ' hne j₀

omit [Fact p.Prime] in
/-- Composition formula: `φ_{a,v} ∘ φ_{b,w} = φ_{φ_{a,v}(b), V}`. -/
theorem affineCombMap_comp_eq (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p)
    (b : Fin h → ZMod p) (w : Fin r → Fin h → ZMod p) :
    affineCombMap a v ∘ affineCombMap b w =
      affineCombMap (affineCombMap a v b) (compDirections w v) := by
  funext y
  have : (∑ j, (b + ∑ ℓ, y ℓ • w ℓ) j • v j) =
      (∑ j, b j • v j) + ∑ ℓ, y ℓ • ∑ j, w ℓ j • v j := by
    simp only [Pi.add_apply, Finset.sum_apply, add_smul, Finset.sum_add_distrib, Pi.smul_apply,
      smul_eq_mul, Finset.smul_sum, mul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  simp only [Function.comp, affineCombMap, compDirections, this, add_assoc]

/-- Lemma 4.2(a) (`lem:comb-composition`): the composition of affine combinatorial embeddings
`𝔽_p^r → 𝔽_p^h → 𝔽_p^n` is an affine combinatorial embedding with `r` parameters. -/
theorem affineCombMap_comp_isComb (a : Fin n → ZMod p) {v : Fin h → Fin n → ZMod p}
    (b : Fin h → ZMod p) {w : Fin r → Fin h → ZMod p}
    (hv : IsCombDirections v) (hw : IsCombDirections w) :
    ∃ (a' : Fin n → ZMod p) (V : Fin r → Fin n → ZMod p), IsCombDirections V ∧
      affineCombMap a v ∘ affineCombMap b w = affineCombMap a' V :=
  ⟨_, _, hv.compDirections hw, affineCombMap_comp_eq a v b w⟩

omit [Fact p.Prime] in
/-- Linearity of the non-constant part: `φ(t + ℓ u) = φ(t) + ℓ · (∑ u_j v_j)`. -/
theorem affineCombMap_add_smul (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p)
    (t u : Fin h → ZMod p) (c : ZMod p) :
    affineCombMap a v (t + c • u) = affineCombMap a v t + c • ∑ j, u j • v j := by
  simp only [affineCombMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-- Lemma 4.2(b), direction part: if `0 ∈ D` and `u ∈ D^h \ {0}`, then `∑ u_j v_j ∈ D^n \ {0}`. -/
theorem IsCombDirections.direction_mem {v : Fin h → Fin n → ZMod p} (hv : IsCombDirections v)
    {D : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ D) {u : Fin h → ZMod p}
    (hu : ∀ j, u j ∈ D) (hne : u ≠ 0) :
    (∀ i, (∑ j, u j • v j) i ∈ D) ∧ (∑ j, u j • v j) ≠ 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases hv.coord_cases i with hz | ⟨j₀, hj₀, -⟩
    · simpa [Finset.sum_apply, hz] using h0
    · rw [hv.sum_smul_apply hj₀]; exact hu j₀
  · obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    obtain ⟨i, hi⟩ := hv.exists_one j
    intro hz
    have := congrFun hz i
    rw [hv.sum_smul_apply hi] at this
    exact hj this

/-- Lemma 4.2(b), progression part: if `0 ∈ D`, an affine combinatorial embedding sends a
progression `(t, t+u, …, t+(k-1)u)` with `u ∈ D^h \ {0}` to a progression of the same length with
direction `V ∈ D^n \ {0}`. -/
theorem IsCombDirections.progression_image {v : Fin h → Fin n → ZMod p} (hv : IsCombDirections v)
    (a : Fin n → ZMod p) {D : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ D) {u : Fin h → ZMod p}
    (hu : ∀ j, u j ∈ D) (hne : u ≠ 0) (t : Fin h → ZMod p) (k : ℕ) :
    ∃ V : Fin n → ZMod p, (∀ i, V i ∈ D) ∧ V ≠ 0 ∧
      ∀ ℓ : Fin k, affineCombMap a v (t + ((ℓ : ℕ) : ZMod p) • u) =
        affineCombMap a v t + ((ℓ : ℕ) : ZMod p) • V :=
  ⟨_, (hv.direction_mem h0 hu hne).1, (hv.direction_mem h0 hu hne).2,
    fun _ => affineCombMap_add_smul a v t u _⟩

open Classical in
/-- Lemma 4.2(b), consequence: the pullback `{t | φ(t) ∈ A}` of a restricted-`k`-AP-free set is
restricted-`k`-AP-free (with `D = D_k`). -/
theorem IsCombDirections.isRestrictedAPFree_pullback {v : Fin h → Fin n → ZMod p}
    (hv : IsCombDirections v) (a : Fin n → ZMod p) {k : ℕ} {A : Finset (Fin n → ZMod p)}
    (hA : IsRestrictedAPFree p k n A) :
    IsRestrictedAPFree p k h (Finset.univ.filter fun t => affineCombMap a v t ∈ A) := by
  intro x d hd hne hall
  have h0 : (0 : ZMod p) ∈ stepAlphabet p k := by
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    have := hd i
    unfold stepAlphabet at this ⊢
    obtain ⟨m, hm, -⟩ := Finset.mem_image.mp this
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
      by simp⟩
  obtain ⟨V, hVD, hV0, hprog⟩ := hv.progression_image a h0 hd hne x k
  refine hA (affineCombMap a v x) V hVD hV0 fun ℓ => ?_
  rw [← hprog ℓ]
  simpa using hall ℓ

end RestrictedAP
