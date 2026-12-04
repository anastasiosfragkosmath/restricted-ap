module

public import RestrictedAP.Frozen.FaceRestrict
public import RestrictedAP.Frozen.GowersNorm
public import RestrictedAP.Frozen.AffineCombMap
public import RestrictedAP.Frozen.IsCombDirections
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Pi

/-!
# Carrier change from a face `𝔽_p^S` to `𝔽_p^{|S|}`

The inverse and partition hypotheses are stated on coordinate spaces `𝔽_p^m = Fin m → ZMod p`,
while a face of `𝔽_p^n` is `𝔽_p^S` for a finite set `S ⊆ [n]` (lines 186-192). Sorting the
coordinates of `S` (`Finset.equivFin`) identifies the two. This file records that the identification
transports the Gowers norm, averages, and exhibits the inclusion of the face as an affine
combinatorial embedding (Lemma 4.2(a) applies to it).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP

/-! ### Invariance of the Gowers norm under additive isomorphisms -/

section Gowers

variable {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']

theorem gowersCubeAvg_comp_addEquiv (e : G ≃+ G') (s : ℕ) (f : G' → ℂ) :
    gowersCubeAvg s (fun x => f (e x)) = gowersCubeAvg s f := by
  unfold gowersCubeAvg
  have hx : ∀ x : G, (𝔼 h : Fin s → G, ∏ ω : Fin s → Fin 2,
      (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (f (e (x + ∑ j, (ω j : ℕ) • h j)))) =
      𝔼 h : Fin s → G', ∏ ω : Fin s → Fin 2,
      (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (f (e x + ∑ j, (ω j : ℕ) • h j)) := by
    intro x
    refine Fintype.expect_equiv (Equiv.piCongrRight fun _ : Fin s => e.toEquiv) _ _ fun h => ?_
    refine Finset.prod_congr rfl fun ω _ => ?_
    simp [map_add, map_sum, map_nsmul]
  simp only [hx]
  exact Fintype.expect_equiv e.toEquiv _ _ fun _ => rfl

theorem gowersNorm_comp_addEquiv (e : G ≃+ G') (s : ℕ) (f : G' → ℂ) :
    gowersNorm s (fun x => f (e x)) = gowersNorm s f := by
  unfold gowersNorm
  rw [gowersCubeAvg_comp_addEquiv]

end Gowers

/-! ### Faces as coordinate spaces -/

variable {p n : ℕ}

/-- The inclusion `𝔽_p^{|S|} → 𝔽_p^n`, `y ↦ (y∘sort, z)`, of the face `𝔽_p^S × {z}` after sorting
the coordinates of `S`. -/
def faceEmbed (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p)
    (y : Fin S.card → ZMod p) : Fin n → ZMod p :=
  fun i => if h : i ∈ S then y (S.equivFin ⟨i, h⟩) else z ⟨i, Finset.mem_compl.mpr h⟩

/-- Sorting the coordinates of `S`: an additive isomorphism `𝔽_p^S ≃ 𝔽_p^{|S|}`. -/
def faceSortEquiv (p : ℕ) (S : Finset (Fin n)) : (S → ZMod p) ≃+ (Fin S.card → ZMod p) :=
  (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) S.equivFin.symm).toAddEquiv

theorem faceSortEquiv_apply (S : Finset (Fin n)) (u : S → ZMod p) (l : Fin S.card) :
    faceSortEquiv p S u l = u (S.equivFin.symm l) := rfl

theorem faceRestrict_eq_comp (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p)
    (f : (Fin n → ZMod p) → ℂ) :
    faceRestrict S z f = fun u => f (faceEmbed S z (faceSortEquiv p S u)) := by
  funext u
  unfold faceRestrict
  congr 1
  funext i
  unfold faceEmbed
  split_ifs with h
  · simp [faceSortEquiv_apply]
  · rfl

/-- The Gowers norm of a face function equals that of its sorted version on `𝔽_p^{|S|}`. -/
theorem gowersNorm_faceRestrict (s : ℕ) (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p)
    (f : (Fin n → ZMod p) → ℂ) [NeZero p] :
    gowersNorm s (faceRestrict S z f) = gowersNorm s (fun y => f (faceEmbed S z y)) := by
  rw [faceRestrict_eq_comp]
  exact gowersNorm_comp_addEquiv (faceSortEquiv p S) s (fun y => f (faceEmbed S z y))

/-- Averages over a face transport to averages over `𝔽_p^{|S|}`. -/
theorem expect_faceRestrict {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] [NeZero p]
    (S : Finset (Fin n)) (F : (Fin S.card → ZMod p) → M) :
    𝔼 u : S → ZMod p, F (faceSortEquiv p S u) = 𝔼 y : Fin S.card → ZMod p, F y :=
  Fintype.expect_equiv (faceSortEquiv p S).toEquiv _ _ fun _ => rfl

/-- Averaging over the face and over the frozen coordinates is averaging over `𝔽_p^n`. -/
theorem expect_expect_face {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] [NeZero p]
    (S : Finset (Fin n)) (F : (Fin n → ZMod p) → M) :
    𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, 𝔼 u : S → ZMod p,
      F (fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩) =
      𝔼 x : Fin n → ZMod p, F x := by
  have e1 : (𝔼 q : ((Sᶜ : Finset (Fin n)) → ZMod p) × (S → ZMod p),
      F (fun i => if h : i ∈ S then q.2 ⟨i, h⟩ else q.1 ⟨i, Finset.mem_compl.mpr h⟩)) =
      𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, 𝔼 u : S → ZMod p,
      F (fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩) := by
    rw [← Finset.univ_product_univ]
    exact Finset.expect_product' _ _ (fun (z : (Sᶜ : Finset (Fin n)) → ZMod p) (u : S → ZMod p) =>
      F (fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩))
  rw [← e1]
  refine Fintype.expect_bijective (fun q : ((Sᶜ : Finset (Fin n)) → ZMod p) × (S → ZMod p) =>
    fun i => if h : i ∈ S then q.2 ⟨i, h⟩ else q.1 ⟨i, Finset.mem_compl.mpr h⟩) ?_ _ _
    fun _ => rfl
  constructor
  · rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have h' := fun i => congrFun h i
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
    · have := h' i
      have hi' : i ∉ S := by simpa using hi
      simpa [hi'] using this
    · have := h' i
      simpa [hi] using this
  · intro x
    exact ⟨⟨fun i => x i.1, fun i => x i.1⟩, by funext i; show (if h : i ∈ S then x i else x i) = x i; split_ifs <;> rfl⟩

/-- The inclusion of a face (after sorting) is an affine combinatorial embedding. -/
theorem exists_faceEmbed_eq_affineCombMap [Fact p.Prime] (S : Finset (Fin n))
    (z : (Sᶜ : Finset (Fin n)) → ZMod p) :
    ∃ (a : Fin n → ZMod p) (w : Fin S.card → Fin n → ZMod p), IsCombDirections w ∧
      faceEmbed S z = affineCombMap a w := by
  refine ⟨faceEmbed S z 0, fun l => Pi.single (S.equivFin.symm l : Fin n) 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro l i
    by_cases h : i = (S.equivFin.symm l : Fin n) <;> simp [h]
  · intro l h
    have := congrFun h (S.equivFin.symm l : Fin n)
    simp at this
  · intro l l' hne i
    by_cases h : i = (S.equivFin.symm l : Fin n)
    · right
      have : i ≠ (S.equivFin.symm l' : Fin n) := fun h' =>
        hne (S.equivFin.symm.injective (Subtype.ext (h.symm.trans h')))
      simp [this]
    · left; simp [h]
  · funext y i
    simp only [affineCombMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    unfold faceEmbed
    by_cases h : i ∈ S
    · simp only [h, dite_true, Pi.zero_apply, zero_add]
      rw [Finset.sum_eq_single (S.equivFin ⟨i, h⟩)]
      · simp
      · intro l _ hl
        refine ite_eq_right_iff.2 fun hi => (hl ?_).elim
        subst hi
        simp
      · simp
    · simp only [h, dite_false]
      rw [Finset.sum_eq_zero, add_zero]
      intro l _
      refine ite_eq_right_iff.2 fun hi => (h (hi ▸ (S.equivFin.symm l).2)).elim

end RestrictedAP
