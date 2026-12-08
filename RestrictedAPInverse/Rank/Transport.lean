module

public import RestrictedAPInverse.Rank.Mono
public import RestrictedAPInverse.Rank.BiasHomog

/-!
# Applying `Weak(j)` to a form on a sub-product
`WeakWith` is stated for a family `G : Fin (j+1) → Type`. The induction of [LukaRank] applies it to a multilinear form `γ`
on the sub-product `G_S` (`S ⊆ [k]`, `|S| = j + 1`), whose last variable is a chosen coordinate `s0 ∈ S`
(L477-L478: "applying Theorem weakInvThm to each `γ_i`", `I_{i,j} ⊆ S ∖ {max S}`). The sub-product is the slab
`slab S a`; `weak_on_slab` transports `WeakWith j C D` along an equivalence `Fin (j+1) ≃ S` sending the last index to `s0`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section Transport

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma exists_equiv_last (S : Finset ι) {j : ℕ} (hS : S.card = j + 1) {s0 : ι} (hs0 : s0 ∈ S) :
    ∃ e : Fin (j + 1) ≃ S, (e (Fin.last j) : ι) = s0 := by
  have hcard : Fintype.card S = j + 1 := by simpa using hS
  let e0 : Fin (j + 1) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(Equiv.swap (Fin.last j) (e0.symm ⟨s0, hs0⟩)).trans e0, ?_⟩
  simp

/-- **`weak_on_slab`** (used for the lower levels of Weak and in absorbing `γ`, [LukaRank] L477-L478): `Weak(j+1)`
with constants `C, D` applies to a form `γ` on `G_S` (the slab `slab S a`), `|S| = j + 1`, with the distinguished last
variable `s0 ∈ S`: the supports are non-empty subsets of `S ∖ {s0}`. -/
theorem weak_on_slab {j : ℕ} {C D : ℝ} (hW : WeakWith j C D) (S : Finset ι) (hS : S.card = j + 1) {s0 : ι}
    (hs0 : s0 ∈ S) (a : ∀ i, G i) (γ : (∀ i, G i) → ZMod p) (hγ : IsFormOn p S γ) {η : ℝ} (hη : 0 < η)
    (hbias : η ≤ (sbias p S a γ).re) :
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / η) ^ D ∧
      ∃ (I : Fin r → Finset ι) (β : Fin r → (∀ i, G i) → ZMod p),
        (∀ t, (I t).Nonempty ∧ I t ⊆ S.erase s0 ∧ IsFormOn p (I t) (β t)) ∧
        ∀ x, (∀ t, β t x = 0) → γ x = 0 := by
  obtain ⟨e, he⟩ := exists_equiv_last S hS hs0
  -- the point maps
  let pcl : (∀ i : Fin (j + 1), G (e i).val) ≃ ∀ s : S, G s.val := Equiv.piCongrLeft (fun s : S => G s.val) e
  let P : (∀ i : Fin (j + 1), G (e i).val) → (∀ t, G t) := fun y t =>
    if h : t ∈ S then pcl y ⟨t, h⟩ else a t
  let Q : (∀ t, G t) → (∀ i : Fin (j + 1), G (e i).val) := fun x i => x (e i).val
  have hPe : ∀ y i, P y (e i).val = y i := by
    intro y i
    have hmem : (e i).val ∈ S := (e i).2
    simp only [P, dif_pos hmem]
    exact Equiv.piCongrLeft_apply_apply (fun s : S => G s.val) e y i
  have hPnot : ∀ y t, t ∉ S → P y t = a t := fun y t ht => by simp only [P, dif_neg ht]
  have hQP : ∀ y, Q (P y) = y := fun y => funext fun i => hPe y i
  have hPQ : ∀ x, ∀ t ∈ S, P (Q x) t = x t := by
    intro x t ht
    obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
    have : t = (e i).val := by rw [hi]
    subst this
    exact hPe (Q x) i
  have hPupd : ∀ y i (v : G (e i).val), P (Function.update y i v) = Function.update (P y) (e i).val v := by
    intro y i v
    funext t
    by_cases ht : t ∈ S
    · obtain ⟨i', hi'⟩ := e.surjective ⟨t, ht⟩
      have : t = (e i').val := by rw [hi']
      subst this
      rw [hPe]
      by_cases hii : i' = i
      · subst hii; simp
      · rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (e.injective (Subtype.ext h))), hPe]
    · rw [hPnot _ _ ht, Function.update_of_ne (fun h => ht (by rw [h]; exact (e i).2)), hPnot _ _ ht]
  have hQupd : ∀ x (i : Fin (j + 1)) (v : G (e i).val), Q (Function.update x (e i).val v) =
      Function.update (Q x) i v := by
    intro x i v
    funext i'
    by_cases hii : i' = i
    · subst hii; simp [Q]
    · simp only [Q]
      rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (e.injective (Subtype.ext h)))]
  -- the form on `Fin (j+1)` points
  let γ' : (∀ i : Fin (j + 1), G (e i).val) → ZMod p := fun y => γ (P y)
  have hγ' : IsFormOn p Finset.univ γ' := by
    refine ⟨fun x y h => ?_, fun i _ y u v => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    · simp only [γ', hPupd]
      exact hγ.2 (e i).val (e i).2 (P y) u v
  -- the bias
  have hPmem : ∀ y, P y ∈ slab S a := fun y => mem_slab.2 fun t ht => hPnot y t ht
  have hQP' : ∀ x ∈ slab S a, P (Q x) = x := by
    intro x hx
    funext t
    by_cases ht : t ∈ S
    · exact hPQ x t ht
    · rw [hPnot _ _ ht, mem_slab.1 hx t ht]
  have hcard : (slab S a).card = Fintype.card (∀ i : Fin (j + 1), G (e i).val) := by
    rw [← Finset.card_univ]
    exact Finset.card_nbij' Q P (fun _ _ => Finset.mem_univ _) (fun y _ => hPmem y) hQP' (fun y _ => hQP y)
  have hsum : ∑ x ∈ slab S a, ep p (γ x) = ∑ y : (∀ i : Fin (j + 1), G (e i).val), ep p (γ' y) := by
    refine Finset.sum_nbij' Q P (fun _ _ => Finset.mem_univ _) (fun y _ => hPmem y) hQP'
      (fun y _ => hQP y) fun x hx => ?_
    simp only [γ', hQP' x hx]
  have hbias' : sbias p S a γ = bias p γ' := by
    unfold sbias bias
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hsum, hcard]
    simp
  have hbias2 : η ≤ (bias p γ').re := by rw [← hbias']; exact hbias
  obtain ⟨r, hr, I', β', hIβ, hconc⟩ := hW p (fun i => G (e i).val) γ' hγ' η hη hbias2
  let emb : Fin (j + 1) ↪ ι := ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
  refine ⟨r, hr, fun t => (I' t).map emb, fun t x => β' t (Q x), fun t => ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · exact (hIβ t).1.map
  · intro t' ht'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ht'
    have hi' : i ≠ Fin.last j := (Finset.mem_erase.1 ((hIβ t).2.1 hi)).1
    refine Finset.mem_erase.2 ⟨fun h => hi' (e.injective (Subtype.ext (h.trans he.symm))), (e i).2⟩
  · refine ⟨fun x y h => ?_, fun t' ht' x u v => ?_⟩
    · refine (hIβ t).2.2.1 (Q x) (Q y) fun i hi => ?_
      exact h (e i).val (Finset.mem_map.2 ⟨i, hi, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ht'
      show β' t (Q (Function.update x (e i).val (u + v))) =
        β' t (Q (Function.update x (e i).val u)) + β' t (Q (Function.update x (e i).val v))
      rw [hQupd, hQupd, hQupd]
      exact (hIβ t).2.2.2 i hi (Q x) u v
  · have h0 := hconc (Q x) hx
    have : γ x = γ (P (Q x)) := hγ.1 _ _ fun t ht => (hPQ x t ht).symm
    rw [this]
    exact h0

end Transport

end RestrictedAPInverse.Rank
