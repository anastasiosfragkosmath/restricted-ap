module

public import RestrictedAPInverse.Rank.LayerEq

/-!
# The layers are connected ([LukaRank] L416-L419)

From the quasirandomness property **(ii)** of the split `(γ, ρ)` ([LukaRank] L412) and `nonzeroConn`: for every `i`, the set
`{ρ_i ≠ 0, ρ_j = 0 (j > i), γ = 0, h = 0}` of `G_S` is connected (of diameter at most `(2|S|+1)(2^{|S|}-1)`). Here the
`h_u` are the lower-order forms of the source (the substituted `β_j(x_{S ∩ I_j}, z_{I_j ∖ S})`, supports properly inside `S`).
The `ρ_j` with `j ≤ i` are entered as zero forms, so that the family has the fixed index type `Fin t ⊕ κγ ⊕ κh`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section LayersConn

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma eta_anti {k r r' : ℕ} (hp : 0 < p) (h : r' ≤ r) : eta p k r ≤ eta p k r' := by
  unfold eta
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h2.le)
  refine inv_anti₀ (by positivity) ?_
  exact pow_le_pow_right₀ hp1 (Nat.mul_le_mul_left _ (by omega))

/-- **The layers are connected** ([LukaRank] L416-L419). -/
theorem layers_connected (S : Finset ι) (a : ∀ i, G i) {t : ℕ} (ρ : Fin t → (∀ i, G i) → ZMod p)
    (hρ : ∀ i, IsFormOn p S (ρ i)) {κγ κh : Type} [Fintype κγ] [Fintype κh]
    (γ : κγ → (∀ i, G i) → ZMod p) (hγ : ∀ l, IsFormOn p S (γ l))
    (h : κh → (∀ i, G i) → ZMod p) (Ih : κh → Finset ι) (hIhS : ∀ u, Ih u ⊆ S) (hIhne : ∀ u, Ih u ≠ S)
    (hh : ∀ u, IsFormOn p (Ih u) (h u)) {η₀ : ℝ}
    (hη : η₀ ≤ eta p S.card (t + Fintype.card κγ + Fintype.card κh))
    (hii : ∀ (ν : κγ → ZMod p) (τ : Fin t → ZMod p), τ ≠ 0 →
      (sbias p S a (fun x => ∑ l, ν l * γ l x + ∑ j, τ j * ρ j x)).re ≤ η₀) (i : Fin t) :
    IsConnDiamLE {x | x ∈ slab S a ∧ (∀ l, γ l x = 0) ∧ (∀ u, h u x = 0) ∧ (∀ j, i < j → ρ j x = 0) ∧
      ρ i x ≠ 0} ((2 * S.card + 1) * (2 ^ S.card - 1)) := by
  let κ := Fin t ⊕ (κγ ⊕ κh)
  let r := Fintype.card κ
  have hr : r = t + Fintype.card κγ + Fintype.card κh := by simp [κ, r, Nat.add_assoc]
  let e : κ ≃ Fin r := Fintype.equivFin κ
  let fam : κ → (∀ i, G i) → ZMod p := fun w => match w with
    | Sum.inl j => fun x => if i < j then ρ j x else 0
    | Sum.inr (Sum.inl l) => γ l
    | Sum.inr (Sum.inr u) => h u
  let Iw : κ → Finset ι := fun w => match w with
    | Sum.inl _ => S
    | Sum.inr (Sum.inl _) => S
    | Sum.inr (Sum.inr u) => Ih u
  have hIw : ∀ w, Iw w ⊆ S := by
    rintro (j | l | u)
    · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
    · exact hIhS u
  have hfam : ∀ w, IsFormOn p (Iw w) (fam w) := by
    rintro (j | l | u)
    · show IsFormOn p S (fun x => if i < j then ρ j x else 0)
      by_cases hij : i < j
      · simpa [hij] using hρ j
      · simpa [hij] using isFormOn_zero S
    · exact hγ l
    · exact hh u
  have hconn := nzConn_all (p := p) (G := G) (r := r) S.card S a (ρ i) (fun c => Iw (e.symm c))
    (fun c => fam (e.symm c)) rfl (hρ i) (fun c => hIw _) (fun c => hfam _) (by
      intro lam
      -- the top sum
      have htop : ∀ x, topSum S (fun c => Iw (e.symm c)) (fun c => fam (e.symm c)) lam x =
          ∑ j, lam (e (Sum.inl j)) * (if i < j then ρ j x else 0) + ∑ l, lam (e (Sum.inr (Sum.inl l))) * γ l x := by
        intro x
        unfold topSum
        rw [Finset.sum_filter, ← Equiv.sum_comp e]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have : ∑ u : κh, (if Iw (Sum.inr (Sum.inr u)) = S then lam (e (Sum.inr (Sum.inr u))) *
            fam (Sum.inr (Sum.inr u)) x else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => if_neg (hIhne u)
        rw [this]
        simp [Iw, fam]
      let τ : Fin t → ZMod p := fun j => (if j = i then 1 else 0) - (if i < j then lam (e (Sum.inl j)) else 0)
      let ν : κγ → ZMod p := fun l => - lam (e (Sum.inr (Sum.inl l)))
      have hτ : τ ≠ 0 := by
        intro h0
        have := congrFun h0 i
        simp [τ] at this
      have hfun : (fun x => ρ i x - topSum S (fun c => Iw (e.symm c)) (fun c => fam (e.symm c)) lam x) =
          fun x => ∑ l, ν l * γ l x + ∑ j, τ j * ρ j x := by
        funext x
        rw [htop]
        have h1 : ρ i x = ∑ j, (if j = i then (1 : ZMod p) else 0) * ρ j x := by
          simp
        have h2 : ∑ j, τ j * ρ j x = ρ i x - ∑ j, lam (e (Sum.inl j)) * (if i < j then ρ j x else 0) := by
          simp only [τ, sub_mul, Finset.sum_sub_distrib]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i < j <;> simp [hij]
        have h3 : ∑ l, ν l * γ l x = - ∑ l, lam (e (Sum.inr (Sum.inl l))) * γ l x := by
          simp [ν, Finset.sum_neg_distrib]
        rw [h2, h3]; ring
      rw [hfun]
      exact (hii ν τ hτ).trans (hη.trans (by rw [← hr])))
  convert hconn using 2
  ext x
  simp only [Sset, Set.mem_setOf_eq]
  have hall : (∀ c : Fin r, fam (e.symm c) x = 0) ↔ (∀ w, fam w x = 0) :=
    ⟨fun h w => by simpa using h (e w), fun h c => h _⟩
  rw [hall, Sum.forall, Sum.forall]
  simp only [fam, Sum.forall]
  constructor
  · rintro ⟨hs, hl, hu, hj, hne⟩
    refine ⟨hs, ⟨fun j => ?_, hl, hu⟩, hne⟩
    by_cases hij : i < j
    · simpa [hij] using hj j hij
    · simp [hij]
  · rintro ⟨hs, ⟨hj, hl, hu⟩, hne⟩
    refine ⟨hs, hl, hu, fun j hij => ?_, hne⟩
    simpa [hij] using hj j

end LayersConn

end RestrictedAPInverse.Rank
