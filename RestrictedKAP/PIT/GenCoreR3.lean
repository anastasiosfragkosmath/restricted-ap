module

public import RestrictedKAP.PIT.GenCoreR2

/-!
# `CoreStmt`: two algebraic identities for [G, Theorem 8.2]

* `norm_identity` : Step 1 of [G, Theorem 8.2] ("we may assume `κ_I = 0`"): the trivial parts of
  the top marked coefficients are moved to the coefficients of the other generators.
* `ki_identity` : Step 4 of [G, Theorem 8.2]: the change of basis adapted to `𝒪_A ⊕ 𝓛_A`
  (a lost generator `k'` is `∑_l c_{k' l} g_l + λ_{k'}` with `l` surviving at the same support).

No `sorry`.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14

section Alg

variable {κ R : Type} [CommRing R] [DecidableEq κ]

theorem norm_identity (S : Finset κ) (Hp : κ → Prop) [DecidablePred Hp] (Dj : κ → κ → Prop)
    [∀ k l, Decidable (Dj k l)] (hD : ∀ k l, Hp k → Dj k l → ¬ Hp l) (gv av Pv : κ → R)
    (ψ : κ → κ → R)
    (hsplit : ∀ k ∈ S, Hp k → av k = ∑ l ∈ S.filter (Dj k), gv l * ψ k l + Pv k) :
    ∑ k ∈ S, gv k * (if Hp k then Pv k else
        av k + ∑ k' ∈ (S.filter Hp).filter (fun k' => Dj k' k), gv k' * ψ k' k) =
      ∑ k ∈ S, gv k * av k := by
  rw [← Finset.sum_filter_add_sum_filter_not S Hp, ← Finset.sum_filter_add_sum_filter_not S Hp
    (fun k => gv k * av k)]
  have h1 : ∑ k ∈ S.filter Hp, gv k * (if Hp k then Pv k else
        av k + ∑ k' ∈ (S.filter Hp).filter (fun k' => Dj k' k), gv k' * ψ k' k) =
      ∑ k ∈ S.filter Hp, gv k * Pv k :=
    Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_filter.1 hk).2]
  have h2 : ∑ k ∈ S.filter (fun k => ¬ Hp k), gv k * (if Hp k then Pv k else
        av k + ∑ k' ∈ (S.filter Hp).filter (fun k' => Dj k' k), gv k' * ψ k' k) =
      ∑ k ∈ S.filter (fun k => ¬ Hp k), gv k * av k +
        ∑ k ∈ S.filter (fun k => ¬ Hp k),
          ∑ k' ∈ (S.filter Hp).filter (fun k' => Dj k' k), gv k * (gv k' * ψ k' k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_neg (Finset.mem_filter.1 hk).2, mul_add, Finset.mul_sum]
  have h3 : ∑ k ∈ S.filter Hp, gv k * av k =
      ∑ k ∈ S.filter Hp, ∑ l ∈ S.filter (Dj k), gv k * (gv l * ψ k l) +
        ∑ k ∈ S.filter Hp, gv k * Pv k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    rw [hsplit k hk1 hk2, mul_add, Finset.mul_sum]
  have h4 : ∑ k ∈ S.filter Hp, ∑ l ∈ S.filter (Dj k), gv k * (gv l * ψ k l) =
      ∑ l ∈ S.filter (fun k => ¬ Hp k),
        ∑ k ∈ (S.filter Hp).filter (fun k' => Dj k' l), gv l * (gv k * ψ k l) := by
    rw [Finset.sum_comm' (s' := fun l => (S.filter Hp).filter (fun k' => Dj k' l))
      (t' := S.filter (fun k => ¬ Hp k))]
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    · intro k l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1, h2⟩, h4⟩, h3, hD k l h2 h4⟩
      · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h3, -⟩
        exact ⟨⟨h1, h2⟩, h3, h4⟩
  rw [h1, h2, h3, h4]
  ring

theorem ki_identity {ι : Type} [DecidableEq ι] (S So : Finset κ) (hSo : So ⊆ S)
    (J : κ → Finset ι) (gv av : κ → R) (cc : κ → κ → R) :
    ∑ k ∈ So, gv k * (av k + ∑ k' ∈ (S \ So).filter (fun k' => J k' = J k), cc k' k * av k') +
        ∑ k' ∈ S \ So, (gv k' - ∑ l ∈ So.filter (fun l => J l = J k'), cc k' l * gv l) * av k' =
      ∑ k ∈ S, gv k * av k := by
  have h1 : ∑ k ∈ So, ∑ k' ∈ (S \ So).filter (fun k' => J k' = J k), gv k * (cc k' k * av k') =
      ∑ k' ∈ S \ So, ∑ l ∈ So.filter (fun l => J l = J k'), cc k' l * gv l * av k' := by
    rw [Finset.sum_comm' (s' := fun k' => So.filter (fun l => J l = J k')) (t' := S \ So)]
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    · intro k k'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h3.symm⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨h1, h2, h3.symm⟩
  have h2 : ∑ k ∈ So, gv k * (av k +
        ∑ k' ∈ (S \ So).filter (fun k' => J k' = J k), cc k' k * av k') =
      ∑ k ∈ So, gv k * av k +
        ∑ k ∈ So, ∑ k' ∈ (S \ So).filter (fun k' => J k' = J k), gv k * (cc k' k * av k') := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_add, Finset.mul_sum]
  have h3 : ∑ k' ∈ S \ So,
        (gv k' - ∑ l ∈ So.filter (fun l => J l = J k'), cc k' l * gv l) * av k' =
      ∑ k' ∈ S \ So, gv k' * av k' -
        ∑ k' ∈ S \ So, ∑ l ∈ So.filter (fun l => J l = J k'), cc k' l * gv l * av k' := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [sub_mul, Finset.sum_mul]
  rw [h2, h3, h1, ← Finset.sum_sdiff hSo]
  ring

end Alg

end RestrictedKAP.PIT.Gen14
