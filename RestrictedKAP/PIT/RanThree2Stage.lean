module

public import RestrictedKAP.PIT.RanThree2Core

/-!
# Arity three, dual form: the shift stage (stages 2 and 3 of the proof)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module

section Stage

variable {F : Type*} [Field F] {G : Fin 3 → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]
  [∀ i, FiniteDimensional F (G i)] {ι : Type*} [Fintype ι]

theorem Sys.Phi_add (S : Sys F G ι) (τ τ' : ∀ u, G u →ₗ[F] (ι → F)) (x : ∀ i, G i) :
    S.Phi (τ + τ') x = S.Phi τ x + S.Phi τ' x := by
  unfold Sys.Phi
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [add_mul]

theorem Sys.Phi_neg (S : Sys F G ι) (τ : ∀ u, G u →ₗ[F] (ι → F)) (x : ∀ i, G i) :
    S.Phi (-τ) x = -S.Phi τ x := by
  unfold Sys.Phi
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem Sys.Phi_sub (S : Sys F G ι) (τ τ' : ∀ u, G u →ₗ[F] (ι → F)) (x : ∀ i, G i) :
    S.Phi (τ - τ') x = S.Phi τ x - S.Phi τ' x := by
  rw [sub_eq_add_neg, Sys.Phi_add, Sys.Phi_neg, sub_eq_add_neg]

theorem Sys.Phi_lin (S : Sys F G ι) (τ : ∀ u, G u →ₗ[F] (ι → F)) (i : Fin 3) (x : ∀ i, G i) :
    IsLinearMap F (fun y => S.Phi τ (Function.update x i y)) := by
  have e : ∀ j, S.v j = i → ∀ y, S.φ j (Function.update x i y) = S.φ j x := fun j hj y =>
    S.indep j _ _ (fun i' hi => Function.update_of_ne (hj ▸ hi) _ _)
  constructor
  · intro a b
    unfold Sys.Phi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : S.v j = i
    · rw [e j hj, e j hj, e j hj]
      subst hj
      simp only [Function.update_self, map_add, Pi.add_apply]
      ring
    · simp only [Function.update_of_ne hj]
      rw [(S.lin j i (Ne.symm hj) x).map_add]
      ring
  · intro c a
    unfold Sys.Phi
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : S.v j = i
    · rw [e j hj, e j hj]
      subst hj
      simp only [Function.update_self, map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Function.update_of_ne hj]
      rw [(S.lin j i (Ne.symm hj) x).map_smul, smul_eq_mul]
      ring

/-- **One shift** (dual form of the triangle + Lemma R + shift removal, for a family `𝒰`
containing all pairs): from presentations of `h`, `a`, `b = h + a`, a presentation of `h` in which
the slot `i` is free. -/
theorem shift_one (S : Sys F G ι) {𝒬 : Fin 3 → Submodule F (ι → F)}
    (h𝒬 : ∀ u, 𝒬 u ≤ S.supp u) {Yr : Box F G} {L : ℝ} (hs : S.Slope 𝒬 Yr L) (hL : 5 ≤ L)
    {𝒰 : (Fin 3 → Prop) → Prop} (hmono : ∀ P Q : Fin 3 → Prop, (∀ j, P j → Q j) → 𝒰 P → 𝒰 Q)
    (hV2 : ∀ P : Fin 3 → Prop, (∃ i j, i ≠ j ∧ P i ∧ P j) → 𝒰 P) (i : Fin 3)
    (h𝒰i : 𝒰 (fun j => j ≠ i))
    (fh fa fb : (∀ i, G i) → F) (hlin : ∀ x, IsLinearMap F (fun y => fh (Function.update x i y)))
    (τ : ∀ u, G u →ₗ[F] (ι → F)) (hτ : ∀ u y, τ u y ∈ 𝒬 u)
    (hΦ : ∀ x, fh x + fa x - fb x = S.Phi τ x)
    (Y Y' Nh Na Nb Kh Ka Kb : Box F G) (hY : ∀ j, Y j ≤ Yr j) (hY' : ∀ j, Y' j ≤ Y j)
    (hY'a : ∀ j, j ≠ i → Y' j ≤ Ka j)
    (vh : ∀ x, InBox Nh x → InBox Y x → 𝒰 (fun j => x j ∈ Kh j) → fh x = 0)
    (va : ∀ x, InBox Na x → InBox Y x → 𝒰 (fun j => x j ∈ Ka j) → fa x = 0)
    (vb : ∀ x, InBox Nb x → InBox Y x → 𝒰 (fun j => x j ∈ Kb j) → fb x = 0) :
    ∃ N' : Box F G,
      (∀ x, InBox N' x → InBox Y' x → 𝒰 (fun j => j = i ∨ x j ∈ Kh j ⊓ Kb j) → fh x = 0) ∧
      L * ((cd Y' N' : ℝ) - (2 * cd Y Nh + cd Y Na + cd Y Nb +
          cdim (Y' i) ((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)))) ≤
        6 * ((cd Yr Y : ℝ) + cd Y Nh + cd Y Na + cd Y Nb + cd Y Kh + cd Y Ka + cd Y Kb) := by
  classical
  obtain ⟨N2, hN2P, hN2v, hN2c⟩ := S.lemmaR2 h𝒬 hs hL τ hτ Y (fun j => Nh j ⊓ Na j ⊓ Nb j)
    (fun j => Kh j ⊓ Ka j ⊓ Kb j) hY (fun x hxP hxY ⟨a, b, hab, ha, hb⟩ => by
      rw [← hΦ x, vh x (fun j => (hxP j).1.1) hxY (hV2 _ ⟨a, b, hab, ha.1.1, hb.1.1⟩),
        va x (fun j => (hxP j).1.2) hxY (hV2 _ ⟨a, b, hab, ha.1.2, hb.1.2⟩),
        vb x (fun j => (hxP j).2) hxY (hV2 _ ⟨a, b, hab, ha.2, hb.2⟩)]
      ring)
  obtain ⟨M, hMB, hMA⟩ := exists_shift (Kh i ⊓ Y' i) (Kb i ⊓ Y' i)
  refine ⟨Function.update N2 i
    (((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)) ⊓ (N2 i).comap M ⊓ Nh i), ?_, ?_⟩
  · intro x hxN hxY' hpat
    have hxi := hxN i
    rw [Function.update_self] at hxi
    have hxj : ∀ j, j ≠ i → x j ∈ N2 j := fun j hj => by
      have := hxN j
      rwa [Function.update_of_ne hj] at this
    have hMN2 : M (x i) ∈ N2 i := hxi.1.2
    have hsplit : fh x = fh (Function.update x i (M (x i))) +
        fh (Function.update x i (x i - M (x i))) := by
      have := (hlin x).map_add (M (x i)) (x i - M (x i))
      simp only [add_sub_cancel, Function.update_eq_self] at this
      exact this
    have hxMN2 : InBox N2 (Function.update x i (M (x i))) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact hMN2
      · rw [Function.update_of_ne hj]; exact hxj j hj
    have hxMY : InBox Y (Function.update x i (M (x i))) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact hY' _ (hMB _).2
      · rw [Function.update_of_ne hj]; exact hY' j (hxY' j)
    have h0 := hN2v _ hxMN2
    have hPx := fun j => hN2P j (hxMN2 j)
    have ha0 : fa (Function.update x i (M (x i))) = 0 :=
      va _ (fun j => (hPx j).1.2) hxMY (hmono _ _ (fun j hj => by
        rw [Function.update_of_ne hj]; exact hY'a j hj (hxY' j)) h𝒰i)
    have hb0 : fb (Function.update x i (M (x i))) = 0 :=
      vb _ (fun j => (hPx j).2) hxMY (hmono _ _ (fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · rw [Function.update_self]; exact (hMB _).1
        · rw [Function.update_of_ne hji]
          rcases hj with hj | hj
          · exact absurd hj hji
          · exact hj.2) hpat)
    have hA : x i - M (x i) ∈ Kh i ⊓ Y' i := hMA _ hxi.1.1
    have hMNh : M (x i) ∈ Nh i := by
      have := (hPx i).1.1
      rwa [Function.update_self] at this
    have hD0 : fh (Function.update x i (x i - M (x i))) = 0 := by
      refine vh _ (fun j => ?_) (fun j => ?_) (hmono _ _ (fun j hj => ?_) hpat)
      · rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]; exact (Nh j).sub_mem hxi.2 hMNh
        · rw [Function.update_of_ne hj]; exact (hN2P j (hxj j hj)).1.1
      · rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]; exact hY' _ hA.2
        · rw [Function.update_of_ne hj]; exact hY' j (hxY' j)
      · rcases eq_or_ne j i with rfl | hji
        · rw [Function.update_self]; exact hA.1
        · rw [Function.update_of_ne hji]
          rcases hj with hj | hj
          · exact absurd hj hji
          · exact hj.1
    have h1 := hΦ (Function.update x i (M (x i)))
    rw [h0, ha0, hb0] at h1
    have h2 : fh (Function.update x i (M (x i))) = 0 := by simpa using h1
    rw [hsplit, h2, hD0, add_zero]
  · have hc1 : cd Y' (Function.update N2 i
        (((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)) ⊓ (N2 i).comap M ⊓ Nh i)) ≤
        cd Y N2 + (cdim (Y' i) ((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)) + cdim (Y i) (Nh i)) := by
      have key : ∀ j, cdim (Y' j) (Function.update N2 i
          (((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)) ⊓ (N2 i).comap M ⊓ Nh i) j) ≤ cdim (Y j) (N2 j) +
          (if j = i then cdim (Y' i) ((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)) + cdim (Y i) (Nh i)
            else 0) := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self, if_pos rfl]
          have h1 := cdim_inf_le (Y' j) (((Kh j ⊓ Y' j) ⊔ (Kb j ⊓ Y' j)) ⊓ (N2 j).comap M) (Nh j)
          have h2 := cdim_inf_le (Y' j) ((Kh j ⊓ Y' j) ⊔ (Kb j ⊓ Y' j)) ((N2 j).comap M)
          have h3 := cdim_comap (V := Y' j) (V' := Y' j) M (fun x _ => (hMB x).2) (N2 j)
          have h4 := cdim_mono_left (hY' j) (N2 j)
          have h5 := cdim_mono_left (hY' j) (Nh j)
          omega
        · rw [Function.update_of_ne hj, if_neg hj]
          exact (cdim_mono_left (hY' j) _).trans (by omega)
      unfold cd
      refine (Finset.sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      simp
    have hcP : cd Y (fun j => Nh j ⊓ Na j ⊓ Nb j) ≤ cd Y Nh + cd Y Na + cd Y Nb := by
      have h1 := cd_inf_le Y (fun j => Nh j ⊓ Na j) Nb
      have h2 := cd_inf_le Y Nh Na
      omega
    have hcK : cd Y (fun j => Kh j ⊓ Ka j ⊓ Kb j) ≤ cd Y Kh + cd Y Ka + cd Y Kb := by
      have h1 := cd_inf_le Y (fun j => Kh j ⊓ Ka j) Kb
      have h2 := cd_inf_le Y Kh Ka
      omega
    have hsingle : cdim (Y i) (Nh i) ≤ cd Y Nh :=
      Finset.single_le_sum (f := fun j => cdim (Y j) (Nh j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hL0 : (0 : ℝ) ≤ L := by linarith
    have r1 : (cd Y' (Function.update N2 i
        (((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)) ⊓ (N2 i).comap M ⊓ Nh i)) : ℝ) ≤
        cd Y N2 + (cdim (Y' i) ((Kh i ⊓ Y' i) ⊔ (Kb i ⊓ Y' i)) + cdim (Y i) (Nh i)) := by
      exact_mod_cast hc1
    have r2 : (cd Y (fun j => Nh j ⊓ Na j ⊓ Nb j) : ℝ) ≤ cd Y Nh + cd Y Na + cd Y Nb := by
      exact_mod_cast hcP
    have r3 : (cd Y (fun j => Kh j ⊓ Ka j ⊓ Kb j) : ℝ) ≤ cd Y Kh + cd Y Ka + cd Y Kb := by
      exact_mod_cast hcK
    have r4 : (cdim (Y i) (Nh i) : ℝ) ≤ cd Y Nh := by exact_mod_cast hsingle
    have r5 : (0 : ℝ) ≤ cd Y (fun j => Nh j ⊓ Na j ⊓ Nb j) := Nat.cast_nonneg _
    refine (mul_le_mul_of_nonneg_left (c := (cd Y N2 : ℝ) - cd Y (fun j => Nh j ⊓ Na j ⊓ Nb j))
      ?_ hL0).trans (hN2c.trans ?_)
    · linarith
    · linarith

/-! ### Training tuples and anchors -/

section Select

variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {Λ : Type*} [AddCommGroup Λ] [Module F Λ]

/-- Training with a transcript of fixed length: labels `t k ∈ 𝒦` such that, inside
`V = V₀ ⊓ ⨅ k, Kf (t k)`, the mean codimension of `Kf h ⊔ Kf h'` is at most `β R`. -/
theorem train_tuple (𝒦 : Submodule F Λ) [Fintype 𝒦] (Kf : Λ → Submodule F E)
    (V₀ : Submodule F E) (R : ℕ) (hR : ∀ h ∈ 𝒦, cdim V₀ (Kf h) ≤ R) (β : ℝ) (hβ : 0 < β) :
    ∃ t : Fin (⌈1 / β⌉₊ + 1) → Λ, (∀ k, t k ∈ 𝒦) ∧
      ∑ h : 𝒦, ∑ h' : 𝒦, (cdim (V₀ ⊓ ⨅ k, Kf (t k))
        ((Kf h ⊓ (V₀ ⊓ ⨅ k, Kf (t k))) ⊔ (Kf h' ⊓ (V₀ ⊓ ⨅ k, Kf (t k)))) : ℝ) ≤
        β * R * (Fintype.card 𝒦 : ℝ) ^ 2 := by
  classical
  set Vs : Finset 𝒦 → Submodule F E := fun s => V₀ ⊓ ⨅ k ∈ s, Kf (k : Λ) with hVs
  obtain ⟨s, hs0, hcard, hsum⟩ := training_gen (fun s (h : 𝒦) => cdim (Vs s) (Kf h)) R {0}
    (fun h => (cdim_mono_left inf_le_left _).trans (hR h h.2)) β hβ
  have hne : (0 : 𝒦) ∈ s := hs0 (Finset.mem_singleton_self _)
  rw [Finset.card_singleton] at hcard
  obtain ⟨t, ht1, ht2⟩ : ∃ t : Fin (⌈1 / β⌉₊ + 1) → 𝒦, (∀ k, t k ∈ s) ∧ ∀ x ∈ s, ∃ k, t k = x := by
    have e := s.equivFin
    refine ⟨fun k => if h : k.val < s.card then (e.symm ⟨k, h⟩ : 𝒦) else 0, fun k => ?_,
      fun x hx => ?_⟩
    · by_cases h : k.val < s.card
      · simp only [h, dif_pos]; exact (e.symm ⟨k, h⟩).2
      · simp only [h, dif_neg, not_false_eq_true]; exact hne
    · have hlt := (e ⟨x, hx⟩).2
      refine ⟨⟨(e ⟨x, hx⟩).val, by omega⟩, ?_⟩
      simp only [hlt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
  have hV : (V₀ ⊓ ⨅ k, Kf (t k : Λ)) = Vs s := by
    rw [hVs]
    congr 1
    apply le_antisymm
    · refine le_iInf₂ fun x hx => ?_
      obtain ⟨k, rfl⟩ := ht2 x hx
      exact iInf_le _ k
    · exact le_iInf fun k => iInf₂_le (t k) (ht1 k)
  refine ⟨fun k => (t k : Λ), fun k => (t k).2, ?_⟩
  rw [hV]
  refine le_trans (le_of_eq ?_) hsum
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  have h1 := cdim_sub (Vs s) (Kf h) (Kf h')
  have h2 : Vs s ⊓ Kf h' = Vs (insert h' s) := by
    simp only [hVs]
    rw [Finset.iInf_insert, inf_assoc, inf_comm (Kf (h' : Λ))]
  rw [h2] at h1
  show _ = ((cdim (Vs s) (Kf h) : ℕ) : ℝ) - ((cdim (Vs (insert h' s)) (Kf h) : ℕ) : ℝ)
  rw [h1]
  push_cast
  ring

/-- Choice of the anchor by averaging. -/
theorem exists_anchor (𝒦 : Submodule F Λ) [Fintype 𝒦] (r : Λ → ℝ) (g : Λ → Λ → ℝ) (D : ℝ)
    (hg : ∑ h : 𝒦, ∑ h' : 𝒦, g h h' ≤ D * (Fintype.card 𝒦 : ℝ) ^ 2) :
    ∃ a ∈ 𝒦, ∑ h : 𝒦, (r a + r (h + a) + g h (h + a)) ≤
      2 * ∑ h : 𝒦, r h + D * Fintype.card 𝒦 := by
  have e1 : ∀ h : 𝒦, ∑ a : 𝒦, r ((h : Λ) + a) = ∑ h' : 𝒦, r h' := fun h =>
    Equiv.sum_comp (Equiv.addLeft h) (fun h' : 𝒦 => r (h' : Λ))
  have e2 : ∀ h : 𝒦, ∑ a : 𝒦, g h ((h : Λ) + a) = ∑ h' : 𝒦, g h h' := fun h =>
    Equiv.sum_comp (Equiv.addLeft h) (fun h' : 𝒦 => g h (h' : Λ))
  obtain ⟨a, ha⟩ := exists_le_avg (fun a : 𝒦 => ∑ h : 𝒦, (r a + r (h + a) + g h (h + a)))
    (2 * ∑ h : 𝒦, r h + D * Fintype.card 𝒦) (by
      have h1 : ∑ a : 𝒦, ∑ h : 𝒦, (r a + r (h + a) + g h (h + a)) =
          Fintype.card 𝒦 * ∑ h : 𝒦, r h + Fintype.card 𝒦 * ∑ h : 𝒦, r h +
            ∑ h : 𝒦, ∑ h' : 𝒦, g h h' := by
        have hA : ∑ a : 𝒦, ∑ _h : 𝒦, r a = Fintype.card 𝒦 * ∑ h : 𝒦, r h := by
          rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hB : ∑ a : 𝒦, ∑ h : 𝒦, r ((h : Λ) + a) = Fintype.card 𝒦 * ∑ h : 𝒦, r h := by
          rw [Finset.sum_comm]
          simp only [e1]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hC : ∑ a : 𝒦, ∑ h : 𝒦, g h ((h : Λ) + a) = ∑ h : 𝒦, ∑ h' : 𝒦, g h h' := by
          rw [Finset.sum_comm]
          simp only [e2]
        simp only [Finset.sum_add_distrib]
        rw [hA, hB, hC]
      rw [h1]
      nlinarith)
  exact ⟨a, a.2, ha⟩

end Select

/-! ### Tables of presentations and the shift stage -/

section Table

variable {Λ : Type*} [AddCommGroup Λ]

/-- A table of presentations: for the labels `h` with `has h`, coefficient maps `τ h` and boxes
`N h` (small codimension), `K h` (supports) such that `T h - Φ(τ h)` vanishes on `N h ⊓ Y` when
the set of slots lying in `K h` is in the family `𝒰`. -/
structure Tab (S : Sys F G ι) (𝒬 : Fin 3 → Submodule F (ι → F)) (T : Λ → (∀ i, G i) → F)
    (𝒰 : (Fin 3 → Prop) → Prop) (Y : Box F G) (R : ℕ) where
  has : Λ → Prop
  τ : Λ → ∀ u, G u →ₗ[F] (ι → F)
  N : Λ → Box F G
  K : Λ → Box F G
  hτ : ∀ h, has h → ∀ u y, τ h u y ∈ 𝒬 u
  van : ∀ h, has h → ∀ x, InBox (N h) x → InBox Y x → 𝒰 (fun i => x i ∈ K h i) →
    T h x = S.Phi (τ h) x
  hK : ∀ h, has h → ∀ i, cdim (Y i) (K h i) ≤ R

/-- The fixed box after a shift at the slot `i`: training kernels in the slot `i`, the supports
of the anchor in the other slots. -/
def shiftBox (Y : Box F G) (K : Λ → Box F G) (i : Fin 3) {n : ℕ} (t : Fin n → Λ) (a : Λ) :
    Box F G :=
  fun j => Y j ⊓ (if j = i then ⨅ k, K (t k) j else K a j)

theorem shiftBox_self (Y : Box F G) (K : Λ → Box F G) (i : Fin 3) {n : ℕ} (t : Fin n → Λ)
    (a : Λ) : shiftBox Y K i t a i = Y i ⊓ ⨅ k, K (t k) i := by
  simp [shiftBox]

theorem shiftBox_le (Y : Box F G) (K : Λ → Box F G) (i : Fin 3) {n : ℕ} (t : Fin n → Λ)
    (a : Λ) (j : Fin 3) : shiftBox Y K i t a j ≤ Y j := inf_le_left

/-- The specification of the table after a shift. -/
def ShiftSpec {S : Sys F G ι} {𝒬 : Fin 3 → Submodule F (ι → F)} {T : Λ → (∀ i, G i) → F}
    {𝒰 𝒰' : (Fin 3 → Prop) → Prop} {Y Y' : Box F G} {R R' : ℕ} (Yr : Box F G) (L : ℝ) (i : Fin 3)
    (a : Λ) (𝔗 : Tab S 𝒬 T 𝒰 Y R) (𝔗' : Tab S 𝒬 T 𝒰' Y' R') : Prop :=
  (∀ h, 𝔗'.has h ↔ (𝔗.has h ∧ 𝔗.has a ∧ 𝔗.has (h + a))) ∧
    ∀ h, 𝔗.has h → 𝔗.has a → 𝔗.has (h + a) →
      L * ((cd Y' (𝔗'.N h) : ℝ) - (2 * cd Y (𝔗.N h) + cd Y (𝔗.N a) + cd Y (𝔗.N (h + a)) +
          cdim (Y' i) ((𝔗.K h i ⊓ Y' i) ⊔ (𝔗.K (h + a) i ⊓ Y' i)))) ≤
        6 * ((cd Yr Y : ℝ) + cd Y (𝔗.N h) + cd Y (𝔗.N a) + cd Y (𝔗.N (h + a)) + 9 * R)

theorem cd_le_three (Y K : Box F G) (R : ℕ) (h : ∀ i, cdim (Y i) (K i) ≤ R) : cd Y K ≤ 3 * R := by
  unfold cd
  rw [Fin.sum_univ_three]
  have := h 0; have := h 1; have := h 2
  omega

/-- **The shift stage, deterministic part**: the new table depends only on the old table, the
training tuple and the anchor. -/
theorem Tab.shift (S : Sys F G ι) {𝒬 : Fin 3 → Submodule F (ι → F)}
    (h𝒬 : ∀ u, 𝒬 u ≤ S.supp u) {Yr : Box F G} {L : ℝ} (hs : S.Slope 𝒬 Yr L) (hL : 5 ≤ L)
    {T : Λ → (∀ i, G i) → F} (hTadd : ∀ a b x, T (a + b) x = T a x + T b x)
    (hTlin : ∀ a i x, IsLinearMap F (fun y => T a (Function.update x i y)))
    {𝒰 : (Fin 3 → Prop) → Prop} (hmono : ∀ P Q : Fin 3 → Prop, (∀ j, P j → Q j) → 𝒰 P → 𝒰 Q)
    (hV2 : ∀ P : Fin 3 → Prop, (∃ i j, i ≠ j ∧ P i ∧ P j) → 𝒰 P) (i : Fin 3)
    (h𝒰i : 𝒰 (fun j => j ≠ i)) {Y : Box F G} (hY : ∀ j, Y j ≤ Yr j) {R : ℕ}
    (𝔗 : Tab S 𝒬 T 𝒰 Y R) {n : ℕ} (t : Fin n → Λ) (a : Λ) :
    ∃ 𝔗' : Tab S 𝒬 T (fun P => 𝒰 (fun j => j = i ∨ P j)) (shiftBox Y 𝔗.K i t a) (2 * R),
      ShiftSpec Yr L i a 𝔗 𝔗' := by
  classical
  have hY' : ∀ j, shiftBox Y 𝔗.K i t a j ≤ Y j := fun j => inf_le_left
  have hY'a : ∀ j, j ≠ i → shiftBox Y 𝔗.K i t a j ≤ 𝔗.K a j := fun j hj => by
    simp only [shiftBox, hj, if_false]
    exact inf_le_right
  have key : ∀ h, 𝔗.has h ∧ 𝔗.has a ∧ 𝔗.has (h + a) → ∃ N' : Box F G,
      (∀ x, InBox N' x → InBox (shiftBox Y 𝔗.K i t a) x →
        𝒰 (fun j => j = i ∨ x j ∈ 𝔗.K h j ⊓ 𝔗.K (h + a) j) →
        T h x - S.Phi (𝔗.τ h) x = 0) ∧
      L * ((cd (shiftBox Y 𝔗.K i t a) N' : ℝ) - (2 * cd Y (𝔗.N h) + cd Y (𝔗.N a) +
          cd Y (𝔗.N (h + a)) + cdim (shiftBox Y 𝔗.K i t a i)
            ((𝔗.K h i ⊓ shiftBox Y 𝔗.K i t a i) ⊔ (𝔗.K (h + a) i ⊓ shiftBox Y 𝔗.K i t a i)))) ≤
        6 * ((cd Yr Y : ℝ) + cd Y (𝔗.N h) + cd Y (𝔗.N a) + cd Y (𝔗.N (h + a)) +
          cd Y (𝔗.K h) + cd Y (𝔗.K a) + cd Y (𝔗.K (h + a))) := by
    rintro h ⟨hh, ha, hb⟩
    refine shift_one S h𝒬 hs hL hmono hV2 i h𝒰i (fun x => T h x - S.Phi (𝔗.τ h) x)
      (fun x => T a x - S.Phi (𝔗.τ a) x) (fun x => T (h + a) x - S.Phi (𝔗.τ (h + a)) x)
      (fun x => ⟨fun y z => ?_, fun c y => ?_⟩) (-(𝔗.τ h + 𝔗.τ a - 𝔗.τ (h + a)))
      (fun u y => ?_) (fun x => ?_) Y _ (𝔗.N h) (𝔗.N a) (𝔗.N (h + a)) (𝔗.K h) (𝔗.K a)
      (𝔗.K (h + a)) hY hY' hY'a
      (fun x hN hYx hp => sub_eq_zero.2 (𝔗.van h hh x hN hYx hp))
      (fun x hN hYx hp => sub_eq_zero.2 (𝔗.van a ha x hN hYx hp))
      (fun x hN hYx hp => sub_eq_zero.2 (𝔗.van (h + a) hb x hN hYx hp))
    · simp only [(hTlin h i x).map_add, (S.Phi_lin (𝔗.τ h) i x).map_add]
      ring
    · simp only [(hTlin h i x).map_smul, (S.Phi_lin (𝔗.τ h) i x).map_smul, smul_eq_mul]
      ring
    · exact (𝒬 u).neg_mem ((𝒬 u).sub_mem ((𝒬 u).add_mem (𝔗.hτ h hh u y) (𝔗.hτ a ha u y))
        (𝔗.hτ (h + a) hb u y))
    · rw [Sys.Phi_neg, Sys.Phi_sub, Sys.Phi_add, hTadd]
      ring
  choose! Nf hNf1 hNf2 using key
  refine ⟨{ has := fun h => 𝔗.has h ∧ 𝔗.has a ∧ 𝔗.has (h + a)
            τ := 𝔗.τ
            N := Nf
            K := fun h j => 𝔗.K h j ⊓ 𝔗.K (h + a) j
            hτ := fun h hh => 𝔗.hτ h hh.1
            van := fun h hh x hN hYx hp => sub_eq_zero.1 (hNf1 h hh x hN hYx hp)
            hK := fun h hh j => by
              have h1 := cdim_inf_le (shiftBox Y 𝔗.K i t a j) (𝔗.K h j) (𝔗.K (h + a) j)
              have h2 := (cdim_mono_left (hY' j) (𝔗.K h j)).trans (𝔗.hK h hh.1 j)
              have h3 := (cdim_mono_left (hY' j) (𝔗.K (h + a) j)).trans (𝔗.hK _ hh.2.2 j)
              omega }, fun h => Iff.rfl, fun h hh ha hb => ?_⟩
  refine (hNf2 h ⟨hh, ha, hb⟩).trans ?_
  have k1 : (cd Y (𝔗.K h) : ℝ) ≤ 3 * R := by exact_mod_cast cd_le_three _ _ _ (𝔗.hK h hh)
  have k2 : (cd Y (𝔗.K a) : ℝ) ≤ 3 * R := by exact_mod_cast cd_le_three _ _ _ (𝔗.hK a ha)
  have k3 : (cd Y (𝔗.K (h + a)) : ℝ) ≤ 3 * R := by exact_mod_cast cd_le_three _ _ _ (𝔗.hK _ hb)
  linarith

/-- **The shift stage, quantitative part**: a training tuple and an anchor in `𝒦` for which
every table satisfying the specification has small mean codimension over `𝒦`. -/
theorem Tab.shift_mean [Module F Λ] {S : Sys F G ι} {𝒬 : Fin 3 → Submodule F (ι → F)}
    {T : Λ → (∀ i, G i) → F} {𝒰 𝒰' : (Fin 3 → Prop) → Prop} {Y : Box F G} {R R' : ℕ}
    (Yr : Box F G) {L : ℝ} (hL : 6 ≤ L) (i : Fin 3) (𝔗 : Tab S 𝒬 T 𝒰 Y R)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
      ∀ 𝔗' : Tab S 𝒬 T 𝒰' (shiftBox Y 𝔗.K i t a) R', ShiftSpec Yr L i a 𝔗 𝔗' →
        ∑ h : 𝒦, (cd (shiftBox Y 𝔗.K i t a) (𝔗'.N h) : ℝ) ≤
          7 * ∑ h : 𝒦, (cd Y (𝔗.N h) : ℝ) +
            Fintype.card 𝒦 * (β * R + 6 * ((cd Yr Y : ℝ) + 9 * R) / L) := by
  classical
  obtain ⟨t, ht, htsum⟩ := train_tuple 𝒦 (fun h => 𝔗.K h i) (Y i) R
    (fun h hh => 𝔗.hK h (h𝒦 h hh) i) β hβ
  set V := Y i ⊓ ⨅ k, 𝔗.K (t k) i with hV
  obtain ⟨a, ha, hasum⟩ := exists_anchor 𝒦 (fun h => 2 * (cd Y (𝔗.N h) : ℝ))
    (fun h h' => (cdim V ((𝔗.K h i ⊓ V) ⊔ (𝔗.K h' i ⊓ V)) : ℝ)) (β * R) htsum
  refine ⟨t, a, ht, ha, fun 𝔗' hspec => ?_⟩
  have hLpos : (0 : ℝ) < L := by linarith
  have hVe : shiftBox Y 𝔗.K i t a i = V := shiftBox_self _ _ _ _ _
  have hone : ∀ h : 𝒦, (cd (shiftBox Y 𝔗.K i t a) (𝔗'.N h) : ℝ) ≤
      3 * (cd Y (𝔗.N h) : ℝ) + (2 * (cd Y (𝔗.N a) : ℝ) + 2 * (cd Y (𝔗.N (h + a)) : ℝ) +
        (cdim V ((𝔗.K h i ⊓ V) ⊔ (𝔗.K ((h : Λ) + a) i ⊓ V)) : ℝ)) +
        6 * ((cd Yr Y : ℝ) + 9 * R) / L := by
    intro h
    have hb := hspec.2 h (h𝒦 h h.2) (h𝒦 a ha) (h𝒦 _ (𝒦.add_mem h.2 ha))
    rw [hVe] at hb
    set rh : ℝ := (cd Y (𝔗.N h) : ℝ)
    set ra : ℝ := (cd Y (𝔗.N a) : ℝ)
    set rb : ℝ := (cd Y (𝔗.N ((h : Λ) + a)) : ℝ)
    have hrh : 0 ≤ rh := Nat.cast_nonneg _
    have hra : 0 ≤ ra := Nat.cast_nonneg _
    have hrb : 0 ≤ rb := Nat.cast_nonneg _
    have e : 6 * ((cd Yr Y : ℝ) + 9 * R) / L * L = 6 * ((cd Yr Y : ℝ) + 9 * R) :=
      div_mul_cancel₀ _ hLpos.ne'
    have h3 : 6 * (rh + ra + rb) ≤ L * (rh + ra + rb) :=
      mul_le_mul_of_nonneg_right hL (by linarith)
    by_contra hcon
    push Not at hcon
    have h4 := mul_lt_mul_of_pos_left hcon hLpos
    nlinarith
  calc ∑ h : 𝒦, (cd (shiftBox Y 𝔗.K i t a) (𝔗'.N h) : ℝ)
      ≤ ∑ h : 𝒦, (3 * (cd Y (𝔗.N h) : ℝ) + (2 * (cd Y (𝔗.N a) : ℝ) +
          2 * (cd Y (𝔗.N (h + a)) : ℝ) +
          (cdim V ((𝔗.K h i ⊓ V) ⊔ (𝔗.K ((h : Λ) + a) i ⊓ V)) : ℝ)) +
          6 * ((cd Yr Y : ℝ) + 9 * R) / L) := Finset.sum_le_sum fun h _ => hone h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum] at hasum
      linarith

end Table

end Stage

end RestrictedKAP.PIT.RanSteps.Three
