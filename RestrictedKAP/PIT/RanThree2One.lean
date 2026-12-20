module

public import RestrictedKAP.PIT.RanThree2Stage

/-!
# Arity three, dual form: stage 1 (unary supports, the only stage creating binary factors)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module

section Aux

variable {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

theorem cdim_le_quot (V A : Submodule F E) : cdim V A ≤ finrank F (E ⧸ A) := by
  have h1 := cdim_mono_left (le_top : V ≤ ⊤) A
  have h2 := cdim_add (⊤ : Submodule F E) A
  rw [inf_top_eq, finrank_top] at h2
  have h3 := Submodule.finrank_quotient_add_finrank A
  omega

/-- Coordinates modulo a subspace of codimension `≤ n`, padded to length `n`. -/
theorem exists_coords (K : Submodule F E) (n : ℕ) :
    ∃ (e : (Fin n → F) →ₗ[F] E) (ℓ : E →ₗ[F] (Fin n → F)),
      finrank F (E ⧸ K) ≤ n → ∀ y, y - e (ℓ y) ∈ K := by
  by_cases h : finrank F (E ⧸ K) ≤ n
  · let b := Module.finBasis F (E ⧸ K)
    let π : (Fin n → F) →ₗ[F] E ⧸ K :=
      b.equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft F F (Fin.castLE h)
    have hπ : Function.Surjective π := b.equivFun.symm.surjective.comp
      (LinearMap.funLeft_surjective_of_injective F F _ (Fin.castLE_injective h))
    obtain ⟨j, hj⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hπ)
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective K.mkQ (Submodule.range_mkQ K)
    refine ⟨σ ∘ₗ π, j ∘ₗ K.mkQ, fun _ y => ?_⟩
    have h1 : K.mkQ (σ (π (j (K.mkQ y)))) = π (j (K.mkQ y)) :=
      congrArg (fun f => f (π (j (K.mkQ y)))) hσ
    have h2 : π (j (K.mkQ y)) = K.mkQ y := congrArg (fun f => f (K.mkQ y)) hj
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, h1, h2, sub_self]
  · exact ⟨0, 0, fun h' => absurd h' h⟩

end Aux

section One

variable {F : Type*} [Field F] {G : Fin 3 → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]
  [∀ i, FiniteDimensional F (G i)] {ι : Type*} [Fintype ι]

theorem Sys.Phi_single [DecidableEq ι] (S : Sys F G ι) (s : Fin 3) (f : G s →ₗ[F] (ι → F))
    (x : ∀ i, G i) :
    S.Phi (Function.update 0 s f) x = ∑ j, if S.v j = s then f (x s) j * S.φ j x else 0 := by
  unfold Sys.Phi
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : S.v j = s
  · subst hj
    simp
  · simp [Function.update_of_ne hj, hj]

theorem Sys.Phi_update_eq (S : Sys F G ι) (τ : ∀ u, G u →ₗ[F] (ι → F)) (s : Fin 3)
    (x : ∀ i, G i) (y : G s) (h0 : ∀ u, u ≠ s → τ u (x u) = 0) :
    S.Phi τ (Function.update x s y) = ∑ j, if S.v j = s then τ s y j * S.φ j x else 0 := by
  unfold Sys.Phi
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : S.v j = s
  · subst hj
    rw [if_pos rfl, Function.update_self,
      S.indep j (Function.update x (S.v j) y) x (fun i hi => Function.update_of_ne hi _ _)]
  · rw [if_neg hj, Function.update_of_ne hj, h0 _ hj]
    simp

/-- **Lemma R for `S = {s}`, first half** (dual form): if `∑_u D u = Φτ` on `Y₀` and `D u`
vanishes when the slot `u` is in `K u`, then on a box `N1` of small codimension `τ u` vanishes on
`K u`. -/
theorem stage1_core (S : Sys F G ι) {Y₀ : Box F G} {L : ℝ} (hs : S.Slope S.supp Y₀ L)
    (hL : 5 ≤ L) (D : Fin 3 → (∀ i, G i) → F) (K : Box F G)
    (hD : ∀ u x, x u ∈ K u → D u x = 0) (τ : ∀ u, G u →ₗ[F] (ι → F))
    (hτ : ∀ u y, τ u y ∈ S.supp u) (hsum : ∀ x, InBox Y₀ x → ∑ u, D u x = S.Phi τ x) :
    ∃ N1 : Box F G, (∀ u y, y ∈ N1 u → y ∈ Y₀ u → y ∈ K u → τ u y = 0) ∧
      ∀ Y : Box F G, (L - 2) * (cd Y N1 : ℝ) ≤ 2 * cd Y₀ K := by
  classical
  have h1 : ∀ u, L * finrank F ↥((Y₀ u ⊓ K u).map (τ u)) ≤ ∑ j, if j = u then (0 : ℝ) else
      ((cdim (Y₀ j) (Y₀ j ⊓ K j) : ℝ) + finrank F ↥(((Y₀ j ⊓ K j) ⊓ Y₀ j).map (τ j))) := fun u =>
    S.pair_bound (fun _ => le_rfl) hs τ hτ u (Y₀ u ⊓ K u) (fun j => Y₀ j ⊓ K j) (fun x hxu hx => by
      have hall : ∀ j, x j ∈ Y₀ j ⊓ K j := fun j => by
        rcases eq_or_ne j u with rfl | hj
        · exact hxu
        · exact (hx j hj).1
      rw [← hsum x (fun j => (hall j).1)]
      exact Finset.sum_eq_zero fun u _ => hD u x (hall u).2)
  have hm : ∀ j, (finrank F ↥(((Y₀ j ⊓ K j) ⊓ Y₀ j).map (τ j)) : ℝ) ≤
      finrank F ↥((Y₀ j ⊓ K j).map (τ j)) := fun j => by
    exact_mod_cast Submodule.finrank_mono (Submodule.map_mono inf_le_left)
  have hc : ∀ j, cdim (Y₀ j) (Y₀ j ⊓ K j) = cdim (Y₀ j) (K j) := fun j => cdim_inf_self' _ _
  choose N1 hN1a hN1b using fun u => exists_ker_on (τ u) (Y₀ u ⊓ K u)
  refine ⟨N1, fun u y hy hy0 hyK => hN1a u y hy ⟨hy0, hyK⟩, fun Y => ?_⟩
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have m0 := hm 0; have m1 := hm 1; have m2 := hm 2
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true,
    show ((1 : Fin 3) = 0) = False from by simp, show ((2 : Fin 3) = 0) = False from by simp,
    show ((0 : Fin 3) = 1) = False from by simp, show ((2 : Fin 3) = 1) = False from by simp,
    show ((0 : Fin 3) = 2) = False from by simp, show ((1 : Fin 3) = 2) = False from by simp,
    ite_false, zero_add, add_zero, hc] at a0 a1 a2
  have n0 : (cdim (Y 0) (N1 0) : ℝ) ≤ finrank F ↥((Y₀ 0 ⊓ K 0).map (τ 0)) := by
    exact_mod_cast hN1b 0 (Y 0)
  have n1 : (cdim (Y 1) (N1 1) : ℝ) ≤ finrank F ↥((Y₀ 1 ⊓ K 1).map (τ 1)) := by
    exact_mod_cast hN1b 1 (Y 1)
  have n2 : (cdim (Y 2) (N1 2) : ℝ) ≤ finrank F ↥((Y₀ 2 ⊓ K 2).map (τ 2)) := by
    exact_mod_cast hN1b 2 (Y 2)
  unfold cd
  simp only [Fin.sum_univ_three]
  push_cast
  have p0 : (0 : ℝ) ≤ cdim (Y 0) (N1 0) := Nat.cast_nonneg _
  have p1 : (0 : ℝ) ≤ cdim (Y 1) (N1 1) := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ cdim (Y 2) (N1 2) := Nat.cast_nonneg _
  have hL2 : (0 : ℝ) ≤ L - 2 := by linarith
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add n0 n1) n2) hL2
  nlinarith

theorem cdim_iInf3 {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V : Submodule F E) (f : Fin 3 → Submodule F E) : cdim V (⨅ s, f s) ≤ ∑ s, cdim V (f s) := by
  have h : f 0 ⊓ f 1 ⊓ f 2 ≤ ⨅ s, f s := le_iInf fun s => by
    fin_cases s
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right
  have h1 := cdim_anti V h
  have h2 := cdim_inf_le V (f 0 ⊓ f 1) (f 2)
  have h3 := cdim_inf_le V (f 0) (f 1)
  rw [Fin.sum_univ_three]
  omega

theorem cd_iInf3 (Y : Box F G) (N : Fin 3 → Box F G) :
    cd Y (fun j => ⨅ s, N s j) ≤ ∑ s, cd Y (N s) := by
  unfold cd
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => cdim_iInf3 _ _

/-- **Stage 1 for one slot** (dual form of Lemma R for `S = {s}` and the shift removal). -/
theorem stage1_slot [DecidableEq ι] (S : Sys F G ι) {Y₀ : Box F G} {L : ℝ}
    (hs : S.Slope S.supp Y₀ L) (hL : 5 ≤ L) (s : Fin 3)
    (Ah Aa Ab : Fin 3 → (∀ i, G i) → F) (Kh Ka Kb : Box F G)
    (hlinh : ∀ x, IsLinearMap F (fun y => Ah s (Function.update x s y)))
    (vh : ∀ u x, x u ∈ Kh u → Ah u x = 0) (va : ∀ u x, x u ∈ Ka u → Aa u x = 0)
    (vb : ∀ u x, x u ∈ Kb u → Ab u x = 0)
    (τ : ∀ u, G u →ₗ[F] (ι → F)) (hτ : ∀ u y, τ u y ∈ S.supp u)
    (hsum : ∀ x, InBox Y₀ x → ∑ u, (Ah u x + Aa u x - Ab u x) = S.Phi τ x)
    (Y₁ : Box F G) (hY₁ : ∀ j, Y₁ j ≤ Y₀ j) :
    ∃ (M : G s →ₗ[F] G s) (N : Box F G),
      (∀ x, M x ∈ Y₁ s) ∧
      (∀ x, InBox N x → InBox Y₁ x →
        (M (x s) ∈ Kh s ⊓ Ka s ⊓ Kb s ∨ ∀ j, j ≠ s → x j ∈ Kh j ⊓ Ka j ⊓ Kb j) →
        Ah s x - S.Phi (Function.update 0 s (τ s ∘ₗ M)) x +
          Aa s (Function.update x s (M (x s))) = 0) ∧
      (L - 2) * ((cd Y₁ N : ℝ) - cdim (Y₁ s) ((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s))) ≤
        2 * ((cd Y₀ Kh : ℝ) + cd Y₀ Ka + cd Y₀ Kb) := by
  obtain ⟨N1, hN1a, hN1b⟩ := stage1_core S hs hL (fun u x => Ah u x + Aa u x - Ab u x)
    (fun j => Kh j ⊓ Ka j ⊓ Kb j) (fun u x hx => by
      rw [vh u x hx.1.1, va u x hx.1.2, vb u x hx.2]; ring) τ hτ hsum
  obtain ⟨M, hMB, hMA⟩ := exists_shift (Kh s ⊓ Y₁ s) (Kb s ⊓ Y₁ s)
  refine ⟨M, Function.update N1 s (((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s)) ⊓ (N1 s).comap M),
    fun x => (hMB x).2, ?_, ?_⟩
  · intro x hxN hxY hpat
    have hxs := hxN s
    rw [Function.update_self] at hxs
    have hxj : ∀ j, j ≠ s → x j ∈ N1 j := fun j hj => by
      have := hxN j
      rwa [Function.update_of_ne hj] at this
    have hsplit : Ah s x = Ah s (Function.update x s (M (x s))) +
        Ah s (Function.update x s (x s - M (x s))) := by
      have := (hlinh x).map_add (M (x s)) (x s - M (x s))
      simp only [add_sub_cancel, Function.update_eq_self] at this
      exact this
    have hD0 : Ah s (Function.update x s (x s - M (x s))) = 0 :=
      vh s _ (by rw [Function.update_self]; exact (hMA _ hxs.1).1)
    have hb0 : Ab s (Function.update x s (M (x s))) = 0 :=
      vb s _ (by rw [Function.update_self]; exact (hMB _).1)
    have hxMY : InBox Y₀ (Function.update x s (M (x s))) := fun j => by
      rcases eq_or_ne j s with rfl | hj
      · rw [Function.update_self]; exact hY₁ _ (hMB _).2
      · rw [Function.update_of_ne hj]; exact hY₁ j (hxY j)
    have key : Ah s (Function.update x s (M (x s))) + Aa s (Function.update x s (M (x s))) -
        Ab s (Function.update x s (M (x s))) = S.Phi (Function.update 0 s (τ s ∘ₗ M)) x := by
      rw [Sys.Phi_single]
      rcases hpat with h1 | h2
      · have hτ0 : τ s (M (x s)) = 0 := hN1a s _ hxs.2 (hY₁ _ (hMB _).2) h1
        rw [vh s _ (by rw [Function.update_self]; exact h1.1.1),
          va s _ (by rw [Function.update_self]; exact h1.1.2),
          vb s _ (by rw [Function.update_self]; exact h1.2)]
        simp [hτ0]
      · have hu : ∀ u, u ≠ s → τ u (x u) = 0 := fun u hu =>
          hN1a u _ (hxj u hu) (hY₁ u (hxY u)) (h2 u hu)
        have e1 := hsum _ hxMY
        rw [S.Phi_update_eq τ s x (M (x s)) hu] at e1
        have e2 : ∑ u, (Ah u (Function.update x s (M (x s))) +
            Aa u (Function.update x s (M (x s))) - Ab u (Function.update x s (M (x s)))) =
            Ah s (Function.update x s (M (x s))) + Aa s (Function.update x s (M (x s))) -
              Ab s (Function.update x s (M (x s))) :=
          Finset.sum_eq_single s (fun u _ hu' => by
            have hk := h2 u hu'
            rw [vh u _ (by rw [Function.update_of_ne hu']; exact hk.1.1),
              va u _ (by rw [Function.update_of_ne hu']; exact hk.1.2),
              vb u _ (by rw [Function.update_of_ne hu']; exact hk.2)]
            ring) (fun h => absurd (Finset.mem_univ _) h)
        rw [e2] at e1
        rw [e1]
        simp
    rw [hsplit, hD0, add_zero, ← key, hb0]
    ring
  · have hc : cd Y₁ (Function.update N1 s
        (((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s)) ⊓ (N1 s).comap M)) ≤
        cd Y₁ N1 + cdim (Y₁ s) ((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s)) := by
      have key : ∀ j, cdim (Y₁ j) (Function.update N1 s
          (((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s)) ⊓ (N1 s).comap M) j) ≤ cdim (Y₁ j) (N1 j) +
          (if j = s then cdim (Y₁ s) ((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s)) else 0) := by
        intro j
        rcases eq_or_ne j s with rfl | hj
        · rw [Function.update_self, if_pos rfl]
          have h2 := cdim_inf_le (Y₁ j) ((Kh j ⊓ Y₁ j) ⊔ (Kb j ⊓ Y₁ j)) ((N1 j).comap M)
          have h3 := cdim_comap (V := Y₁ j) (V' := Y₁ j) M (fun x _ => (hMB x).2) (N1 j)
          omega
        · rw [Function.update_of_ne hj, if_neg hj]
          omega
      unfold cd
      refine (Finset.sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      simp
    have hcK : cd Y₀ (fun j => Kh j ⊓ Ka j ⊓ Kb j) ≤ cd Y₀ Kh + cd Y₀ Ka + cd Y₀ Kb := by
      have h1 := cd_inf_le Y₀ (fun j => Kh j ⊓ Ka j) Kb
      have h2 := cd_inf_le Y₀ Kh Ka
      omega
    have r1 : (cd Y₁ (Function.update N1 s
        (((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s)) ⊓ (N1 s).comap M)) : ℝ) ≤
        cd Y₁ N1 + cdim (Y₁ s) ((Kh s ⊓ Y₁ s) ⊔ (Kb s ⊓ Y₁ s)) := by exact_mod_cast hc
    have r2 : (cd Y₀ (fun j => Kh j ⊓ Ka j ⊓ Kb j) : ℝ) ≤ cd Y₀ Kh + cd Y₀ Ka + cd Y₀ Kb := by
      exact_mod_cast hcK
    have r3 := hN1b Y₁
    have hL2 : (0 : ℝ) ≤ L - 2 := by linarith
    refine (mul_le_mul_of_nonneg_left (c := (cd Y₁ N1 : ℝ)) (by linarith) hL2).trans ?_
    linarith

/-! ### The stage-1 table and the stage -/

section Table1

variable {Λ : Type*} [AddCommGroup Λ]

/-- The initial table: `T h - Φ(τ h) = A h 0 + A h 1 + A h 2` on `Y₀`, where `A h s` vanishes
when the slot `s` is in `K h s` (slices grouped by the slot of their unary factor). -/
structure Tab1 (S : Sys F G ι) (T : Λ → (∀ i, G i) → F) (Y₀ : Box F G) (R₀ : ℕ) where
  has : Λ → Prop
  τ : Λ → ∀ u, G u →ₗ[F] (ι → F)
  A : Λ → Fin 3 → (∀ i, G i) → F
  K : Λ → Box F G
  hτ : ∀ h, has h → ∀ u y, τ h u y ∈ S.supp u
  hlin : ∀ h s i x, IsLinearMap F (fun y => A h s (Function.update x i y))
  hvan : ∀ h, has h → ∀ s x, x s ∈ K h s → A h s x = 0
  hsum : ∀ h, has h → ∀ x, InBox Y₀ x → T h x - S.Phi (τ h) x = ∑ s, A h s x
  hK : ∀ h, has h → ∀ s, finrank F (G s ⧸ K h s) ≤ R₀

variable {S : Sys F G ι} {T : Λ → (∀ i, G i) → F} {Y₀ : Box F G} {R₀ : ℕ}

def Tab1.cE (𝔗 : Tab1 S T Y₀ R₀) (a : Fin 3 → Λ) (s : Fin 3) : (Fin R₀ → F) →ₗ[F] G s :=
  Classical.choose (exists_coords (𝔗.K (a s) s) R₀)

def Tab1.cL (𝔗 : Tab1 S T Y₀ R₀) (a : Fin 3 → Λ) (s : Fin 3) : G s →ₗ[F] (Fin R₀ → F) :=
  Classical.choose (Classical.choose_spec (exists_coords (𝔗.K (a s) s) R₀))

theorem Tab1.c_spec (𝔗 : Tab1 S T Y₀ R₀) (a : Fin 3 → Λ) (s : Fin 3)
    (h : finrank F (G s ⧸ 𝔗.K (a s) s) ≤ R₀) (y : G s) :
    y - 𝔗.cE a s (𝔗.cL a s y) ∈ 𝔗.K (a s) s :=
  Classical.choose_spec (Classical.choose_spec (exists_coords (𝔗.K (a s) s) R₀)) h y

/-- The binary system after stage 1: the old binaries and, for each slot `s`, `R₀` binaries cut
from the component `A (a s) s` of the anchor `a s`. -/
def Tab1.sys (𝔗 : Tab1 S T Y₀ R₀) (a : Fin 3 → Λ) : Sys F G (ι ⊕ (Fin 3 × Fin R₀)) where
  v := Sum.elim S.v Prod.fst
  φ := Sum.elim S.φ (fun sk x =>
    𝔗.A (a sk.1) sk.1 (Function.update x sk.1 (𝔗.cE a sk.1 (Pi.single sk.2 1))))
  indep := by
    rintro (j | ⟨s, k⟩) x y hxy
    · exact S.indep j x y hxy
    · show 𝔗.A _ _ _ = 𝔗.A _ _ _
      congr 1
      funext i
      rcases eq_or_ne i s with rfl | hi
      · simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact hxy i hi
  lin := by
    rintro (j | ⟨s, k⟩) i hi x
    · exact S.lin j i hi x
    · have h1 := 𝔗.hlin (a s) s i (Function.update x s (𝔗.cE a s (Pi.single k 1)))
      have e : (fun y => 𝔗.A (a s) s (Function.update (Function.update x i y) s
          (𝔗.cE a s (Pi.single k 1)))) = fun y => 𝔗.A (a s) s (Function.update
            (Function.update x s (𝔗.cE a s (Pi.single k 1))) i y) := by
        funext y
        have hi' : i ≠ s := hi
        rw [Function.update_comm hi']
      show IsLinearMap F (fun y => 𝔗.A (a s) s (Function.update (Function.update x i y) s
          (𝔗.cE a s (Pi.single k 1))))
      rw [e]
      exact h1

/-- The family "at least two slots". -/
def V2 : (Fin 3 → Prop) → Prop := fun P => ∃ i j, i ≠ j ∧ P i ∧ P j

/-- The fixed box after stage 1: a training kernel in each slot. -/
def box1 (Y₀ : Box F G) (K : Λ → Box F G) {n : ℕ} (t : Fin 3 → Fin n → Λ) : Box F G :=
  fun s => Y₀ s ⊓ ⨅ k, K (t s k) s

def Stage1Spec (L : ℝ) (a : Fin 3 → Λ) (𝔗 : Tab1 S T Y₀ R₀) {Y₁ : Box F G} {R' : ℕ}
    (𝔗' : Tab (𝔗.sys a) (𝔗.sys a).supp T V2 Y₁ R') : Prop :=
  (∀ h, 𝔗'.has h ↔ (𝔗.has h ∧ ∀ s, 𝔗.has (a s) ∧ 𝔗.has (h + a s))) ∧
    ∀ h, 𝔗'.has h → (L - 2) * ((cd Y₁ (𝔗'.N h) : ℝ) -
      ∑ s, (cdim (Y₁ s) ((𝔗.K h s ⊓ Y₁ s) ⊔ (𝔗.K (h + a s) s ⊓ Y₁ s)) : ℝ)) ≤ 54 * R₀

theorem fin3_other : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ c → d = a ∨ d = b := by
  decide

/-- **Stage 1, deterministic part.** -/
theorem Tab1.stage {L : ℝ} (hs : S.Slope S.supp Y₀ L) (hL : 5 ≤ L)
    (hTadd : ∀ a b x, T (a + b) x = T a x + T b x) (𝔗 : Tab1 S T Y₀ R₀) {n : ℕ}
    (t : Fin 3 → Fin n → Λ) (a : Fin 3 → Λ) :
    ∃ 𝔗' : Tab (𝔗.sys a) (𝔗.sys a).supp T V2 (box1 Y₀ 𝔗.K t) (12 * R₀),
      Stage1Spec L a 𝔗 𝔗' := by
  classical
  have hY₁ : ∀ j, box1 Y₀ 𝔗.K t j ≤ Y₀ j := fun j => inf_le_left
  have hcdK : ∀ h, 𝔗.has h → ∀ (Y : Box F G) u, cdim (Y u) (𝔗.K h u) ≤ R₀ := fun h hh Y u =>
    (cdim_le_quot _ _).trans (𝔗.hK h hh u)
  have key : ∀ h, (𝔗.has h ∧ ∀ s, 𝔗.has (a s) ∧ 𝔗.has (h + a s)) → ∀ s,
      ∃ (M : G s →ₗ[F] G s) (N : Box F G),
      (∀ x, M x ∈ box1 Y₀ 𝔗.K t s) ∧
      (∀ x, InBox N x → InBox (box1 Y₀ 𝔗.K t) x →
        (M (x s) ∈ 𝔗.K h s ⊓ 𝔗.K (a s) s ⊓ 𝔗.K (h + a s) s ∨
          ∀ j, j ≠ s → x j ∈ 𝔗.K h j ⊓ 𝔗.K (a s) j ⊓ 𝔗.K (h + a s) j) →
        𝔗.A h s x - S.Phi (Function.update 0 s
          ((-(𝔗.τ h + 𝔗.τ (a s) - 𝔗.τ (h + a s))) s ∘ₗ M)) x +
          𝔗.A (a s) s (Function.update x s (M (x s))) = 0) ∧
      (L - 2) * ((cd (box1 Y₀ 𝔗.K t) N : ℝ) - cdim (box1 Y₀ 𝔗.K t s)
        ((𝔗.K h s ⊓ box1 Y₀ 𝔗.K t s) ⊔ (𝔗.K (h + a s) s ⊓ box1 Y₀ 𝔗.K t s))) ≤
        2 * ((cd Y₀ (𝔗.K h) : ℝ) + cd Y₀ (𝔗.K (a s)) + cd Y₀ (𝔗.K (h + a s))) := by
    rintro h ⟨hh, has⟩ s
    refine stage1_slot S hs hL s (𝔗.A h) (𝔗.A (a s)) (𝔗.A (h + a s)) (𝔗.K h) (𝔗.K (a s))
      (𝔗.K (h + a s)) (𝔗.hlin h s s) (𝔗.hvan h hh) (𝔗.hvan _ (has s).1) (𝔗.hvan _ (has s).2)
      (-(𝔗.τ h + 𝔗.τ (a s) - 𝔗.τ (h + a s))) (fun u y => ?_) (fun x hx => ?_) _ hY₁
    · exact (S.supp u).neg_mem ((S.supp u).sub_mem ((S.supp u).add_mem (𝔗.hτ h hh u y)
        (𝔗.hτ _ (has s).1 u y)) (𝔗.hτ _ (has s).2 u y))
    · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← 𝔗.hsum h hh x hx,
        ← 𝔗.hsum _ (has s).1 x hx, ← 𝔗.hsum _ (has s).2 x hx, Sys.Phi_neg, Sys.Phi_sub,
        Sys.Phi_add, hTadd]
      ring
  choose! Mf Nf hM hvan hbound using key
  -- the new coefficient maps
  let τ' : Λ → ∀ u, G u →ₗ[F] (ι ⊕ (Fin 3 × Fin R₀) → F) := fun h u =>
    LinearMap.pi (Sum.elim
      (fun j => LinearMap.proj j ∘ₗ
        (𝔗.τ h u + (-(𝔗.τ h + 𝔗.τ (a u) - 𝔗.τ (h + a u))) u ∘ₗ Mf h u))
      (fun sk => if sk.1 = u then -(LinearMap.proj sk.2 ∘ₗ 𝔗.cL a u ∘ₗ Mf h u) else 0))
  have hτ'l : ∀ h u y j, τ' h u y (Sum.inl j) =
      𝔗.τ h u y j + (-(𝔗.τ h + 𝔗.τ (a u) - 𝔗.τ (h + a u))) u (Mf h u y) j := fun h u y j => rfl
  have hτ'r : ∀ h u y sk, τ' h u y (Sum.inr sk) =
      if sk.1 = u then -(𝔗.cL a u (Mf h u y) sk.2) else 0 := fun h u y sk => by
    show (if sk.1 = u then -(LinearMap.proj sk.2 ∘ₗ 𝔗.cL a u ∘ₗ Mf h u) else 0) y = _
    split_ifs <;> rfl
  refine ⟨{ has := fun h => 𝔗.has h ∧ ∀ s, 𝔗.has (a s) ∧ 𝔗.has (h + a s)
            τ := τ'
            N := fun h j => ⨅ s, Nf h s j
            K := fun h u => (𝔗.K h u ⊓ 𝔗.K (a u) u ⊓ 𝔗.K (h + a u) u).comap (Mf h u) ⊓
              ⨅ s, (𝔗.K h u ⊓ 𝔗.K (a s) u ⊓ 𝔗.K (h + a s) u)
            hτ := ?_
            van := ?_
            hK := ?_ }, fun h => Iff.rfl, ?_⟩
  · -- labels
    rintro h ⟨hh, has⟩ u y
    rw [Sys.mem_supp]
    rintro (j | sk) hj
    · have hj' : S.v j ≠ u := hj
      rw [hτ'l]
      have h1 := (S.mem_supp u _).1 (𝔗.hτ h hh u y) j hj'
      have h2 : (-(𝔗.τ h + 𝔗.τ (a u) - 𝔗.τ (h + a u))) u (Mf h u y) ∈ S.supp u :=
        (S.supp u).neg_mem ((S.supp u).sub_mem ((S.supp u).add_mem (𝔗.hτ h hh u _)
          (𝔗.hτ _ (has u).1 u _)) (𝔗.hτ _ (has u).2 u _))
      rw [h1, (S.mem_supp u _).1 h2 j hj', add_zero]
    · have hj' : sk.1 ≠ u := hj
      rw [hτ'r, if_neg hj']
  · -- vanishing
    rintro h ⟨hh, has⟩ x hxN hxY hpat
    have hslot : ∀ s, 𝔗.A h s x = S.Phi (Function.update 0 s
        ((-(𝔗.τ h + 𝔗.τ (a s) - 𝔗.τ (h + a s))) s ∘ₗ Mf h s)) x -
        𝔗.A (a s) s (Function.update x s (Mf h s (x s))) := by
      intro s
      have h1 := hvan h ⟨hh, has⟩ s x (fun j => (iInf_le (fun s => Nf h s j) s) (hxN j)) hxY (by
        obtain ⟨i, j, hij, hi, hj⟩ := hpat
        by_cases hsi : s = i
        · subst hsi; exact Or.inl hi.1
        · by_cases hsj : s = j
          · subst hsj; exact Or.inl hj.1
          · refine Or.inr fun j' hj' => ?_
            rcases fin3_other i j s j' hij hsi hsj hj' with rfl | rfl
            · exact (iInf_le (fun s => 𝔗.K h j' ⊓ 𝔗.K (a s) j' ⊓ 𝔗.K (h + a s) j') s) hi.2
            · exact (iInf_le (fun s => 𝔗.K h j' ⊓ 𝔗.K (a s) j' ⊓ 𝔗.K (h + a s) j') s) hj.2)
      linear_combination h1
    have hinl : ∑ j, τ' h (S.v j) (x (S.v j)) (Sum.inl j) * S.φ j x =
        S.Phi (𝔗.τ h) x + ∑ s, S.Phi (Function.update 0 s
          ((-(𝔗.τ h + 𝔗.τ (a s) - 𝔗.τ (h + a s))) s ∘ₗ Mf h s)) x := by
      simp only [Sys.Phi_single]
      rw [Finset.sum_comm]
      unfold Sys.Phi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hτ'l]
      simp only [LinearMap.coe_comp, Function.comp_apply]
      ring
    have hinr : ∑ sk : Fin 3 × Fin R₀, τ' h sk.1 (x sk.1) (Sum.inr sk) *
        𝔗.A (a sk.1) sk.1 (Function.update x sk.1 (𝔗.cE a sk.1 (Pi.single sk.2 1))) =
        -∑ s, 𝔗.A (a s) s (Function.update x s (Mf h s (x s))) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      set g : (Fin R₀ → F) →ₗ[F] F :=
        (IsLinearMap.mk' _ (𝔗.hlin (a s) s s x)) ∘ₗ 𝔗.cE a s with hg
      have hgc : ∀ c, g c = 𝔗.A (a s) s (Function.update x s (𝔗.cE a s c)) := fun c => rfl
      have h1 := LinearMap.pi_apply_eq_sum_univ g (𝔗.cL a s (Mf h s (x s)))
      have h2 : ∀ k : Fin R₀, (fun j => if k = j then (1 : F) else 0) = Pi.single k 1 := by
        intro k; funext j; simp [Pi.single_apply, eq_comm]
      simp only [h2, hgc, smul_eq_mul] at h1
      have h3 : 𝔗.A (a s) s (Function.update x s (Mf h s (x s))) =
          𝔗.A (a s) s (Function.update x s (𝔗.cE a s (𝔗.cL a s (Mf h s (x s))))) := by
        have hmem := 𝔗.c_spec a s (𝔗.hK _ (has s).1 s) (Mf h s (x s))
        have hadd := (𝔗.hlin (a s) s s x).map_add (𝔗.cE a s (𝔗.cL a s (Mf h s (x s))))
          (Mf h s (x s) - 𝔗.cE a s (𝔗.cL a s (Mf h s (x s))))
        rw [add_sub_cancel] at hadd
        have hz : 𝔗.A (a s) s (Function.update x s
            (Mf h s (x s) - 𝔗.cE a s (𝔗.cL a s (Mf h s (x s))))) = 0 :=
          𝔗.hvan _ (has s).1 s _ (by rw [Function.update_self]; exact hmem)
        rw [hadd, hz, add_zero]
      rw [h3, h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hτ'r, if_pos rfl]
      ring
    have hPhi : (𝔗.sys a).Phi (τ' h) x = S.Phi (𝔗.τ h) x + ∑ s, (S.Phi (Function.update 0 s
        ((-(𝔗.τ h + 𝔗.τ (a s) - 𝔗.τ (h + a s))) s ∘ₗ Mf h s)) x -
        𝔗.A (a s) s (Function.update x s (Mf h s (x s)))) := by
      rw [Finset.sum_sub_distrib, ← add_sub_assoc, ← hinl, sub_eq_add_neg, ← hinr]
      show ∑ idx, _ = _
      rw [Fintype.sum_sum_type]
      rfl
    have hT := 𝔗.hsum h hh x (fun j => hY₁ j (hxY j))
    rw [hPhi, ← Finset.sum_congr rfl (fun s _ => hslot s), ← hT]
    ring
  · -- supports
    rintro h ⟨hh, has⟩ u
    have h1 := cdim_inf_le (box1 Y₀ 𝔗.K t u)
      ((𝔗.K h u ⊓ 𝔗.K (a u) u ⊓ 𝔗.K (h + a u) u).comap (Mf h u))
      (⨅ s, (𝔗.K h u ⊓ 𝔗.K (a s) u ⊓ 𝔗.K (h + a s) u))
    have h2 := cdim_comap (V := box1 Y₀ 𝔗.K t u) (V' := box1 Y₀ 𝔗.K t u) (Mf h u)
      (fun x _ => hM h ⟨hh, has⟩ u x) (𝔗.K h u ⊓ 𝔗.K (a u) u ⊓ 𝔗.K (h + a u) u)
    have h3 := cdim_iInf3 (box1 Y₀ 𝔗.K t u)
      (fun s => 𝔗.K h u ⊓ 𝔗.K (a s) u ⊓ 𝔗.K (h + a s) u)
    have h4 : ∀ s, cdim (box1 Y₀ 𝔗.K t u) (𝔗.K h u ⊓ 𝔗.K (a s) u ⊓ 𝔗.K (h + a s) u) ≤
        3 * R₀ := fun s => by
      have e1 := cdim_inf_le (box1 Y₀ 𝔗.K t u) (𝔗.K h u ⊓ 𝔗.K (a s) u) (𝔗.K (h + a s) u)
      have e2 := cdim_inf_le (box1 Y₀ 𝔗.K t u) (𝔗.K h u) (𝔗.K (a s) u)
      have e3 := hcdK h hh (box1 Y₀ 𝔗.K t) u
      have e4 := hcdK _ (has s).1 (box1 Y₀ 𝔗.K t) u
      have e5 := hcdK _ (has s).2 (box1 Y₀ 𝔗.K t) u
      omega
    rw [Fin.sum_univ_three] at h3
    have := h4 0; have := h4 1; have := h4 2; have := h4 u
    omega
  · -- the bound
    rintro h ⟨hh, has⟩
    have hcd3 : ∀ h', 𝔗.has h' → (cd Y₀ (𝔗.K h') : ℝ) ≤ 3 * R₀ := fun h' hh' => by
      exact_mod_cast cd_le_three _ _ _ (hcdK h' hh' Y₀)
    have hb : ∀ s, (L - 2) * ((cd (box1 Y₀ 𝔗.K t) (Nf h s) : ℝ) - cdim (box1 Y₀ 𝔗.K t s)
        ((𝔗.K h s ⊓ box1 Y₀ 𝔗.K t s) ⊔ (𝔗.K (h + a s) s ⊓ box1 Y₀ 𝔗.K t s))) ≤ 18 * R₀ :=
      fun s => by
        have := hbound h ⟨hh, has⟩ s
        have := hcd3 h hh
        have := hcd3 _ (has s).1
        have := hcd3 _ (has s).2
        linarith
    have hN : (cd (box1 Y₀ 𝔗.K t) (fun j => ⨅ s, Nf h s j) : ℝ) ≤
        ∑ s, (cd (box1 Y₀ 𝔗.K t) (Nf h s) : ℝ) := by
      exact_mod_cast cd_iInf3 (box1 Y₀ 𝔗.K t) (Nf h)
    have hL2 : (0 : ℝ) ≤ L - 2 := by linarith
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
    rw [Fin.sum_univ_three] at hN ⊢
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hN _) hL2).trans ?_
    linarith

/-- **Stage 1, quantitative part.** -/
theorem Tab1.stage_mean [Module F Λ] {L : ℝ} (hL : 5 ≤ L) (𝔗 : Tab1 S T Y₀ R₀)
    (𝒦 : Submodule F Λ) [Fintype 𝒦] (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (β : ℝ) (hβ : 0 < β) :
    ∃ (t : Fin 3 → Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Fin 3 → Λ), (∀ s k, t s k ∈ 𝒦) ∧ (∀ s, a s ∈ 𝒦) ∧
      ∀ (R' : ℕ) (𝔗' : Tab (𝔗.sys a) (𝔗.sys a).supp T V2 (box1 Y₀ 𝔗.K t) R'),
        Stage1Spec L a 𝔗 𝔗' →
        ∑ h : 𝒦, (cd (box1 Y₀ 𝔗.K t) (𝔗'.N h) : ℝ) ≤
          Fintype.card 𝒦 * (3 * β * R₀ + 54 * R₀ / (L - 2)) := by
  classical
  have hsel : ∀ s : Fin 3, ∃ (ts : Fin (⌈1 / β⌉₊ + 1) → Λ) (as : Λ), (∀ k, ts k ∈ 𝒦) ∧ as ∈ 𝒦 ∧
      ∑ h : 𝒦, (cdim (Y₀ s ⊓ ⨅ k, 𝔗.K (ts k) s) ((𝔗.K h s ⊓ (Y₀ s ⊓ ⨅ k, 𝔗.K (ts k) s)) ⊔
        (𝔗.K ((h : Λ) + as) s ⊓ (Y₀ s ⊓ ⨅ k, 𝔗.K (ts k) s))) : ℝ) ≤
        β * R₀ * Fintype.card 𝒦 := by
    intro s
    obtain ⟨ts, hts, hsum⟩ := train_tuple 𝒦 (fun h => 𝔗.K h s) (Y₀ s) R₀
      (fun h hh => (cdim_le_quot _ _).trans (𝔗.hK h (h𝒦 h hh) s)) β hβ
    obtain ⟨as, has, hasum⟩ := exists_anchor 𝒦 (fun _ => (0 : ℝ))
      (fun h h' => (cdim (Y₀ s ⊓ ⨅ k, 𝔗.K (ts k) s) ((𝔗.K h s ⊓ (Y₀ s ⊓ ⨅ k, 𝔗.K (ts k) s)) ⊔
        (𝔗.K h' s ⊓ (Y₀ s ⊓ ⨅ k, 𝔗.K (ts k) s))) : ℝ)) (β * R₀) hsum
    refine ⟨ts, as, hts, has, ?_⟩
    simpa using hasum
  choose t a ht ha hsum using hsel
  refine ⟨t, a, ht, ha, fun R' 𝔗' hspec => ?_⟩
  have hL2 : (0 : ℝ) < L - 2 := by linarith
  have hone : ∀ h : 𝒦, (cd (box1 Y₀ 𝔗.K t) (𝔗'.N h) : ℝ) ≤
      ∑ s, (cdim (box1 Y₀ 𝔗.K t s) ((𝔗.K h s ⊓ box1 Y₀ 𝔗.K t s) ⊔
        (𝔗.K ((h : Λ) + a s) s ⊓ box1 Y₀ 𝔗.K t s)) : ℝ) + 54 * R₀ / (L - 2) := by
    intro h
    have hh : 𝔗'.has h := (hspec.1 h).2 ⟨h𝒦 h h.2, fun s => ⟨h𝒦 _ (ha s),
      h𝒦 _ (𝒦.add_mem h.2 (ha s))⟩⟩
    have hb := hspec.2 h hh
    have e : 54 * (R₀ : ℝ) / (L - 2) * (L - 2) = 54 * R₀ := div_mul_cancel₀ _ hL2.ne'
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon hL2
    nlinarith
  calc ∑ h : 𝒦, (cd (box1 Y₀ 𝔗.K t) (𝔗'.N h) : ℝ)
      ≤ ∑ h : 𝒦, (∑ s, (cdim (box1 Y₀ 𝔗.K t s) ((𝔗.K h s ⊓ box1 Y₀ 𝔗.K t s) ⊔
        (𝔗.K ((h : Λ) + a s) s ⊓ box1 Y₀ 𝔗.K t s)) : ℝ) + 54 * R₀ / (L - 2)) :=
        Finset.sum_le_sum fun h _ => hone h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fin.sum_univ_three]
      have s0 := hsum 0; have s1 := hsum 1; have s2 := hsum 2
      simp only [box1]
      linarith

end Table1

end One

end RestrictedKAP.PIT.RanSteps.Three
