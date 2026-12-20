module

public import RestrictedKAP.PIT.RanThree2One

/-!
# Arity three, dual form: regularization of the binary labels after stage 1
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module

theorem sum_update_add {α β M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M] (f : α → β)
    (u : α) (w : β) (φ : β → M) :
    ∑ x, φ (Function.update f u w x) + φ (f u) = ∑ x, φ (f x) + φ w := by
  have h1 := (Finset.add_sum_erase Finset.univ (fun x => φ (Function.update f u w x))
    (Finset.mem_univ u)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (fun x => φ (f x)) (Finset.mem_univ u)).symm
  have h3 : ∑ x ∈ Finset.univ.erase u, φ (Function.update f u w x) =
      ∑ x ∈ Finset.univ.erase u, φ (f x) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h1, h2, h3, Function.update_self]
  abel

theorem fr_comap {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (V X : Submodule F E) :
    finrank F ↥(X.comap V.subtype) = finrank F ↥(X ⊓ V) := by
  rw [← Submodule.finrank_map_subtype_eq V, Submodule.map_comap_subtype, inf_comm]

section Reg

variable {F : Type} [Field F] [Fintype F] {G : Fin 3 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module F (G i)] [∀ i, FiniteDimensional F (G i)] {ι : Type} [Fintype ι]

theorem Sys.Qf_indep (S : Sys F G ι) {u : Fin 3} {c : ι → F} (hc : c ∈ S.supp u)
    (x y : ∀ i, G i) (h : ∀ i, i ≠ u → x i = y i) : S.Qf c x = S.Qf c y := by
  unfold Sys.Qf
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : S.v j = u
  · rw [S.indep j x y (fun i hi => h i (hj ▸ hi))]
  · rw [(S.mem_supp u c).1 hc j hj]
    simp

theorem Sys.Qf_lin (S : Sys F G ι) {u : Fin 3} {c : ι → F} (hc : c ∈ S.supp u) (i : Fin 3)
    (hi : i ≠ u) (x : ∀ i, G i) : IsLinearMap F (fun y => S.Qf c (Function.update x i y)) := by
  constructor
  · intro a b
    unfold Sys.Qf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : S.v j = u
    · rw [(S.lin j i (fun h => hi (h.trans hj)) x).map_add]
      ring
    · rw [(S.mem_supp u c).1 hc j hj]
      simp
  · intro r a
    unfold Sys.Qf
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : S.v j = u
    · rw [(S.lin j i (fun h => hi (h.trans hj)) x).map_smul, smul_eq_mul]
      ring
    · rw [(S.mem_supp u c).1 hc j hj]
      simp

theorem Sys.Qf_add (S : Sys F G ι) (c c' : ι → F) (x : ∀ i, G i) :
    S.Qf (c + c') x = S.Qf c x + S.Qf c' x := by
  unfold Sys.Qf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [add_mul]

theorem Sys.Qf_smul (S : Sys F G ι) (r : F) (c : ι → F) (x : ∀ i, G i) :
    S.Qf (r • c) x = r * S.Qf c x := by
  unfold Sys.Qf
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_assoc]

theorem Sys.Qf_sub (S : Sys F G ι) (c c' : ι → F) (x : ∀ i, G i) :
    S.Qf (c - c') x = S.Qf c x - S.Qf c' x := by
  have h := S.Qf_add (c - c') c' x
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem Sys.Phi_eq_sum_Qf [DecidableEq ι] (S : Sys F G ι) (τ : ∀ u, G u →ₗ[F] (ι → F))
    (x : ∀ i, G i) (hτ : ∀ u, τ u (x u) ∈ S.supp u) :
    S.Phi τ x = ∑ u, S.Qf (τ u (x u)) x := by
  have h1 : ∀ u, S.Qf (τ u (x u)) x = ∑ j, if S.v j = u then τ u (x u) j * S.φ j x else 0 :=
    fun u => Finset.sum_congr rfl fun j _ => by
      by_cases hj : S.v j = u
      · rw [if_pos hj]
      · rw [if_neg hj, (S.mem_supp u _).1 (hτ u) j hj]; simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem fin3_two : ∀ u : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧
    ∀ j, j = u ∨ j = a ∨ j = b := by decide

/-- **Regularization** (the iteration): starting from label spaces `𝒬 ⊕ 𝒟 = supp` with `𝒟`
vanishing on `Y`, pass to a sub-box and smaller `𝒬` (larger `𝒟`) with slope `Ls`, at the cost of
`3 Ls` unary conditions per dropped label dimension. -/
theorem regularize (hF : 3 ≤ Fintype.card F) (S : Sys F G ι) (Ls : ℝ) (hLs : 0 ≤ Ls) :
    ∀ (n : ℕ) (Y : Box F G) (𝒬 𝒟 : Fin 3 → Submodule F (ι → F)),
      ∑ u, finrank F (𝒬 u) = n → (∀ u, 𝒬 u ≤ S.supp u) → (∀ u, 𝒟 u ≤ S.supp u) →
      (∀ u, 𝒬 u ⊔ 𝒟 u = S.supp u) → (∀ u, Disjoint (𝒬 u) (𝒟 u)) →
      (∀ u, ∀ c ∈ 𝒟 u, ∀ x, InBox Y x → S.Qf c x = 0) →
      ∃ (Yr : Box F G) (𝒬' 𝒟' : Fin 3 → Submodule F (ι → F)),
        (∀ u, Yr u ≤ Y u) ∧ (∀ u, 𝒬' u ≤ S.supp u) ∧ (∀ u, 𝒟' u ≤ S.supp u) ∧
        (∀ u, 𝒬' u ⊔ 𝒟' u = S.supp u) ∧ (∀ u, Disjoint (𝒬' u) (𝒟' u)) ∧
        (∀ u, ∀ c ∈ 𝒟' u, ∀ x, InBox Yr x → S.Qf c x = 0) ∧ S.Slope 𝒬' Yr Ls ∧
        (cd Y Yr : ℝ) + 3 * Ls * ∑ u, (finrank F (𝒟 u) : ℝ) ≤
          3 * Ls * ∑ u, (finrank F (𝒟' u) : ℝ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y 𝒬 𝒟 hn hQ hD hsup hdis hvan
  by_cases hsl : S.Slope 𝒬 Y Ls
  · refine ⟨Y, 𝒬, 𝒟, fun u => le_rfl, hQ, hD, hsup, hdis, hvan, hsl, ?_⟩
    have : cd Y Y = 0 := Finset.sum_eq_zero fun i _ => cdim_of_le le_rfl
    rw [this]
    simp
  · unfold Sys.Slope at hsl
    push Not at hsl
    obtain ⟨u, W, hWQ, hWpos, hW⟩ := hsl
    obtain ⟨a, b, hab, hau, hbu, hall⟩ := fin3_two u
    have hpta : ∀ (ya : G a) (yb : G b),
        Function.update (Function.update (0 : ∀ i, G i) a ya) b yb a = ya := fun ya yb => by
      rw [Function.update_of_ne hab, Function.update_self]
    have hptb : ∀ (ya : G a) (yb : G b),
        Function.update (Function.update (0 : ∀ i, G i) a ya) b yb b = yb := fun ya yb => by
      rw [Function.update_self]
    have hptu : ∀ (ya : G a) (yb : G b),
        Function.update (Function.update (0 : ∀ i, G i) a ya) b yb u = 0 := fun ya yb => by
      rw [Function.update_of_ne hbu.symm, Function.update_of_ne hau.symm]
      rfl
    have hWs : ∀ c ∈ W, c ∈ S.supp u := fun c hc => hQ u (hWQ hc)
    have hl2 : ∀ c ∈ W, ∀ ya : G a, IsLinearMap F (fun yb : G b =>
        S.Qf c (Function.update (Function.update (0 : ∀ i, G i) a ya) b yb)) :=
      fun c hc ya => S.Qf_lin (hWs c hc) b hbu _
    have hl1 : ∀ c ∈ W, ∀ yb : G b, IsLinearMap F (fun ya : G a =>
        S.Qf c (Function.update (Function.update (0 : ∀ i, G i) a ya) b yb)) := fun c hc yb => by
      have e : (fun ya : G a => S.Qf c (Function.update (Function.update (0 : ∀ i, G i) a ya)
          b yb)) = fun ya => S.Qf c (Function.update (Function.update (0 : ∀ i, G i) b yb)
            a ya) := by
        funext ya
        rw [Function.update_comm hab]
      rw [e]
      exact S.Qf_lin (hWs c hc) a hau _
    let β : W → ↥(Y a) →ₗ[F] ↥(Y b) →ₗ[F] F := fun c =>
      LinearMap.mk₂ F (fun ya yb => S.Qf c.1
          (Function.update (Function.update (0 : ∀ i, G i) a ya.1) b yb.1))
        (fun y y' z => (hl1 c.1 c.2 z.1).map_add y.1 y'.1)
        (fun r y z => (hl1 c.1 c.2 z.1).map_smul r y.1)
        (fun y z z' => (hl2 c.1 c.2 y.1).map_add z.1 z'.1)
        (fun r y z => (hl2 c.1 c.2 y.1).map_smul r z.1)
    have hβ : ∀ c ya yb, β c ya yb = S.Qf c.1
        (Function.update (Function.update (0 : ∀ i, G i) a ya.1) b yb.1) := fun _ _ _ => rfl
    obtain ⟨A, B, hAB, hvanAB⟩ := CommonFactors.pk_vanish_abs hF ⌊Ls * finrank F W⌋₊ β
      (fun c x r => ⟨r • c + x, by
        ext ya yb
        simp only [hβ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Submodule.coe_add, Submodule.coe_smul, S.Qf_add, S.Qf_smul]⟩)
      (fun c => by
        obtain ⟨N, hNv, hNc⟩ := hW c.1 c.2
        have h1 := finrank_range_add_le_of_vanish (β c) ((N a).comap (Y a).subtype)
          ((N b).comap (Y b).subtype) (fun ya hya yb hyb => by
            rw [hβ]
            refine hNv _ (fun j => ?_) (fun j => ?_)
            · rcases hall j with rfl | rfl | rfl
              · rw [hptu]; exact zero_mem _
              · rw [hpta]; exact hya
              · rw [hptb]; exact hyb
            · rcases hall j with rfl | rfl | rfl
              · rw [hptu]; exact zero_mem _
              · rw [hpta]; exact ya.2
              · rw [hptb]; exact yb.2)
        rw [fr_comap, fr_comap] at h1
        have h2 := cdim_add (Y a) (N a)
        have h3 := cdim_add (Y b) (N b)
        have h4 : cdim (Y a) (N a) + cdim (Y b) (N b) ≤ cd Y N := by
          have := Finset.sum_le_sum_of_subset (f := fun i => cdim (Y i) (N i))
            (Finset.subset_univ {a, b})
          rwa [Finset.sum_pair hab] at this
        apply Nat.le_floor
        have h5 : finrank F ↥(LinearMap.range (β c)) ≤ cd Y N := by omega
        exact le_trans (by exact_mod_cast h5) hNc)
    -- the new box
    set Y' : Box F G := Function.update (Function.update Y a (A.map (Y a).subtype)) b
      (B.map (Y b).subtype) with hY'
    have hY'a : Y' a = A.map (Y a).subtype := by
      rw [hY', Function.update_of_ne hab, Function.update_self]
    have hY'b : Y' b = B.map (Y b).subtype := by rw [hY', Function.update_self]
    have hY'u : Y' u = Y u := by
      rw [hY', Function.update_of_ne hbu.symm, Function.update_of_ne hau.symm]
    have hmapA : A.map (Y a).subtype ≤ Y a := by
      rintro _ ⟨y, -, rfl⟩; exact y.2
    have hmapB : B.map (Y b).subtype ≤ Y b := by
      rintro _ ⟨y, -, rfl⟩; exact y.2
    have hY'le : ∀ j, Y' j ≤ Y j := fun j => by
      rcases hall j with rfl | rfl | rfl
      · rw [hY'u]
      · rw [hY'a]; exact hmapA
      · rw [hY'b]; exact hmapB
    have hcdY' : cd Y Y' ≤ 3 * ⌊Ls * finrank F W⌋₊ := by
      have key : ∀ j, cdim (Y j) (Y' j) ≤
          (if j = a then finrank F (Y a) - finrank F A else 0) +
          (if j = b then finrank F (Y b) - finrank F B else 0) := by
        intro j
        rcases hall j with rfl | rfl | rfl
        · rw [hY'u, cdim_of_le le_rfl]; exact Nat.zero_le _
        · rw [hY'a, if_pos rfl]
          unfold cdim
          rw [inf_eq_left.2 hmapA, Submodule.finrank_map_subtype_eq]
          omega
        · rw [hY'b, if_pos rfl]
          unfold cdim
          rw [inf_eq_left.2 hmapB, Submodule.finrank_map_subtype_eq]
          omega
      have hfA : finrank F A ≤ finrank F (Y a) := Submodule.finrank_le A
      have hfB : finrank F B ≤ finrank F (Y b) := Submodule.finrank_le B
      have : cd Y Y' ≤ (finrank F (Y a) - finrank F A) + (finrank F (Y b) - finrank F B) := by
        unfold cd
        refine (Finset.sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib]
        simp
      omega
    -- the new label spaces
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
    set W' : Submodule F (ι → F) := C ⊓ 𝒬 u with hW'
    have hW'sup : W ⊔ W' = 𝒬 u := by
      rw [hW', ← sup_inf_assoc_of_le C hWQ, hC.sup_eq_top, top_inf_eq]
    have hW'inf : W ⊓ W' = ⊥ := by
      rw [eq_bot_iff, ← hC.inf_eq_bot]
      exact inf_le_inf_left _ inf_le_left
    have hfW : finrank F ↥W' + finrank F ↥W = finrank F ↥(𝒬 u) := by
      have := Submodule.finrank_sup_add_finrank_inf_eq W W'
      rw [hW'sup, hW'inf, finrank_bot] at this
      omega
    have hDW : 𝒟 u ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      have := (hdis u).le_bot
      exact le_trans (by rw [inf_comm]; exact inf_le_inf_right _ hWQ) this
    have hfD : finrank F ↥(𝒟 u ⊔ W) = finrank F ↥(𝒟 u) + finrank F ↥W := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (𝒟 u) W
      rw [hDW, finrank_bot] at this
      omega
    have hsumQ := sum_update_add 𝒬 u W' (fun X => finrank F ↥X)
    have hsumD := sum_update_add 𝒟 u (𝒟 u ⊔ W) (fun X => (finrank F ↥X : ℝ))
    obtain ⟨Yr, 𝒬'', 𝒟'', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ih (∑ u', finrank F ↥(Function.update 𝒬 u W' u')) (by omega) Y'
        (Function.update 𝒬 u W') (Function.update 𝒟 u (𝒟 u ⊔ W)) rfl
        (fun u' => by
          rcases eq_or_ne u' u with rfl | hu'
          · rw [Function.update_self]; exact inf_le_right.trans (hQ u')
          · rw [Function.update_of_ne hu']; exact hQ u')
        (fun u' => by
          rcases eq_or_ne u' u with rfl | hu'
          · rw [Function.update_self]; exact sup_le (hD u') (hWQ.trans (hQ u'))
          · rw [Function.update_of_ne hu']; exact hD u')
        (fun u' => by
          rcases eq_or_ne u' u with rfl | hu'
          · rw [Function.update_self, Function.update_self, ← hsup u', ← hW'sup]
            ac_rfl
          · rw [Function.update_of_ne hu', Function.update_of_ne hu']; exact hsup u')
        (fun u' => by
          rcases eq_or_ne u' u with rfl | hu'
          · rw [Function.update_self, Function.update_self, Submodule.disjoint_def]
            intro x hx hx2
            obtain ⟨d, hd, w, hw, rfl⟩ := Submodule.mem_sup.1 hx2
            have hdQ : d ∈ 𝒬 u' := by
              have := (𝒬 u').sub_mem (inf_le_right (a := C) hx) (hWQ hw)
              simpa using this
            have hd0 : d = 0 := Submodule.disjoint_def.1 (hdis u') d hdQ hd
            rw [hd0, zero_add] at hx ⊢
            have : w ∈ W ⊓ W' := ⟨hw, hx⟩
            rw [hW'inf] at this
            exact this
          · rw [Function.update_of_ne hu', Function.update_of_ne hu']; exact hdis u')
        (fun u' c hc x hx => by
          rcases eq_or_ne u' u with rfl | hu'
          · rw [Function.update_self] at hc
            obtain ⟨d, hd, w, hw, rfl⟩ := Submodule.mem_sup.1 hc
            rw [S.Qf_add, hvan u' d hd x (fun j => hY'le j (hx j)), zero_add]
            have hxa := hx a
            have hxb := hx b
            rw [hY'a] at hxa
            rw [hY'b] at hxb
            obtain ⟨ya, hya, hyae⟩ := hxa
            obtain ⟨yb, hyb, hybe⟩ := hxb
            have e := hvanAB ⟨w, hw⟩ ya hya yb hyb
            rw [hβ] at e
            rw [← e]
            refine S.Qf_indep (hWs w hw) _ _ (fun i hi => ?_)
            rcases hall i with rfl | rfl | rfl
            · exact absurd rfl hi
            · rw [hpta]; exact hyae.symm
            · rw [hptb]; exact hybe.symm
          · rw [Function.update_of_ne hu'] at hc
            exact hvan u' c hc x (fun j => hY'le j (hx j)))
    refine ⟨Yr, 𝒬'', 𝒟'', fun j => (h1 j).trans (hY'le j), h2, h3, h4, h5, h6, h7, ?_⟩
    have hchain : cd Y Yr ≤ cd Y Y' + cd Y' Yr := by
      unfold cd
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := cdim_chain (Y j) (Y' j) (Yr j)
      rwa [inf_eq_left.2 (h1 j)] at this
    have r1 : (cd Y Yr : ℝ) ≤ cd Y Y' + cd Y' Yr := by exact_mod_cast hchain
    have r2 : (cd Y Y' : ℝ) ≤ 3 * (⌊Ls * finrank F W⌋₊ : ℝ) := by exact_mod_cast hcdY'
    have r3 : (⌊Ls * finrank F W⌋₊ : ℝ) ≤ Ls * finrank F W :=
      Nat.floor_le (mul_nonneg hLs (Nat.cast_nonneg _))
    have r4 : ((finrank F ↥(𝒟 u ⊔ W) : ℕ) : ℝ) = finrank F ↥(𝒟 u) + finrank F ↥W := by
      exact_mod_cast hfD
    rw [r4] at hsumD
    have r5 : ∑ x, (finrank F ↥(Function.update 𝒟 u (𝒟 u ⊔ W) x) : ℝ) =
        ∑ x, (finrank F ↥(𝒟 x) : ℝ) + finrank F ↥W := by linarith
    rw [r5] at h8
    nlinarith

/-- **Regularization with its cost**: if the old labels `𝒬o` (of codimension `nu u` in all labels
of the pair) have slope `L ≥ 18 Ls` on `Y₀ ≥ Y₁`, there are a sub-box `Yr` of `Y₁`, label spaces
`𝒬` of slope `Ls` on `Yr` and projections `π u` onto `𝒬 u` changing every label by a form
vanishing on `Yr`, with `codim_{Y₁} Yr ≤ codim_{Y₀} Y₁ + 6 Ls ∑ nu`. -/
theorem regularize_all (hF : 3 ≤ Fintype.card F) (S : Sys F G ι) (Y₀ Y₁ : Box F G)
    (hY : ∀ u, Y₁ u ≤ Y₀ u) (𝒬o : Fin 3 → Submodule F (ι → F)) (h𝒬o : ∀ u, 𝒬o u ≤ S.supp u)
    (nu : Fin 3 → ℕ) (hn : ∀ u, finrank F (S.supp u) ≤ finrank F (𝒬o u) + nu u) {L Ls : ℝ}
    (hsl : S.Slope 𝒬o Y₀ L) (hLs : 0 ≤ Ls) (hL : 18 * Ls ≤ L) (hL0 : 0 < L) :
    ∃ (Yr : Box F G) (𝒬 : Fin 3 → Submodule F (ι → F)) (π : Fin 3 → (ι → F) →ₗ[F] (ι → F)),
      (∀ u, Yr u ≤ Y₁ u) ∧ (∀ u, 𝒬 u ≤ S.supp u) ∧
      (∀ u c, c ∈ S.supp u → π u c ∈ 𝒬 u ∧ ∀ x, InBox Yr x → S.Qf (c - π u c) x = 0) ∧
      S.Slope 𝒬 Yr Ls ∧ (cd Y₁ Yr : ℝ) ≤ cd Y₀ Y₁ + 6 * Ls * ∑ u, (nu u : ℝ) := by
  classical
  obtain ⟨Yr, 𝒬, 𝒟, h1, h2, h3, h4, h5, h6, h7, h8⟩ := regularize hF S Ls hLs _ Y₁
    (fun u => S.supp u) (fun _ => ⊥) rfl (fun u => le_rfl) (fun u => bot_le)
    (fun u => sup_bot_eq _) (fun u => disjoint_bot_right) (fun u c hc x _ => by
      rw [Submodule.mem_bot] at hc
      subst hc
      simp [Sys.Qf])
  simp only [finrank_bot, Nat.cast_zero, Finset.sum_const_zero, mul_zero, add_zero] at h8
  have hu : ∀ u, L * ((finrank F ↥(𝒟 u) : ℝ) - nu u) ≤ cd Y₀ Yr := by
    intro u
    have hf : finrank F ↥(𝒟 u) ≤ finrank F ↥(𝒟 u ⊓ 𝒬o u) + nu u := by
      have e1 := Submodule.finrank_sup_add_finrank_inf_eq (𝒟 u) (𝒬o u)
      have e2 : finrank F ↥(𝒟 u ⊔ 𝒬o u) ≤ finrank F ↥(S.supp u) :=
        Submodule.finrank_mono (sup_le (h3 u) (h𝒬o u))
      have e3 := hn u
      omega
    have hf' : (finrank F ↥(𝒟 u) : ℝ) - nu u ≤ finrank F ↥(𝒟 u ⊓ 𝒬o u) := by
      have : (finrank F ↥(𝒟 u) : ℝ) ≤ finrank F ↥(𝒟 u ⊓ 𝒬o u) + nu u := by exact_mod_cast hf
      linarith
    rcases Nat.eq_zero_or_pos (finrank F ↥(𝒟 u ⊓ 𝒬o u)) with h0 | hpos
    · rw [h0] at hf'
      have hc0 : (0 : ℝ) ≤ cd Y₀ Yr := Nat.cast_nonneg _
      simp only [Nat.cast_zero] at hf'
      nlinarith
    · obtain ⟨c, hc, hN⟩ := hsl u (𝒟 u ⊓ 𝒬o u) inf_le_right hpos
      have := hN Yr (fun x hx _ => h6 u c hc.1 x hx)
      nlinarith
  have hchain : (cd Y₀ Yr : ℝ) ≤ cd Y₀ Y₁ + cd Y₁ Yr := by
    have : cd Y₀ Yr ≤ cd Y₀ Y₁ + cd Y₁ Yr := by
      unfold cd
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := cdim_chain (Y₀ j) (Y₁ j) (Yr j)
      rwa [inf_eq_left.2 (h1 j)] at this
    exact_mod_cast this
  have hbound : (cd Y₁ Yr : ℝ) ≤ cd Y₀ Y₁ + 6 * Ls * ∑ u, (nu u : ℝ) := by
    have u0 := hu 0; have u1 := hu 1; have u2 := hu 2
    rw [Fin.sum_univ_three] at h8 ⊢
    set t : ℝ := (finrank F ↥(𝒟 0) : ℝ) + finrank F ↥(𝒟 1) + finrank F ↥(𝒟 2) with ht
    set nn : ℝ := (nu 0 : ℝ) + nu 1 + nu 2 with hnn
    set c₁ : ℝ := (cd Y₀ Y₁ : ℝ) with hc₁
    have ht0 : 0 ≤ t := by positivity
    have hnn0 : 0 ≤ nn := by positivity
    have hc0 : 0 ≤ c₁ := Nat.cast_nonneg _
    have e0 : L * t - L * nn ≤ 3 * c₁ + 9 * (Ls * t) := by
      have : L * t - L * nn = L * ((finrank F ↥(𝒟 0) : ℝ) - nu 0) +
          L * ((finrank F ↥(𝒟 1) : ℝ) - nu 1) + L * ((finrank F ↥(𝒟 2) : ℝ) - nu 2) := by
        rw [ht, hnn]; ring
      rw [this]
      linarith
    have e1 : 18 * (Ls * t) ≤ L * t := by
      have := mul_le_mul_of_nonneg_right hL ht0
      linarith
    have e2 : L * t ≤ 6 * c₁ + 2 * (L * nn) := by linarith
    have e3 : L * (3 * Ls * t) ≤ L * (c₁ + 6 * Ls * nn) := by
      have a1 := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ 3 * Ls)
      have a2 := mul_le_mul_of_nonneg_right hL hc0
      nlinarith
    have e4 := le_of_mul_le_mul_left e3 hL0
    linarith
  have hπ : ∀ u, ∃ π : (ι → F) →ₗ[F] (ι → F), ∀ c, c ∈ S.supp u →
      π c ∈ 𝒬 u ∧ ∀ x, InBox Yr x → S.Qf (c - π c) x = 0 := by
    intro u
    obtain ⟨C, hDC, hC⟩ := (h5 u).symm.exists_isCompl
    have hc : IsCompl (𝒬 u) C := hC.symm
    refine ⟨(𝒬 u).subtype ∘ₗ Submodule.projectionOnto (𝒬 u) C hc, fun c hcs => ?_⟩
    rw [← h4 u] at hcs
    obtain ⟨q, hq, d, hd, rfl⟩ := Submodule.mem_sup.1 hcs
    have e1 : Submodule.projectionOnto (𝒬 u) C hc q = ⟨q, hq⟩ :=
      Submodule.projectionOnto_apply_left hc ⟨q, hq⟩
    have e2 : Submodule.projectionOnto (𝒬 u) C hc d = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff hc).2 (hDC hd)
    have e3 : ((𝒬 u).subtype ∘ₗ Submodule.projectionOnto (𝒬 u) C hc) (q + d) = q := by
      simp only [LinearMap.coe_comp, Function.comp_apply, map_add, e1, e2,
        Submodule.subtype_apply]
      simp
    rw [e3]
    refine ⟨hq, fun x hx => ?_⟩
    rw [add_sub_cancel_left]
    exact h6 u d hd x hx
  choose π hπ using hπ
  exact ⟨Yr, 𝒬, π, h1, h2, hπ, h7, hbound⟩

/-- Transport of a table through the regularization. -/
theorem Tab.reg {Λ : Type} [AddCommGroup Λ] (S : Sys F G ι) {T : Λ → (∀ i, G i) → F}
    {𝒰 : (Fin 3 → Prop) → Prop} {Y₁ Yr : Box F G} {R : ℕ} (hYr : ∀ u, Yr u ≤ Y₁ u)
    {𝒬 : Fin 3 → Submodule F (ι → F)} (h𝒬 : ∀ u, 𝒬 u ≤ S.supp u)
    (π : Fin 3 → (ι → F) →ₗ[F] (ι → F))
    (hπ : ∀ u c, c ∈ S.supp u → π u c ∈ 𝒬 u ∧ ∀ x, InBox Yr x → S.Qf (c - π u c) x = 0)
    (𝔗 : Tab S S.supp T 𝒰 Y₁ R) :
    ∃ 𝔗' : Tab S 𝒬 T 𝒰 Yr R, 𝔗'.has = 𝔗.has ∧ 𝔗'.N = 𝔗.N ∧ 𝔗'.K = 𝔗.K := by
  classical
  refine ⟨{ has := 𝔗.has
            τ := fun h u => π u ∘ₗ 𝔗.τ h u
            N := 𝔗.N
            K := 𝔗.K
            hτ := fun h hh u y => (hπ u _ (𝔗.hτ h hh u y)).1
            van := fun h hh x hN hY hp => ?_
            hK := fun h hh i => (cdim_mono_left (hYr i) _).trans (𝔗.hK h hh i) }, rfl, rfl, rfl⟩
  rw [𝔗.van h hh x hN (fun j => hYr j (hY j)) hp]
  have h1 : S.Phi (𝔗.τ h) x - S.Phi (fun u => π u ∘ₗ 𝔗.τ h u) x = 0 := by
    rw [← Sys.Phi_sub, Sys.Phi_eq_sum_Qf]
    · refine Finset.sum_eq_zero fun u _ => ?_
      exact (hπ u _ (𝔗.hτ h hh u (x u))).2 x hY
    · intro u
      exact (S.supp u).sub_mem (𝔗.hτ h hh u _) (h𝒬 u (hπ u _ (𝔗.hτ h hh u _)).1)
  exact sub_eq_zero.1 h1

end Reg

end RestrictedKAP.PIT.RanSteps.Three
