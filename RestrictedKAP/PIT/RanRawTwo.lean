module

public import RestrictedKAP.PIT.RanRawLedger

/-!
# The raw halving at arity two

`rawHalving_two : RawHalving p 2 L 2 1` (the matrix halving of [PIT26, L205-L222] relative to a
list of unary factors, in the form "old list followed by `≤ 2ρ` new unary factors").
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Raw
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.High
  RestrictedKAP.PIT.RanSteps.Ledger RestrictedAPInverse Module

section Abstract

variable {F : Type*} [Field F] {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W]

/-- A bilinear form vanishing on `(⋂_{j ∈ s} ker ℓ_j) × B` is, on `V × B`, a combination
`∑_{j ∈ s} ℓ_j ⊗ g_j`. -/
theorem vanish_decomp {m : ℕ} (ℓ : Fin m → V →ₗ[F] F) (B : Submodule F W) (s : Finset (Fin m)) :
    ∀ (β : V →ₗ[F] W →ₗ[F] F), (∀ u, (∀ j ∈ s, ℓ j u = 0) → ∀ w ∈ B, β u w = 0) →
    ∃ g : Fin m → W →ₗ[F] F, ∀ u, ∀ w ∈ B, β u w = ∑ j ∈ s, ℓ j u * g j w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro β h
    exact ⟨fun _ => 0, fun u w hw => by simpa using h u (by simp) w hw⟩
  | insert j s hj ih =>
    intro β h
    by_cases hex : ∃ u₀, (∀ j' ∈ s, ℓ j' u₀ = 0) ∧ ℓ j u₀ ≠ 0
    · obtain ⟨u₀, hu₀, hne⟩ := hex
      obtain ⟨u₁, h1, h0⟩ : ∃ u₁, ℓ j u₁ = 1 ∧ ∀ j' ∈ s, ℓ j' u₁ = 0 :=
        ⟨(ℓ j u₀)⁻¹ • u₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne],
          fun j' hj' => by rw [map_smul, hu₀ j' hj', smul_zero]⟩
      obtain ⟨g, hg⟩ := ih (β - (ℓ j).smulRight (β u₁)) (by
        intro u hu w hw
        have h2 := h (u - ℓ j u • u₁) (by
          intro j' hj'
          rcases Finset.mem_insert.1 hj' with hjj | hj's
          · rw [hjj, map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
          · rw [map_sub, map_smul, hu j' hj's, h0 j' hj's, smul_zero, sub_zero]) w hw
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul] at h2
        simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
          smul_eq_mul]
        exact h2)
      refine ⟨Function.update g j (β u₁), fun u w hw => ?_⟩
      have h3 := hg u w hw
      simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        smul_eq_mul] at h3
      have h4 : ∑ j' ∈ s, ℓ j' u * Function.update g j (β u₁) j' w =
          ∑ j' ∈ s, ℓ j' u * g j' w :=
        Finset.sum_congr rfl fun j' hj' => by
          rw [Function.update_of_ne (fun h : j' = j => hj (h ▸ hj'))]
      rw [Finset.sum_insert hj, Function.update_self, h4, ← h3]
      ring
    · push Not at hex
      obtain ⟨g, hg⟩ := ih β (fun u hu w hw => h u (fun j' hj' => by
        rcases Finset.mem_insert.1 hj' with hjj | hj's
        · rw [hjj]; exact hex u hu
        · exact hu j' hj's) w hw)
      refine ⟨Function.update g j 0, fun u w hw => ?_⟩
      have h4 : ∑ j' ∈ s, ℓ j' u * Function.update g j (0 : W →ₗ[F] F) j' w =
          ∑ j' ∈ s, ℓ j' u * g j' w :=
        Finset.sum_congr rfl fun j' hj' => by
          rw [Function.update_of_ne (fun h : j' = j => hj (h ▸ hj'))]
      rw [Finset.sum_insert hj, Function.update_self, h4, hg u w hw]
      simp

/-- For `A ≤ U` there are `dim U - dim A` linear forms cutting `A` out of `U`. -/
theorem exists_cut [FiniteDimensional F V] (A U : Submodule F V) (hAU : A ≤ U) :
    ∃ (n : ℕ) (ℓ : Fin n → V →ₗ[F] F), n + finrank F A = finrank F U ∧
      ∀ u ∈ U, (∀ k, ℓ k u = 0) → u ∈ A := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  set A' := A ⊔ C with hA'
  set b := Module.finBasis F (V ⧸ A') with hb
  refine ⟨finrank F (V ⧸ A'), fun k => (b.coord k) ∘ₗ A'.mkQ, ?_, ?_⟩
  · have h1 := Submodule.finrank_quotient_add_finrank A'
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq A C
    have h3 : A ⊓ C = ⊥ := by
      rw [eq_bot_iff, ← hC.inf_eq_bot]
      exact inf_le_inf_right _ hAU
    have h4 := Submodule.finrank_add_eq_of_isCompl hC
    rw [h3, finrank_bot, ← hA'] at h2
    omega
  · intro u hu hk
    have h1 : A'.mkQ u = 0 := by
      apply b.ext_elem
      intro i
      have := hk i
      simpa using this
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 h1
    have hcU : c ∈ U := by
      have := U.sub_mem hu (hAU ha)
      simpa using this
    have hc0 : c ∈ U ⊓ C := ⟨hcU, hc⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hc0
    rw [hc0, add_zero]
    exact ha

end Abstract

section Two

variable {p : ℕ} [Fact p.Prime] {G : Fin 2 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem slotMap_apply_of {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) (i : Fin 2) (u : G i) (j : Fin m) (h : J j = {i}) :
    slotMap hP i u j = φ j (Function.update 0 i u) := by
  simp only [slotMap, LinearMap.pi_apply, h, dite_true, formLin_apply]

theorem slotMap_apply_not {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) (i : Fin 2) (u : G i) (j : Fin m) (h : J j ≠ {i}) :
    slotMap hP i u j = 0 := by
  simp [slotMap, h]

/-- At arity two, a bilinear form vanishing on the product of the unary kernels of a list lies
in the ideal of the list. -/
theorem inIdealOf_of_vanish {m : ℕ} {J : Fin m → Finset (Fin 2)}
    {φ : Fin m → (∀ i, G i) → ZMod p} (hP : ProperFactors p J φ) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p Finset.univ f)
    (hv : ∀ u ∈ slotKer hP 0, ∀ w ∈ slotKer hP 1, bl hf u w = 0) : InIdealOf p J φ f := by
  classical
  obtain ⟨g, hg⟩ := vanish_decomp (fun j => (LinearMap.proj j) ∘ₗ slotMap hP 0) (slotKer hP 1)
    Finset.univ (bl hf)
    (fun u hu w hw => hv u (LinearMap.mem_ker.2 (funext fun j => hu j (Finset.mem_univ _))) w hw)
  set γ : G 0 →ₗ[ZMod p] G 1 →ₗ[ZMod p] ZMod p :=
    bl hf - ∑ j, ((LinearMap.proj j) ∘ₗ slotMap hP 0).smulRight (g j) with hγ
  have hγa : ∀ u w, γ u w = bl hf u w - ∑ j, slotMap hP 0 u j * g j w := by
    intro u w
    simp [hγ, LinearMap.sum_apply]
  obtain ⟨h, hh⟩ := vanish_decomp (fun j => (LinearMap.proj j) ∘ₗ slotMap hP 1)
    (⊤ : Submodule (ZMod p) (G 0)) Finset.univ γ.flip
    (fun w hw u _ => by
      rw [LinearMap.flip_apply, hγa, sub_eq_zero]
      have := hg u w (LinearMap.mem_ker.2 (funext fun j => hw j (Finset.mem_univ _)))
      simpa using this)
  have key : ∀ u w, bl hf u w =
      ∑ j, (slotMap hP 0 u j * g j w + slotMap hP 1 w j * h j u) := by
    intro u w
    have h1 := hh w u Submodule.mem_top
    rw [LinearMap.flip_apply, hγa] at h1
    rw [Finset.sum_add_distrib]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h1
    linear_combination h1
  refine ⟨fun j x => if J j = {0} then g j (x 1) else h j (x 0), fun j => ?_, fun x => ?_⟩
  · rcases fin2_cases _ (hP j).1 (hP j).2.1 with h0 | h1
    · simp only [h0, if_true]
      rw [compl_zero]
      exact isFormOn_slot 1 (g j)
    · have hne : ¬ (({1} : Finset (Fin 2)) = {0}) := by decide
      simp only [h1, hne, if_false]
      rw [compl_one]
      exact isFormOn_slot 0 (h j)
  · rw [form_eq_bl hf x, key]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases fin2_cases _ (hP j).1 (hP j).2.1 with h0 | h1
    · rw [slotMap_apply_of hP 0 _ j h0, slotMap_apply_not hP 1 _ j (by rw [h0]; decide)]
      have e0 : φ j (Function.update 0 0 (x 0)) = φ j x :=
        (hP j).2.2.1 _ _ (fun i hi => by rw [h0] at hi; simp at hi; subst hi; simp)
      simp only [h0, if_true, e0]
      ring
    · have hne : ¬ (({1} : Finset (Fin 2)) = {0}) := by decide
      rw [slotMap_apply_not hP 0 _ j (by rw [h1]; decide), slotMap_apply_of hP 1 _ j h1]
      have e1 : φ j (Function.update 0 1 (x 1)) = φ j x :=
        (hP j).2.2.1 _ _ (fun i hi => by rw [h1] at hi; simp at hi; subst hi; simp)
      simp only [h1, hne, if_false, e1]
      ring

/-- **The raw halving at arity two** ([PIT26, L205-L222]): `RawHalving` at `d = 2` with `C = 2`,
`N = 1`, for every threshold. -/
theorem rawHalving_two (hp : 3 ≤ p) (L : ℝ) : RawHalving p 2 L 2 1 := by
  classical
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  haveI : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  have hP := hs.1
  set U0 := slotKer hP 0 with hU0
  set U1 := slotKer hP 1 with hU1
  set ν : Λ → U0 →ₗ[ZMod p] U1 →ₗ[ZMod p] ZMod p := fun a =>
    (bl (hT.2 a)).domRestrict₁₂ U0 U1 with hν
  set Aa : Λ → Submodule (ZMod p) (G 0) := fun a => (LinearMap.ker (ν a)).map U0.subtype
    with hAa
  set Ba : Λ → Submodule (ZMod p) (G 1) := fun a => (LinearMap.ker (ν a).flip).map U1.subtype
    with hBa
  have hAU : ∀ a, Aa a ≤ U0 := fun a => by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  have hBU : ∀ a, Ba a ≤ U1 := fun a => by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  choose n0 ℓ0 hn0 hℓ0 using fun a => exists_cut (Aa a) U0 (hAU a)
  choose n1 ℓ1 hn1 hℓ1 using fun a => exists_cut (Ba a) U1 (hBU a)
  refine ⟨fun t => n0 (t.1 0) + n1 (t.1 0),
    fun t => Fin.append (fun _ => {0}) (fun _ => {1}),
    fun t => Fin.append (fun k x => ℓ0 (t.1 0) k (x 0)) (fun k x => ℓ1 (t.1 0) k (x 1)), ?_⟩
  intro K hK
  haveI : Nonempty K := ⟨0⟩
  obtain ⟨⟨a, haK⟩, hmax⟩ :=
    Finite.exists_max (fun x : K => finrank (ZMod p) (LinearMap.range (ν x)))
  set v0 := finrank (ZMod p) (LinearMap.range (ν a)) with hv0
  have hv0ρ : v0 ≤ ⌊ρ⌋₊ := restr_rank_of_relRank hP (hT.2 a) (hK a haK)
  have hfl : ((⌊ρ⌋₊ : ℕ) : ℝ) ≤ ρ := Nat.floor_le hρ
  have hPn : ProperFactors p
      (Fin.append (fun _ : Fin (n0 a) => ({0} : Finset (Fin 2))) (fun _ : Fin (n1 a) => {1}))
      (Fin.append (fun k x => ℓ0 a k (x 0)) (fun k x => ℓ1 a k (x 1))) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      refine ⟨Finset.singleton_nonempty _, ?_, isFormOn_slot 0 (ℓ0 a i)⟩
      rw [compl_zero]; exact Finset.singleton_nonempty _
    · simp only [Fin.append_right]
      refine ⟨Finset.singleton_nonempty _, ?_, isFormOn_slot 1 (ℓ1 a k)⟩
      rw [compl_one]; exact Finset.singleton_nonempty _
  refine ⟨(fun _ => a, 0), ?_, hPn, ?_⟩
  · show ((n0 a + n1 a : ℕ) : ℝ) ≤ 2 * ρ
    have h3 : finrank (ZMod p) (Aa a) = finrank (ZMod p) (LinearMap.ker (ν a)) :=
      Submodule.finrank_map_subtype_eq _ _
    have h4 : finrank (ZMod p) (Ba a) = finrank (ZMod p) (LinearMap.ker (ν a).flip) :=
      Submodule.finrank_map_subtype_eq _ _
    have h5 : v0 + finrank (ZMod p) (LinearMap.ker (ν a)) = finrank (ZMod p) U0 :=
      LinearMap.finrank_range_add_finrank_ker _
    have h6 : v0 + finrank (ZMod p) (LinearMap.ker (ν a).flip) = finrank (ZMod p) U1 :=
      pk_finrank_range_add_ker_flip _
    have h7 := hn0 a
    have h8 := hn1 a
    have h10 : n0 a + n1 a ≤ 2 * ⌊ρ⌋₊ := by omega
    have h11 : ((n0 a + n1 a : ℕ) : ℝ) ≤ ((2 * ⌊ρ⌋₊ : ℕ) : ℝ) := by exact_mod_cast h10
    refine h11.trans ?_
    push_cast
    linarith
  · intro x hx
    have hPa : ProperFactors p
        (Fin.append J₀ (Fin.append (fun _ : Fin (n0 a) => ({0} : Finset (Fin 2)))
          (fun _ : Fin (n1 a) => {1})))
        (Fin.append φ₀ (Fin.append (fun k x => ℓ0 a k (x 0)) (fun k x => ℓ1 a k (x 1)))) := by
      intro k
      induction k using Fin.addCases with
      | left j => simpa using hP j
      | right j => simpa using hPn j
    have hcomp : ∀ (i : Fin 2) (u : G i), u ∈ slotKer hPa i → ∀ j, slotMap hPa i u j = 0 :=
      fun i u hu j => by
        have : slotMap hPa i u = 0 := hu
        rw [this]; rfl
    have hmemA : ∀ u, u ∈ slotKer hPa 0 → u ∈ Aa a := by
      intro u hu
      refine hℓ0 a u ?_ ?_
      · refine LinearMap.mem_ker.2 (funext fun j => ?_)
        by_cases h : J₀ j = {0}
        · rw [slotMap_apply_of hP 0 u j h]
          have := hcomp 0 u hu (Fin.castAdd _ j)
          rwa [slotMap_apply_of hPa 0 u _ (by simpa using h), Fin.append_left] at this
        · exact slotMap_apply_not hP 0 u j h
      · intro k
        have := hcomp 0 u hu (Fin.natAdd m₀ (Fin.castAdd _ k))
        rw [slotMap_apply_of hPa 0 u _ (by simp), Fin.append_right, Fin.append_left] at this
        simpa using this
    have hmemB : ∀ w, w ∈ slotKer hPa 1 → w ∈ Ba a := by
      intro u hu
      refine hℓ1 a u ?_ ?_
      · refine LinearMap.mem_ker.2 (funext fun j => ?_)
        by_cases h : J₀ j = {1}
        · rw [slotMap_apply_of hP 1 u j h]
          have := hcomp 1 u hu (Fin.castAdd _ j)
          rwa [slotMap_apply_of hPa 1 u _ (by simpa using h), Fin.append_left] at this
        · exact slotMap_apply_not hP 1 u j h
      · intro k
        have := hcomp 1 u hu (Fin.natAdd m₀ (Fin.natAdd _ k))
        rw [slotMap_apply_of hPa 1 u _ (by simp), Fin.append_right, Fin.append_right] at this
        simpa using this
    have hkey := pk_key (ν a) (ν x) (by
      intro c
      have e : c • ν a + ν x = ν (c • a + x) := by
        ext u w
        simp only [hν, LinearMap.domRestrict₁₂_apply, bl_apply, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul]
        rw [hT.1, pencil_smul T hT.1]
      rw [e]
      exact hmax ⟨c • a + x, K.add_mem (K.smul_mem c haK) hx⟩)
    rw [ZMod.card] at hkey
    obtain ⟨c', g', hdec⟩ := exists_decomp (ν x) (LinearMap.ker (ν a)) (LinearMap.ker (ν a).flip)
    choose c hc using fun i => LinearMap.exists_extend (p := U0) (c' i)
    choose g hg using fun i => LinearMap.exists_extend (p := U1) (g' i)
    have hrk : finrank (ZMod p) (LinearMap.range
        ((ν x).domRestrict₁₂ (LinearMap.ker (ν a)) (LinearMap.ker (ν a).flip))) ≤ ⌊ρ / 2⌋₊ := by
      apply Nat.le_floor
      have h1 := le_trans (Nat.mul_le_mul_right _ hp) hkey
      have h2 := Nat.cast_le (α := ℝ) |>.2 (h1.trans hv0ρ)
      have h3 : (0 : ℝ) ≤ (finrank (ZMod p) (LinearMap.range
        ((ν x).domRestrict₁₂ (LinearMap.ker (ν a)) (LinearMap.ker (ν a).flip))) : ℕ) :=
        Nat.cast_nonneg _
      push_cast at h2
      linarith
    refine relRank_of_decomp (A := Aa a) (B := Ba a)
      (fun f hf hv => inIdealOf_of_vanish hPa hf
        (fun u hu w hw => hv u (hmemA u hu) w (hmemB w hw))) (hT.2 x) hrk c g ?_
    rintro _ ⟨u0, hu0, rfl⟩ _ ⟨w0, hw0, rfl⟩
    have h1 := hdec u0 hu0 w0 hw0
    have e1 : ∀ i, c i (U0.subtype u0) = c' i u0 := fun i => LinearMap.congr_fun (hc i) u0
    have e2 : ∀ i, g i (U1.subtype w0) = g' i w0 := fun i => LinearMap.congr_fun (hg i) w0
    simp only [e1, e2]
    exact h1

end Two

end RestrictedKAP.PIT.RanSteps.Raw
