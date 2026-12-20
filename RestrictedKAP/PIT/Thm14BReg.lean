module

public import RestrictedKAP.PIT.Thm14BDefs

/-!
# (B2) at arity four: interpolation, exactness of the scalar lists, regularization

* `ext_decomp`: the consequence of Step 1 (extension of a scalar coefficient tensor from the box
  `K` to all points, through interpolation on `K`);
* `scalar_exact`: Step 1 (the relation splits by cuts on a box where the enlarged scalar lists
  have slope `≥ 5`);
* `regularize6`: Step 0 (regularization of six spaces of forms on a four-slot box).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Interp

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- Abstract interpolation: modulo `𝒬 ⊓ ker ev`, every element of `𝒬` is a combination of
fixed elements `g i ∈ 𝒬` with the coordinates of `ev` as coefficients. -/
theorem interp_abs {M : Type} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (𝒬 : Submodule F M) {ι : Type} [Fintype ι] (ev : M →ₗ[F] (ι → F)) :
    ∃ g : ι → M, (∀ i, g i ∈ 𝒬) ∧ ∀ q ∈ 𝒬, q - ∑ i, ev q i • g i ∈ 𝒬 ⊓ LinearMap.ker ev := by
  classical
  obtain ⟨Cc, hCc⟩ := Submodule.exists_isCompl (𝒬 ⊓ LinearMap.ker ev)
  set C0 : Submodule F M := Cc ⊓ 𝒬 with hC0
  have hinj : LinearMap.ker (ev ∘ₗ C0.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : (x : M) ∈ (𝒬 ⊓ LinearMap.ker ev) ⊓ Cc := ⟨⟨x.2.2, hx⟩, x.2.1⟩
    rw [hCc.inf_eq_bot] at h1
    exact Subtype.ext ((Submodule.mem_bot F).1 h1)
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (ev ∘ₗ C0.subtype) hinj
  have hG' : ∀ x : ↥C0, G (ev x) = x := fun x => by
    have := congrArg (fun f => f x) hG
    simpa using this
  refine ⟨fun i => ((G (fun j => if i = j then 1 else 0) : ↥C0) : M), fun i => (G _).2.2,
    fun q hq => ?_⟩
  obtain ⟨n, hn, γ, hγ, hsum⟩ := Submodule.mem_sup.1
    (show q ∈ (𝒬 ⊓ LinearMap.ker ev) ⊔ Cc by rw [hCc.sup_eq_top]; trivial)
  have hγQ : γ ∈ 𝒬 := by
    have : γ = q - n := by rw [← hsum]; abel
    rw [this]
    exact Submodule.sub_mem _ hq hn.1
  have hevn : ev n = 0 := hn.2
  have e1 : ev q = ev γ := by rw [← hsum, map_add, hevn, zero_add]
  have e2 : G (ev γ) = ⟨γ, ⟨hγ, hγQ⟩⟩ := hG' ⟨γ, ⟨hγ, hγQ⟩⟩
  have e3 := LinearMap.pi_apply_eq_sum_univ G (ev γ)
  have e4 : γ = ∑ i : ι, ev q i • ((G (fun j => if i = j then 1 else 0) : ↥C0) : M) := by
    have h1 : γ = ((G (ev γ) : ↥C0) : M) := by rw [e2]
    rw [e1]
    conv_lhs => rw [h1, e3, Submodule.coe_sum]
    rfl
  have e5 : q - ∑ i : ι, ev q i • ((G (fun j => if i = j then 1 else 0) : ↥C0) : M) = n := by
    rw [← e4, ← hsum]
    abel
  rw [e5]
  exact hn

/-- Interpolation on a box: every form of `𝒬` is, modulo the forms of `𝒬` vanishing on
`K_C × K_P`, a combination of fixed forms `g i ∈ 𝒬` with its values at points of the box as
coefficients. -/
theorem exists_interp (𝒬 : Submodule F (Bil F C P)) (KC : Submodule F C) (KP : Submodule F P) :
    ∃ (ι : Type) (_ : Fintype ι) (pc : ι → C) (pp : ι → P) (g : ι → Bil F C P),
      (∀ i, pc i ∈ KC) ∧ (∀ i, pp i ∈ KP) ∧ (∀ i, g i ∈ 𝒬) ∧
      ∀ q ∈ 𝒬, q - ∑ i, q (pc i) (pp i) • g i ∈ 𝒬 ⊓ van KC KP := by
  classical
  haveI : Finite C := Module.finite_of_finite F
  haveI : Finite P := Module.finite_of_finite F
  haveI : Fintype ↥KC := Fintype.ofFinite _
  haveI : Fintype ↥KP := Fintype.ofFinite _
  let ι : Type := ↥KC × ↥KP
  let ev : Bil F C P →ₗ[F] (ι → F) := LinearMap.pi fun i =>
    (LinearMap.applyₗ (i.2 : P)) ∘ₗ (LinearMap.applyₗ (i.1 : C))
  have hev : ∀ (q : Bil F C P) (i : ι), ev q i = q i.1 i.2 := fun q i => rfl
  obtain ⟨g, hg, hint⟩ := interp_abs (M := Bil F C P) 𝒬 ev
  refine ⟨ι, inferInstance, fun i => i.1, fun i => i.2, g, fun i => i.1.2, fun i => i.2.2, hg,
    fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hint q hq
  refine ⟨h1, fun a ha b hb => ?_⟩
  have h3 := congrFun (LinearMap.mem_ker.1 h2) (⟨a, ha⟩, ⟨b, hb⟩)
  rw [hev] at h3
  exact h3

/-- **Consequence of Step 1 (extension from the box).**  If the cut relation
`τ(c,p)(a,b) + σ(a,b)(c,p) = 0` holds on the box `K`, then for `a ∈ K_A`, `b ∈ K_B` and *all*
`c, p`: `σ(a,b)(c,p) = ∑ e_i(c,p) d_i(a,b) + ν(a,b)(c,p)`, with `e_i ∈ 𝒬`, `d_i` values of `τ` on
`K` and `ν` valued in the forms of `𝒬` vanishing on `K_C × K_P`. -/
theorem ext_decomp (τ : Ten F C P A B) (σ : Ten F A B C P) (𝒬 : Submodule F (Bil F C P))
    (hσ : ∀ a b, σ a b ∈ 𝒬) (KA : Submodule F A) (KB : Submodule F B) (KC : Submodule F C)
    (KP : Submodule F P)
    (hcut : ∀ a ∈ KA, ∀ b ∈ KB, ∀ c ∈ KC, ∀ p ∈ KP, τ c p a b + σ a b c p = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → Bil F C P) (d : ι → Bil F A B) (ν : Ten F A B C P),
      (∀ i, e i ∈ 𝒬) ∧ (∀ i, ∃ c ∈ KC, ∃ p ∈ KP, d i = τ c p) ∧
      (∀ a b, ν a b ∈ 𝒬 ⊓ van KC KP) ∧
      ∀ a ∈ KA, ∀ b ∈ KB, ∀ c p, σ a b c p = ∑ i, e i c p * d i a b + ν a b c p := by
  classical
  obtain ⟨ι, _, pc, pp, g, hpc, hpp, hg, hint⟩ := exists_interp 𝒬 KC KP
  let s : ι → Bil F A B := fun i =>
    σ.compr₂ ((LinearMap.applyₗ (pp i)) ∘ₗ (LinearMap.applyₗ (pc i)))
  have hs : ∀ i a b, s i a b = σ a b (pc i) (pp i) := fun i a b => rfl
  let ν : Ten F A B C P :=
    σ - ∑ i, (s i).compr₂ (LinearMap.toSpanSingleton F (Bil F C P) (g i))
  have hν : ∀ a b, ν a b = σ a b - ∑ i, σ a b (pc i) (pp i) • g i := by
    intro a b
    simp [ν, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply, hs]
  refine ⟨ι, inferInstance, fun i => -g i, fun i => τ (pc i) (pp i), ν, fun i => neg_mem (hg i),
    fun i => ⟨_, hpc i, _, hpp i, rfl⟩, fun a b => by rw [hν]; exact hint _ (hσ a b),
    fun a ha b hb c p => ?_⟩
  have h1 : σ a b = ∑ i, σ a b (pc i) (pp i) • g i + ν a b := by rw [hν]; abel
  have h2 : ∀ i, σ a b (pc i) (pp i) = - τ (pc i) (pp i) a b := fun i => by
    have := hcut a ha b hb (pc i) (hpc i) (pp i) (hpp i)
    linear_combination this
  conv_lhs => rw [h1]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h2,
    LinearMap.neg_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Interp

/-! ### Step 1: exactness of the scalar lists -/

section Exact

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

theorem le_of_cdim_eq_zero {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {V Z : Submodule F E} (h : cdim V Z = 0) : V ≤ Z := by
  have h1 := cdim_add V Z
  have h2 : Z ⊓ V = V := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact inf_eq_right.1 h2

/-- **Step 1 of (B2): exactness of the scalar lists.**  A relation on the box `K` between the
three scalar pairs (with slot `1` as a parameter) whose label spaces `𝒮` have slope `≥ 5` on `K`
splits by cuts: every bracket vanishes on `K`. -/
theorem scalar_exact (K1 : Submodule F X1) (K2 : Submodule F X2) (K3 : Submodule F X3)
    (K4 : Submodule F X4) {L : ℕ} (hL : 5 ≤ L) {𝒮34 : Submodule F (Bil F X3 X4)}
    {𝒮24 : Submodule F (Bil F X2 X4)} {𝒮23 : Submodule F (Bil F X2 X3)}
    (h34 : Slope K3 K4 L 𝒮34) (h24 : Slope K2 K4 L 𝒮24) (h23 : Slope K2 K3 L 𝒮23)
    {I2 I3 I4 : Type} [Fintype I2] [Fintype I3] [Fintype I4]
    (P2 : I2 → Bil F X3 X4) (Q2 : I2 → Bil F X1 X2) (P3 : I3 → Bil F X2 X4)
    (Q3 : I3 → Bil F X1 X3) (P4 : I4 → Bil F X2 X3) (Q4 : I4 → Bil F X1 X4)
    (hP2 : ∀ a, P2 a ∈ 𝒮34) (hP3 : ∀ a, P3 a ∈ 𝒮24) (hP4 : ∀ a, P4 a ∈ 𝒮23)
    (σ34 : Ten F X1 X2 X3 X4) (σ24 : Ten F X1 X3 X2 X4) (σ23 : Ten F X1 X4 X2 X3)
    (hσ34 : ∀ a b, σ34 a b ∈ 𝒮34) (hσ24 : ∀ a b, σ24 a b ∈ 𝒮24) (hσ23 : ∀ a b, σ23 a b ∈ 𝒮23)
    (hrel : ∀ x1 ∈ K1, ∀ x2 ∈ K2, ∀ x3 ∈ K3, ∀ x4 ∈ K4,
      (∑ a, P2 a x3 x4 * Q2 a x1 x2 + σ34 x1 x2 x3 x4) +
      (∑ a, P3 a x2 x4 * Q3 a x1 x3 + σ24 x1 x3 x2 x4) +
      (∑ a, P4 a x2 x3 * Q4 a x1 x4 + σ23 x1 x4 x2 x3) = 0) :
    ∀ x1 ∈ K1, ∀ x2 ∈ K2, ∀ x3 ∈ K3, ∀ x4 ∈ K4,
      (∑ a, P2 a x3 x4 * Q2 a x1 x2 + σ34 x1 x2 x3 x4 = 0) ∧
      (∑ a, P3 a x2 x4 * Q3 a x1 x3 + σ24 x1 x3 x2 x4 = 0) ∧
      (∑ a, P4 a x2 x3 * Q4 a x1 x4 + σ23 x1 x4 x2 x3 = 0) := by
  intro x1 hx1
  set c3 : X4 →ₗ[F] Bil F X2 X3 := ∑ a, (Q4 a x1).smulRight (P4 a) + σ23 x1 with hc3
  set c2 : X3 →ₗ[F] Bil F X2 X4 := ∑ a, (Q3 a x1).smulRight (P3 a) + σ24 x1 with hc2
  set c1 : X2 →ₗ[F] Bil F X3 X4 := ∑ a, (Q2 a x1).smulRight (P2 a) + σ34 x1 with hc1
  have a3 : ∀ x4, c3 x4 = ∑ a, Q4 a x1 x4 • P4 a + σ23 x1 x4 := fun x4 => by
    simp [hc3, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have a2 : ∀ x3, c2 x3 = ∑ a, Q3 a x1 x3 • P3 a + σ24 x1 x3 := fun x3 => by
    simp [hc2, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have a1 : ∀ x2, c1 x2 = ∑ a, Q2 a x1 x2 • P2 a + σ34 x1 x2 := fun x2 => by
    simp [hc1, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have b3 : ∀ x4 x2 x3, c3 x4 x2 x3 = ∑ a, P4 a x2 x3 * Q4 a x1 x4 + σ23 x1 x4 x2 x3 :=
    fun x4 x2 x3 => by
      rw [a3]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have b2 : ∀ x3 x2 x4, c2 x3 x2 x4 = ∑ a, P3 a x2 x4 * Q3 a x1 x3 + σ24 x1 x3 x2 x4 :=
    fun x3 x2 x4 => by
      rw [a2]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have b1 : ∀ x2 x3 x4, c1 x2 x3 x4 = ∑ a, P2 a x3 x4 * Q2 a x1 x2 + σ34 x1 x2 x3 x4 :=
    fun x2 x3 x4 => by
      rw [a1]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have key := syz3 hL h23 h24 h34 c3 c2 c1
    (fun x _ => by
      rw [a3]
      exact add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hP4 a)) (hσ23 _ _))
    (fun x _ => by
      rw [a2]
      exact add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hP3 a)) (hσ24 _ _))
    (fun x _ => by
      rw [a1]
      exact add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hP2 a)) (hσ34 _ _))
    K2 K3 K4 le_rfl le_rfl le_rfl
    (fun x2 hx2 x3 hx3 x4 hx4 => by
      rw [b3, b2, b1]
      have := hrel x1 hx1 x2 hx2 x3 hx3 x4 hx4
      linear_combination this)
  rw [cdim_self, cdim_self, cdim_self] at key
  have k1 : K2 ≤ (van K3 K4).comap c1 := le_of_cdim_eq_zero (by omega)
  have k2 : K3 ≤ (van K2 K4).comap c2 := le_of_cdim_eq_zero (by omega)
  have k3 : K4 ≤ (van K2 K3).comap c3 := le_of_cdim_eq_zero (by omega)
  intro x2 hx2 x3 hx3 x4 hx4
  refine ⟨?_, ?_, ?_⟩
  · rw [← b1]
    exact (mem_van.1 (Submodule.mem_comap.1 (k1 hx2))) x3 hx3 x4 hx4
  · rw [← b2]
    exact (mem_van.1 (Submodule.mem_comap.1 (k2 hx3))) x2 hx2 x4 hx4
  · rw [← b3]
    exact (mem_van.1 (Submodule.mem_comap.1 (k3 hx4))) x2 hx2 x3 hx3

end Exact

/-! ### Step 0: regularization -/

/-- **Regularization, abstract form**: boxes `β` with a codimension `cd`, potentials `d i`
(bounded, increasing when the box shrinks) and properties `Pr i` such that a failure of `Pr i`
on `K` gives a sub-box `K'` with `cd K K' < L (d i K' - d i K)`. -/
theorem reg_abstract {β : Type} (le : β → β → Prop) (hrefl : ∀ K, le K K)
    (htrans : ∀ K K' K'', le K'' K' → le K' K → le K'' K) (cd : β → β → ℕ)
    (hcd0 : ∀ K, cd K K = 0)
    (hchain : ∀ K K' K'', le K' K → le K'' K' → cd K K'' ≤ cd K K' + cd K' K'')
    {ι : Type} [Fintype ι] (d : ι → β → ℕ) (D : ι → ℕ) (hD : ∀ i K, d i K ≤ D i)
    (hmono : ∀ i K K', le K' K → d i K ≤ d i K') (Pr : ι → β → Prop) (L : ℕ)
    (hstep : ∀ i K, ¬ Pr i K → ∃ K', le K' K ∧ cd K K' + L * d i K < L * d i K') :
    ∀ K, ∃ K', le K' K ∧ (∀ i, Pr i K') ∧ cd K K' + L * ∑ i, d i K ≤ L * ∑ i, d i K' := by
  classical
  have key : ∀ n : ℕ, ∀ K, ∑ i, (D i - d i K) = n →
      ∃ K', le K' K ∧ (∀ i, Pr i K') ∧ cd K K' + L * ∑ i, d i K ≤ L * ∑ i, d i K' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro K hn
    by_cases hall : ∀ i, Pr i K
    · exact ⟨K, hrefl K, hall, by rw [hcd0]; simp⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨K1, hle, hlt⟩ := hstep i K hi
      have hdi : d i K < d i K1 := by
        by_contra h
        push Not at h
        have := Nat.mul_le_mul_left L h
        omega
      have hsum : ∑ j, d j K + (d i K1 - d i K) ≤ ∑ j, d j K1 := by
        have h1 : ∑ j, (d j K + if j = i then d i K1 - d i K else 0) ≤ ∑ j, d j K1 :=
          Finset.sum_le_sum fun j _ => by
            by_cases hj : j = i
            · subst hj
              simp only [ite_true]
              omega
            · simp only [hj, ite_false, add_zero]
              exact hmono j K K1 hle
        rw [Finset.sum_add_distrib] at h1
        simpa using h1
      have hmeas : ∑ j, (D j - d j K1) < n := by
        rw [← hn]
        apply Finset.sum_lt_sum
        · intro j _
          have := hmono j K K1 hle
          omega
        · exact ⟨i, Finset.mem_univ i, by have := hD i K1; omega⟩
      obtain ⟨K', hle', hP, hc⟩ := ih _ hmeas K1 rfl
      refine ⟨K', htrans _ _ _ hle' hle, hP, ?_⟩
      have h1 := hchain K K1 K' hle hle'
      have h2 : L * (∑ j, d j K + (d i K1 - d i K)) ≤ L * ∑ j, d j K1 :=
        Nat.mul_le_mul_left L hsum
      have h3 : L * d i K1 = L * d i K + L * (d i K1 - d i K) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      rw [Nat.mul_add] at h2
      omega
  intro K
  exact key _ K rfl

section Reg

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- A four-slot box. -/
structure Box4 (F : Type) [Field F] (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1]
    [AddCommGroup X2] [Module F X2] [AddCommGroup X3] [Module F X3] [AddCommGroup X4]
    [Module F X4] where
  s1 : Submodule F X1
  s2 : Submodule F X2
  s3 : Submodule F X3
  s4 : Submodule F X4

/-- Sub-box. -/
def Box4.le (K' K : Box4 F X1 X2 X3 X4) : Prop :=
  K'.s1 ≤ K.s1 ∧ K'.s2 ≤ K.s2 ∧ K'.s3 ≤ K.s3 ∧ K'.s4 ≤ K.s4

/-- Total codimension of `N ⊓ K` in `K`. -/
def cd4 (K N : Box4 F X1 X2 X3 X4) : ℕ :=
  cdim K.s1 N.s1 + cdim K.s2 N.s2 + cdim K.s3 N.s3 + cdim K.s4 N.s4

theorem Box4.le_refl (K : Box4 F X1 X2 X3 X4) : K.le K := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem Box4.le_trans {K K' K'' : Box4 F X1 X2 X3 X4} (h : K''.le K') (h' : K'.le K) :
    K''.le K :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem cd4_self (K : Box4 F X1 X2 X3 X4) : cd4 K K = 0 := by
  simp [cd4, cdim_self]

theorem cd4_chain {K K' K'' : Box4 F X1 X2 X3 X4} (h : K''.le K') :
    cd4 K K'' ≤ cd4 K K' + cd4 K' K'' := by
  have h1 := cdim_chain' K.s1 h.1
  have h2 := cdim_chain' K.s2 h.2.1
  have h3 := cdim_chain' K.s3 h.2.2.1
  have h4 := cdim_chain' K.s4 h.2.2.2
  unfold cd4
  omega

/-- The regularization step for one space of forms: if the slope fails on `K₁ × K₂`, a sub-box
of codimension `< L t` kills `t` more dimensions. -/
theorem slope_or_drop {A B : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B] (K1 : Submodule F A)
    (K2 : Submodule F B) (L : ℕ) (𝒮 : Submodule F (Bil F A B)) (h : ¬ Slope K1 K2 L 𝒮) :
    ∃ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ K1 ∧ N2 ≤ K2 ∧
      cdim K1 N1 + cdim K2 N2 + L * finrank F ↥(𝒮 ⊓ van K1 K2) <
        L * finrank F ↥(𝒮 ⊓ van N1 N2) := by
  unfold Slope at h
  push Not at h
  obtain ⟨T, hT, N1, N2, h1, h2, hv, hlt⟩ := h
  refine ⟨N1, N2, h1, h2, ?_⟩
  have hsup : (𝒮 ⊓ van K1 K2) ⊔ T ≤ 𝒮 ⊓ van N1 N2 :=
    sup_le (inf_le_inf_left _ (van_anti h1 h2)) (le_inf hT hv)
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (𝒮 ⊓ van K1 K2) T
  have e2 : (𝒮 ⊓ van K1 K2) ⊓ T = van K1 K2 ⊓ T := by
    rw [inf_comm 𝒮, inf_assoc, inf_eq_right.2 hT]
  have e3 := cdim_add (E := Bil F A B) T (van K1 K2)
  have e4 := Submodule.finrank_mono hsup
  rw [e2] at e1
  have e5 : finrank F ↥(𝒮 ⊓ van K1 K2) + cdim (E := Bil F A B) T (van K1 K2) ≤
      finrank F ↥(𝒮 ⊓ van N1 N2) := by omega
  have e6 := Nat.mul_le_mul_left L e5
  rw [Nat.mul_add] at e6
  omega

theorem finrank_inf_van_mono {A B : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B] {K1 N1 : Submodule F A}
    {K2 N2 : Submodule F B} (h1 : N1 ≤ K1) (h2 : N2 ≤ K2) (𝒮 : Submodule F (Bil F A B)) :
    finrank F ↥(𝒮 ⊓ van K1 K2) ≤ finrank F ↥(𝒮 ⊓ van N1 N2) :=
  Submodule.finrank_mono (inf_le_inf_left _ (van_anti h1 h2))

/-- **Step 0 of (B2): regularization of six spaces of forms** on a four-slot box to slope `L`
(modulo vanishing forms), at the cost of `L` unary conditions per killed dimension. -/
theorem regularize6 (L : ℕ) (𝒮12 : Submodule F (Bil F X1 X2)) (𝒮13 : Submodule F (Bil F X1 X3))
    (𝒮14 : Submodule F (Bil F X1 X4)) (𝒮23 : Submodule F (Bil F X2 X3))
    (𝒮24 : Submodule F (Bil F X2 X4)) (𝒮34 : Submodule F (Bil F X3 X4))
    (K : Box4 F X1 X2 X3 X4) :
    ∃ K' : Box4 F X1 X2 X3 X4, K'.le K ∧ Slope K'.s1 K'.s2 L 𝒮12 ∧ Slope K'.s1 K'.s3 L 𝒮13 ∧
      Slope K'.s1 K'.s4 L 𝒮14 ∧ Slope K'.s2 K'.s3 L 𝒮23 ∧ Slope K'.s2 K'.s4 L 𝒮24 ∧
      Slope K'.s3 K'.s4 L 𝒮34 ∧
      cd4 K K' ≤ L * (finrank F ↥(𝒮12 ⊓ van K'.s1 K'.s2) + finrank F ↥(𝒮13 ⊓ van K'.s1 K'.s3) +
        finrank F ↥(𝒮14 ⊓ van K'.s1 K'.s4) + finrank F ↥(𝒮23 ⊓ van K'.s2 K'.s3) +
        finrank F ↥(𝒮24 ⊓ van K'.s2 K'.s4) + finrank F ↥(𝒮34 ⊓ van K'.s3 K'.s4)) := by
  classical
  let d : Fin 6 → Box4 F X1 X2 X3 X4 → ℕ := fun i K =>
    ![finrank F ↥(𝒮12 ⊓ van K.s1 K.s2), finrank F ↥(𝒮13 ⊓ van K.s1 K.s3),
      finrank F ↥(𝒮14 ⊓ van K.s1 K.s4), finrank F ↥(𝒮23 ⊓ van K.s2 K.s3),
      finrank F ↥(𝒮24 ⊓ van K.s2 K.s4), finrank F ↥(𝒮34 ⊓ van K.s3 K.s4)] i
  let D : Fin 6 → ℕ := ![finrank F 𝒮12, finrank F 𝒮13, finrank F 𝒮14, finrank F 𝒮23,
    finrank F 𝒮24, finrank F 𝒮34]
  let Pr : Fin 6 → Box4 F X1 X2 X3 X4 → Prop := fun i K =>
    ![Slope K.s1 K.s2 L 𝒮12, Slope K.s1 K.s3 L 𝒮13, Slope K.s1 K.s4 L 𝒮14,
      Slope K.s2 K.s3 L 𝒮23, Slope K.s2 K.s4 L 𝒮24, Slope K.s3 K.s4 L 𝒮34] i
  obtain ⟨K', hle, hP, hc⟩ := reg_abstract (β := Box4 F X1 X2 X3 X4) (fun K' K => K'.le K)
    Box4.le_refl (fun K K' K'' h h' => Box4.le_trans h h') cd4 cd4_self
    (fun K K' K'' _ h => cd4_chain h) d D
    (fun i K => by
      fin_cases i <;> exact Submodule.finrank_mono inf_le_left)
    (fun i K K' h => by
      fin_cases i
      · exact finrank_inf_van_mono h.1 h.2.1 _
      · exact finrank_inf_van_mono h.1 h.2.2.1 _
      · exact finrank_inf_van_mono h.1 h.2.2.2 _
      · exact finrank_inf_van_mono h.2.1 h.2.2.1 _
      · exact finrank_inf_van_mono h.2.1 h.2.2.2 _
      · exact finrank_inf_van_mono h.2.2.1 h.2.2.2 _)
    Pr L
    (fun i K hn => by
      fin_cases i
      · obtain ⟨N1, N2, h1, h2, hlt⟩ := slope_or_drop K.s1 K.s2 L 𝒮12 hn
        refine ⟨⟨N1, N2, K.s3, K.s4⟩, ⟨h1, h2, le_rfl, le_rfl⟩, ?_⟩
        simpa [cd4, cdim_self, d] using hlt
      · obtain ⟨N1, N2, h1, h2, hlt⟩ := slope_or_drop K.s1 K.s3 L 𝒮13 hn
        refine ⟨⟨N1, K.s2, N2, K.s4⟩, ⟨h1, le_rfl, h2, le_rfl⟩, ?_⟩
        simpa [cd4, cdim_self, d] using hlt
      · obtain ⟨N1, N2, h1, h2, hlt⟩ := slope_or_drop K.s1 K.s4 L 𝒮14 hn
        refine ⟨⟨N1, K.s2, K.s3, N2⟩, ⟨h1, le_rfl, le_rfl, h2⟩, ?_⟩
        simpa [cd4, cdim_self, d] using hlt
      · obtain ⟨N1, N2, h1, h2, hlt⟩ := slope_or_drop K.s2 K.s3 L 𝒮23 hn
        refine ⟨⟨K.s1, N1, N2, K.s4⟩, ⟨le_rfl, h1, h2, le_rfl⟩, ?_⟩
        simpa [cd4, cdim_self, d] using hlt
      · obtain ⟨N1, N2, h1, h2, hlt⟩ := slope_or_drop K.s2 K.s4 L 𝒮24 hn
        refine ⟨⟨K.s1, N1, K.s3, N2⟩, ⟨le_rfl, h1, le_rfl, h2⟩, ?_⟩
        simpa [cd4, cdim_self, d] using hlt
      · obtain ⟨N1, N2, h1, h2, hlt⟩ := slope_or_drop K.s3 K.s4 L 𝒮34 hn
        refine ⟨⟨K.s1, K.s2, N1, N2⟩, ⟨le_rfl, le_rfl, h1, h2⟩, ?_⟩
        simpa [cd4, cdim_self, d] using hlt)
    K
  refine ⟨K', hle, hP 0, hP 1, hP 2, hP 3, hP 4, hP 5, ?_⟩
  have h1 : cd4 K K' ≤ L * ∑ i, d i K' := le_trans (Nat.le_add_right _ _) hc
  simpa [d, Fin.sum_univ_six] using h1

end Reg

end RestrictedKAP.PIT.Thm14
