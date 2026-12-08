module

public import RestrictedAPInverse.Mil26E.QuasiRest
public import RestrictedAPInverse.Mil26E.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# [Mil26] §3: the independent points of the dichotomy step

Claim `claim-independent-points` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1158-L1170):
`claim_independent_points`.

The printed proof writes `ρ_i(x_I) = R_i(x_{I∖{i₀}}) · x_{i₀}`, finds a point `e_{I∖{i₀}}` with `R_i(e)` linearly
independent of the vectors `Γ_j(e)` (the components of `V` supported in `I` and involving `i₀`) and `B_j(e)` (from `β`),
and otherwise obtains a character sum of size `≥ p^{-2s}`, contradicting quasirandomness. Here:

* `exists_eq_of_annihilator`: linear algebra (a vector is in the range of a linear map into `F_p^J` iff every functional
  killing the range kills it);
* `vGam`, `relF`, `thetaMap`: the functionals `Γ_j`, the relation `∑ c_l ρ_l + ∑ μ_j Γ_j + ∑ ν_j β_j`, and the map
  `a ↦ (ρ_l, Γ_j, β_j)(x[i₀ ↦ a])`;
* `good_points`: a point `x` with no relation (some `c_l ≠ 0`) has the required points `x[i₀ ↦ a_l]`;
* `expect_ep_relF`: orthogonality in the coordinate `i₀` (the character sum of the relation is the density of the
  points `x` at which the relation vanishes identically in `x_{i₀}`);
* `claim_independent_points`: the pigeonhole over the coefficients, the size bound of `V^{(I∖{i₀})}`
  (`Extension.varSize_mixed`, the gap `p^{-s}` versus `p^{-|I'|s}` in the source: the exponent `|ι| r_V` is used), and the
  contradiction with `hq`.

Constants: the smallness `η ≤ p^{-((k+1) r_V + t + t')}` (`k = |ι|`) plays the role of the printed `η ≤ p^{-C s}`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Indep

variable {p : ℕ} [Fact p.Prime]

/-- Linear algebra: `v` lies in the range of `Θ : A → F^J` as soon as every linear functional that kills the range
kills `v`. -/
lemma exists_eq_of_annihilator {J : Type*} [Fintype J] {A : Type*} [AddCommGroup A] [Module (ZMod p) A]
    (Θ : A →ₗ[ZMod p] (J → ZMod p)) (v : J → ZMod p)
    (h : ∀ c : J → ZMod p, (∀ a, ∑ s, c s * Θ a s = 0) → ∑ s, c s * v s = 0) : ∃ a, Θ a = v := by
  classical
  have hv : v ∈ LinearMap.range Θ := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    have hc : ∀ a, ∑ s, (φ fun j => if s = j then 1 else 0) * Θ a s = 0 := by
      intro a
      have h0 : φ (Θ a) = 0 := (Submodule.mem_dualAnnihilator _).1 hφ _ ⟨a, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ φ (Θ a)] at h0
      simpa [mul_comm, smul_eq_mul] using h0
    have := h _ hc
    simpa [mul_comm, smul_eq_mul] using this
  exact hv

end Indep

section Indep2

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- The components of `V` that are linear functionals in the coordinate `i₀`: those with `i₀ ∈ supp ⊆ I` (the
`Γ_j` of [Mil26] L1164); the others are replaced by `0`. -/
def vGam {rV : ℕ} (V : MixedLinearMap p G rV) (I : Finset ι) (i₀ : ι) (j : Fin rV) (x : ∀ i, G i) : ZMod p :=
  if i₀ ∈ V.supp j ∧ V.supp j ⊆ I then V.comp j x else 0

/-- The linear combination `∑ c_l ρ_l + ∑ μ_j Γ_j + ∑ ν_j β_j` of [Mil26] L1166-L1167. -/
def relF {rV t t' : ℕ} (V : MixedLinearMap p G rV) (β : Fin t → (∀ i, G i) → ZMod p)
    (ρ : Fin t' → (∀ i, G i) → ZMod p) (I : Finset ι) (i₀ : ι) (c : Fin t' → ZMod p) (μ : Fin rV → ZMod p)
    (ν : Fin t → ZMod p) (x : ∀ i, G i) : ZMod p :=
  ∑ l, c l * ρ l x + ∑ j, μ j * vGam V I i₀ j x + ∑ j, ν j * β j x

lemma vGam_add {rV : ℕ} (V : MixedLinearMap p G rV) (I : Finset ι) (i₀ : ι) (j : Fin rV) (x : ∀ i, G i)
    (a b : G i₀) :
    vGam V I i₀ j (Function.update x i₀ (a + b)) =
      vGam V I i₀ j (Function.update x i₀ a) + vGam V I i₀ j (Function.update x i₀ b) := by
  unfold vGam
  split_ifs with h
  · exact (V.isFormOn j).2 i₀ h.1 x a b
  · simp

lemma vGam_smul {rV : ℕ} (V : MixedLinearMap p G rV) (I : Finset ι) (i₀ : ι) (j : Fin rV) (x : ∀ i, G i)
    (s : ZMod p) (a : G i₀) :
    vGam V I i₀ j (Function.update x i₀ (s • a)) = s * vGam V I i₀ j (Function.update x i₀ a) := by
  unfold vGam
  split_ifs with h
  · exact (V.isFormOn j).map_update_smul h.1 x s a
  · simp

lemma relF_add {rV t t' : ℕ} {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) (V : MixedLinearMap p G rV)
    (β : Fin t → (∀ i, G i) → ZMod p) (ρ : Fin t' → (∀ i, G i) → ZMod p) (hβ : ∀ j, IsFormOn p I (β j))
    (hρ : ∀ l, IsFormOn p I (ρ l)) (c : Fin t' → ZMod p) (μ : Fin rV → ZMod p) (ν : Fin t → ZMod p)
    (x : ∀ i, G i) (a b : G i₀) :
    relF V β ρ I i₀ c μ ν (Function.update x i₀ (a + b)) =
      relF V β ρ I i₀ c μ ν (Function.update x i₀ a) + relF V β ρ I i₀ c μ ν (Function.update x i₀ b) := by
  simp only [relF, vGam_add, (hρ _).2 i₀ hi₀, (hβ _).2 i₀ hi₀, mul_add, Finset.sum_add_distrib]
  ring

/-- The map `a ↦ (ρ_l, Γ_j, β_j)(x[i₀ ↦ a])`, linear over `F_p`. -/
def thetaMap {rV t t' : ℕ} {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) (V : MixedLinearMap p G rV)
    (β : Fin t → (∀ i, G i) → ZMod p) (ρ : Fin t' → (∀ i, G i) → ZMod p) (hβ : ∀ j, IsFormOn p I (β j))
    (hρ : ∀ l, IsFormOn p I (ρ l)) (x : ∀ i, G i) :
    G i₀ →ₗ[ZMod p] (Fin t' ⊕ Fin rV ⊕ Fin t → ZMod p) where
  toFun a := Sum.elim (fun l => ρ l (Function.update x i₀ a))
    (Sum.elim (fun j => vGam V I i₀ j (Function.update x i₀ a)) (fun j => β j (Function.update x i₀ a)))
  map_add' a b := by
    funext s
    rcases s with l | s
    · simp [(hρ l).2 i₀ hi₀ x a b]
    · rcases s with j | j
      · simp [vGam_add]
      · simp [(hβ j).2 i₀ hi₀ x a b]
  map_smul' s a := by
    funext u
    rcases u with l | u
    · simp [(hρ l).map_update_smul hi₀ x s a]
    · rcases u with j | j
      · simp [vGam_smul]
      · simp [(hβ j).map_update_smul hi₀ x s a]

end Indep2

section Indep3

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- A point `x` at which no non-trivial relation (with some `c_l ≠ 0`) holds has points `x[i₀ ↦ a_l]` realising the
Kronecker deltas of the `ρ`, with the `Γ_j` and `β_j` vanishing ([Mil26] L1163-L1164). -/
lemma good_points {rV t t' : ℕ} {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) (V : MixedLinearMap p G rV)
    (β : Fin t → (∀ i, G i) → ZMod p) (ρ : Fin t' → (∀ i, G i) → ZMod p) (hβ : ∀ j, IsFormOn p I (β j))
    (hρ : ∀ l, IsFormOn p I (ρ l)) (x : ∀ i, G i)
    (hxS : ∀ j, V.supp j ⊆ I.erase i₀ → V.comp j x = 0)
    (hgood : ∀ (c : Fin t' → ZMod p) (μ : Fin rV → ZMod p) (ν : Fin t → ZMod p),
      (∀ a : G i₀, relF V β ρ I i₀ c μ ν (Function.update x i₀ a) = 0) → c = 0) :
    ∃ e : Fin t' → ∀ i, G i, (∀ l i, i ≠ i₀ → e l i = x i) ∧
      (∀ l, e l ∈ V.subZeroSet I ∧ ∀ j, β j (e l) = 0) ∧ ∀ l l', ρ l' (e l) = if l' = l then 1 else 0 := by
  classical
  have key : ∀ l : Fin t', ∃ a : G i₀, thetaMap hi₀ V β ρ hβ hρ x a =
      Sum.elim (fun l' => if l' = l then (1 : ZMod p) else 0) (fun _ => 0) := by
    intro l
    refine exists_eq_of_annihilator _ _ fun c' hc' => ?_
    have h1 : ∀ a : G i₀, relF V β ρ I i₀ (fun l' => c' (Sum.inl l')) (fun j => c' (Sum.inr (Sum.inl j)))
        (fun j => c' (Sum.inr (Sum.inr j))) (Function.update x i₀ a) = 0 := by
      intro a
      have := hc' a
      simp only [Fintype.sum_sum_type, thetaMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        Sum.elim_inr] at this
      simpa [relF, add_assoc] using this
    have h2 := congrFun (hgood _ _ _ h1) l
    simpa [Fintype.sum_sum_type] using h2
  choose a ha using key
  refine ⟨fun l => Function.update x i₀ (a l), fun l i hi => Function.update_of_ne hi _ _, fun l => ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have hj' := congrFun (ha l) (Sum.inr (Sum.inl j))
    simp only [thetaMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Sum.elim_inl] at hj'
    by_cases hc : i₀ ∈ V.supp j
    · simpa [vGam, hc, hj] using hj'
    · have hsub : V.supp j ⊆ I.erase i₀ := fun i hi =>
        Finset.mem_erase.2 ⟨fun h => hc (by rw [← h]; exact hi), hj hi⟩
      rw [(V.isFormOn j).1 _ x fun i hi => Function.update_of_ne (fun h => hc (by rw [← h]; exact hi)) _ _]
      exact hxS j hsub
  · intro j
    have := congrFun (ha l) (Sum.inr (Sum.inr j))
    simpa [thetaMap] using this
  · intro l l'
    have := congrFun (ha l) (Sum.inl l')
    simpa [thetaMap] using this

open Classical in
/-- Orthogonality in the coordinate `i₀`: the average of `e_p(F(x))` is the density of the points `x` at which the
relation `F(x[i₀ ↦ ·]) = 0` holds. -/
lemma expect_ep_relF {rV t t' : ℕ} {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) (V : MixedLinearMap p G rV)
    (β : Fin t → (∀ i, G i) → ZMod p) (ρ : Fin t' → (∀ i, G i) → ZMod p) (hβ : ∀ j, IsFormOn p I (β j))
    (hρ : ∀ l, IsFormOn p I (ρ l)) (c : Fin t' → ZMod p) (μ : Fin rV → ZMod p) (ν : Fin t → ZMod p) :
    ‖𝔼 x, ep p (relF V β ρ I i₀ c μ ν x)‖ =
      ((univ.filter fun x : ∀ i, G i => ∀ a : G i₀, relF V β ρ I i₀ c μ ν (Function.update x i₀ a) = 0).card : ℝ) /
        Fintype.card (∀ i, G i) := by
  have h1 : 𝔼 x, ep p (relF V β ρ I i₀ c μ ν x) =
      𝔼 x : ∀ i, G i, (if ∀ a : G i₀, relF V β ρ I i₀ c μ ν (Function.update x i₀ a) = 0 then (1 : ℂ) else 0) := by
    rw [← expect_expect_update i₀ (fun x => ep p (relF V β ρ I i₀ c μ ν x))]
    refine Finset.expect_congr rfl fun x _ => ?_
    have := expect_ep_addMonoidHom (p := p)
      (AddMonoidHom.mk' (fun a : G i₀ => relF V β ρ I i₀ c μ ν (Function.update x i₀ a))
        (fun a b => relF_add hi₀ V β ρ hβ hρ c μ ν x a b))
    refine Eq.trans this ?_
    congr 1
    apply propext
    constructor
    · intro h a
      have := congrArg (fun f => f a) h
      simpa using this
    · intro h
      ext a
      simpa using h a
  rw [h1, Finset.expect_eq_sum_div_card]
  simp only [Finset.sum_boole, Finset.card_univ]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

end Indep3

section Indep4

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma relF_smul {rV t t' : ℕ} (V : MixedLinearMap p G rV) (β : Fin t → (∀ i, G i) → ZMod p)
    (ρ : Fin t' → (∀ i, G i) → ZMod p) (I : Finset ι) (i₀ : ι) (s : ZMod p) (c : Fin t' → ZMod p)
    (μ : Fin rV → ZMod p) (ν : Fin t → ZMod p) (x : ∀ i, G i) :
    relF V β ρ I i₀ (s • c) (s • μ) (s • ν) x = s * relF V β ρ I i₀ c μ ν x := by
  simp only [relF, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

open Classical in
lemma relF_eq_phase {rV t t' : ℕ} (V : MixedLinearMap p G rV) (β : Fin t → (∀ i, G i) → ZMod p)
    (ρ : Fin t' → (∀ i, G i) → ZMod p) (I : Finset ι) (i₀ : ι) (c : Fin t' → ZMod p) (μ : Fin rV → ZMod p)
    (ν : Fin t → ZMod p) (x : ∀ i, G i) :
    relF V β ρ I i₀ c μ ν x = ∑ l, c l * ρ l x +
      ∑ j, (if i₀ ∈ V.supp j ∧ V.supp j ⊆ I then μ j else 0) * V.comp j x + ∑ j, ν j * β j x := by
  simp only [relF, vGam]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

open Classical in
/-- **`nonvanishing-or-variety-dichotomy` (`claim-independent-points`)** ([Mil26] L1158-L1170). Let `I` be a set of
coordinates, `i₀ ∈ I`, `V` a homogeneous mixed-linear map, `β_1, …, β_t` and `ρ_1, …, ρ_{t'}` forms on `I` such that
every `ρ_l` is `η`-quasirandom with respect to `V`, `β` and the other `ρ_{l'}` (hypothesis `hq`: the character sum of
`ρ_l + ∑ c_{l'} ρ_{l'} + ∑ μ_j V_j + ∑ ν_j β_j` is `< η`, with `c_l = 1`), where `η ≤ p^{-((k+1) r_V + t + t')}`
(`k = |ι|`; the printed `η ≤ p^{-Cs}` with `s ≥ r_V + t + t'`). Then there are points `e^{(1)}, …, e^{(t')}` differing
only in the coordinate `i₀`, in `{β = 0} ∩ V^{(I)}` (`V.subZeroSet I`: the components of `V` supported in `I`
vanish), with `ρ_{l'}(e^{(l)}) = 1(l = l')`. -/
theorem claim_independent_points {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) {rV : ℕ} (V : MixedLinearMap p G rV)
    (hV : V.IsHomogeneous) {t t' : ℕ} (β : Fin t → (∀ i, G i) → ZMod p) (ρ : Fin t' → (∀ i, G i) → ZMod p)
    (hβ : ∀ j, IsFormOn p I (β j)) (hρ : ∀ l, IsFormOn p I (ρ l)) {η : ℝ}
    (hη : η ≤ ((p : ℝ) ^ ((Fintype.card ι + 1) * rV + t + t'))⁻¹)
    (hq : ∀ (l : Fin t') (c : Fin t' → ZMod p) (μ : Fin rV → ZMod p) (ν : Fin t → ZMod p), c l = 1 →
      ‖𝔼 x, ep p (∑ l', c l' * ρ l' x + ∑ j, μ j * V.comp j x + ∑ j, ν j * β j x)‖ < η) :
    ∃ e : Fin t' → ∀ i, G i, (∀ l l' i, i ≠ i₀ → e l i = e l' i) ∧
      (∀ l, e l ∈ V.subZeroSet I ∧ ∀ j, β j (e l) = 0) ∧ ∀ l l', ρ l' (e l) = if l' = l then 1 else 0 := by
  -- the variety `S` of the components of `V` supported in `I ∖ {i₀}`
  let Va : MixedLinearMap p G rV :=
    { supp := fun j => if V.supp j ⊆ I.erase i₀ then V.supp j else {i₀}
      comp := fun j x => if V.supp j ⊆ I.erase i₀ then V.comp j x else 0
      isFormOn := fun j => by
        by_cases h : V.supp j ⊆ I.erase i₀
        · simpa only [h, ↓reduceIte] using V.isFormOn j
        · simpa only [h, ↓reduceIte] using Rank.isFormOn_zero (p := p) (G := G) ({i₀} : Finset ι) }
  have hVaS : ∀ x, x ∈ Va.zeroSet ↔ ∀ j, V.supp j ⊆ I.erase i₀ → V.comp j x = 0 := by
    intro x
    simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, Va]
    refine forall_congr' fun j => ?_
    by_cases h : V.supp j ⊆ I.erase i₀ <;> simp [h]
  have hVa0 : ∃ x, x ∈ Va.zeroSet := ⟨0, (hVaS 0).2 fun j _ => MixedLinearMap.zero_mem_zeroSet hV j⟩
  have hSsize := Extension.varSize_mixed Va hVa0
  set S : Finset (∀ i, G i) := univ.filter fun y => y ∈ Va.zeroSet with hS
  -- there is a point with no relation
  have hex : ∃ x : ∀ i, G i, (∀ j, V.supp j ⊆ I.erase i₀ → V.comp j x = 0) ∧
      ∀ (c : Fin t' → ZMod p) (μ : Fin rV → ZMod p) (ν : Fin t → ZMod p),
        (∀ a : G i₀, relF V β ρ I i₀ c μ ν (Function.update x i₀ a) = 0) → c = 0 := by
    by_contra hcon
    push Not at hcon
    set T1 : Finset ((Fin t' → ZMod p) × (Fin rV → ZMod p) × (Fin t → ZMod p)) :=
      univ.filter fun κ => ∃ l, κ.1 l = 1 with hT1
    set B : ((Fin t' → ZMod p) × (Fin rV → ZMod p) × (Fin t → ZMod p)) → Finset (∀ i, G i) := fun κ =>
      univ.filter fun x => ∀ a : G i₀, relF V β ρ I i₀ κ.1 κ.2.1 κ.2.2 (Function.update x i₀ a) = 0 with hB
    have hcover : ∀ x ∈ S, ∃ κ ∈ T1, x ∈ B κ := by
      intro x hx
      have hxS := (hVaS x).1 (Finset.mem_filter.1 hx).2
      obtain ⟨c, μ, ν, hrel, hc⟩ := hcon x hxS
      obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
        by_contra h
        push Not at h
        exact hc (funext h)
      refine ⟨((c l)⁻¹ • c, (c l)⁻¹ • μ, (c l)⁻¹ • ν), ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, l, ?_⟩
        simp [hl]
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_⟩
        simp only [relF_smul, hrel a, mul_zero]
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hVa0
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨x0, hx0⟩ := hSne
    obtain ⟨κ1, hκ1, -⟩ := hcover x0 hx0
    have hT1ne : T1.Nonempty := ⟨κ1, hκ1⟩
    have hT1pos : (0 : ℝ) < T1.card := by exact_mod_cast hT1ne.card_pos
    have hSB : (S.card : ℝ) ≤ ∑ κ ∈ T1, ((B κ).card : ℝ) := by
      have h1 : S ⊆ T1.biUnion B := fun x hx => by
        obtain ⟨κ, hκ, hxκ⟩ := hcover x hx
        exact Finset.mem_biUnion.2 ⟨κ, hκ, hxκ⟩
      have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
      exact_mod_cast h2
    obtain ⟨κ, hκT, hκB⟩ := Finset.exists_le_of_sum_le hT1ne
      (f := fun _ => (S.card : ℝ) / T1.card) (g := fun κ => ((B κ).card : ℝ)) (by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine le_trans (le_of_eq ?_) hSB
        field_simp)
    obtain ⟨l, hl⟩ := (Finset.mem_filter.1 hκT).2
    have hcard : (T1.card : ℝ) ≤ (p : ℝ) ^ (t' + rV + t) := by
      have h1 : T1.card ≤ Fintype.card ((Fin t' → ZMod p) × (Fin rV → ZMod p) × (Fin t → ZMod p)) := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
      have : p ^ t' * (p ^ rV * p ^ t) = p ^ (t' + rV + t) := by ring
      rw [this] at h1
      exact_mod_cast h1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hGpos : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    -- the norm of the character sum is at least `η`
    have hnorm := expect_ep_relF hi₀ V β ρ hβ hρ κ.1 κ.2.1 κ.2.2
    have hlow : η ≤ ‖𝔼 x, ep p (relF V β ρ I i₀ κ.1 κ.2.1 κ.2.2 x)‖ := by
      rw [hnorm]
      refine le_trans hη ?_
      rw [le_div_iff₀ hGpos]
      have h1 : (S.card : ℝ) / T1.card ≤ ((univ.filter fun x : ∀ i, G i =>
          ∀ a : G i₀, relF V β ρ I i₀ κ.1 κ.2.1 κ.2.2 (Function.update x i₀ a) = 0).card : ℝ) := hκB
      have h2 : ((p : ℝ) ^ (Fintype.card ι * rV))⁻¹ * Fintype.card (∀ i, G i) ≤ S.card := hSsize
      have h3 : ((p : ℝ) ^ ((Fintype.card ι + 1) * rV + t + t'))⁻¹ * Fintype.card (∀ i, G i) ≤
          (S.card : ℝ) / T1.card := by
        rw [le_div_iff₀ hT1pos]
        calc ((p : ℝ) ^ ((Fintype.card ι + 1) * rV + t + t'))⁻¹ * Fintype.card (∀ i, G i) * T1.card
            ≤ ((p : ℝ) ^ ((Fintype.card ι + 1) * rV + t + t'))⁻¹ * Fintype.card (∀ i, G i) *
                (p : ℝ) ^ (t' + rV + t) :=
              mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = ((p : ℝ) ^ (Fintype.card ι * rV))⁻¹ * Fintype.card (∀ i, G i) := by
              have : (Fintype.card ι + 1) * rV + t + t' = Fintype.card ι * rV + (t' + rV + t) := by ring
              rw [this, pow_add]
              field_simp
          _ ≤ S.card := h2
      exact h3.trans h1
    -- but the quasirandomness gives the opposite bound
    have hlt := hq l κ.1 (fun j => if i₀ ∈ V.supp j ∧ V.supp j ⊆ I then κ.2.1 j else 0) κ.2.2 hl
    have hrw : (𝔼 x, ep p (∑ l', κ.1 l' * ρ l' x +
        ∑ j, (if i₀ ∈ V.supp j ∧ V.supp j ⊆ I then κ.2.1 j else 0) * V.comp j x + ∑ j, κ.2.2 j * β j x)) =
        𝔼 x, ep p (relF V β ρ I i₀ κ.1 κ.2.1 κ.2.2 x) := by
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [relF_eq_phase]
    rw [hrw] at hlt
    exact absurd hlt (not_lt.2 hlow)
  obtain ⟨x, hxS, hxgood⟩ := hex
  obtain ⟨e, he1, he2, he3⟩ := good_points hi₀ V β ρ hβ hρ x hxS hxgood
  exact ⟨e, fun l l' i hi => by rw [he1 l i hi, he1 l' i hi], he2, he3⟩

end Indep4

end RestrictedAPInverse.Mil26E
