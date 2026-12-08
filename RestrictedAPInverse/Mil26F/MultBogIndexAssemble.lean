module

public import RestrictedAPInverse.Mil26F.MultBogIndexForms
public import RestrictedAPInverse.Mil26F.MultBogIndexRounds
public import RestrictedAPInverse.Mil26F.DisplaysPET
public import RestrictedAPInverse.Mil26F.Phase4Step1Chain

/-!
# [Mil26] `multbogstep`: the end of the proof, from the final stage to the system `(ψ_x : W ∩ V'_x → H)`
Proposition `multbogstep` ([Mil26] L1432-L1436, final paragraph of the proof, L1645).  From the final output `o` of the
iteration (`MultBogR.multbog_rounds_ext`: no nonempty member of `𝒟` left, so `V'_x` is zero) with the system `Φ` on the set `A`
(multilinear on `S_x = C_x ∩ L_x`), at least `δ |U|³` respected additive quadruples of `A` and, for each `a ∈ A`, the
tree count (`MultBog.multbog_tree_alt` with `mlTreeSetting`, as `tree_input` calls it: at least `4^{-N} |U|^N` tuples `z` with `altSum z = a` and a multilinear variety
`S ⊆ S_a` of codimension `≤ N Rb` on which `Φ a = ∑ (-1)^i φ₁(z i)`), `index_assemble` produces

* the sets `A₀, B₀ ⊆ [M]` of size at most `4R` (pigeonhole `exists_index_sets`) and `X' = {x ∈ A : A_x ⊆ A₀, B_x ⊆ B₀}`;
* the multilinear variety `W = {γ_i = 0 : i ∈ A₀}` (homogeneous, `4R + N` components) independent of `x`, and the linear system
  `α(x, ·) = θ_i(π x, ·)`, `i ∈ B₀` (`π : G₀ → U` a linear projection), on the whole group `G₀ = G_0`;
* the system `φ₃ x = (W ∩ V_x → H)`, `φ₃ x = Φ x` on `X'` (and `0` off `X'`), as an MM-`(r₃ + r₃)`-map with `r₃ = 4R + N`;
* `PetEqn3 dd c₃ s U φ₁ φ₃ x` for `x ∈ X₃ = X'` with `c₃ = p^{-k(N Rb + s)}`, `s = r₃ + r₃`, and the count of respected quadruples
  of `X₃` in `φ₃` (at least `δ |U|³ (M+1)^{-2·4R}`).

Deviation from the printed proof: `A₀, B₀` are obtained by a deterministic pigeonhole instead of random sets (same bound
`m^{-O(r')}`); the domain of `φ₃ x` is `W ∩ V_x` with `W, V_x` cut out by the index sets `A₀, B₀` (which contain `A_x, B_x`),
and the zero-set count of `PetEqn3` intersects the tree variety `S` with `W ∩ V_x`, of at most `s` more components.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.MultBogIdx

open Finset RestrictedAPInverse RestrictedAPInverse.Mil26E

section Ext

variable {p : ℕ} {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] {W H : Type} [Zero H]

open Classical in
/-- The system `Φ` on the finite set `X' ⊆ U` extended by `0` to all of `Y`. -/
def extendSys (U : Submodule (ZMod p) Y) (X' : Finset U) (Φ : U → W → H) : Y → W → H :=
  fun x w => if h : ∃ u : U, u ∈ X' ∧ (u : Y) = x then Φ h.choose w else 0

lemma extendSys_coe (U : Submodule (ZMod p) Y) (X' : Finset U) (Φ : U → W → H) {u : U} (hu : u ∈ X') :
    extendSys U X' Φ (u : Y) = Φ u := by
  classical
  funext w
  have h : ∃ u' : U, u' ∈ X' ∧ (u' : Y) = u := ⟨u, hu, rfl⟩
  simp only [extendSys, h, ↓reduceDIte]
  have : h.choose = u := Subtype.ext h.choose_spec.2
  rw [this]

lemma extendSys_of_not (U : Submodule (ZMod p) Y) (X' : Finset U) (Φ : U → W → H) {x : Y}
    (h : ¬ ∃ u : U, u ∈ X' ∧ (u : Y) = x) : extendSys U X' Φ x = fun _ => 0 := by
  classical
  funext w
  simp only [extendSys, h, ↓reduceDIte]

end Ext

section Basic

variable {p : ℕ} [Fact p.Prime]

/-- A linear projection `Y → U` that is the identity on `U`. -/
lemma exists_proj {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] (U : Submodule (ZMod p) Y) :
    ∃ π : Y →ₗ[ZMod p] U, ∀ u : U, π u = u := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (by simp)
  exact ⟨g, fun u => by simpa using LinearMap.congr_fun hg u⟩

lemma coe_altSum {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] (U : Submodule (ZMod p) Y) {n : ℕ}
    (q : Fin n → U) : altSum (fun i => (q i : Y)) = ((altSum q : U) : Y) := by
  unfold altSum
  rw [← U.subtype_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

/-- `exp (-s) ≤ 4^{-N}` once `s ≥ 2 N`. -/
lemma exp_neg_le_quarter (N : ℕ) {s : ℝ} (hs : 2 * (N : ℝ) ≤ s) : Real.exp (-s) ≤ ((1 : ℝ) / 4) ^ N := by
  have hl : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_two_lt_d9
    linarith
  have e : ((1 : ℝ) / 4) ^ N = Real.exp (-(N * Real.log 4)) := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div, inv_pow]
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

end Basic

section Main

variable {p k : ℕ} [Fact p.Prime] {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

/-- A point satisfying the equations of the index sets `A₀ ⊇ A_u`, `B₀ ⊇ B_u` lies in `S_u`. -/
lemma mem_svar_of_index {M R RV : ℕ} (U : Submodule (ZMod p) (G 0))
    (o : MLBogOut p k M R RV U (fun i : Fin k => G i.succ)) (hV : ∀ x j w, (o.V' x).comp j w = 0)
    (π : G 0 →ₗ[ZMod p] U) (hπ : ∀ u : U, π u = u) (A₀ B₀ : Finset (Fin M)) (u : U) (hA : o.A u ⊆ A₀)
    (hB : o.B u ⊆ B₀) (w : ∀ i : Fin k, G i.succ) (h1 : ∀ i ∈ A₀, o.γ i w = 0)
    (h2 : ∀ i ∈ B₀, o.θ i (π (u : G 0)) w = 0) : w ∈ (o.Svar u).zeroSet := by
  rw [o.mem_zeroSet_Svar]
  refine ⟨fun i hi => h1 i (hA hi), fun i hi => ?_, fun j => hV u j w⟩
  have := h2 i (hB hi)
  rwa [hπ] at this

open Classical in
/-- **The end of `multbogstep`** ([Mil26] L1645): see the module docstring. -/
theorem index_assemble (hk : 1 ≤ k) {M R RV : ℕ} (L dd N Rb : ℕ) (hL : L = 2 * dd) (hN : N = 2 * dd - 1)
    (U : Submodule (ZMod p) (G 0)) [Fintype U] (φ1 : G 0 → (∀ i : Fin k, G i.succ) → H)
    (o : MLBogOut p k M R RV U (fun i : Fin k => G i.succ)) (hV : ∀ x j w, (o.V' x).comp j w = 0)
    (Φ : U → (∀ i : Fin k, G i.succ) → H) (A : Finset U)
    (hmult : ∀ a ∈ A, IsMultilinearOn (o.Svar a).zeroSet (Φ a)) (δ : ℝ)
    (hquad : δ * (Fintype.card U : ℝ) ^ 3 ≤ ((Finset.univ.filter fun q : Fin 4 → U =>
      altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ o.Resp Φ q).card : ℝ))
    (htree : ∀ a ∈ A, ((1 : ℝ) / 4) ^ N * (Fintype.card U : ℝ) ^ N ≤
      ((Finset.univ.filter fun z : Fin L → U => altSum z = a ∧
        ∃ S, MultBog.MLVar p (fun i : Fin k => G i.succ) (N * Rb) S ∧ S ⊆ (o.Svar a).zeroSet ∧
          ∀ w ∈ S, Φ a w = ∑ i : Fin L, ((-1 : ℤ) ^ (i : ℕ)) • φ1 (z i : G 0) w).card : ℝ)) :
    ∃ (X₃ : Finset (G 0)) (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H ((4 * R + N) + (4 * R + N)))
      (W : MixedLinearMap p (fun i : Fin k => G i.succ) (4 * R + N))
      (α : LinSys p (G 0) (fun i : Fin k => G i.succ) (4 * R + N)),
      W.IsHomogeneous ∧ (∀ x, (φ3 x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) ∧ (∀ x, (φ3 x).dom.IsHomogeneous) ∧
      (∀ x ∈ X₃, PetEqn3 dd (((p : ℝ) ^ (k * (N * Rb + ((4 * R + N) + (4 * R + N)))))⁻¹)
        (((4 * R + N) + (4 * R + N) : ℕ) : ℝ) U φ1 φ3 x) ∧
      δ * (Fintype.card U : ℝ) ^ 3 ≤ ((M : ℝ) + 1) ^ (2 * (4 * R)) *
        ((Finset.univ.filter fun q : Fin 4 → G 0 => (∀ i, q i ∈ X₃) ∧ IsAdditiveTuple q ∧
          IsVarietyRespected φ3 q).card : ℝ) := by
  subst hL
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨π, hπ⟩ := exists_proj U
  -- the pigeonhole on the index sets
  set Q : Finset (Fin 4 → U) := Finset.univ.filter fun q => altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ o.Resp Φ q with hQ
  obtain ⟨A₀, B₀, hA₀, hB₀, hpig⟩ := exists_index_sets Q o.A o.B o.A_card o.B_card
  simp only [Fintype.card_fin] at hA₀ hB₀ hpig
  set X' : Finset U := A.filter fun x => o.A x ⊆ A₀ ∧ o.B x ⊆ B₀ with hX'
  -- the variety `W` and the linear system `α`
  obtain ⟨W, hWh, hW⟩ := exists_mlm o.Jγ o.γ o.γ_form o.adm_γ A₀ (n := 4 * R + N) (by omega)
  obtain ⟨α, hα⟩ := exists_linSys (X := G 0) o.Iθ (fun i x => o.θ i (π x)) (fun i x => o.θ_form i (π x))
    (fun i x x' w => by rw [map_add]; exact o.θ_add i _ _ w) (fun i x => o.adm_θ i (π x)) B₀
    (n := 4 * R + N) (by omega)
  have hsub : ∀ u ∈ X', (W.append (α.toMLM (u : G 0))).zeroSet ⊆ (o.Svar u).zeroSet := by
    intro u hu w hw
    rw [MixedLinearMap.zeroSet_append] at hw
    have hu' := (Finset.mem_filter.1 hu).2
    exact mem_svar_of_index U o hV π hπ A₀ B₀ u hu'.1 hu'.2 w ((hW w).1 hw.1) ((hα _ w).1 hw.2)
  set Ψ : G 0 → (∀ i : Fin k, G i.succ) → H := extendSys U X' Φ with hΨdef
  have hΨ : ∀ x, IsMultilinearOn (W.append (α.toMLM x)).zeroSet (Ψ x) := by
    intro x
    by_cases h : ∃ u : U, u ∈ X' ∧ (u : G 0) = x
    · obtain ⟨u, hu, rfl⟩ := h
      rw [hΨdef, extendSys_coe U X' Φ hu]
      exact (hmult u (Finset.mem_filter.1 hu).1).mono (hsub u hu)
    · rw [hΨdef, extendSys_of_not U X' Φ h]
      intro i x a b _ _ _
      simp
  let φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H ((4 * R + N) + (4 * R + N)) :=
    fun x => ⟨W.append (α.toMLM x), Ψ x, hΨ x⟩
  refine ⟨X'.image (fun u : U => (u : G 0)), φ3, W, α, hWh, ?_, ?_, ?_, ?_⟩
  · intro x
    show (W.append (α.toMLM x)).zeroSet = _
    rw [MixedLinearMap.zeroSet_append]
    rfl
  · intro x
    exact ph4s1_isHomogeneous_append hWh (α.toMLM_isHomogeneous x)
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    have huA : u ∈ A := (Finset.mem_filter.1 hu).1
    have ht := htree u huA
    have hDh : (W.append (α.toMLM (u : G 0))).IsHomogeneous :=
      ph4s1_isHomogeneous_append hWh (α.toMLM_isHomogeneous _)
    have hDvar : MultBog.MLVar p (fun i : Fin k => G i.succ) ((4 * R + N) + (4 * R + N))
        (W.append (α.toMLM (u : G 0))).zeroSet :=
      ⟨_, W.append (α.toMLM (u : G 0)), fun j => Or.inl (hDh j), card_nzIdx_le_self _, rfl⟩
    unfold PetEqn3
    rw [Nat.card_eq_fintype_card, ← hN]
    have hs : 2 * (N : ℝ) ≤ (((4 * R + N) + (4 * R + N) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * N ≤ (4 * R + N) + (4 * R + N))
    refine le_trans (mul_le_mul_of_nonneg_right (exp_neg_le_quarter N hs) (by positivity)) (ht.trans ?_)
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun z i => (z i : G 0)) ?_ ?_)
    · intro z hz
      obtain ⟨-, hz1, S, hS, hSsub, hSeq⟩ := Finset.mem_filter.1 hz
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨fun i => (z i).2, by rw [coe_altSum, hz1], ?_⟩
      have hSD := MultBog.MLVar.inter hS hDvar
      refine (MultBog.MLVar.card_ge hSD).trans (Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff] at hw ⊢
      refine ⟨hw.2, ?_⟩
      show Ψ (u : G 0) w - altMap φ1 (fun i => (z i : G 0)) w = 0
      rw [hΨdef, extendSys_coe U X' Φ hu, hSeq w hw.1, altMap, sub_self]
    · intro z _ z' _ h
      exact funext fun i => Subtype.ext (congrFun h i)
  · refine hquad.trans (hpig.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun q j => (q j : G 0)) ?_ ?_)
    · intro q hq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq
      obtain ⟨hqQ, hqs⟩ := hq
      have hqQ' : altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ o.Resp Φ q := by
        have := hqQ
        rw [hQ] at this
        simpa using this
      obtain ⟨hq0, hqA, hres⟩ := hqQ'
      have hqX : ∀ j, q j ∈ X' := fun j => Finset.mem_filter.2 ⟨hqA j, hqs j⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨fun i => Finset.mem_image.2 ⟨q i, hqX i, rfl⟩, ?_, ?_⟩
      · unfold IsAdditiveTuple
        rw [coe_altSum, hq0]
        rfl
      · intro y hy
        have e : ∀ j, (φ3 (q j : G 0)).toFun = Φ (q j) := fun j => extendSys_coe U X' Φ (hqX j)
        have := hres y (fun j => hsub (q j) (hqX j) (hy j))
        simpa only [e] using this
    · intro q _ q' _ h
      exact funext fun i => Subtype.ext (congrFun h i)

end Main

end RestrictedAPInverse.Mil26F.MultBogIdx
