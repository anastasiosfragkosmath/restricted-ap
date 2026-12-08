module

public import RestrictedAPInverse.Rank.NonzeroConn
public import RestrictedAPInverse.Rank.BiasHomog
public import RestrictedAPInverse.Rank.Density
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Multilinear.Character

/-!
# [MultilinearExtensions] §2: preliminaries
Forms are functions of the full point (`IsFormOn p I f`); a "variety of codimension `d`" is the zero set of a
multiaffine map to a `d`-dimensional space, or of a mixed-linear map with `d` components.

* `varSize` ([MultilinearExtensions] Lemma 2.3, L245): a non-empty variety of codimension `d` has at least
  `p^{-kd}|G_{[k]}|` points (this is `LukaRank.basicDensityL`); `varSize_mixed` is the same for `MixedLinearMap.zeroSet`.
* `mlBias` (Lovett, L247-L250): the bias of a multiaffine form is at most that of its top multilinear part
  (`LukaRank.biasHomog`); `norm_bias_le_of_forms` is the form used here, for `α = a + ∑ F_κ` with `a` a form on all
  coordinates and every other `F_κ` a form on a proper subset.
* `nonzeroPtLemma` (L253-L268).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- A form on `I` is multiaffine (affine in each coordinate). -/
lemma isMultiaffine_of_isFormOn {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    IsMultiaffine f := by
  intro d x a b c
  by_cases hd : d ∈ I
  · have h1 := hf.2 d hd x (a + b - c) c
    have h2 := hf.2 d hd x a b
    rw [sub_add_cancel] at h1
    linear_combination h2 - h1
  · rw [isFormOn_update_notMem hf hd, isFormOn_update_notMem hf hd, isFormOn_update_notMem hf hd,
      isFormOn_update_notMem hf hd]
    ring

/-- The map `x ↦ (β_j x)_j` of a mixed-linear map is multiaffine. -/
lemma isMultiaffine_comp {d : ℕ} (β : MixedLinearMap p G d) : IsMultiaffine (fun x => fun j => β.comp j x) := by
  intro e x a b c
  funext j
  exact isMultiaffine_of_isFormOn (β.isFormOn j) e x a b c

open Classical in
/-- **`MLExt.varSize`** ([MultilinearExtensions] Lemma `varSize`, `arXiv:1906.04807v1/main.tex` L245; Lemma 11 of
[LukaRank]): a non-empty variety `B = {β = 0}` of codimension `d` (`β : G_{[k]} → H` multiaffine, `dim H ≤ d`) satisfies
`|B| ≥ p^{-kd}|G_{[k]}|` (`F = F_p`, `k = |ι|`). -/
theorem varSize {H : Type*} [AddCommGroup H] [Module (ZMod p) H] [Finite H] {d : ℕ} (β : (∀ i, G i) → H)
    (hβ : IsMultiaffine β) (hH : Module.finrank (ZMod p) H ≤ d) (hne : ∃ x, β x = 0) :
    ((p : ℝ) ^ (Fintype.card ι * d))⁻¹ * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun y => β y = 0).card : ℝ) :=
  basicDensityL_card β hβ hH hne

open Classical in
/-- `varSize` for the zero set of a mixed-linear map with `d` components. -/
theorem varSize_mixed {d : ℕ} (β : MixedLinearMap p G d) (hne : ∃ x, x ∈ β.zeroSet) :
    ((p : ℝ) ^ (Fintype.card ι * d))⁻¹ * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) := by
  have h := varSize (p := p) (G := G) (H := Fin d → ZMod p) (d := d) (fun x => fun j => β.comp j x)
    (isMultiaffine_comp β) (by simp) (by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, funext fun j => hx j⟩)
  have hset : (Finset.univ.filter fun y => y ∈ β.zeroSet) =
      Finset.univ.filter fun y => (fun j => β.comp j y) = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hy => funext fun j => hy j, fun hy j => congrFun hy j⟩
  rw [hset]
  convert h

/-- **`MLExt.mlBias`** ([MultilinearExtensions] Lemma `mlBias`, L247-L250; Lovett Lemma 2.1; this is
`LukaRank.biasHomog`): for a multiaffine form `α` on `k ≥ 1` coordinates with top multilinear part
`α^{lin} = multilinPart α univ`, `|𝔼 ep(α)| ≤ 𝔼 ep(α^{lin})`, and the right side is a nonnegative real. -/
theorem mlBias [Nonempty ι] (α : (∀ i, G i) → ZMod p) (hα : IsMultiaffine α) :
    ∃ b : ℝ, 0 ≤ b ∧ bias p (multilinPart α Finset.univ) = b ∧ ‖bias p α‖ ≤ b :=
  biasHomog_of_isMultiaffine α hα

/-- The form of `mlBias` used by `nonzeroPtLemma` and `orthoStrong`: if `a` is a form on all coordinates and
`F_κ` is a form on the proper subset `T κ`, then `|𝔼 ep(a + ∑ F_κ)| ≤ ‖𝔼 ep(a)‖`. -/
theorem norm_bias_le_of_forms [Nonempty ι] {κ : Type*} [Fintype κ] (a : (∀ i, G i) → ZMod p)
    (ha : IsFormOn p Finset.univ a) (T : κ → Finset ι) (hT : ∀ c, T c ≠ Finset.univ)
    (F : κ → (∀ i, G i) → ZMod p) (hF : ∀ c, IsFormOn p (T c) (F c)) :
    ‖bias p (fun x => a x + ∑ c, F c x)‖ ≤ ‖bias p a‖ := by
  classical
  let αI : Finset ι → (∀ i, G i) → ZMod p := fun J x =>
    (if J = Finset.univ then a x else 0) + ∑ c ∈ Finset.univ.filter (fun c => T c = J), F c x
  have hform : ∀ J, IsFormOn p J (αI J) := by
    intro J
    have h1 : IsFormOn p J (fun x => if J = Finset.univ then a x else 0) := by
      by_cases hJ : J = Finset.univ
      · subst hJ; simpa using ha
      · simpa [hJ] using isFormOn_zero (p := p) (G := G) J
    have h2 : IsFormOn p J (fun x => ∑ c ∈ Finset.univ.filter (fun c => T c = J), F c x) := by
      refine isFormOn_sum _ _ ?_
      intro c hc
      have : T c = J := (Finset.mem_filter.1 hc).2
      exact this ▸ hF c
    exact isFormOn_add h1 h2
  have hdec : ∀ x, a x + ∑ c, F c x = ∑ J, αI J x := by
    intro x
    simp only [αI, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_eq' Finset.univ Finset.univ] ; simp
    · exact (Finset.sum_fiberwise Finset.univ T (fun c => F c x)).symm
  have hα : IsMultiaffine (fun x => a x + ∑ c, F c x) := by
    intro d x u v w
    have h1 := isMultiaffine_of_isFormOn ha d x u v w
    have h2 : ∀ c, F c (Function.update x d (u + v - w)) =
        F c (Function.update x d u) + F c (Function.update x d v) - F c (Function.update x d w) :=
      fun c => isMultiaffine_of_isFormOn (hF c) d x u v w
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]
    ring
  obtain ⟨b, hb0, hbb, hnorm⟩ := biasHomog (fun x => a x + ∑ c, F c x) hα αI hform hdec
  have htop : αI Finset.univ = a := by
    funext x
    simp only [αI, ite_true]
    have : (Finset.univ.filter (fun c => T c = Finset.univ)) = ∅ := by
      ext c; simp [hT c]
    simp [this]
  rw [htop] at hbb
  rw [hbb, Complex.norm_real, Real.norm_of_nonneg hb0]
  exact hnorm

/-- Orthogonality over `F_p^n`: `𝔼_λ ep(∑ λ_i v_i) = 1_{v = 0}`. -/
lemma expect_ep_sum_mul (n : ℕ) (v : Fin n → ZMod p) :
    𝔼 lam : Fin n → ZMod p, ep p (∑ i, lam i * v i) = if v = 0 then 1 else 0 := by
  have h := expect_ep_dotProduct p v
  simpa [dotProduct, mul_comm] using h

/-- A form on `I` with `I` nonempty vanishes at `0`. -/
lemma isFormOn_apply_zero {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (hI : I.Nonempty) :
    f 0 = 0 := by
  obtain ⟨j, hj⟩ := hI
  have h := hf.map_update_zero hj 0
  have e : Function.update (0 : ∀ i, G i) j (0 : G j) = 0 := (Function.update_eq_self_iff).2 rfl
  rwa [e] at h

open Classical in
/-- **`MLExt.nonzeroPtLemma`** ([MultilinearExtensions] Lemma `nonzeroPtLemma`, `arXiv:1906.04807v1/main.tex` L253-L268),
`F = F_p`, `k = |ι| ≥ 1`: let `ρ, β_1, …, β_r` be multilinear forms on `G_{[k]}` and `m ∈ ℕ` with
`‖𝔼 ep(ρ + λ·β)‖ < p^{-k(r+m)}` for all `λ ∈ F^r`. Then for any multilinear forms `γ_i` on `G_{I_i}`,
`∅ ≠ I_i ⊊ [k]`, `i ∈ [m]`, there is a point `x` with `ρ(x) = 1`, `β_i(x) = 0` and `γ_i(x_{I_i}) = 0` for all `i`.
(The source writes the average as a nonnegative real; here it is the norm of the average. For `k = 0` the hypothesis
is contradictory, so `Nonempty ι` loses nothing.) -/
theorem nonzeroPtLemma [Nonempty ι] (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ)
    {r : ℕ} (β : Fin r → (∀ i, G i) → ZMod p) (hβ : ∀ i, IsFormOn p Finset.univ (β i)) {m : ℕ}
    (I : Fin m → Finset ι) (γ : Fin m → (∀ i, G i) → ZMod p) (hI : ∀ i, (I i).Nonempty ∧ I i ≠ Finset.univ)
    (hγ : ∀ i, IsFormOn p (I i) (γ i))
    (hbias : ∀ lam : Fin r → ZMod p,
      ‖bias p (fun x => ρ x + ∑ i, lam i * β i x)‖ < ((p : ℝ) ^ (Fintype.card ι * (r + m)))⁻¹) :
    ∃ x, ρ x = 1 ∧ (∀ i, β i x = 0) ∧ ∀ i, γ i x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- Claim A: on the common zero set, `ρ = 0`
  have hA : ∀ x, (∀ i, β i x = 0) → (∀ i, γ i x = 0) → ρ x = 0 := by
    intro x hbx hgx
    by_contra hρx
    have h1 : ρ (Function.update x i₀ ((ρ x)⁻¹ • x i₀)) = 1 := by
      rw [hρ.map_update_smul (Finset.mem_univ i₀) x (ρ x)⁻¹ (x i₀), Function.update_eq_self]
      exact inv_mul_cancel₀ hρx
    have h2 : ∀ i, β i (Function.update x i₀ ((ρ x)⁻¹ • x i₀)) = 0 := by
      intro i
      rw [(hβ i).map_update_smul (Finset.mem_univ i₀) x (ρ x)⁻¹ (x i₀), Function.update_eq_self, hbx i,
        mul_zero]
    obtain ⟨i, hi⟩ := hcon _ h1 h2
    apply hi
    by_cases hi0 : i₀ ∈ I i
    · rw [(hγ i).map_update_smul hi0 x (ρ x)⁻¹ (x i₀), Function.update_eq_self, hgx i, mul_zero]
    · rw [isFormOn_update_notMem (hγ i) hi0]; exact hgx i
  -- Claim B: the common zero set is a nonempty variety, so it is dense
  let 𝔟 : MixedLinearMap p G (r + m) :=
    MixedLinearMap.append (⟨fun _ => Finset.univ, β, hβ⟩ : MixedLinearMap p G r) ⟨I, γ, hγ⟩
  have hmem : ∀ x, x ∈ 𝔟.zeroSet ↔ (∀ i, β i x = 0) ∧ ∀ i, γ i x = 0 := by
    intro x
    rw [MixedLinearMap.zeroSet_append]
    exact Iff.rfl
  have hne : ∃ x, x ∈ 𝔟.zeroSet := by
    refine ⟨0, (hmem 0).2 ⟨fun i => isFormOn_apply_zero (hβ i) Finset.univ_nonempty, fun i =>
      isFormOn_apply_zero (hγ i) (hI i).1⟩⟩
  have hB := varSize_mixed 𝔟 hne
  set S := Finset.univ.filter fun y => y ∈ 𝔟.zeroSet with hS
  -- Claim C: the density of the zero set is an average of biases
  have hGpos : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hind : ∀ x, (if x ∈ 𝔟.zeroSet then (1 : ℂ) else 0) =
      ep p (ρ x) * ((𝔼 lam : Fin r → ZMod p, ep p (∑ i, lam i * β i x)) *
        (𝔼 mu : Fin m → ZMod p, ep p (∑ i, mu i * γ i x))) := by
    intro x
    rw [expect_ep_sum_mul, expect_ep_sum_mul]
    by_cases hx : x ∈ 𝔟.zeroSet
    · obtain ⟨h1, h2⟩ := (hmem x).1 hx
      have hb : (fun i => β i x) = 0 := funext h1
      have hg : (fun i => γ i x) = 0 := funext h2
      simp [hx, hb, hg, hA x h1 h2, ep_zero]
    · have : ¬ ((fun i => β i x) = 0 ∧ (fun i => γ i x) = 0) := by
        rintro ⟨h1, h2⟩
        exact hx ((hmem x).2 ⟨fun i => congrFun h1 i, fun i => congrFun h2 i⟩)
      by_cases h1 : (fun i => β i x) = 0
      · have h2 : ¬ (fun i => γ i x) = 0 := fun h2 => this ⟨h1, h2⟩
        simp [hx, h2]
      · simp [hx, h1]
  have hdens : (((S.card : ℝ) / Fintype.card (∀ i, G i) : ℝ) : ℂ) =
      𝔼 lam : Fin r → ZMod p, 𝔼 mu : Fin m → ZMod p, 𝔼 x : ∀ i, G i,
        ep p (ρ x + ∑ i, lam i * β i x + ∑ i, mu i * γ i x) := by
    have h1 : (((S.card : ℝ) / Fintype.card (∀ i, G i) : ℝ) : ℂ) =
        𝔼 x : ∀ i, G i, (if x ∈ 𝔟.zeroSet then (1 : ℂ) else 0) := by
      rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ]
      push_cast
      rfl
    have h2 : ∀ x : ∀ i, G i, ep p (ρ x) * ((𝔼 lam : Fin r → ZMod p, ep p (∑ i, lam i * β i x)) *
        (𝔼 mu : Fin m → ZMod p, ep p (∑ i, mu i * γ i x))) =
        𝔼 lam : Fin r → ZMod p, 𝔼 mu : Fin m → ZMod p,
          ep p (ρ x + ∑ i, lam i * β i x + ∑ i, mu i * γ i x) := by
      intro x
      rw [Finset.expect_mul, Finset.mul_expect]
      refine Finset.expect_congr rfl fun lam _ => ?_
      rw [Finset.mul_expect, Finset.mul_expect]
      refine Finset.expect_congr rfl fun mu _ => ?_
      rw [← ep_add, ← ep_add, add_assoc]
    rw [h1]
    simp_rw [hind, h2]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun lam _ => ?_
    rw [Finset.expect_comm]
  -- Each Fourier coefficient is small
  have hT : ∀ lam : Fin r → ZMod p, ∀ mu : Fin m → ZMod p,
      ‖𝔼 x : ∀ i, G i, ep p (ρ x + ∑ i, lam i * β i x + ∑ i, mu i * γ i x)‖ <
        ((p : ℝ) ^ (Fintype.card ι * (r + m)))⁻¹ := by
    intro lam mu
    have hform : IsFormOn p Finset.univ (fun x => ρ x + ∑ i, lam i * β i x) :=
      isFormOn_add hρ (isFormOn_sum _ _ fun i _ => isFormOn_const_mul (hβ i) (lam i))
    have hle := norm_bias_le_of_forms (p := p) (G := G) _ hform I (fun i => (hI i).2)
      (fun i x => mu i * γ i x) (fun i => isFormOn_const_mul (hγ i) (mu i))
    calc ‖𝔼 x : ∀ i, G i, ep p (ρ x + ∑ i, lam i * β i x + ∑ i, mu i * γ i x)‖
        = ‖bias p (fun x => ρ x + ∑ i, lam i * β i x + ∑ i, mu i * γ i x)‖ := rfl
      _ ≤ ‖bias p (fun x => ρ x + ∑ i, lam i * β i x)‖ := hle
      _ < _ := hbias lam
  have hlt : ‖((((S.card : ℝ) / Fintype.card (∀ i, G i) : ℝ)) : ℂ)‖ <
      ((p : ℝ) ^ (Fintype.card ι * (r + m)))⁻¹ := by
    rw [hdens]
    have hin : ∀ lam : Fin r → ZMod p,
        ‖𝔼 mu : Fin m → ZMod p, 𝔼 x : ∀ i, G i,
          ep p (ρ x + ∑ i, lam i * β i x + ∑ i, mu i * γ i x)‖ <
          ((p : ℝ) ^ (Fintype.card ι * (r + m)))⁻¹ := by
      intro lam
      refine lt_of_le_of_lt (RCLike.norm_expect_le (K := ℂ)) ?_
      exact Finset.expect_lt (fun mu _ => (hT lam mu).le) ⟨0, Finset.mem_univ _, hT lam 0⟩
    refine lt_of_le_of_lt (RCLike.norm_expect_le (K := ℂ)) ?_
    exact Finset.expect_lt (fun lam _ => (hin lam).le) ⟨0, Finset.mem_univ _, hin 0⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hlt
  have hle : ((p : ℝ) ^ (Fintype.card ι * (r + m)))⁻¹ ≤ (S.card : ℝ) / Fintype.card (∀ i, G i) := by
    rw [le_div_iff₀ hGpos]
    exact hB
  exact absurd hlt (not_lt.2 hle)

end RestrictedAPInverse.Extension
