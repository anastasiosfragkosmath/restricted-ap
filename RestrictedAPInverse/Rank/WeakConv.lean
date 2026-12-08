module

public import RestrictedAPInverse.Rank.ConvMass
public import RestrictedAPInverse.Rank.Bohr
public import RestrictedAPInverse.Rank.VarietyZero
public import RestrictedAPInverse.Rank.StrongBase
public import RestrictedAPInverse.Rank.Downset
public import RestrictedAPInverse.Rank.Induction

/-!
# `Conv(k) ⇒ Weak(k+1)`

The proof of Weak from `Conv`, with the external cover, the good layer and the conversion of the output of the lemma on
varieties inside `{A = 0}` ([LukaRank] L650-L690).

**Index relation.** `ConvInv k (Fin.last k)` is `Conv(k+1, k+1)` (`k+1` variables, all directions convolved); it gives
`WeakInv (k+1)`, i.e. `Weak(k+2)` for forms `α` on `G : Fin (k+2) → Type`. The map `A : G_{[k+1]} → G_{k+2}^*` is
`lastForm α` (`A(x') = (y ↦ α(x', y))`), additive in each of the `k+1` coordinates; `{A = 0}` has density `bias α`
(`bias_eq_density`, the dual form of `kernel-density`).

**Proof.** `weak_cover` (`claim-external-cover`): `BohrApprox` gives a multilinear `φ : G_{[k+1]} → F^{r0}` with
`{A = 0} ⊆ {φ = 0} = Z` and an excess of at most `2^{-k-3} c^{2^{k+1}}` of the space. `Conv` is applied to `φ` with error
`η = c^{2^{k+1}}/8`. `weak_core` (`claim-conv-mass`, `claim-good-layer`, `claim-arrangement-containment`, `lemma-variety-in-zero-set`):
the mass lemma gives `𝔼 conv ≥ c^{2^{k+1}} = 8η`, averaging gives a point `x0` with a large approximating sum, a layer of
`(β, γ)` through `x0` lies in `{A = 0}` by the arrangement count, and `varietyInZeroSet` replaces it by multilinear forms.
`weak_of_mixed` transports the `MixedLinearMap` on `G_{[k+1]}` to forms on `Fin (k+2)` with supports in `univ.erase last`.

**Deviations from the printed statement.** The constants are explicit: with `K = k+1`,
`C^weak = 2^{2K+1} C ((K+4+2^K)(4+2^K))^D` and `D^weak = 2D` (printed: `2^{2k+1} C^conv (2^k+k+3)^{2 D^conv}`, `2 D^conv`);
the number of auxiliary forms is `r0 = ⌈log_p(2^{K+3} c^{-2^K})⌉` (printed `2^k log c⁻¹ + (k+3) log 2`, up to rounding). The
hypothesis `Σ|c_i| ≤ 1` of `Conv` is not needed. `Conv` is only used with the real part of the convolution.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section LastForm

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1 + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- `A(x') = (y ↦ α(x', y))`: the linear functional of a form `α` in its last variable. -/
def lastForm (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α) (x' : ∀ i : Fin (k + 1), G i.castSucc) :
    Module.Dual (ZMod p) (G (Fin.last (k + 1))) :=
  AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (fun y => α (Fin.snoc x' y)) (by
    intro a b
    have h := hα.2 (Fin.last (k + 1)) (Finset.mem_univ _) (Fin.snoc x' 0) a b
    simpa only [Fin.update_snoc_last] using h))

lemma lastForm_apply (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α)
    (x' : ∀ i : Fin (k + 1), G i.castSucc) (y : G (Fin.last (k + 1))) :
    lastForm α hα x' y = α (Fin.snoc x' y) := rfl

lemma lastForm_add (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α)
    (d : Fin (k + 1)) (x : ∀ i : Fin (k + 1), G i.castSucc) (a b : G d.castSucc) :
    lastForm α hα (Function.update x d (a + b)) =
      lastForm α hα (Function.update x d a) + lastForm α hα (Function.update x d b) := by
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.add_apply, lastForm_apply, Fin.snoc_update]
  exact hα.2 d.castSucc (Finset.mem_univ _) (Fin.snoc x y) a b

/-- Density of the kernel: `{A = 0}` has density `bias α` ([LukaRank] L236, in the dual formulation). -/
theorem bias_eq_density (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α) :
    bias p α = ((Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) => lastForm α hα x' = 0).card : ℂ) /
      (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℂ) := by
  have h1 : bias p α = 𝔼 x' : (∀ i : Fin (k + 1), G i.castSucc), 𝔼 y : G (Fin.last (k + 1)),
      ep p (α (Fin.snoc x' y)) := by
    unfold bias
    rw [← Fintype.expect_equiv (Fin.snocEquiv G) (fun z => ep p (α (Fin.snoc z.2 z.1))) _ (fun z => rfl)]
    rw [expect_prod_univ_gen, Finset.expect_comm]
  have h2 : ∀ x' : (∀ i : Fin (k + 1), G i.castSucc), 𝔼 y : G (Fin.last (k + 1)), ep p (α (Fin.snoc x' y)) =
      if lastForm α hα x' = 0 then 1 else 0 := by
    intro x'
    have := expect_ep_addMonoidHom (p := p) (lastForm α hα x').toAddMonoidHom
    have hz : (LinearMap.toAddMonoidHom (lastForm α hα x') = 0) ↔ lastForm α hα x' = 0 := by
      constructor
      · intro h; exact LinearMap.ext fun y => by simpa using congrArg (fun f => f y) h
      · intro h; rw [h]; rfl
    rw [if_congr hz rfl rfl] at this
    exact this
  rw [h1]
  simp only [h2]
  rw [Finset.expect_eq_sum_div_card]
  simp [Finset.sum_boole]

end LastForm

section Core

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma isMultiaffine_sub_const {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    {Φ : (∀ i, G i) → ZMod p} (h : IsMultiaffine Φ) (c : ZMod p) : IsMultiaffine (fun x => Φ x - c) := by
  intro d x a b c'
  simp only
  rw [h d x a b c']
  ring

lemma isMultiaffine_apply {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {t : ℕ}
    {γ : (∀ i, G i) → Fin t → ZMod p} (h : IsMultiaffine γ) (i : Fin t) : IsMultiaffine (fun x => γ x i) := by
  intro d x a b c'
  have := congrFun (h d x a b c') i
  simpa using this

/-- **Core of `Conv ⇒ Weak`** (with the mass, good layer and arrangement containment claims and the lemma on
varieties inside `{A = 0}`; [LukaRank] L652-L690): the output of `Conv` at the
last direction, with the mass and excess hypotheses, yields a multilinear variety inside `{A = 0}`. -/
theorem weak_core {H : Type*} [AddCommGroup H] (A : (∀ i, G i) → H)
    (hA : ∀ m : Fin (k + 1), ∀ (z : ∀ m, G m) (a b : G m),
      A (Function.update z m (a + b)) = A (Function.update z m a) + A (Function.update z m b))
    (Z : Set (∀ i, G i)) (η : ℝ) (hη : 0 < η)
    (hE : (2 : ℝ) ^ (k + 1) * ((Finset.univ.filter fun y : (∀ m, G m) => y ∈ Z ∧ A y ≠ 0).card : ℝ) ≤
      η * Fintype.card (∀ m, G m))
    (hmass : 8 * η * Fintype.card (∀ m, G m) ≤ ∑ x, (convSeq Z (k + 1) le_rfl x).re)
    {s t : ℕ} (β : Fin s → (∀ i, G i) → ZMod p) (γ : (∀ i, G i) → Fin t → ZMod p) {m : ℕ} (c : Fin m → ℂ)
    (μ : Fin m → Fin s → ZMod p) (Λ : Finset (Fin t → ZMod p))
    (hβ : ∀ j, IsMultiaffine (β j)) (hγ : IsMultiaffine γ)
    (hΛ : ((Finset.univ.filter fun x : (∀ i, G i) => γ x ∈ Λ).card : ℝ) ≤ η * Fintype.card (∀ i, G i))
    (happ : ∀ x : (∀ i, G i), γ x ∉ Λ →
      ‖convSeq Z (k + 1) le_rfl x - ∑ i, c i * ep p (∑ j, μ i j * β j x)‖ ≤ η) :
    ∃ (R : ℕ) (δ : MixedLinearMap p G R), R ≤ 2 ^ (2 * (k + 1)) * (s + t) ∧ δ.IsHomogeneous ∧
      δ.zeroSet ⊆ {x | A x = 0} := by
  set Fv : (∀ i, G i) → ℝ := fun x => (∑ i, c i * ep p (∑ j, μ i j * β j x)).re with hFv
  obtain ⟨x0, hx0B, hx0F⟩ := exists_good_point (fun x => (convSeq Z (k + 1) le_rfl x).re) Fv
    (fun x => γ x ∈ Λ) η hη (fun x => (convSeq_re_nonneg_le Z (k + 1) le_rfl x).2)
    (fun x hx => by
      have h := (Complex.abs_re_le_norm (convSeq Z (k + 1) le_rfl x - ∑ i, c i * ep p (∑ j, μ i j * β j x))).trans
        (happ x hx)
      rw [Complex.sub_re, abs_le] at h
      simp only [hFv]
      linarith [h.2])
    (by convert hΛ using 3; ext x; simp) hmass
  have hFvx : ∀ x, (∀ j, β j x = β j x0) → Fv x = Fv x0 := by
    intro x hx
    simp only [hFv, hx]
  have hD : ∀ x, (∀ j, β j x = β j x0) → (∀ i, γ x i = γ x0 i) → A x = 0 := by
    intro x hxβ hxγ
    have hγeq : γ x = γ x0 := funext hxγ
    have hnot : γ x ∉ Λ := by rw [hγeq]; exact hx0B
    have h1 := happ x hnot
    have h2 : 2 * η ≤ (convSeq Z (k + 1) le_rfl x).re := by
      have h := (Complex.abs_re_le_norm (convSeq Z (k + 1) le_rfl x - ∑ i, c i * ep p (∑ j, μ i j * β j x))).trans h1
      rw [Complex.sub_re, abs_le] at h
      have : Fv x = Fv x0 := hFvx x hxβ
      simp only [hFv] at this
      simp only [hFv] at hx0F
      linarith [h.1]
    exact arrangement_containment A hA Z η hη hE x h2
  -- the variety defined by `(β - β x0, γ - γ x0)`
  let Ψ : Fin (s + t) → (∀ i, G i) → ZMod p := fun n x => Fin.append (fun j => β j x - β j x0)
    (fun i => γ x i - γ x0 i) n
  have hΨ : ∀ n, IsMultiaffine (Ψ n) := by
    intro n
    refine Fin.addCases (fun j => ?_) (fun i => ?_) n
    · simp only [Ψ, Fin.append_left]
      exact isMultiaffine_sub_const (hβ j) _
    · simp only [Ψ, Fin.append_right]
      exact isMultiaffine_sub_const (isMultiaffine_apply hγ i) _
  have hne : ∃ v, ∀ n, Ψ n v = 0 := by
    refine ⟨x0, fun n => ?_⟩
    refine Fin.addCases (fun j => ?_) (fun i => ?_) n <;> simp [Ψ]
  have hΨD : ∀ x, (∀ n, Ψ n x = 0) → A x = 0 := by
    intro x hx
    refine hD x (fun j => ?_) (fun i => ?_)
    · have := hx (Fin.castAdd t j)
      simpa [Ψ, sub_eq_zero] using this
    · have := hx (Fin.natAdd s i)
      simpa [Ψ, sub_eq_zero] using this
  obtain ⟨R, δ, hR, hδ, hδA⟩ := varietyInZeroSet A (fun i x a b _ _ _ => (hA i x a b).symm) Ψ hΨ hne hΨD
  exact ⟨R, δ, by simpa [Fintype.card_fin] using hR, hδ, hδA⟩

end Core

section Arith

variable {p : ℕ} [Fact p.Prime]

lemma two_le_p : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

/-- `logb p a ≤ n + e L` when `a ≤ p^n (p/c)^e`. -/
lemma logb_le_of_le_pow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (n e : ℕ)
    (h : a ≤ (p : ℝ) ^ n * ((p : ℝ) / c) ^ e) :
    Real.logb p a ≤ n + e * Real.logb p ((p : ℝ) / c) := by
  have hp : (2 : ℝ) ≤ p := two_le_p
  have hp0 : (0 : ℝ) < p := by linarith
  have hpc : (0 : ℝ) < (p : ℝ) / c := div_pos hp0 hc
  have h1 := Real.logb_le_logb_of_le (b := (p : ℝ)) (by linarith) ha h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by linarith)] at h1
  simpa using h1

lemma pow_div_le {c : ℝ} (hc : 0 < c) (n e : ℕ) (a : ℝ) (ha : a ≤ (p : ℝ) ^ n) :
    a / c ^ e ≤ (p : ℝ) ^ n * ((p : ℝ) / c) ^ e := by
  have hp : (2 : ℝ) ≤ p := two_le_p
  have hce : 0 < c ^ e := pow_pos hc e
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ e := one_le_pow₀ (by linarith)
  rw [div_pow, div_le_iff₀ hce]
  have h2 : (p : ℝ) ^ n * ((p : ℝ) ^ e / c ^ e) * c ^ e = (p : ℝ) ^ n * (p : ℝ) ^ e := by
    field_simp
  rw [h2]
  have : a ≤ (p : ℝ) ^ n * (p : ℝ) ^ e := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ p) n]
  exact this

/-- the number of auxiliary forms of the external cover -/
lemma weak_r0_bound {c : ℝ} (hc : 0 < c) (K : ℕ) :
    Real.logb p ((2 : ℝ) ^ (K + 3) / c ^ (2 ^ K)) ≤ (K + 3 : ℕ) + (2 ^ K : ℕ) * Real.logb p ((p : ℝ) / c) := by
  have hp : (2 : ℝ) ≤ p := two_le_p
  refine logb_le_of_le_pow hc (by positivity) (K + 3) (2 ^ K) ?_
  refine pow_div_le hc _ _ _ ?_
  exact pow_le_pow_left₀ (by norm_num) hp _

lemma weak_L_bound {c : ℝ} (hc : 0 < c) (K : ℕ) :
    Real.logb p ((p : ℝ) / (c ^ (2 ^ K) / 8)) ≤ (4 : ℕ) + (2 ^ K : ℕ) * Real.logb p ((p : ℝ) / c) := by
  have hp : (2 : ℝ) ≤ p := two_le_p
  have hp0 : (0 : ℝ) < p := by linarith
  have hce : 0 < c ^ (2 ^ K) := pow_pos hc _
  refine logb_le_of_le_pow hc (by positivity) 4 (2 ^ K) ?_
  have h8 : (p : ℝ) / (c ^ (2 ^ K) / 8) = (8 * (p : ℝ)) / c ^ (2 ^ K) := by field_simp
  rw [h8]
  refine pow_div_le hc 4 (2 ^ K) _ ?_
  have h3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 3
    norm_num at this; linarith
  calc 8 * (p : ℝ) ≤ (p : ℝ) ^ 3 * p := by nlinarith
    _ = (p : ℝ) ^ 4 := by ring

/-- the excess of the external cover, in numbers -/
lemma weak_excess_numeric {c : ℝ} (hc : 0 < c) (K : ℕ) :
    (2 : ℝ) ^ K * ((p : ℝ) ^ ⌈Real.logb p ((2 : ℝ) ^ (K + 3) / c ^ (2 ^ K))⌉₊)⁻¹ ≤ c ^ (2 ^ K) / 8 := by
  have hp : (2 : ℝ) ≤ p := two_le_p
  have hce : 0 < c ^ (2 ^ K) := pow_pos hc _
  set r0 := ⌈Real.logb p ((2 : ℝ) ^ (K + 3) / c ^ (2 ^ K))⌉₊ with hr0
  have h2 : (2 : ℝ) ^ (K + 3) / c ^ (2 ^ K) ≤ (p : ℝ) ^ r0 := by
    have hℓ : (0 : ℝ) < (2 : ℝ) ^ (K + 3) / c ^ (2 ^ K) := by positivity
    have h3 : (p : ℝ) ^ Real.logb p ((2 : ℝ) ^ (K + 3) / c ^ (2 ^ K)) =
        (2 : ℝ) ^ (K + 3) / c ^ (2 ^ K) := Real.rpow_logb (by linarith) (by linarith) hℓ
    have h4 : (p : ℝ) ^ Real.logb p ((2 : ℝ) ^ (K + 3) / c ^ (2 ^ K)) ≤ (p : ℝ) ^ (r0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h4
    linarith
  have h5 : ((p : ℝ) ^ r0)⁻¹ ≤ c ^ (2 ^ K) / (2 : ℝ) ^ (K + 3) := by
    have := inv_anti₀ (by positivity) h2
    simpa [inv_div] using this
  calc (2 : ℝ) ^ K * ((p : ℝ) ^ r0)⁻¹ ≤ (2 : ℝ) ^ K * (c ^ (2 ^ K) / (2 : ℝ) ^ (K + 3)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = c ^ (2 ^ K) / 8 := by rw [pow_add (2 : ℝ) K 3]; field_simp; norm_num

lemma sq_rpow {L : ℝ} (hL : 0 ≤ L) (D : ℝ) : (L ^ 2) ^ D = L ^ (2 * D) := by
  rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL]
  norm_num

lemma weak_final_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (K : ℕ) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (r0 s t R : ℕ)
    (hr0 : (r0 : ℝ) < Real.logb p ((2 : ℝ) ^ (K + 3) / c ^ (2 ^ K)) + 1)
    (hs : (s : ℝ) ≤ C * ((r0 : ℝ) * Real.logb p ((p : ℝ) / (c ^ (2 ^ K) / 8))) ^ D)
    (ht : (t : ℝ) ≤ C * ((r0 : ℝ) * Real.logb p ((p : ℝ) / (c ^ (2 ^ K) / 8))) ^ D)
    (hR : R ≤ 2 ^ (2 * K) * (s + t)) :
    (R : ℝ) ≤ (2 ^ (2 * K + 1) * C * ((((K : ℝ) + 4 + 2 ^ K) * (4 + 2 ^ K)) ^ D)) *
      Real.logb p ((p : ℝ) / c) ^ (2 * D) := by
  have hp : (2 : ℝ) ≤ p := two_le_p
  have hL1 : 1 ≤ Real.logb p ((p : ℝ) / c) := logb_div_nonneg hc hc1
  set L := Real.logb p ((p : ℝ) / c) with hL
  set L' := Real.logb p ((p : ℝ) / (c ^ (2 ^ K) / 8)) with hL'
  have hη1 : c ^ (2 ^ K) / 8 ≤ 1 := by
    have : c ^ (2 ^ K) ≤ 1 := pow_le_one₀ hc.le hc1
    linarith
  have hηpos : 0 < c ^ (2 ^ K) / 8 := by positivity
  have hL'0 : 0 ≤ L' := by
    have := logb_div_nonneg (p := p) hηpos hη1
    linarith
  have hr0b : (r0 : ℝ) ≤ ((K : ℝ) + 4 + 2 ^ K) * L := by
    have h1 := weak_r0_bound (p := p) hc K
    push_cast at h1
    have h2 : (K : ℝ) + 4 + 2 ^ K ≥ 0 := by positivity
    nlinarith
  have hL'b : L' ≤ (4 + 2 ^ K) * L := by
    have h1 := weak_L_bound (p := p) hc K
    push_cast at h1
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
  have hr00 : (0 : ℝ) ≤ r0 := Nat.cast_nonneg _
  have hprod : (r0 : ℝ) * L' ≤ (((K : ℝ) + 4 + 2 ^ K) * (4 + 2 ^ K)) * L ^ 2 := by
    calc (r0 : ℝ) * L' ≤ (((K : ℝ) + 4 + 2 ^ K) * L) * ((4 + 2 ^ K) * L) :=
          mul_le_mul hr0b hL'b hL'0 (by positivity)
      _ = _ := by ring
  have hpow : ((r0 : ℝ) * L') ^ D ≤ ((((K : ℝ) + 4 + 2 ^ K) * (4 + 2 ^ K)) ^ D) * L ^ (2 * D) := by
    calc ((r0 : ℝ) * L') ^ D ≤ ((((K : ℝ) + 4 + 2 ^ K) * (4 + 2 ^ K)) * L ^ 2) ^ D :=
          Real.rpow_le_rpow (by positivity) hprod hD.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), sq_rpow (by linarith) D]
  have hsum : (s : ℝ) + t ≤ 2 * (C * ((((K : ℝ) + 4 + 2 ^ K) * (4 + 2 ^ K)) ^ D * L ^ (2 * D))) := by
    have := mul_le_mul_of_nonneg_left hpow hC.le
    linarith
  have hR' : (R : ℝ) ≤ 2 ^ (2 * K) * ((s : ℝ) + t) := by exact_mod_cast hR
  have h22 : (0 : ℝ) ≤ 2 ^ (2 * K) := by positivity
  calc (R : ℝ) ≤ 2 ^ (2 * K) * ((s : ℝ) + t) := hR'
    _ ≤ 2 ^ (2 * K) * (2 * (C * ((((K : ℝ) + 4 + 2 ^ K) * (4 + 2 ^ K)) ^ D * L ^ (2 * D)))) :=
        mul_le_mul_of_nonneg_left hsum h22
    _ = _ := by ring

end Arith

section Main

lemma isMultiaffine_of_additive {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    {H : Type*} [AddCommGroup H] {f : (∀ i, G i) → H}
    (h : ∀ i (x : ∀ i, G i) (a b : G i), f (Function.update x i (a + b)) =
      f (Function.update x i a) + f (Function.update x i b)) : IsMultiaffine f := by
  intro d x a b c
  have h1 := h d x (a + b - c) c
  have h2 := h d x a b
  rw [sub_add_cancel] at h1
  rw [eq_sub_iff_add_eq, ← h1, h2]

/-- `convPrefix` of an indicator is the arrangement-count convolution `convSeq`. -/
lemma convPrefix_eq_convSeq {k : ℕ} {G : Fin k → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (S : Set (∀ m, G m)) (f : (∀ m, G m) → ℂ) (hf : ∀ y, f y = if y ∈ S then 1 else 0) :
    ∀ (m : ℕ) (h : m ≤ k) (x : ∀ m, G m), convPrefix f m h x = convSeq S m h x
  | 0, h, x => by simp only [convPrefix, convSeq, hf]
  | m + 1, h, x => by
    simp only [convPrefix, convSeq]
    rw [show convPrefix f m (Nat.le_of_succ_le h) = convSeq S m (Nat.le_of_succ_le h) from
      funext (convPrefix_eq_convSeq S f hf m (Nat.le_of_succ_le h))]

section Convert

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1 + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma isFormOn_map_castSucc {I : Finset (Fin (k + 1))} {f : (∀ i : Fin (k + 1), G i.castSucc) → ZMod p}
    (hf : IsFormOn p I f) :
    IsFormOn p (I.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩) (fun x : (∀ i, G i) => f (Fin.init x)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
  · exact h i.castSucc (Finset.mem_map.2 ⟨i, hi, rfl⟩)
  · obtain ⟨i0, hi0, rfl⟩ := Finset.mem_map.1 hi
    simp only [Function.Embedding.coeFn_mk, Fin.init_update_castSucc]
    exact hf.2 i0 hi0 (Fin.init x) a b

/-- **conversion of the `MixedLinearMap` output of `LukaRank.lemma-variety-in-zero-set`** into the shape of `Weak`:
supports are non-empty subsets of `univ.erase (Fin.last _)` and the forms are `IsFormOn`. -/
lemma weak_of_mixed (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α) {R : ℕ}
    (δ : MixedLinearMap p (fun i : Fin (k + 1) => G i.castSucc) R) (hδ : δ.IsHomogeneous)
    (hz : δ.zeroSet ⊆ {x' | lastForm α hα x' = 0}) :
    ∃ (I : Fin R → Finset (Fin (k + 1 + 1))) (β : Fin R → (∀ i, G i) → ZMod p),
      (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last (k + 1)) ∧ IsFormOn p (I j) (β j)) ∧
      ∀ x, (∀ j, β j x = 0) → α x = 0 := by
  refine ⟨fun j => (δ.supp j).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩,
    fun j x => δ.comp j (Fin.init x), fun j => ⟨(hδ j).map, ?_, isFormOn_map_castSucc (δ.isFormOn j)⟩, ?_⟩
  · intro i hi
    obtain ⟨i0, _, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last i0, Finset.mem_univ _⟩
  · intro x hx
    have h1 : lastForm α hα (Fin.init x) = 0 := hz (fun j => hx j)
    have h2 := congrArg (fun f => f (x (Fin.last (k + 1)))) h1
    simpa [lastForm_apply, Fin.snoc_init_self] using h2

/-- the common zero set of a family of functions -/
def zeroSetOf {Ω : Type*} {r p : ℕ} (φ : Ω → Fin r → ZMod p) : Set Ω := {y | ∀ j, φ y j = 0}

lemma lastForm_multiaffine (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α) :
    IsMultiaffine (lastForm α hα) :=
  isMultiaffine_of_additive fun i x a b => lastForm_add α hα i x a b

/-- **External cover** ([LukaRank] L652-L654): `BohrApprox` applied to `A`: a multilinear
`φ : G_{[k]} → F^{r0}` whose zero set `Z` contains `{A = 0}` (so has density at least `c`) and exceeds it by at most
`2^{-k-3} c^{2^k}` of the space. -/
lemma weak_cover (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α) {c : ℝ} (hc : 0 < c)
    (hcb : c ≤ (bias p α).re) :
    ∃ φ : (∀ i : Fin (k + 1), G i.castSucc) →
        Fin ⌈Real.logb p ((2 : ℝ) ^ (k + 1 + 3) / c ^ (2 ^ (k + 1)))⌉₊ → ZMod p,
      (∀ j, IsFormOn p Finset.univ (fun x : (∀ i : Fin (k + 1), G i.castSucc) => φ x j)) ∧
      c ≤ ((Finset.univ.filter fun y : (∀ i : Fin (k + 1), G i.castSucc) => y ∈ zeroSetOf φ).card : ℝ) /
        Fintype.card (∀ i : Fin (k + 1), G i.castSucc) ∧
      (2 : ℝ) ^ (k + 1) * ((Finset.univ.filter fun y : (∀ i : Fin (k + 1), G i.castSucc) =>
        y ∈ zeroSetOf φ ∧ lastForm α hα y ≠ 0).card : ℝ) ≤
        (c ^ (2 ^ (k + 1)) / 8) * Fintype.card (∀ i : Fin (k + 1), G i.castSucc) := by
  have hAma := lastForm_multiaffine α hα
  have hAadd : ∀ (i : Fin (k + 1)) (x : ∀ i : Fin (k + 1), G i.castSucc) (a b : G i.castSucc),
      lastForm α hα (Function.update x i (a + b)) =
        lastForm α hα (Function.update x i a) + lastForm α hα (Function.update x i b) :=
    fun i x a b => lastForm_add α hα i x a b
  obtain ⟨φ, hφma, hsub, hexc, hlin⟩ := bohrApprox (p := p) (G := fun i : Fin (k + 1) => G i.castSucc)
    (lastForm α hα) hAma ⌈Real.logb p ((2 : ℝ) ^ (k + 1 + 3) / c ^ (2 ^ (k + 1)))⌉₊
  have hφlin := hlin Set.univ (fun i _ x a b _ _ _ => (hAadd i x a b).symm)
  have hN : (0 : ℝ) < Fintype.card (∀ i : Fin (k + 1), G i.castSucc) := by exact_mod_cast Fintype.card_pos
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun x y hxy => ?_, fun i _ x a b => ?_⟩
    · have : x = y := funext fun i => hxy i (Finset.mem_univ i)
      rw [this]
    · have := congrFun (hφlin i trivial x a b trivial trivial trivial) j
      simpa using this.symm
  · have hbias_re : (bias p α).re =
        ((Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) => lastForm α hα x' = 0).card : ℝ) /
          Fintype.card (∀ i : Fin (k + 1), G i.castSucc) := by
      rw [bias_eq_density α hα]
      have : (((Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) => lastForm α hα x' = 0).card : ℂ) /
          (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℂ)) =
          ((((Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) => lastForm α hα x' = 0).card : ℝ) /
            (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hker_le : (Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) => lastForm α hα x' = 0).card ≤
        (Finset.univ.filter fun y : (∀ i : Fin (k + 1), G i.castSucc) => y ∈ zeroSetOf φ).card := by
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro j
      have := congrFun (hsub (show x ∈ {x | lastForm α hα x = 0} from hx)) j
      simpa using this
    refine hcb.trans ?_
    rw [hbias_re]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hker_le) hN.le
  · have h1 : ((Finset.univ.filter fun y : (∀ i : Fin (k + 1), G i.castSucc) =>
        y ∈ zeroSetOf φ ∧ lastForm α hα y ≠ 0).card : ℝ) ≤
        ((p : ℝ) ^ ⌈Real.logb p ((2 : ℝ) ^ (k + 1 + 3) / c ^ (2 ^ (k + 1)))⌉₊)⁻¹ *
          Fintype.card (∀ i : Fin (k + 1), G i.castSucc) := by
      refine le_trans (le_of_eq ?_) hexc
      congr 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zeroSetOf, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨funext h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun j => by simp [h1], h2⟩
    have h6 := weak_excess_numeric (p := p) hc (k + 1)
    calc (2 : ℝ) ^ (k + 1) * _ ≤ (2 : ℝ) ^ (k + 1) * (((p : ℝ) ^ ⌈Real.logb p ((2 : ℝ) ^ (k + 1 + 3) /
          c ^ (2 ^ (k + 1)))⌉₊)⁻¹ * Fintype.card (∀ i : Fin (k + 1), G i.castSucc)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ) ^ (k + 1) * ((p : ℝ) ^ ⌈Real.logb p ((2 : ℝ) ^ (k + 1 + 3) /
          c ^ (2 ^ (k + 1)))⌉₊)⁻¹) * Fintype.card (∀ i : Fin (k + 1), G i.castSucc) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 hN.le

end Convert

/-- **`Conv ⇒ Weak`** ([LukaRank] L650-L690), with the external cover (`weak_cover`),
the mass claim (`sum_convSeq_ge`), the good layer (`exists_good_point`, inside `weak_core`),
the arrangement containment (`arrangement_containment`) and the lemma on varieties inside `{A = 0}` (`varietyInZeroSet`):
`Conv(k+1, k+1) ⇒ Weak(k+2)` in Lean indices. -/
theorem weakInv_of_conv (k : ℕ) (h : ConvInv k (Fin.last k)) : WeakInv (k + 1) := by
  obtain ⟨C, D, hC, hD, hconv⟩ := h
  refine ⟨2 ^ (2 * (k + 1) + 1) * C * ((((k + 1 : ℕ) : ℝ) + 4 + 2 ^ (k + 1)) * (4 + 2 ^ (k + 1))) ^ D, 2 * D,
    by positivity, by positivity, ?_⟩
  intro p _ G _ _ _ α hα c hc hcb
  have hc1 : c ≤ 1 := hcb.trans (bias_re_le_one α)
  obtain ⟨φ, hφform, hcZ, hE⟩ := weak_cover α hα hc hcb
  have hη : 0 < c ^ (2 ^ (k + 1)) / 8 := by positivity
  obtain ⟨s, t, hs, ht, β, γ, m, cc, μ, Λ, hβ, hγ, -, hcs, hΛ, happ⟩ :=
    hconv p (fun i : Fin (k + 1) => G i.castSucc) _ hη _ (fun j x => φ x j) hφform
  have happ' : ∀ x, γ x ∉ Λ → ‖convSeq (zeroSetOf φ) (k + 1) le_rfl x -
      ∑ i, cc i * ep p (∑ j, μ i j * β j x)‖ ≤ c ^ (2 ^ (k + 1)) / 8 := by
    intro x hx
    have := happ x hx
    rwa [convPrefix_eq_convSeq (zeroSetOf φ) _
      (fun y => by by_cases h : ∀ j, φ y j = 0 <;> simp [zeroSetOf, h]) _ _ x] at this
  have hmass : 8 * (c ^ (2 ^ (k + 1)) / 8) * Fintype.card (∀ i : Fin (k + 1), G i.castSucc) ≤
      ∑ x, (convSeq (zeroSetOf φ) (k + 1) le_rfl x).re := by
    have := sum_convSeq_ge (zeroSetOf φ) hc.le hcZ
    linarith
  obtain ⟨R, δ, hR, hδ, hδA⟩ := weak_core (G := fun i : Fin (k + 1) => G i.castSucc) (lastForm α hα)
    (fun i x a b => lastForm_add α hα i x a b) (zeroSetOf φ) _ hη hE hmass β γ cc μ Λ hβ hγ hΛ happ'
  obtain ⟨I, βo, hIβ, hconcl⟩ := weak_of_mixed α hα δ hδ hδA
  refine ⟨R, ?_, I, βo, hIβ, hconcl⟩
  have hr0b : ((⌈Real.logb p ((2 : ℝ) ^ (k + 1 + 3) / c ^ (2 ^ (k + 1)))⌉₊ : ℕ) : ℝ) <
      Real.logb p ((2 : ℝ) ^ (k + 1 + 3) / c ^ (2 ^ (k + 1))) + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by
      rw [le_div_iff₀ (pow_pos hc _)]
      have h1 : c ^ (2 ^ (k + 1)) ≤ 1 := pow_le_one₀ hc.le hc1
      have h2 : (1 : ℝ) ≤ 2 ^ (k + 1 + 3) := one_le_pow₀ (by norm_num)
      linarith))
  exact weak_final_bound hc hc1 (k + 1) hC hD _ s t R hr0b hs ht hR

end Main

end RestrictedAPInverse.Rank
