module

public import RestrictedAPInverse.Mil26E.SimExtFinalHelp

/-!
# [Mil26] §4: `sim-ext-final-ver`

Statement `sim-ext-final-ver` (arXiv:2609.33733v2/multihom2.tex L938-L968): `sim_ext_final_ver`, for `I^c ≠ ∅`.

Approach: `simext_iter` (iteration of `simext_singlestep` over the components of `α`) is applied twice, once as printed
(`φ` extended using `ψ`) and once with the roles exchanged (`ψ` extended using `φ`); the printed proof instead applies the
single step a second time to `φ^ext` and `ψ`, which yields `φ^ext = ψ^ext` on `V ∩ U` at once. Here the equality on `V ∩ U`
is obtained from `vanishingmmmaps` (the difference is multilinear on `V ∩ U` and vanishes on `{α = 0}` and on `{β = 0}`;
the global quasirandomness of `(α, β)` comes from the pair hypothesis, `global_qr_tuple`). Uniqueness of each extension is
the uniqueness part of `simext_iter`, the last clause ("Moreover") follows from it and `φ^ext = ψ^ext` on `V ∩ U`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section FinalMain

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical

/-- Quasirandomness of the tuple `(α, β)` with respect to `B` gives `QGood` for `α, β` and for `β, α` on the span of
`B`. -/
lemma qgood_of_qmap {r₁ r₂ s : ℕ} {α : Fin r₁ → (∀ i, G i) → ZMod p} {β : Fin r₂ → (∀ i, G i) → ZMod p}
    {B : MixedLinearMap p G s} {η : ℝ}
    (hQ : IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) B) :
    QGood p η α β (Submodule.span (ZMod p) (Set.range B.comp)) ∧
      QGood p η β α (Submodule.span (ZMod p) (Set.range B.comp)) := by
  constructor
  · intro μ₁ hμ₁ μ₂ f hf
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hf
    have hne : (Fin.append μ₁ μ₂ : Fin (r₁ + r₂) → ZMod p) ≠ 0 := by
      intro h
      apply hμ₁
      funext i
      have := congrFun h (Fin.castAdd r₂ i)
      simpa using this
    have h1 := hQ _ hne c
    have h2 : ∀ x, (∑ l, (Fin.append μ₁ μ₂ : Fin (r₁ + r₂) → ZMod p) l *
        (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l x) + ∑ j, c j * B.comp j x =
        (∑ l, μ₁ l * α l x) + (∑ l, μ₂ l * β l x) + f x := by
      intro x
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have : f x = ∑ j, c j * B.comp j x := by
        rw [← hc]; simp [Finset.sum_apply]
      rw [this]; try ring
    simp only [h2] at h1
    exact h1
  · intro μ₁ hμ₁ μ₂ f hf
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hf
    have hne : (Fin.append μ₂ μ₁ : Fin (r₁ + r₂) → ZMod p) ≠ 0 := by
      intro h
      apply hμ₁
      funext i
      have := congrFun h (Fin.natAdd r₁ i)
      simpa using this
    have h1 := hQ _ hne c
    have h2 : ∀ x, (∑ l, (Fin.append μ₂ μ₁ : Fin (r₁ + r₂) → ZMod p) l *
        (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l x) + ∑ j, c j * B.comp j x =
        (∑ l, μ₁ l * β l x) + (∑ l, μ₂ l * α l x) + f x := by
      intro x
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have : f x = ∑ j, c j * B.comp j x := by
        rw [← hc]; simp [Finset.sum_apply]
      rw [this]; try ring
    simp only [h2] at h1
    exact h1

/-- The slices of `V` and `U` lie in the span of the components of `pairMap (V ∩ U)`. -/
lemma compsIn_span_pair {r : ℕ} (VV UU : MixedLinearMap p G r) (d : ι) (a b : G d) :
    CompsIn (Submodule.span (ZMod p) (Set.range (pairMap (VV.append UU) d a b).comp))
      (VV.slice {d} (Function.update 0 d a)) ∧
    CompsIn (Submodule.span (ZMod p) (Set.range (pairMap (VV.append UU) d a b).comp))
      (VV.slice {d} (Function.update 0 d b)) ∧
    CompsIn (Submodule.span (ZMod p) (Set.range (pairMap (VV.append UU) d a b).comp))
      (UU.slice {d} (Function.update 0 d a)) ∧
    CompsIn (Submodule.span (ZMod p) (Set.range (pairMap (VV.append UU) d a b).comp))
      (UU.slice {d} (Function.update 0 d b)) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · refine Submodule.subset_span ⟨Fin.castAdd (r + r) (Fin.castAdd r j), ?_⟩
    funext y
    simp only [pairMap, MixedLinearMap.append, MixedLinearMap.slice, Fin.append_left, Fin.append_right]
  · refine Submodule.subset_span ⟨Fin.natAdd (r + r) (Fin.castAdd r j), ?_⟩
    funext y
    simp only [pairMap, MixedLinearMap.append, MixedLinearMap.slice, Fin.append_left, Fin.append_right]
  · refine Submodule.subset_span ⟨Fin.castAdd (r + r) (Fin.natAdd r j), ?_⟩
    funext y
    simp only [pairMap, MixedLinearMap.append, MixedLinearMap.slice, Fin.append_left, Fin.append_right]
  · refine Submodule.subset_span ⟨Fin.natAdd (r + r) (Fin.natAdd r j), ?_⟩
    funext y
    simp only [pairMap, MixedLinearMap.append, MixedLinearMap.slice, Fin.append_left, Fin.append_right]

/-- Difference of two maps multilinear on `S` is multilinear on `S`. -/
lemma isMultilinearOn_sub_final {S : Set (∀ i, G i)} {H : Type*} [AddCommGroup H] {f g : (∀ i, G i) → H}
    (hf : IsMultilinearOn S f) (hg : IsMultilinearOn S g) : IsMultilinearOn S (fun x => f x - g x) := by
  intro i x a b h1 h2 h3
  have := hf i x a b h1 h2 h3
  have := hg i x a b h1 h2 h3
  simp only
  rw [sub_add_sub_comm]
  congr 1 <;> assumption

open Classical in
/-- **`sim-ext-final-ver`** ([Mil26] L938-L968), Simultaneous extension, for `I^c ≠ ∅` (for `I = [k]` the printed
statement is false, the pair hypothesis being vacuous; that case is `simext_final_univ`).

Deviations from the printed statement: (1) `I^c ≠ ∅` is assumed (`hIc`); (2) `η ≤ p^{-C(r+r₁+r₂+1)}` (printed
`p^{-C(r+r₁+r₂)}`); (3) the constant `C` depends on `k` only and precedes `p`; (4) `V = {VV = 0}`, `U = {UU = 0}` are homogeneous
mixed-linear maps with `r` components each, `U^{(I^c)}` is `UU.subZeroSet Iᶜ`; (5) uniqueness is stated for the pair together with
the "Moreover" clause (last conjunct of the uniqueness clause). -/
theorem sim_ext_final_ver (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)), Iᶜ.Nonempty → ∀ (r r₁ r₂ : ℕ) (VV UU : MixedLinearMap p G r), VV.IsHomogeneous →
      UU.IsHomogeneous → ∀ (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l))
      (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l)) (η : ℝ), 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
      (∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p)
          (pairMap (VV.append UU) d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (UU.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → x ∈ UU.zeroSet → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ φe ψe : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ) φe ∧
        IsMultilinearOn (UU.zeroSet ∩ VV.subZeroSet Iᶜ) ψe ∧
        (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, (∀ l, α l x = 0) → φe x = φ x) ∧
        (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → φe x = ψ x) ∧
        (∀ x ∈ UU.zeroSet ∩ VV.subZeroSet Iᶜ, (∀ l, β l x = 0) → ψe x = ψ x) ∧
        (∀ x ∈ UU.zeroSet ∩ VV.zeroSet, (∀ l, α l x = 0) → ψe x = φ x) ∧
        (∀ φ' ψ' : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ) φ' →
          IsMultilinearOn (UU.zeroSet ∩ VV.subZeroSet Iᶜ) ψ' →
          (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, (∀ l, α l x = 0) → φ' x = φ x) →
          (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → φ' x = ψ x) →
          (∀ x ∈ UU.zeroSet ∩ VV.subZeroSet Iᶜ, (∀ l, β l x = 0) → ψ' x = ψ x) →
          (∀ x ∈ UU.zeroSet ∩ VV.zeroSet, (∀ l, α l x = 0) → ψ' x = φ x) →
          (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, φ' x = φe x) ∧ (∀ x ∈ UU.zeroSet ∩ VV.subZeroSet Iᶜ, ψ' x = ψe x) ∧
          ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, φ' x = ψ' x) ∧
        ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, φe x = ψe x := by
  obtain ⟨C₁, hiter⟩ := simext_iter k hk
  obtain ⟨C₂, hvan⟩ := vanishingmmmaps (Fin k)
  refine ⟨C₁ + 2 * C₂ + 1, ?_⟩
  intro p _ G _ _ _ H _ _ I hIc r r₁ r₂ VV UU hVV hUU α hα β hβ η hη0 hηC hbad φ ψ hφ hψ hagree
  obtain ⟨d₀, hd₀⟩ := hIc
  have hd₀' : d₀ ∉ I := by simpa using hd₀
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hpp : (0 : ℝ) < p := by linarith
  have hRpos : 1 ≤ r + r₁ + r₂ + 1 := by omega
  have hηhalf : η ≤ 1 / 2 := by
    refine hηC.trans ?_
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hp1 (by nlinarith [Nat.zero_le (C₁ * (r + r₁ + r₂ + 1)), Nat.zero_le (C₂ * (r + r₁ + r₂ + 1))])
  have hη1 : η < 1 := by linarith
  have hnon : (r₁ ≠ 0 ∨ r₂ ≠ 0) → I.Nonempty := by
    intro h
    refine nonempty_of_tuple (isFormOn_append hα hβ) ?_ (VV.append UU) hη1 (hbad d₀ hd₀')
    omega
  have hIα : I.Nonempty ∨ r₁ = 0 := by
    by_cases h : r₁ = 0
    · exact Or.inr h
    · exact Or.inl (hnon (Or.inl h))
  have hIβ : I.Nonempty ∨ r₂ = 0 := by
    by_cases h : r₂ = 0
    · exact Or.inr h
    · exact Or.inl (hnon (Or.inr h))
  set T : ∀ d : Fin k, G d → G d → Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    fun d a b => Submodule.span (ZMod p) (Set.range (pairMap (VV.append UU) d a b).comp) with hT
  have hTc : ∀ d, d ∉ I → ∀ a b, CompsIn (T d a b) (VV.slice {d} (Function.update 0 d a)) ∧
        CompsIn (T d a b) (VV.slice {d} (Function.update 0 d b)) ∧
        CompsIn (T d a b) (UU.slice {d} (Function.update 0 d a)) ∧
        CompsIn (T d a b) (UU.slice {d} (Function.update 0 d b)) :=
    fun d _ a b => compsIn_span_pair VV UU d a b
  have hη₁ : η ≤ ((p : ℝ) ^ (C₁ * (r + r₁ + r₂ + 1)))⁻¹ := by
    refine hηC.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 ?_))
    exact Nat.mul_le_mul_right _ (by omega)
  have hbad1 : ∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
      ¬ QGood p η α β (T d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2 := by
    intro d hd
    refine le_trans ?_ (hbad d hd)
    refine Nat.cast_le.2 (Finset.card_le_card ?_)
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact fun hQ => hab (qgood_of_qmap hQ).1
  have hbad2 : ∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
      ¬ QGood p η β α (T d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2 := by
    intro d hd
    refine le_trans ?_ (hbad d hd)
    refine Nat.cast_le.2 (Finset.card_le_card ?_)
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact fun hQ => hab (qgood_of_qmap hQ).2
  have hη₂ : η ≤ ((p : ℝ) ^ (C₁ * (r + r₂ + r₁ + 1)))⁻¹ := by
    have : r + r₂ + r₁ + 1 = r + r₁ + r₂ + 1 := by omega
    rw [this]; exact hη₁
  have hφ1 : IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ ∩ {x | ∀ l, α l x = 0}) φ := by
    refine isMultilinearOn_mono ?_ hφ; exact fun x hx => ⟨hx.1.1, hx.2⟩
  have hψ2 : IsMultilinearOn (UU.zeroSet ∩ VV.subZeroSet Iᶜ ∩ {x | ∀ l, β l x = 0}) ψ := by
    refine isMultilinearOn_mono ?_ hψ; exact fun x hx => ⟨hx.1.1, hx.2⟩
  obtain ⟨Φ, hΦm, hΦ1, hΦ2, hΦu⟩ := hiter p G H I ⟨d₀, hd₀⟩ r r₂ VV UU hVV hUU β hβ T hTc r₁ α hα hIα η hη0
    hη₁ hbad1 φ ψ hφ1 hψ hagree
  obtain ⟨Ψ, hΨm, hΨ1, hΨ2, hΨu⟩ := hiter p G H I ⟨d₀, hd₀⟩ r r₁ UU VV hUU hVV α hα T
    (fun d hd a b => ⟨(hTc d hd a b).2.2.1, (hTc d hd a b).2.2.2, (hTc d hd a b).1, (hTc d hd a b).2.1⟩)
    r₂ β hβ hIβ η hη0 hη₂ hbad2 ψ φ hψ2 hφ
    (fun x hxU hxβ hxV hxα => (hagree x hxV hxα hxU hxβ).symm)
  -- vanishing of the difference on `V ∩ U`
  have hΔm : IsMultilinearOn (VV.zeroSet ∩ UU.zeroSet) (fun x => Φ x - Ψ x) :=
    isMultilinearOn_sub_final
      (by refine isMultilinearOn_mono ?_ hΦm; exact fun x hx => ⟨hx.1, UU.zeroSet_subset_subZeroSet Iᶜ hx.2⟩)
      (by refine isMultilinearOn_mono ?_ hΨm; exact fun x hx => ⟨hx.2, VV.zeroSet_subset_subZeroSet Iᶜ hx.1⟩)
  have hv1 : ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, α l x = 0) → Φ x - Ψ x = 0 := by
    intro x hx hx0
    rw [hΦ1 x ⟨hx.1, UU.zeroSet_subset_subZeroSet Iᶜ hx.2⟩ hx0, hΨ2 x ⟨hx.2, hx.1⟩ hx0, sub_self]
  have hv2 : ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → Φ x - Ψ x = 0 := by
    intro x hx hx0
    rw [hΦ2 x hx hx0, hΨ1 x ⟨hx.2, VV.zeroSet_subset_subZeroSet Iᶜ hx.1⟩ hx0, sub_self]
  have hΦΨ : ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, Φ x = Ψ x := by
    intro x hx
    by_cases hr1 : r₁ = 0
    · have := hv1 x hx (by intro l; exact absurd l.2 (by omega))
      exact sub_eq_zero.1 this
    by_cases hr2 : r₂ = 0
    · have := hv2 x hx (by intro l; exact absurd l.2 (by omega))
      exact sub_eq_zero.1 this
    have hIne : I.Nonempty := hnon (Or.inl hr1)
    have hglob := global_qr_tuple (isFormOn_append hα hβ) (VV.append UU) hd₀' hη0 hη1 (hbad d₀ hd₀')
    have h2η : 2 * η ≤ ((p : ℝ) ^ (C₂ * (r₁ + r₂ + (r + r))))⁻¹ := by
      have h1 : 2 * η ≤ p * η := by nlinarith
      have h2 : (p : ℝ) * ((p : ℝ) ^ ((C₁ + 2 * C₂ + 1) * (r + r₁ + r₂ + 1)))⁻¹ ≤
          ((p : ℝ) ^ (C₂ * (r₁ + r₂ + (r + r))))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        rw [← pow_succ']
        refine pow_le_pow_right₀ hp1 ?_
        nlinarith [Nat.zero_le (C₁ * (r + r₁ + r₂ + 1)), Nat.zero_le (C₂ * r), Nat.zero_le (C₂ * r₁), Nat.zero_le (C₂ * r₂), Nat.zero_le C₂]
      calc 2 * η ≤ p * η := h1
        _ ≤ (p : ℝ) * ((p : ℝ) ^ ((C₁ + 2 * C₂ + 1) * (r + r₁ + r₂ + 1)))⁻¹ :=
            mul_le_mul_of_nonneg_left hηC (by positivity)
        _ ≤ _ := h2
    have := hvan p G H I hIne r₁ r₂ (r + r) α β hα hβ (VV.append UU) (isHomogeneous_append hVV hUU) (2 * η) h2η
      hglob (fun x => Φ x - Ψ x) (by rw [MixedLinearMap.zeroSet_append]; exact hΔm)
      (fun x hx h => hv1 x (by simpa using hx) h) (fun x hx h => hv2 x (by simpa using hx) h) x
      (by simpa using hx)
    exact sub_eq_zero.1 this
  refine ⟨Φ, Ψ, hΦm, hΨm, hΦ1, hΦ2, hΨ1, hΨ2, ?_, hΦΨ⟩
  intro φ' ψ' hφ'm hψ'm h1 h2 h3 h4
  have e1 := hΦu φ' hφ'm h1 h2
  have e2 := hΨu ψ' hψ'm h3 h4
  refine ⟨fun x hx => e1 x hx, fun x hx => e2 x hx, fun x hx => ?_⟩
  rw [e1 x ⟨hx.1, UU.zeroSet_subset_subZeroSet Iᶜ hx.2⟩, e2 x ⟨hx.2, VV.zeroSet_subset_subZeroSet Iᶜ hx.1⟩]
  exact hΦΨ x hx

end FinalMain

end RestrictedAPInverse.Mil26E
