module

public import RestrictedAPInverse.Mil26E.SimExtFinal

/-!
# [Mil26] §4: `simextcorsinglevar`

Statement `simextcorsinglevar` (arXiv:2609.33733v2/multihom2.tex L969-L981): `simext_cor_singlevar`, for `I^c ≠ ∅`.
Here `U = V`, so the extension domain `V ∩ V^{(I^c)}` of `simext_iter` is `V`; one application of the iteration
(`φ` extended using `ψ`) gives `θ^ext`, and its uniqueness gives the uniqueness clause (no vanishing theorem is needed).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section FinalCor

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **`simextcorsinglevar`** ([Mil26] L969-L981), for `I^c ≠ ∅` (for `I = [k]` the printed statement is
false, the pair hypothesis being vacuous). Deviations: `I^c ≠ ∅`; `η ≤ p^{-C(r+r₁+r₂+1)}`; `C` depends on `k` only and
precedes `p`; `V = {VV = 0}` homogeneous with `r` components. -/
theorem simext_cor_singlevar (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)), Iᶜ.Nonempty → ∀ (r r₁ r₂ : ℕ) (VV : MixedLinearMap p G r), VV.IsHomogeneous →
      ∀ (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l))
      (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l)) (η : ℝ), 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
      (∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p)
          (pairMap VV d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ θ : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ ∧
        (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ x = φ x) ∧
        (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ x = ψ x) ∧
        ∀ θ' : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ' →
          (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ' x = φ x) →
          (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ' x = ψ x) → ∀ x ∈ VV.zeroSet, θ' x = θ x := by
  obtain ⟨C₁, hiter⟩ := simext_iter k hk
  refine ⟨C₁ + 1, ?_⟩
  intro p _ G _ _ _ H _ _ I hIc r r₁ r₂ VV hVV α hα β hβ η hη0 hηC hbad φ ψ hφ hψ hagree
  obtain ⟨d₀, hd₀⟩ := hIc
  have hd₀' : d₀ ∉ I := by simpa using hd₀
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hηhalf : η ≤ 1 / 2 := by
    refine hηC.trans ?_
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hp1 (by nlinarith [Nat.zero_le (C₁ * (r + r₁ + r₂ + 1))])
  have hη1 : η < 1 := by linarith
  have hnon : (r₁ ≠ 0) → I.Nonempty := by
    intro h
    refine nonempty_of_tuple (isFormOn_append hα hβ) ?_ VV hη1 (hbad d₀ hd₀')
    omega
  have hIα : I.Nonempty ∨ r₁ = 0 := by
    by_cases h : r₁ = 0
    · exact Or.inr h
    · exact Or.inl (hnon h)
  set T : ∀ d : Fin k, G d → G d → Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    fun d a b => Submodule.span (ZMod p) (Set.range (pairMap VV d a b).comp) with hT
  have hTc : ∀ d, d ∉ I → ∀ a b, CompsIn (T d a b) (VV.slice {d} (Function.update 0 d a)) ∧
        CompsIn (T d a b) (VV.slice {d} (Function.update 0 d b)) ∧
        CompsIn (T d a b) (VV.slice {d} (Function.update 0 d a)) ∧
        CompsIn (T d a b) (VV.slice {d} (Function.update 0 d b)) := by
    intro d _ a b
    have ha : CompsIn (T d a b) (VV.slice {d} (Function.update 0 d a)) := fun j =>
      Submodule.subset_span ⟨Fin.castAdd _ j, by
        funext y; simp only [pairMap, MixedLinearMap.append, Fin.append_left]⟩
    have hb : CompsIn (T d a b) (VV.slice {d} (Function.update 0 d b)) := fun j =>
      Submodule.subset_span ⟨Fin.natAdd _ j, by
        funext y; simp only [pairMap, MixedLinearMap.append, Fin.append_right]⟩
    exact ⟨ha, hb, ha, hb⟩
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
  have hVV' : VV.zeroSet ∩ VV.subZeroSet Iᶜ = VV.zeroSet :=
    Set.inter_eq_left.2 (VV.zeroSet_subset_subZeroSet Iᶜ)
  have hφ1 : IsMultilinearOn (VV.zeroSet ∩ VV.subZeroSet Iᶜ ∩ {x | ∀ l, α l x = 0}) φ := by
    refine isMultilinearOn_mono ?_ hφ; exact fun x hx => ⟨hx.1.1, hx.2⟩
  obtain ⟨Φ, hΦm, hΦ1, hΦ2, hΦu⟩ := hiter p G H I ⟨d₀, hd₀⟩ r r₂ VV VV hVV hVV β hβ T hTc r₁ α hα hIα η hη0
    hη₁ hbad1 φ ψ hφ1 hψ (fun x hx h1 _ h2 => hagree x hx h1 h2)
  rw [hVV'] at hΦm
  have hsub : ∀ x ∈ VV.zeroSet, x ∈ VV.zeroSet ∩ VV.subZeroSet Iᶜ :=
    fun x hx => ⟨hx, VV.zeroSet_subset_subZeroSet Iᶜ hx⟩
  refine ⟨Φ, hΦm, fun x hx h => hΦ1 x (hsub x hx) h, fun x hx h => hΦ2 x ⟨hx, hx⟩ h, ?_⟩
  intro θ' hθ'm h1 h2 x hx
  refine hΦu θ' (by rw [hVV']; exact hθ'm) (fun y hy h => h1 y hy.1 h) (fun y hy h => h2 y hy.1 h) x (hsub x hx)

end FinalCor

end RestrictedAPInverse.Mil26E
