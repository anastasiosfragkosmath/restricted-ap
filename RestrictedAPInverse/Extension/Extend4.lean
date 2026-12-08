module

public import RestrictedAPInverse.Extension.Extend3

/-!
# [MultilinearExtensions] Theorem 3.1: case 2, additivity, and the existence part under path independence
(case 2 of the multilinearity argument; the conditional assembly `qr_extension_of_pathIndep`)

`ext_add_case2` is [MultilinearExtensions] L197-L217: with a good path to `w`, the points `p¹, p²` of `ext_side` give
`φ^{ext}(u) + φ^{ext}(v) - φ^{ext}(w) = (ρ(u)/ρ(z)) φ(p¹ ⊖ q^s) + (ρ(v)/ρ(z)) φ(p² ⊖ q^s) = φ(…, 0, …) = 0`.
`ext_add` covers all placements of the points of `B⁰` (the reduction of [MultilinearExtensions] L187-L195 by symmetry and
the homogeneity `extMap_update_smul`).

`qr_extension_of_pathIndep` is a *conditional helper* (hypothesis `PathIndep`, the well-definedness part of Theorem 3.1):
it is not Theorem 3.1 itself.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H} {z x : ∀ i, G i}
  {h₀ : H} {S : ℕ}

/-- **Multilinearity, case 2** ([MultilinearExtensions] L197-L217): additivity of `φ^{ext}` when none of
the three points lies in `B⁰` (under path independence). -/
theorem ext_add_case2 [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) (hz : z ∈ β.zeroSet)
    (hz0 : ρ z ≠ 0) (hφ : IsMultilinearOn (B0 ρ β) φ) (hind : PathIndep ρ β φ z (pathBound ι)) {i : ι}
    {a b : G i} (hu : Function.update x i a ∈ β.zeroSet)
    (hv : Function.update x i b ∈ β.zeroSet) (hw : Function.update x i (a + b) ∈ β.zeroSet)
    (hu0 : ρ (Function.update x i a) ≠ 0) (hv0 : ρ (Function.update x i b) ≠ 0)
    (hw0 : ρ (Function.update x i (a + b)) ≠ 0) :
    extMap ρ β φ z h₀ (pathBound ι) (Function.update x i a) +
        extMap ρ β φ z h₀ (pathBound ι) (Function.update x i b) =
      extMap ρ β φ z h₀ (pathBound ι) (Function.update x i (a + b)) := by
  have hρw : ρ (Function.update x i (a + b)) = ρ (Function.update x i a) + ρ (Function.update x i b) :=
    hρ.2 i (Finset.mem_univ i) x a b
  obtain ⟨P, hP⟩ := exists_goodPath hρ hqr hz hz0 hw hw0
  obtain ⟨μ₁, h1, hm1, he1⟩ := ext_side (h₀ := h₀) (φ := φ) hρ hz0 hind P hP hu hu0
    (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
  obtain ⟨μ₂, h2, hm2, he2⟩ := ext_side (h₀ := h₀) (φ := φ) hρ hz0 hind P hP hv hv0
    (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
  have hua : Function.update x i a i = a := Function.update_self i a x
  have hvb : Function.update x i b i = b := Function.update_self i b x
  have hwab : Function.update x i (a + b) i = a + b := Function.update_self i (a + b) x
  rw [hua, hwab] at he1 hm1
  rw [hvb, hwab] at he2 hm2
  set Λ : ZMod p := ∏ j ∈ Finset.univ \ {i}, P.lam j with hΛ
  have hΛ0 : Λ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => P.hlam j
  set Q := P.q P.s with hQ
  set α : ZMod p := ρ (Function.update x i a) / ρ z with hα
  set γ : ZMod p := ρ (Function.update x i b) / ρ z with hγ
  have hΛρ : P.lam i * Λ * ρ (Function.update x i (a + b)) = ρ z := by
    have := P.prod_mul hρ
    rwa [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)] at this
  have E1 : α * μ₁ * Λ = 1 := by
    rw [hα]; field_simp; linear_combination h1
  have E2 : γ * μ₂ * Λ = 1 := by
    rw [hγ]; field_simp; linear_combination h2
  have E3 : (α + γ) * P.lam i * Λ = 1 := by
    rw [hα, hγ, ← add_div, ← hρw]; field_simp; linear_combination hΛρ
  have hzero : α • (μ₁ • a - P.lam i • (a + b)) + γ • (μ₂ • b - P.lam i • (a + b)) = 0 := by
    have : Λ • (α • (μ₁ • a - P.lam i • (a + b)) + γ • (μ₂ • b - P.lam i • (a + b))) = 0 := by
      linear_combination (norm := module) E1 • a + E2 • b - E3 • (a + b)
    exact (smul_eq_zero.1 this).resolve_left hΛ0
  have hmem0 : Function.update Q i (0 : G i) ∈ B0 ρ β := by
    have := B0_update_lin hρ hm1 hm2 α γ
    rwa [hzero] at this
  have hφcomb : α • φ (Function.update Q i (μ₁ • a - P.lam i • (a + b))) +
      γ • φ (Function.update Q i (μ₂ • b - P.lam i • (a + b))) = 0 := by
    rw [phi_lin hρ hφ hm1 hm2 α γ, hzero]
    exact phi_update_zero hφ hmem0
  rw [he1, he2, extMap_of_path hind hw0 P]
  have hαγ : ρ (Function.update x i (a + b)) / ρ z = α + γ := by rw [hρw, add_div]
  rw [hαγ]
  linear_combination (norm := module) hφcomb

/-- Additivity of `φ^{ext}` for any placement of the points of `B⁰`, from cases 1 and 2 by symmetry and homogeneity
(the reduction of [MultilinearExtensions] L187-L195). -/
theorem ext_add [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) (hz : z ∈ β.zeroSet)
    (hz0 : ρ z ≠ 0) (hφ : IsMultilinearOn (B0 ρ β) φ) (hind : PathIndep ρ β φ z (pathBound ι)) {i : ι}
    {a b : G i} (hu : Function.update x i a ∈ β.zeroSet)
    (hv : Function.update x i b ∈ β.zeroSet) (hw : Function.update x i (a + b) ∈ β.zeroSet) :
    extMap ρ β φ z h₀ (pathBound ι) (Function.update x i a) +
        extMap ρ β φ z h₀ (pathBound ι) (Function.update x i b) =
      extMap ρ β φ z h₀ (pathBound ι) (Function.update x i (a + b)) := by
  by_cases hv0 : ρ (Function.update x i b) = 0
  · exact ext_add_case1 hρ hqr hz hz0 hφ hind hu hv hw hv0
  by_cases hu0 : ρ (Function.update x i a) = 0
  · have := ext_add_case1 (x := x) (h₀ := h₀) hρ hqr hz hz0 hφ hind hv hu (by rwa [add_comm]) hu0
    rw [add_comm b a] at this
    rw [add_comm]; exact this
  by_cases hw0 : ρ (Function.update x i (a + b)) = 0
  · have hvm : Function.update x i (-b) ∈ β.zeroSet := by
      have := zeroSet_update_smul hv i (-1)
      simpa using this
    have hua : Function.update x i (-b + (a + b)) ∈ β.zeroSet := by
      rw [show -b + (a + b) = a by abel]; exact hu
    have key := ext_add_case1 (x := x) (h₀ := h₀) hρ hqr hz hz0 hφ hind hvm hw hua hw0
    rw [show -b + (a + b) = a by abel] at key
    have hhom := extMap_update_smul (h₀ := h₀) hρ hqr hz hz0 hφ hind hv i (-1)
    simp only [Function.update_idem, Function.update_self, neg_smul, one_smul] at hhom
    rw [hhom] at key
    linear_combination (norm := module) -key
  · exact ext_add_case2 hρ hqr hz hz0 hφ hind hu hv hw hu0 hv0 hw0

/-- The existence part of Theorem 3.1 under path independence: `φ^{ext}` is multilinear on `B`, extends `φ` and takes the
value `h₀` at `z` (multilinearity cases 1 and 2, scalar homogeneity, and the definition of the extension). -/
theorem exists_extension_of_pathIndep [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β)
    (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) (hφ : IsMultilinearOn (B0 ρ β) φ)
    (hind : PathIndep ρ β φ z (pathBound ι)) (h₀ : H) :
    ∃ ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet ψ ∧ (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀ := by
  refine ⟨extMap ρ β φ z h₀ (pathBound ι), ?_, fun x _ hx0 => extMap_of_B0 hx0, ?_⟩
  · intro i x a b hu hv hw
    exact ext_add hρ hqr hz hz0 hφ hind hu hv hw
  · let P0 : GoodPath ρ β z z (pathBound ι) :=
      { s := 0
        q := fun _ => z
        d := fun _ => Classical.arbitrary ι
        lam := fun _ => 1
        hs := Nat.zero_le _
        hq0 := rfl
        hlam := fun _ => one_ne_zero
        hqs := by funext j; simp
        hstep := fun t ht => absurd ht (Nat.not_lt_zero _)
        hB := fun t _ => ⟨hz, rfl⟩ }
    rw [extMap_of_path hind hz0 P0]
    simp [GoodPath.sum, P0, div_self hz0]

/-- **Conditional helper**: Theorem 3.1 under path independence `PathIndep`. Existence is `exists_extension_of_pathIndep`, uniqueness is `qrExtension_unique`. -/
theorem qr_extension_of_pathIndep [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β)
    (hφ : IsMultilinearOn {x | x ∈ β.zeroSet ∧ ρ x = 0} φ) (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0)
    (hind : PathIndep ρ β φ z (pathBound ι)) (h₀ : H) :
    (∃ ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet ψ ∧
        (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀) ∧
      ∀ ψ ψ' : (∀ i, G i) → H,
        IsMultilinearOn β.zeroSet ψ → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) → ψ z = h₀ →
        IsMultilinearOn β.zeroSet ψ' → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ' x = φ x) → ψ' z = h₀ →
        ∀ x ∈ β.zeroSet, ψ x = ψ' x :=
  ⟨exists_extension_of_pathIndep hρ hqr hz hz0 hφ hind h₀, fun ψ ψ' hψ hψφ hψz hψ' hψ'φ hψ'z =>
    qrExtension_unique hρ hqr hz hz0 hψ hψφ hψ' hψ'φ (hψz.trans hψ'z.symm)⟩

end RestrictedAPInverse.Extension
