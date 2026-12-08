module

public import RestrictedAPInverse.Mil26F.Phase3IterRound

/-!
# [Mil26] §7, the biased structure claim, the (ii) case with positional coefficients: the abstract core

The one-index analogue of `abstract_cs` (`Phase3IiiCS`) for the (ii) case ("The (ii) case by the same route"):
the family is the set of all triples `(a, x, y)` (no constraint), the four roles `σ ∈ {x+a, x, y+a, y}` carry phases
`φ_σ(v; w)`, and the average of `∏_σ 1_{X_σ}(v_σ) 𝔼_w ω(Σ_σ φ_σ(v_σ; w))` is bounded by the energy of the distinguished role
(two Cauchy-Schwarz steps, `iiiCs4` with `K = 1`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section AbstractOne

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]

open Classical in
/-- The admissible set of the slot `σ`: `X₁` for the distinguished slot `σ₀`, `X` otherwise. -/
def iiPosSel (σ0 : Fin 4) (X X₁ : Finset G₀) (σ : Fin 4) : Finset G₀ := if σ = σ0 then X₁ else X

open Classical in
/-- **The abstract core of the (ii) case** (the two Cauchy-Schwarz steps for one index). For phases `φ_σ(v; w)` of the four
slots `σ` (points `x+a, x, y+a, y`), a distinguished slot `σ₀` with admissible set `X₁` (the others `X`), and
`0 ≤ c ≤ Re 𝔼_{(a,x,y)} ∏_σ 1_{X_σ}(v_σ) 𝔼_w ω(Σ_σ φ_σ(v_σ; w))`, there is a frozen point `t` with
`c⁴ ≤ 𝔼_{a,x,y} 1_{X₁}^{⊗4} Re bias(β_{x+a} - β_x - β_{y+a} + β_y)`, `β_v(u) = φ_{σ₀}(v; (u, t))`. -/
theorem iiPos_cs (σ0 : Fin 4) (X X₁ : Finset G₀)
    (φ : Fin 4 → G₀ → (∀ i, G i) → ZMod p) (c : ℝ) (hc0 : 0 ≤ c) (I : Finset ι)
    (hc : c ≤ (𝔼 t : G₀ × G₀ × G₀,
        (∏ σ : Fin 4, if iiiXs t σ ∈ iiPosSel σ0 X X₁ σ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ σ, φ σ (iiiXs t σ) w)).re) :
    ∃ t : ∀ i, G i, c ^ 4 ≤ 𝔼 s : G₀ × G₀ × G₀,
      (if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
        (bias p (fun u : ∀ i : I, G i =>
          φ σ0 (s.2.1 + s.1) (sliceI I t u) - φ σ0 s.2.1 (sliceI I t u) -
            φ σ0 (s.2.2 + s.1) (sliceI I t u) + φ σ0 s.2.2 (sliceI I t u))).re else 0) := by
  set u : (∀ i, G i) → Fin 4 → G₀ → ℂ := fun w σ v =>
    (if v ∈ iiPosSel σ0 X X₁ σ then (1 : ℂ) else 0) * ep p (φ σ v w) with hu
  have hu1 : ∀ w σ v, ‖u w σ v‖ ≤ 1 := by
    intro w σ v
    simp only [hu, norm_mul, norm_ep, mul_one]
    split_ifs <;> simp
  have hpt : ∀ t : G₀ × G₀ × G₀,
      (∏ σ : Fin 4, if iiiXs t σ ∈ iiPosSel σ0 X X₁ σ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ σ, φ σ (iiiXs t σ) w) = 𝔼 w : ∀ i, G i, ∏ σ : Fin 4, u w σ (iiiXs t σ) := by
    intro t
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun w _ => ?_
    simp only [hu, Finset.prod_mul_distrib, GM.prod_ep]
  have hstep : ∀ w : ∀ i, G i, ‖𝔼 t : G₀ × G₀ × G₀, ∏ σ : Fin 4, u w σ (iiiXs t σ)‖ ^ 4 ≤
      (cplxEnergy (u w σ0)).re := by
    intro w
    have := iiiCs4 (u w) (fun s v => hu1 _ _ _) (fun _ => 1) (fun _ => by simp) σ0
    simpa using this
  have h1 : c ≤ 𝔼 w : ∀ i, G i, ‖𝔼 t : G₀ × G₀ × G₀, ∏ σ : Fin 4, u w σ (iiiXs t σ)‖ := by
    refine hc.trans ((Complex.re_le_norm _).trans ?_)
    rw [Finset.expect_congr rfl (fun t _ => hpt t), Finset.expect_comm]
    exact RCLike.norm_expect_le (K := ℂ)
  have h2 : c ^ 4 ≤ 𝔼 w : ∀ i, G i, (cplxEnergy (u w σ0)).re := by
    calc c ^ 4 ≤ (𝔼 w : ∀ i, G i, ‖𝔼 t : G₀ × G₀ × G₀, ∏ σ : Fin 4, u w σ (iiiXs t σ)‖) ^ 4 :=
          pow_le_pow_left₀ hc0 h1 4
      _ ≤ 𝔼 w : ∀ i, G i, ‖𝔼 t : G₀ × G₀ × G₀, ∏ σ : Fin 4, u w σ (iiiXs t σ)‖ ^ 4 :=
          GM.pow_expect_le_expect_pow _ (fun _ => norm_nonneg _) 4
      _ ≤ _ := Finset.expect_le_expect fun w _ => hstep w
  have hE : ∀ (s : G₀ × G₀ × G₀) (w : ∀ i, G i),
      u w σ0 (s.2.1 + s.1) * conj (u w σ0 s.2.1) * conj (u w σ0 (s.2.2 + s.1)) * u w σ0 s.2.2 =
        if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
          ep p (φ σ0 (s.2.1 + s.1) w - φ σ0 s.2.1 w - φ σ0 (s.2.2 + s.1) w + φ σ0 s.2.2 w) else 0 := by
    intro s w
    simp only [hu, iiPosSel, ite_true, map_mul, conj_ep, apply_ite conj, map_one, map_zero]
    by_cases h1 : s.2.1 + s.1 ∈ X₁ <;> by_cases h2 : s.2.1 ∈ X₁ <;> by_cases h3 : s.2.2 + s.1 ∈ X₁ <;>
      by_cases h4 : s.2.2 ∈ X₁ <;> simp [h1, h2, h3, h4, iiiEpQuad]
  have h3 : 𝔼 w : ∀ i, G i, (cplxEnergy (u w σ0)).re = 𝔼 t : ∀ i, G i, 𝔼 s : G₀ × G₀ × G₀,
      (if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
        (bias p (fun u : ∀ i : I, G i =>
          φ σ0 (s.2.1 + s.1) (sliceI I t u) - φ σ0 s.2.1 (sliceI I t u) -
            φ σ0 (s.2.2 + s.1) (sliceI I t u) + φ σ0 s.2.2 (sliceI I t u))).re else 0) := by
    simp only [cplxEnergy_eq, Complex.re_expect]
    refine (Finset.expect_comm _ _ _).trans (Eq.trans ?_ (Finset.expect_comm _ _ _))
    refine Finset.expect_congr rfl fun s _ => ?_
    simp only [hE]
    split_ifs with hs
    · rw [← Complex.re_expect, expect_eq_expect_sliceI I (fun x => ep p (φ σ0 (s.2.1 + s.1) x - φ σ0 s.2.1 x -
        φ σ0 (s.2.2 + s.1) x + φ σ0 s.2.2 x)), Complex.re_expect]
      rfl
    · simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty (h2.trans_eq h3)
  exact ⟨t, ht⟩

end AbstractOne

end RestrictedAPInverse.Mil26F
