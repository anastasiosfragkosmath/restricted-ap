module

public import RestrictedAPInverse.Mil26F.BiasedSystemMainInd

/-!
# [Mil26] §6: `biasedsystemmm`

Proposition `biasedsystemmm` ([Mil26] L1449-L1457, proof L1461-L1487): `biasedsystemmm`, assembled from

* the reduction (`Mil26F.dirAddQuads_bound_corrected`, corrected signs `(+,-,-,+)`);
* the Freiman multihomomorphism step (`biased_freiman_multihom`, with `Mil26.invhomm`);
* the application of the induction hypothesis (`biased_apply_induction`, Theorem 4 for `k` variables as the explicit premise).

The final step defines `μ(x, y_{[k]}) = Ψ(x, y_{[k-1]})·y_k - Ψ(0, y_{[k-1]})·y_k - θ^{(3)}_x(y_{[k]})` and
`μ'(y_{[k]}) = Ψ(0, y_{[k-1]})·y_k - γ(y_{[k]})` (with `M x = Ψ(x, ·)`, the multilinear part), so that
`α^{(1)}_x - μ_x - μ' = (A(x, ·) - M x)·y_k`, whose bias is the density of `{w : A(x, w) = M x w}`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Forms

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] (i₀ : ι)

lemma res_update_self (y : ∀ i, G i) (a : G i₀) : res i₀ (Function.update y i₀ a) = res i₀ y := by
  funext j
  exact Function.update_of_ne j.2 a y

lemma res_update_ne (y : ∀ i, G i) {i : ι} (h : i ≠ i₀) (a : G i) :
    res i₀ (Function.update y i a) = Function.update (res i₀ y) ⟨i, h⟩ a := by
  funext j
  by_cases hj : j = ⟨i, h⟩
  · subst hj; simp [res]
  · have : j.1 ≠ i := fun e => hj (Subtype.ext e)
    simp [res, Function.update_of_ne this, Function.update_of_ne hj]

/-- `y ↦ L(y_{[k-1]})(y_{i₀})` is a form when `L` is additive in each coordinate of `G_{[k-1]}`. -/
lemma isFormOn_dual (L : PP G i₀ → Module.Dual (ZMod p) (G i₀))
    (hL : ∀ (w : PP G i₀) (j : {j : ι // j ≠ i₀}) (a b : G j.1),
      L (Function.update w j (a + b)) = L (Function.update w j a) + L (Function.update w j b)) :
    IsFormOn p Finset.univ (fun y : ∀ i, G i => L (res i₀ y) (y i₀)) := by
  refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  · by_cases hi : i = i₀
    · subst hi
      simp only [res_update_self, Function.update_self, map_add]
    · simp only [res_update_ne i₀ x hi, Function.update_of_ne (Ne.symm hi)]
      rw [hL _ ⟨i, hi⟩ a b, LinearMap.add_apply]

end Forms

section Main

open Classical in
/-- **`Mil26.biasedsystemmm`** ([Mil26] L1449-L1457; proof L1461-L1487). Theorem 4 for `k` variables is the explicit induction
hypothesis `hIH : GM.StrFmultStmt p k` (a source premise: "we assume the main result for `k` variables", L1484), `k = |ι| ≥ 1`.
There are constants `C, e > 0`, depending on `p, k` only (and on the constants of `hIH`), such that for sets `X₁, …, X₄ ⊆ G_0`,
multilinear forms `α^{(i)}_x` (`x ∈ X_i`), `θ^{(1)}, θ^{(2)}, θ^{(3)} : G_{[0,k]} → F_p` (a form `θ_x` in `G_{[k]}` for each `x`,
and `θ^{(3)}` additive in `x`) and `γ : G_{[k]} → F_p` such that the bias hypothesis `BiasedSystemHyp` (display
`eq:biasedsystemeqn`) holds at density `c`, there are multilinear forms `μ : G_{[0,k]} → F_p` (a form `μ_x` for each `x`,
additive in `x`) and `μ' : G_{[k]} → F_p` such that `bias(α^{(1)}_x - μ_x - μ') ≥ qpLower C e c` (`= exp(-log^{O(1)}(2c⁻¹))`)
for at least `qpLower C e c |G_0|` elements `x ∈ X_1` (the bias is read on its real part, as in `Mil26F.Displays`). The proof
follows L1462-L1487: the reduction `dirAddQuads_bound_corrected` (with the corrected signs `(+,-,-,+)`),
`biased_freiman_multihom` and `biased_apply_induction`. -/
theorem biasedsystemmm (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (hIH : GM.StrFmultStmt p k) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        (ι : Type) [DecidableEq ι] [Fintype ι] (G : ι → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)], Fintype.card ι = k →
        ∀ (c : ℝ), 0 < c → ∀ (X₁ X₂ X₃ X₄ : Finset G₀) (α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ : G₀ → (∀ i, G i) → ZMod p)
          (γ : (∀ i, G i) → ZMod p),
        (∀ x ∈ X₁, IsFormOn p Finset.univ (α₁ x)) → (∀ x ∈ X₂, IsFormOn p Finset.univ (α₂ x)) →
        (∀ x ∈ X₃, IsFormOn p Finset.univ (α₃ x)) → (∀ x ∈ X₄, IsFormOn p Finset.univ (α₄ x)) →
        (∀ x, IsFormOn p Finset.univ (θ₁ x)) → (∀ x, IsFormOn p Finset.univ (θ₂ x)) →
        (∀ x, IsFormOn p Finset.univ (θ₃ x)) → (∀ x a z, θ₃ (x + a) z = θ₃ x z + θ₃ a z) →
        IsFormOn p Finset.univ γ → BiasedSystemHyp p c X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ →
        ∃ (μ : G₀ → (∀ i, G i) → ZMod p) (μ' : (∀ i, G i) → ZMod p),
          (∀ x, IsFormOn p Finset.univ (μ x)) ∧ (∀ x a z, μ (x + a) z = μ x z + μ a z) ∧
          IsFormOn p Finset.univ μ' ∧
          qpLower C e c * (Fintype.card G₀ : ℝ) ≤
            ((X₁.filter fun x => qpLower C e c ≤ (bias p fun z => α₁ x z - μ x z - μ' z).re).card : ℝ) := by
  obtain ⟨C₁, e₁, hC₁, he₁, HF⟩ := biased_freiman_multihom p
  obtain ⟨C₄, A₄, hC₄, hA₄, HI⟩ := biased_apply_induction p k hIH
  have hq1 : Mil26E.QPL (fun c => qpLower C₁ e₁ c) := ⟨C₁, e₁, hC₁, he₁, fun _ _ _ => le_rfl⟩
  have hq4 : Mil26E.QPL (fun c => qpLower C₄ A₄ c) := ⟨C₄, A₄, hC₄, hA₄, fun _ _ _ => le_rfl⟩
  have hf1 : ∀ c : ℝ, 0 < c → c ≤ 1 → qpLower C₁ e₁ c ≤ 1 := fun c hc hc1 => qpLower_le_one hC₁.le hc hc1
  have hcomp : Mil26E.QPL (fun c => qpLower C₄ A₄ (qpLower C₁ e₁ c)) := hq1.comp hq4 hf1
  have hf2 : ∀ c : ℝ, 0 < c → c ≤ 1 → qpLower C₄ A₄ (qpLower C₁ e₁ c) ≤ 1 :=
    fun c hc hc1 => qpLower_le_one hC₄.le (qpLower_pos _ _ _) (hf1 c hc hc1)
  have hhalf : Mil26E.QPL (fun c => qpLower C₄ A₄ (qpLower C₁ e₁ c) / 2) := hcomp.comp Mil26E.QPL.half hf2
  obtain ⟨Cf, ef, hCf, hef, hfinb⟩ := hhalf.pow (2 ^ (k - 1))
  refine ⟨Cf, ef, hCf, hef, ?_⟩
  intro G₀ _ _ _ ι _ _ G _ _ _ hι c hc X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ hα₁ hα₂ hα₃ hα₄ hθ₁ hθ₂ hθ₃ hθ₃add hγ
    hbias
  have hcard : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 hcard
  have hne : Nonempty ι := ⟨i₀⟩
  have hc1 : c ≤ 1 := by
    have h := hbias
    unfold BiasedSystemHyp at h
    generalize (Finset.univ.filter fun t : G₀ × G₀ × G₀ =>
      (t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₂ ∧ t.2.1 + t.2.2 ∈ X₃ ∧ t.2.1 ∈ X₄) ∧
        c ≤ (bias p fun z : ∀ i, G i =>
          α₁ (t.1 + t.2.2) z + α₂ t.1 z + α₃ (t.2.1 + t.2.2) z + α₄ t.2.1 z +
            θ₁ t.1 z + θ₂ t.2.1 z + θ₃ t.2.2 z + γ z).re) = T at h
    have h1 : (T.card : ℝ) ≤ (Fintype.card G₀ : ℝ) ^ 3 := by
      have := Finset.card_le_univ T
      rw [Fintype.card_prod, Fintype.card_prod] at this
      have h2 : (T.card : ℝ) ≤ ((Fintype.card G₀ * (Fintype.card G₀ * Fintype.card G₀) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h2
      nlinarith
    have hN3 : (0 : ℝ) < (Fintype.card G₀ : ℝ) ^ 3 := by
      have : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
      positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  have hQ := dirAddQuads_bound_corrected hne c hc.le X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ hα₁ hα₂ hα₃ hα₄ hθ₁ hθ₂ hθ₃
    hθ₃add hγ hbias
  have hf : ∀ x ∈ X₁, IsFormOn p Finset.univ (absorbedAlpha α₁ θ₃ γ x) :=
    fun x hx => Rank.isFormOn_add (Rank.isFormOn_add (hα₁ x hx) (hθ₃ x)) hγ
  obtain ⟨Y, hYX, hYcard, hFre⟩ := HF G₀ ι G i₀ X₁ (absorbedAlpha α₁ θ₃ γ) c hc hf hQ
  obtain ⟨M, hM1, hM2, X', hX'X, hX'card, hX'cnt⟩ := HI G₀ ι G hι i₀ X₁ (absorbedAlpha α₁ θ₃ γ) hf
    (qpLower C₁ e₁ c) (qpLower_pos _ _ _) Y hYX hYcard hFre
  have hLadd : ∀ (x : G₀) (w : PP G i₀) (j : {j : ι // j ≠ i₀}) (a b : G j.1),
      (M x - M 0) (Function.update w j (a + b)) =
        (M x - M 0) (Function.update w j a) + (M x - M 0) (Function.update w j b) := by
    intro x w j a b
    simp only [Pi.sub_apply, hM1]
    abel
  refine ⟨fun x y => (M x (res i₀ y) - M 0 (res i₀ y)) (y i₀) - θ₃ x y,
    fun y => M 0 (res i₀ y) (y i₀) - γ y, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Rank.isFormOn_sub (isFormOn_dual i₀ (fun w => M x w - M 0 w) (hLadd x)) (hθ₃ x)
  · intro x a z
    simp only [hM2 x a (res i₀ z), hθ₃add, LinearMap.sub_apply, LinearMap.add_apply]
    ring
  · exact Rank.isFormOn_sub (isFormOn_dual i₀ (M 0) (hM1 0)) hγ
  · -- the conclusion
    refine le_trans ?_ (Nat.cast_le.2 (Finset.card_le_card (s := X') ?_))
    · -- the density of `X'`
      have hhalf1 : qpLower C₄ A₄ (qpLower C₁ e₁ c) / 2 ≤ 1 := by
        have := hf2 c hc hc1; linarith
      have hq : (0 : ℝ) < qpLower C₄ A₄ (qpLower C₁ e₁ c) := qpLower_pos _ _ _
      have hle : (qpLower C₄ A₄ (qpLower C₁ e₁ c) / 2) ^ 2 ^ (k - 1) ≤ qpLower C₄ A₄ (qpLower C₁ e₁ c) / 2 :=
        pow_le_of_le_one (by positivity) hhalf1 (by positivity)
      have hfin := hfinb c hc hc1
      exact le_trans (mul_le_mul_of_nonneg_right (hfin.trans hle) (Nat.cast_nonneg _)) hX'card
    · intro x hx
      have hxX := hX'X x hx
      simp only [Finset.mem_filter]
      refine ⟨hxX, ?_⟩
      have hform : IsFormOn p Finset.univ (fun z : ∀ i, G i => α₁ x z - ((M x (res i₀ z) - M 0 (res i₀ z)) (z i₀) - θ₃ x z) -
          (M 0 (res i₀ z) (z i₀) - γ z)) :=
        Rank.isFormOn_sub (Rank.isFormOn_sub (hα₁ x hxX)
          (Rank.isFormOn_sub (isFormOn_dual i₀ (fun w => M x w - M 0 w) (hLadd x)) (hθ₃ x)))
          (Rank.isFormOn_sub (isFormOn_dual i₀ (M 0) (hM1 0)) hγ)
      show qpLower Cf ef c ≤ (bias p fun z : ∀ i, G i => α₁ x z - ((M x (res i₀ z) - M 0 (res i₀ z)) (z i₀) - θ₃ x z) -
          (M 0 (res i₀ z) (z i₀) - γ z)).re
      rw [bias_eq_fibre i₀ _ hform]
      have hset : (Finset.univ.filter fun w : PP G i₀ => ∀ z : G i₀,
          (fun z : ∀ i, G i => α₁ x z - ((M x (res i₀ z) - M 0 (res i₀ z)) (z i₀) - θ₃ x z) -
            (M 0 (res i₀ z) (z i₀) - γ z)) (ins i₀ w z) = 0) =
          (Finset.univ.filter fun w : PP G i₀ => dotMap i₀ (absorbedAlpha α₁ θ₃ γ) x w = M x w) := by
        refine Finset.filter_congr fun w _ => ?_
        have key : ∀ z : G i₀, (fun z : ∀ i, G i => α₁ x z - ((M x (res i₀ z) - M 0 (res i₀ z)) (z i₀) - θ₃ x z) -
            (M 0 (res i₀ z) (z i₀) - γ z)) (ins i₀ w z) = (dotMap i₀ (absorbedAlpha α₁ θ₃ γ) x w - M x w) z := by
          intro z
          simp only [res_ins, ins_self, LinearMap.sub_apply, dotMap_apply i₀ (hf x hxX), absorbedAlpha]
          ring
        simp only [key]
        constructor
        · intro h
          ext z
          have := h z
          rw [LinearMap.sub_apply, sub_eq_zero] at this
          exact this
        · intro h z
          rw [h]; simp
      rw [hset]
      have hNP : (0 : ℝ) < Fintype.card (PP G i₀) := by exact_mod_cast Fintype.card_pos
      have hcnt := hX'cnt x hx
      have e : (((Finset.univ.filter fun w : PP G i₀ => dotMap i₀ (absorbedAlpha α₁ θ₃ γ) x w = M x w).card : ℕ) : ℂ) /
          (Fintype.card (PP G i₀) : ℂ) =
          ((((Finset.univ.filter fun w : PP G i₀ => dotMap i₀ (absorbedAlpha α₁ θ₃ γ) x w = M x w).card : ℝ) /
            (Fintype.card (PP G i₀) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [e, Complex.ofReal_re]
      refine le_trans (hfinb c hc hc1) ?_
      rw [le_div_iff₀ hNP]
      exact hcnt

end Main

end RestrictedAPInverse.Mil26F
