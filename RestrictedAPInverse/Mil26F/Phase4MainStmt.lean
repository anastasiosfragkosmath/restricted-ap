module

public import RestrictedAPInverse.Mil26F.Phase4MainChain
public import RestrictedAPInverse.Mil26F.Phase4MainForms
public import RestrictedAPInverse.Mil26F.StrFmultAssemblyStep

/-!
# [Mil26] Phase 4: Theorem `phase4mainres`

Theorem `phase4mainres` (arXiv:2609.33733v2/multihom2.tex L1706-L1710; proof L1974-L1978), in the form consumed by
the application of Phase 4 in the proof of [Mil26] Theorem 4: the helper Prop `Phase4Stmt p k` of `StrFmultAssemblyStep.lean`.

* `ph4m_final_bound`: from `K (r + 1 + log (2/c'))^B + 1` with `c' = qpLower K₃ A₃ c` and `2r ≤ qpUpper K₃ A₃ c` to
  `qpUpper K₄ A₄ c`.
* `phase4Stmt_holds`: `Phase4Stmt p k` for `k ≥ 1`. The variety is
  `U = (S × G_{[k]}) ∩ (G_0 × W') ∩ V'` (`ph4m_assemble`), padded by zero forms so that its codimension `s₄` satisfies
  `exp(-s₄) ≤ ε`, the density of the 16-tuples (`ph4m_chain`); `Ψ(a, x) = θ'_a(x)`. The conclusion is the repaired display
  `PetEqn4`: the identity holds on `W' ∩ V'_x ∩ ⋂ V'_{y_i}`. The induction hypothesis and `Fintype H` in
  `Phase4Stmt` are not used.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

/-- The final bound in the quasipolynomial form. -/
lemma ph4m_final_bound (K B K₃ A₃ : ℝ) (hK : 0 < K) (hB : 0 < B) (hK₃ : 0 ≤ K₃) (hA₃ : 0 ≤ A₃) :
    ∃ K₄ A₄ : ℝ, 0 ≤ K₄ ∧ 0 ≤ A₄ ∧ ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ (r₃ : ℕ) (T : ℝ),
      ((r₃ + r₃ : ℕ) : ℝ) ≤ qpUpper K₃ A₃ c →
      T ≤ K * ((r₃ : ℝ) + 1 + Real.log (2 / qpLower K₃ A₃ c)) ^ B + 1 → T ≤ qpUpper K₄ A₄ c := by
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨e₀, he₀, he₀0⟩ : ∃ e : ℝ, e = Real.log 2 ^ A₃ ∧ 0 < e := ⟨_, rfl, Real.rpow_pos_of_pos hℓ _⟩
  obtain ⟨M, hM, hM0⟩ : ∃ M : ℝ, M = 2 / e₀ + 2 * K₃ ∧ 0 < M := ⟨_, rfl, by positivity⟩
  refine ⟨(K + 1) * M ^ B, A₃ * B, by positivity, by positivity, ?_⟩
  intro c hc hc1 r₃ T hr hT
  have hlog : Real.log (2 / qpLower K₃ A₃ c) = Real.log 2 + K₃ * Real.log (2 / c) ^ A₃ := by
    unfold qpLower
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog] at hT
  unfold qpUpper at hr ⊢
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 / c) := ⟨_, rfl⟩
  rw [← hL] at hr hT ⊢
  have hLℓ : Real.log 2 ≤ L := by
    rw [hL]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc]; linarith)
  have hL0 : 0 < L := lt_of_lt_of_le hℓ hLℓ
  have hLA : e₀ ≤ L ^ A₃ := by rw [he₀]; exact Real.rpow_le_rpow hℓ.le hLℓ hA₃
  have hLA0 : 0 < L ^ A₃ := lt_of_lt_of_le he₀0 hLA
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hr0 : (0 : ℝ) ≤ r₃ := Nat.cast_nonneg _
  have hKL : 0 ≤ K₃ * L ^ A₃ := mul_nonneg hK₃ hLA0.le
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r₃ : ℝ) + 1 + (Real.log 2 + K₃ * L ^ A₃) := ⟨_, rfl⟩
  rw [← hx] at hT
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hxM : x ≤ M * L ^ A₃ := by
    have h2 : 2 ≤ 2 / e₀ * L ^ A₃ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he₀0]
      linarith
    have e : M * L ^ A₃ = 2 / e₀ * L ^ A₃ + 2 * (K₃ * L ^ A₃) := by rw [hM]; ring
    push_cast at hr
    rw [e, hx]
    linarith
  have hxB1 : 1 ≤ x ^ B := Real.one_le_rpow hx1 hB.le
  have e1 : (K + 1) * x ^ B = K * x ^ B + x ^ B := by ring
  calc T ≤ K * x ^ B + 1 := hT
    _ ≤ (K + 1) * x ^ B := by rw [e1]; linarith
    _ ≤ (K + 1) * (M * L ^ A₃) ^ B :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hxM hB.le) (by linarith)
    _ = (K + 1) * M ^ B * L ^ (A₃ * B) := by
        rw [Real.mul_rpow hM0.le hLA0.le, ← Real.rpow_mul hL0.le]
        ring

open Classical in
/-- **`Mil26.phase4mainres`** ([Mil26] L1706-L1710), as `Phase4Stmt p k`: for a system
`(φ⁽³⁾_x : W ∩ V_x → H)` (`V` a linear system) with `qpLower K₃ A₃ c · |G_0|³` variety-respected additive quadruples in `X₃`
there are a homogeneous variety `{β = 0} ⊆ G_{[0,k]}` of codimension `s₄ ≤ qpUpper K₄ A₄ c` and a map `Ψ`, affine in the
direction `0` and multilinear in the directions `[k]` on it, with the display `PetEqn4` for every `x` of the projection
variety. -/
theorem phase4Stmt_holds (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) : Phase4Stmt p k := by
  intro _ K₃ A₃ hK₃ hA₃
  obtain ⟨K, B, hK, hB, hch⟩ := ph4m_chain k hk p
  obtain ⟨K₄, A₄, hK₄, hA₄, hfb⟩ := ph4m_final_bound K B K₃ A₃ hK hB hK₃ hA₃
  refine ⟨K₄, A₄, hK₄, hA₄, ?_⟩
  intro G _ _ _ H _ _ _ c hc hc1 s c₃ X₃ φ3 hs hc₃ hhom hcount r₃ W α hsr hW hdom
  subst hsr
  obtain ⟨cf, f, s₄, W₄, rγ, γ, Θ, ε, hε, hε1, hW₄, hml, hquad, hcnt, hbd⟩ :=
    hch (fun i : Fin k => G i.succ) H (G 0) W α hW φ3 hdom X₃ (qpLower K₃ A₃ c) (qpLower_pos _ _ _)
      (qpLower_le_one hK₃ hc hc1) (le_trans hcount (ph4x_card_filter_mono fun _ h => h))
  obtain ⟨pad, hpad⟩ : ∃ pad : ℕ, pad = ⌈Real.log ε⁻¹⌉₊ := ⟨_, rfl⟩
  have hLε0 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).2 hε1)
  have hpad1 : Real.log ε⁻¹ ≤ pad := by rw [hpad]; exact Nat.le_ceil _
  have hpad2 : (pad : ℝ) < Real.log ε⁻¹ + 1 := by rw [hpad]; exact Nat.ceil_lt_add_one hLε0
  have hexp : Real.exp (-((cf + s₄ + rγ + pad : ℕ) : ℝ)) ≤ ε := by
    have h1 : -((cf + s₄ + rγ + pad : ℕ) : ℝ) ≤ Real.log ε := by
      rw [Real.log_inv] at hpad1
      push_cast
      have h0 : (0 : ℝ) ≤ (cf : ℝ) + s₄ + rγ := by positivity
      linarith
    exact (Real.exp_le_exp.2 h1).trans (le_of_eq (Real.exp_log hε))
  obtain ⟨β, hβh, hAff, hML, hPet⟩ := ph4m_assemble (pad := pad) hk f W₄ hW₄ γ Θ hml hquad X₃ φ3
    (fun a ha => (mul_le_mul_of_nonneg_right hexp (by positivity)).trans
      ((hcnt a ha).trans (ph4x_card_filter_mono fun _ h => h)))
  refine ⟨cf + s₄ + rγ + pad, β, fun x => Θ (x 0) (Fin.tail x), hβh, ?_, hAff, hML, hPet⟩
  refine hfb c hc hc1 r₃ _ hs ?_
  push_cast
  push_cast at hbd
  linarith

end RestrictedAPInverse.Mil26F
