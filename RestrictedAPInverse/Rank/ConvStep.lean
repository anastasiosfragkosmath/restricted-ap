module

public import RestrictedAPInverse.Rank.ConvStepData

/-!
# The step `l-1 → l` of `Conv`

Step `l-1 → l` of `Conv` ([LukaRank] L609-L648). `convStep`: from the output of `Conv` after `n`
convolutions at error `θ = η²/64` it produces the output after `n+1` convolutions at error `η`, using `Inner(j+1)` and
`Columns(j+1)` on sub-products of `j+1` coordinates.

**Deviations from the printed parameters** (the printed `ε/10`, `ε/100` do not close): the induction hypothesis is
used at `θ = η²/64` (printed `ε²/100`), the dense columns of `E` are those of density `θ₃ = η/8` (printed `ε/10`), and
`Columns`, `BohrApproxSim` and `Inner` are applied with error `θ₃` resp. `ε₁ = θ₃/|F|^s` (printed `ε/100`, `|F|^{-2s²}ε/100`,
`|F|^{-2s}ε/100`); the bad density is `θ/θ₃ + 3θ₃ = η/2 ≤ η` and the pointwise error `2θ + 4θ₃ ≤ η`. The bound on
the number of forms and on the codimension of `γ'` is `2B0 + B0(2B0+ℓ+3)` resp. `B0(2B0+ℓ+3) + Ci(B0(B0+ℓ+3))^Di +
Cc(B0(ℓ+3))^Dc` (`ℓ = log_p(p/η)`, `B0` the bound of the hypothesis), instead of the closed forms of L644-L648.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Main

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {G : Fin (j + 2) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **Step `l-1 → l` of `Conv`** ([LukaRank] L609-L648): the step of the induction on `l` (see the module docstring). -/
theorem convStep {Ci Di Cc Dc : ℝ} (hCi : 0 ≤ Ci) (hDi : 0 ≤ Di) (hCc : 0 ≤ Cc) (hDc : 0 ≤ Dc)
    (hI : InnerWith j Ci Di) (hC : ColumnsWith j Cc Dc) (n : ℕ) (hn : n + 1 ≤ j + 2)
    (f : (∀ i, G i) → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) {B0 B' : ℝ}
    (ih : ConvOut p G n (Nat.le_of_succ_le hn) (η ^ 2 / 64) f B0)
    (hB1 : 2 * B0 + B0 * (2 * B0 + Real.logb p (p / η) + 3) ≤ B')
    (hB2 : B0 * (2 * B0 + Real.logb p (p / η) + 3) + Ci * (B0 * (B0 + Real.logb p (p / η) + 3)) ^ Di +
      Cc * (B0 * (Real.logb p (p / η) + 3)) ^ Dc ≤ B') :
    ConvOutT p G (n + 1) hn η f B' := by
  obtain ⟨s, t, hs, ht, β, γ, m, c, μ, Λ, hβ, hγ, hig, hn0, hc, hden, happ⟩ := ih
  have hp1 : (1 : ℝ) ≤ p := by have := two_le_p (p := p); linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL1 : 1 ≤ Real.logb p (p / η) := logb_div_nonneg hη hη1
  set L := Real.logb p (p / η) with hL
  have hB0 : 0 ≤ B0 := le_trans (Nat.cast_nonneg s) hs
  have hθ : 0 < η ^ 2 / 64 := by positivity
  have hθ3 : 0 < η / 8 := by positivity
  have hθ31 : η / 8 ≤ 1 := by linarith
  let d : Fin (j + 2) := ⟨n, hn⟩
  have hps : (0 : ℝ) < (p : ℝ) ^ s := by positivity
  have hε₁ : 0 < (η / 8) / (p : ℝ) ^ s := by positivity
  have hε₁1 : (η / 8) / (p : ℝ) ^ s ≤ 1 := by
    rw [div_le_one hps]
    exact hθ31.trans (one_le_pow₀ hp1)
  obtain ⟨u, hu, τ, hτma, hτag, hτ⟩ := exists_tau d β hβ _ hε₁ hε₁1
  obtain ⟨s', hs', φ, hφma, hφag, hφ⟩ := exists_phi hI d β hβ _ hε₁
  choose Lφ hLφ1 hLφ2 using hφ
  obtain ⟨w, hw, δ, hδma, hδag, Lδ, hLδ1, hLδ2⟩ := exists_delta hC n d rfl γ hγ hig Λ hn0 (η / 8) hθ3 hθ31 hCc
  obtain ⟨hlog3, hlogε, hloginv⟩ := step_logs (p := p) hη s
  have hlogε0 : 1 ≤ Real.logb p (p / ((η / 8) / (p : ℝ) ^ s)) := logb_div_nonneg hε₁ hε₁1
  have hlog30 : 1 ≤ Real.logb p (p / (η / 8)) := logb_div_nonneg hθ3 hθ31
  have hu' : (u : ℝ) ≤ 2 * B0 + L + 3 := by linarith
  have hsu : (s : ℝ) * u ≤ B0 * (2 * B0 + L + 3) := mul_le_mul hs hu' (Nat.cast_nonneg u) hB0
  have hs'B : (s' : ℝ) ≤ Ci * (B0 * (B0 + L + 3)) ^ Di := by
    refine hs'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg (Nat.cast_nonneg s) (by linarith)) ?_ hDi) hCi)
    exact mul_le_mul hs (by linarith) (by linarith) hB0
  have hwB : (w : ℝ) ≤ Cc * (B0 * (L + 3)) ^ Dc := by
    refine hw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg (Nat.cast_nonneg t) (by linarith)) ?_ hDc) hCc)
    exact mul_le_mul ht (by linarith) (by linarith) hB0
  have hcardσ : (Fintype.card (Fin s ⊕ (Fin s ⊕ (Fin s × Fin u))) : ℝ) = s + (s + s * u) := by
    simp [Fintype.card_sum, Fintype.card_prod]
  have hcardτ : (Fintype.card ((Fin s × Fin u) ⊕ (Fin s' ⊕ Fin w)) : ℝ) = s * u + (s' + w) := by
    simp [Fintype.card_sum, Fintype.card_prod]
  have hΩ : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  refine ⟨Fin s ⊕ (Fin s ⊕ (Fin s × Fin u)), (Fin s × Fin u) ⊕ (Fin s' ⊕ Fin w), Fin m × Fin m × (Fin u → ZMod p),
    inferInstance, inferInstance, inferInstance, stepBeta β τ d, stepGamma τ φ δ, stepC c, stepMu μ,
    stepLam Lφ Lδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcardσ]; linarith
  · rw [hcardτ]; linarith
  · intro b
    rcases b with v | v | va
    · exact hβ v
    · exact isMultiaffine_update_zero (hβ v) d
    · exact fun d' x a b c => congrFun (hτma va.1 d' x a b c) va.2
  · exact isMultiaffine_stepGamma hτma hφma hδma
  · intro i hi x z
    have hid : i = d := Fin.ext (by simpa [d] using hi)
    subst hid
    funext b
    rcases b with va | q | q
    · exact congrFun (ignores_of_agreeOn (hτag va.1) x z) va.2
    · exact congrFun (ignores_of_agreeOn hφag x z) q
    · exact congrFun (ignores_of_agreeOn hδag x z) q
  · intro h
    exact absurd h (Nat.succ_ne_zero n)
  · exact sum_norm_stepC hc
  · -- the density of the new layers
    have hP : ∀ lam : Fin s → ZMod p,
        ((Finset.univ.filter fun x : (∀ i, G i) => ∑ v, lam v • τ v x = 0 ∧ φ x ∉ Lφ lam).card : ℝ) ≤
          2 * ((η / 8) / (p : ℝ) ^ s) * Fintype.card (∀ i, G i) := by
      intro lam
      refine le_trans (card_le_add_of_imp (fun x hx => ?_) (hτ lam).2 (hLφ2 lam)) (le_of_eq (by ring))
      by_cases h0 : ∑ v, lam v • colMap β d v x = 0
      · exact Or.inr ⟨h0, hx.2⟩
      · exact Or.inl ⟨hx.1, h0⟩
    have hex : ((Finset.univ.filter fun x : (∀ i, G i) => ∃ lam : Fin s → ZMod p,
        ∑ v, lam v • τ v x = 0 ∧ φ x ∉ Lφ lam).card : ℝ) ≤
        Fintype.card (Fin s → ZMod p) * (2 * ((η / 8) / (p : ℝ) ^ s) * Fintype.card (∀ i, G i)) :=
      card_filter_exists_le (fun (lam : Fin s → ZMod p) (x : ∀ i, G i) =>
        ∑ v, lam v • τ v x = 0 ∧ φ x ∉ Lφ lam) hP
    have hcardF : (Fintype.card (Fin s → ZMod p) : ℝ) = (p : ℝ) ^ s := by
      simp [Fintype.card_fun, ZMod.card]
    rw [hcardF] at hex
    have hE : ((Finset.univ.filter fun x : (∀ i, G i) => γ x ∈ Λ).card : ℝ) ≤
        (η ^ 2 / 64) * Fintype.card (∀ i, G i) := hden
    have hcol := card_cols_le d (fun x => γ x ∈ Λ) hθ3 hE
    have hθθ : (η ^ 2 / 64) / (η / 8) = η / 8 := by field_simp; ring
    rw [hθθ] at hcol
    have hR := card_le_add_of_imp (P := fun x : (∀ i, G i) => δ x ∈ Lδ) (iP := inferInstance) (fun x hx => by
      by_cases h0 : (η / 8) * Fintype.card (G d) ≤
          ((Finset.univ.filter fun z : G d => γ (Function.update x d z) ∈ Λ).card : ℝ)
      · exact Or.inl h0
      · exact Or.inr ⟨hx, h0⟩) hcol hLδ2
    have hQ := card_le_add_of_imp (P := fun x : (∀ i, G i) => stepGamma τ φ δ x ∈ stepLam Lφ Lδ)
      (iP := inferInstance) (fun x hx => by
      rw [mem_stepLam] at hx
      exact hx) hex hR
    have hkey : (p : ℝ) ^ s * (2 * ((η / 8) / (p : ℝ) ^ s) * Fintype.card (∀ i, G i)) =
        2 * (η / 8) * Fintype.card (∀ i, G i) := by
      field_simp
    rw [hkey] at hQ
    nlinarith [mul_pos hη hΩ]
  · intro x hx
    rw [mem_stepLam] at hx
    push Not at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hcolx : ((Finset.univ.filter fun z : G d => γ (Function.update x d z) ∈ Λ).card : ℝ) <
        (η / 8) * Fintype.card (G d) := by
      by_contra hge
      push Not at hge
      exact hx2 (hLδ1 x hge)
    have hequiv : ∀ lam : Fin s → ZMod p, ∑ v, lam v • colMap β d v x = 0 ↔ ∑ v, lam v • τ v x = 0 := by
      intro lam
      constructor
      · exact fun h => (hτ lam).1 h
      · intro h
        exact hLφ1 lam x (hx1 lam h)
    have hdc := dirConv_eq_stepSum hβ τ c μ d x hequiv
    have hSn : ∀ y : (∀ i, G i), ‖∑ i, c i * ep p (∑ v, μ i v * β v y)‖ ≤ 1 := by
      intro y
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_ep, mul_one]
      exact hc
    have hmain := dirConv_sub_le d (convPrefix f n (Nat.le_of_succ_le hn))
      (fun y => ∑ i, c i * ep p (∑ v, μ i v * β v y)) (fun y => γ y ∈ Λ) (θ := η ^ 2 / 64) (θ₃ := η / 8) hθ.le
      (norm_convPrefix_le f hf n (Nat.le_of_succ_le hn)) hSn (fun y hy => happ y hy) x hcolx
    rw [← hdc]
    refine le_trans (le_of_eq ?_) (hmain.trans ?_)
    · rfl
    · nlinarith

end Main

end RestrictedAPInverse.Rank
