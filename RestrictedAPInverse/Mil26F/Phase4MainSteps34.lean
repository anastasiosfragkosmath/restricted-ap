module

public import RestrictedAPInverse.Mil26F.Phase4S4Main
public import RestrictedAPInverse.Mil26F.Phase4Step3Main

/-!
# [Mil26] Phase 4, `phase4mainres`: steps 3 and 4 of the chain

Part of the chain in the proof of `phase4mainres` (arXiv:2609.33733v2/multihom2.tex L1975): "… then Proposition `ph4step3` with its
parameter `d` also being 8 to remove the error functions, and finally Proposition `ph4step4`", for a system indexed by an
arbitrary finite `𝔽_p`-space `A` (in the chain `A` is the subspace `U` of `rob-bog-ruzsa-step2`). The variety `Z` of `ph4step3` replaces `W` and the varieties are padded to equal
codimensions.

* `ph4m_good2`: `θ' = θ_{x_1} + θ_{x_2} - θ_{x_3} - θ_{x_1 + x_2 - x_3 - a}` on `S ∩ V_a ∩ V'_{x_1} ∩ V'_{x_2} ∩ V'_{x_3}`.
* `ph4m_poly34`: the codimension bounds.
* `ph4m_steps34`: from "additive 16-tuples are respected up to `ψ_1, …, ψ_m`" to a subspace `S ≤ A`, maps `θ'_a` (`a ∈ S`)
  with many good triples and all additive quadruples in `S` respected.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

/-- `θ' = θ_{x_1} + θ_{x_2} - θ_{x_3} - θ_{x_1 + x_2 - x_3 - a}` on `S ∩ V_a ∩ V'_{x_1} ∩ V'_{x_2} ∩ V'_{x_3}`. -/
def ph4m_good2 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    {A : Type} [AddCommGroup A] {H : Type} [AddCommGroup H] {r r' : ℕ} (S : Set (∀ i, G i)) (α : LinSys p A G r)
    (β : LinSys p A G r') (θ : A → (∀ i, G i) → H) (θ' : (∀ i, G i) → H) (a : A) (τ : Fin 3 → A) : Prop :=
  ∀ z ∈ S, z ∈ α.zeroSet a → (∀ j, z ∈ β.zeroSet (τ j)) → θ' z = ph4r_quad θ τ a z

/-- The codimension bounds of steps 3 and 4. -/
lemma ph4m_poly34 (C₁ C₂ D₄ K₄ B₄ lp : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hD₄ : 0 < D₄) (hK₄ : 0 < K₄)
    (hB₄ : 0 < B₄) (hlp : 0 ≤ lp) (K₃ K' B' : ℕ) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ (s₂ r₂ lm t s₄ r₄ fr : ℕ) (LX : ℝ), 0 ≤ LX →
      LX ≤ 1 + ((K₃ * (lm + (s₂ + r₂) + 1) ^ 2 : ℕ) : ℝ) * lp → t ≤ K' * ((s₂ + r₂) + 1) ^ B' →
      (fr : ℝ) ≤ C₁ * LX ^ C₂ →
      (s₄ : ℝ) ≤ K₄ * (((t + (s₂ + r₂) : ℕ) : ℝ) + 1 + LX) ^ B₄ →
      (r₄ : ℝ) ≤ K₄ * (((t + (s₂ + r₂) : ℕ) : ℝ) + 1 + LX) ^ B₄ →
      ((fr : ℝ) + s₄ + r₄) + D₄ * LX ≤ K * ((s₂ : ℝ) + r₂ + 1 + lm) ^ B := by
  obtain ⟨fL, hPL, hfL⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ y, f y = y + (K₃ * lp) * y ^ (2 : ℝ) :=
    ⟨_, ph4t_poly_add ph4t_poly_id (ph4t_poly_rpow ph4t_poly_id (fun y hy => by linarith) (K₃ * lp) 2
      (by positivity) (by norm_num)), fun _ => rfl⟩
  have hfLn : ∀ y : ℝ, 1 ≤ y → 0 ≤ fL y := fun y hy => by
    have : (0 : ℝ) ≤ y := by linarith
    rw [hfL]; positivity
  obtain ⟨ft, hPt, hft⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ y, f y = K' * y ^ ((B' : ℝ) + 1) :=
    ⟨_, ph4t_poly_rpow ph4t_poly_id (fun y hy => by linarith) K' ((B' : ℝ) + 1) (by positivity) (by positivity),
      fun _ => rfl⟩
  have hftn : ∀ y : ℝ, 1 ≤ y → 0 ≤ ft y := fun y hy => by
    have : (0 : ℝ) ≤ y := by linarith
    rw [hft]; positivity
  obtain ⟨fS, hPS, hfS⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ y, f y = C₁ * fL y ^ C₂ :=
    ⟨_, ph4t_poly_rpow hPL hfLn C₁ C₂ hC₁.le hC₂, fun _ => rfl⟩
  obtain ⟨f4, hP4, hf4⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ y, f y = K₄ * (ft y + y + fL y) ^ B₄ :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_add hPt ph4t_poly_id) hPL)
      (fun y hy => by
        have h0 : (0 : ℝ) ≤ y := by linarith
        have := hftn y hy
        have := hfLn y hy
        positivity) K₄ B₄ hK₄.le hB₄, fun _ => rfl⟩
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4t_poly_add (ph4t_poly_add hPS (ph4t_poly_mul hP4 2 (by norm_num)))
    (ph4t_poly_mul hPL D₄ hD₄.le)
  refine ⟨K, B, hK, hB, ?_⟩
  intro s₂ r₂ lm t s₄ r₄ fr LX hLX0 hLX ht hfr hs₄ hr₄
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (s₂ : ℝ) + r₂ + 1 + lm := ⟨_, rfl⟩
  rw [← hy]
  have hs₂0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  have hr₂0 : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  have hlm0 : (0 : ℝ) ≤ lm := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by rw [hy]; linarith
  have hy0 : 0 ≤ y := by linarith
  have hKy := hKB y hy1
  dsimp only at hKy
  have hLn := hfLn y hy1
  have htn := hftn y hy1
  have hLX' : LX ≤ fL y := by
    rw [hfL, Real.rpow_two]
    refine hLX.trans ?_
    have e : ((K₃ * (lm + (s₂ + r₂) + 1) ^ 2 : ℕ) : ℝ) * lp = (K₃ * lp) * y ^ 2 := by
      rw [hy]; push_cast; ring
    rw [e]
    linarith
  have ht' : (t : ℝ) ≤ ft y := by
    rw [hft, Real.rpow_add_one (by linarith), Real.rpow_natCast]
    have h1 : (t : ℝ) ≤ (K' : ℝ) * (((s₂ : ℝ) + r₂) + 1) ^ B' := by exact_mod_cast ht
    have h2 : (((s₂ : ℝ) + r₂) + 1) ^ B' ≤ y ^ B' :=
      pow_le_pow_left₀ (by positivity) (by rw [hy]; linarith) B'
    have h3 : y ^ B' ≤ y ^ B' * y := le_mul_of_one_le_right (by positivity) hy1
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg _))
  have hfr' : (fr : ℝ) ≤ fS y := by rw [hfS]; exact ph4x_bd hC₁.le hC₂.le hLX0 hLX' hfr
  have hin : ((t + (s₂ + r₂) : ℕ) : ℝ) + 1 + LX ≤ ft y + y + fL y := by
    push_cast
    rw [hy] at *
    linarith
  have hin0 : (0 : ℝ) ≤ ((t + (s₂ + r₂) : ℕ) : ℝ) + 1 + LX := by positivity
  have hs₄' : (s₄ : ℝ) ≤ f4 y := by rw [hf4]; exact ph4x_bd hK₄.le hB₄.le hin0 hin hs₄
  have hr₄' : (r₄ : ℝ) ≤ f4 y := by rw [hf4]; exact ph4x_bd hK₄.le hB₄.le hin0 hin hr₄
  have hD := mul_le_mul_of_nonneg_left hLX' hD₄.le
  linarith

open Classical in
/-- **Steps 3 and 4 of the chain** ([Mil26] L1975): `ph4step3` (`d = 8`) and `ph4step4`, for a system `(θ_a : W ∩ V_a → H)`
indexed by a finite `𝔽_p`-space `A`, all of whose additive `16`-tuples are respected up to `ψ_1, …, ψ_m`. The output:
`c₃ ∈ (0, 1]`, a subspace `S ≤ A`, a homogeneous variety `W₄ ⊆ W`, a linear system `(V''_a)`, `V''_a ⊆ V_a`, maps `θ'_a`
multilinear on `W₄ ∩ V_a` (`a ∈ S`) with at least `c₃ |A|³` good triples (`ph4m_good2`), every additive quadruple in `S`
respected on `W₄ ∩ ⋂ V''_{a_i}`, and `codim S + codim W₄ + codim V'' + log c₃⁻¹ ≤ K (s₂ + r₂ + 1 + ⌊log₂ m⌋)^B`. -/
theorem ph4m_steps34 (k : ℕ) (hk : 0 < k) (p : ℕ) [Fact p.Prime] :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] {s₂ r₂ : ℕ} (W₂ : MixedLinearMap p G s₂)
        (α₂ : LinSys p A G r₂), W₂.IsHomogeneous → ∀ (θ : A → (∀ i, G i) → H),
        (∀ a, IsMultilinearOn (W₂.zeroSet ∩ α₂.zeroSet a) (θ a)) →
        ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ j, IsMultilinearOn W₂.zeroSet (ψ j)) →
        (∀ a : Fin (2 * 8) → A, altSum a = 0 →
          ∃ j, ∀ z ∈ W₂.zeroSet, (∀ i, z ∈ α₂.zeroSet (a i)) → altMap θ a z - ψ j z = 0) →
        ∃ (c₃ : ℝ) (S : Submodule (ZMod p) A) (s₄ : ℕ) (W₄ : MixedLinearMap p G s₄) (r₄ : ℕ)
          (α₄ : LinSys p A G r₄) (θ' : A → (∀ i, G i) → H),
          0 < c₃ ∧ c₃ ≤ 1 ∧ W₄.IsHomogeneous ∧ W₄.zeroSet ⊆ W₂.zeroSet ∧ (∀ a, α₄.zeroSet a ⊆ α₂.zeroSet a) ∧
          (∀ a ∈ S, IsMultilinearOn (W₄.zeroSet ∩ α₂.zeroSet a) (θ' a)) ∧
          (∀ a ∈ S, c₃ * (Fintype.card A : ℝ) ^ 3 ≤ ((Finset.univ.filter fun τ : Fin 3 → A =>
            ph4m_good2 W₄.zeroSet α₂ α₄ θ (θ' a) a τ).card : ℝ)) ∧
          (∀ a : Fin 4 → A, (∀ i, a i ∈ S) → altSum a = 0 →
            ∀ z ∈ W₄.zeroSet, (∀ i, z ∈ α₄.zeroSet (a i)) → altMap θ' a z = 0) ∧
          ((Module.finrank (ZMod p) (A ⧸ S) : ℝ) + s₄ + r₄) + Real.log c₃⁻¹ ≤
            K * ((s₂ : ℝ) + r₂ + 1 + Nat.log 2 m) ^ B := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨K₃, h3⟩ := ph4step3 k
  obtain ⟨K', B', h3p⟩ := h3 p
  obtain ⟨C₁, C₂, D₄, K₄, B₄, hC₁, hC₂, hD₄, hK₄, hB₄, h4⟩ := ph4step4 k hk p
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4m_poly34 C₁ C₂ D₄ K₄ B₄ (Real.log p) hC₁ hC₂ hD₄ hK₄ hB₄
    (Real.log_nonneg hp1) K₃ K' B'
  refine ⟨K, B, hK, hB, ?_⟩
  intro G _ _ _ H _ _ A _ _ _ s₂ r₂ W₂ α₂ hW₂ θ hθ m ψ hψ hyp
  -- padding to equal codimensions
  obtain ⟨W₂p, hW₂ph, hW₂pz⟩ := ph4t_pad_ml W₂ hW₂ (Nat.le_add_right s₂ r₂)
  obtain ⟨α₂p, hα₂p⟩ := ph4t_pad_ls α₂ (Nat.le_add_left r₂ s₂)
  -- `ph4step3`
  obtain ⟨X₃, t, Z, hZ, ht, hZW, hXcard, hresp⟩ := h3p (Fin k) (Fintype.card_fin k) G H A W₂p α₂p hW₂ph θ m 8 ψ
    (fun x => by rw [hW₂pz, hα₂p]; exact hθ x) (fun j => by rw [hW₂pz]; exact hψ j)
    (fun x hx => by
      obtain ⟨j, hj⟩ := hyp x hx
      exact ⟨j, fun y hy hyx => hj y (hW₂pz ▸ hy) (fun i => by have := hyx i; rwa [hα₂p] at this)⟩)
  -- the density of `X₃`
  obtain ⟨cX, hcXdef⟩ : ∃ cX : ℝ, cX = ((p : ℝ) ^ (K₃ * (Nat.log 2 m + (s₂ + r₂) + 1) ^ 2))⁻¹ := ⟨_, rfl⟩
  have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ (K₃ * (Nat.log 2 m + (s₂ + r₂) + 1) ^ 2) := one_le_pow₀ hp1
  have hcX0 : 0 < cX := by rw [hcXdef]; positivity
  have hcX1 : cX ≤ 1 := by rw [hcXdef]; exact inv_le_one_of_one_le₀ hpow1
  rw [← hcXdef] at hXcard
  -- `ph4step4` for the system on `Z`
  obtain ⟨Zp, hZph, hZpz⟩ := ph4t_pad_ml Z hZ (Nat.le_add_right t (s₂ + r₂))
  obtain ⟨α₂q, hα₂q⟩ := ph4t_pad_ls α₂ (show r₂ ≤ t + (s₂ + r₂) by omega)
  have hZW₂ : Z.zeroSet ⊆ W₂.zeroSet := hW₂pz ▸ hZW
  obtain ⟨S, hS, s₄, W₄, r₄, α₄, θ', hW₄, hW₄Z, hα₄, hs₄, hr₄, hml, hgood, hquad⟩ :=
    h4 G H A (t + (s₂ + r₂)) Zp α₂q hZph θ
      (fun x => (hθ x).mono (by rw [hZpz, hα₂q]; exact Set.inter_subset_inter_left _ hZW₂)) X₃ cX hcX0 hXcard
      (fun x hx hadd y hy hyx => hresp x hx hadd y (hZpz ▸ hy) (fun i => by
        have := hyx i
        rw [hα₂q] at this
        rwa [hα₂p]))
  have hc₃ := ph4t_pow_mem hcX0 hcX1 hD₄.le
  refine ⟨(cX / 2) ^ D₄, S, s₄, W₄, r₄, α₄, θ', hc₃.1, hc₃.2, hW₄, ?_, ?_, ?_, ?_, hquad, ?_⟩
  · exact fun z hz => hZW₂ (hZpz ▸ hW₄Z hz)
  · intro a z hz
    have := hα₄ a hz
    rwa [hα₂q] at this
  · intro a ha
    have := hml a ha
    rwa [hα₂q] at this
  · intro a ha
    refine (hgood a ha).trans (ph4x_card_filter_mono fun τ hτ z hz hza hzτ => ?_)
    exact hτ.2 z hz (by rw [hα₂q]; exact hza) hzτ
  · -- the bound
    have hLX : Real.log (2 / cX) = Real.log 2 +
        ((K₃ * (Nat.log 2 m + (s₂ + r₂) + 1) ^ 2 : ℕ) : ℝ) * Real.log p := by
      rw [hcXdef, div_inv_eq_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hLX0 : 0 ≤ Real.log (2 / cX) :=
      Real.log_nonneg ((one_le_div hcX0).2 (hcX1.trans one_le_two))
    have h := hKB s₂ r₂ (Nat.log 2 m) t s₄ r₄ (Module.finrank (ZMod p) (A ⧸ S)) (Real.log (2 / cX)) hLX0
      (by rw [hLX]; linarith) ht hS hs₄ hr₄
    rw [ph4t_log_inv_pow hcX0]
    exact h

end RestrictedAPInverse.Mil26F
