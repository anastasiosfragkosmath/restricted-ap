module

public import RestrictedAPInverse.Mil26F.Phase4RBRMain

/-!
# [Mil26] Phase 4, `phase4mainres`: steps 1 and 2 of the chain

Part of the chain in the proof of `phase4mainres` (arXiv:2609.33733v2/multihom2.tex L1975): "Apply Proposition `ph4step1` with
`d = 32` to get all additive 64-tuples variety-respected up to error functions, then Proposition `rob-bog-ruzsa-step2` with
its parameter `d` chosen to be 8, resulting in additive 16-tuples being variety-respected up to error functions in a system
of maps indexed by a full subspace". The variety and the system of `ph4step1` are padded to equal codimensions.

* `ph4m_poly12`: the codimension bounds.
* `ph4m_steps12`: the subspace `U`, the maps `θ_a` (`a ∈ U`), the error maps `ψ_1, …, ψ_m` with `1 ≤ m ≤ (2/c)^{D₁}`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

/-- The codimension bounds of steps 1 and 2. -/
lemma ph4m_poly12 (K₁ B₁ K₂ B₂ D₁ : ℝ) (hK₁ : 0 < K₁) (hB₁ : 0 < B₁) (hK₂ : 0 < K₂) (hB₂ : 0 < B₂)
    (hD₁ : 0 < D₁) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ (r s₁ r₁ s₂ r₂ : ℕ) (L L₂ : ℝ), 0 ≤ L → 0 ≤ L₂ → L₂ ≤ (2 * D₁ + 1) * L →
      (s₁ : ℝ) ≤ K₁ * ((r : ℝ) + 1 + L) ^ B₁ → (r₁ : ℝ) ≤ K₁ * ((r : ℝ) + 1 + L) ^ B₁ →
      (s₂ : ℝ) ≤ K₂ * (((s₁ + r₁ : ℕ) : ℝ) + 1 + L₂) ^ B₂ →
      (r₂ : ℝ) ≤ K₂ * (((s₁ + r₁ : ℕ) : ℝ) + 1 + L₂) ^ B₂ →
      (s₂ : ℝ) ≤ K * ((r : ℝ) + 1 + L) ^ B ∧ (r₂ : ℝ) ≤ K * ((r : ℝ) + 1 + L) ^ B := by
  obtain ⟨f₁, hP1, hf1⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₁ * x ^ B₁ :=
    ⟨_, ph4t_poly_rpow ph4t_poly_id (fun x hx => by linarith) K₁ B₁ hK₁.le hB₁, fun _ => rfl⟩
  have hf1n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₁ x := fun x hx => by
    have : (0 : ℝ) ≤ x := by linarith
    rw [hf1]; positivity
  obtain ⟨K, B, hK, hB, hKB⟩ : Ph4Poly (fun x => K₂ * (2 * f₁ x + (2 * D₁ + 2) * x) ^ B₂) :=
    ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_mul hP1 2 (by norm_num))
      (ph4t_poly_mul ph4t_poly_id (2 * D₁ + 2) (by positivity)))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        have := hf1n x hx
        positivity) K₂ B₂ hK₂.le hB₂
  refine ⟨K, B, hK, hB, ?_⟩
  intro r s₁ r₁ s₂ r₂ L L₂ hL hL₂0 hL₂ hs₁ hr₁ hs₂ hr₂
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r : ℝ) + 1 + L := ⟨_, rfl⟩
  rw [← hx] at hs₁ hr₁ ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hLx : L ≤ x := by rw [hx]; linarith
  have hKx := hKB x hx1
  dsimp only at hKx
  rw [← hf1] at hs₁ hr₁
  have hin : ((s₁ + r₁ : ℕ) : ℝ) + 1 + L₂ ≤ 2 * f₁ x + (2 * D₁ + 2) * x := by
    push_cast
    have hm := mul_le_mul_of_nonneg_left hLx (show (0 : ℝ) ≤ 2 * D₁ + 1 by positivity)
    have e : (2 * D₁ + 2) * x = (2 * D₁ + 1) * x + x := by ring
    rw [e]
    linarith
  have hin0 : (0 : ℝ) ≤ ((s₁ + r₁ : ℕ) : ℝ) + 1 + L₂ := by positivity
  exact ⟨(ph4x_bd hK₂.le hB₂.le hin0 hin hs₂).trans hKx, (ph4x_bd hK₂.le hB₂.le hin0 hin hr₂).trans hKx⟩

/-- `0 ≤ log (2m/c₁) ≤ (2 D₁ + 1) log (2/c)` for `c₁ = (c/2)^{D₁}` and `1 ≤ m ≤ (2/c)^{D₁}`. -/
lemma ph4m_log12 {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {D₁ : ℝ} (hD₁ : 0 < D₁) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ (2 / c) ^ D₁) :
    0 ≤ Real.log (2 * m / (c / 2) ^ D₁) ∧ Real.log (2 * m / (c / 2) ^ D₁) ≤ (2 * D₁ + 1) * Real.log (2 / c) := by
  have hc₁ := ph4t_pow_mem hc hc1 hD₁.le
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have h2c : (0 : ℝ) < 2 / c := by positivity
  have e : 2 * (m : ℝ) / (c / 2) ^ D₁ = m * (2 / (c / 2) ^ D₁) := by ring
  have h2 : (0 : ℝ) < 2 / (c / 2) ^ D₁ := div_pos two_pos hc₁.1
  have hlm : Real.log m ≤ D₁ * Real.log (2 / c) := by
    have := Real.log_le_log hm0 hm
    rwa [Real.log_rpow h2c] at this
  have hl2 := ph4x_log_dens hc hc1 D₁
  have hl20 : 0 ≤ Real.log (2 / (c / 2) ^ D₁) :=
    Real.log_nonneg ((one_le_div hc₁.1).2 (hc₁.2.trans one_le_two))
  rw [e, Real.log_mul hm0.ne' h2.ne']
  exact ⟨add_nonneg (Real.log_nonneg hmR) hl20, by linarith⟩

open Classical in
/-- **Steps 1 and 2 of the chain** ([Mil26] L1975): `ph4step1` (`d = 32`) and `rob-bog-ruzsa-step2` (`d = 8`). From a system
`(φ_x : W ∩ V_x → H)` with `c |G_0|³` variety-respected additive quadruples in `X`: a subspace `U` of codimension
`≤ qpUpper C₁ C₂ ((c/2)^{D₁})`, a homogeneous variety `W₂ ⊆ W` and a linear system `(V'_x)`, `V'_x ⊆ V_x`, of codimension
`≤ K (r + 1 + log (2/c))^B`, `X' ⊆ X`, error maps `ψ_1, …, ψ_m` on `W₂` with `1 ≤ m ≤ (2/c)^{D₁}`, maps `θ_a`
multilinear on `W₂ ∩ V'_a` (`a ∈ U`) with at least `((c/2)^{D₁}/(2m))^{D₂} |G_0|³` good triples in `X'`, and every
additive `16`-tuple in `U` respected up to the `ψ_j` on `W₂ ∩ ⋂ V'_{a_i}`. -/
theorem ph4m_steps12 (k : ℕ) (hk : 0 < k) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ C₁ C₂ D₂ K B : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < D₂ ∧ 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r), W.IsHomogeneous →
        ∀ (Φ : G₀ → MMMap p G H (r + r)), (∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c ≤ 1 →
          c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun y : Fin 4 → G₀ =>
            (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ) →
          ∃ (U : Submodule (ZMod p) G₀) (s₂ : ℕ) (W₂ : MixedLinearMap p G s₂) (r₂ : ℕ) (α₂ : LinSys p G₀ G r₂)
            (θ : G₀ → (∀ i, G i) → H) (X' : Finset G₀) (m : ℕ) (ψ : Fin m → (∀ i, G i) → H),
            (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ ((c / 2) ^ D₁) ∧
            W₂.IsHomogeneous ∧ W₂.zeroSet ⊆ W.zeroSet ∧ (∀ a, α₂.zeroSet a ⊆ α.zeroSet a) ∧
            (s₂ : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            (r₂ : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            X' ⊆ X ∧ 1 ≤ m ∧ (m : ℝ) ≤ (2 / c) ^ D₁ ∧ (∀ j, IsMultilinearOn W₂.zeroSet (ψ j)) ∧
            (∀ a ∈ U, IsMultilinearOn (W₂.zeroSet ∩ α₂.zeroSet a) (θ a)) ∧
            (∀ a ∈ U, ((c / 2) ^ D₁ / (2 * m)) ^ D₂ * (Fintype.card G₀ : ℝ) ^ 3 ≤
              ((Finset.univ.filter fun τ : Fin 3 → G₀ =>
                ph4r_good W₂.zeroSet α₂ α₂ (fun a => (Φ a).toFun) X' (θ a) a τ).card : ℝ)) ∧
            ∀ a : Fin (2 * 8) → G₀, (∀ i, a i ∈ U) → altSum a = 0 →
              ∃ j, ∀ z ∈ W₂.zeroSet, (∀ i, z ∈ α₂.zeroSet (a i)) → altMap θ a z - ψ j z = 0 := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨D₁, hD₁, h1⟩ := ph4step1 k hk 32
  refine ⟨D₁, hD₁, fun p _ => ?_⟩
  obtain ⟨K₁, B₁, hK₁, hB₁, h1p⟩ := h1 p
  obtain ⟨C₁, C₂, D₂, K₂, B₂, hC₁, hC₂, hD₂, hK₂, hB₂, h2⟩ := rob_bog_ruzsa_step2 k hk 8 (by norm_num) p
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4m_poly12 K₁ B₁ K₂ B₂ D₁ hK₁ hB₁ hK₂ hB₂ hD₁
  refine ⟨C₁, C₂, D₂, K, B, hC₁, hC₂, hD₂, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW Φ hdom X c hc hc1 hlarge
  obtain ⟨s₁, W₁, r₁, α₁, X', m, ψ, hW₁, hW₁W, hα₁, hs₁, hr₁, hX'X, hX'card, hm, hψ, hresp⟩ :=
    h1p G H G₀ W α hW Φ hdom X c hc hc1 hlarge
  obtain ⟨φ, hφdef⟩ : ∃ φ : G₀ → (∀ i, G i) → H, φ = fun a => (Φ a).toFun := ⟨_, rfl⟩
  rw [← hφdef] at hresp ⊢
  have hφW : ∀ a, IsMultilinearOn (W.zeroSet ∩ α.zeroSet a) (φ a) := by
    intro a
    have := (Φ a).isMultilinearOn
    rw [hdom a] at this
    rw [hφdef]
    exact this
  obtain ⟨W₁p, hW₁ph, hW₁pz⟩ := ph4t_pad_ml W₁ hW₁ (Nat.le_add_right s₁ r₁)
  obtain ⟨α₁p, hα₁p⟩ := ph4t_pad_ls α₁ (Nat.le_add_left r₁ s₁)
  have hc₁ := ph4t_pow_mem hc hc1 hD₁.le
  obtain ⟨U, hU, s₂, W₂, r₂, α₂, θ, hW₂, hW₂W, hα₂, hs₂, hr₂, hml, hgood, hfin⟩ :=
    h2 G H G₀ (s₁ + r₁) W₁p α₁p hW₁ph φ
      (fun x => (hφW x).mono (by
        rw [hW₁pz, hα₁p]
        exact fun z hz => ⟨hW₁W hz.1, hα₁ x hz.2⟩)) X' _ hc₁.1 hX'card m ψ
      (fun j => by rw [hW₁pz]; exact hψ j)
      (fun x hx hadd => by
        obtain ⟨j, hj⟩ := hresp x hx hadd
        exact ⟨j, fun y hy hyx => hj y (hW₁pz ▸ hy) (fun i => by have := hyx i; rwa [hα₁p] at this)⟩)
  have hW₂W₁ : W₂.zeroSet ⊆ W₁.zeroSet := hW₁pz ▸ hW₂W
  have hα₂α₁ : ∀ a, α₂.zeroSet a ⊆ α₁.zeroSet a := fun a z hz => by
    have := hα₂ a hz
    rwa [hα₁p] at this
  have hm1 : 1 ≤ m := by
    obtain ⟨j, -⟩ := hfin (fun _ => 0) (fun _ => U.zero_mem) (by simp [altSum])
    exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0
  obtain ⟨hL₂0, hL₂⟩ := ph4m_log12 hc hc1 hD₁ hm1 hm
  have h2c : (1 : ℝ) ≤ 2 / c := (one_le_div hc).2 (hc1.trans one_le_two)
  obtain ⟨hbs, hbr⟩ := hKB r s₁ r₁ s₂ r₂ (Real.log (2 / c)) _ (Real.log_nonneg h2c) hL₂0 hL₂ hs₁ hr₁ hs₂ hr₂
  refine ⟨U, s₂, W₂, r₂, α₂, θ, X', m, ψ, hU, hW₂, fun z hz => hW₁W (hW₂W₁ hz),
    fun a z hz => hα₁ a (hα₂α₁ a hz), hbs, hbr, hX'X, hm1, hm, fun j => (hψ j).mono hW₂W₁, ?_, ?_, hfin⟩
  · intro a ha
    refine (hml a ha).mono fun z hz => ⟨hz.1, ?_⟩
    rw [hα₁p]
    exact hα₂α₁ a hz.2
  · intro a ha
    refine (hgood a ha).trans (ph4x_card_filter_mono fun τ hτ => ⟨hτ.1, fun z hz hza hzτ => ?_⟩)
    exact hτ.2 z hz (by rw [hα₁p]; exact hα₂α₁ a hza) hzτ

end RestrictedAPInverse.Mil26F
