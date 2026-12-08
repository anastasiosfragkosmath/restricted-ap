module

public import RestrictedAPInverse.Mil26F.Phase4RBRTheta
public import RestrictedAPInverse.Mil26E.LinSysVanishMain

/-!
# [Mil26] Robust Bogolyubov-Ruzsa step 2: the conclusion, in block form

The conclusion of `rob-bog-ruzsa-step2` (arXiv:2609.33733v2/multihom2.tex L1871-L1873) and the proposition
`Mil26.rob-bog-ruzsa-step2` (L1823-L1829) in a block form (`ph4r_core`, an internal statement): the hypothesis
`functionalrespcon-br2` is taken for additive `8`-tuples (`h8`; the printed hypothesis is for `8d`-tuples and
the proof first uses `8`-tuples) and for the `8d`-tuples made of `2d` blocks
`(x_{i,1}, x_{i,2}, x_{i,3}, x_{i,1} + x_{i,2} - x_{i,3} - a_i)` with the signs of L1871 (`hblk`). Both follow from the
printed hypothesis (by padding and by listing the blocks).

* `ph4r_logs`, `ph4r_poly`: arithmetic of the densities and of the codimension bounds.
* `ph4r_pigeon`: the pigeonhole on the error index.
* `ph4r_core`: the subspace `U`, the variety `W'`, the system `(V'_x)`, the maps `θ_a` and the respectedness of additive
  tuples in `U` up to the same error maps.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

/-- The densities of the proof of `rob-bog-ruzsa-step2`: `ρ = c/(2m)`, `κ = ρ^{C₄}`, `δ = (κ/2)^E`, `δ^n/m`. -/
lemma ph4r_logs {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {m : ℕ} (hm : 1 ≤ m) {C₄ : ℝ} (hC₄ : 0 < C₄) (E n : ℕ) :
    0 < (c / (2 * m)) ^ C₄ ∧ (c / (2 * m)) ^ C₄ ≤ 1 ∧ 0 < ((c / (2 * m)) ^ C₄ / 2) ^ E ∧
    (0 < (((c / (2 * m)) ^ C₄ / 2) ^ E) ^ n / m ∧ (((c / (2 * m)) ^ C₄ / 2) ^ E) ^ n / m ≤ 1) ∧
    0 ≤ Real.log (2 * m / c) ∧
    Real.log ((c / (2 * m)) ^ C₄)⁻¹ = C₄ * Real.log (2 * m / c) ∧
    0 ≤ Real.log ((((c / (2 * m)) ^ C₄ / 2) ^ E) ^ n / m)⁻¹ ∧
    Real.log ((((c / (2 * m)) ^ C₄ / 2) ^ E) ^ n / m)⁻¹ ≤ ((n : ℝ) * E * (C₄ + 1) + 1) * Real.log (2 * m / c) ∧
    (c / (2 * m)) ^ ((C₄ + 1) * E + 1) ≤ ((c / (2 * m)) ^ C₄ / 2) ^ E := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = c / (2 * m) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hinv : 2 * (m : ℝ) / c = ρ⁻¹ := by rw [hρ, inv_div]
  rw [← hρ, hinv]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ρ ^ C₄ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact Real.rpow_pos_of_pos hρ0 _
  have hκ1 : κ ≤ 1 := by rw [hκ]; exact Real.rpow_le_one hρ0.le (by linarith) hC₄.le
  rw [← hκ]
  have hδ0 : 0 < (κ / 2) ^ E := by positivity
  have hδ1 : (κ / 2) ^ E ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hδn1 : ((κ / 2) ^ E) ^ n ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hL : Real.log ρ⁻¹ = - Real.log ρ := Real.log_inv ρ
  have hlog2 : Real.log 2 ≤ - Real.log ρ := by
    rw [← Real.log_inv]
    refine Real.log_le_log (by norm_num) ?_
    rw [le_inv_comm₀ (by norm_num) hρ0]
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogm : Real.log m ≤ - Real.log ρ := by
    rw [← Real.log_inv]
    refine Real.log_le_log hm0 ?_
    rw [← hinv, le_div_iff₀ hc]
    nlinarith
  have hlogm' : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlκ : Real.log κ = C₄ * Real.log ρ := by rw [hκ, Real.log_rpow hρ0]
  have hlf : Real.log (((κ / 2) ^ E) ^ n / m)⁻¹ =
      (n : ℝ) * E * (- (C₄ * Real.log ρ) + Real.log 2) + Real.log m := by
    rw [Real.log_inv, Real.log_div (by positivity) hm0.ne', Real.log_pow, Real.log_pow,
      Real.log_div hκ0.ne' (by norm_num), hlκ]
    ring
  have hnE : (0 : ℝ) ≤ (n : ℝ) * E := by positivity
  have hCL : 0 ≤ - (C₄ * Real.log ρ) := by nlinarith
  refine ⟨hκ0, hκ1, hδ0, ⟨by positivity, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hm0]
    linarith
  · rw [hL]; linarith
  · rw [Real.log_inv, hlκ, hL]; ring
  · rw [hlf]
    have := mul_nonneg hnE (add_nonneg hCL hlog2')
    linarith
  · rw [hlf, hL]
    have h1 := mul_le_mul_of_nonneg_left
      (show - (C₄ * Real.log ρ) + Real.log 2 ≤ (C₄ + 1) * (- Real.log ρ) by nlinarith) hnE
    nlinarith
  · have e : ρ ^ ((C₄ + 1) * E + 1) = (ρ ^ (C₄ + 1)) ^ E * ρ := by
      rw [Real.rpow_add hρ0, Real.rpow_one, Real.rpow_mul hρ0.le, Real.rpow_natCast]
    rw [e]
    have h1 : ρ ^ (C₄ + 1) ≤ κ / 2 := by
      rw [Real.rpow_add hρ0, Real.rpow_one, ← hκ]
      nlinarith
    have h2 : (ρ ^ (C₄ + 1)) ^ E ≤ (κ / 2) ^ E :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos hρ0 _).le h1 E
    have h3 : 0 ≤ (ρ ^ (C₄ + 1)) ^ E := by positivity
    nlinarith

/-- The codimension bounds of the proof of `rob-bog-ruzsa-step2`. -/
lemma ph4r_poly (K₁ B₁ Cv Dv C₄ : ℝ) (hK₁ : 0 < K₁) (hB₁ : 0 < B₁) (hCv : 0 < Cv) (hDv : 0 < Dv) (hC₄ : 0 < C₄)
    (E n : ℕ) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ (r t r' t₂ : ℕ) (Lg lκ Lf : ℝ), 0 ≤ Lg → lκ = C₄ * Lg → 0 ≤ Lf →
      Lf ≤ ((n : ℝ) * E * (C₄ + 1) + 1) * Lg →
      (t : ℝ) ≤ K₁ * ((r : ℝ) + ((r + r : ℕ) : ℝ) + 1 + lκ + lκ) ^ B₁ →
      (r' : ℝ) ≤ K₁ * ((r : ℝ) + ((r + r : ℕ) : ℝ) + 1 + lκ + lκ) ^ B₁ →
      (t₂ : ℝ) ≤ Cv * (((n * (3 * r') : ℕ) : ℝ) + ((r + t + n * r' : ℕ) : ℝ) + Real.log (Real.exp Lf)) ^ Dv →
      ((r + t + t₂ : ℕ) : ℝ) ≤ K * ((r : ℝ) + 1 + Lg) ^ B ∧ (r' : ℝ) ≤ K * ((r : ℝ) + 1 + Lg) ^ B := by
  obtain ⟨f₁, hP1, hf1⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₁ * ((3 + 2 * C₄) * x) ^ B₁ :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_mul ph4t_poly_id (3 + 2 * C₄) (by positivity))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        positivity) K₁ B₁ hK₁.le hB₁, fun _ => rfl⟩
  have hf1n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₁ x := fun x hx => by
    have : (0 : ℝ) ≤ x := by linarith
    rw [hf1]; positivity
  obtain ⟨f₂, hP2, hf2⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x =
      Cv * ((4 * (n : ℝ) + 1) * f₁ x + ((n : ℝ) * E * (C₄ + 1) + 2) * x) ^ Dv :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_mul hP1 (4 * (n : ℝ) + 1) (by positivity))
        (ph4t_poly_mul ph4t_poly_id ((n : ℝ) * E * (C₄ + 1) + 2) (by positivity)))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        have := hf1n x hx
        positivity) Cv Dv hCv.le hDv, fun _ => rfl⟩
  have hf2n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₂ x := fun x hx => by
    have h0 : (0 : ℝ) ≤ x := by linarith
    have := hf1n x hx
    rw [hf2]; positivity
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4t_poly_add (ph4t_poly_add ph4t_poly_id hP1) hP2
  refine ⟨K, B, hK, hB, ?_⟩
  intro r t r' t₂ Lg lκ Lf hLg hlκ hLf0 hLf ht hr' ht₂
  subst hlκ
  rw [Real.log_exp] at ht₂
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r : ℝ) + 1 + Lg := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hLx : Lg ≤ x := by rw [hx]; linarith
  have hrx : (r : ℝ) + 1 ≤ x := by rw [hx]; linarith
  have hKx := hKB x hx1
  dsimp only at hKx
  have h1n := hf1n x hx1
  have h2n := hf2n x hx1
  have hin : (r : ℝ) + ((r + r : ℕ) : ℝ) + 1 + C₄ * Lg + C₄ * Lg ≤ (3 + 2 * C₄) * x := by
    push_cast
    have hm := mul_le_mul_of_nonneg_left hLx hC₄.le
    have e : (3 + 2 * C₄) * x = 3 * x + 2 * (C₄ * x) := by ring
    rw [e]
    linarith
  have hin' : (0 : ℝ) ≤ (r : ℝ) + ((r + r : ℕ) : ℝ) + 1 + C₄ * Lg + C₄ * Lg := by positivity
  have ht' : (t : ℝ) ≤ f₁ x := by rw [hf1]; exact ph4x_bd hK₁.le hB₁.le hin' hin ht
  have hr'' : (r' : ℝ) ≤ f₁ x := by rw [hf1]; exact ph4x_bd hK₁.le hB₁.le hin' hin hr'
  have ht₂' : (t₂ : ℝ) ≤ f₂ x := by
    rw [hf2]
    refine ph4x_bd hCv.le hDv.le (by positivity) ?_ ht₂
    push_cast
    have hm1 := mul_le_mul_of_nonneg_left hLx
      (show (0 : ℝ) ≤ (n : ℝ) * E * (C₄ + 1) + 1 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hr'' hn0
    have e1 : (4 * (n : ℝ) + 1) * f₁ x = 3 * ((n : ℝ) * f₁ x) + (n : ℝ) * f₁ x + f₁ x := by ring
    have e2 : ((n : ℝ) * E * (C₄ + 1) + 2) * x = ((n : ℝ) * E * (C₄ + 1) + 1) * x + x := by ring
    have e3 : (n : ℝ) * (3 * (r' : ℝ)) = 3 * ((n : ℝ) * r') := by ring
    rw [e1, e2, e3]
    linarith
  constructor
  · push_cast
    linarith
  · linarith

/-- The pigeonhole on the error index ([Mil26] L1841, L1871). -/
lemma ph4r_pigeon {α : Type*} (S : Finset α) (m : ℕ) (hm : 0 < m) (P : Fin m → α → Prop)
    [∀ j a, Decidable (P j a)] (h : ∀ a ∈ S, ∃ j, P j a) :
    ∃ j, (S.card : ℝ) / m ≤ ((S.filter (P j)).card : ℝ) := by
  classical
  have hsub : S ⊆ Finset.univ.biUnion fun j : Fin m => S.filter (P j) := by
    intro a ha
    obtain ⟨j, hj⟩ := h a ha
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨ha, hj⟩⟩
  have hsum : (S.card : ℝ) ≤ ∑ j : Fin m, ((S.filter (P j)).card : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast this
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin m)))
    (f := fun _ => (S.card : ℝ) / m) (g := fun j => ((S.filter (P j)).card : ℝ))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (by positivity)]
      exact hsum)
  exact ⟨j, hj⟩

open Classical in
/-- **`Mil26.rob-bog-ruzsa-step2`, block form** ([Mil26] L1823-L1829, L1871-L1873). See the module docstring. `n` is the
length `2d` of the tuples in the conclusion. Constants `C₁, C₂` (codimension of `U`, as in `Mil26.rbrlemma`), `D`, `K`, `B`
depend on `k, p, n`. -/
theorem ph4r_core (k : ℕ) (hk : 0 < k) (n : ℕ) (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ D K B : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < D ∧ 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (r : ℕ) (W : MixedLinearMap p G r)
        (α : LinSys p G₀ G r), W.IsHomogeneous → ∀ (φ : G₀ → (∀ i, G i) → H),
        (∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c * (Fintype.card G₀ : ℝ) ≤ X.card →
        ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ j, IsMultilinearOn W.zeroSet (ψ j)) →
        (∀ z : Fin 8 → G₀, (∀ i, z i ∈ X) → IsAdditiveTuple z → ∃ j, ph4r_resp W.zeroSet α φ (ψ j) z) →
        (∀ (a : Fin n → G₀) (τ : Fin n → Fin 3 → G₀), (∀ i, ph4r_rep X (a i) (τ i)) → altSum a = 0 →
          ∃ j, ∀ y ∈ W.zeroSet, (∀ i l, y ∈ α.zeroSet (τ i l)) → (∀ i, y ∈ α.zeroSet (a i)) →
            (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • ph4r_quad φ (τ i) (a i) y) - ψ j y = 0) →
        ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ c ∧
          ∃ (s : ℕ) (W' : MixedLinearMap p G s) (r' : ℕ) (α' : LinSys p G₀ G r') (θ : G₀ → (∀ i, G i) → H),
            W'.IsHomogeneous ∧ W'.zeroSet ⊆ W.zeroSet ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
            (s : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 * m / c)) ^ B ∧
            (r' : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 * m / c)) ^ B ∧
            (∀ a ∈ U, IsMultilinearOn (W'.zeroSet ∩ α.zeroSet a) (θ a)) ∧
            (∀ a ∈ U, (c / (2 * m)) ^ D * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun τ : Fin 3 → G₀ =>
              ph4r_good W'.zeroSet α α' φ X (θ a) a τ).card : ℝ)) ∧
            ∀ a : Fin n → G₀, (∀ i, a i ∈ U) → altSum a = 0 →
              ∃ j, ∀ z ∈ W'.zeroSet, (∀ i, z ∈ α'.zeroSet (a i)) → altMap θ a z - ψ j z = 0 := by
  obtain ⟨C₁, C₂, C₄, hC₁, hC₂, hC₄, E, K₁, B₁, hK₁, hB₁, hth⟩ := ph4r_theta k hk p
  obtain ⟨Cv, Dv, hCv, hDv, hv⟩ := lin_sys_vanishing (Fin k) p
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4r_poly K₁ B₁ Cv Dv C₄ hK₁ hB₁ hCv hDv hC₄ E n
  refine ⟨C₁, C₂, (C₄ + 1) * E + 1, K, B, hC₁, hC₂, by positivity, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW φ hφ X c hc hX m ψ hψ h8 hblk
  have hN0 : (0 : ℝ) < (Fintype.card G₀ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hc1 : c ≤ 1 := by
    have h2 : (X.card : ℝ) ≤ Fintype.card G₀ := Nat.cast_le.2 (Finset.card_le_univ X)
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hm : 1 ≤ m := by
    have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le (mul_pos hc hN0) hX
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hXpos)
    obtain ⟨j, -⟩ := h8 (fun _ => x₀) (fun _ => hx₀) (altSum_const x₀)
    exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0
  obtain ⟨hκ0, hκ1, hδ0, ⟨hcf0, hcf1⟩, hLg0, hlκ, hLf0, hLf, hρD⟩ := ph4r_logs hc hc1 hm hC₄ E n
  obtain ⟨t, Z, r', β, hZ, ht, hr', hβα, hW'⟩ := hth G H G₀ r α _ hκ0 hκ1
  obtain ⟨U, hU, θ, hθ⟩ := hW' W hW φ hφ X c hc hX m ψ rfl h8
  obtain ⟨t₂, Z₂, hZ₂, ht₂, hvan⟩ := hv G (Fin n → Fin 3 → G₀) (n * (3 * r')) ((β.tuple 3).tuple n)
    (r + t + n * r') _ hcf0 hcf1
  have hexp : Real.log ((((c / (2 * m)) ^ C₄ / 2) ^ E) ^ n / m)⁻¹ =
      Real.log (Real.exp (Real.log ((((c / (2 * m)) ^ C₄ / 2) ^ E) ^ n / m)⁻¹)) := (Real.log_exp _).symm
  rw [hexp] at ht₂
  obtain ⟨hbs, hbr⟩ := hKB r t r' t₂ _ _ _ hLg0 hlκ hLf0 hLf ht hr' ht₂
  have hWZ : (W.append Z).zeroSet = W.zeroSet ∩ Z.zeroSet := MixedLinearMap.zeroSet_append _ _
  have hW'mem : ((W.append Z).append Z₂).zeroSet = (W.zeroSet ∩ Z.zeroSet) ∩ Z₂.zeroSet := by
    rw [MixedLinearMap.zeroSet_append, hWZ]
  refine ⟨U, hU, r + t + t₂, (W.append Z).append Z₂, r', β, θ,
    ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append hW hZ) hZ₂, ?_, hβα, hbs, hbr, ?_, ?_, ?_⟩
  · rw [hW'mem]; exact fun z hz => hz.1.1
  · intro a ha
    refine (hθ a ha).1.mono ?_
    rw [hW'mem]
    exact fun z hz => ⟨hz.1.1, hz.2⟩
  · intro a ha
    refine le_trans (mul_le_mul_of_nonneg_right hρD (pow_pos hN0 3).le) ((hθ a ha).2.trans ?_)
    refine ph4x_card_filter_mono fun τ hτ => ⟨hτ.1, fun z hz hza hzβ => ?_⟩
    rw [hW'mem] at hz
    exact hτ.2 z hz.1 hza hzβ
  · intro a haU hadd
    -- the good triples for each entry and their product
    let Γ : Fin n → Finset (Fin 3 → G₀) := fun i => Finset.univ.filter fun τ : Fin 3 → G₀ =>
      ph4r_good (W.zeroSet ∩ Z.zeroSet) α β φ X (θ (a i)) (a i) τ
    have hΓ : ∀ i (τ : Fin 3 → G₀), τ ∈ Γ i →
        ph4r_good (W.zeroSet ∩ Z.zeroSet) α β φ X (θ (a i)) (a i) τ := fun i τ hτ => (Finset.mem_filter.1 hτ).2
    have hΓcard : ∀ i, ((c / (2 * m)) ^ C₄ / 2) ^ E * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Γ i).card : ℝ) :=
      fun i => (hθ (a i) (haU i)).2
    have hPicard : (((c / (2 * m)) ^ C₄ / 2) ^ E * (Fintype.card G₀ : ℝ) ^ 3) ^ n ≤
        ((Fintype.piFinset Γ).card : ℝ) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      calc (((c / (2 * m)) ^ C₄ / 2) ^ E * (Fintype.card G₀ : ℝ) ^ 3) ^ n
          = ∏ _i : Fin n, (((c / (2 * m)) ^ C₄ / 2) ^ E * (Fintype.card G₀ : ℝ) ^ 3) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => (mul_pos hδ0 (pow_pos hN0 3)).le) (fun i _ => hΓcard i)
    obtain ⟨j, hj⟩ := ph4r_pigeon (Fintype.piFinset Γ) m hm
      (fun j τ => ∀ y ∈ W.zeroSet, (∀ i l, y ∈ α.zeroSet (τ i l)) → (∀ i, y ∈ α.zeroSet (a i)) →
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • ph4r_quad φ (τ i) (a i) y) - ψ j y = 0)
      (fun τ hτ => hblk a τ (fun i => (hΓ i (τ i) (Fintype.mem_piFinset.1 hτ i)).1) hadd)
    refine ⟨j, ?_⟩
    have hWa : ((W.append Z).append (linSysAt (β.tuple n) a)).IsHomogeneous :=
      ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append hW hZ) (isHomogeneous_linSysAt _ _)
    have hWamem : ∀ x, x ∈ ((W.append Z).append (linSysAt (β.tuple n) a)).zeroSet ↔
        (x ∈ W.zeroSet ∩ Z.zeroSet) ∧ ∀ i, x ∈ β.zeroSet (a i) := by
      intro x
      rw [ph4g_mem_appendTuple, hWZ]
    have hml : IsMultilinearOn ((W.append Z).append (linSysAt (β.tuple n) a)).zeroSet
        (fun z => altMap θ a z - ψ j z) := by
      refine mlonS_sub (ph4t_mlon_altMap θ a fun i => (hθ (a i) (haU i)).1.mono ?_) ((hψ j).mono ?_)
      · intro x hx
        rw [hWamem] at hx
        exact ⟨hx.1, hβα _ (hx.2 i)⟩
      · intro x hx
        rw [hWamem] at hx
        exact hx.1.1
    have hfin := hvan _ hWa H _ hml (by
      have hcardA : (Fintype.card (Fin n → Fin 3 → G₀) : ℝ) = ((Fintype.card G₀ : ℝ) ^ 3) ^ n := by
        simp
      rw [hcardA]
      have h1 : (((c / (2 * m)) ^ C₄ / 2) ^ E) ^ n / m * ((Fintype.card G₀ : ℝ) ^ 3) ^ n =
          (((c / (2 * m)) ^ C₄ / 2) ^ E * (Fintype.card G₀ : ℝ) ^ 3) ^ n / m := by
        rw [mul_pow]; ring
      rw [h1]
      refine (div_le_div_of_nonneg_right hPicard (Nat.cast_nonneg m)).trans (hj.trans ?_)
      refine Nat.cast_le.2 (Finset.card_le_card fun τ hτ => ?_)
      obtain ⟨hτPi, hτP⟩ := Finset.mem_filter.1 hτ
      refine ph4x_mem_filter_of (Finset.mem_univ _) fun x hx hxτ => ?_
      rw [hWamem] at hx
      have hxτ' : ∀ i l, x ∈ β.zeroSet (τ i l) := by
        intro i l
        rw [LinSys.mem_tuple_zeroSet] at hxτ
        have := hxτ i
        rw [LinSys.mem_tuple_zeroSet] at this
        exact this l
      have e : altMap θ a x = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • ph4r_quad φ (τ i) (a i) x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hΓ i (τ i) (Fintype.mem_piFinset.1 hτPi i)).2 x hx.1 (hβα _ (hx.2 i)) (hxτ' i)]
      show altMap θ a x - ψ j x = 0
      rw [e]
      exact hτP x hx.1.1 (fun i l => hβα _ (hxτ' i l)) (fun i => hβα _ (hx.2 i)))
    intro z hz hza
    rw [hW'mem] at hz
    exact hfin z ((hWamem z).2 ⟨hz.1, hza⟩) hz.2

end RestrictedAPInverse.Mil26F
