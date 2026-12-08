module

public import RestrictedAPInverse.Mil26F.Phase4RBRMain

/-!
# [Mil26] Phase 4: Proposition `ph4step4`, the final Bogolyubov-Ruzsa argument

Proposition `ph4step4` (arXiv:2609.33733v2/multihom2.tex L1964-L1968): "We simply need the special case of Proposition
`rob-bog-ruzsa-step2` when all `ψ_i` are zero maps" (L1962), i.e. `m = 1`, `ψ_1 = 0`, `8d = 16` (`d = 2`), with the
conclusion for additive quadruples (`2d = 4`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

open Classical in
/-- **`Mil26.ph4step4`** ([Mil26] L1964-L1968). Let `(φ_x : W ∩ V_x → H)` be a system of maps (`W` homogeneous of codimension
`r`, `V_x = α(x, ·)` a linear system of codimension `r`), `|X| ≥ c |G_0|` (the `c` of the printed conclusion, which the
printed statement does not introduce), and suppose that all additive `16`-tuples in `X` are variety-respected. Then there are
a subspace `U ≤ G_0` of codimension `≤ qpUpper C₁ C₂ c`, a homogeneous variety `W' ⊆ W` and a linear system `(V'_x)`,
`V'_x ⊆ V_x`, of codimension `≤ K (r + 1 + log (2/c))^B`, and maps `θ_a`, multilinear on `W' ∩ V_a` (`a ∈ U`), such that for
`a ∈ U` at least `(c/2)^D |G_0|³` triples of `T_a` satisfy
`θ_a = φ_{x_1} + φ_{x_2} - φ_{x_3} - φ_{x_1 + x_2 - x_3 - a}` on `W' ∩ V_a ∩ V'_{x_1} ∩ V'_{x_2} ∩ V'_{x_3}`, and for every additive
quadruple `a` in `U`, `∑ (-1)^i θ_{a_i} = 0` on `W' ∩ V'_{a_1} ∩ ⋯ ∩ V'_{a_4}`. -/
theorem ph4step4 (k : ℕ) (hk : 0 < k) (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ D K B : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < D ∧ 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (r : ℕ) (W : MixedLinearMap p G r)
        (α : LinSys p G₀ G r), W.IsHomogeneous → ∀ (φ : G₀ → (∀ i, G i) → H),
        (∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c * (Fintype.card G₀ : ℝ) ≤ X.card →
        (∀ x : Fin 16 → G₀, (∀ i, x i ∈ X) → IsAdditiveTuple x →
          ∀ y ∈ W.zeroSet, (∀ i, y ∈ α.zeroSet (x i)) → altMap φ x y = 0) →
        ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ c ∧
          ∃ (s : ℕ) (W' : MixedLinearMap p G s) (r' : ℕ) (α' : LinSys p G₀ G r') (θ : G₀ → (∀ i, G i) → H),
            W'.IsHomogeneous ∧ W'.zeroSet ⊆ W.zeroSet ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
            (s : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            (r' : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            (∀ a ∈ U, IsMultilinearOn (W'.zeroSet ∩ α.zeroSet a) (θ a)) ∧
            (∀ a ∈ U, (c / 2) ^ D * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun τ : Fin 3 → G₀ =>
              ph4r_good W'.zeroSet α α' φ X (θ a) a τ).card : ℝ)) ∧
            ∀ a : Fin 4 → G₀, (∀ i, a i ∈ U) → altSum a = 0 →
              ∀ z ∈ W'.zeroSet, (∀ i, z ∈ α'.zeroSet (a i)) → altMap θ a z = 0 := by
  obtain ⟨C₁, C₂, D, K, B, hC₁, hC₂, hD, hK, hB, h⟩ := rob_bog_ruzsa_step2 k hk 2 (by norm_num) p
  refine ⟨C₁, C₂, D, K, B, hC₁, hC₂, hD, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW φ hφ X c hc hX h16
  obtain ⟨U, hU, s, W', r', α', θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    h G H G₀ r W α hW φ hφ X c hc hX 1 (fun _ _ => 0) (fun j i y a b _ _ _ => by simp)
      (fun x hx hadd => ⟨0, fun y hy hyx => by rw [sub_zero]; exact h16 x hx hadd y hy hyx⟩)
  have e1 : (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 := by norm_num
  rw [e1] at h4 h5 h7
  refine ⟨U, hU, s, W', r', α', θ, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro a haU hadd z hz hza
  obtain ⟨j, hj⟩ := h8 a haU hadd
  have := hj z hz hza
  rwa [sub_zero] at this

end RestrictedAPInverse.Mil26F
