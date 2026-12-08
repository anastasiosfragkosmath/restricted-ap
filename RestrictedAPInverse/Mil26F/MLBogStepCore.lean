module

public import RestrictedAPInverse.Mil26F.Phase3LinZ

/-!
# [Mil26] Proposition `inductivemlbogstep`, the core after the regularization

`mlbogstep_core`: given the output of `mlbogregularization` (the forms `θ'_j, γ'_j` on `G_I`, the independent families
`λ_x` with the bias conclusion (i), and conditions (ii), (iii) in the form `CondII`, `CondIII`), the repaired averaging
(`psi_exists`) and the linearization (`exists_Vpp`, `LinIn.out`, `LinIn.card_Z_ge`) give the output system of the
proposition: an `MLBogOut` (index type `LinIdx D₀ m m'`, of size `(4 D₀ + 1)(m + m')`; index sets of size `≤ 32 D₀ r`;
`V'_a` with `8 D₀ (r + RW)` components, `RW = r * Rpp`, `Rpp ≤ C (1 + log (2/η₀))^A`), the set `A` (`Y` of the statement), the
maps `ψ_a`, such that:

1. `|G₀| - |A| ≤ O(D₀² (ε + η)) |G₀|` (`psi_exists`);
2. `ψ_a` is multilinear on `S'_a` and `𝒟_out = 𝒟 ∖ {I}`;
3. (the per-step conclusion) there is `x₁` such that for every `a ∈ A` fewer than `|G₀|/2` points `x` fail `RespTriple (a, x, x₁)`, and for the
   other `x` (so `x + a, x ∈ X`): `ψ_a = φ_{x+a} - φ_x` on `T_{a,x}`, and `|Z(ψ_a - (φ_{x+a} - φ_x))| ≥ p^{-k(2R + RV + 10 r)}
   |G_{[k]}|` (`R = 32 D₀ r`, `RV` the number of components of `V'`);
4. for `dd ∈ [2, D₀]` at most `(D₀ + 1)(η + 2ε)|G₀|^{2dd-1}` additive `2dd`-tuples of `A` are not variety-respected in
   `(ψ_a : S'_a → H)`.

**Deviations from the printed proposition.** As `psi_exists` (`D₀ ≥ 1`, `0 < ε ≤ 1/8`, respectedness for `d' ∈ {2..2D₀}`, the
threshold `η ≤ p^{-C(2 D₀ r + 1)}`, the repaired per-step conclusion); the sets `A_x, B_x` of the output are indexed by the new lists, with
`R = 32 D₀ r` and `RV = 8 D₀ (r + RW)` in place of one `r'`; the bias hypothesis `η₀ ≤ 1` for `exists_Vpp`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

open Classical in
/-- **`Mil26.inductivemlbogstep`, the core** ([Mil26] L1493-L1501, L1612-L1638): see the module docstring. -/
theorem mlbogstep_core (k : ℕ) (hk : 0 < k) :
    ∃ (C : ℕ) (CV AV : ℝ), 0 < CV ∧ 0 < AV ∧ ∀ (p : ℕ) [Fact p.Prime] (G₀ : Type) [AddCommGroup G₀] [Fintype G₀]
      (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
      (H : Type) [AddCommGroup H] [Module (ZMod p) H] (m r : ℕ) (d : MLBogData p k m r G₀ G)
      (hI : d.I.Nonempty) (hadm : d.Adm)
      {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)), (∀ x, LinearIndependent (ZMod p) (lam x)) →
      ∀ (sp : QrSplit lam) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀),
      (∀ x ∈ X, IsMultilinearOn (d.Svar x).zeroSet (φ x)) →
      ∀ {m' : ℕ} (θ' : Fin m' → G₀ → (∀ i : d.I, G i.1) → ZMod p) (γ' : Fin m' → (∀ i : d.I, G i.1) → ZMod p),
      (∀ j x, IsFormOn p (Finset.univ : Finset d.I) (θ' j x)) → (∀ j x x' u, θ' j (x + x') u = θ' j x u + θ' j x' u) →
      (∀ j, IsFormOn p (Finset.univ : Finset d.I) (γ' j)) →
      ∀ η₀ : ℝ, 0 < η₀ → η₀ ≤ 1 →
      (∀ x i, ∃ j, η₀ ≤ (bias p fun u : ∀ i : d.I, G i.1 =>
          comb (d.α x) (lam x i) (sliceI d.I 0 u) - θ' j x u - γ' j u).re) →
      ∀ {ε η : ℝ} {D₀ : ℕ} (hD : 1 ≤ D₀), 0 < ε → ε ≤ 1 / 8 → 0 < η → η ≤ ((p : ℝ) ^ (C * (2 * D₀ * r + 1)))⁻¹ →
      d.RespHyp φ X ε D₀ → d.CondII X (lamSpan lam) η → d.CondIII X (lamSpan lam) η D₀ →
      ∃ (Rpp : ℕ) (L : LinIn d lam D₀ m' (r * Rpp)) (A : Finset G₀) (ψ : G₀ → (∀ i, G i) → H) (x₁ : G₀),
        (Rpp : ℝ) ≤ CV * (1 + Real.log (2 / η₀)) ^ AV ∧
        (L.out hadm hI).𝒟 = d.𝒟.erase d.I ∧
        ((Fintype.card G₀ : ℝ) - A.card ≤
          (D₀ + 1) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * (Fintype.card G₀ : ℝ)) +
            2 * ((D₀ + 1) * ε * (Fintype.card G₀ : ℝ))) ∧
        (∀ a ∈ A, IsMultilinearOn ((L.out hadm hI).Svar a).zeroSet (ψ a)) ∧
        (∀ a ∈ A,
          2 * (((Finset.univ : Finset G₀).filter fun x => ¬ d.RespTriple φ X (a, x, x₁)).card : ℝ) <
            (Fintype.card G₀ : ℝ) ∧
          ∀ x, d.RespTriple φ X (a, x, x₁) →
            (∀ w ∈ (L.T hadm hI sp.mu a x x₁).zeroSet, ψ a w = φ (x + a) w - φ x w) ∧
            ((p : ℝ) ^ (k * (2 * (32 * D₀ * r) + Fintype.card (LinPt D₀ × Bool) * (r + r * Rpp) + 10 * r)))⁻¹ *
                Fintype.card (∀ i, G i) ≤
              (((Finset.univ : Finset (∀ i, G i)).filter fun w =>
                ψ a w - (φ (x + a) w - φ x w) = 0).card : ℝ)) ∧
        ∀ (dd : ℕ), 2 ≤ dd → dd ≤ D₀ →
          (((Finset.univ : Finset (Fin (2 * dd) → G₀)).filter fun a =>
              altSum a = 0 ∧ (∀ i, a i ∈ A) ∧ ¬ (L.out hadm hI).Resp ψ a).card : ℝ) ≤
            (D₀ + 1) * ((η + 2 * ε) * (Fintype.card G₀ : ℝ) ^ (2 * dd - 1)) := by
  obtain ⟨CV, AV, hCV, hAV, hV⟩ := exists_Vpp k
  obtain ⟨C, hC⟩ := psi_exists k hk
  refine ⟨C, CV, AV, hCV, hAV, ?_⟩
  intro p _ G₀ _ _ G _ _ _ H _ _ m r d hI hadm s lam hlin sp φ X hφX m' θ' γ' hθ'f hθ'a hγ'f η₀ hη₀ hη₁ hb
    ε η D₀ hD hε0 hε8 hη0 hη hR hII hIII
  have hs : ∀ x, s x ≤ r := fun x => by
    have := (hlin x).fintype_card_le_finrank
    simpa using this
  obtain ⟨Rpp, V'', jf, hRpp, hdep, hadmV, hspec⟩ :=
    hV p G₀ G m r d hI lam hs θ' γ' hθ'f hγ'f η₀ hη₀ hη₁ hb
  obtain ⟨ω, A, ψ, h1, h2, h3, h4⟩ :=
    hC p G₀ G H m r d hI hadm lam sp φ X hφX hD hε0 hε8 hη0 hη hR hII hIII
  let L : LinIn d lam D₀ m' (r * Rpp) :=
    { ω := ω, s_le := hs, θ' := θ', γ' := γ', θ'_form := hθ'f, θ'_add := hθ'a, γ'_form := hγ'f, jf := jf,
      V'' := V'', V''_dep := hdep, V''_adm := hadmV, V''_spec := hspec }
  refine ⟨Rpp, L, A, ψ, (ω ⟨0, by omega⟩).1, hRpp, rfl, h1, ?_, ?_, ?_⟩
  · exact fun a ha => (h2 a ha).1.mono (L.zeroSet_out_subset_Uset hadm hI a)
  · intro a ha
    refine ⟨(h3 a ha).1, fun x hx => ?_⟩
    have hrel : ∀ w ∈ d.Uset lam L.ω a, w ∈ (d.Qvar sp.mu a (ω ⟨0, by omega⟩).1).zeroSet →
        w ∈ (d.Svar (x + a)).zeroSet → w ∈ (d.Svar x).zeroSet → ψ a w = φ (x + a) w - φ x w :=
      fun w hw hQ hS1 hS2 => (h3 a ha).2 x hx w hw hQ hS1 hS2
    refine ⟨fun w hwT => ?_, L.card_Z_ge hadm hI sp ψ φ a x (ω ⟨0, by omega⟩).1 hrel⟩
    obtain ⟨hS, hQ, hS1, hS2⟩ := (L.mem_zeroSet_T hadm hI sp.mu a x _ w).1 hwT
    exact hrel w (L.zeroSet_out_subset_Uset hadm hI a hS) hQ hS1 hS2
  · intro dd h2dd h3dd
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)) (h4 dd h2dd h3dd)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨hs0, haA, hnr⟩ := ha
    refine ⟨hs0, haA, fun hU => hnr fun y hy => hU y fun j => ?_⟩
    exact L.zeroSet_out_subset_Uset hadm hI (a j) (hy j)

end RestrictedAPInverse.Mil26F
