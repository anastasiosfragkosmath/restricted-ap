module

public import RestrictedAP.Transfer.Face
public import RestrictedAP.Transfer.Carrier

/-!
# Proposition 5.1, Steps 3-4 on a face of `𝔽_p^n`

`face_data` transports `face_decomposition` from the sorted face `𝔽_p^{|S|}` to the face `𝔽_p^S × {z}`
inside `𝔽_p^n`, and the witnessing cell becomes an affine combinatorial subspace of `𝔽_p^n`
(Step 5, Lemma 4.2(a)).
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

omit [Fact p.Prime] in
theorem faceEmbed_faceSortEquiv (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p)
    (u : S → ZMod p) :
    faceEmbed S z (faceSortEquiv p S u) =
      fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩ := by
  funext i
  unfold faceEmbed
  split_ifs with h
  · simp [faceSortEquiv_apply]
  · rfl

/-- One retained face: weighted positive and negative parts of the cell means. -/
theorem face_data {k : ℕ} {κ c₀ : ℝ} {m₀ : ℕ} (hpart : PartitionHyp p k κ c₀ m₀)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I)
    (g : (Fin n → ZMod p) → ℝ) (hg : ∀ x, |g x| ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (S : Finset (Fin n)) (hS0 : m₀ ≤ S.card) (hS1 : 1 ≤ S.card)
    (z : (Sᶜ : Finset (Fin n)) → ZMod p) :
    ∃ e₁ e₂ : ℝ, 0 ≤ e₁ ∧ 0 ≤ e₂ ∧
      e₁ - e₂ = 𝔼 u : S → ZMod p,
        g (fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩) ∧
      (t < gowersNorm (k - 1) (faceRestrict S z (fun x => ((g x : ℝ) : ℂ))) → I t ≤ e₁ + e₂) ∧
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ e₁ → ∃ (d : ℕ) (a : Fin n → ZMod p) (V : Fin d → Fin n → ZMod p),
        IsCombDirections V ∧ c₀ * (S.card : ℝ) ^ κ ≤ d ∧
          Δ ≤ 𝔼 u : Fin d → ZMod p, g (affineCombMap a V u) := by
  obtain ⟨e₁, e₂, h1, h2, h3, h4, h5⟩ := face_decomposition hpart hI hS0 hS1
    (fun y => g (faceEmbed S z y)) (fun y => hg _) ht0 ht1
  refine ⟨e₁, e₂, h1, h2, ?_, ?_, ?_⟩
  · rw [h3, ← expect_faceRestrict S (fun y => g (faceEmbed S z y))]
    simp only [faceEmbed_faceSortEquiv]
  · intro hgood
    apply h4
    rw [gowersNorm_faceRestrict] at hgood
    exact hgood
  · intro Δ hΔ hle
    obtain ⟨d, a, v, hv, hd, hmean⟩ := h5 Δ hΔ hle
    obtain ⟨a₀, w, hw, hemb⟩ := exists_faceEmbed_eq_affineCombMap S z
    obtain ⟨a', V, hV, hcomp⟩ := affineCombMap_comp_isComb a₀ a hw hv
    refine ⟨d, a', V, hV, hd, ?_⟩
    have : ∀ u, affineCombMap a' V u = faceEmbed S z (affineCombMap a v u) := by
      intro u
      rw [← hcomp, hemb]; rfl
    simp only [this]
    exact hmean

end RestrictedAP
