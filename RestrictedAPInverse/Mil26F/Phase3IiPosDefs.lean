module

public import RestrictedAPInverse.Mil26F.Phase3IiPosCS

/-!
# [Mil26] §7, the biased structure claim, the (ii) case with positional coefficients: the per-pair step

The positional analogue of `MLBogData.per_pair` (`Phase3Pair`), as in "The (ii) case by the same route":
the coefficients of the forms `γ_{A_v[l]}`, `θ_{B_v[l]}` of the slices of `D_{a,x} ∩ D_{a,y}` are indexed by the position
`l < r` (`posSum`) and not by the form (`Enum`), so that the number of patterns is `p^{20 r}` and does not involve `m`.

* `MLBogData.phiII κ zz μ cg ct v w`: the phase of a slot: `μ·α_v(w)` plus, for each level `u ∈ {z, z'}` of the slice, the
  combinations `Σ_l cg_u,l γ_{A_v[l]}` and `Σ_l ct_u,l θ_{B_v[l]}(v, ·)` (forms whose coordinate set contains `I`) evaluated at
  the point `w` with the coordinate `κ` replaced by `z_u` (`pw`);
* `MLBogData.per_pair_pos`: if `M` is not `η`-quasirandom with respect to the slices, then for some positional coefficients
  `η^{2^{|I|}} ≤ 𝔼_t ‖bias N_t‖`, `N = Σ_σ φ_σ(v_σ; ·)` (Gowers-Cauchy-Schwarz removal, `gcs_removal_avg`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E RestrictedAPInverse.Extension

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [Fintype G₀] [∀ i, Fintype (G i)] (d : MLBogData p k m r G₀ G)

/-- The phase of a slot of the (ii) case with positional coefficients: `μ·α_v(w)` plus, for each level `u` of the slice
(`zz u ∈ G_κ`), `Σ_l cg_{u,l} γ_{A_v[l]}(w[κ ← zz u])` and `Σ_l ct_{u,l} θ_{B_v[l]}(v, w[κ ← zz u])` (only the forms whose
coordinate set contains `I`). -/
def phiII (κ : Fin k) (zz : Fin 2 → G κ) (μ : Fin r → ZMod p) (cg ct : Fin 2 → Fin r → ZMod p) (v : G₀)
    (w : ∀ i, G i) : ZMod p :=
  comb (d.α v) μ w + ∑ u, (d.posG (d.A v) (cg u) (pw κ (zz u) w) + d.posT (d.B v) (ct u) v (pw κ (zz u) w))

variable {d}

lemma addOnI_phiII {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ) (μ : Fin r → ZMod p) (cg ct : Fin 2 → Fin r → ZMod p)
    (v : G₀) : AddOnI d.I (fun w => d.phiII κ zz μ cg ct v w) := by
  unfold phiII
  exact AddOnI.add (addOnI_comb v μ) (AddOnI.sum _ _ fun u _ =>
    AddOnI.add ((addOnI_posG (d := d) (d.A v) (cg u)).pw hκ (zz u))
      ((addOnI_posT (d := d) (d.B v) (ct u) v).pw hκ (zz u)))

lemma mform_eq_sum (μ μ' ν ν' : Fin r → ZMod p) (a x y : G₀) (w : ∀ i, G i) :
    d.Mform μ μ' ν ν' a x y w = ∑ σ : Fin 4, comb (d.α (xs a x y σ)) (![μ, μ', ν, ν'] σ) w := by
  simp [Mform, Fin.sum_univ_four, xs]

/-- A combination of the components of the slices of `D_{a,x} ∩ D_{a,y}` on the components whose coordinate set contains
`I` is a sum of positional combinations over the slots and the two levels of the slice. -/
lemma realize_slice_pos (a x y : G₀) (κ : Fin k) (hκ : κ ∉ d.I) (z z' : G κ)
    (c : Fin ((DN m r + DN m r) + (DN m r + DN m r)) → ZMod p) :
    ∃ cg ct : Fin 4 → Fin 2 → Fin r → ZMod p, ∀ w,
      fsum d.I (d.Dslice a x y κ z z') c w = ∑ σ : Fin 4, ∑ u : Fin 2,
        (d.posG (d.A (xs a x y σ)) (cg σ u) (pw κ (![z, z'] u) w) +
          d.posT (d.B (xs a x y σ)) (ct σ u) (xs a x y σ) (pw κ (![z, z'] u) w)) := by
  have hC : ∀ (v : G₀) (c' : Fin m → ZMod p), ∃ cc : Fin r → ZMod p, ∀ w,
      fsum d.I (d.Cvar v) c' w = d.posG (d.A v) cc w := by
    intro v c'
    obtain ⟨cc, h⟩ := exists_posSum (d.A v) (d.A_card v) c'
    exact ⟨cc, fun w => by rw [Cvar, fsum_pad]; exact h _⟩
  have hL : ∀ (v : G₀) (c' : Fin m → ZMod p), ∃ cc : Fin r → ZMod p, ∀ w,
      fsum d.I (d.Lvar v) c' w = d.posT (d.B v) cc v w := by
    intro v c'
    obtain ⟨cc, h⟩ := exists_posSum (d.B v) (d.B_card v) c'
    exact ⟨cc, fun w => by rw [Lvar, fsum_pad]; exact h _⟩
  choose CC hCC using hC
  choose LL hLL using hL
  obtain ⟨cγ, cθ, hcls⟩ := cls_dslice d a x y κ hκ z z' c
  refine ⟨fun σ u => CC (xs a x y σ) (cγ u σ), fun σ u => LL (xs a x y σ) (cθ u σ), fun w => ?_⟩
  refine (hcls w).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun u _ => ?_
  rw [hCC, hLL]

/-- **The per-pair step of the (ii) case with positional coefficients** ([Mil26] L1547-L1556): if
`M = μ·α_{x+a} + μ'·α_x + ν·α_{y+a} + ν'·α_y` is not `η`-quasirandom with respect to the slices
`(D_{a,x} ∩ D_{a,y})_{z} ∩ (D_{a,x} ∩ D_{a,y})_{z'}` in the direction `κ ∉ I`, then for some positional coefficients
`cg, ct` (`p^{16 r}` choices, independent of `m`) the form `N = Σ_σ φ_σ(v_σ; ·)` with `φ_σ = phiII … (μ_σ, cg_σ, ct_σ)` at the
points `v = (x+a, x, y+a, y)` satisfies `η^{2^{|I|}} ≤ 𝔼_t ‖bias N_t‖` (Gowers-Cauchy-Schwarz removal, `gcs_removal_avg`). -/
theorem per_pair_pos (η : ℝ) (hη : 0 ≤ η) (a x y : G₀) (κ : Fin k) (hκ : κ ∉ d.I) (z z' : G κ)
    (μ μ' ν ν' : Fin r → ZMod p)
    (hbad : ¬ IsQuasirandomWrt p η (d.Mform μ μ' ν ν' a x y) (d.Dslice a x y κ z z')) :
    ∃ cg ct : Fin 4 → Fin 2 → Fin r → ZMod p, η ^ 2 ^ d.I.card ≤ 𝔼 t : ∀ i, G i,
      ‖bias p (fun u : ∀ i : d.I, G i => ∑ σ : Fin 4,
        d.phiII κ ![z, z'] (![μ, μ', ν, ν'] σ) (cg σ) (ct σ) (xs a x y σ) (sliceI d.I t u))‖ := by
  unfold IsQuasirandomWrt at hbad
  push Not at hbad
  obtain ⟨c, hc⟩ := hbad
  obtain ⟨cg, ct, hreal⟩ := realize_slice_pos (d := d) a x y κ hκ z z' c
  obtain ⟨R, j, hj, hR, hrs⟩ := rsum_decomp d.I (d.Dslice a x y κ z z') c
  set f : (∀ i, G i) → ZMod p := fun w =>
    d.Mform μ μ' ν ν' a x y w + ∑ l, c l * (d.Dslice a x y κ z z').comp l w with hf
  have hfN : ∀ w, f w = (∑ σ : Fin 4, d.phiII κ ![z, z'] (![μ, μ', ν, ν'] σ) (cg σ) (ct σ) (xs a x y σ) w) +
      ∑ l ∈ Finset.univ, R l w := by
    intro w
    simp only [hf, sum_eq_fsum_add_rsum d.I, hreal w, hrs w, phiII, Finset.sum_add_distrib, mform_eq_sum]
    ring
  refine ⟨cg, ct, ?_⟩
  refine gcs_removal_avg d.I (fun w => ∑ σ : Fin 4,
    d.phiII κ ![z, z'] (![μ, μ', ν, ν'] σ) (cg σ) (ct σ) (xs a x y σ) w)
    (AddOnI.sum _ _ fun σ _ => addOnI_phiII hκ _ _ _ _ _) Finset.univ R j hj hR f hfN η hη ?_
  exact hc.trans (norm_expect_le_expect_slice d.I f)

end MLBogData

end RestrictedAPInverse.Mil26F
