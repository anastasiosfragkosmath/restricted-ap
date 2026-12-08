module

public import RestrictedAPInverse.Mil26F.Phase3LinMain

/-!
# [Mil26] `inductivemlbogstep`, linearization of the varieties: the per-step variety `T_{a,x}` and the bound on `|Z|`

The repaired per-step conclusion (the "Z-bound" gap (1) in the linearization of the varieties, which the source does not prove): for `a ∈ A` and
`x` with `(a, x, x₁)` respected, `ψ_a = φ_{x+a} - φ_x` on the multilinear variety
`T_{a,x} = S'_a ∩ (Q_{a,x₁} × G_{I^c}) ∩ S_{x+a} ∩ S_x` (`psi_exists`, restricted to `S'_a ⊆ U_a`).

* `LinIn.T`: `T_{a,x}` as the mixed-linear map `S'_a ∩ Q_{a,x₁} ∩ S_{x+a} ∩ S_x` (an `append`).
* `card_nzIdx_T_le`: **the codimension** (number of non-zero components, which is the codimension of the homogeneous variety
  after the compression `nzVar`): `codim T_{a,x} ≤ |A'_a| + |B'_a| + RV + 2r + 8r ≤ 2 R + RV + 10 r`, with `R = 32 D₀ r` the
  bound on the index sets and `RV` the number of components of `V'_a`. (a first count gives `3 r' + 8 r`; here the three
  summands of `S'_a` are `R, R, RV`, the `Q`-part contributes `2 r` and `S_{x+a} ∩ S_x` contributes `8 r`; with
  `r' ≥ max (R, RV, 2r)` this is `≤ 3 r' + 10 r`, not `3 r' + 8 r`, because the `V_x` of the Lean has up to `r + r`
  components.)
* `LinIn.card_Z_ge`: with the relation of `psi_exists` as hypothesis, `|Z(ψ_a - (φ_{x+a} - φ_x))| ≥ p^{-k (2R + RV + 10r)}
  |G_{[k]}|` (`lowcodsize` for `nzVar T`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Z

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma admVar_Svar_d {d : MLBogData p k m r G₀ G} (h : d.Adm) (hI : d.I.Nonempty) (x : G₀) :
    TauAdmVar (d.Svar x) :=
  TauAdmVar.append (h.cvar x) (TauAdmVar.append (h.lvar x)
    (TauAdmVar.append (MLBogData.admVar_V' (d := d) x) (fun _ => Or.inl hI)))

lemma card_nzIdx_Svar_d (d : MLBogData p k m r G₀ G) (x : G₀) : (nzIdx (d.Svar x)).card ≤ 4 * r := by
  have h1 := d.card_nzIdx_Cvar x
  have h2 := d.card_nzIdx_Lvar x
  have h3 := card_nzIdx_le_self (d.V' x)
  have h4 := card_nzIdx_le_self (d.alphaVar x)
  unfold MLBogData.Svar MLBogData.Vvar
  rw [card_nzIdx_append, card_nzIdx_append, card_nzIdx_append]
  omega

namespace LinIn

variable {d : MLBogData p k m r G₀ G} {s : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)} {D₀ m' RW : ℕ}
  (L : LinIn d lam D₀ m' RW)

/-- **`T_{a,x} = S'_a ∩ Q_{a,x₁} ∩ S_{x+a} ∩ S_x`** as a mixed-linear map. -/
def T (hadm : d.Adm) (hI : d.I.Nonempty) {t : G₀ → ℕ} (mu : ∀ x, Fin (t x) → (Fin r → ZMod p)) (a x x₁ : G₀) :=
  ((L.out hadm hI).Svar a).append ((d.Qvar mu a x₁).append ((d.Svar (x + a)).append (d.Svar x)))

lemma mem_zeroSet_T (hadm : d.Adm) (hI : d.I.Nonempty) {t : G₀ → ℕ} (mu : ∀ x, Fin (t x) → (Fin r → ZMod p))
    (a x x₁ : G₀) (w : ∀ i, G i) :
    w ∈ (L.T hadm hI mu a x x₁).zeroSet ↔ w ∈ ((L.out hadm hI).Svar a).zeroSet ∧
      w ∈ (d.Qvar mu a x₁).zeroSet ∧ w ∈ (d.Svar (x + a)).zeroSet ∧ w ∈ (d.Svar x).zeroSet := by
  unfold T
  simp only [MixedLinearMap.zeroSet_append, Set.mem_inter_iff]

/-- **The codimension of `T_{a,x}`**: at most `2 R + RV + 10 r` non-zero components. -/
lemma card_nzIdx_T_le (hadm : d.Adm) (hI : d.I.Nonempty) (sp : QrSplit lam) (a x x₁ : G₀) :
    (nzIdx (L.T hadm hI sp.mu a x x₁)).card ≤
      2 * (32 * D₀ * r) + Fintype.card (LinPt D₀ × Bool) * (r + RW) + 10 * r := by
  have h1 := (L.out hadm hI).card_nzIdx_Svar_le a
  have h2 : (nzIdx (d.Qvar sp.mu a x₁)).card ≤ 2 * r := by
    refine (card_nzIdx_le_self _).trans ?_
    have := sp.hst (x₁ + a)
    have := sp.hst x₁
    omega
  have h3 := card_nzIdx_Svar_d d (x + a)
  have h4 := card_nzIdx_Svar_d d x
  unfold T
  rw [card_nzIdx_append, card_nzIdx_append, card_nzIdx_append]
  have e1 : 32 * D₀ * r + (32 * D₀ * r + Fintype.card (LinPt D₀ × Bool) * (r + RW)) =
      2 * (32 * D₀ * r) + Fintype.card (LinPt D₀ × Bool) * (r + RW) := by ring
  omega

open Classical in
/-- **The bound `|Z(ψ_a - (φ_{x+a} - φ_x))| ≥ p^{-O(r')} |G_{[k]}|`** ([Mil26] L1500, the statement of the proposition),
given the per-step relation on `T_{a,x}`. -/
theorem card_Z_ge {H : Type} [AddCommGroup H] (hadm : d.Adm) (hI : d.I.Nonempty) (sp : QrSplit lam)
    (ψ φ : G₀ → (∀ i, G i) → H) (a x x₁ : G₀)
    (hrel : ∀ w ∈ d.Uset lam L.ω a, w ∈ (d.Qvar sp.mu a x₁).zeroSet → w ∈ (d.Svar (x + a)).zeroSet →
      w ∈ (d.Svar x).zeroSet → ψ a w = φ (x + a) w - φ x w) :
    ((p : ℝ) ^ (k * (2 * (32 * D₀ * r) + Fintype.card (LinPt D₀ × Bool) * (r + RW) + 10 * r)))⁻¹ *
        Fintype.card (∀ i, G i) ≤
      (((Finset.univ : Finset (∀ i, G i)).filter fun w => ψ a w - (φ (x + a) w - φ x w) = 0).card : ℝ) := by
  classical
  have hadmT : TauAdmVar (L.T hadm hI sp.mu a x x₁) :=
    TauAdmVar.append ((L.out hadm hI).admSvar a)
      (TauAdmVar.append (TauAdmVar.append (MLBogData.admVar_combVar (d := d) hI _ _)
          (MLBogData.admVar_combVar (d := d) hI _ _))
        (TauAdmVar.append (admVar_Svar_d hadm hI _) (admVar_Svar_d hadm hI _)))
  have hom := isHomogeneous_nzVar hadmT
  have hlow := lowcodsize (nzVar (L.T hadm hI sp.mu a x x₁)) hom
  rw [zeroSet_nzVar] at hlow
  simp only [Fintype.card_fin] at hlow
  have hle := card_nzIdx_T_le L hadm hI sp a x x₁
  have hmono : ((p : ℝ) ^ (k * (2 * (32 * D₀ * r) + Fintype.card (LinPt D₀ × Bool) * (r + RW) + 10 * r)))⁻¹ ≤
      ((p : ℝ) ^ (k * (nzIdx (L.T hadm hI sp.mu a x x₁)).card))⁻¹ :=
    inv_pow_anti (Nat.mul_le_mul_left _ hle) le_rfl
  refine (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg _)).trans (hlow.trans ?_)
  refine Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨hS, hQ, h1, h2⟩ := (L.mem_zeroSet_T hadm hI sp.mu a x x₁ w).1 hw
  rw [hrel w (L.zeroSet_out_subset_Uset hadm hI a hS) hQ h1 h2]
  simp

end LinIn

end Z

end RestrictedAPInverse.Mil26F
