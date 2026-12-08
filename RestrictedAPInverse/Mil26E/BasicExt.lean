module

public import RestrictedAPInverse.Frozen.MLExt.MainThm

/-!
# [Mil26] `basicextensionstheory`

Source passage `basicextensionstheory` (`arXiv:2609.33733v2/multihom2.tex` L665-L667): "Theorem 1.4 of
[MultilinearExtensions]": an MM-`r`-map `φ` (a multilinear map on a multilinear variety of codimension at most `r`)
coincides with a global multilinear map on a multilinear variety of codimension at most `(2r)^{O(1)}`.

It is the proved theorem `RestrictedAPInverse.MLExt.mainThm` (codimension `C_k d^{D_k}` for a variety of codimension `d`,
constants depending on `k` only). The constants `C_k d^{D_k}` are absorbed as `C_k d^{D_k} ≤ C_k (2d)^{D_k}`, which also
covers `d = 0` (then the conclusion is codimension `0`).

Reading of the source statement. As in `MLExt.mainThm`, "multilinear variety" is the homogeneous reading (every defining form
depends on a nonempty set of coordinates, so the variety contains `0`): the hypothesis variety is `β.IsHomogeneous`,
and the conclusion variety is a homogeneous mixed-linear map `γ`. The conclusion `φ = Φ on {γ = 0}` and `{γ = 0} ⊆ V`
is `γ.zeroSet ⊆ {x | x ∈ β.zeroSet ∧ Φ x = φ x}`.
-/

@[expose] public section

namespace RestrictedAPInverse.Mil26E

/-- **`Mil26.basicextensionstheory`** ([Mil26] L665-L667), from `MLExt.mainThm`: a multilinear map `φ` on a multilinear
variety `V = {β = 0}` of codimension at most `r` agrees with a global multilinear map `Φ` on a multilinear variety
`{γ = 0} ⊆ V` of codimension at most `C (2r)^D`; `C, D > 0` depend only on `k`. -/
theorem basicextensionstheory (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous → ∀ φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet φ →
          ∃ Φ : (∀ i, G i) → H, IsMultilinearOn Set.univ Φ ∧
            ∃ (r' : ℕ) (γ : MixedLinearMap p G r'), γ.IsHomogeneous ∧ (r' : ℝ) ≤ C * (2 * (r : ℝ)) ^ D ∧
              γ.zeroSet ⊆ {x | x ∈ β.zeroSet ∧ Φ x = φ x} := by
  obtain ⟨C, D, hC, hD, h⟩ := MLExt.mainThm k
  refine ⟨C, D, hC, hD, ?_⟩
  intro p _ G _ _ _ H _ _ r β hβ φ hφ
  obtain ⟨Φ, hΦ, r', γ, hγh, hr', hγ⟩ := h p G H r β hβ φ hφ
  refine ⟨Φ, hΦ, r', γ, hγh, hr'.trans ?_, hγ⟩
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have : (r : ℝ) ^ D ≤ (2 * (r : ℝ)) ^ D :=
    Real.rpow_le_rpow hr (by linarith) hD.le
  exact mul_le_mul_of_nonneg_left this hC.le

end RestrictedAPInverse.Mil26E
