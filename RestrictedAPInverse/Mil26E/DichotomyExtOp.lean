module

public import RestrictedAPInverse.Mil26E.DichotomyIter

/-!
# [Mil26] §3: composing the extension procedure of the induction step

Steps `extension-to-U` and extension invariant of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex
L1145-L1151, L1191-L1203).

* `ExtOp p S S' H L`: an extension operator `E` from the multilinear maps on `S` to maps on `S'`, with a formula
  `E θ (x) = ∑_{a < L} c(x, a) θ(F(x, a))` with points `F(x, a) ∈ S` independent of `θ`, `E θ` multilinear on `S'` and equal
  to `θ` on `S ∩ S'`.
* `extOp_of_subset`: if `S' ⊆ S` then `ExtOp p S S' H L` for `L > 0` (`E = id`).
* `ext_invariant_of_extOp`: the composition of the invariant at `𝒫` (`ExtInvariant W P r' ℓ H`) with an `ExtOp` from `D` to a
  `(𝒫 ∖ {I})`-dependent `D'` gives the invariant at `𝒫 ∖ {I}` with bounds `r' + R` and `L ℓ` (`C' = C ∩ D'`,
  `T' = E ∘ T`; the formulas compose).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section ExtOp

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

variable (p) in
/-- An extension operator from multilinear maps on `S` to multilinear maps on `S'`, given by formulas of length `L`
(independent of the map): `E θ (x) = ∑_a c(x, a) θ(F(x, a))` with `F(x, a) ∈ S`, and `E θ = θ` on `S ∩ S'`. -/
def ExtOp (S S' : Set (∀ i, G i)) (H : Type*) [AddCommGroup H] [Module (ZMod p) H] (L : ℕ) : Prop :=
  ∃ (E : ((∀ i, G i) → H) → ((∀ i, G i) → H)) (F : (∀ i, G i) → Fin L → (∀ i, G i))
    (c : (∀ i, G i) → Fin L → ZMod p),
    (∀ x ∈ S', ∀ a, F x a ∈ S) ∧
    ∀ θ : (∀ i, G i) → H, IsMultilinearOn S θ →
      IsMultilinearOn S' (E θ) ∧ (∀ x ∈ S ∩ S', E θ x = θ x) ∧ ∀ x ∈ S', E θ x = ∑ a, c x a • θ (F x a)

lemma ExtOp.mono_right {S S' S'' : Set (∀ i, G i)} {H : Type*} [AddCommGroup H] [Module (ZMod p) H] {L : ℕ}
    (h : ExtOp p S S' H L) (hsub : S'' ⊆ S') : ExtOp p S S'' H L := by
  obtain ⟨E, F, c, hF, hE⟩ := h
  refine ⟨E, F, c, fun x hx a => hF x (hsub hx) a, fun θ hθ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hE θ hθ
  exact ⟨h1.mono hsub, fun x hx => h2 x ⟨hx.1, hsub hx.2⟩, fun x hx => h3 x (hsub hx)⟩

lemma extOp_of_subset {S S' : Set (∀ i, G i)} (hsub : S' ⊆ S) (H : Type*) [AddCommGroup H] [Module (ZMod p) H]
    {L : ℕ} (hL : 0 < L) : ExtOp p S S' H L := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  refine ⟨fun θ => θ, fun x _ => x, fun _ a => if a.val = 0 then 1 else 0, fun x _ _ => hsub ‹_›,
    fun θ hθ => ⟨hθ.mono hsub, fun x _ => rfl, fun x _ => ?_⟩⟩
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ]

lemma homogeneous_append_dich {r s : ℕ} {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} (hβ : β.IsHomogeneous)
    (hγ : γ.IsHomogeneous) : (β.append γ).IsHomogeneous := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

/-- **`nonvanishing-or-variety-dichotomy` (`extension-invariant`)**, the composition of the step ([Mil26] L1145-L1151,
L1191-L1203): if every `𝒫`-dependent homogeneous `D` of codimension at most `r'` has a `(𝒫 ∖ {I})`-dependent homogeneous
`D'` of codimension at most `R` and an `ExtOp` of length `L` from `D` to `D'`, then the invariant at `𝒫` with `(r', ℓ)` gives
the invariant at `𝒫 ∖ {I}` with `(r' + R, L ℓ)`; `C' = C ∩ D'`, `T' = E ∘ T`. -/
theorem ext_invariant_of_extOp {r r' ℓ L R : ℕ} (W : MixedLinearMap p G r) (P : Set (Finset ι)) (I : Finset ι)
    (H : Type*) [AddCommGroup H] [Module (ZMod p) H] (hinv : ExtInvariant W P r' ℓ H)
    (hmk : ∀ (s : ℕ) (D : MixedLinearMap p G s), s ≤ r' → D.IsHomogeneous → D.IsDependent P →
      ∃ (s'' : ℕ) (D' : MixedLinearMap p G s''), s'' ≤ R ∧ D'.IsHomogeneous ∧ D'.IsDependent (P \ {I}) ∧
        ExtOp p D.zeroSet D'.zeroSet H L) :
    ExtInvariant W (P \ {I}) (r' + R) (L * ℓ) H := by
  obtain ⟨s, s', D, C, hs, hs', hDh, hCh, hDd, hCsub, T, y, lam, hy, hT⟩ := hinv
  obtain ⟨s'', D', hs'', hD'h, hD'd, E, F, c, hF, hE⟩ := hmk s D hs hDh hDd
  refine ⟨s'', s' + s'', D', C.append D', by omega, by omega, hD'h, homogeneous_append_dich hCh hD'h, hD'd, ?_,
    fun φ => E (T φ), fun x n => y (F x (finProdFinEquiv.symm n).1) (finProdFinEquiv.symm n).2,
    fun x n => c x (finProdFinEquiv.symm n).1 * lam (F x (finProdFinEquiv.symm n).1) (finProdFinEquiv.symm n).2,
    fun x hx n => hy _ (hF x hx _) _, fun φ hφ => ?_⟩
  · intro x hx
    rw [MixedLinearMap.zeroSet_append] at hx
    exact ⟨(hCsub hx.1).1, hx.2⟩
  · obtain ⟨hm, hC, hform⟩ := hT φ hφ
    obtain ⟨hm', hag, hf⟩ := hE (T φ) hm
    refine ⟨hm', fun x hx => ?_, fun x hx => ?_⟩
    · rw [MixedLinearMap.zeroSet_append] at hx
      show E (T φ) x = φ x
      rw [hag x ⟨(hCsub hx.1).2, hx.2⟩]
      exact hC x hx.1
    · show E (T φ) x = _
      rw [hf x hx]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hform (F x a) (hF x hx a), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul]

end ExtOp

end RestrictedAPInverse.Mil26E
