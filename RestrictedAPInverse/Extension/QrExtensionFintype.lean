module

public import RestrictedAPInverse.Extension.QrExtension

/-!
# [MultilinearExtensions] Theorem 3.1 for an arbitrary finite index type
`RestrictedAPInverse.Extension.qr_extension` is stated for a family `G : Fin k → Type`. The slices of a map on `G_{[k]}` over a
coordinate set are maps on a product indexed by a subtype or `Option` of the index type, so the consumers
(`vanishingmmmaps#vanishing-on-slices`, `simext-singlestepprop#slicewise-extension`, `sim-ext-final-ver`) need it for `G : ι → Type`
with `[Fintype ι]`. `qr_extension_fintype` is the statement of `qr_extension` with `k` replaced by `Fintype.card ι` (in the
quasirandomness threshold); it is obtained by transport along `Fintype.equivFin ι` (the pattern of `Rank/TypeTransport`):
the form `ρ`, the mixed-linear map `β` (its coordinate sets are mapped by the equivalence), the map `φ`, the point `z`
are composed with `PE : G_{Fin k} ≃ G_ι`, and the extension `ψ'` obtained for `Fin k` is composed with `PE.symm`. The
transport of `MixedLinearMap`, `zeroSet`, `IsFormOn`, `IsMultilinearOn` and the expectation is in `PE_*` and
`isMultilinearOn_comp_PE`, `isMultilinearOn_comp_PE_symm`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

section Transport

variable {p : ℕ} {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (E : κ ≃ ι) {G : ι → Type*}

/-- The identification `G_κ ≃ G_ι` of the product over `κ` of the pulled-back family `a ↦ G (E a)` with `G_ι`. -/
def PE : (∀ a, G (E a)) ≃ ∀ i, G i := Equiv.piCongrLeft G E

lemma PE_apply (y : ∀ a, G (E a)) (a : κ) : PE E y (E a) = y a := Equiv.piCongrLeft_apply_apply G E y a

/-- The inverse map: `x ↦ (x_{E a})_a`. -/
def QE (x : ∀ i, G i) : ∀ a, G (E a) := fun a => x (E a)

lemma QE_PE (y : ∀ a, G (E a)) : QE E (PE E y) = y := funext fun a => PE_apply E y a

lemma PE_QE (x : ∀ i, G i) : PE E (QE E x) = x := by
  funext b
  obtain ⟨a, rfl⟩ := E.surjective b
  exact PE_apply E (QE E x) a

lemma PE_update (y : ∀ a, G (E a)) (a : κ) (v : G (E a)) :
    PE E (Function.update y a v) = Function.update (PE E y) (E a) v := by
  funext b
  obtain ⟨a', rfl⟩ := E.surjective b
  rw [PE_apply]
  by_cases hii : a' = a
  · subst hii; simp
  · rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (E.injective h)), PE_apply]

lemma QE_update (x : ∀ i, G i) (a : κ) (v : G (E a)) :
    QE E (Function.update x (E a) v) = Function.update (QE E x) a v := by
  funext a'
  by_cases hii : a' = a
  · subst hii; simp [QE]
  · simp only [QE]
    rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (E.injective h))]
    rfl

variable [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- Transport of `IsMultilinearOn` along `PE`: `f ∘ PE` is multilinear on the preimage. -/
lemma isMultilinearOn_comp_PE {S : Set (∀ i, G i)} {f : (∀ i, G i) → H} (hf : IsMultilinearOn S f) :
    IsMultilinearOn (G := fun a => G (E a)) (PE E ⁻¹' S) (fun y => f (PE E y)) := by
  intro a y u v h1 h2 h3
  simp only [Set.mem_preimage, PE_update] at h1 h2 h3 ⊢
  exact hf (E a) (PE E y) u v h1 h2 h3

/-- Transport of `IsMultilinearOn` along `QE`: `f ∘ QE` is multilinear on the preimage, for `f` multilinear on `G_κ`. -/
lemma isMultilinearOn_comp_QE {S : Set (∀ a, G (E a))} {f : (∀ a, G (E a)) → H}
    (hf : IsMultilinearOn (G := fun a => G (E a)) S f) :
    IsMultilinearOn (QE E ⁻¹' S) (fun x => f (QE E x)) := by
  intro i x u v h1 h2 h3
  obtain ⟨a, rfl⟩ := E.surjective i
  simp only [Set.mem_preimage, QE_update] at h1 h2 h3 ⊢
  exact hf a (QE E x) u v h1 h2 h3

/-- Transport of `IsFormOn` along `PE`: a form on `I` becomes a form on `I.map E.symm`. -/
lemma isFormOn_comp_PE [∀ i, Module (ZMod p) (G i)] {I : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) :
    IsFormOn p (I.map E.symm.toEmbedding) (fun y : ∀ a, G (E a) => f (PE E y)) := by
  refine ⟨fun x y h => ?_, fun a ha x u v => ?_⟩
  · refine hf.1 _ _ fun i hi => ?_
    obtain ⟨a, rfl⟩ := E.surjective i
    rw [PE_apply, PE_apply]
    refine h a ?_
    simp only [Finset.mem_map_equiv, Equiv.symm_symm]
    exact hi
  · have ha' : E a ∈ I := by
      simpa only [Finset.mem_map_equiv, Equiv.symm_symm] using ha
    simp only [PE_update]
    exact hf.2 (E a) ha' (PE E x) u v

end Transport

section Main

open scoped BigOperators

/-- **`MLExt.qrExtension` for an arbitrary finite index type** ([MultilinearExtensions] Theorem 3.1): the statement of
`qr_extension` for `G : ι → Type` with `[Fintype ι]`, with `k = Fintype.card ι` in the quasirandomness threshold. -/
theorem qr_extension_fintype (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H]
    [Module (ZMod p) H]
    (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ) (m : ℕ) (β : MixedLinearMap p G m)
    (φ : (∀ i, G i) → H) (hφ : IsMultilinearOn {x | x ∈ β.zeroSet ∧ ρ x = 0} φ)
    (hqr : ∀ μ : Fin m → ZMod p, (∀ i, β.supp i ≠ Finset.univ → μ i = 0) →
      ‖𝔼 x, ep p (ρ x + ∑ i, μ i * β.comp i x)‖ <
        1 / (2 * (Fintype.card ι : ℝ) ^ 2) *
          ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3)))⁻¹)
    (z : ∀ i, G i) (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) (h₀ : H) :
    (∃ ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet ψ ∧
        (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀) ∧
      ∀ ψ ψ' : (∀ i, G i) → H,
        IsMultilinearOn β.zeroSet ψ → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) → ψ z = h₀ →
        IsMultilinearOn β.zeroSet ψ' → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ' x = φ x) → ψ' z = h₀ →
        ∀ x ∈ β.zeroSet, ψ x = ψ' x := by
  classical
  set k : ℕ := Fintype.card ι with hk
  let E : Fin k ≃ ι := (Fintype.equivFin ι).symm
  -- the transported data
  let β' : MixedLinearMap p (fun a : Fin k => G (E a)) m :=
    { supp := fun j => (β.supp j).map E.symm.toEmbedding
      comp := fun j y => β.comp j (PE E y)
      isFormOn := fun j => isFormOn_comp_PE E (β.isFormOn j) }
  have hzs : ∀ y, y ∈ β'.zeroSet ↔ PE E y ∈ β.zeroSet := fun y => Iff.rfl
  have hρ' : IsFormOn p Finset.univ (fun y : ∀ a, G (E a) => ρ (PE E y)) := by
    have := isFormOn_comp_PE E hρ
    simpa [Finset.map_univ_equiv] using this
  have hφ' : IsMultilinearOn (G := fun a : Fin k => G (E a))
      {y | y ∈ β'.zeroSet ∧ ρ (PE E y) = 0} (fun y => φ (PE E y)) := by
    have := isMultilinearOn_comp_PE E hφ
    refine this.mono ?_
    intro y hy
    exact hy
  have hqr' : ∀ μ : Fin m → ZMod p, (∀ i, β'.supp i ≠ Finset.univ → μ i = 0) →
      ‖𝔼 y, ep p (ρ (PE E y) + ∑ i, μ i * β'.comp i y)‖ <
        1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹ := by
    intro μ hμ
    have hμ' : ∀ i, β.supp i ≠ Finset.univ → μ i = 0 := by
      intro i hi
      refine hμ i ?_
      intro h
      apply hi
      have : (β.supp i).map E.symm.toEmbedding = Finset.univ := h
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hx : E.symm x ∈ (β.supp i).map E.symm.toEmbedding := by rw [this]; exact Finset.mem_univ _
      simpa using hx
    have h := hqr μ hμ'
    have hex : 𝔼 y : ∀ a, G (E a), ep p (ρ (PE E y) + ∑ i, μ i * β.comp i (PE E y)) =
        𝔼 x : ∀ i, G i, ep p (ρ x + ∑ i, μ i * β.comp i x) :=
      Fintype.expect_equiv (PE E) _ _ (fun y => rfl)
    show ‖𝔼 y : ∀ a, G (E a), ep p (ρ (PE E y) + ∑ i, μ i * β.comp i (PE E y))‖ < _
    rw [hex]
    exact h
  have hz' : QE E z ∈ β'.zeroSet := by
    rw [hzs, PE_QE]; exact hz
  have hz0' : ρ (PE E (QE E z)) ≠ 0 := by rw [PE_QE]; exact hz0
  obtain ⟨⟨ψ', hψ1, hψ2, hψ3⟩, huniq⟩ := qr_extension k p (fun a : Fin k => G (E a)) H
    (fun y => ρ (PE E y)) hρ' m β' (fun y => φ (PE E y)) hφ' hqr' (QE E z) hz' hz0' h₀
  refine ⟨⟨fun x => ψ' (QE E x), ?_, ?_, ?_⟩, ?_⟩
  · have h := isMultilinearOn_comp_QE E hψ1
    refine h.mono ?_
    intro x hx
    show QE E x ∈ β'.zeroSet
    rw [hzs, PE_QE]; exact hx
  · intro x hx hρx
    have := hψ2 (QE E x) (by rw [hzs, PE_QE]; exact hx) (by rw [PE_QE]; exact hρx)
    simpa only [PE_QE] using this
  · simpa only [hz'] using hψ3
  · intro ψ₁ ψ₂ h1 e1 z1 h2 e2 z2 x hx
    have hz1 : ψ₁ (PE E (QE E z)) = h₀ := by rw [PE_QE]; exact z1
    have hz2 : ψ₂ (PE E (QE E z)) = h₀ := by rw [PE_QE]; exact z2
    have := huniq (fun y => ψ₁ (PE E y)) (fun y => ψ₂ (PE E y))
      (by refine (isMultilinearOn_comp_PE E h1).mono ?_; intro y hy; exact hy)
      (fun y hy hρy => e1 _ hy hρy) hz1
      (by refine (isMultilinearOn_comp_PE E h2).mono ?_; intro y hy; exact hy)
      (fun y hy hρy => e2 _ hy hρy) hz2 (QE E x) (by rw [hzs, PE_QE]; exact hx)
    simpa only [PE_QE] using this

end Main

end RestrictedAPInverse.Extension
