module

public import RestrictedAPInverse.Mil26F.Phase3Defs

/-!
# [Mil26] The qr/str split: the structured and quasirandom parts of `α_x`

The qr/str split in `inductivemlbogstep` (arXiv:2609.33733v2/multihom2.tex L1569-L1570): "Extend the sequence
`λ_{x,1}, …, λ_{x,s_x}` to a basis with additional vectors `μ_{x,1}, …, μ_{x,r-s_x}` and define multilinear maps
`α^{qr}_x : G_I → F_p^{r-s_x}` and `α^{str}_x : G_I → F_p^{s_x}` by `α^{qr}_{x,i} = μ_{x,i}·α_x` and
`α^{str}_{x,i} = λ_{x,i}·α_x`. Define multilinear varieties in `G_I` by `Q_{a,x} = {α^{qr}_{x+a} = 0} ∩ {α^{qr}_x = 0}` and
`R_{a,x} = {α^{str}_{x+a} = 0} ∩ {α^{str}_x = 0}`."

* `exists_basis_extension`: an independent family of `F_p^r` extends to a basis (`Basis.sumExtend`); `exists_split`: the
  same for a family `x ↦ (λ_{x,i})_i` (the `s_x`, `t_x = r - s_x` depend on `x`);
* `MLBogData.alphaStr`, `alphaQr`: `α^{str}_{x,i} = λ_{x,i}·α_x`, `α^{qr}_{x,i} = μ_{x,i}·α_x` (forms on `I`);
* `MLBogData.Rvar`, `Qvar`: `R_{a,x}`, `Q_{a,x}` as mixed-linear maps with the coordinate set `I` for every component (the
  varieties of `G_I`, viewed in `G_{[k]}` as the product with `G_{[k] ∖ I}`), with `mem_zeroSet_Rvar`, `mem_zeroSet_Qvar`;
* `alpha_zero_iff`: `{α_x = 0} = {α^{str}_x = 0} ∩ {α^{qr}_x = 0}` (given a basis `(λ, μ)`), and
  `zeroSet_Rvar_inter_Qvar`: `R_{a,x} ∩ Q_{a,x} = {α_{x+a} = 0} ∩ {α_x = 0}`;
* `not_mem_lamSpan`: a combination `∑ a_i λ_{x,i} + ∑ b_j μ_{x,j}` with `b ≠ 0` is outside `Λ_x`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Ext

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

/-- **Extension of an independent family to a basis** (the qr/str split in `inductivemlbogstep`, [Mil26] L1569): the
independent vectors `λ_1, …, λ_s ∈ F_p^r` are completed by `μ_1, …, μ_t` (`s + t = r`) to a basis of `F_p^r`. -/
theorem exists_basis_extension {s : ℕ} (lam : Fin s → (Fin r → ZMod p)) (hlam : LinearIndependent (ZMod p) lam) :
    ∃ (t : ℕ) (mu : Fin t → (Fin r → ZMod p)) (bs : Basis (Fin s ⊕ Fin t) (ZMod p) (Fin r → ZMod p)),
      (∀ i, bs (Sum.inl i) = lam i) ∧ (∀ j, bs (Sum.inr j) = mu j) ∧ s + t = r := by
  classical
  let bs0 := Basis.sumExtend hlam
  haveI : Finite (Basis.sumExtendIndex hlam) := Set.toFinite _
  haveI : Fintype (Basis.sumExtendIndex hlam) := Fintype.ofFinite _
  let e2 : Fin (Fintype.card (Basis.sumExtendIndex hlam)) ≃ Basis.sumExtendIndex hlam :=
    (Fintype.equivFin _).symm
  let bs : Basis (Fin s ⊕ Fin (Fintype.card (Basis.sumExtendIndex hlam))) (ZMod p) (Fin r → ZMod p) :=
    bs0.reindex (Equiv.sumCongr (Equiv.refl _) e2.symm)
  refine ⟨Fintype.card (Basis.sumExtendIndex hlam), fun j => bs (Sum.inr j), bs, ?_, fun j => rfl, ?_⟩
  · intro i
    have h1 : bs (Sum.inl i) = bs0 (Sum.inl i) := by simp [bs]
    exact h1.trans (sumExtend_inl' hlam i)
  · have h := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    exact h.symm

/-- The extension for every `x ∈ G₀` at once (the sizes `s_x`, `t_x = r - s_x` depend on `x`). -/
theorem exists_split {G₀ : Type*} {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p))
    (hlam : ∀ x, LinearIndependent (ZMod p) (lam x)) :
    ∃ (t : G₀ → ℕ) (mu : ∀ x, Fin (t x) → (Fin r → ZMod p))
      (bs : ∀ x, Basis (Fin (s x) ⊕ Fin (t x)) (ZMod p) (Fin r → ZMod p)),
      (∀ x i, bs x (Sum.inl i) = lam x i) ∧ (∀ x j, bs x (Sum.inr j) = mu x j) ∧ ∀ x, s x + t x = r := by
  have h := fun x => exists_basis_extension (lam x) (hlam x)
  choose t mu bs h1 h2 h3 using h
  exact ⟨t, mu, bs, h1, h2, h3⟩

end Ext

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  (d : MLBogData p k m r G₀ G)

lemma isFormOn_comb_alpha (x : G₀) (v : Fin r → ZMod p) : IsFormOn p d.I (comb (d.α x) v) := by
  have : comb (d.α x) v = fun w => ∑ l ∈ Finset.univ, v l * d.α x l w := by
    funext w
    simp [comb, combLin]
  rw [this]
  exact Rank.isFormOn_sum _ _ fun l _ => Rank.isFormOn_const_mul (d.α_form x l) _

/-- `α^{str}_{x,i} = λ_{x,i}·α_x` ([Mil26] L1569-L1570), a form on `I`. -/
def alphaStr {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (x : G₀) (i : Fin (s x)) :
    (∀ i, G i) → ZMod p :=
  comb (d.α x) (lam x i)

/-- `α^{qr}_{x,i} = μ_{x,i}·α_x` ([Mil26] L1569-L1570), a form on `I`. -/
def alphaQr {t : G₀ → ℕ} (mu : ∀ x, Fin (t x) → (Fin r → ZMod p)) (x : G₀) (i : Fin (t x)) :
    (∀ i, G i) → ZMod p :=
  comb (d.α x) (mu x i)

/-- The variety `{comb α_x v_i = 0 : i}` (all components forms on `I`) as a mixed-linear map. -/
def combVar {s : ℕ} (x : G₀) (v : Fin s → (Fin r → ZMod p)) : MixedLinearMap p G s where
  supp _ := d.I
  comp i := comb (d.α x) (v i)
  isFormOn i := d.isFormOn_comb_alpha x (v i)

/-- **`R_{a,x} = {α^{str}_{x+a} = 0} ∩ {α^{str}_x = 0}`** ([Mil26] L1570). -/
def Rvar {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (a x : G₀) :
    MixedLinearMap p G (s (x + a) + s x) :=
  (d.combVar (x + a) (lam (x + a))).append (d.combVar x (lam x))

/-- **`Q_{a,x} = {α^{qr}_{x+a} = 0} ∩ {α^{qr}_x = 0}`** ([Mil26] L1570). -/
def Qvar {t : G₀ → ℕ} (mu : ∀ x, Fin (t x) → (Fin r → ZMod p)) (a x : G₀) :
    MixedLinearMap p G (t (x + a) + t x) :=
  (d.combVar (x + a) (mu (x + a))).append (d.combVar x (mu x))

lemma Rvar_isDependent {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (a x : G₀) :
    (d.Rvar lam a x).IsDependent {J | J = d.I} :=
  MixedLinearMap.IsDependent.append (fun _ => rfl) (fun _ => rfl)

lemma mem_zeroSet_Rvar {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (a x : G₀) (y : ∀ i, G i) :
    y ∈ (d.Rvar lam a x).zeroSet ↔
      (∀ i, d.alphaStr lam (x + a) i y = 0) ∧ ∀ i, d.alphaStr lam x i y = 0 := by
  unfold Rvar
  rw [MixedLinearMap.zeroSet_append]
  rfl

lemma mem_zeroSet_Qvar {t : G₀ → ℕ} (mu : ∀ x, Fin (t x) → (Fin r → ZMod p)) (a x : G₀) (y : ∀ i, G i) :
    y ∈ (d.Qvar mu a x).zeroSet ↔
      (∀ i, d.alphaQr mu (x + a) i y = 0) ∧ ∀ i, d.alphaQr mu x i y = 0 := by
  unfold Qvar
  rw [MixedLinearMap.zeroSet_append]
  rfl

/-- `{α_x = 0} = {α^{str}_x = 0} ∩ {α^{qr}_x = 0}` for a basis `(λ_x, μ_x)` of `F_p^r`. -/
lemma alpha_zero_iff {s t : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)}
    {mu : ∀ x, Fin (t x) → (Fin r → ZMod p)} (bs : ∀ x, Basis (Fin (s x) ⊕ Fin (t x)) (ZMod p) (Fin r → ZMod p))
    (hl : ∀ x i, bs x (Sum.inl i) = lam x i) (hm : ∀ x j, bs x (Sum.inr j) = mu x j) (x : G₀) (y : ∀ i, G i) :
    (∀ l, d.α x l y = 0) ↔ (∀ i, d.alphaStr lam x i y = 0) ∧ ∀ j, d.alphaQr mu x j y = 0 :=
  zero_iff_basis (d.α x) (bs x) (hl x) (hm x) y

/-- `R_{a,x} ∩ Q_{a,x} = {α_{x+a} = 0} ∩ {α_x = 0}`. -/
lemma zeroSet_Rvar_inter_Qvar {s t : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)}
    {mu : ∀ x, Fin (t x) → (Fin r → ZMod p)} (bs : ∀ x, Basis (Fin (s x) ⊕ Fin (t x)) (ZMod p) (Fin r → ZMod p))
    (hl : ∀ x i, bs x (Sum.inl i) = lam x i) (hm : ∀ x j, bs x (Sum.inr j) = mu x j) (a x : G₀) :
    (d.Rvar lam a x).zeroSet ∩ (d.Qvar mu a x).zeroSet =
      {y | (∀ l, d.α (x + a) l y = 0) ∧ ∀ l, d.α x l y = 0} := by
  ext y
  simp only [Set.mem_inter_iff, mem_zeroSet_Rvar, mem_zeroSet_Qvar, Set.mem_ofPred_eq,
    d.alpha_zero_iff bs hl hm (x + a) y, d.alpha_zero_iff bs hl hm x y]
  tauto

/-- A combination `∑ a_i λ_{x,i} + ∑ b_j μ_{x,j}` with `b ≠ 0` lies outside `Λ_x = ⟨λ_{x,i}⟩`. -/
lemma not_mem_lamSpan {s t : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)}
    {mu : ∀ x, Fin (t x) → (Fin r → ZMod p)} (bs : ∀ x, Basis (Fin (s x) ⊕ Fin (t x)) (ZMod p) (Fin r → ZMod p))
    (hl : ∀ x i, bs x (Sum.inl i) = lam x i) (hm : ∀ x j, bs x (Sum.inr j) = mu x j) (x : G₀)
    (a : Fin (s x) → ZMod p) (b : Fin (t x) → ZMod p) (hb : b ≠ 0) :
    (∑ i, a i • lam x i + ∑ j, b j • mu x j) ∉ lamSpan lam x :=
  not_mem_span_lam (bs x) (hl x) (hm x) a b hb

end MLBogData

end RestrictedAPInverse.Mil26F
