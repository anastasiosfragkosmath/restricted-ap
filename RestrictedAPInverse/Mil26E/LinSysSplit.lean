module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import RestrictedAPInverse.Multilinear.Rank

/-!
# [Mil26] §3: maximal independent combinations and the complementary basis

Source passages (arXiv:2609.33733v2/multihom2.tex):

* `lin-sys-vanishing`, quasirandom split (L1010-L1012; not proved in the source): `quasirandom_split` for `V` the mixed-linear map of the
  `P`-dependent forms of `α` together with the forms of `W ∩ Z`;
* `nonvanishing-or-variety-dichotomy`, biased quasirandom split (L1153; not proved in the source): `quasirandom_split` for `V` the
  mixed-linear map of `V` ((P ∖ {I})-dependent): the `σ_i = λ_i·α` are the `β_i` (the combinations that are not
  `η`-quasirandom w.r.t. `V`), the `μ_j·α` are the `ρ_j`; conclusion (4) of `quasirandom_split` is the printed claim that each
  `ρ_j` is `η`-quasirandom with respect to `V ∩ {β = 0} ∩ ⋂_{j' ≠ j} {ρ_{j'} = 0}` (the coefficients `a`, `b` with `b j = 0` are
  those of the extra forms `β_i`, `ρ_{j'}`);
* `linsystextns-induction`, biased quasirandom split (L1065-L1066): `bias_split` (the split by bias of the
  combination: `‖bias (λ_i·α)‖ ≥ η`, every combination outside `span(λ)` has `‖bias‖ < η`).

All three are the same linear algebra: for the "bad" set `B` of combinations `κ ∈ F_p^s` (`F_p = ZMod p`), a maximal
linearly independent subfamily `λ_1, …, λ_m` of `B` (obtained as a linearly independent subset with the same span,
`exists_maximal_split`) satisfies `B ⊆ span(λ)`; it is completed by `μ_1, …, μ_t` to a basis of `F_p^s`
(`Basis.sumExtend`). Then `{α = 0} = {λ_i·α = 0} ∩ {μ_j·α = 0}` (the combinations `e_l` are combinations of the basis), and every
`κ = ∑ a_i λ_i + ∑ b_j μ_j` with `b ≠ 0` lies outside `span(λ)` (`not_mem_span_lam`), hence outside `B`: it is not a bad
combination.

The printed text says "maximal linearly independent collection of combinations not `η`-quasirandom" and "completing to
a basis"; the unprinted derivation of the quasirandomness of the `ρ`'s from maximality is exactly `B ⊆ span(λ)`.
Deviation: the bias of a form on a nonempty coordinate set is a nonnegative real, so `bias ≥ η` is read as
`η ≤ ‖bias‖`.
-/

@[expose] public noncomputable section

open Module
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Split

variable {p : ℕ} [Fact p.Prime]

lemma sumExtend_inl' {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (i : ι) : Basis.sumExtend hs (Sum.inl i) = v i := by
  unfold Basis.sumExtend
  simp only [Basis.reindex_apply, Basis.coe_extend]
  rfl

/-- **Maximal independent collection and complementary basis.** For any set `B` of vectors of `F_p^s` there are linearly
independent `λ_1, …, λ_m ∈ B` and `μ_1, …, μ_t` (`m + t = s`) such that `(λ, μ)` is a basis `bs` of `F_p^s` and every
element of `B` lies in the span of the `λ`'s. -/
theorem exists_maximal_split {s : ℕ} (B : (Fin s → ZMod p) → Prop) :
    ∃ (m t : ℕ) (lam : Fin m → (Fin s → ZMod p)) (mu : Fin t → (Fin s → ZMod p))
      (bs : Basis (Fin m ⊕ Fin t) (ZMod p) (Fin s → ZMod p)),
      (∀ i, bs (Sum.inl i) = lam i) ∧ (∀ j, bs (Sum.inr j) = mu j) ∧ m + t = s ∧
      (∀ i, B (lam i)) ∧ ∀ κ, B κ → κ ∈ Submodule.span (ZMod p) (Set.range lam) := by
  classical
  obtain ⟨b, hbB, hspan, hli⟩ := exists_linearIndependent (ZMod p) {κ : Fin s → ZMod p | B κ}
  haveI : Finite b := Set.toFinite b
  haveI : Fintype b := Fintype.ofFinite b
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let lam : Fin (Fintype.card b) → (Fin s → ZMod p) := fun i => (e i : Fin s → ZMod p)
  have hlam : LinearIndependent (ZMod p) lam := hli.comp e e.injective
  let bs0 := Basis.sumExtend hlam
  haveI : Finite (Basis.sumExtendIndex hlam) := Set.toFinite _
  haveI : Fintype (Basis.sumExtendIndex hlam) := Fintype.ofFinite _
  let e2 : Fin (Fintype.card (Basis.sumExtendIndex hlam)) ≃ Basis.sumExtendIndex hlam :=
    (Fintype.equivFin _).symm
  let bs : Basis (Fin (Fintype.card b) ⊕ Fin (Fintype.card (Basis.sumExtendIndex hlam))) (ZMod p)
      (Fin s → ZMod p) := bs0.reindex (Equiv.sumCongr (Equiv.refl _) e2.symm)
  refine ⟨Fintype.card b, Fintype.card (Basis.sumExtendIndex hlam), lam,
    fun j => bs (Sum.inr j), bs, ?_, fun j => rfl, ?_, ?_, ?_⟩
  · intro i
    have h1 : bs (Sum.inl i) = bs0 (Sum.inl i) := by simp [bs]
    exact h1.trans (sumExtend_inl' hlam i)
  · have h := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    exact h.symm
  · intro i; exact hbB (e i).2
  · intro κ hκ
    have : κ ∈ Submodule.span (ZMod p) b := by
      rw [hspan]; exact Submodule.subset_span hκ
    have h2 : Submodule.span (ZMod p) b = Submodule.span (ZMod p) (Set.range lam) := by
      congr 1
      ext κ'
      constructor
      · intro h; exact ⟨e.symm ⟨κ', h⟩, by simp [lam]⟩
      · rintro ⟨i, rfl⟩; exact (e i).2
    rwa [← h2]

/-- A combination with a nonzero `μ`-coefficient is outside the span of the `λ`'s. -/
lemma not_mem_span_lam {s m t : ℕ} {lam : Fin m → (Fin s → ZMod p)} {mu : Fin t → (Fin s → ZMod p)}
    (bs : Basis (Fin m ⊕ Fin t) (ZMod p) (Fin s → ZMod p)) (hl : ∀ i, bs (Sum.inl i) = lam i)
    (hm : ∀ j, bs (Sum.inr j) = mu j) (a : Fin m → ZMod p) (b : Fin t → ZMod p) (hb : b ≠ 0) :
    (∑ i, a i • lam i + ∑ j, b j • mu j) ∉ Submodule.span (ZMod p) (Set.range lam) := by
  intro hmem
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, b j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  have hrange : Set.range lam = bs '' Set.range (Sum.inl : Fin m → Fin m ⊕ Fin t) := by
    ext κ
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, ⟨i, rfl⟩, hl i⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hl i).symm⟩
  rw [hrange, Basis.mem_span_image] at hmem
  have hrepr : bs.repr (∑ i, a i • lam i + ∑ j, b j • mu j) (Sum.inr j₀) = b j₀ := by
    simp [← hl, ← hm, map_add, map_sum, map_smul, Finsupp.single_apply]
  have hsupp : (Sum.inr j₀ : Fin m ⊕ Fin t) ∈
      (bs.repr (∑ i, a i • lam i + ∑ j, b j • mu j)).support := by
    rw [Finsupp.mem_support_iff, hrepr]; exact hj₀
  obtain ⟨i, hi⟩ := hmem hsupp
  exact Sum.inl_ne_inr hi

/-- The linear functional `κ ↦ ∑_l κ_l v_l`. -/
def combLin {s : ℕ} (v : Fin s → ZMod p) : (Fin s → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun κ := ∑ l, κ l * v l
  map_add' κ κ' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c κ := by simp [Finset.mul_sum, mul_assoc]

/-- The combination `κ · α = ∑_l κ_l α_l` of the components of `α`. -/
def comb {ι : Type*} {G : ι → Type*} {s : ℕ} (α : Fin s → (∀ i, G i) → ZMod p) (κ : Fin s → ZMod p) :
    (∀ i, G i) → ZMod p :=
  fun x => combLin (fun l => α l x) κ

/-- `{α = 0}` is the common zero set of the basis combinations. -/
lemma zero_iff_basis {ι : Type*} {G : ι → Type*} {s m t : ℕ} (α : Fin s → (∀ i, G i) → ZMod p)
    {lam : Fin m → (Fin s → ZMod p)} {mu : Fin t → (Fin s → ZMod p)}
    (bs : Basis (Fin m ⊕ Fin t) (ZMod p) (Fin s → ZMod p)) (hl : ∀ i, bs (Sum.inl i) = lam i)
    (hm : ∀ j, bs (Sum.inr j) = mu j) (x : ∀ i, G i) :
    (∀ l, α l x = 0) ↔ (∀ i, comb α (lam i) x = 0) ∧ ∀ j, comb α (mu j) x = 0 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩ <;> simp [comb, combLin, h]
  · rintro ⟨h1, h2⟩ l
    have hzero : combLin (fun l => α l x) = 0 := by
      refine bs.ext fun k => ?_
      rcases k with i | j
      · rw [hl]; exact h1 i
      · rw [hm]; exact h2 j
    have := congrArg (fun f => f (Pi.single l 1)) hzero
    simpa [combLin, Pi.single_apply] using this

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- **`lin-sys-vanishing` (`quasirandom-split`) and `nonvanishing-or-variety-dichotomy` (`biased-quasirandom-split`)**
([Mil26] L1010-L1012 and L1153): for the components `α_1, …, α_s` of a map and a mixed-linear map `V`, there are
`λ_1, …, λ_m, μ_1, …, μ_t` forming a basis of `F_p^s` (`m + t = s`) such that, with `σ_i = λ_i·α` and `ρ_j = μ_j·α`:
(2) no `σ_i` is `η`-quasirandom with respect to `V` (the biased part); (3) `{α = 0} = {σ = 0} ∩ {ρ = 0}`; (4) each `ρ_j` is
`η`-quasirandom with respect to `V` and the forms `σ_i`, `ρ_{j'}` (`j' ≠ j`): `‖𝔼 ω(ρ_j + ∑ a_i σ_i + ∑_{j'} b_{j'} ρ_{j'} +
∑ w_l V_l)‖ < η` whenever `b_j = 0`; (5) every nonzero combination of the `ρ`'s is `η`-quasirandom with respect to `V`. -/
theorem quasirandom_split (η : ℝ) {s r : ℕ} (α : Fin s → (∀ i, G i) → ZMod p) (V : MixedLinearMap p G r) :
    ∃ (m t : ℕ) (lam : Fin m → (Fin s → ZMod p)) (mu : Fin t → (Fin s → ZMod p))
      (bs : Basis (Fin m ⊕ Fin t) (ZMod p) (Fin s → ZMod p)),
      (∀ i, bs (Sum.inl i) = lam i) ∧ (∀ j, bs (Sum.inr j) = mu j) ∧ m + t = s ∧
      (∀ i, ¬ IsQuasirandomWrt p η (comb α (lam i)) V) ∧
      (∀ x, (∀ l, α l x = 0) ↔ (∀ i, comb α (lam i) x = 0) ∧ ∀ j, comb α (mu j) x = 0) ∧
      (∀ (j : Fin t) (w : Fin r → ZMod p) (a : Fin m → ZMod p) (b : Fin t → ZMod p), b j = 0 →
        ‖𝔼 x, ep p (comb α (mu j) x + ∑ i, a i * comb α (lam i) x + ∑ j', b j' * comb α (mu j') x +
          ∑ l, w l * V.comp l x)‖ < η) ∧
      IsQuasirandomMapWrt p η (fun j => comb α (mu j)) V := by
  obtain ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, hspan⟩ :=
    exists_maximal_split (p := p) (s := s) (fun κ => ¬ IsQuasirandomWrt p η (comb α κ) V)
  have hgood : ∀ κ, κ ∉ Submodule.span (ZMod p) (Set.range lam) → IsQuasirandomWrt p η (comb α κ) V := by
    intro κ hκ
    by_contra h
    exact hκ (hspan κ h)
  have hlin : ∀ (a : Fin m → ZMod p) (b : Fin t → ZMod p) (x : ∀ i, G i),
      comb α (∑ i, a i • lam i + ∑ j, b j • mu j) x =
        ∑ i, a i * comb α (lam i) x + ∑ j, b j * comb α (mu j) x := by
    intro a b x
    simp [comb, map_add, map_sum, map_smul]
  refine ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, fun x => zero_iff_basis α bs hl hm x, ?_, ?_⟩
  · intro j w a b hbj
    set b' : Fin t → ZMod p := b + Pi.single j 1 with hb'
    have hb'ne : b' ≠ 0 := by
      intro h
      have := congrFun h j
      simp [hb', hbj] at this
    have hq := hgood _ (not_mem_span_lam bs hl hm a b' hb'ne) w
    have e : ∀ x, comb α (∑ i, a i • lam i + ∑ j, b' j • mu j) x + ∑ l, w l * V.comp l x =
        comb α (mu j) x + ∑ i, a i * comb α (lam i) x + ∑ j', b j' * comb α (mu j') x +
          ∑ l, w l * V.comp l x := by
      intro x
      rw [hlin]
      simp only [hb', Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    simpa only [e] using hq
  · intro μ hμ w
    have hq := hgood _ (not_mem_span_lam bs hl hm 0 μ hμ) w
    have e : ∀ x, comb α (∑ i, (0 : Fin m → ZMod p) i • lam i + ∑ j, μ j • mu j) x =
        ∑ j, μ j * comb α (mu j) x := by
      intro x
      rw [hlin]
      simp
    simpa only [e] using hq

/-- **`linsystextns-induction` (`biased-quasirandom-split`)** ([Mil26] L1065-L1066), the split by bias: for the
components `α_1, …, α_s` there are `λ_1, …, λ_m, μ_1, …, μ_t` forming a basis of `F_p^s` such that `β_i = λ_i·α` has
`‖bias β_i‖ ≥ η`, every combination `κ·α` with `κ ∉ span(λ)` (in particular every nonzero combination of the
`ρ_j = μ_j·α`) has `‖bias‖ < η`, and `{α = 0} = {β = 0} ∩ {ρ = 0}`. -/
theorem bias_split (η : ℝ) {s : ℕ} (α : Fin s → (∀ i, G i) → ZMod p) :
    ∃ (m t : ℕ) (lam : Fin m → (Fin s → ZMod p)) (mu : Fin t → (Fin s → ZMod p))
      (bs : Basis (Fin m ⊕ Fin t) (ZMod p) (Fin s → ZMod p)),
      (∀ i, bs (Sum.inl i) = lam i) ∧ (∀ j, bs (Sum.inr j) = mu j) ∧ m + t = s ∧
      (∀ i, η ≤ ‖bias p (comb α (lam i))‖) ∧
      (∀ x, (∀ l, α l x = 0) ↔ (∀ i, comb α (lam i) x = 0) ∧ ∀ j, comb α (mu j) x = 0) ∧
      (∀ κ, κ ∉ Submodule.span (ZMod p) (Set.range lam) → ‖bias p (comb α κ)‖ < η) ∧
      ∀ μ : Fin t → ZMod p, μ ≠ 0 → ‖bias p (fun x => ∑ j, μ j * comb α (mu j) x)‖ < η := by
  obtain ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, hspan⟩ :=
    exists_maximal_split (p := p) (s := s) (fun κ => η ≤ ‖bias p (comb α κ)‖)
  refine ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, fun x => zero_iff_basis α bs hl hm x, ?_, ?_⟩
  · intro κ hκ
    by_contra h
    exact hκ (hspan κ (not_lt.1 h))
  · intro μ hμ
    have hmem := not_mem_span_lam bs hl hm 0 μ hμ
    have e : comb α (∑ i, (0 : Fin m → ZMod p) i • lam i + ∑ j, μ j • mu j) =
        fun x => ∑ j, μ j * comb α (mu j) x := by
      funext x
      simp [comb, map_add, map_sum, map_smul]
    by_contra h
    rw [← e] at h
    exact hmem (hspan _ (not_lt.1 h))

end Split

end RestrictedAPInverse.Mil26E
