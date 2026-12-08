module

public import RestrictedAPInverse.Extension.Prelim
public import RestrictedAPInverse.Combinatorics.SixPath
public import RestrictedAPInverse.Frozen.MLExt.QrExtension
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Ring

/-!
# [Mil26] §2 preliminaries

Source passages (arXiv:2609.33733v2/multihom2.tex):

* `lowcodsize` (L541-L543): `lowcodsize`, from `varSize_mixed`;
* `gowerspathssingle` (L488): `gowerspathssingle`, the 6-path lemma with the corrected constants;
* `nonzeromapslemma` (L641-L649) and its coordinatewise induction: `nonzeromapslemma`,
  `nonzeromap_coordinatewise`;
* `qrConditionForExtensions` (L660) and `qrExtension` (L656-L661): `QrExtCondition`, `qrExtension`.

Namespace `RestrictedAPInverse.Mil26E` (the namespace `RestrictedAPInverse.Mil26` holds the frozen exports).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset

section LowCod

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **`Mil26.lowcodsize`** ([Mil26] L541-L543): a multilinear variety `V = {β = 0} ⊆ G_{[k]}` of codimension `r`
(`β` a mixed-linear map with `r` components, `k = |ι|`) has `|V| ≥ p^{-kr}|G_{[k]}|`.

Reading: "multilinear variety" is read as a variety of a *homogeneous* mixed-linear map (every component is a form on a
nonempty set of coordinates, `MixedLinearMap.IsHomogeneous`), the reading under which `0 ∈ V` (a form on the empty set
is a constant, and `{1 = 0}` is empty). -/
theorem lowcodsize {r : ℕ} (β : MixedLinearMap p G r) (hβ : β.IsHomogeneous) :
    ((p : ℝ) ^ (Fintype.card ι * r))⁻¹ * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) :=
  Extension.varSize_mixed β ⟨0, MixedLinearMap.zero_mem_zeroSet hβ⟩

end LowCod

section GowersPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`gowerspathssingle`** ([Mil26] L488 = [QPU4] Lemma 6 = `QPU4.gowerspathssingle`): a graph on `n` vertices with at
least `c n²` edges has a vertex set `X`, `|X| ≥ 2^{-5} c n`, such that any two vertices of `X` are joined by at least
`2^{-37} c^{11} n^5` paths (walks) of length 6.

Deviation from the printed statement (`2^{-35} c^9 n^5`): the constants here are
the ones proved. The hypothesis `0 < c` is implicit in the source. -/
theorem gowerspathssingle (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hn : Fintype.card V = n) (c : ℝ) (hc : 0 < c) (hE : c * (n : ℝ) ^ 2 ≤ #G.edgeFinset) :
    ∃ X : Finset V, 1 / 2 ^ 5 * c * n ≤ (#X : ℝ) ∧
      ∀ x ∈ X, ∀ y ∈ X, 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤
        (#(G.finsetWalkLength 6 x y) : ℝ) :=
  Combinatorics.gowerspathssingle G n hn c hc hE

end GowersPaths

section NonzeroMaps

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]

/-- A nonzero additive map `f : A → H` on a finite group is nonzero at at least half of the points. -/
lemma card_ne_zero_of_addMonoidHom {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq H]
    (f : A →+ H) (t₀ : A) (ht₀ : f t₀ ≠ 0) :
    (Fintype.card A : ℝ) ≤ 2 * ((univ.filter fun t => f t ≠ 0).card : ℝ) := by
  classical
  have hK : f.ker ≠ ⊤ := fun h => ht₀ (by
    have : t₀ ∈ f.ker := h ▸ AddSubgroup.mem_top t₀
    exact this)
  have h1 := AddSubgroup.card_mul_index f.ker
  have hidx : f.ker.index ≠ 1 := fun h => hK (AddSubgroup.index_eq_one.1 h)
  have hidx0 : f.ker.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have h2 : 2 ≤ f.ker.index := by omega
  have hkc : Nat.card f.ker = (univ.filter fun t => f t = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  have hsplit : (univ.filter fun t => f t = 0).card + (univ.filter fun t => f t ≠ 0).card =
      Fintype.card A := by
    rw [← Finset.card_univ]
    exact (Finset.card_filter_add_card_filter_not (s := (univ : Finset A)) (fun t => f t = 0))
  rw [Nat.card_eq_fintype_card (α := A)] at h1
  have h3 : 2 * (univ.filter fun t => f t = 0).card ≤ Fintype.card A := by
    rw [← h1, ← hkc, Nat.card_eq_fintype_card]
    calc 2 * Fintype.card f.ker ≤ f.ker.index * Fintype.card f.ker := Nat.mul_le_mul_right _ h2
      _ = _ := Nat.mul_comm _ _
  have : Fintype.card A ≤ 2 * (univ.filter fun t => f t ≠ 0).card := by omega
  exact_mod_cast this

omit [Fintype ι] in
/-- A multilinear map restricted to a line is an additive map. -/
def lineHom (φ : (∀ i, G i) → H) (hφ : IsMultilinearOn Set.univ φ) (y : ∀ i, G i) (a : ι) : G a →+ H :=
  AddMonoidHom.mk' (fun t => φ (Function.update y a t)) (fun t s => by
    have := hφ a y t s (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    simpa using this.symm)

open Classical in
/-- **`nonzeromapslemma` (coordinatewise induction)** ([Mil26] L646-L648): if `φ x₀ ≠ 0` and `S` is a set of
coordinates, then freeing the coordinates of `S` gives at least `2^{-|S|}∏_{i∈S}|G_i|` points `y` with `φ y ≠ 0`. -/
theorem nonzeromap_coordinatewise (φ : (∀ i, G i) → H) (hφ : IsMultilinearOn Set.univ φ)
    (x₀ : ∀ i, G i) (hx₀ : φ x₀ ≠ 0) (S : Finset ι) :
    ∏ i ∈ S, (Fintype.card (G i) : ℝ) ≤
      2 ^ S.card * ((univ.filter fun y : ∀ i, G i => (∀ i ∉ S, y i = x₀ i) ∧ φ y ≠ 0).card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    have : 1 ≤ (univ.filter fun y : ∀ i, G i => (∀ i ∉ (∅ : Finset ι), y i = x₀ i) ∧ φ y ≠ 0).card := by
      apply Finset.card_pos.2
      exact ⟨x₀, by simp [hx₀]⟩
    have h1 : (1 : ℝ) ≤
        ((univ.filter fun y : ∀ i, G i => (∀ i ∉ (∅ : Finset ι), y i = x₀ i) ∧ φ y ≠ 0).card : ℝ) := by
      exact_mod_cast this
    simpa using h1
  | insert a S ha ih =>
    set A : Finset (∀ i, G i) := univ.filter fun y : ∀ i, G i => (∀ i ∉ S, y i = x₀ i) ∧ φ y ≠ 0 with hA
    set A' : Finset (∀ i, G i) :=
      univ.filter fun y : ∀ i, G i => (∀ i ∉ insert a S, y i = x₀ i) ∧ φ y ≠ 0 with hA'
    set T : (∀ i, G i) → Finset (G a) := fun y => univ.filter fun t => φ (Function.update y a t) ≠ 0 with hT
    have hline : ∀ y ∈ A, (Fintype.card (G a) : ℝ) ≤ 2 * (T y).card := by
      intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      have := card_ne_zero_of_addMonoidHom (lineHom φ hφ y a) (y a) (by
        show φ (Function.update y a (y a)) ≠ 0
        rw [Function.update_eq_self]; exact hy'.2)
      simpa [lineHom, hT] using this
    have hinj : ∑ y ∈ A, (T y).card ≤ A'.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun z => Function.update z.1 a z.2) ?_ ?_
      · rintro ⟨y, t⟩ hz
        simp only [Finset.mem_sigma, Finset.mem_coe] at hz
        obtain ⟨hy, ht⟩ := hz
        have hy' := (Finset.mem_filter.1 hy).2
        have ht' := (Finset.mem_filter.1 ht).2
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hA']
        refine ⟨fun i hi => ?_, ht'⟩
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hia]
        exact hy'.1 i (fun h => hi (Finset.mem_insert_of_mem h))
      · rintro ⟨y, t⟩ hz ⟨y', t'⟩ hz' h
        simp only [Finset.mem_coe, Finset.mem_sigma] at hz hz'
        have h1 := (Finset.mem_filter.1 hz.1).2
        have h1' := (Finset.mem_filter.1 hz'.1).2
        have e : t = t' := by
          have := congrFun h a
          simpa using this
        subst e
        have hya : y a = y' a := by rw [h1.1 a ha, h1'.1 a ha]
        have : y = y' := by
          calc y = Function.update (Function.update y a t) a (y a) := by simp
            _ = Function.update (Function.update y' a t) a (y' a) := by simp only [h, hya]
            _ = y' := by simp
        subst this
        rfl
    have hsum : (A.card : ℝ) * Fintype.card (G a) ≤ 2 * A'.card := by
      calc (A.card : ℝ) * Fintype.card (G a) = ∑ y ∈ A, (Fintype.card (G a) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ A, 2 * ((T y).card : ℝ) := Finset.sum_le_sum hline
        _ = 2 * ((∑ y ∈ A, (T y).card : ℕ) : ℝ) := by push_cast; rw [Finset.mul_sum]
        _ ≤ 2 * A'.card := by
          have : ((∑ y ∈ A, (T y).card : ℕ) : ℝ) ≤ A'.card := by exact_mod_cast hinj
          linarith
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hGa : (0 : ℝ) ≤ Fintype.card (G a) := Nat.cast_nonneg _
    calc (Fintype.card (G a) : ℝ) * ∏ i ∈ S, (Fintype.card (G i) : ℝ)
        ≤ (Fintype.card (G a) : ℝ) * (2 ^ S.card * A.card) := mul_le_mul_of_nonneg_left ih hGa
      _ = 2 ^ S.card * ((A.card : ℝ) * Fintype.card (G a)) := by ring
      _ ≤ 2 ^ S.card * (2 * A'.card) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 ^ S.card * 2 * A'.card := by ring

open Classical in
/-- **`Mil26.nonzeromapslemma`** ([Mil26] L641-L649): a non-zero global multilinear map `φ : G_{[k]} → H` is non-zero
at at least `2^{-k}|G_{[k]}|` points (`k = |ι|`; only additivity in each coordinate is used, so the groups need not
be vector spaces). -/
theorem nonzeromapslemma (φ : (∀ i, G i) → H) (hφ : IsMultilinearOn Set.univ φ) (hne : ∃ x, φ x ≠ 0) :
    (Fintype.card (∀ i, G i) : ℝ) ≤ 2 ^ Fintype.card ι * ((univ.filter fun x => φ x ≠ 0).card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h := nonzeromap_coordinatewise φ hφ x₀ hx₀ Finset.univ
  simpa [Fintype.card_pi] using h

end NonzeroMaps

section QrExt

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- The threshold of display `Mil26.eq.qrConditionForExtensions` ([Mil26] L660):
`(1/(2k²)) p^{-(2k²+k+1) 2^{2k+3} (m+1)}`. -/
def qrExtThreshold (p k m : ℕ) : ℝ :=
  1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹

/-- **`Mil26.eq.qrConditionForExtensions`** ([Mil26] L660): for every `λ ∈ F_p^{𝓘}` (a coefficient vector supported on
`𝓘 = {i : I_i = [k]}`), the average `𝔼 ω(ρ + ∑_{i ∈ 𝓘} λ_i β_i)` is below `qrExtThreshold p k m`. As in the frozen
`MLExt.qrExtension` the printed average (a nonnegative real) is written with `‖·‖`. -/
def QrExtCondition (p k m : ℕ) (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) : Prop :=
  ∀ μ : Fin m → ZMod p, (∀ i, β.supp i ≠ Finset.univ → μ i = 0) →
    ‖𝔼 x, ep p (ρ x + ∑ i, μ i * β.comp i x)‖ < qrExtThreshold p k m

/-- **`Mil26.qrExtension`** ([Mil26] L656-L661 = [MultilinearExtensions] Theorem 3.1): the extension criterion for
MM-`r`-maps, with the statement and carriers of the proved `RestrictedAPInverse.MLExt.qrExtension` (to which this is a
bridge); the hypothesis `hqr` is the display `Mil26.eq.qrConditionForExtensions` (`QrExtCondition`). -/
theorem qrExtension (k : ℕ) (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
    (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ) (m : ℕ) (β : MixedLinearMap p G m)
    (φ : (∀ i, G i) → H) (hφ : IsMultilinearOn {x | x ∈ β.zeroSet ∧ ρ x = 0} φ)
    (hqr : QrExtCondition p k m ρ β)
    (z : ∀ i, G i) (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) (h₀ : H) :
    (∃ ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet ψ ∧
        (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀) ∧
      ∀ ψ ψ' : (∀ i, G i) → H,
        IsMultilinearOn β.zeroSet ψ → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) → ψ z = h₀ →
        IsMultilinearOn β.zeroSet ψ' → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ' x = φ x) → ψ' z = h₀ →
        ∀ x ∈ β.zeroSet, ψ x = ψ' x :=
  RestrictedAPInverse.MLExt.qrExtension k p G H ρ hρ m β φ hφ hqr z hz hz0 h₀

end QrExt

end RestrictedAPInverse.Mil26E
