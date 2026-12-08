module

public import RestrictedAPInverse.Frozen.Mil26.Invhomm
public import RestrictedAPInverse.Multilinear.Basic
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.Combinatorics.Additive.Energy

/-!
# [Mil26] Theorem 4, base case

Base case of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L1997, "The base case follows from Theorem
`invhomm`"): `strFmult_base_case`, the statement of the frozen `Mil26.strFmult` for one variable (`k = 1`), proved from
`Mil26.invhomm`.

The source does not prove the verification of the hypothesis of `invhomm`; it is proved here: a Freiman homomorphism on `A ⊆ G` satisfies
the equality on all triples `(x, y, a)` with `x, y, x + a, y + a ∈ A`, and there are at least `|A|⁴/|G|` of them
(`card_pow_four_le_triples`: the additive energy of `A` is at least `|A|⁴/|A + A|`, and each energy quadruple gives a
triple). With `|A| ≥ c|G|` this is `c⁴|G|³`, so `invhomm` applies with `c⁴`, and `(c⁴)^{C₀} ≥ qpLower ⌈4C₀⌉ 1 c`.
-/

@[expose] public noncomputable section

open scoped BigOperators Combinatorics.Additive Pointwise

namespace RestrictedAPInverse.Mil26F

open Finset

section OneGroup

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]

open Classical in
/-- The triple set of `invhomm` for a Freiman homomorphism: all four membership conditions imply the equality, and
the number of such triples is at least the additive energy, hence at least `|A|^4/|G|`. -/
lemma card_pow_four_le_triples (A : Finset G) (φ : G → H)
    (hφ : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A, a₁ + a₂ = a₃ + a₄ → φ a₁ + φ a₂ = φ a₃ + φ a₄) :
    (A.card : ℝ) ^ 4 ≤ (Fintype.card G : ℝ) *
      ((Finset.univ.filter fun t : G × G × G =>
          t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
            φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) := by
  have h1 : A.card ^ 2 * A.card ^ 2 ≤ (A + A).card * E[A, A] := le_card_add_mul_addEnergy A A
  have h2 : (A + A).card ≤ Fintype.card G := Finset.card_le_univ _
  have h3 : E[A, A] ≤ (Finset.univ.filter fun t : G × G × G =>
          t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
            φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card := by
    unfold Finset.addEnergy
    refine Finset.card_le_card_of_injOn (fun x => (x.2.2, x.2.1, x.1.1 - x.2.2)) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨⟨h11, h12⟩, h21, h22⟩, hq⟩ := hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have e1 : x.2.2 + (x.1.1 - x.2.2) = x.1.1 := by abel
      have e2 : x.2.1 + (x.1.1 - x.2.2) = x.1.2 := by
        have : x.1.1 + x.2.1 = x.1.2 + x.2.2 := hq
        rw [show x.2.1 + (x.1.1 - x.2.2) = (x.1.1 + x.2.1) - x.2.2 by abel, this]
        abel
      rw [e1, e2]
      refine ⟨h22, h21, h11, h12, ?_⟩
      have := hφ _ h11 _ h21 _ h12 _ h22 hq
      rw [sub_eq_sub_iff_add_eq_add]
      exact this
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx hy
      have hq1 : x.1.1 + x.2.1 = x.1.2 + x.2.2 := hx.2
      have hq2 : y.1.1 + y.2.1 = y.1.2 + y.2.2 := hy.2
      have a1 : x.1.1 = y.1.1 := by
        rw [h1] at h3
        exact sub_left_inj.mp h3
      have a2 : x.1.2 = y.1.2 := by
        have : x.1.2 = x.1.1 + x.2.1 - x.2.2 := by rw [hq1]; abel
        have this2 : y.1.2 = y.1.1 + y.2.1 - y.2.2 := by rw [hq2]; abel
        rw [this, this2, a1, h1, h2]
      exact Prod.ext (Prod.ext a1 a2) (Prod.ext h2 h1)
  have h4 : ((A.card : ℝ)) ^ 4 ≤ (Fintype.card G : ℝ) * (E[A, A] : ℕ) := by
    have := (by exact_mod_cast h1 : ((A.card : ℝ)) ^ 2 * (A.card : ℝ) ^ 2 ≤ ((A + A).card : ℝ) * (E[A, A] : ℕ))
    calc (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by ring
      _ ≤ _ := this
      _ ≤ _ := by gcongr
  refine h4.trans ?_
  gcongr

end OneGroup

section Transport

variable (G : Fin 1 → Type) [∀ i, AddCommGroup (G i)]

lemma update_default (x : ∀ i, G i) (a : G default) :
    Function.update x default a = (AddEquiv.piUnique G).symm a := by
  funext i
  have hi : i = default := Subsingleton.elim _ _
  subst hi
  simp
  rfl

end Transport

open Classical in
/-- **The base case of Theorem 4** (`arXiv:2609.33733v2/multihom2.tex` L1997, "The base case follows from Theorem `invhomm`"):
the statement of `Mil26.strFmult` for `k = 1` (one variable `G 0`); a Freiman multihomomorphism on `S ⊆ G_0` of density
`c` agrees with a global affine map on at least `qpLower C A c · |G_0|` points of `S`. The constants depend only on `p`.
(The frozen `strFmult` itself is not imported.) -/
theorem strFmult_base_case (p : ℕ) [Fact p.Prime] :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin 1 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) := by
  obtain ⟨C0, hC0, hinv⟩ := Mil26.invhomm p
  refine ⟨(⌈4 * C0⌉₊ : ℝ), 1, ?_, one_pos, ?_⟩
  · have : 0 < ⌈4 * C0⌉₊ := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  intro G _ _ _ H _ _ _ S c hc hS φ hφ
  let e := AddEquiv.piUnique G
  have hcard : Fintype.card (∀ i, G i) = Fintype.card (G default) := Fintype.card_congr e.toEquiv
  have hpos : 0 < Fintype.card (∀ i, G i) := Fintype.card_pos
  have hSle : S.card ≤ Fintype.card (∀ i, G i) := Finset.card_le_univ _
  have hc1 : c ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have : (Fintype.card (∀ i, G i) : ℝ) < c * Fintype.card (∀ i, G i) := by
      have : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast hpos
      nlinarith
    have h2 : (S.card : ℝ) ≤ Fintype.card (∀ i, G i) := by exact_mod_cast hSle
    linarith
  let A : Finset (G default) := S.map e.toEquiv.toEmbedding
  let φ' : G default → H := φ ∘ e.symm
  have hAcard : A.card = S.card := Finset.card_map _
  have hmem : ∀ a, a ∈ A ↔ e.symm a ∈ S := by
    intro a
    simp only [A, Finset.mem_map_equiv]
    simp
  have hφ' : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A, a₁ + a₂ = a₃ + a₄ → φ' a₁ + φ' a₂ = φ' a₃ + φ' a₄ := by
    intro a₁ h₁ a₂ h₂ a₃ h₃ a₄ h₄ hq
    have := hφ default (e.symm 0) a₁ a₂ a₃ a₄ hq
    simp only [update_default] at this
    exact this ((hmem _).1 h₁) ((hmem _).1 h₂) ((hmem _).1 h₃) ((hmem _).1 h₄)
  have hcnt := card_pow_four_le_triples A φ' hφ'
  have hApos : (0 : ℝ) < Fintype.card (G default) := by exact_mod_cast (hcard ▸ hpos)
  have hAS : c * (Fintype.card (G default) : ℝ) ≤ A.card := by
    rw [hAcard, ← hcard]; exact hS
  have hN : c ^ 4 * (Fintype.card (G default) : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun t : G default × G default × G default =>
          t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
            φ' (t.1 + t.2.2) - φ' t.1 = φ' (t.2.1 + t.2.2) - φ' t.2.1).card : ℝ) := by
    have h1 : (c * Fintype.card (G default)) ^ 4 ≤ (A.card : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hAS 4
    refine le_of_mul_le_mul_left ?_ hApos
    calc (Fintype.card (G default) : ℝ) * (c ^ 4 * (Fintype.card (G default) : ℝ) ^ 3)
        = (c * Fintype.card (G default)) ^ 4 := by ring
      _ ≤ _ := h1.trans hcnt
  obtain ⟨Φ', hΦ'aff, hΦ'cnt⟩ := hinv (G default) H A φ' (c ^ 4) (by positivity) hN
  refine ⟨Φ' ∘ e, ?_, ?_⟩
  · intro d x a b c'
    have hd : d = default := Subsingleton.elim _ _
    subst hd
    simp only [Function.comp, update_default]
    exact hΦ'aff a b c'
  · have hm : (qpLower (⌈4 * C0⌉₊ : ℝ) 1 c) ≤ (c ^ 4) ^ C0 := by
      refine (qpLower_le_pow hc ⌈4 * C0⌉₊).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_natCast c 4, ← Real.rpow_mul hc.le]
      refine Real.rpow_le_rpow_of_exponent_ge hc hc1 ?_
      push_cast
      exact Nat.le_ceil _
    have hcnt2 : ((A.filter fun x => φ' x = Φ' x).card : ℝ) ≤
        ((S.filter fun x => φ x = (Φ' ∘ e) x).card : ℝ) := by
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun a => e.symm a) ?_ ?_)
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
        refine ⟨(hmem a).1 ha.1, ?_⟩
        simpa [φ'] using ha.2
      · intro a _ b _ h
        exact e.symm.injective h
    have h5 : qpLower (⌈4 * C0⌉₊ : ℝ) 1 c * Fintype.card (∀ i, G i) ≤
        (c ^ 4) ^ C0 * Fintype.card (G default) := by
      rw [hcard]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    exact h5.trans (hΦ'cnt.trans hcnt2)

end RestrictedAPInverse.Mil26F
