module

public import RestrictedAPInverse.GM.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic

/-!
# [GM] Theorem `FreBSG` from [Mil26] `invhomm`
[GM] L785-L787 states, without proof ("using Sanders"), that a map `ψ : A → H` respecting at least `c|G|³` additive
quadruples in `A` agrees with an affine map at `exp(-(log c⁻¹)^{O(1)})|G|` points of `A`. The route taken here is [Mil26]
`invhomm` (the frozen statement `RestrictedAPInverse/Frozen/Mil26/Invhomm.lean`, not importable here):

* `GM.InvhommStmt` — the statement of `Mil26.invhomm`, copied verbatim as a `Prop`.
* `GM.card_quads_eq_card_triples` — the specialization step: the identification of quadruples `(x₁,x₂,x₃,x₄)` with
  `x₁ + x₂ = x₃ + x₄` and triples `(x, y, a)` with `x, y, x + a, y + a ∈ A` via `(x + a, y, x, y + a)`, with
  `ψ(x₁) + ψ(x₂) = ψ(x₃) + ψ(x₄) ⟺ ψ(x + a) - ψ(x) = ψ(y + a) - ψ(y)`.
* `GM.freBSG_of_invhomm` — the content of `FreBSG`, **conditional** on `InvhommStmt p`: `c^C ≥ exp(-C (log(2/c))^1)`
  absorbs the constants. It is a conditional helper (distinct name) and does not stand for `FreBSG` itself while `invhomm` is
  unproved; the root assembly instantiates it with `Mil26.invhomm p`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse
namespace GM

open Classical in
/-- The statement of [Mil26] `invhomm`, copied from the frozen statement
`RestrictedAPInverse/Frozen/Mil26/Invhomm.lean`. -/
def InvhommStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℝ, 0 < C ∧
      ∀ (G H : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset G) (φ : G → H) (c : ℝ), 0 < c →
        c * (Fintype.card G : ℝ) ^ 3 ≤
          ((Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) →
          ∃ Φ : G → H, (∀ a b c : G, Φ (a + b - c) = Φ a + Φ b - Φ c) ∧
            c ^ C * Fintype.card G ≤ ((A.filter fun x => φ x = Φ x).card : ℝ)

section

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

open Classical in
omit [Fintype H] in
/-- **`FreBSG`, specialization step** ([GM] L787): additive quadruples in `A` respected
by `ψ` are in bijection with triples `(x, y, a)` with `x, y, x + a, y + a ∈ A` and
`ψ(x + a) - ψ(x) = ψ(y + a) - ψ(y)`, via `(x₁, x₂, x₃, x₄) = (x + a, y, x, y + a)`, `a = x₁ - x₃`. -/
theorem card_quads_eq_card_triples (A : Finset G) (ψ : G → H) :
    (Finset.univ.filter fun q : G × G × G × G =>
        q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ψ q.1 + ψ q.2.1 = ψ q.2.2.1 + ψ q.2.2.2).card =
    (Finset.univ.filter fun t : G × G × G =>
        t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
          ψ (t.1 + t.2.2) - ψ t.1 = ψ (t.2.1 + t.2.2) - ψ t.2.1).card := by
  refine Finset.card_nbij' (fun q => (q.2.2.1, q.2.1, q.1 - q.2.2.1))
    (fun t => (t.1 + t.2.2, t.2.1, t.1, t.2.1 + t.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x1, x2, x3, x4⟩ hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    have e : x3 + (x1 - x3) = x1 := by abel
    have e' : x2 + (x1 - x3) = x4 := by
      have : x2 + (x1 - x3) = (x1 + x2) - x3 := by abel
      rw [this, h5]; abel
    rw [e, e']
    refine ⟨h3, h2, h1, h4, ?_⟩
    have : ψ x1 + ψ x2 = ψ x3 + ψ x4 := h6
    calc ψ x1 - ψ x3 = (ψ x1 + ψ x2) - (ψ x3 + ψ x2) := by abel
      _ = (ψ x3 + ψ x4) - (ψ x3 + ψ x2) := by rw [this]
      _ = ψ x4 - ψ x2 := by abel
  · rintro ⟨x, y, a⟩ ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    refine ⟨h3, h2, h1, h4, by abel, ?_⟩
    calc ψ (x + a) + ψ y = (ψ (x + a) - ψ x) + ψ x + ψ y := by abel
      _ = (ψ (y + a) - ψ y) + ψ x + ψ y := by rw [h5]
      _ = ψ x + ψ (y + a) := by abel
  · rintro ⟨x1, x2, x3, x4⟩ hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    have e : x3 + (x1 - x3) = x1 := by abel
    have e' : x2 + (x1 - x3) = x4 := by
      have : x2 + (x1 - x3) = (x1 + x2) - x3 := by abel
      rw [this, h5]; abel
    simp only [e, e']
  · rintro ⟨x, y, a⟩ ht
    simp

end

open Classical in
/-- **`GM.FreBSG`** ([GM] L785-L787), conditional on `invhomm`: there are constants `C > 0`, `A ≥ 1` (depending only on `p`)
such that for finite `𝔽_p`-vector spaces `G, H`, `A ⊆ G`, `ψ : A → H` (a map `G → H`, only its values on `A` matter) respecting at
least `c|G|³` additive quadruples in `A⁴` and `c > 0`, there is an affine `α : G → H` with
`#{x ∈ A : α x = ψ x} ≥ exp(-C (log(2/c))^A) |G|`. -/
theorem freBSG_of_invhomm (p : ℕ) [Fact p.Prime] (hinv : InvhommStmt p) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
      ∀ (G H : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [AddCommGroup H] [Module (ZMod p) H]
        [Fintype H] (A' : Finset G) (ψ : G → H) (c : ℝ), 0 < c →
        c * (Fintype.card G : ℝ) ^ 3 ≤
          ((Finset.univ.filter fun q : G × G × G × G =>
            q.1 ∈ A' ∧ q.2.1 ∈ A' ∧ q.2.2.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ψ q.1 + ψ q.2.1 = ψ q.2.2.1 + ψ q.2.2.2).card : ℝ) →
        ∃ α : G → H, IsAffineMap α ∧
          Real.exp (-(C * Real.log (2 / c) ^ A)) * (Fintype.card G : ℝ) ≤
            ((A'.filter fun x => α x = ψ x).card : ℝ) := by
  classical
  obtain ⟨C, hC, h⟩ := hinv
  refine ⟨C, 1, hC, le_rfl, fun G H _ _ _ _ _ _ A' ψ c hc hcount => ?_⟩
  rw [card_quads_eq_card_triples] at hcount
  obtain ⟨Φ, hΦ, hcard⟩ := h G H A' ψ c hc hcount
  refine ⟨Φ, hΦ, ?_⟩
  have h1 : Real.exp (-(C * Real.log (2 / c) ^ (1 : ℝ))) ≤ c ^ C := by
    rw [Real.rpow_one]
    have hc2 : 0 < c / 2 := by positivity
    have : Real.exp (-(C * Real.log (2 / c))) = (c / 2) ^ C := by
      rw [Real.rpow_def_of_pos hc2, ← inv_div, Real.log_inv]
      congr 1; ring
    rw [this]
    exact Real.rpow_le_rpow hc2.le (by linarith) hC.le
  have hcardpos : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  calc _ ≤ c ^ C * (Fintype.card G : ℝ) := mul_le_mul_of_nonneg_right h1 hcardpos
    _ ≤ _ := by
      have e : (A'.filter fun x => Φ x = ψ x) = A'.filter fun x => ψ x = Φ x :=
        Finset.filter_congr fun x _ => eq_comm
      rw [e]
      convert hcard

end GM
end RestrictedAPInverse
