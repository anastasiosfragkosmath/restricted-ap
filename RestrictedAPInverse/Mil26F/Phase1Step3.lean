module

public import RestrictedAPInverse.Mil26F.Basic
public import RestrictedAPInverse.Frozen.Mil26.Rbrlemma

/-!
# [Mil26] Phase 1, Step 1.3

Steps of `phase1step3prop` (arXiv:2609.33733v2/multihom2.tex L1321-L1331):

* the Bogolyubov step and the definition (L1327-L1328): `step3_bogolyubov_and_define`;
* respectedness (L1328-L1331): `step3_respectedness`;
* the proposition `phase1step3prop` (L1321-L1324): `phase1step3prop`.

The only external input is `Mil26.rbrlemma`. Additive tuples are indexed from `0` (see `Mil26F.Basic`),
so an additive `16`-tuple `z` has `∑ (-1)^i z_i = 0` with the positive entries at even positions.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Pad

variable {G₀ : Type*} [AddCommGroup G₀] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- `φ_{q₁} + φ_{q₂} - φ_{q₃} - φ_{q₄}` at `y`. -/
def quadMap (φ : G₀ → (∀ i, G i) → H) (q : G₀ × G₀ × G₀ × G₀) (y : ∀ i, G i) : H :=
  φ q.1 y + φ q.2.1 y - φ q.2.2.1 y - φ q.2.2.2 y

lemma altMap_pad (φ : G₀ → (∀ i, G i) → H) (q q' : G₀ × G₀ × G₀ × G₀) (z : G₀) (y : ∀ i, G i) :
    altMap φ ![q.1, q.2.2.1, q.2.1, q.2.2.2, q'.2.2.1, q'.1, q'.2.2.2, q'.2.1, z, z, z, z, z, z, z, z] y =
      quadMap φ q y - quadMap φ q' y := by
  simp [altMap, quadMap, Fin.sum_univ_succ, pow_succ]
  abel

lemma altSum_pad (q q' : G₀ × G₀ × G₀ × G₀) (z : G₀) :
    altSum ![q.1, q.2.2.1, q.2.1, q.2.2.2, q'.2.2.1, q'.1, q'.2.2.2, q'.2.1, z, z, z, z, z, z, z, z] =
      (q.1 + q.2.1 - q.2.2.1 - q.2.2.2) - (q'.1 + q'.2.1 - q'.2.2.1 - q'.2.2.2) := by
  simp [altSum, Fin.sum_univ_succ, pow_succ]
  abel

lemma altMap_four (φ : G₀ → (∀ i, G i) → H) (q₀ q₁ q₂ q₃ : G₀ × G₀ × G₀ × G₀) (y : ∀ i, G i) :
    altMap φ ![q₀.1, q₀.2.2.1, q₀.2.1, q₀.2.2.2, q₁.2.2.1, q₁.1, q₁.2.2.2, q₁.2.1,
      q₂.1, q₂.2.2.1, q₂.2.1, q₂.2.2.2, q₃.2.2.1, q₃.1, q₃.2.2.2, q₃.2.1] y =
      quadMap φ q₀ y - quadMap φ q₁ y + quadMap φ q₂ y - quadMap φ q₃ y := by
  simp [altMap, quadMap, Fin.sum_univ_succ, pow_succ]
  abel

lemma altSum_fin4 (y : Fin 4 → G₀) : altSum y = y 0 - y 1 + y 2 - y 3 := by
  simp [altSum, Fin.sum_univ_succ, pow_succ]
  abel

lemma altSum_four (q₀ q₁ q₂ q₃ : G₀ × G₀ × G₀ × G₀) :
    altSum ![q₀.1, q₀.2.2.1, q₀.2.1, q₀.2.2.2, q₁.2.2.1, q₁.1, q₁.2.2.2, q₁.2.1,
      q₂.1, q₂.2.2.1, q₂.2.1, q₂.2.2.2, q₃.2.2.1, q₃.1, q₃.2.2.2, q₃.2.1] =
      (q₀.1 + q₀.2.1 - q₀.2.2.1 - q₀.2.2.2) - (q₁.1 + q₁.2.1 - q₁.2.2.1 - q₁.2.2.2) +
        (q₂.1 + q₂.2.1 - q₂.2.2.1 - q₂.2.2.2) - (q₃.1 + q₃.2.1 - q₃.2.2.1 - q₃.2.2.2) := by
  simp [altSum, Fin.sum_univ_succ, pow_succ]
  abel

end Pad

section Step3

variable {G₀ : Type*} [AddCommGroup G₀] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- `q` is a quadruple of `X` representing `x`: `q₁, …, q₄ ∈ X` and `q₁ + q₂ - q₃ - q₄ = x`. -/
def IsRep (X : Finset G₀) (x : G₀) (q : G₀ × G₀ × G₀ × G₀) : Prop :=
  q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = x

open Classical in
/-- **The Bogolyubov step and the definition in `phase1step3prop`** ([Mil26] L1327-L1328). Applying the robust Bogolyubov-Ruzsa
theorem `Mil26.rbrlemma` (with `α = c`) to `X` gives a subspace `U` of codimension at most `qpUpper C₁ C₂ c` such that
every `x ∈ U` has at least `(c/2)^{C₃}|G₀|³` quadruples in `X⁴` representing it; for each `x ∈ U` one such quadruple
`Q x` is fixed, and `ψ_x := φ_{x₁} + φ_{x₂} - φ_{x₃} - φ_{x₄}` is `quadMap φ (Q x)`.
Reading: `(c/2)^{O(1)}` is `(c/2)^{C₃}` (the lemma `rbrlemma` gives `c^{C₃}`, which is larger). -/
theorem step3_bogolyubov_and_define (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (X : Finset G₀) (c : ℝ),
        0 < c → c * Fintype.card G₀ ≤ X.card →
        ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ c ∧
          ∃ Q : G₀ → G₀ × G₀ × G₀ × G₀,
            (∀ x ∈ U, IsRep X x (Q x)) ∧
            ∀ x ∈ U, (c / 2) ^ C₃ * (Fintype.card G₀ : ℝ) ^ 3 ≤
              ((Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X x q).card : ℝ) := by
  obtain ⟨C₁, C₂, C₃, h₁, h₂, h₃, H⟩ := Mil26.rbrlemma p
  refine ⟨C₁, C₂, C₃, h₁, h₂, h₃, ?_⟩
  intro G₀ _ _ _ X c hc hX
  obtain ⟨U, hU, hcount⟩ := H G₀ X c hc hX
  have hcount' : ∀ x ∈ U, (c / 2) ^ C₃ * (Fintype.card G₀ : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X x q).card : ℝ) := by
    intro x hx
    have hx' := hcount x hx
    have e : (Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X x q) =
        Finset.univ.filter fun a : G₀ × G₀ × G₀ × G₀ =>
          a.1 ∈ X ∧ a.2.1 ∈ X ∧ a.2.2.1 ∈ X ∧ a.2.2.2 ∈ X ∧ a.1 + a.2.1 - a.2.2.1 - a.2.2.2 = x := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [e]
    refine le_trans ?_ hx'
    have : (c / 2) ^ C₃ ≤ c ^ C₃ :=
      Real.rpow_le_rpow (by positivity) (by linarith) h₃.le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hex : ∀ x ∈ U, ∃ q, IsRep X x q := by
    intro x hx
    have hpos : (0 : ℝ) < ((Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X x q).card : ℝ) := by
      refine lt_of_lt_of_le ?_ (hcount' x hx)
      have : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
      positivity
    have : (Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X x q).Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast hpos
    obtain ⟨q, hq⟩ := this
    exact ⟨q, (Finset.mem_filter.1 hq).2⟩
  refine ⟨U, hU, fun x => if h : ∃ q, IsRep X x q then Classical.choose h else (0, 0, 0, 0), ?_, hcount'⟩
  intro x hx
  have h := hex x hx
  simp only [h, dite_true]
  exact Classical.choose_spec h

/-- `ψ_x = φ_{x₁} + φ_{x₂} - φ_{x₃} - φ_{x₄}` for the chosen representing quadruple `Q x`. -/
def psiOf (φ : G₀ → (∀ i, G i) → H) (Q : G₀ → G₀ × G₀ × G₀ × G₀) : G₀ → (∀ i, G i) → H :=
  fun x y => quadMap φ (Q x) y

lemma mem_of_isRep {X : Finset G₀} {x : G₀} {q : G₀ × G₀ × G₀ × G₀} (h : IsRep X x q) :
    q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

open Classical in
/-- **`Mil26.phase1step3prop#respectedness`** ([Mil26] L1328-L1331). Suppose every additive 16-tuple in `X` is
`c`-respected and `Q x` represents `x` for `x ∈ U`.
(a) For `x ∈ U` and every other representing quadruple `q'` of `x`, `|Z(ψ_x - φ_{q'₁} - φ_{q'₂} + φ_{q'₃} + φ_{q'₄})| ≥
c|G_{[k]}|`. The source calls the underlying tuple an "additive 8-tuple"; the hypothesis gives only 16-tuples, so the 8-tuple
is padded by eight copies of one element `z ∈ X` (equal alternating sum), (the source does not spell this out).
(b) Every additive quadruple of `U` is `c`-respected in the system `(ψ_x)`: `ψ_{y₁} - ψ_{y₂} + ψ_{y₃} - ψ_{y₄}` is the
alternating sum of an additive 16-tuple of `X`. -/
theorem step3_respectedness [∀ i, Fintype (G i)] (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (hX : X.Nonempty)
    (c : ℝ) (h16 : ∀ z : Fin 16 → G₀, (∀ i, z i ∈ X) → IsAdditiveTuple z → IsCRespected φ c z)
    (U : Set G₀) (Q : G₀ → G₀ × G₀ × G₀ × G₀) (hQ : ∀ x ∈ U, IsRep X x (Q x)) :
    (∀ x ∈ U, ∀ q' : G₀ × G₀ × G₀ × G₀, IsRep X x q' →
      c * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun y : ∀ i, G i =>
        psiOf φ Q x y - φ q'.1 y - φ q'.2.1 y + φ q'.2.2.1 y + φ q'.2.2.2 y = 0).card : ℝ)) ∧
    (∀ y : Fin 4 → G₀, (∀ i, y i ∈ U) → IsAdditiveTuple y → IsCRespected (psiOf φ Q) c y) := by
  obtain ⟨z₀, hz₀⟩ := hX
  constructor
  · intro x hx q' hq'
    have hq := hQ x hx
    set z : Fin 16 → G₀ := ![(Q x).1, (Q x).2.2.1, (Q x).2.1, (Q x).2.2.2, q'.2.2.1, q'.1, q'.2.2.2, q'.2.1,
      z₀, z₀, z₀, z₀, z₀, z₀, z₀, z₀] with hz
    have hzX : ∀ i, z i ∈ X := by
      obtain ⟨a1, a2, a3, a4⟩ := mem_of_isRep hq
      obtain ⟨b1, b2, b3, b4⟩ := mem_of_isRep hq'
      intro i
      fin_cases i <;> simp [*]
    have hzA : IsAdditiveTuple z := by
      unfold IsAdditiveTuple
      rw [hz, altSum_pad, hq.2.2.2.2, hq'.2.2.2.2, sub_self]
    have := h16 z hzX hzA
    unfold IsCRespected at this
    convert this using 4 with y
    rw [hz, altMap_pad]
    have e : psiOf φ Q x y - φ q'.1 y - φ q'.2.1 y + φ q'.2.2.1 y + φ q'.2.2.2 y =
        quadMap φ (Q x) y - quadMap φ q' y := by
      simp only [psiOf, quadMap]; abel
    rw [e]
  · intro y hy hya
    have hq : ∀ i, IsRep X (y i) (Q (y i)) := fun i => hQ _ (hy i)
    set z : Fin 16 → G₀ := ![(Q (y 0)).1, (Q (y 0)).2.2.1, (Q (y 0)).2.1, (Q (y 0)).2.2.2,
      (Q (y 1)).2.2.1, (Q (y 1)).1, (Q (y 1)).2.2.2, (Q (y 1)).2.1,
      (Q (y 2)).1, (Q (y 2)).2.2.1, (Q (y 2)).2.1, (Q (y 2)).2.2.2,
      (Q (y 3)).2.2.1, (Q (y 3)).1, (Q (y 3)).2.2.2, (Q (y 3)).2.1] with hz
    have hzX : ∀ i, z i ∈ X := by
      obtain ⟨a1, a2, a3, a4⟩ := mem_of_isRep (hq 0)
      obtain ⟨b1, b2, b3, b4⟩ := mem_of_isRep (hq 1)
      obtain ⟨c1, c2, c3, c4⟩ := mem_of_isRep (hq 2)
      obtain ⟨d1, d2, d3, d4⟩ := mem_of_isRep (hq 3)
      intro i
      fin_cases i <;> simp [*]
    have hzA : IsAdditiveTuple z := by
      unfold IsAdditiveTuple
      rw [hz, altSum_four, (hq 0).2.2.2.2, (hq 1).2.2.2.2, (hq 2).2.2.2.2, (hq 3).2.2.2.2]
      have : altSum y = 0 := hya
      rw [altSum_fin4] at this
      exact this
    have := h16 z hzX hzA
    unfold IsCRespected at this ⊢
    convert this using 4 with t
    rw [hz, altMap_four]
    simp only [altMap, psiOf, Fin.sum_univ_succ]
    simp
    have e : ∀ a b c d : H, a + (-b + (c + -d)) = a - b + c - d := fun a b c d => by abel
    rw [e]

lemma isMultilinearOn_quadMap {φ : G₀ → (∀ i, G i) → H} {q : G₀ × G₀ × G₀ × G₀}
    (h1 : IsMultilinearOn Set.univ (φ q.1)) (h2 : IsMultilinearOn Set.univ (φ q.2.1))
    (h3 : IsMultilinearOn Set.univ (φ q.2.2.1)) (h4 : IsMultilinearOn Set.univ (φ q.2.2.2)) :
    IsMultilinearOn Set.univ (quadMap φ q) := by
  intro i x a b _ _ _
  have e1 := h1 i x a b trivial trivial trivial
  have e2 := h2 i x a b trivial trivial trivial
  have e3 := h3 i x a b trivial trivial trivial
  have e4 := h4 i x a b trivial trivial trivial
  simp only [quadMap]
  rw [← e1, ← e2, ← e3, ← e4]
  abel

open Classical in
/-- **`Mil26.phase1step3prop`** ([Mil26] L1321-L1331, Proposition `phase1step3prop`, Step 1.3). The parameter `d` of the
printed statement plays no role and is dropped. `O(1)` constants are explicit: the codimension is at most
`qpUpper C₁ C₂ c`, the number of representations at least `(c/2)^{C₃}|G₀|³`; they depend only on `p`. Quadruples `q`
are counted when they represent `x` and `|Z(ψ_x - φ_{q₁} - φ_{q₂} + φ_{q₃} + φ_{q₄})| ≥ c|G_{[k]}|`. The maps are
only required to be global multilinear for `x ∈ X` (resp. `x ∈ U`), the spaces `G_i`, `H` need no module structure for
this statement (`IsMultilinearOn Set.univ` is additivity in each coordinate). -/
theorem phase1step3prop (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        {ι : Type} [DecidableEq ι] [Fintype ι] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] (X : Finset G₀) (c : ℝ),
        0 < c → c * Fintype.card G₀ ≤ X.card →
        ∀ φ : G₀ → (∀ i, G i) → H, (∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) →
        (∀ z : Fin 16 → G₀, (∀ i, z i ∈ X) → IsAdditiveTuple z → IsCRespected φ c z) →
        ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ c ∧
          ∃ ψ : G₀ → (∀ i, G i) → H,
            (∀ x ∈ U, IsMultilinearOn Set.univ (ψ x)) ∧
            (∀ y : Fin 4 → G₀, (∀ i, y i ∈ U) → IsAdditiveTuple y → IsCRespected ψ c y) ∧
            ∀ x ∈ U, (c / 2) ^ C₃ * (Fintype.card G₀ : ℝ) ^ 3 ≤
              ((Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X x q ∧
                c * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun y : ∀ i, G i =>
                  ψ x y - φ q.1 y - φ q.2.1 y + φ q.2.2.1 y + φ q.2.2.2 y = 0).card : ℝ)).card : ℝ) := by
  obtain ⟨C₁, C₂, C₃, h₁, h₂, h₃, H₀⟩ := step3_bogolyubov_and_define p
  refine ⟨C₁, C₂, C₃, h₁, h₂, h₃, ?_⟩
  intro G₀ _ _ _ ι _ _ G _ _ H _ X c hc hX φ hφ h16
  obtain ⟨U, hU, Q, hQ, hcount⟩ := H₀ G₀ X c hc hX
  have hXne : X.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < X.card := lt_of_lt_of_le (by positivity) hX
    exact_mod_cast this
  obtain ⟨hA, hB⟩ := step3_respectedness φ X hXne c h16 (U : Set G₀) Q hQ
  refine ⟨U, hU, psiOf φ Q, ?_, hB, ?_⟩
  · intro x hx
    have h := hQ x hx
    obtain ⟨a1, a2, a3, a4⟩ := mem_of_isRep h
    exact isMultilinearOn_quadMap (hφ _ a1) (hφ _ a2) (hφ _ a3) (hφ _ a4)
  · intro x hx
    refine le_trans (hcount x hx) ?_
    refine Nat.cast_le.2 (Finset.card_le_card ?_)
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq, hA x hx q hq⟩

end Step3

end RestrictedAPInverse.Mil26F
