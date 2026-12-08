module

public import RestrictedAPInverse.Mil26E.PassStepFull
public import RestrictedAPInverse.Mil26F.Phase1Main

/-!
# [Mil26] §8: the induction for Theorem 4, the pass step and the application of Phase 1

Steps of the proof of Theorem 4 (arXiv:2609.33733v2/multihom2.tex):

* the pass step (L1997-L1998): `apply_pass`, the Preliminary step, an application of the pass-step proposition
  `Mil26E.mlmaps_pass_step`;
* the display `PET:eqn1` (L1998): `PetEqn1`;
* the application of Phase 1 (L2000-L2001): `apply_phase1`, Phase 1 applied to the maps `φ^{(0)}_x`;
* the display `PET:eqn2` (L2001): `PetEqn2`.

Theorem 4 at the arities `1 ≤ n ≤ k` is the explicit induction hypothesis `hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n`.
The printed `Φ` in (eqn1) is the Freiman multihomomorphism of the theorem being proved (the proof starts "let `Φ : A → H` be a
Freiman multi-homomorphism"), i.e. the `φ` of the pass-step proposition.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Eqn

/-- **The display `PET:eqn1`** ([Mil26] L1998): for the multihomomorphism `φ` (the printed `Φ`), the multilinear maps `φx`, the
point `t` and the multiaffine `ψ`, `φ^{(0)}_x(y) = φ(x, (y + t)) + ψ^{(0)}(x, y)`. The conditions `y ∈ Y^{(0)}_x` and
`(x, y + t) ∈ A` are the quantifier and the domain of `φ`, kept in `apply_pass`. -/
def PetEqn1 {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]
    (φ : (∀ i, G i) → H) (φx : G 0 → (∀ i : Fin k, G i.succ) → H) (t : ∀ i : Fin k, G i.succ)
    (ψ : (∀ i, G i) → H) (x : G 0) (y : ∀ i : Fin k, G i.succ) : Prop :=
  φx x y = φ (Fin.cons x (y + t) : ∀ i, G i) + ψ (Fin.cons x y : ∀ i, G i)

open Classical in
/-- **The display `PET:eqn2`** ([Mil26] L2001): for `x`, a quadruple `q = (x₁, x₂, x₃, x₄)` and `r`,
`|Z(φ^{(1)}_x - φ^{(0)}_{x₁} - φ^{(0)}_{x₂} + φ^{(0)}_{x₃} + φ^{(0)}_{x₄})| ≥ exp(-r) |G_{[k]}|`. -/
def PetEqn2 {G₀ : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Fintype (G i)] {H : Type*}
    [AddCommGroup H] (r : ℝ) (φ1 φ0 : G₀ → (∀ i, G i) → H) (x : G₀) (q : G₀ × G₀ × G₀ × G₀) : Prop :=
  Real.exp (-r) * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun y : ∀ i, G i =>
    φ1 x y - φ0 q.1 y - φ0 q.2.1 y + φ0 q.2.2.1 y + φ0 q.2.2.2 y = 0).card : ℝ)

end Eqn

section Const

/-- Composing `qpLower` with a `qpUpper`: `log^{A}(2/c₀)` for `c₀ = exp(-C log(2/c)^e)` is `≤ K' log(2/c)^{A'}`. -/
lemma qpUpper_qpLower_le {C e K A c : ℝ} (hC : 0 ≤ C) (he : 0 < e) (hK : 0 ≤ K) (hA : 0 ≤ A) (hc : 0 < c) (hc1 : c ≤ 1) :
    qpUpper K A (qpLower C e c) ≤ qpUpper (K * (C + Real.log 2 / Real.log 2 ^ e) ^ A) (e * A) c := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := log_two_le_log_two_div hc hc1
  set L := Real.log (2 / c) with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le hl2 hL
  have hlog : Real.log (2 / qpLower C e c) = Real.log 2 + C * L ^ e := by
    unfold qpLower
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h1 : Real.log 2 ^ e ≤ L ^ e := Real.rpow_le_rpow hl2.le hL he.le
  have h1p : 0 < Real.log 2 ^ e := Real.rpow_pos_of_pos hl2 e
  have hle : Real.log 2 + C * L ^ e ≤ (C + Real.log 2 / Real.log 2 ^ e) * L ^ e := by
    have : Real.log 2 ≤ Real.log 2 / Real.log 2 ^ e * L ^ e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1p]
      exact mul_le_mul_of_nonneg_left h1 hl2.le
    nlinarith
  have hLe : 0 ≤ L ^ e := Real.rpow_nonneg hLpos.le e
  have hC' : 0 ≤ C + Real.log 2 / Real.log 2 ^ e := by positivity
  unfold qpUpper
  rw [hlog]
  calc K * (Real.log 2 + C * L ^ e) ^ A ≤ K * ((C + Real.log 2 / Real.log 2 ^ e) * L ^ e) ^ A :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hA) hK
    _ = K * (C + Real.log 2 / Real.log 2 ^ e) ^ A * L ^ (e * A) := by
        rw [Real.mul_rpow hC' hLe, Real.rpow_mul hLpos.le]; ring

end Const

section Pass

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

open Classical in
/-- **The pass step** ([Mil26] L1997-L1998). Under the induction hypothesis (Theorem 4 for the arities
`1 ≤ n ≤ k`) there are constants `C, e > 0`, depending on `p, k` only, such that for `A ⊆ G_{[0,k]}` of density `c` and a Freiman
multihomomorphism `φ` on `A` there are `c₀ ≥ qpLower C e c` (`= exp(-log^{O(1)}(2c⁻¹))`), `X₀ ⊆ G_0`, multilinear
`φ^{(0)}_x` (`x ∈ X₀`), a multiaffine `ψ`, a point `t` and sets `Y_x` (`x ∈ X₀`) with at least `c₀|G_0|³` additive quadruples
`(x₁, x₂, x₃, x₄)` in `X₀` (`x₁ + x₃ = x₂ + x₄`) with `|Z(φ_{x₁} - φ_{x₂} + φ_{x₃} - φ_{x₄})| ≥ c₀|G_{[k]}|`, and for `x ∈ X₀`:
`|Y_x| ≥ c₀|G_{[k]}|` and for `y ∈ Y_x`, `(x, y + t) ∈ A` and (eqn1).
The hypothesis `1 ≤ k` is the source's `k ≥ 1`. -/
theorem apply_pass (hk : 1 ≤ k) (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ A.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (A : Set (∀ i, G i)) φ →
          ∃ c₀ : ℝ, qpLower C e c ≤ c₀ ∧
            ∃ (X : Finset (G 0)) (φx : G 0 → (∀ i : Fin k, G i.succ) → H) (t : ∀ i : Fin k, G i.succ)
              (ψ : (∀ i, G i) → H) (Y : G 0 → Finset (∀ i : Fin k, G i.succ)),
              IsMultiaffine ψ ∧ (∀ x ∈ X, IsMultilinearOn Set.univ (φx x)) ∧
              (∃ Q : Finset (G 0 × G 0 × G 0 × G 0),
                c₀ * (Fintype.card (G 0) : ℝ) ^ 3 ≤ Q.card ∧
                ∀ q ∈ Q, q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.1 = q.2.1 + q.2.2.2 ∧
                  c₀ * Fintype.card (∀ i : Fin k, G i.succ) ≤
                    ((Finset.univ.filter fun y => φx q.1 y - φx q.2.1 y + φx q.2.2.1 y - φx q.2.2.2 y = 0).card : ℝ)) ∧
              ∀ x ∈ X, c₀ * Fintype.card (∀ i : Fin k, G i.succ) ≤ (Y x).card ∧
                ∀ y ∈ Y x, (Fin.cons x (y + t) : ∀ i, G i) ∈ A ∧ PetEqn1 φ φx t ψ x y := by
  obtain ⟨C, e, hC, he, H⟩ := Mil26E.mlmaps_pass_step (p := p) (k := k) hk hIH
  refine ⟨C, e, hC, he, fun G _ _ _ H' _ _ _ A c hc hdens φ hφ => ?_⟩
  obtain ⟨X, φx, t, ψ, Y, h1, h2, h3, h4⟩ := H G H' A c hc hdens φ hφ
  exact ⟨qpLower C e c, le_rfl, X, φx, t, ψ, Y, h1, h2, h3, h4⟩

end Pass

section Phase1

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

open Classical in
/-- **The application of Phase 1** ([Mil26] L2000-L2001), with the display `PET:eqn2` (L2001). Under the induction hypothesis,
there are constants `C, e, K, A` (depending on `p, k` only) such that for `A ⊆ G_{[0,k]}` of density `c` and a Freiman
multihomomorphism `φ`: with `c₀ = qpLower C e c`, the objects `X₀, φ^{(0)}_x, t, ψ, Y_x` of `apply_pass` exist, and moreover there
are `r₁ ≤ log^{O(1)}(2c₀⁻¹) ≤ log^{O(1)}(2c⁻¹)` (the first is `qpUpper K A c₀`, the second `qpUpper K' A' c` for the constants
`K' = K (C + log 2 / (log 2)^e)^A`, `A' = e A`), a subspace `U₁ ≤ G_0` of codimension at most `r₁` and global multilinear maps
`φ^{(1)}_x` (`x ∈ U₁`) such that every additive quadruple of `U₁` is `exp(-r₁)`-respected and every `x ∈ U₁` has at least
`exp(-r₁)|G_0|³` quadruples in `X₀⁴` with `x₁ + x₂ - x₃ - x₄ = x` satisfying (eqn2) (`PetEqn2`). -/
theorem apply_phase1 (hk : 1 ≤ k) (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C e K A K' A' : ℝ, 0 < C ∧ 0 < e ∧ 0 ≤ K ∧ 0 ≤ A ∧ 0 ≤ K' ∧ 0 ≤ A' ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ (X : Finset (G 0)) (φx : G 0 → (∀ i : Fin k, G i.succ) → H) (t : ∀ i : Fin k, G i.succ)
            (ψ : (∀ i, G i) → H) (Y : G 0 → Finset (∀ i : Fin k, G i.succ)),
            IsMultiaffine ψ ∧ (∀ x ∈ X, IsMultilinearOn Set.univ (φx x)) ∧
            (∃ Q : Finset (G 0 × G 0 × G 0 × G 0),
              qpLower C e c * (Fintype.card (G 0) : ℝ) ^ 3 ≤ Q.card ∧
              ∀ q ∈ Q, q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.1 = q.2.1 + q.2.2.2 ∧
                qpLower C e c * Fintype.card (∀ i : Fin k, G i.succ) ≤
                  ((Finset.univ.filter fun y => φx q.1 y - φx q.2.1 y + φx q.2.2.1 y - φx q.2.2.2 y = 0).card : ℝ)) ∧
            (∀ x ∈ X, qpLower C e c * Fintype.card (∀ i : Fin k, G i.succ) ≤ (Y x).card ∧
              ∀ y ∈ Y x, (Fin.cons x (y + t) : ∀ i, G i) ∈ S ∧ PetEqn1 φ φx t ψ x y) ∧
            ∃ r : ℝ, 0 ≤ r ∧ r ≤ qpUpper K A (qpLower C e c) ∧ r ≤ qpUpper K' A' c ∧
              ∃ U : Submodule (ZMod p) (G 0), (Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) ≤ r ∧
                ∃ φ1 : G 0 → (∀ i : Fin k, G i.succ) → H, (∀ x ∈ U, IsMultilinearOn Set.univ (φ1 x)) ∧
                  (∀ y : Fin 4 → G 0, (∀ i, y i ∈ U) → IsAdditiveTuple y → IsCRespected φ1 (Real.exp (-r)) y) ∧
                  ∀ x ∈ U, Real.exp (-r) * (Fintype.card (G 0) : ℝ) ^ 3 ≤
                    ((Finset.univ.filter fun q : G 0 × G 0 × G 0 × G 0 =>
                      IsRep X x q ∧ PetEqn2 r φ1 φx x q).card : ℝ) := by
  obtain ⟨C, e, hC, he, HP⟩ := apply_pass p k hk hIH
  obtain ⟨K, A, hK, hA, HM⟩ := phase1mainres p k
  refine ⟨C, e, K, A, K * (C + Real.log 2 / Real.log 2 ^ e) ^ A, e * A, hC, he, hK, hA, ?_, by positivity, ?_⟩
  · have : 0 ≤ C + Real.log 2 / Real.log 2 ^ e := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      positivity
    positivity
  intro G _ _ _ H' _ _ _ S c hc hdens φ hφ
  obtain ⟨c₀, hc₀, X, φx, t, ψ, Y, h1, h2, ⟨Q, hQ, hQq⟩, h4⟩ := HP G H' S c hc hdens φ hφ
  have hc1 : c ≤ 1 := by
    have h1 : c * (Fintype.card (∀ i, G i) : ℝ) ≤ Fintype.card (∀ i, G i) :=
      le_trans hdens (by exact_mod_cast Finset.card_le_univ S)
    have h2 : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    by_contra hcon
    push Not at hcon
    nlinarith
  set q : ℝ := qpLower C e c with hq
  have hqpos : 0 < q := qpLower_pos _ _ _
  have hGpos : (0 : ℝ) < Fintype.card (G 0) := by exact_mod_cast Fintype.card_pos
  have hNpos : (0 : ℝ) < Fintype.card (∀ i : Fin k, G i.succ) := by exact_mod_cast Fintype.card_pos
  have hQ' : q * (Fintype.card (G 0) : ℝ) ^ 3 ≤ Q.card :=
    le_trans (mul_le_mul_of_nonneg_right hc₀ (by positivity)) hQ
  have hmult : ∀ x ∈ X, IsMultilinearOn Set.univ (φx x) := h2
  have hlarge : q * (Fintype.card (G 0) : ℝ) ^ 3 ≤ ((respQuads φx X q).card : ℝ) := by
    refine le_trans hQ' (Nat.cast_le.2 ?_)
    refine Finset.card_le_card_of_injOn (fun q : G 0 × G 0 × G 0 × G 0 => ![q.1, q.2.1, q.2.2.1, q.2.2.2]) ?_ ?_
    · intro u hu
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hQq u hu
      simp only [respQuads, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simpa
      · unfold IsAdditiveTuple altSum
        simp only [Fin.sum_univ_four]
        simp
        rw [← sub_eq_zero] at a5
        rw [← a5]; abel
      · unfold IsCRespected altMap
        refine le_trans (mul_le_mul_of_nonneg_right hc₀ hNpos.le) (le_trans a6 (le_of_eq ?_))
        congr 2
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_four]
        simp only [sub_eq_add_neg]
        simp
    · intro u _ v _ h
      have := congrFun h
      refine Prod.ext (this 0) (Prod.ext (this 1) (Prod.ext (this 2) (this 3)))
  obtain ⟨r, hr0, hr, U, hU, φ1, h1m, hresp, hcount⟩ := HM (ι := Fin k) (Fintype.card_fin k) (fun i => G i.succ) H'
    (G 0) X φx q hqpos hmult hlarge
  refine ⟨X, φx, t, ψ, Y, h1, h2, ⟨Q, hQ', ?_⟩, ?_, r, hr0, hr, ?_, U, hU, φ1, h1m, hresp, ?_⟩
  · intro u hu
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hQq u hu
    exact ⟨a1, a2, a3, a4, a5, le_trans (mul_le_mul_of_nonneg_right hc₀ hNpos.le) a6⟩
  · intro x hx
    obtain ⟨b1, b2⟩ := h4 x hx
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hc₀ hNpos.le) b1, b2⟩
  · exact le_trans hr (qpUpper_qpLower_le hC.le he hK hA hc hc1)
  · exact hcount

end Phase1

end RestrictedAPInverse.Mil26F
