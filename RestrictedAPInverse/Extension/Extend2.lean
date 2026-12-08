module

public import RestrictedAPInverse.Extension.Extend

/-!
# [MultilinearExtensions] Theorem 3.1: multilinearity of `φ^{ext}`
(cases 1 and 2 of the multilinearity argument, and the assembly
`qr_extension_of_pathIndep` of the existence part)

All results here assume path independence `PathIndep` (the well-definedness part of Theorem 3.1, which needs
`orthoStrong`, `manipProp` and `zeCancelation`) as an explicit hypothesis. `qr_extension_of_pathIndep` is therefore a
conditional helper: it is not Theorem 3.1 itself.

`GoodPath.snoc` appends one point `λ'·y` to a good path (the sequences `q⁰,…,q^s,p¹` of [MultilinearExtensions] L204).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H} {z x : ∀ i, G i}
  {h₀ : H} {S : ℕ}

lemma B0_update_add (hρ : IsFormOn p Finset.univ ρ) {P : ∀ i, G i} {i : ι} {a b : G i}
    (ha : Function.update P i a ∈ B0 ρ β) (hb : Function.update P i b ∈ B0 ρ β) :
    Function.update P i (a + b) ∈ B0 ρ β := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hi : i ∈ β.supp j
    · rw [(β.isFormOn j).2 i hi P a b, ha.1 j, hb.1 j, add_zero]
    · rw [isFormOn_update_notMem (β.isFormOn j) hi]
      have := ha.1 j
      rwa [isFormOn_update_notMem (β.isFormOn j) hi] at this
  · rw [hρ.2 i (Finset.mem_univ i) P a b, ha.2, hb.2, add_zero]

/-- `φ` vanishes at a point of `B⁰` that has a zero coordinate. -/
lemma phi_update_zero (hφ : IsMultilinearOn (B0 ρ β) φ) {P : ∀ i, G i} {i : ι}
    (h : Function.update P i 0 ∈ B0 ρ β) : φ (Function.update P i 0) = 0 := by
  have h0 := hφ i P 0 0 h h (by simpa using h)
  rw [add_zero] at h0
  have h2 : φ (Function.update P i 0) + φ (Function.update P i 0) = φ (Function.update P i 0) + 0 := by
    rw [add_zero]; exact h0
  exact add_left_cancel h2

/-- `φ` is linear in a coordinate on `B⁰`. -/
lemma phi_lin (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {P : ∀ i, G i} {i : ι}
    {a b : G i} (ha : Function.update P i a ∈ B0 ρ β) (hb : Function.update P i b ∈ B0 ρ β) (α γ : ZMod p) :
    α • φ (Function.update P i a) + γ • φ (Function.update P i b) =
      φ (Function.update P i (α • a + γ • b)) := by
  have h1 := isMultilinearOn_map_update_smul hφ (B0_closed hρ β) ha i α
  have h2 := isMultilinearOn_map_update_smul hφ (B0_closed hρ β) hb i γ
  simp only [Function.update_idem, Function.update_self] at h1 h2
  have ha' := B0_update_smul hρ ha i α
  have hb' := B0_update_smul hρ hb i γ
  simp only [Function.update_idem, Function.update_self] at ha' hb'
  rw [← h1, ← h2]
  exact hφ i P _ _ ha' hb' (B0_update_add hρ ha' hb')

lemma stepVec_congr {q q' : ℕ → ∀ i, G i} {d d' : ℕ → ι} {t : ℕ} (h1 : q (t + 1) = q' (t + 1))
    (h2 : q t = q' t) (h3 : d t = d' t) : stepVec q d t = stepVec q' d' t := by
  unfold stepVec
  rw [h1, h2]
  rw [h3]

lemma stepVec_eq_of {q : ℕ → ∀ i, G i} {d : ℕ → ι} {t : ℕ} {i : ι} {X Y : ∀ i, G i} (hd : d t = i)
    (h1 : q (t + 1) = Y) (h2 : q t = X) : stepVec q d t = Function.update Y i (Y i - X i) := by
  unfold stepVec
  rw [h1, h2]
  rw [hd]

/-- Append the point `λ'·y` to a good path. -/
def GoodPath.snoc (P : GoodPath ρ β z x S) {y : ∀ i, G i} (i : ι) (lam' : ι → ZMod p)
    (hlam' : ∀ j, lam' j ≠ 0) (hS : P.s + 1 ≤ S) (hadj : ∀ j, j ≠ i → lam' j • y j = P.q P.s j)
    (hB : (fun j => lam' j • y j) ∈ β.zeroSet ∧ ρ (fun j => lam' j • y j) = ρ z) : GoodPath ρ β z y S where
  s := P.s + 1
  q := fun t => if t ≤ P.s then P.q t else fun j => lam' j • y j
  d := fun t => if t < P.s then P.d t else i
  lam := lam'
  hs := hS
  hq0 := by simp [P.hq0]
  hlam := hlam'
  hqs := by simp
  hstep := by
    intro t ht j hj
    by_cases hts : t < P.s
    · have h1 : t + 1 ≤ P.s := hts
      simp only [hts, h1, hts.le, ↓reduceIte] at hj ⊢
      exact P.hstep t hts j hj
    · have htt : t = P.s := by omega
      subst htt
      simp only [lt_irrefl, Nat.not_succ_le_self, le_refl, ↓reduceIte] at hj ⊢
      exact hadj j hj
  hB := by
    intro t ht
    by_cases hts : t ≤ P.s
    · simp only [hts, ↓reduceIte]
      exact P.hB t hts
    · simp only [hts, ↓reduceIte]
      exact hB

lemma GoodPath.sum_snoc (P : GoodPath ρ β z x S) {y : ∀ i, G i} (i : ι) (lam' : ι → ZMod p)
    (hlam' : ∀ j, lam' j ≠ 0) (hS : P.s + 1 ≤ S) (hadj : ∀ j, j ≠ i → lam' j • y j = P.q P.s j)
    (hB : (fun j => lam' j • y j) ∈ β.zeroSet ∧ ρ (fun j => lam' j • y j) = ρ z) :
    (P.snoc i lam' hlam' hS hadj hB).sum φ =
      P.sum φ + φ (Function.update (fun j => lam' j • y j) i (lam' i • y i - P.q P.s i)) := by
  unfold GoodPath.sum
  show ∑ t ∈ Finset.range (P.s + 1), φ (stepVec (fun t => if t ≤ P.s then P.q t else fun j => lam' j • y j)
    (fun t => if t < P.s then P.d t else i) t) = _
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t < P.s := Finset.mem_range.1 ht
    have h1 : t + 1 ≤ P.s := hts
    exact congrArg φ (stepVec_congr (if_pos h1) (if_pos hts.le) (if_pos hts))
  · exact congrArg φ (stepVec_eq_of (if_neg (lt_irrefl _)) (if_neg (Nat.not_succ_le_self _))
      (if_pos le_rfl))

end RestrictedAPInverse.Extension
