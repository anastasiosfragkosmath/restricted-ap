module

public import RestrictedAPInverse.Extension.Extend2

/-!
# [MultilinearExtensions] Theorem 3.1: multilinearity of `φ^{ext}`, case 1 and the data for case 2
(`ext_side` is the common part of case 2)

Everything here assumes path independence `PathIndep` (the well-definedness part of Theorem 3.1) as an explicit hypothesis.

* `ext_add_case1` ([MultilinearExtensions] L189-L195): `φ^{ext}(u) + φ^{ext}(v) = φ^{ext}(w)` for points
  `u = (x; a)`, `v = (x; b)`, `w = (x; a + b)` of `B` differing in one coordinate, when `v ∈ B⁰`.
* `ext_side`: the point `p¹ = (λ_j u_j (j ≠ i), μ u_i)` appended to a good path for `w` (L201-L207).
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

lemma B0_update_lin (hρ : IsFormOn p Finset.univ ρ) {P : ∀ i, G i} {i : ι} {a b : G i}
    (ha : Function.update P i a ∈ B0 ρ β) (hb : Function.update P i b ∈ B0 ρ β) (α γ : ZMod p) :
    Function.update P i (α • a + γ • b) ∈ B0 ρ β := by
  have ha' := B0_update_smul hρ ha i α
  have hb' := B0_update_smul hρ hb i γ
  simp only [Function.update_idem, Function.update_self] at ha' hb'
  exact B0_update_add hρ ha' hb'

lemma stepVec_mem_B0 (hρ : IsFormOn p Finset.univ ρ) {q : ℕ → ∀ i, G i} {d : ℕ → ι} {t : ℕ}
    (h : ∀ j, j ≠ d t → q (t + 1) j = q t j) (h1 : q t ∈ β.zeroSet) (h2 : q (t + 1) ∈ β.zeroSet)
    (hρq : ρ (q t) = ρ (q (t + 1))) : stepVec q d t ∈ B0 ρ β :=
  (psi_step (ψ := fun _ => (0 : ZMod p)) hρ (fun i x a b _ _ _ => by simp) h h1 h2 hρq).1

/-- **Multilinearity, case 1** ([MultilinearExtensions] L189-L195): additivity of `φ^{ext}` when the second
summand lies in `B⁰` (under path independence). The other placements of the point of `B⁰` follow by symmetry and
homogeneity (`ext_add`). -/
theorem ext_add_case1 [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) (hz : z ∈ β.zeroSet)
    (hz0 : ρ z ≠ 0) (hφ : IsMultilinearOn (B0 ρ β) φ) (hind : PathIndep ρ β φ z (pathBound ι)) {i : ι}
    {a b : G i} (hu : Function.update x i a ∈ β.zeroSet)
    (hv : Function.update x i b ∈ β.zeroSet) (hw : Function.update x i (a + b) ∈ β.zeroSet)
    (hv0 : ρ (Function.update x i b) = 0) :
    extMap ρ β φ z h₀ (pathBound ι) (Function.update x i a) +
        extMap ρ β φ z h₀ (pathBound ι) (Function.update x i b) =
      extMap ρ β φ z h₀ (pathBound ι) (Function.update x i (a + b)) := by
  have hρw : ρ (Function.update x i (a + b)) = ρ (Function.update x i a) + ρ (Function.update x i b) :=
    hρ.2 i (Finset.mem_univ i) x a b
  by_cases hu0 : ρ (Function.update x i a) = 0
  · have hw0 : ρ (Function.update x i (a + b)) = 0 := by rw [hρw, hu0, hv0, add_zero]
    rw [extMap_of_B0 hu0, extMap_of_B0 hv0, extMap_of_B0 hw0]
    exact hφ i x a b ⟨hu, hu0⟩ ⟨hv, hv0⟩ ⟨hw, hw0⟩
  · obtain ⟨P, hP⟩ := exists_goodPath hρ hqr hz hz0 hu hu0
    have hρw' : ρ (Function.update x i (a + b)) = ρ (Function.update x i a) := by rw [hρw, hv0, add_zero]
    have hadj : ∀ j, j ≠ i → P.lam j • (Function.update x i (a + b)) j = P.q P.s j := by
      intro j hj
      rw [P.hqs]
      simp [Function.update_of_ne hj]
    have hBw : (fun j => P.lam j • (Function.update x i (a + b)) j) ∈ β.zeroSet ∧
        ρ (fun j => P.lam j • (Function.update x i (a + b)) j) = ρ z := by
      refine ⟨zeroSet_scale hw P.lam, ?_⟩
      rw [isFormOn_map_scale hρ, hρw']
      exact P.prod_mul hρ
    have hsum := P.sum_snoc (φ := φ) i P.lam P.hlam hP hadj hBw
    have hstep : Function.update (fun j => P.lam j • (Function.update x i (a + b)) j) i
        (P.lam i • (Function.update x i (a + b)) i - P.q P.s i) =
        fun j => P.lam j • (Function.update x i b) j := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [P.hqs]
        simp [smul_add]
      · simp [Function.update_of_ne hj]
    have hvB0 : Function.update x i b ∈ B0 ρ β := ⟨hv, hv0⟩
    have hφscale := isMultilinearOn_map_scale (B0_closed hρ β) hφ hvB0 P.lam
    have hw0' : ρ (Function.update x i (a + b)) ≠ 0 := by rw [hρw']; exact hu0
    rw [extMap_of_B0 hv0, extMap_of_path hind hu0 P, extMap_of_path hind hw0' (P.snoc i P.lam P.hlam hP hadj hBw),
      hsum, hstep, hφscale, hρw']
    have hk : (ρ (Function.update x i a) / ρ z) * ∏ j, P.lam j = 1 := by
      have := P.prod_mul hρ
      field_simp
      linear_combination this
    have e : (ρ (Function.update x i a) / ρ z) • ((∏ j, P.lam j) • φ (Function.update x i b)) =
        φ (Function.update x i b) := by rw [smul_smul, hk, one_smul]
    simp only [smul_add]
    rw [e]
    abel

/-- One side of the computation in case 2: the point `y` (agreeing with `w` outside the coordinate `i`) with the path to
`w` extended by `p¹ = (λ_j y_j (j ≠ i), μ y_i)` (L201-L207), where `μ` makes `ρ(p¹) = ρ(z)`. -/
lemma ext_side [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hz0 : ρ z ≠ 0)
    (hind : PathIndep ρ β φ z (pathBound ι)) {w y : ∀ i, G i} (P : GoodPath ρ β z w (pathBound ι))
    (hP : P.s + 1 ≤ pathBound ι) {i : ι} (hy : y ∈ β.zeroSet) (hy0 : ρ y ≠ 0)
    (hyw : ∀ j, j ≠ i → y j = w j) :
    ∃ μ : ZMod p, μ * (∏ j ∈ Finset.univ \ {i}, P.lam j) * ρ y = ρ z ∧
      Function.update (P.q P.s) i (μ • y i - P.lam i • w i) ∈ B0 ρ β ∧
      extMap ρ β φ z h₀ (pathBound ι) y =
        (ρ y / ρ z) • (P.sum φ + φ (Function.update (P.q P.s) i (μ • y i - P.lam i • w i)) + h₀) := by
  set Λ : ZMod p := ∏ j ∈ Finset.univ \ {i}, P.lam j with hΛ
  have hΛ0 : Λ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => P.hlam j
  set μ : ZMod p := ρ z / (Λ * ρ y) with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hz0 (mul_ne_zero hΛ0 hy0)
  have hμΛ : μ * Λ * ρ y = ρ z := by
    rw [hμ]; field_simp
  set lam1 : ι → ZMod p := Function.update P.lam i μ with hlam1
  have hlam1ne : ∀ j, lam1 j ≠ 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hlam1, Function.update_self]; exact hμ0
    · rw [hlam1, Function.update_of_ne hj]; exact P.hlam j
  have hadj : ∀ j, j ≠ i → lam1 j • y j = P.q P.s j := by
    intro j hj
    rw [hlam1, Function.update_of_ne hj, hyw j hj, P.hqs]
  have hprod : ∏ j, lam1 j = μ * Λ := by
    rw [hlam1, Finset.prod_update_of_mem (Finset.mem_univ i)]
  have hB : (fun j => lam1 j • y j) ∈ β.zeroSet ∧ ρ (fun j => lam1 j • y j) = ρ z := by
    refine ⟨zeroSet_scale hy lam1, ?_⟩
    rw [isFormOn_map_scale hρ, hprod, hμΛ]
  have hsum := P.sum_snoc (φ := φ) i lam1 hlam1ne hP hadj hB
  set P1 := P.snoc i lam1 hlam1ne hP hadj hB with hP1
  have hQ : P.q P.s i = P.lam i • w i := by rw [P.hqs]
  have hE : Function.update (fun j => lam1 j • y j) i (lam1 i • y i - P.q P.s i) =
      Function.update (P.q P.s) i (μ • y i - P.lam i • w i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hlam1, hQ]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, hadj j hj]
  have hmem : Function.update (P.q P.s) i (μ • y i - P.lam i • w i) ∈ B0 ρ β := by
    rw [← hE]
    have hs := stepVec_eq_of (q := P1.q) (d := P1.d) (t := P.s) (i := i)
      (X := P.q P.s) (Y := fun j => lam1 j • y j) (if_neg (lt_irrefl _)) (if_neg (Nat.not_succ_le_self _))
      (if_pos le_rfl)
    rw [← hs]
    exact stepVec_mem_B0 hρ (P1.hstep P.s (Nat.lt_succ_self _)) (P1.hB P.s (Nat.le_succ _)).1
      (P1.hB (P.s + 1) le_rfl).1 (((P1.hB P.s (Nat.le_succ _)).2).trans ((P1.hB (P.s + 1) le_rfl).2).symm)
  refine ⟨μ, hμΛ, hmem, ?_⟩
  rw [extMap_of_path hind hy0 P1, hsum, hE]

end RestrictedAPInverse.Extension
