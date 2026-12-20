module

public import RestrictedKAP.PIT.MatrixStabilityFinal
public import RestrictedKAP.PIT.MatrixStabilityB
public import RestrictedKAP.PIT.AppBHeight

/-!
# Proved replacements for sorried lemmas of `MatrixStability`

`appA_1`, `appA_3`, `appB_1`, `appB_3`, `appB_5`, `appB_6` of `MatrixStability.lean` are `sorry` there; their statements
are proved in `AppASteps` / `AppBSteps` (which import `MatrixStability`, so the proofs cannot be
placed in-line).  Each `*_proved` theorem has exactly the statement of the original.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Proved

/-! ### `appB_3` and `appB_5` via `appB_3_d 1` / `appB5_d 1` (renaming `Fin m ≃ BlockVars (fun _ : Fin 1 => m)`) -/

section BlockTransfer
open RestrictedKAP.PIT RestrictedKAP.PIT.AppBSteps

section Transfer
variable {σ τ : Type} {p : ℕ} [Fact p.Prime]

noncomputable def polyEq (e : σ ≃ τ) : PolyRing σ p ≃+* PolyRing τ p :=
  (MvPolynomial.renameEquiv (ZMod p) e).toRingEquiv

noncomputable def ratEq (e : σ ≃ τ) : RatFn σ p ≃+* RatFn τ p :=
  IsFractionRing.ringEquivOfRingEquiv (polyEq (p := p) e)

theorem ratEq_alg (e : σ ≃ τ) (f : PolyRing σ p) :
    ratEq (p := p) e (algebraMap (PolyRing σ p) (RatFn σ p) f) =
      algebraMap (PolyRing τ p) (RatFn τ p) (MvPolynomial.rename e f) := by
  unfold ratEq
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem ratEq_symm_apply (e : σ ≃ τ) (x : RatFn σ p) : ratEq e.symm (ratEq e x) = x := by
  have hp : (polyEq (p := p) e).symm = polyEq e.symm := by
    ext x
    simp [polyEq]
  have : ratEq (p := p) e.symm = (ratEq e).symm := by
    unfold ratEq
    rw [← hp]
    exact (IsFractionRing.ringEquivOfRingEquiv_symm (K := RatFn σ p) (L := RatFn τ p) (polyEq e)).symm
  rw [this]; simp

theorem ratMat_map (e : σ ≃ τ) {m n : ℕ} (M : Matrix (Fin m) (Fin n) (PolyRing σ p)) :
    ratMat (M.map (MvPolynomial.rename e)) = (ratMat M).map (ratEq e) := by
  ext i j
  simp [ratMat, ratEq_alg]

theorem rank_map_eq {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : (M.map f).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form M
  have hD : ∀ (R : Type) [Field R], ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) R) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin n) - M.rank)) (Fin (Fintype.card (Fin n) - M.rank)) R)).submatrix e e).rank = M.rank := by
    intro R _
    rw [Matrix.rank_submatrix]
    have : (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) R) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin n) - M.rank)) (Fin (Fintype.card (Fin n) - M.rank)) R)) =
        Matrix.diagonal (Sum.elim (fun _ => (1 : R)) (fun _ => 0)) := by
      rw [← Matrix.fromBlocks_diagonal]; simp
    rw [this, Matrix.rank_diagonal]
    simp [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  have h1 : M.rank = ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin n) - M.rank)) (Fin (Fintype.card (Fin n) - M.rank)) K)).submatrix e e).rank := by
    rw [← h, Matrix.rank_mul_eq_left_of_isUnit_det U (V * M) ((Matrix.isUnit_iff_isUnit_det _).1 hU),
      Matrix.rank_mul_eq_right_of_isUnit_det V M ((Matrix.isUnit_iff_isUnit_det _).1 hV)]
  have h2 : (V.map f * M.map f * U.map f) = ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) L) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin n) - M.rank)) (Fin (Fintype.card (Fin n) - M.rank)) L)).submatrix e e) := by
    have := congrArg (fun A => A.map f) h
    rw [Matrix.map_mul, Matrix.map_mul] at this
    rw [this]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    generalize e i = x
    generalize e j = y
    rcases x with a | a <;> rcases y with b | b <;>
      simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> simp
  have hVf : IsUnit (V.map f) := by
    have := hV.map (f.mapMatrix)
    exact this
  have hUf : IsUnit (U.map f) := hU.map (f.mapMatrix)
  rw [← hD L, ← h2, Matrix.rank_mul_eq_left_of_isUnit_det (U.map f) (V.map f * M.map f)
      ((Matrix.isUnit_iff_isUnit_det _).1 hUf),
    Matrix.rank_mul_eq_right_of_isUnit_det (V.map f) (M.map f) ((Matrix.isUnit_iff_isUnit_det _).1 hVf)]


open Height in
theorem height_map_le (e : σ ≃ τ) {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (M.map (ratEq e)) ≤ height M := by
  obtain ⟨w, hw, hh⟩ := height_spec M
  obtain ⟨s, hs, hws⟩ := hw.1
  refine height_le_of_prop (M.map (ratEq e)) (height M) (ratEq e s) ((map_ne_zero _).2 hs)
    (fun i => MvPolynomial.rename e (w i)) ?_ ?_
  · intro i
    rw [← ratEq_alg, hws i, map_mul]
    congr 1
    simp only [minorsList, ← RingEquiv.coe_toRingHom, RingHom.map_det]
    congr 1
  · intro i
    refine (MvPolynomial.totalDegree_rename_le e _).trans ?_
    rw [hh]
    exact Finset.le_sup (f := fun i => (w i).totalDegree) (Finset.mem_univ i)

open Height in
theorem height_map_eq (e : σ ≃ τ) {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (M.map (ratEq e)) = height M := by
  refine le_antisymm (height_map_le e M) ?_
  have h1 := height_map_le e.symm (M.map (ratEq e))
  have h2 : (M.map (ratEq e)).map (ratEq e.symm) = M := by
    ext i j
    simp [ratEq_symm_apply]
  rwa [h2] at h1

theorem rank_ratEq (e : σ ≃ τ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (RatFn σ p)) :
    (M.map (ratEq e)).rank = M.rank :=
  by simpa using rank_map_eq (n := n) (ratEq (p := p) e).toRingHom M


end Transfer

section Block
variable {p : ℕ} [Fact p.Prime]

/-- `Fin m` as the variable set of one block. -/
def eq1 (m : ℕ) : Fin m ≃ BlockVars (fun _ : Fin 1 => m) where
  toFun i := ⟨0, i⟩
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨a, j⟩ := x
    have : a = 0 := Subsingleton.elim _ _
    subst this; rfl

theorem bm_iff {m : ℕ} (g : PolyRing (Fin m) p) :
    IsBlockMultilinear (MvPolynomial.rename (eq1 m) g) ↔ g.IsHomogeneous 1 := by
  classical
  have key : ∀ d : Fin m →₀ ℕ,
      (∑ j : Fin m, (Finsupp.mapDomain (eq1 m) d) ⟨0, j⟩) = d.degree := by
    intro d
    have : ∀ j : Fin m, (Finsupp.mapDomain (eq1 m) d) ⟨0, j⟩ = d j := fun j =>
      Finsupp.mapDomain_apply_of_injective (eq1 m).injective d j
    simp only [this]
    rw [Finsupp.degree_eq_sum]
  have hi : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  constructor
  · intro h d hd
    have hmem : Finsupp.mapDomain (eq1 m) d ∈ (MvPolynomial.rename (eq1 m) g).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain _ (eq1 m).injective]
      exact hd
    have := h _ hmem 0
    rw [key] at this
    have e1 : Finsupp.weight (1 : Fin m → ℕ) d = d.degree := by rw [Finsupp.degree_eq_weight_one]; rfl
    rw [e1]; exact this
  · intro h mono hmono i
    rw [MvPolynomial.support_rename_of_injective (eq1 m).injective] at hmono
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hmono
    rw [hi i, key]
    have := h (MvPolynomial.mem_support_iff.1 hd)
    have e1 : Finsupp.weight (1 : Fin m → ℕ) d = d.degree := by rw [Finsupp.degree_eq_weight_one]; rfl
    rw [← e1] at *
    exact this

end Block

section Main
variable {p : ℕ} [Fact p.Prime]

theorem addDefect_map {G R S F : Type*} [AddCommGroup G] [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {n : ℕ} (P : G → Matrix (Fin n) (Fin n) R) (a b : G) :
    addDefect (fun h => (P h).map f) a b = (addDefect P a b).map f := by
  simp [addDefect, Matrix.map_add, Matrix.map_sub]

theorem ratMat_sub' {σ : Type} {n : ℕ} (A B : Matrix (Fin n) (Fin n) (PolyRing σ p)) :
    ratMat (A - B) = ratMat A - ratMat B := by
  ext i j; simp [ratMat]

theorem ratRank_map {σ τ : Type} (e : σ ≃ τ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (PolyRing σ p)) :
    ratRank (M.map (MvPolynomial.rename e)) = ratRank M := by
  unfold ratRank
  rw [ratMat_map]
  exact rank_ratEq e _

theorem map_back {σ τ : Type} (e : σ ≃ τ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (RatFn σ p)) :
    (M.map (ratEq e)).map (ratEq e.symm) = M := by
  ext i j; simp [ratEq_symm_apply]

/-- Entrywise `ratEq` as an `F_p`-linear map. -/
noncomputable def ratLin {σ τ : Type} (e : σ ≃ τ) (n : ℕ) :
    Matrix (Fin n) (Fin n) (RatFn σ p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (RatFn τ p) :=
  AddMonoidHom.toZModLinearMap p (AddMonoidHom.mapMatrix (ratEq (p := p) e).toRingHom.toAddMonoidHom)

theorem ratLin_apply {σ τ : Type} (e : σ ≃ τ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (RatFn σ p)) :
    ratLin e n M = M.map (ratEq e) := rfl

/-- Entrywise renaming as an `F_p`-linear map. -/
noncomputable def polyLin {σ τ : Type} (e : σ ≃ τ) (n : ℕ) :
    Matrix (Fin n) (Fin n) (PolyRing σ p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (PolyRing τ p) :=
  AddMonoidHom.toZModLinearMap p (AddMonoidHom.mapMatrix
    (MvPolynomial.rename e : PolyRing σ p →ₐ[ZMod p] PolyRing τ p).toRingHom.toAddMonoidHom)

theorem polyLin_apply {σ τ : Type} (e : σ ≃ τ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (PolyRing σ p)) :
    polyLin e n M = M.map (MvPolynomial.rename e) := rfl

theorem poly_back {σ τ : Type} (e : σ ≃ τ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (PolyRing σ p)) :
    (M.map (MvPolynomial.rename e)).map (MvPolynomial.rename e.symm) = M := by
  ext i j; simp [← MvPolynomial.rename_comp_rename]


theorem pencil_of_bm {N : ℕ} {n : ℕ} (X : Matrix (Fin n) (Fin n) (PolyRing (BlockVars (fun _ : Fin 1 => N)) p))
    (hX : IsBM X) : IsPencil (X.map (MvPolynomial.rename (eq1 N).symm)) := fun i j => by
  rw [← bm_iff]
  have : MvPolynomial.rename (eq1 N) (MvPolynomial.rename (eq1 N).symm (X i j)) = X i j := by
    rw [MvPolynomial.rename_rename]; simp
  simpa [Matrix.map_apply, this] using hX i j

end Main
end BlockTransfer

end RestrictedKAP.PIT.Proved

namespace RestrictedKAP.PIT

/-- **Lemma A.1** (pit26.txt lines 1405-1412).  `G` a finite `F_p`-space, `p ≥ 5`, `k ⊇ F_p` any
field.  Every family `P` of `r × c` matrices over `k` has an `F_p`-linear family `T` with
`E_h rank(P h - T h) ≤ C E_{a,b} rank δP(a,b)`, `C` absolute.  (The ranks are over `k`; the
fitted matrices take values in the full rectangular matrix space over `k`.) -/
theorem appA_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (k : Type) [Field k] [Algebra (ZMod p) k]
          (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) k),
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) k,
            (𝔼 h : G, ((P h - T h).rank : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((addDefect P a b).rank : ℝ) :=
  AppASteps.appA_1_proof

/-- **Lemma A.3** (contraction for odd symmetric matrices; pit26.txt lines 1443-1520).
`G` a finite `F_p`-space (`p ≥ 5`), `k ⊇ F_p` a field, `P h` symmetric `n × n` over `k` with
`P (-h) = - P h`, `r = E_{a,b} rank (P a + P b + P (-a-b))`.  For `0 < λ < 1` there is an odd
symmetric family `P*` with `E_h rank(P h - P* h) ≤ C λ⁻³ r` and `E_{a,b} rank δP*(a,b) ≤ C₀ λ r`,
`C, C₀` absolute.  NOTE the printed first bound is `C λ r`; this is a typo (the proof, lines
1515-1516, gives `λ⁻³ r`; see the header, choice 2). -/
theorem appA_3 :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (k : Type) [Field k] [Algebra (ZMod p) k]
          (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (n : ℕ) (P : G → Matrix (Fin n) (Fin n) k),
          (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ Pst : G → Matrix (Fin n) (Fin n) k,
              (∀ h, (Pst h).transpose = Pst h) ∧ (∀ h, Pst (-h) = - Pst h) ∧
              (𝔼 h : G, ((P h - Pst h).rank : ℝ)) ≤
                C * (lam ^ 3)⁻¹ *
                  𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ) ∧
              (𝔼 a : G, 𝔼 b : G, ((addDefect Pst a b).rank : ℝ)) ≤
                C₀ * lam * 𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ) :=
  AppASteps.appA_3_proof

/-- **Lemma B.1** (pit26.txt lines 1581-1588), rational-rank clause.  `G` a finite `F_p`-space,
`p ≥ 5`, `P h` a linear pencil for each `h`.  There is an additive family `T h` of linear pencils of
the same size with `E_h r(P h - T h) ≤ C E_{a,b} r(δP(a,b))`, `C` independent of the dimensions and
of `p ≥ 5`.  (The numerical clause is `appB_1_numeric`.) -/
theorem appB_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) (PolyRing (Fin n) p)),
          (∀ h, IsPencil (P h)) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) (PolyRing (Fin n) p),
            (∀ h, IsPencil (T h)) ∧
            (𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) :=
  AppB.appB_1_of_appB_6 (AppBSteps.appB_6_proof 1 |>.imp fun C ⟨hC, h⟩ =>
    ⟨hC, fun p hp hp5 nn G _ _ _ r c P hP => by
      obtain ⟨T, hT, h1, -⟩ := h p hp5 nn G r c P hP
      exact ⟨T, hT, h1⟩⟩)

/-- **Lemma B.1, numerical clause** (pit26.txt lines 1587-1588: "the same assertion holds with `r`
on both sides replaced by the mean matrix rank at `X ∈ F_pⁿ`"), derived from `appB_1` and `appB_2`
with the same `T`; the constant is `2 C_{B.1}` because `(1 - 1/p)⁻¹ ≤ 5/4 ≤ 2` for `p ≥ 5`. -/
theorem appB_1_numeric :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) (PolyRing (Fin n) p)),
          (∀ h, IsPencil (P h)) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) (PolyRing (Fin n) p),
            (∀ h, IsPencil (T h)) ∧
            (𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) ∧
            (𝔼 h : G, 𝔼 x : Fin n → ZMod p, ((evalMat x (P h - T h)).rank : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, 𝔼 x : Fin n → ZMod p,
                ((evalMat x (addDefect P a b)).rank : ℝ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := appB_1
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro p _ hp n G _ _ _ r c P hP
  obtain ⟨T, hT, hrat⟩ := h₁ p hp n G r c P hP
  refine ⟨T, hT, ?_, ?_⟩
  · have : C₁ ≤ 2 * C₁ := by linarith
    refine hrat.trans (mul_le_mul_of_nonneg_right this ?_)
    exact Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ => by positivity
  · have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp'
      linarith
    have hge : (4 / 5 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp'
      linarith
    -- left side ≤ E_h r(P h - T h)
    have step1 : (𝔼 h : G, 𝔼 x : Fin n → ZMod p, ((evalMat x (P h - T h)).rank : ℝ)) ≤
        𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ) :=
      Finset.expect_le_expect fun h _ => (appB_2 p n r c (P h - T h)
        (IsPencil.sub (hP h) (hT h))).2
    -- E_{a,b} r(δP) ≤ (5/4) E_{a,b} E_x rank δP(x)
    have hδ : ∀ a b, IsPencil (addDefect P a b) := fun a b =>
      IsPencil.sub (IsPencil.add (hP a) (hP b)) (hP (a + b))
    have step2 : (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ)) ≤
        (5 / 4) * 𝔼 a : G, 𝔼 b : G, 𝔼 x : Fin n → ZMod p,
          ((evalMat x (addDefect P a b)).rank : ℝ) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun a _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun b _ => ?_
      have h2 := (appB_2 p n r c _ (hδ a b)).1
      have : (ratRank (addDefect P a b) : ℝ) * (4 / 5) ≤
          ratRank (addDefect P a b) * (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      nlinarith
    have hnn : 0 ≤ C₁ := hC₁.le
    calc (𝔼 h : G, 𝔼 x : Fin n → ZMod p, ((evalMat x (P h - T h)).rank : ℝ))
        ≤ 𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ) := step1
      _ ≤ C₁ * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) := hrat
      _ ≤ C₁ * ((5 / 4) * 𝔼 a : G, 𝔼 b : G, 𝔼 x : Fin n → ZMod p,
          ((evalMat x (addDefect P a b)).rank : ℝ)) := mul_le_mul_of_nonneg_left step2 hnn
      _ ≤ 2 * C₁ * 𝔼 a : G, 𝔼 b : G, 𝔼 x : Fin n → ZMod p,
          ((evalMat x (addDefect P a b)).rank : ℝ) := by
        have hE : 0 ≤ 𝔼 a : G, 𝔼 b : G, 𝔼 x : Fin n → ZMod p,
            ((evalMat x (addDefect P a b)).rank : ℝ) :=
          Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ =>
            Finset.expect_nonneg fun x _ => by positivity
        nlinarith

/-- **Lemma B.3** (contraction with heights; pit26.txt lines 1627-1672).  `P h` odd symmetric
`n × n` linear pencils, `r₀ = E_{a,b} r(δP(a,b))`, `0 < λ < 1`.  There is an odd symmetric family
`Q` over `F_p(X)` with `E r(δQ) ≤ C₀ λ r₀` and
`E_h (r(P h - Q h) + H(P h - Q h)) + E_{a,b} H(δQ(a,b)) ≤ F(λ) r₀`, where `C₀` is absolute and
`F(λ) ≤ C λ⁻³` (we state `F(λ) = C λ⁻³`).  The three terms of the second estimate are read as
`E r(P-Q) + E H(P-Q) + E H(δQ)` with the first two averaged over `h` and the last over `(a, b)`.
Source of `Q`: the construction of Lemma A.3. -/
theorem appB_3 :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (m : ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (n : ℕ) (P : G → Matrix (Fin n) (Fin n) (PolyRing (Fin m) p)),
          (∀ h, IsPencil (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ Q : G → Matrix (Fin n) (Fin n) (RatFn (Fin m) p),
              (∀ h, (Q h).transpose = Q h) ∧ (∀ h, Q (-h) = - Q h) ∧
              (𝔼 a : G, 𝔼 b : G, (((addDefect Q a b).rank : ℕ) : ℝ)) ≤
                C₀ * lam * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) ∧
              ((𝔼 h : G, (((ratMat (P h) - Q h).rank : ℕ) : ℝ)) +
                  (𝔼 h : G, ((height (ratMat (P h) - Q h) : ℕ) : ℝ)) +
                  (𝔼 a : G, 𝔼 b : G, ((height (addDefect Q a b) : ℕ) : ℝ))) ≤
                C * (lam ^ 3)⁻¹ * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) := by
  open RestrictedKAP.PIT.AppBSteps RestrictedKAP.PIT.Proved in
  focus
    obtain ⟨C, C₀, hC, hC₀, h⟩ := AppBSteps.appB_3_d 1
    refine ⟨C, C₀, hC, hC₀, ?_⟩
    intro p _ hp m G _ _ _ n P hpen hs ho lam hl0 hl1
    set e := eq1 m with he
    obtain ⟨Q', hQs, hQo, h1, h2⟩ := h p hp (fun _ => m) G n
      (fun h => (P h).map (MvPolynomial.rename e))
      (fun h i j => (bm_iff _).2 (hpen h i j))
      (fun h => by rw [← Matrix.transpose_map, hs])
      (fun h => by rw [ho]; ext i j; simp) lam hl0 hl1
    refine ⟨fun h => (Q' h).map (ratEq e.symm), fun h => ?_, fun h => ?_, ?_, ?_⟩
    · rw [← Matrix.transpose_map, hQs]
    · simp only [hQo]; ext i j; simp
    · have hA : ∀ a b : G, (addDefect (fun h => (Q' h).map (ratEq e.symm)) a b).rank =
          (addDefect Q' a b).rank := fun a b => by
        rw [addDefect_map (ratEq e.symm) Q' a b]
        exact rank_ratEq e.symm _
      have hB : ∀ a b : G, ratRank (addDefect (fun h => (P h).map (MvPolynomial.rename e)) a b) =
          ratRank (addDefect P a b) := fun a b => by
        rw [addDefect_map (MvPolynomial.rename e) P a b]
        exact ratRank_map e _
      simp only [hA]
      simpa only [hB] using h1
    · have hA : ∀ a b : G, height (addDefect (fun h => (Q' h).map (ratEq e.symm)) a b) =
          height (addDefect Q' a b) := fun a b => by
        rw [addDefect_map (ratEq e.symm) Q' a b]
        exact height_map_eq e.symm _
      have hB : ∀ a b : G, ratRank (addDefect (fun h => (P h).map (MvPolynomial.rename e)) a b) =
          ratRank (addDefect P a b) := fun a b => by
        rw [addDefect_map (MvPolynomial.rename e) P a b]
        exact ratRank_map e _
      have hC : ∀ g : G, ratMat (P g) - (Q' g).map (ratEq e.symm) =
          (ratMat ((P g).map (MvPolynomial.rename e)) - Q' g).map (ratEq e.symm) := fun g => by
        rw [ratMat_map, Matrix.map_sub _ (fun a b => map_sub (ratEq e.symm) a b), map_back]
      have hD : ∀ g : G, (ratMat (P g) - (Q' g).map (ratEq e.symm)).rank =
          (ratMat ((P g).map (MvPolynomial.rename e)) - Q' g).rank := fun g => by
        rw [hC]; exact rank_ratEq e.symm _
      have hE : ∀ g : G, height (ratMat (P g) - (Q' g).map (ratEq e.symm)) =
          height (ratMat ((P g).map (MvPolynomial.rename e)) - Q' g) := fun g => by
        rw [hC]; exact height_map_eq e.symm _
      simp only [hA, hD, hE]
      simpa only [hB] using h2

/-- **Lemma B.5** (random specialisation of rational matrices to pencils; pit26.txt lines
1700-1747).  Let `q = p^m` (`m ≥ 1`), and `ℳ` a finite collection of `n × n` rational matrices over
`F_p(X)`.  On their `F_p`-span `S` there is a random linear operation `Φ_ω` (`ω` in a finite
probability space) with values in linear pencils over `F_p`, which
* fixes linear pencils (with `X` renamed `Y`, i.e. the identity on `Fin N`),
* commutes with transposition when both `M` and `Mᵀ` lie in `S`, and
* satisfies, for every `M ∈ ℳ`, `E_ω r(Φ_ω M) ≤ 2 m (r(M) + 2 H(M) / (q - 1))`.  (`(*)`) -/
theorem appB_5 (p : ℕ) [Fact p.Prime] (N n m : ℕ) (hm : 1 ≤ m)
    (ℳ : Finset (Matrix (Fin n) (Fin n) (RatFn (Fin N) p))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ)
      (Φ : Ω → Submodule.span (ZMod p) (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (Fin N) p))) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (PolyRing (Fin N) p)),
      (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      (∀ ω M, IsPencil (Φ ω M)) ∧
      (∀ ω (P : Matrix (Fin n) (Fin n) (PolyRing (Fin N) p)) (hP : IsPencil P)
        (hmem : ratMat P ∈ Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (Fin N) p)))), Φ ω ⟨ratMat P, hmem⟩ = P) ∧
      (∀ ω (M M' : Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (Fin N) p)))),
        (M' : Matrix (Fin n) (Fin n) (RatFn (Fin N) p)) =
          (M : Matrix (Fin n) (Fin n) (RatFn (Fin N) p)).transpose →
          Φ ω M' = (Φ ω M).transpose) ∧
      (∀ (M : Matrix (Fin n) (Fin n) (RatFn (Fin N) p)) (hM : M ∈ ℳ),
        (∑ ω, w ω * ((ratRank (Φ ω ⟨M, Submodule.subset_span hM⟩) : ℕ) : ℝ)) ≤
          2 * m * ((M.rank : ℝ) + 2 * (height M : ℝ) / ((p : ℝ) ^ m - 1))) := by
  open RestrictedKAP.PIT.AppBSteps RestrictedKAP.PIT.Proved in
  focus
    classical
    set e := eq1 N with he
    let ℳ' : Finset (Matrix (Fin n) (Fin n) (RatFn (BlockVars (fun _ : Fin 1 => N)) p)) :=
      ℳ.image (fun M => M.map (ratEq e))
    obtain ⟨Ω, hΩ, w, Φ', hw0, hw1, hbm, hfix, htr, hbound⟩ :=
      AppBSteps.appB5_d 1 p (fun _ => N) n m hm ℳ'
    have hA : ∀ x ∈ Submodule.span (ZMod p) (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (Fin N) p))),
        ratLin e n x ∈ Submodule.span (ZMod p) (ℳ' : Set _) := by
      intro x hx
      have : Submodule.span (ZMod p) (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (Fin N) p))) ≤
          (Submodule.span (ZMod p) (ℳ' : Set _)).comap (ratLin e n) := by
        rw [Submodule.span_le]
        intro M hM
        exact Submodule.subset_span (by
          simp only [ℳ', Finset.coe_image, Set.mem_image]
          exact ⟨M, hM, rfl⟩)
      exact this hx
    let Ψ : Submodule.span (ZMod p) (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (Fin N) p))) →ₗ[ZMod p]
        Submodule.span (ZMod p) (ℳ' : Set _) := (ratLin e n).restrict hA
    refine ⟨Ω, hΩ, w, fun ω => (polyLin e.symm n).comp ((Φ' ω).comp Ψ), hw0, hw1, ?_, ?_, ?_, ?_⟩
    · intro ω M
      exact pencil_of_bm _ (hbm ω _)
    · intro ω P hP hmem
      have hP' : IsBM (P.map (MvPolynomial.rename e)) := fun i j => (bm_iff _).2 (hP i j)
      have hmem' : ratMat (P.map (MvPolynomial.rename e)) ∈
          Submodule.span (ZMod p) (ℳ' : Set _) := by
        have := hA _ hmem
        rwa [ratLin_apply, ← ratMat_map] at this
      have := hfix ω _ hP' hmem'
      show polyLin e.symm n (Φ' ω (Ψ ⟨ratMat P, hmem⟩)) = P
      have hΨ : Ψ ⟨ratMat P, hmem⟩ = ⟨ratMat (P.map (MvPolynomial.rename e)), hmem'⟩ :=
        Subtype.ext (by simp [Ψ, ratLin_apply, ratMat_map])
      rw [hΨ, this, polyLin_apply, poly_back]
    · intro ω M M' hMM
      show polyLin e.symm n (Φ' ω (Ψ M')) = (polyLin e.symm n (Φ' ω (Ψ M))).transpose
      have h1 := htr ω (Ψ M) (Ψ M') (by
        show ratLin e n (M' : Matrix (Fin n) (Fin n) (RatFn (Fin N) p)) =
          (ratLin e n (M : Matrix (Fin n) (Fin n) (RatFn (Fin N) p))).transpose
        rw [hMM, ratLin_apply, ratLin_apply, Matrix.transpose_map])
      rw [h1, polyLin_apply, polyLin_apply, Matrix.transpose_map]
    · intro M hM
      have hM' : M.map (ratEq e) ∈ ℳ' := Finset.mem_image_of_mem _ hM
      have := hbound _ hM'
      have hr : ∀ ω, ratRank ((polyLin e.symm n) ((Φ' ω) (Ψ ⟨M, Submodule.subset_span hM⟩))) =
          ratRank ((Φ' ω) ⟨M.map (ratEq e), Submodule.subset_span hM'⟩) := fun ω => by
        rw [polyLin_apply, ratRank_map]
        rfl
      rw [rank_ratEq, height_map_eq] at this
      calc _ = ∑ ω, w ω * ((ratRank ((Φ' ω) ⟨M.map (ratEq e), Submodule.subset_span hM'⟩) : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun ω _ => by rw [← hr ω]; rfl
        _ ≤ _ := by simpa using this

/-- **Corollary B.6** (pit26.txt lines 1771-1810; both clauses).  Lemma B.1 holds for matrices
whose entries are multilinear in `d` blocks of side variables, with constants depending on `d`
(and not on `p ≥ 5`, nor on the block sizes `nn i`): there is an additive family `T` of
block-multilinear matrices, with the rational-rank estimate and with the numerical estimate
(mean rank at `x ∈ F_p^{BlockVars nn}`). -/
theorem appB_6 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)),
          (∀ h i j, IsBlockMultilinear (P h i j)) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p),
            (∀ h i j, IsBlockMultilinear (T h i j)) ∧
            (𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) ∧
            (𝔼 h : G, 𝔼 x : BlockVars nn → ZMod p, ((evalMat x (P h - T h)).rank : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, 𝔼 x : BlockVars nn → ZMod p,
                ((evalMat x (addDefect P a b)).rank : ℝ) :=
  AppBSteps.appB_6_proof d

/-- **Corollary B.6, table form** (the numerical clause of `appB_6`, written for multilinear maps
`U₁ × ⋯ × U_l → Mat_{r × c}(F_p)` instead of polynomial matrices in coordinates of the `U i`).
This is the statement of §1.2 of [PIT26] (pit26.txt lines 175-183) with `C` independent of `p ≥ 5`.
It follows from `appB_6` by choosing bases of the `U i` (a multilinear map is a polynomial matrix
multilinear in the coordinate blocks; evaluation at `x` is evaluation at `u`); this dictionary is
not formalized (header, choice 8). -/
theorem appB_6_tables (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (U : Fin l → Type) [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
          [∀ i, Fintype (U i)] [DecidableEq (Fin l)] (r c : ℕ)
          (M : G → MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p))),
          ∃ L : G →ₗ[ZMod p]
              MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)),
            (𝔼 a : G, 𝔼 u : (∀ i, U i), ((M a u - L a u).rank : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, 𝔼 u : (∀ i, U i),
                ((M a u + M b u - M (a + b) u).rank : ℝ) := by
  classical
  obtain ⟨C, hC, h⟩ := appB_6 l
  refine ⟨C, hC, ?_⟩
  intro p _ hp G _ _ _ U _ _ _ hdec r c M
  obtain rfl : hdec = instDecidableEqFin l := Subsingleton.elim _ _
  have : ∀ i, Module.Finite (ZMod p) (U i) := fun i => Module.Finite.of_finite
  let nn : Fin l → ℕ := fun i => Module.finrank (ZMod p) (U i)
  let bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i) :=
    fun i => Module.finBasis (ZMod p) (U i)
  obtain ⟨T, hTm, h1, h2⟩ := h p hp nn G r c (fun g => tabPoly bas (M g))
    (fun g a b => tabPoly_isBlockMultilinear bas (M g) a b)
  let L : G →ₗ[ZMod p]
      MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)) :=
    { toFun := fun g => mlOfPoly bas (T g) (hTm g)
      map_add' := by
        intro g g'
        ext u : 1
        simp only [mlOfPoly_apply, map_add, evalMat_add, add_apply]
      map_smul' := by
        intro s g
        ext u : 1
        ext a b
        simp [mlOfPoly_apply, evalMat] }
  refine ⟨L, ?_⟩
  have hbij : Function.Bijective (uOf bas) :=
    ⟨fun x y hxy => by simpa [xOf_uOf] using congrArg (xOf bas) hxy,
     fun u => ⟨xOf bas u, uOf_xOf bas u⟩⟩
  have hL : ∀ g x, L g (uOf bas x) = evalMat x (T g) := by
    intro g x
    show mlOfPoly bas (T g) (hTm g) (uOf bas x) = _
    rw [mlOfPoly_apply, xOf_uOf]
  have e1 : (𝔼 a : G, 𝔼 u : (∀ i, U i), ((M a u - L a u).rank : ℝ)) =
      𝔼 h : G, 𝔼 x : BlockVars nn → ZMod p,
        ((evalMat x (tabPoly bas (M h) - T h)).rank : ℝ) := by
    refine Finset.expect_congr rfl fun a _ => ?_
    symm
    refine Fintype.expect_bijective (uOf bas) hbij _ _ fun x => ?_
    rw [evalMat_sub, evalMat_tabPoly, hL]
  have e2 : (𝔼 a : G, 𝔼 b : G, 𝔼 u : (∀ i, U i),
      ((M a u + M b u - M (a + b) u).rank : ℝ)) =
      𝔼 a : G, 𝔼 b : G, 𝔼 x : BlockVars nn → ZMod p,
        ((evalMat x (addDefect (fun g => tabPoly bas (M g)) a b)).rank : ℝ) := by
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
    symm
    refine Fintype.expect_bijective (uOf bas) hbij _ _ fun x => ?_
    simp only [addDefect, evalMat_sub, evalMat_add, evalMat_tabPoly]
  rw [e1, e2]
  exact h2

/-- **`matrix_stability` from the appendices.**  The exact statement of
`RestrictedKAP.PIT.matrix_stability` (`External.lean`), obtained from Corollary B.6 (table form),
whose constant is independent of `p ≥ 5`; for `l = 0` this is Lemma A.1 (`appA_1` with `k = F_p`). -/
theorem matrix_stability_of_appendix (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
        (U : Fin l → Type) [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
        [∀ i, Fintype (U i)] [DecidableEq (Fin l)] (r c : ℕ)
        (M : G → MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p))),
        ∃ L : G →ₗ[ZMod p] MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)),
          (𝔼 a : G, 𝔼 u : (∀ i, U i), ((M a u - L a u).rank : ℝ)) ≤
            C * 𝔼 a : G, 𝔼 b : G, 𝔼 u : (∀ i, U i),
              ((M a u + M b u - M (a + b) u).rank : ℝ) := by
  obtain ⟨C, hC, h⟩ := appB_6_tables l
  exact ⟨C, hC, fun G _ _ _ U _ _ _ _ r c M => h p hp G U r c M⟩

end RestrictedKAP.PIT

namespace RestrictedKAP.PIT.Proved

theorem appA_1_proved : type_of% @RestrictedKAP.PIT.appA_1 := @RestrictedKAP.PIT.appA_1
theorem appA_3_proved : type_of% @RestrictedKAP.PIT.appA_3 := @RestrictedKAP.PIT.appA_3
theorem appB_1_proved : type_of% @RestrictedKAP.PIT.appB_1 := @RestrictedKAP.PIT.appB_1
theorem appB_3_proved : type_of% @RestrictedKAP.PIT.appB_3 := @RestrictedKAP.PIT.appB_3
theorem appB_5_proved : type_of% @RestrictedKAP.PIT.appB_5 := @RestrictedKAP.PIT.appB_5
theorem appB_6_proved : type_of% @RestrictedKAP.PIT.appB_6 := @RestrictedKAP.PIT.appB_6

end RestrictedKAP.PIT.Proved
