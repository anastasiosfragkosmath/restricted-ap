module

public import RestrictedKAP.PIT.AppBDefs

/-!
# Numerical vs rational rank for `d` blocks (`appB2_blocks`)
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppBSteps.Blocks

open RestrictedKAP.PIT RestrictedKAP.PIT.AppBSteps MvPolynomial

section PencilK

open RestrictedKAP.PIT.MSAux

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem sum_rootMultiplicity_le_K (ι : ZMod p →+* K) (P : Polynomial K) :
    ∑ t : ZMod p, P.rootMultiplicity (ι t) ≤ P.natDegree := by
  classical
  have hinj : Function.Injective ι := ι.injective
  calc ∑ t : ZMod p, P.rootMultiplicity (ι t) = ∑ t : ZMod p, P.roots.count (ι t) := by
        simp [Polynomial.count_roots]
    _ = ∑ a ∈ Finset.univ.image ι, P.roots.count a := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑ a ∈ Finset.univ.image ι ∪ P.roots.toFinset, P.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card P.roots :=
        Multiset.sum_count_eq_card (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.2 ha))
    _ ≤ P.natDegree := Polynomial.card_roots' P

theorem sz_mult_K (ι : ZMod p →+* K) :
    ∀ (n : ℕ) (g : MvPolynomial (Fin n) K), g ≠ 0 →
      ∀ m : (Fin n → ZMod p) → ℕ, (∀ x, MinDeg (m x) (shiftPoly (fun i => ι (x i)) g)) →
        p * ∑ x, m x ≤ g.totalDegree * p ^ n
  | 0, g, hg, m, hm => by
    have h0 : ∀ x : Fin 0 → ZMod p, m x = 0 := by
      intro x
      have hne : shiftPoly (fun i => ι (x i)) g ≠ 0 :=
        fun h => hg (shiftPoly_injective _ (by simpa using h))
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.2 hne
      have := hm x α hα
      have hα0 : α.degree = 0 := by simp [Finsupp.degree_eq_sum]
      omega
    simp [h0]
  | n + 1, g, hg, m, hm => by
    classical
    set G := MvPolynomial.finSuccEquiv K n g with hG
    have hG0 : G ≠ 0 := by
      intro h; apply hg
      exact (map_eq_zero_iff _ (MvPolynomial.finSuccEquiv K n).injective).1 h
    set J := G.natDegree with hJ
    set gJ := G.leadingCoeff with hgJdef
    have hgJ : gJ ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hG0
    have hdeg : gJ.totalDegree + J ≤ g.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g J (show G.coeff J ≠ 0 from hgJ)
    let m' : (Fin n → ZMod p) → ℕ := fun x' => ordMin (shiftPoly (fun i => ι (x' i)) gJ)
    have IH := sz_mult_K ι n gJ hgJ m' (fun x' => minDeg_ordMin _)
    have key : ∀ x' : Fin n → ZMod p, ∑ t : ZMod p, m (Fin.cons t x') ≤ p * m' x' + J := by
      intro x'
      have hL : shiftPoly (fun i => ι (x' i)) gJ ≠ 0 :=
        fun h => hgJ (shiftPoly_injective _ (by simpa using h))
      obtain ⟨α0, hα0, hdeg0⟩ := exists_ordMin _ hL
      let φ : MvPolynomial (Fin n) K →ₗ[K] K :=
        (MvPolynomial.lcoeff K α0).comp (shiftPoly (fun i => ι (x' i))).toLinearMap
      let P := mapCoeffLin φ G
      have hPJ : P.coeff J ≠ 0 := by
        rw [mapCoeffLin_coeff]
        have : G.coeff J = gJ := rfl
        simpa [φ, this] using (MvPolynomial.mem_support_iff.1 hα0)
      have hP0 : P ≠ 0 := fun h => hPJ (by simp [h])
      have hPdeg : P.natDegree ≤ J := natDegree_mapCoeffLin_le φ G
      have hbound : ∀ t : ZMod p, m (Fin.cons t x') ≤ m' x' + P.rootMultiplicity (ι t) := by
        intro t
        have hcons : (fun i => ι ((Fin.cons t x' : Fin (n + 1) → ZMod p) i)) =
            (Fin.cons (ι t) (fun i => ι (x' i)) : Fin (n + 1) → K) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        set Q := Polynomial.taylor (ι t) P with hQ
        have hQ0 : Q ≠ 0 := fun h => hP0 ((Polynomial.taylor_eq_zero (ι t) P).1 h)
        set e0 := Q.natTrailingDegree with he0
        have hroot : P.rootMultiplicity (ι t) = e0 := by
          rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
          show _ = Q.natTrailingDegree
          rw [hQ, Polynomial.taylor_apply]
        have hcoef : Q.coeff e0 ≠ 0 := by
          have := Polynomial.trailingCoeff_eq_zero.not.2 hQ0
          exact this
        have hc : (shiftPoly (Fin.cons (ι t) (fun i => ι (x' i)) : Fin (n + 1) → K) g).coeff
            (Finsupp.cons e0 α0) = Q.coeff e0 := by
          rw [← MvPolynomial.finSuccEquiv_coeff_coeff, finSucc_shift, Polynomial.coeff_map]
          have := mapCoeffLin_taylor φ G (ι t) e0
          rw [MvPolynomial.algebraMap_eq] at this
          simpa [φ, MvPolynomial.coeff_C] using this.trans (by rfl)
        have hmem : Finsupp.cons e0 α0 ∈
            (shiftPoly (Fin.cons (ι t) (fun i => ι (x' i)) : Fin (n + 1) → K) g).support := by
          rw [MvPolynomial.mem_support_iff, hc]; exact hcoef
        have := hm (Fin.cons t x') _ (by rw [hcons]; exact hmem)
        rw [degree_cons_eq, hdeg0] at this
        change m (Fin.cons t x') ≤ ordMin (shiftPoly (fun i => ι (x' i)) gJ) +
          P.rootMultiplicity (ι t)
        rw [hroot]; omega
      calc ∑ t : ZMod p, m (Fin.cons t x')
          ≤ ∑ t : ZMod p, (m' x' + P.rootMultiplicity (ι t)) :=
            Finset.sum_le_sum fun t _ => hbound t
        _ = p * m' x' + ∑ t : ZMod p, P.rootMultiplicity (ι t) := by
            rw [Finset.sum_add_distrib]; simp [ZMod.card]
        _ ≤ p * m' x' + J := by
            have := sum_rootMultiplicity_le_K ι P
            omega
    have hsum : ∑ x : Fin (n + 1) → ZMod p, m x =
        ∑ x' : Fin n → ZMod p, ∑ t : ZMod p, m (Fin.cons t x') := by
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => ZMod p)) (fun p => m (Fin.cons p.1 p.2)) m
        (fun p => by simp [Fin.consEquiv])]
      rw [Fintype.sum_prod_type_right]
    have hcard : Fintype.card (Fin n → ZMod p) = p ^ n := by simp [ZMod.card]
    calc p * ∑ x : Fin (n + 1) → ZMod p, m x
        = p * ∑ x' : Fin n → ZMod p, ∑ t : ZMod p, m (Fin.cons t x') := by rw [hsum]
      _ ≤ p * ∑ x' : Fin n → ZMod p, (p * m' x' + J) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x' _ => key x')
      _ = p * (p * ∑ x', m' x') + p * (J * p ^ n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [hcard]; ring
      _ ≤ p * (gJ.totalDegree * p ^ n) + p * (J * p ^ n) := by
          have := IH
          gcongr
      _ = (gJ.totalDegree + J) * p ^ (n + 1) := by ring
      _ ≤ g.totalDegree * p ^ (n + 1) := Nat.mul_le_mul_right _ hdeg

/-- Pencil lemma over an extension field `K ⊇ F_p`, points taken in `F_p^n`. -/
theorem pencil_mean (ι : ZMod p →+* K) {n s : ℕ}
    (N : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) K))
    (hN : ∀ i j, (N i j).IsHomogeneous 1) (hg : N.det ≠ 0) :
    (1 - 1 / (p : ℝ)) * (s : ℝ) ≤
      𝔼 x : Fin n → ZMod p,
        ((N.map (MvPolynomial.eval (fun i => ι (x i)))).rank : ℝ) := by
  classical
  let mx : (Fin n → ZMod p) → ℕ :=
    fun x => s - (N.map (MvPolynomial.eval (fun i => ι (x i)))).rank
  have hsz := sz_mult_K ι n N.det hg mx
    (fun x => MSAux.minDeg_det_pencil N hN (fun i => ι (x i)))
  have hdeg : N.det.totalDegree ≤ s := (MSAux.det_isHomogeneous N hN).totalDegree_le
  have hsz' : p * ∑ x, mx x ≤ s * p ^ n := hsz.trans (Nat.mul_le_mul_right _ hdeg)
  have hrks : ∀ x : Fin n → ZMod p,
      (N.map (MvPolynomial.eval (fun i => ι (x i)))).rank ≤ s := fun x => by
    have := Matrix.rank_le_card_height (N.map (MvPolynomial.eval (fun i => ι (x i))))
    simpa using this
  have hpt : ∀ x : Fin n → ZMod p, (s : ℝ) - (mx x : ℝ) =
      ((N.map (MvPolynomial.eval (fun i => ι (x i)))).rank : ℝ) := by
    intro x
    simp only [mx]
    rw [Nat.cast_sub (hrks x)]; ring
  have hE : (𝔼 x : Fin n → ZMod p, ((s : ℝ) - (mx x : ℝ))) =
      𝔼 x : Fin n → ZMod p, ((N.map (MvPolynomial.eval (fun i => ι (x i)))).rank : ℝ) :=
    Finset.expect_congr rfl fun x _ => hpt x
  rw [Finset.expect_sub_distrib] at hE
  have hmx : (𝔼 x : Fin n → ZMod p, (mx x : ℝ)) ≤ (s : ℝ) / p := by
    rw [Fintype.expect_eq_sum_div_card]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hcn : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by simp [ZMod.card]
    rw [hcn, div_le_div_iff₀ (by positivity) hp0]
    have : ((p * ∑ x, mx x : ℕ) : ℝ) ≤ ((s * p ^ n : ℕ) : ℝ) := by exact_mod_cast hsz'
    push_cast at this
    linarith
  have hconst : (𝔼 x : Fin n → ZMod p, (s : ℝ)) = s := by simp
  rw [hconst] at hE
  have : (1 - 1 / (p : ℝ)) * (s : ℝ) = (s : ℝ) - (s : ℝ) / p := by ring
  rw [this]
  linarith

end PencilK

section Wt
variable {R : Type} [CommRing R] {σ τ T : Type} [Fintype σ] [CommRing T] [Algebra R T]

theorem weight_eq_sum (w : σ → ℕ) (α : σ →₀ ℕ) : Finsupp.weight w α = ∑ s, α s * w s := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

theorem wh_aeval (w : σ → ℕ) (w' : τ → ℕ) (g : σ → MvPolynomial τ T) (m : ℕ)
    (hg : ∀ s, IsWeightedHomogeneous w' (g s) (w s)) {f : MvPolynomial σ R}
    (hf : IsWeightedHomogeneous w f m) :
    IsWeightedHomogeneous w' (aeval g f) m := by
  classical
  rw [aeval_def, eval₂_eq']
  refine IsWeightedHomogeneous.sum _ _ _ fun α hα => ?_
  have h1 : IsWeightedHomogeneous w' (algebraMap R (MvPolynomial τ T) (f.coeff α)) 0 := by
    rw [MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C _ _
  have h2 : IsWeightedHomogeneous w' (∏ s, g s ^ α s) (∑ s, α s * w s) := by
    refine IsWeightedHomogeneous.prod _ _ _ fun s _ => ?_
    simpa using (hg s).pow (α s)
  have h3 := h1.mul h2
  have hw : ∑ s, α s * w s = m := by
    rw [← weight_eq_sum]; exact hf (mem_support_iff.1 hα)
  rw [hw, zero_add] at h3
  exact h3
end Wt

section Expect
variable {p : ℕ} [Fact p.Prime]

theorem expect_restrict {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (h : (α → ZMod p) → ℝ) :
    (𝔼 y : β → ZMod p, h (y ∘ e)) = 𝔼 z : α → ZMod p, h z := by
  classical
  let P : β → Prop := fun b => b ∈ Set.range e
  let e1 := Equiv.piEquivPiSubtypeProd P (fun _ => ZMod p)
  let e2 : (({b // P b}) → ZMod p) ≃ (α → ZMod p) :=
    Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl _)
  let e3 := e1.trans (Equiv.prodCongr e2 (Equiv.refl _))
  have h1 : (𝔼 y : β → ZMod p, h (y ∘ e)) = 𝔼 q : (α → ZMod p) × ({b // ¬ P b} → ZMod p), h q.1 := by
    refine Fintype.expect_equiv e3 _ _ fun y => ?_
    show h (y ∘ e) = h (e3 y).1
    congr 1
  rw [h1, ← Finset.univ_product_univ, Finset.expect_product (f := fun q => h q.1)]
  simp

theorem expect_comb {β : Type} [Fintype β] [DecidableEq β] (A : β → Prop) [DecidablePred A]
    (G : (β → ZMod p) → ℝ) :
    (𝔼 y0 : β → ZMod p, 𝔼 y' : β → ZMod p, G (fun s => if A s then y0 s else y' s)) =
      𝔼 z : β → ZMod p, G z := by
  classical
  let T : (β → ZMod p) × (β → ZMod p) → (β → ZMod p) × (β → ZMod p) :=
    fun q => (fun s => if A s then q.1 s else q.2 s, fun s => if A s then q.2 s else q.1 s)
  have hT : Function.Involutive T := by
    intro q
    ext s <;> by_cases hs : A s <;> simp [T, hs]
  have h1 : (𝔼 y0 : β → ZMod p, 𝔼 y' : β → ZMod p, G (fun s => if A s then y0 s else y' s)) =
      𝔼 q : (β → ZMod p) × (β → ZMod p), G (T q).1 := by
    rw [← Finset.univ_product_univ, Finset.expect_product (f := fun q => G (T q).1)]
  rw [h1]
  have h2 : (𝔼 q : (β → ZMod p) × (β → ZMod p), G (T q).1) =
      𝔼 q : (β → ZMod p) × (β → ZMod p), G q.1 :=
    Fintype.expect_equiv hT.toPerm _ _ fun q => rfl
  rw [h2, ← Finset.univ_product_univ, Finset.expect_product (f := fun q => G q.1)]
  simp

end Expect

section BlockDefs

variable {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime]

/-- weight counting the degree in block `i` -/
def wt (nn : Fin d → ℕ) (i : Fin d) : BlockVars nn → ℕ := fun s => if s.1 = i then 1 else 0

theorem mult_of_isBM {f : PolyRing (BlockVars nn) p} (h : IsBlockMultilinear f) (i : Fin d) :
    IsWeightedHomogeneous (wt nn i) f 1 := by
  intro α hα
  have h1 := h α (mem_support_iff.2 hα) i
  rw [weight_eq_sum]
  simp only [wt, Fintype.sum_sigma]
  have : ∀ x : Fin d, (∑ j : Fin (nn x), α ⟨x, j⟩ * if x = i then 1 else 0) =
      if x = i then ∑ j : Fin (nn x), α ⟨x, j⟩ else 0 := by
    intro x; split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h1

/-- substitute constants for the variables of the blocks in `B` -/
def specV (B : Finset (Fin d)) (y : BlockVars nn → ZMod p) :
    PolyRing (BlockVars nn) p →ₐ[ZMod p] PolyRing (BlockVars nn) p :=
  aeval (fun s => if s.1 ∈ B then C (y s) else X s)

theorem specV_X (B : Finset (Fin d)) (y : BlockVars nn → ZMod p) (s : BlockVars nn) :
    specV B y (X s) = if s.1 ∈ B then C (y s) else X s := by
  simp [specV]

theorem specV_congr (B : Finset (Fin d)) {y y' : BlockVars nn → ZMod p}
    (h : ∀ s : BlockVars nn, s.1 ∈ B → y s = y' s) : specV B y = specV B y' := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [specV_X, specV_X]
  by_cases hs : s.1 ∈ B
  · simp [hs, h s hs]
  · simp [hs]

theorem specV_insert (i : Fin d) (B : Finset (Fin d)) (y : BlockVars nn → ZMod p) :
    specV (insert i B) y = (specV B y).comp (specV {i} y) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [AlgHom.comp_apply, specV_X, specV_X]
  by_cases h1 : s.1 = i
  · simp [h1]
  · by_cases h2 : s.1 ∈ B
    · simp [h1, h2, specV_X]
    · simp [h1, h2, specV_X]

theorem specV_empty (y : BlockVars nn → ZMod p) : specV (∅ : Finset (Fin d)) y = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  intro s
  simp [specV_X]

theorem specV_univ (y : BlockVars nn → ZMod p) (f : PolyRing (BlockVars nn) p) :
    specV Finset.univ y f = C (MvPolynomial.eval y f) := by
  have : (specV (Finset.univ : Finset (Fin d)) y).toRingHom =
      (C : ZMod p →+* PolyRing (BlockVars nn) p).comp (MvPolynomial.eval y) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [specV]
    · intro s; simp [specV_X]
  exact DFunLike.congr_fun this f

theorem mult_spec {B : Finset (Fin d)} {i : Fin d} (hi : i ∉ B) (y : BlockVars nn → ZMod p)
    {f : PolyRing (BlockVars nn) p} (hf : IsWeightedHomogeneous (wt nn i) f 1) :
    IsWeightedHomogeneous (wt nn i) (specV B y f) 1 := by
  refine wh_aeval (wt nn i) (wt nn i) _ 1 (fun s => ?_) hf
  by_cases hs : s.1 ∈ B
  · have : wt nn i s = 0 := by
      have : s.1 ≠ i := fun h => hi (h ▸ hs)
      simp [wt, this]
    simp only [hs, ite_true, this]
    exact isWeightedHomogeneous_C _ _
  · simp only [hs, ite_false]
    exact isWeightedHomogeneous_X _ _ _

end BlockDefs

section Phi

variable {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime]

theorem alg_C (σ : Type) (r : ZMod p) :
    algebraMap (ZMod p) (RatFn σ p) r = algebraMap (PolyRing σ p) (RatFn σ p) (C r) := by
  rw [IsScalarTower.algebraMap_apply (ZMod p) (PolyRing σ p) (RatFn σ p), MvPolynomial.algebraMap_eq]

/-- Turn the variables of block `i` into the indeterminates of a polynomial ring over the
fraction field; the other variables become scalars. -/
def phiBlk (i : Fin d) : PolyRing (BlockVars nn) p →ₐ[ZMod p]
    MvPolynomial (Fin (nn i)) (RatFn (BlockVars nn) p) :=
  aeval (fun s => if h : s.1 = i then X (Fin.cast (congrArg nn h) s.2)
    else C (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) (X s)))

theorem phiBlk_homog (i : Fin d) {f : PolyRing (BlockVars nn) p}
    (hf : IsWeightedHomogeneous (wt nn i) f 1) : (phiBlk i f).IsHomogeneous 1 := by
  refine wh_aeval (wt nn i) 1 _ 1 (fun s => ?_) hf
  by_cases h : s.1 = i
  · simp only [h, dite_true, wt, ite_true]
    exact isWeightedHomogeneous_X _ _ _
  · simp only [h, dite_false, wt, ite_false]
    exact isWeightedHomogeneous_C _ _

theorem phiBlk_eval_generic (i : Fin d) (f : PolyRing (BlockVars nn) p) :
    MvPolynomial.eval (fun j => algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p)
      (X ⟨i, j⟩)) (phiBlk i f) =
      algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) f := by
  have : (MvPolynomial.eval (fun j => algebraMap (PolyRing (BlockVars nn) p)
      (RatFn (BlockVars nn) p) (X ⟨i, j⟩))).comp (phiBlk i).toRingHom =
      (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [phiBlk, alg_C]
    · intro s
      obtain ⟨i', j⟩ := s
      by_cases h : i' = i
      · subst h; simp [phiBlk]
      · simp [phiBlk, h]
  exact DFunLike.congr_fun this f

theorem phiBlk_eval_spec (i : Fin d) (y : BlockVars nn → ZMod p) (f : PolyRing (BlockVars nn) p) :
    MvPolynomial.eval (fun j => algebraMap (ZMod p) (RatFn (BlockVars nn) p) (y ⟨i, j⟩))
      (phiBlk i f) =
      algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) (specV {i} y f) := by
  have : (MvPolynomial.eval (fun j => algebraMap (ZMod p) (RatFn (BlockVars nn) p) (y ⟨i, j⟩))).comp
      (phiBlk i).toRingHom =
      (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p)).comp
        (specV {i} y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [phiBlk, alg_C, specV]
    · intro s
      obtain ⟨i', j⟩ := s
      by_cases h : i' = i
      · subst h; simp [phiBlk, specV_X, alg_C]
      · simp [phiBlk, h, specV_X]
  exact DFunLike.congr_fun this f

end Phi

section Step

variable {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime]

theorem step_block (i : Fin d) {r c : ℕ}
    (N : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p))
    (hN : ∀ a b, IsWeightedHomogeneous (wt nn i) (N a b) 1) :
    (1 - 1 / (p : ℝ)) * (ratRank N : ℝ) ≤
      𝔼 y : BlockVars nn → ZMod p, ((ratRank (N.map (specV {i} y)) : ℕ) : ℝ) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ratRank N = s := ⟨_, rfl⟩
  obtain ⟨ρ, γ, hdet⟩ := MSAux.exists_minor_ne_zero_aux (ratMat N) s hs
  set N' : Matrix (Fin s) (Fin s) (PolyRing (BlockVars nn) p) := N.submatrix ρ γ with hN'
  have hg : N'.det ≠ 0 := by
    intro h0
    apply hdet
    have h4 := RingHom.map_det (algebraMap (PolyRing (BlockVars nn) p)
      (RatFn (BlockVars nn) p)) N'
    have : (ratMat N).submatrix ρ γ =
        N'.map (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p)) := rfl
    rw [this]
    rw [h0, map_zero] at h4
    exact h4.symm
  set Ñ : Matrix (Fin s) (Fin s) (MvPolynomial (Fin (nn i)) (RatFn (BlockVars nn) p)) :=
    N'.map (phiBlk i) with hÑ
  have hdetÑ : Ñ.det ≠ 0 := by
    have h1 : Ñ.det = phiBlk i N'.det := by
      have := RingHom.map_det (phiBlk i).toRingHom N'
      exact this.symm
    rw [h1]
    intro h0
    apply hg
    have h2 := phiBlk_eval_generic i N'.det
    rw [h0, map_zero] at h2
    exact IsFractionRing.injective (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p)
      (h2.symm.trans (map_zero _).symm)
  have hhom : ∀ a b, (Ñ a b).IsHomogeneous 1 := fun a b => phiBlk_homog i (hN _ _)
  have hpen := pencil_mean (algebraMap (ZMod p) (RatFn (BlockVars nn) p)) Ñ hhom hdetÑ
  let e : Fin (nn i) ↪ BlockVars nn := ⟨fun j => (⟨i, j⟩ : BlockVars nn), fun a b h => by simpa using h⟩
  rw [← expect_restrict e (fun z : Fin (nn i) → ZMod p =>
    ((Ñ.map (MvPolynomial.eval (fun j => algebraMap (ZMod p) (RatFn (BlockVars nn) p) (z j)))).rank : ℝ))] at hpen
  have hpt : ∀ y : BlockVars nn → ZMod p,
      ((Ñ.map (MvPolynomial.eval (fun j => algebraMap (ZMod p) (RatFn (BlockVars nn) p)
        ((y ∘ e) j)))).rank : ℝ) ≤ ((ratRank (N.map (specV {i} y)) : ℕ) : ℝ) := by
    intro y
    have h1 : Ñ.map (MvPolynomial.eval (fun j => algebraMap (ZMod p) (RatFn (BlockVars nn) p)
        ((y ∘ e) j))) = (ratMat (N.map (specV {i} y))).submatrix ρ γ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.submatrix_apply, ratMat, hÑ, hN']
      exact phiBlk_eval_spec i y _
    rw [h1]
    exact_mod_cast Matrix.rank_submatrix_le _ ρ γ
  have : (1 - 1 / (p : ℝ)) * (s : ℝ) ≤
      𝔼 y : BlockVars nn → ZMod p, ((ratRank (N.map (specV {i} y)) : ℕ) : ℝ) :=
    hpen.trans (Finset.expect_le_expect fun y _ => hpt y)
  rw [hs]; exact this

end Step

section Induct

variable {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime]

theorem blocks_ind (B : Finset (Fin d)) : ∀ {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)),
    (∀ i ∈ B, ∀ a b, IsWeightedHomogeneous (wt nn i) (M a b) 1) →
    (1 - 1 / (p : ℝ)) ^ B.card * (ratRank M : ℝ) ≤
      𝔼 y : BlockVars nn → ZMod p, ((ratRank (M.map (specV B y)) : ℕ) : ℝ) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro r c M _
    have : ∀ y : BlockVars nn → ZMod p, M.map (specV (∅ : Finset (Fin d)) y) = M := by
      intro y; ext a b; simp [specV_empty]
    simp [this]
  | insert i B hi ih =>
    intro r c M hM
    have hp1 : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have h1 : 1 / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    have hc' : 0 ≤ (1 - 1 / (p : ℝ)) ^ B.card := pow_nonneg hp1 _
    have hstep := step_block i M (fun a b => hM i (Finset.mem_insert_self _ _) a b)
    have hIH : ∀ y0 : BlockVars nn → ZMod p,
        (1 - 1 / (p : ℝ)) ^ B.card * ((ratRank (M.map (specV {i} y0)) : ℕ) : ℝ) ≤
          𝔼 y' : BlockVars nn → ZMod p,
            ((ratRank ((M.map (specV {i} y0)).map (specV B y')) : ℕ) : ℝ) := by
      intro y0
      refine ih _ (fun i' hi' a b => ?_)
      have hne : i' ∉ ({i} : Finset (Fin d)) := by
        intro h; rw [Finset.mem_singleton] at h; exact hi (h ▸ hi')
      exact mult_spec hne y0 (hM i' (Finset.mem_insert_of_mem hi') a b)
    have hcomb : ∀ y0 y' : BlockVars nn → ZMod p,
        ((ratRank ((M.map (specV {i} y0)).map (specV B y')) : ℕ) : ℝ) =
        ((ratRank (M.map (specV (insert i B)
          (fun s => if s.1 = i then y0 s else y' s))) : ℕ) : ℝ) := by
      intro y0 y'
      congr 2
      rw [Matrix.map_map, specV_insert]
      have e1 : specV {i} (fun s : BlockVars nn => if s.1 = i then y0 s else y' s) = specV {i} y0 :=
        specV_congr _ (fun s hs => by
          rw [Finset.mem_singleton] at hs; simp [hs])
      have e2 : specV B (fun s : BlockVars nn => if s.1 = i then y0 s else y' s) = specV B y' :=
        specV_congr _ (fun s hs => by
          have : s.1 ≠ i := fun h => hi (h ▸ hs)
          simp [this])
      rw [e1, e2]
      rfl
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    calc (1 - 1 / (p : ℝ)) ^ B.card * (1 - 1 / (p : ℝ)) * (ratRank M : ℝ)
        = (1 - 1 / (p : ℝ)) ^ B.card * ((1 - 1 / (p : ℝ)) * (ratRank M : ℝ)) := by ring
      _ ≤ (1 - 1 / (p : ℝ)) ^ B.card *
          𝔼 y0 : BlockVars nn → ZMod p, ((ratRank (M.map (specV {i} y0)) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hstep hc'
      _ = 𝔼 y0 : BlockVars nn → ZMod p, ((1 - 1 / (p : ℝ)) ^ B.card *
          ((ratRank (M.map (specV {i} y0)) : ℕ) : ℝ)) := by rw [Finset.mul_expect]
      _ ≤ 𝔼 y0 : BlockVars nn → ZMod p, 𝔼 y' : BlockVars nn → ZMod p,
            ((ratRank (M.map (specV (insert i B)
              (fun s => if s.1 = i then y0 s else y' s))) : ℕ) : ℝ) :=
          Finset.expect_le_expect fun y0 _ => by
            refine (hIH y0).trans (le_of_eq ?_)
            exact Finset.expect_congr rfl fun y' _ => hcomb y0 y'
      _ = _ := expect_comb (fun s : BlockVars nn => s.1 = i)
            (fun z => ((ratRank (M.map (specV (insert i B) z)) : ℕ) : ℝ))

theorem ratRank_const_le {σ : Type} {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod p)) :
    ratRank (A.map (C : ZMod p →+* PolyRing σ p)) ≤ A.rank := by
  obtain ⟨t, ht⟩ : ∃ t, ratRank (A.map (C : ZMod p →+* PolyRing σ p)) = t := ⟨_, rfl⟩
  obtain ⟨ρ, γ, hdet⟩ := MSAux.exists_minor_ne_zero_aux
    (ratMat (A.map (C : ZMod p →+* PolyRing σ p))) t ht
  have h1 : ((ratMat (A.map (C : ZMod p →+* PolyRing σ p))).submatrix ρ γ).det =
      ((algebraMap (PolyRing σ p) (RatFn σ p)).comp C) ((A.submatrix ρ γ).det) := by
    rw [RingHom.map_det]
    congr 1
  have h2 : (A.submatrix ρ γ).det ≠ 0 := by
    intro h; apply hdet; rw [h1, h, map_zero]
  rw [ht]
  exact MSAux.le_rank_of_minor_ne_zero A ρ γ h2

end Induct

theorem appB2_blocks_proof (d : ℕ) (p : ℕ) [Fact p.Prime] (nn : Fin d → ℕ) (r c : ℕ)
    (M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p))
    (hM : ∀ i j, IsBlockMultilinear (M i j)) :
    (1 - 1 / (p : ℝ)) ^ d * (ratRank M : ℝ) ≤
      𝔼 x : BlockVars nn → ZMod p, ((evalMat x M).rank : ℝ) := by
  classical
  have h := blocks_ind (Finset.univ : Finset (Fin d)) M
    (fun i _ a b => mult_of_isBM (hM a b) i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (Finset.expect_le_expect fun y _ => ?_)
  have : M.map (specV Finset.univ y) = (evalMat y M).map (C : ZMod p →+* PolyRing (BlockVars nn) p) := by
    ext a b; simp [specV_univ, evalMat]
  rw [this]
  exact_mod_cast ratRank_const_le _


end RestrictedKAP.PIT.AppBSteps.Blocks
