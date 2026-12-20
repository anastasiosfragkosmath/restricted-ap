module

public import RestrictedKAP.PIT.AppBDefs
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.AppBSteps.Height

open RestrictedKAP.PIT

section Basic

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- The empty minor index. -/
def I0 (r c : ℕ) : MinorIdx r c :=
  ⟨⟨0, Nat.succ_pos _⟩, (Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty)⟩

theorem minors_I0 {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) : minorsList M (I0 r c) = 1 := by
  simp [minorsList, I0]

theorem alg_inj : Function.Injective (algebraMap (PolyRing σ p) (RatFn σ p)) :=
  IsFractionRing.injective _ _

/-- Uniqueness up to units: a primitive vector has degrees at most those of any proportional
polynomial vector. -/
theorem prim_deg_le {r c : ℕ} {M : Matrix (Fin r) (Fin c) (RatFn σ p)}
    {w : MinorIdx r c → PolyRing σ p} (hw : IsPrimitiveMinorList M w)
    {u : MinorIdx r c → PolyRing σ p} {s : RatFn σ p} (hs : s ≠ 0)
    (hu : ∀ i, algebraMap (PolyRing σ p) (RatFn σ p) (u i) = s * minorsList M i) (i : MinorIdx r c) :
    (w i).totalDegree ≤ (u i).totalDegree := by
  classical
  letI : GCDMonoid (PolyRing σ p) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨t, ht, hwt⟩ := hw.1
  have hw0 : w (I0 r c) ≠ 0 := by
    intro h
    have := hwt (I0 r c)
    rw [h, minors_I0] at this
    simp at this
    exact ht this.symm
  have hu0 : u (I0 r c) ≠ 0 := by
    intro h
    have := hu (I0 r c)
    rw [h, minors_I0] at this
    simp at this
    exact hs this.symm
  have key : ∀ j, w (I0 r c) * u j = u (I0 r c) * w j := by
    intro j
    apply alg_inj
    simp only [map_mul, hwt, hu, minors_I0]
    ring
  obtain ⟨a, b, ha, hb, hunit⟩ := extract_gcd (w (I0 r c)) (u (I0 r c))
  have hg : gcd (w (I0 r c)) (u (I0 r c)) ≠ 0 := by
    intro h; rw [gcd_eq_zero_iff] at h; exact hw0 h.1
  generalize gcd (w (I0 r c)) (u (I0 r c)) = g at ha hb hg hunit
  have key2 : ∀ j, a * u j = b * w j := by
    intro j
    have h1 := key j
    have h2 : g * (a * u j) = g * (b * w j) := by
      rw [← mul_assoc, ← mul_assoc, ← ha, ← hb]; exact h1
    exact mul_left_cancel₀ hg h2
  have hrel : IsRelPrime a b := by
    intro d hda hdb
    have h3 : d ∣ gcd a b := GCDMonoid.dvd_gcd hda hdb
    exact isUnit_of_dvd_unit h3 hunit
  have hau : IsUnit a := by
    apply hw.2
    intro j
    exact hrel.dvd_of_dvd_mul_left (⟨u j, (key2 j).symm⟩ : a ∣ b * w j)
  have hb0 : b ≠ 0 := by
    intro h
    apply hu0
    rw [hb, h, mul_zero]
  by_cases hwi : w i = 0
  · simp [hwi]
  have hui : u i ≠ 0 := by
    intro h
    have := key2 i
    rw [h] at this
    simp at this
    rcases this.symm with h' | h'
    · exact hwi h'
    · exact hb0 h'
  obtain ⟨a', ha'⟩ := hau.exists_right_inv
  have ha0 : a.totalDegree = 0 := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain (f := a) (g := a')
      (left_ne_zero_of_mul_eq_one ha') (right_ne_zero_of_mul_eq_one ha')
    rw [ha', MvPolynomial.totalDegree_one] at h1
    omega
  have h2 := congrArg MvPolynomial.totalDegree (key2 i)
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul_eq_one ha') hui,
    MvPolynomial.totalDegree_mul_of_isDomain hb0 hwi, ha0] at h2
  omega

/-- Existence of a primitive minor list (clear denominators, divide by the gcd). -/
theorem exists_prim {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    ∃ w : MinorIdx r c → PolyRing σ p, IsPrimitiveMinorList M w := by
  classical
  letI : NormalizedGCDMonoid (PolyRing σ p) :=
    @UniqueFactorizationMonoid.toNormalizedGCDMonoid (PolyRing σ p) _ _
      (UniqueFactorizationMonoid.strongNormalizationMonoid).toNormalizationMonoid
  have hd : ∀ i : MinorIdx r c, ∃ a b : PolyRing σ p, b ≠ 0 ∧
      algebraMap (PolyRing σ p) (RatFn σ p) a / algebraMap (PolyRing σ p) (RatFn σ p) b
        = minorsList M i := by
    intro i
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := PolyRing σ p) (minorsList M i)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, h⟩
  choose a b hb hab using hd
  set B : PolyRing σ p := ∏ i, b i with hB
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have hu : ∀ i, ∃ u : PolyRing σ p, algebraMap (PolyRing σ p) (RatFn σ p) u =
      algebraMap (PolyRing σ p) (RatFn σ p) B * minorsList M i := by
    intro i
    have hdv : b i ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨e, he⟩ := hdv
    refine ⟨a i * e, ?_⟩
    have hbi : algebraMap (PolyRing σ p) (RatFn σ p) (b i) ≠ 0 :=
      (map_ne_zero_iff _ alg_inj).2 (hb i)
    rw [← hab i, he]
    simp only [map_mul]
    field_simp
  choose u hu using hu
  have hne : (Finset.univ : Finset (MinorIdx r c)).Nonempty := ⟨I0 r c, Finset.mem_univ _⟩
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd (s := Finset.univ) u hne
  have hu0 : u (I0 r c) ≠ 0 := by
    intro h
    have := hu (I0 r c)
    rw [h, minors_I0] at this
    simp at this
    exact hB0 (alg_inj (by simpa using this.symm))
  have hG : (Finset.univ : Finset (MinorIdx r c)).gcd u ≠ 0 := by
    intro h
    rw [Finset.gcd_eq_zero_iff] at h
    exact hu0 (h _ (Finset.mem_univ _))
  refine ⟨g, ⟨algebraMap (PolyRing σ p) (RatFn σ p) B /
      algebraMap (PolyRing σ p) (RatFn σ p) ((Finset.univ : Finset (MinorIdx r c)).gcd u), ?_, ?_⟩, ?_⟩
  · exact div_ne_zero ((map_ne_zero_iff _ alg_inj).2 hB0) ((map_ne_zero_iff _ alg_inj).2 hG)
  · intro i
    have h1 := hg i (Finset.mem_univ _)
    have h2 := hu i
    rw [h1, map_mul] at h2
    have hG' : algebraMap (PolyRing σ p) (RatFn σ p) ((Finset.univ : Finset (MinorIdx r c)).gcd u) ≠ 0 :=
      (map_ne_zero_iff _ alg_inj).2 hG
    field_simp
    rw [mul_comm]
    exact h2
  · intro q hq
    have : q ∣ (Finset.univ : Finset (MinorIdx r c)).gcd g := Finset.dvd_gcd fun i _ => hq i
    rw [hg1] at this
    exact isUnit_of_dvd_one this

theorem height_eq_of_prim {r c : ℕ} {M : Matrix (Fin r) (Fin c) (RatFn σ p)}
    {w : MinorIdx r c → PolyRing σ p} (hw : IsPrimitiveMinorList M w) :
    height M = Finset.univ.sup (fun i => (w i).totalDegree) := by
  have hS : {h : ℕ | ∃ w' : MinorIdx r c → PolyRing σ p, IsPrimitiveMinorList M w' ∧
      h = Finset.univ.sup (fun i => (w' i).totalDegree)} =
      {Finset.univ.sup (fun i => (w i).totalDegree)} := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w', hw', rfl⟩
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        obtain ⟨t, ht, hwt⟩ := hw.1
        obtain ⟨t', ht', hwt'⟩ := hw'.1
        refine le_trans (prim_deg_le hw' (u := w) ht hwt i) (Finset.le_sup (f := fun i => (w i).totalDegree) (Finset.mem_univ i))
      · apply Finset.sup_le
        intro i _
        obtain ⟨t, ht, hwt⟩ := hw.1
        obtain ⟨t', ht', hwt'⟩ := hw'.1
        refine le_trans (prim_deg_le hw (u := w') ht' hwt' i) (Finset.le_sup (f := fun i => (w' i).totalDegree) (Finset.mem_univ i))
    · intro h; exact ⟨w, hw, h⟩
  unfold height
  rw [hS, csSup_singleton]

theorem height_spec {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    ∃ w : MinorIdx r c → PolyRing σ p, IsPrimitiveMinorList M w ∧
      height M = Finset.univ.sup (fun i => (w i).totalDegree) := by
  obtain ⟨w, hw⟩ := exists_prim M
  exact ⟨w, hw, height_eq_of_prim hw⟩

/-- Any proportional polynomial vector bounds the height. -/
theorem height_le_of_prop {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) (D : ℕ)
    (s : RatFn σ p) (hs : s ≠ 0) (u : MinorIdx r c → PolyRing σ p)
    (hu : ∀ i, algebraMap (PolyRing σ p) (RatFn σ p) (u i) = s * minorsList M i)
    (hD : ∀ i, (u i).totalDegree ≤ D) : height M ≤ D := by
  obtain ⟨w, hw, hh⟩ := height_spec M
  rw [hh]
  exact Finset.sup_le fun i _ => (prim_deg_le hw hs hu i).trans (hD i)

/-- Every minor of `M` is bounded: `s * minor` is a polynomial of degree `≤ height M`. -/
theorem exists_bound {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    ∃ s : RatFn σ p, s ≠ 0 ∧ ∀ i : MinorIdx r c, ∃ q : PolyRing σ p, q.totalDegree ≤ height M ∧
      algebraMap (PolyRing σ p) (RatFn σ p) q = s * minorsList M i := by
  obtain ⟨w, hw, hh⟩ := height_spec M
  obtain ⟨t, ht, hwt⟩ := hw.1
  exact ⟨t, ht, fun i => ⟨w i, hh ▸ Finset.le_sup (f := fun i => (w i).totalDegree) (Finset.mem_univ i), hwt i⟩⟩

/-- Swap rows and columns of a minor index. -/
def swapIdx {r c : ℕ} (i : MinorIdx c r) : MinorIdx r c :=
  ⟨⟨(i.1 : ℕ), by have := i.1.2; omega⟩, (i.2.2, i.2.1)⟩

theorem minors_transpose {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) (i : MinorIdx c r) :
    minorsList M.transpose i = minorsList M (swapIdx i) := by
  obtain ⟨k, ρ, γ⟩ := i
  simp only [minorsList, swapIdx]
  rw [← Matrix.det_transpose]
  rfl

theorem height_transpose_le {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height M.transpose ≤ height M := by
  obtain ⟨s, hs, hq⟩ := exists_bound M
  choose q hq1 hq2 using hq
  exact height_le_of_prop M.transpose (height M) s hs (fun i => q (swapIdx i))
    (fun i => by rw [hq2, minors_transpose]) (fun i => hq1 _)

theorem height_transpose_proof {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height M.transpose = height M :=
  le_antisymm (height_transpose_le M) (by simpa using height_transpose_le M.transpose)

theorem height_smul_const_proof {r c : ℕ} (a : ZMod p) (ha : a ≠ 0)
    (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (algebraMap (ZMod p) (RatFn σ p) a • M) ≤ height M := by
  obtain ⟨s, hs, hq⟩ := exists_bound M
  choose q hq1 hq2 using hq
  refine height_le_of_prop _ (height M) s hs
    (fun i => MvPolynomial.C (a ^ (i.1 : ℕ)) * q i) (fun i => ?_) (fun i => ?_)
  · have h1 : minorsList (algebraMap (ZMod p) (RatFn σ p) a • M) i =
        algebraMap (ZMod p) (RatFn σ p) a ^ (i.1 : ℕ) * minorsList M i := by
      simp only [minorsList]
      have : (algebraMap (ZMod p) (RatFn σ p) a • M).submatrix i.2.1 i.2.2 =
          algebraMap (ZMod p) (RatFn σ p) a • M.submatrix i.2.1 i.2.2 := rfl
      rw [this, Matrix.det_smul]
      simp
    rw [h1, map_mul, hq2]
    have : algebraMap (PolyRing σ p) (RatFn σ p) (MvPolynomial.C (a ^ (i.1 : ℕ))) =
        algebraMap (ZMod p) (RatFn σ p) a ^ (i.1 : ℕ) := by
      rw [← map_pow]; rfl
    rw [this]; ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hq1 i

theorem totalDegree_le_of_bm {d : ℕ} {nn : Fin d → ℕ} {f : PolyRing (BlockVars nn) p}
    (hf : IsBlockMultilinear f) : f.totalDegree ≤ d := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro mono hm
  have := hf mono hm
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rw [Fintype.sum_sigma]
  refine le_of_eq ?_
  calc ∑ i : Fin d, ∑ j : Fin (nn i), mono ⟨i, j⟩ = ∑ _i : Fin d, 1 :=
        Finset.sum_congr rfl fun i _ => this i
    _ = d := by simp

theorem totalDegree_det_le {τ : Type} {k D : ℕ} (A : Matrix (Fin k) (Fin k) (PolyRing τ p))
    (hA : ∀ i j, (A i j).totalDegree ≤ D) : A.det.totalDegree ≤ D * k := by
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le (fun π _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h0 : (((Equiv.Perm.sign π : ℤˣ) : ℤ) : PolyRing τ p).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : ZMod p →+* PolyRing τ p)]
    exact MvPolynomial.totalDegree_C _
  rw [h0, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin k, (A (π i) i).totalDegree ≤ ∑ _i : Fin k, D :=
        Finset.sum_le_sum fun i _ => hA _ _
    _ = D * k := by simp [mul_comm]

theorem height_poly_le_proof {d : ℕ} {nn : Fin d → ℕ} {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p))
    (hM : ∀ i j, IsBlockMultilinear (M i j)) :
    height (ratMat M) ≤ d * ratRank M := by
  refine height_le_of_prop _ _ 1 one_ne_zero
    (fun i => (M.submatrix i.2.1 i.2.2).det) (fun i => ?_) (fun i => ?_)
  · rw [one_mul, minorsList, ratMat, Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
  · by_cases h0 : (M.submatrix i.2.1 i.2.2).det = 0
    · simp [h0]
    · refine (totalDegree_det_le _ (fun a b => totalDegree_le_of_bm (hM _ _))).trans ?_
      have hdet : ((ratMat M).submatrix i.2.1 i.2.2).det ≠ 0 := by
        rw [ratMat, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (map_ne_zero_iff _ alg_inj).2 h0
      have h1 := Matrix.rank_submatrix_le (ratMat M) i.2.1 i.2.2
      have h2 : (((ratMat M).submatrix i.2.1 i.2.2)).rank = (i.1 : ℕ) := by
        rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))]
        simp
      unfold ratRank at *
      have hk : (i.1 : ℕ) ≤ (ratMat M).rank := by omega
      exact Nat.mul_le_mul_left d hk


end Basic
section Laplace

open Finset

variable {R : Type*} [CommRing R] {k : ℕ}

theorem det_add_rows (X Y : Matrix (Fin k) (Fin k) R) :
    (X + Y).det = ∑ s : Finset (Fin k), (Matrix.of fun i j => if i ∈ s then X i j else Y i j).det := by
  have := (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).map_add_univ
    (fun i => X i) (fun i => Y i)
  have h1 : (X + Y).det = (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R)
      ((fun i => X i) + (fun i => Y i)) := rfl
  rw [h1, this]
  refine Finset.sum_congr rfl fun s _ => ?_
  show _ = (Matrix.of fun i j => if i ∈ s then X i j else Y i j).det
  congr 1
  ext i j
  by_cases h : i ∈ s <;> simp [Finset.piecewise, h]

theorem det_add_cols (X Y : Matrix (Fin k) (Fin k) R) :
    (X + Y).det = ∑ s : Finset (Fin k), (Matrix.of fun i j => if j ∈ s then X i j else Y i j).det := by
  rw [← Matrix.det_transpose, Matrix.transpose_add, det_add_rows]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_transpose]
  congr 1

/-- The block-mixed matrix. -/
def Fm (A B : Matrix (Fin k) (Fin k) R) (I T : Finset (Fin k)) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c => if r ∈ I ∧ c ∈ T then A r c else if r ∉ I ∧ c ∉ T then B r c else 0

theorem det_add_expand (A B : Matrix (Fin k) (Fin k) R) :
    (A + B).det = ∑ I : Finset (Fin k), ∑ T : Finset (Fin k), (Fm A B I T).det := by
  rw [det_add_rows]
  refine Finset.sum_congr rfl fun I _ => ?_
  have : (Matrix.of fun i j => if i ∈ I then A i j else B i j) =
      (Matrix.of fun i j => if i ∈ I then A i j else 0) +
      (Matrix.of fun i j => if i ∈ I then 0 else B i j) := by
    ext i j; by_cases h : i ∈ I <;> simp [h]
  rw [this, det_add_cols]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  ext i j
  by_cases h1 : i ∈ I <;> by_cases h2 : j ∈ T <;> simp [Fm, h1, h2]

theorem det_Fm_zero (A B : Matrix (Fin k) (Fin k) R) [IsDomain R] (I T : Finset (Fin k))
    (h : I.card ≠ T.card) : (Fm A B I T).det = 0 := by
  by_contra hne
  rw [Matrix.det_apply] at hne
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hprod : ∏ i, Fm A B I T (π i) i ≠ 0 := by
    intro h0; apply hπ; simp [h0]
  rw [Finset.prod_ne_zero_iff] at hprod
  apply h
  symm
  refine Finset.card_equiv π fun c => ?_
  have := hprod c (Finset.mem_univ _)
  simp only [Fm, Matrix.of_apply] at this
  by_cases h1 : π c ∈ I <;> by_cases h2 : c ∈ T <;> simp_all

theorem exists_equiv_split (I : Finset (Fin k)) :
    ∃ e : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin k, ∃ (ρ : Fin I.card ↪ Fin k) (ρ' : Fin Iᶜ.card ↪ Fin k),
      (∀ a, ρ a ∈ I) ∧ (∀ b, ρ' b ∉ I) ∧ ∀ x, e x = Sum.elim ρ ρ' x := by
  classical
  let ρ : Fin I.card ↪ Fin k := (I.orderEmbOfFin rfl).toEmbedding
  let ρ' : Fin Iᶜ.card ↪ Fin k := (Iᶜ.orderEmbOfFin rfl).toEmbedding
  have hρ : ∀ a, ρ a ∈ I := fun a => I.orderEmbOfFin_mem rfl a
  have hρ' : ∀ b, ρ' b ∉ I := fun b =>
    Finset.mem_compl.1 (Iᶜ.orderEmbOfFin_mem rfl b)
  have hinj : Function.Injective (Sum.elim ρ ρ') := by
    rintro (a | a) (b | b) h
    · simp only [Sum.elim_inl] at h; rw [ρ.injective h]
    · simp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd (h ▸ hρ a) (hρ' b)
    · simp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd (h ▸ hρ b) (hρ' a)
    · simp only [Sum.elim_inr] at h; rw [ρ'.injective h]
  have hcard : Fintype.card (Fin I.card ⊕ Fin Iᶜ.card) = Fintype.card (Fin k) := by
    simp [Finset.card_add_card_compl]
  have hbij : Function.Bijective (Sum.elim ρ ρ') :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  exact ⟨Equiv.ofBijective _ hbij, ρ, ρ', hρ, hρ', fun x => rfl⟩

theorem det_Fm_eq (A B : Matrix (Fin k) (Fin k) R) (I T : Finset (Fin k))
    (h : I.card = T.card) :
    ∃ (ρ γ : Fin I.card ↪ Fin k) (ρ' γ' : Fin Iᶜ.card ↪ Fin k) (ε : ℤˣ),
      (Fm A B I T).det = (ε : ℤ) * ((A.submatrix ρ γ).det * (B.submatrix ρ' γ').det) := by
  classical
  obtain ⟨eR, ρ, ρ', hρ, hρ', heR⟩ := exists_equiv_split I
  have hTc : Tᶜ.card = Iᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, h]
  let γ : Fin I.card ↪ Fin k := (T.orderEmbOfFin h.symm).toEmbedding
  let γ' : Fin Iᶜ.card ↪ Fin k := (Tᶜ.orderEmbOfFin hTc).toEmbedding
  have hγ : ∀ a, γ a ∈ T := fun a => T.orderEmbOfFin_mem h.symm a
  have hγ' : ∀ b, γ' b ∉ T := fun b =>
    Finset.mem_compl.1 (Tᶜ.orderEmbOfFin_mem hTc b)
  have hinj : Function.Injective (Sum.elim γ γ') := by
    rintro (a | a) (b | b) hh
    · simp only [Sum.elim_inl] at hh; rw [γ.injective hh]
    · simp only [Sum.elim_inl, Sum.elim_inr] at hh; exact absurd (hh ▸ hγ a) (hγ' b)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hh; exact absurd (hh ▸ hγ b) (hγ' a)
    · simp only [Sum.elim_inr] at hh; rw [γ'.injective hh]
  have hcard : Fintype.card (Fin I.card ⊕ Fin Iᶜ.card) = Fintype.card (Fin k) := by
    simp [Finset.card_add_card_compl]
  have hbij : Function.Bijective (Sum.elim γ γ') :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  let eC := Equiv.ofBijective _ hbij
  refine ⟨ρ, γ, ρ', γ', ?_⟩
  have hblocks : (Fm A B I T).submatrix eR eC =
      Matrix.fromBlocks (A.submatrix ρ γ) 0 0 (B.submatrix ρ' γ') := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · simp [Fm, heR, eC, hρ, hγ]
    · simp [Fm, heR, eC, hρ, hγ']
    · simp [Fm, heR, eC, hρ', hγ]
    · simp [Fm, heR, eC, hρ', hγ']
  have hperm : (Fm A B I T).submatrix eR eC =
      ((Fm A B I T).submatrix eR eR).submatrix id (eC.trans eR.symm) := by
    ext x y; simp
  have hd := congrArg Matrix.det (hblocks.symm.trans hperm)
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_permute', Matrix.det_submatrix_equiv_self] at hd
  have hs := Int.units_eq_one_or (Equiv.Perm.sign (eC.trans eR.symm))
  rcases hs with hs | hs
  · refine ⟨1, ?_⟩
    rw [hs] at hd
    simp at hd ⊢
    exact hd.symm
  · refine ⟨-1, ?_⟩
    rw [hs] at hd
    simp at hd ⊢
    rw [hd]; ring

theorem det_add_mem (S : AddSubgroup R) (A B : Matrix (Fin k) (Fin k) R)
    (h : ∀ j m : ℕ, j + m = k → ∀ (ρ γ : Fin j ↪ Fin k) (ρ' γ' : Fin m ↪ Fin k),
      (A.submatrix ρ γ).det * (B.submatrix ρ' γ').det ∈ S) [IsDomain R] :
    (A + B).det ∈ S := by
  rw [det_add_expand]
  refine S.sum_mem fun I _ => S.sum_mem fun T _ => ?_
  by_cases hc : I.card = T.card
  · obtain ⟨ρ, γ, ρ', γ', ε, hε⟩ := det_Fm_eq A B I T hc
    rw [hε]
    have := h I.card Iᶜ.card (by simpa using Finset.card_add_card_compl I) ρ γ ρ' γ'
    rcases Int.units_eq_one_or ε with h1 | h1 <;> simp [h1, this, S.neg_mem]
  · rw [det_Fm_zero A B I T hc]; exact S.zero_mem

end Laplace

section Add

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- The additive subgroup of `x` with `c * x` a polynomial of degree `≤ D`. -/
def Q (D : ℕ) (c : RatFn σ p) : AddSubgroup (RatFn σ p) where
  carrier := {x | ∃ q : PolyRing σ p, q.totalDegree ≤ D ∧ algebraMap (PolyRing σ p) (RatFn σ p) q = c * x}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨q, hq, hqx⟩ ⟨q', hq', hqy⟩
    exact ⟨q + q', (MvPolynomial.totalDegree_add _ _).trans (max_le hq hq'), by
      rw [map_add, hqx, hqy, mul_add]⟩
  neg_mem' := by
    rintro x ⟨q, hq, hqx⟩
    exact ⟨-q, by rwa [MvPolynomial.totalDegree_neg], by rw [map_neg, hqx, mul_neg]⟩

theorem height_add_le_proof {r c : ℕ} (M N : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (M + N) ≤ height M + height N := by
  obtain ⟨sM, hsM, hqM⟩ := exists_bound M
  obtain ⟨sN, hsN, hqN⟩ := exists_bound N
  have key : ∀ i : MinorIdx r c, minorsList (M + N) i ∈ Q (σ := σ) (p := p) (height M + height N) (sM * sN) := by
    intro i
    obtain ⟨k, ρ, γ⟩ := i
    have hk := k.2
    show ((M + N).submatrix ρ γ).det ∈ _
    rw [Matrix.submatrix_add]
    refine det_add_mem _ _ _ ?_
    intro j m hjm ρ0 γ0 ρ0' γ0'
    have hj : j < r + c + 1 := by omega
    have hm : m < r + c + 1 := by omega
    obtain ⟨qM, hqM1, hqM2⟩ := hqM ⟨⟨j, hj⟩, (ρ0.trans ρ, γ0.trans γ)⟩
    obtain ⟨qN, hqN1, hqN2⟩ := hqN ⟨⟨m, hm⟩, (ρ0'.trans ρ, γ0'.trans γ)⟩
    refine ⟨qM * qN, (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hqM1 hqN1), ?_⟩
    rw [map_mul, hqM2, hqN2]
    simp only [minorsList]
    rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    have e1 : (M.submatrix (⇑ρ ∘ ⇑ρ0) (⇑γ ∘ ⇑γ0)) =
        M.submatrix ⇑(ρ0.trans ρ) ⇑(γ0.trans γ) := rfl
    have e2 : (N.submatrix (⇑ρ ∘ ⇑ρ0') (⇑γ ∘ ⇑γ0')) =
        N.submatrix ⇑(ρ0'.trans ρ) ⇑(γ0'.trans γ) := rfl
    rw [e1, e2]
    ring
  choose u hu1 hu2 using key
  exact height_le_of_prop (M + N) _ (sM * sN) (mul_ne_zero hsM hsN) u (fun i => hu2 i) hu1

end Add



end RestrictedKAP.PIT.AppBSteps.Height
