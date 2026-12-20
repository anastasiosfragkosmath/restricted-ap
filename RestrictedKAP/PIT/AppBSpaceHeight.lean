module

public import RestrictedKAP.PIT.AppBFields
public import RestrictedKAP.PIT.AppBHeight

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.AppBSteps.SpaceHeight

open RestrictedKAP.PIT RestrictedKAP.PIT.AppBSteps RestrictedKAP.PIT.AppBSteps.Height

section LinAlg

variable {K : Type*} [Field K]

/-- The columns of a matrix, as vectors. -/
def cols {n s : ℕ} (A : Matrix (Fin n) (Fin s) K) : Fin s → (Fin n → K) := fun j i => A i j

/-- `A` is a basis matrix of `X`: independent columns spanning `X`. -/
def IsBasis {n s : ℕ} (A : Matrix (Fin n) (Fin s) K) (X : Submodule K (Fin n → K)) : Prop :=
  LinearIndependent K (cols A) ∧ Submodule.span K (Set.range (cols A)) = X

theorem mulVec_eq_sum_cols {n s : ℕ} (A : Matrix (Fin n) (Fin s) K) (g : Fin s → K) :
    A.mulVec g = ∑ j, g j • cols A j := by
  ext i; simp [Matrix.mulVec, dotProduct, cols, Finset.sum_apply, mul_comm]

theorem li_iff_mulVec {n s : ℕ} (A : Matrix (Fin n) (Fin s) K) :
    LinearIndependent K (cols A) ↔ ∀ g, A.mulVec g = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    funext i
    exact h g (by rw [← mulVec_eq_sum_cols]; exact hg) i
  · intro h g hg
    have := h g (by rw [mulVec_eq_sum_cols]; exact hg)
    intro i; exact congrFun this i

theorem exists_pivot_rows {n s : ℕ} (A : Matrix (Fin n) (Fin s) K)
    (hA : LinearIndependent K (cols A)) :
    ∃ ρ : Fin s ↪ Fin n, (A.submatrix ρ id).det ≠ 0 := by
  classical
  have hr : A.rank = s := by
    rw [← Matrix.finrank_span_range_col]
    show Module.finrank K (Submodule.span K (Set.range (cols A))) = s
    rw [finrank_span_eq_card hA]; simp
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  have h : Module.finrank K (Submodule.span K (Set.range A.row)) = s := by
    rw [Matrix.finrank_span_range_row, hr]
  let f' : Fin s → (Fin s → K) := fun i => f (Fin.cast h.symm i)
  have hli' : LinearIndependent K f' := hli.comp _ (Fin.cast_injective _)
  have hf' : ∀ i, ∃ r, A.row r = f' i := fun i => hf _
  choose ρ hρ using hf'
  have hinj : Function.Injective ρ := by
    intro i j hij
    apply hli'.injective
    rw [← hρ i, ← hρ j, hij]
  refine ⟨⟨ρ, hinj⟩, ?_⟩
  have hu : IsUnit (A.submatrix ρ id) := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    convert hli' using 1
    funext i
    funext j
    have := congrFun (hρ i) j
    simpa [Matrix.row] using this
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |> isUnit_iff_ne_zero.1

theorem exists_coeff {n s s' : ℕ} (A : Matrix (Fin n) (Fin s) K) (A' : Matrix (Fin n) (Fin s') K)
    (h : ∀ j, cols A' j ∈ Submodule.span K (Set.range (cols A))) :
    ∃ T : Matrix (Fin s) (Fin s') K, A' = A * T := by
  have : ∀ j, ∃ c : Fin s → K, ∑ k, c k • cols A k = cols A' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (h j)
  choose c hc using this
  refine ⟨Matrix.of fun k j => c j k, ?_⟩
  ext i j
  have := congrFun (hc j) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem basis_card {n s s' : ℕ} {A : Matrix (Fin n) (Fin s) K} {A' : Matrix (Fin n) (Fin s') K}
    {X : Submodule K (Fin n → K)} (hA : IsBasis A X) (hA' : IsBasis A' X) : s = s' := by
  have h1 := finrank_span_eq_card hA.1
  have h2 := finrank_span_eq_card hA'.1
  rw [hA.2] at h1
  rw [hA'.2] at h2
  simp at h1 h2
  omega

theorem basis_prop {n s : ℕ} {A A' : Matrix (Fin n) (Fin s) K} {X : Submodule K (Fin n → K)}
    (hA : IsBasis A X) (hA' : IsBasis A' X) :
    ∃ t : K, t ≠ 0 ∧ ∀ ρ : Fin s ↪ Fin n, (A'.submatrix ρ id).det = t * (A.submatrix ρ id).det := by
  obtain ⟨T, hT⟩ := exists_coeff A A' (fun j => by
    rw [hA.2]
    have : cols A' j ∈ Submodule.span K (Set.range (cols A')) := Submodule.subset_span ⟨j, rfl⟩
    rwa [hA'.2] at this)
  refine ⟨T.det, ?_, fun ρ => ?_⟩
  · intro h0
    rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
    obtain ⟨v, hv, hv0⟩ := h0
    apply hv
    refine (li_iff_mulVec A').1 hA'.1 v ?_
    rw [hT, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  · have : A'.submatrix ρ id = A.submatrix ρ id * T := by
      rw [hT]
      rw [Matrix.submatrix_mul A T ρ id id Function.bijective_id, Matrix.submatrix_id_id]
    rw [this, Matrix.det_mul, mul_comm]

end LinAlg

section PolyVec

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem prim_vec {ι : Type} [Fintype ι] {w u : ι → PolyRing σ p}
    (hw : ∀ q : PolyRing σ p, (∀ i, q ∣ w i) → IsUnit q) {q : RatFn σ p} (hq : q ≠ 0)
    (h : ∀ i, algebraMap (PolyRing σ p) (RatFn σ p) (w i) =
      q * algebraMap (PolyRing σ p) (RatFn σ p) (u i))
    {i0 : ι} (hu0 : u i0 ≠ 0) (i : ι) : (w i).totalDegree ≤ (u i).totalDegree := by
  classical
  let _inst : GCDMonoid (PolyRing σ p) := UniqueFactorizationMonoid.toGCDMonoid _
  have hw0 : w i0 ≠ 0 := by
    intro h0
    have h1 : q * algebraMap (PolyRing σ p) (RatFn σ p) (u i0) = 0 := by
      rw [← h i0, h0, map_zero]
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact hq h'
    · exact hu0 (alg_inj (by rw [map_zero]; exact h'))
  have key : ∀ j, w i0 * u j = u i0 * w j := by
    intro j
    apply alg_inj
    simp only [map_mul, h]
    ring
  obtain ⟨a, b, ha, hb, hunit⟩ := extract_gcd (w i0) (u i0)
  have hg : gcd (w i0) (u i0) ≠ 0 := by
    intro h; rw [gcd_eq_zero_iff] at h; exact hw0 h.1
  generalize gcd (w i0) (u i0) = g at ha hb hg hunit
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
    apply hw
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

theorem exists_prim_vec {ι : Type} [Fintype ι] (v : ι → RatFn σ p) {i0 : ι} (hv0 : v i0 ≠ 0) :
    ∃ (w : ι → PolyRing σ p) (t : RatFn σ p), t ≠ 0 ∧
      (∀ i, algebraMap (PolyRing σ p) (RatFn σ p) (w i) = t * v i) ∧
      ∀ q : PolyRing σ p, (∀ i, q ∣ w i) → IsUnit q := by
  classical
  let _inst : NormalizedGCDMonoid (PolyRing σ p) :=
    @UniqueFactorizationMonoid.toNormalizedGCDMonoid (PolyRing σ p) _ _
      (UniqueFactorizationMonoid.strongNormalizationMonoid).toNormalizationMonoid
  have hd : ∀ i : ι, ∃ a b : PolyRing σ p, b ≠ 0 ∧
      algebraMap (PolyRing σ p) (RatFn σ p) a / algebraMap (PolyRing σ p) (RatFn σ p) b
        = v i := by
    intro i
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := PolyRing σ p) (v i)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, h⟩
  choose a b hb hab using hd
  set B : PolyRing σ p := ∏ i, b i with hB
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have hu : ∀ i, ∃ u : PolyRing σ p, algebraMap (PolyRing σ p) (RatFn σ p) u =
      algebraMap (PolyRing σ p) (RatFn σ p) B * v i := by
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
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd (s := Finset.univ) u hne
  have hu0 : u i0 ≠ 0 := by
    intro h
    have := hu i0
    rw [h, map_zero] at this
    rcases mul_eq_zero.1 this.symm with h' | h'
    · exact hB0 (alg_inj (by rw [map_zero]; exact h'))
    · exact hv0 h'
  have hG : (Finset.univ : Finset ι).gcd u ≠ 0 := by
    intro h
    rw [Finset.gcd_eq_zero_iff] at h
    exact hu0 (h _ (Finset.mem_univ _))
  refine ⟨g, algebraMap (PolyRing σ p) (RatFn σ p) B /
      algebraMap (PolyRing σ p) (RatFn σ p) ((Finset.univ : Finset ι).gcd u), ?_, ?_, ?_⟩
  · exact div_ne_zero ((map_ne_zero_iff _ alg_inj).2 hB0) ((map_ne_zero_iff _ alg_inj).2 hG)
  · intro i
    have h1 := hg i (Finset.mem_univ _)
    have h2 := hu i
    rw [h1, map_mul] at h2
    have hG' : algebraMap (PolyRing σ p) (RatFn σ p) ((Finset.univ : Finset ι).gcd u) ≠ 0 :=
      (map_ne_zero_iff _ alg_inj).2 hG
    field_simp
    rw [mul_comm]
    exact h2
  · intro q hq
    have : q ∣ (Finset.univ : Finset ι).gcd g := Finset.dvd_gcd fun i _ => hq i
    rw [hg1] at this
    exact isUnit_of_dvd_one this

end PolyVec

section HeightSpace

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- The set whose supremum defines `spaceHeight`. -/
def AdmSet {n : ℕ} (B : Submodule (RatFn σ p) (Fin n → RatFn σ p)) : Set ℕ :=
  {h : ℕ | ∃ (s : ℕ) (A : Matrix (Fin n) (Fin s) (RatFn σ p))
      (w : (Fin s ↪ Fin n) → PolyRing σ p),
    LinearIndependent (RatFn σ p) (fun j => fun i => A i j) ∧
    Submodule.span (RatFn σ p) (Set.range fun j => fun i => A i j) = B ∧
    (∃ c : RatFn σ p, c ≠ 0 ∧ ∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (w ρ) =
      c * (A.submatrix ρ id).det) ∧
    (∀ q : PolyRing σ p, (∀ ρ, q ∣ w ρ) → IsUnit q) ∧
    h = Finset.univ.sup (fun ρ => (w ρ).totalDegree)}

theorem spaceHeight_eq_sSup {n : ℕ} (B : Submodule (RatFn σ p) (Fin n → RatFn σ p)) :
    spaceHeight B = sSup (AdmSet B) := rfl

theorem adm_le {n s : ℕ} {A : Matrix (Fin n) (Fin s) (RatFn σ p)}
    {X : Submodule (RatFn σ p) (Fin n → RatFn σ p)} (hA : IsBasis A X)
    {c : RatFn σ p} (hc : c ≠ 0) (u : (Fin s ↪ Fin n) → PolyRing σ p)
    (hu : ∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (u ρ) = c * (A.submatrix ρ id).det)
    (D : ℕ) (hD : ∀ ρ, (u ρ).totalDegree ≤ D) : ∀ h ∈ AdmSet X, h ≤ D := by
  rintro h ⟨s', A', w, hli, hspan, ⟨c', hc', hw⟩, hprim, rfl⟩
  have hA' : IsBasis A' X := ⟨hli, hspan⟩
  have hss := basis_card hA hA'
  subst hss
  obtain ⟨t, ht, hdet⟩ := basis_prop hA hA'
  obtain ⟨ρ0, hρ0⟩ := exists_pivot_rows A hA.1
  have hu0 : u ρ0 ≠ 0 := by
    intro h0
    have := hu ρ0
    rw [h0, map_zero] at this
    exact mul_ne_zero hc hρ0 this.symm
  refine Finset.sup_le fun ρ _ => ?_
  refine le_trans (prim_vec (q := c' * t / c) hprim (div_ne_zero (mul_ne_zero hc' ht) hc)
    (fun ρ => ?_) hu0 ρ) (hD ρ)
  rw [hw ρ, hdet ρ, hu ρ]
  field_simp

theorem height_le_of_basis {n s : ℕ} {A : Matrix (Fin n) (Fin s) (RatFn σ p)}
    {X : Submodule (RatFn σ p) (Fin n → RatFn σ p)} (hA : IsBasis A X)
    {c : RatFn σ p} (hc : c ≠ 0) (u : (Fin s ↪ Fin n) → PolyRing σ p)
    (hu : ∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (u ρ) = c * (A.submatrix ρ id).det)
    (D : ℕ) (hD : ∀ ρ, (u ρ).totalDegree ≤ D) : spaceHeight X ≤ D :=
  csSup_le' (adm_le hA hc u hu D hD)

theorem exists_basis_data {n : ℕ} (X : Submodule (RatFn σ p) (Fin n → RatFn σ p)) :
    ∃ (s : ℕ) (A : Matrix (Fin n) (Fin s) (RatFn σ p)) (c : RatFn σ p)
      (u : (Fin s ↪ Fin n) → PolyRing σ p), IsBasis A X ∧ c ≠ 0 ∧
      (∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (u ρ) = c * (A.submatrix ρ id).det) ∧
      ∀ ρ, (u ρ).totalDegree ≤ spaceHeight X := by
  classical
  obtain ⟨f, -, hsp, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (RatFn σ p)
    (X : Set (Fin n → RatFn σ p))
  let A := Matrix.of fun i k => f k i
  have hcols : cols A = f := rfl
  have hA : IsBasis A X := by
    refine ⟨by rw [hcols]; exact hli, ?_⟩
    rw [hcols, hsp, Submodule.span_eq]
  obtain ⟨ρ0, hρ0⟩ := exists_pivot_rows A hA.1
  obtain ⟨w, t, ht, hwt, hprim⟩ := exists_prim_vec (fun ρ : _ ↪ Fin n => (A.submatrix ρ id).det) hρ0
  have hmem : Finset.univ.sup (fun ρ => (w ρ).totalDegree) ∈ AdmSet X :=
    ⟨_, A, w, hA.1, hA.2, ⟨t, ht, hwt⟩, hprim, rfl⟩
  have hbdd : BddAbove (AdmSet X) :=
    ⟨_, adm_le hA ht w hwt _ (fun ρ => Finset.le_sup (f := fun ρ => (w ρ).totalDegree)
      (Finset.mem_univ ρ))⟩
  have hsm := Nat.sSup_mem ⟨_, hmem⟩ hbdd
  obtain ⟨s', A', w', hli', hsp', ⟨c', hc', hw'⟩, hprim', hh⟩ := hsm
  refine ⟨s', A', c', w', ⟨hli', hsp'⟩, hc', hw', fun ρ => ?_⟩
  rw [spaceHeight_eq_sSup, hh]
  exact Finset.le_sup (f := fun ρ => (w' ρ).totalDegree) (Finset.mem_univ ρ)

theorem exists_poly_vec {n s : ℕ} {B : Matrix (Fin n) (Fin s) (RatFn σ p)}
    {X : Submodule (RatFn σ p) (Fin n → RatFn σ p)} (hB : IsBasis B X) :
    ∃ (c : RatFn σ p) (u : (Fin s ↪ Fin n) → PolyRing σ p), c ≠ 0 ∧
      (∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (u ρ) = c * (B.submatrix ρ id).det) ∧
      ∀ ρ, (u ρ).totalDegree ≤ spaceHeight X := by
  obtain ⟨s0, A, c, u, hA, hc, hu, hdeg⟩ := exists_basis_data X
  have hss := basis_card hA hB
  subst hss
  obtain ⟨t, ht, hdet⟩ := basis_prop hA hB
  refine ⟨c / t, u, div_ne_zero hc ht, fun ρ => ?_, hdeg⟩
  rw [hu ρ, hdet ρ]
  field_simp

end HeightSpace

section PolyCol

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem polyColHeight_proof (d : ℕ) (nn : Fin d → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fields.PolyColHeight d nn p n := by
  intro M hM
  classical
  set Mq := ratMat M with hMq
  obtain ⟨f, hf, hsp, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (RatFn (BlockVars nn) p)
    (Set.range Mq.col)
  have hrk : Mq.rank = Module.finrank (RatFn (BlockVars nn) p)
      (Submodule.span (RatFn (BlockVars nn) p) (Set.range Mq.col)) :=
    (Matrix.finrank_span_range_col _).symm
  choose j hj using hf
  let Mp := M.submatrix id j
  let A : Matrix (Fin n) _ (RatFn (BlockVars nn) p) := ratMat Mp
  have hcols : cols A = f := by
    funext k i
    have := congrFun (hj k) i
    exact this
  have hX : LinearMap.range Mq.mulVecLin = Submodule.span (RatFn (BlockVars nn) p)
      (Set.range Mq.col) := Matrix.range_mulVecLin _
  have hA : IsBasis A (LinearMap.range Mq.mulVecLin) := by
    refine ⟨by rw [hcols]; exact hli, ?_⟩
    rw [hcols, hsp, hX]
  rw [hrk]
  refine height_le_of_basis hA (c := 1) one_ne_zero
    (fun ρ => (Mp.submatrix ρ id).det) (fun ρ => ?_) _ (fun ρ => ?_)
  · rw [one_mul]
    simp only [A, ratMat]
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  · exact totalDegree_det_le _ (fun a b => totalDegree_le_of_bm (hM _ _))

end PolyCol

section Adapted

variable {K : Type*} [Field K]

theorem col_mem {n s : ℕ} {A : Matrix (Fin n) (Fin s) K} {X : Submodule K (Fin n → K)}
    (hA : IsBasis A X) (j : Fin s) : cols A j ∈ X := by
  rw [← hA.2]; exact Submodule.subset_span ⟨j, rfl⟩

theorem mulVec_mem {n s : ℕ} {A : Matrix (Fin n) (Fin s) K} {X : Submodule K (Fin n → K)}
    (hA : IsBasis A X) (g : Fin s → K) : A.mulVec g ∈ X := by
  rw [mulVec_eq_sum_cols]
  exact Submodule.sum_mem _ fun j _ => X.smul_mem _ (col_mem hA j)

theorem exists_mulVec_of_mem {n s : ℕ} {A : Matrix (Fin n) (Fin s) K} {X : Submodule K (Fin n → K)}
    (hA : IsBasis A X) {x : Fin n → K} (hx : x ∈ X) : ∃ g, A.mulVec g = x := by
  rw [← hA.2] at hx
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  exact ⟨g, by rw [mulVec_eq_sum_cols]; exact hg⟩

theorem exists_basis {n : ℕ} (X : Submodule K (Fin n → K)) :
    ∃ (s : ℕ) (A : Matrix (Fin n) (Fin s) K), IsBasis A X := by
  obtain ⟨f, -, hsp, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (X : Set (Fin n → K))
  exact ⟨_, Matrix.of fun i k => f k i, hli, by
    show Submodule.span K (Set.range f) = X
    rw [hsp, Submodule.span_eq]⟩

/-- Concatenation of two column blocks. -/
def catM {R : Type*} {n a s : ℕ} (A : Matrix (Fin n) (Fin a) R) (B : Matrix (Fin n) (Fin s) R) :
    Matrix (Fin n) (Fin (a + s)) R :=
  Matrix.of fun i j => Sum.elim (A i) (B i) (finSumFinEquiv.symm j)

theorem cols_cat_inl {n a s : ℕ} (A : Matrix (Fin n) (Fin a) K) (B : Matrix (Fin n) (Fin s) K)
    (k : Fin a) : cols (catM A B) (finSumFinEquiv (Sum.inl k)) = cols A k := by
  funext i; simp [cols, catM]

theorem cols_cat_inr {n a s : ℕ} (A : Matrix (Fin n) (Fin a) K) (B : Matrix (Fin n) (Fin s) K)
    (k : Fin s) : cols (catM A B) (finSumFinEquiv (Sum.inr k)) = cols B k := by
  funext i; simp [cols, catM]

theorem span_cat {n a s : ℕ} (A : Matrix (Fin n) (Fin a) K) (B : Matrix (Fin n) (Fin s) K) :
    Submodule.span K (Set.range (cols (catM A B))) =
      Submodule.span K (Set.range (cols A)) ⊔ Submodule.span K (Set.range (cols B)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
    rcases x with k | k
    · rw [cols_cat_inl]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)
    · rw [cols_cat_inr]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)
  · refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      rw [← cols_cat_inl A B k]; exact Submodule.subset_span ⟨_, rfl⟩
    · rintro _ ⟨k, rfl⟩
      rw [← cols_cat_inr A B k]; exact Submodule.subset_span ⟨_, rfl⟩

theorem cat_mulVec {n a s : ℕ} (A : Matrix (Fin n) (Fin a) K) (B : Matrix (Fin n) (Fin s) K)
    (g : Fin (a + s) → K) :
    (catM A B).mulVec g = A.mulVec (fun k => g (finSumFinEquiv (Sum.inl k))) +
      B.mulVec (fun k => g (finSumFinEquiv (Sum.inr k))) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [catM]

theorem eq_of_cat_mulVec_eq_zero {n a s : ℕ} {A : Matrix (Fin n) (Fin a) K}
    {B : Matrix (Fin n) (Fin s) K} (hA : ∀ g, A.mulVec g = 0 → g = 0)
    (hB : ∀ g, B.mulVec g = 0 → g = 0) (g : Fin (a + s) → K)
    (hg : A.mulVec (fun k => g (finSumFinEquiv (Sum.inl k))) +
      B.mulVec (fun k => g (finSumFinEquiv (Sum.inr k))) = 0)
    (h2 : A.mulVec (fun k => g (finSumFinEquiv (Sum.inl k))) = 0) : g = 0 := by
  rw [h2, zero_add] at hg
  have h1 := hA _ h2
  have h3 := hB _ hg
  funext j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with k | k
  · exact congrFun h1 k
  · exact congrFun h3 k

end Adapted

section Adapted2

variable {K : Type*} [Field K]

theorem mulVec_mem_span {n s : ℕ} (A : Matrix (Fin n) (Fin s) K) (g : Fin s → K) :
    A.mulVec g ∈ Submodule.span K (Set.range (cols A)) := by
  rw [mulVec_eq_sum_cols]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem exists_adapted {n : ℕ} (X Y : Submodule K (Fin n → K)) :
    ∃ (s c : ℕ) (A1 : Matrix (Fin n) (Fin s) K) (A2 : Matrix (Fin n) (Fin c) K) (τ : Fin c ↪ Fin n),
      IsBasis (catM A1 A2) Y ∧ (∀ t j, A1 (τ t) j = 0) ∧ A2.submatrix τ id = 1 ∧
      ∀ {a : ℕ} (AX : Matrix (Fin n) (Fin a) K), IsBasis AX X → IsBasis (catM AX A1) (X ⊔ Y) := by
  classical
  obtain ⟨c, Zb, hZb⟩ := exists_basis (X ⊓ Y)
  obtain ⟨τ, hτ⟩ := exists_pivot_rows Zb hZb.1
  set D0 := Zb.submatrix τ id with hD0
  have hunit : IsUnit D0.det := isUnit_iff_ne_zero.2 hτ
  let A2 : Matrix (Fin n) (Fin c) K := Zb * D0⁻¹
  have hA2τ : A2.submatrix τ id = 1 := by
    show (Zb * D0⁻¹).submatrix τ id = 1
    rw [Matrix.submatrix_mul Zb D0⁻¹ τ id id Function.bijective_id, Matrix.submatrix_id_id]
    exact Matrix.mul_nonsing_inv _ hunit
  have hA2mem : ∀ v, A2.mulVec v ∈ X ⊓ Y := fun v => by
    show (Zb * D0⁻¹).mulVec v ∈ _
    rw [← Matrix.mulVec_mulVec]; exact mulVec_mem hZb _
  have hZ0 : ∀ z ∈ X ⊓ Y, (∀ t, z (τ t) = 0) → z = 0 := by
    intro z hz hz0
    obtain ⟨g, rfl⟩ := exists_mulVec_of_mem hZb hz
    have : D0.mulVec g = 0 := by
      funext t; exact hz0 t
    rw [Matrix.eq_zero_of_mulVec_eq_zero hτ this, Matrix.mulVec_zero]
  have hA2v : ∀ v t, (A2.mulVec v) (τ t) = v t := by
    intro v t
    have h1 : (A2.submatrix τ id).mulVec v = v := by rw [hA2τ, Matrix.one_mulVec]
    exact congrFun h1 t
  let Y' : Submodule K (Fin n → K) :=
    Y ⊓ ⨅ t, LinearMap.ker (LinearMap.proj (τ t) : (Fin n → K) →ₗ[K] K)
  have hY' : ∀ y, y ∈ Y' ↔ y ∈ Y ∧ ∀ t, y (τ t) = 0 := by
    intro y; simp [Y', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  obtain ⟨s, A1, hA1⟩ := exists_basis Y'
  have hA1τ : ∀ t j, A1 (τ t) j = 0 := fun t j => ((hY' _).1 (col_mem hA1 j)).2 t
  have hA1v : ∀ g t, (A1.mulVec g) (τ t) = 0 := by
    intro g t; simp [Matrix.mulVec, dotProduct, hA1τ]
  have hkey : ∀ y ∈ Y, ∃ y' ∈ Y', ∃ v, y = y' + A2.mulVec v := by
    intro y hy
    refine ⟨y - A2.mulVec (fun t => y (τ t)), ?_, fun t => y (τ t), by abel⟩
    rw [hY']
    refine ⟨Y.sub_mem hy (hA2mem _).2, fun t => ?_⟩
    rw [Pi.sub_apply, hA2v, sub_self]
  have hBY : IsBasis (catM A1 A2) Y := by
    refine ⟨?_, ?_⟩
    · rw [li_iff_mulVec]
      intro g hg
      rw [cat_mulVec] at hg
      have hR : (fun k => g (finSumFinEquiv (Sum.inr k))) = 0 := by
        funext t
        have h1 := congrFun hg (τ t)
        rw [Pi.add_apply, hA1v, hA2v, zero_add] at h1
        exact h1
      rw [hR, Matrix.mulVec_zero, add_zero] at hg
      have hL := (li_iff_mulVec A1).1 hA1.1 _ hg
      funext j
      obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
      rcases x with k | k
      · exact congrFun hL k
      · exact congrFun hR k
    · rw [span_cat, hA1.2]
      apply le_antisymm
      · refine sup_le inf_le_left (Submodule.span_le.2 ?_)
        rintro _ ⟨l, rfl⟩
        have : cols A2 l = A2.mulVec (Pi.single l 1) := by
          funext i; simp [cols, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [this]
        exact (hA2mem _).2
      · intro y hy
        obtain ⟨y', hy', v, rfl⟩ := hkey y hy
        exact Submodule.add_mem _ (Submodule.mem_sup_left hy')
          (Submodule.mem_sup_right (mulVec_mem_span A2 v))
  refine ⟨s, c, A1, A2, τ, hBY, hA1τ, hA2τ, ?_⟩
  intro a AX hAX
  refine ⟨?_, ?_⟩
  · rw [li_iff_mulVec]
    intro g hg
    rw [cat_mulVec] at hg
    have hzX : AX.mulVec (fun k => g (finSumFinEquiv (Sum.inl k))) ∈ X := mulVec_mem hAX _
    have hzY' : A1.mulVec (fun k => g (finSumFinEquiv (Sum.inr k))) ∈ Y' := mulVec_mem hA1 _
    have hneg := eq_neg_of_add_eq_zero_left hg
    have hzY : AX.mulVec (fun k => g (finSumFinEquiv (Sum.inl k))) ∈ Y := by
      rw [hneg]; exact Y.neg_mem ((hY' _).1 hzY').1
    have hz0 := hZ0 _ ⟨hzX, hzY⟩ (fun t => by rw [hneg, Pi.neg_apply, hA1v, neg_zero])
    have hL := (li_iff_mulVec AX).1 hAX.1 _ hz0
    rw [hz0, zero_add] at hg
    have hR := (li_iff_mulVec A1).1 hA1.1 _ hg
    funext j
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
    rcases x with k | k
    · exact congrFun hL k
    · exact congrFun hR k
  · rw [span_cat, hAX.2, hA1.2]
    apply le_antisymm
    · exact sup_le_sup_left inf_le_left X
    · refine sup_le le_sup_left ?_
      intro y hy
      obtain ⟨y', hy', v, rfl⟩ := hkey y hy
      exact Submodule.add_mem _ (Submodule.mem_sup_right hy')
        (Submodule.mem_sup_left (hA2mem v).1)

end Adapted2

section Block

variable {K : Type*} [Field K]

theorem det_cat_block {n s c : ℕ} (A1 : Matrix (Fin n) (Fin s) K) (A2 : Matrix (Fin n) (Fin c) K)
    (τ : Fin c ↪ Fin n) (h1 : ∀ t j, A1 (τ t) j = 0) (h2 : A2.submatrix τ id = 1)
    (ρ' : Fin s ↪ Fin n) (hd : ∀ i t, ρ' i ≠ τ t) :
    ∃ ρ'' : Fin (s + c) ↪ Fin n,
      ((catM A1 A2).submatrix ρ'' id).det = (A1.submatrix ρ' id).det := by
  classical
  have hinj : Function.Injective (Sum.elim ρ' τ) :=
    Function.Injective.sumElim ρ'.injective τ.injective hd
  refine ⟨finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim ρ' τ, hinj⟩, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin s ⊕ Fin c ≃ Fin (s + c))]
  have : ((catM A1 A2).submatrix (finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim ρ' τ, hinj⟩) id).submatrix
      (finSumFinEquiv : Fin s ⊕ Fin c ≃ Fin (s + c)) (finSumFinEquiv : Fin s ⊕ Fin c ≃ Fin (s + c))
      = Matrix.fromBlocks (A1.submatrix ρ' id) (A2.submatrix ρ' id) 0 1 := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · simp [catM]
    · simp [catM]
    · simp [catM, h1]
    · have := congrFun (congrFun h2 x) y
      simp only [Matrix.submatrix_apply, id, Matrix.one_apply] at this
      rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      simp only [Matrix.submatrix_apply, id, catM, Matrix.of_apply]
      simpa using this
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

end Block

section Laplace

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem cat_det_mem {n a s : ℕ} (A : Matrix (Fin n) (Fin a) (RatFn σ p))
    (B : Matrix (Fin n) (Fin s) (RatFn σ p)) (cx cy : RatFn σ p) (D1 D2 : ℕ)
    (uX : (Fin a ↪ Fin n) → PolyRing σ p) (uY : (Fin s ↪ Fin n) → PolyRing σ p)
    (hX : ∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (uX ρ) = cx * (A.submatrix ρ id).det)
    (hY : ∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (uY ρ) = cy * (B.submatrix ρ id).det)
    (hdX : ∀ ρ, (uX ρ).totalDegree ≤ D1) (hdY : ∀ ρ, (uY ρ).totalDegree ≤ D2)
    (ρ : Fin (a + s) ↪ Fin n) :
    ((catM A B).submatrix ρ id).det ∈ Q (σ := σ) (p := p) (D1 + D2) (cx * cy) := by
  classical
  set e : Fin (a + s) ≃ Fin a ⊕ Fin s := finSumFinEquiv.symm with he
  let Px : Matrix (Fin (a + s)) (Fin (a + s)) (RatFn σ p) :=
    Matrix.of fun r j => Sum.elim (A (ρ r)) (fun _ => 0) (e j)
  let Py : Matrix (Fin (a + s)) (Fin (a + s)) (RatFn σ p) :=
    Matrix.of fun r j => Sum.elim (fun _ => 0) (B (ρ r)) (e j)
  have hsum : (catM A B).submatrix ρ id = Px + Py := by
    ext r j
    simp only [Matrix.submatrix_apply, id, catM, Matrix.of_apply, Matrix.add_apply, Px, Py]
    rcases e j with x | x <;> simp
  rw [hsum]
  refine det_add_mem _ _ _ ?_
  intro j m hjm ρ0 γ0 ρ0' γ0'
  by_cases c1 : ∃ i b, e (γ0 i) = Sum.inr b
  · obtain ⟨i, b, hb⟩ := c1
    have : (Px.submatrix ρ0 γ0).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero i
      intro r
      simp [Px, hb]
    rw [this, zero_mul]; exact (Q _ _).zero_mem
  by_cases c2 : ∃ i b, e (γ0' i) = Sum.inl b
  · obtain ⟨i, b, hb⟩ := c2
    have : (Py.submatrix ρ0' γ0').det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero i
      intro r
      simp [Py, hb]
    rw [this, mul_zero]; exact (Q _ _).zero_mem
  push Not at c1 c2
  have h1 : ∀ i, ∃ b, e (γ0 i) = Sum.inl b := fun i => by
    rcases h : e (γ0 i) with b | b
    · exact ⟨b, rfl⟩
    · exact absurd h (c1 i b)
  have h2 : ∀ i, ∃ b, e (γ0' i) = Sum.inr b := fun i => by
    rcases h : e (γ0' i) with b | b
    · exact absurd h (c2 i b)
    · exact ⟨b, rfl⟩
  choose γL hγL using h1
  choose γR hγR using h2
  have injL : Function.Injective γL := fun i i' h => by
    apply γ0.injective; apply e.injective; rw [hγL, hγL, h]
  have injR : Function.Injective γR := fun i i' h => by
    apply γ0'.injective; apply e.injective; rw [hγR, hγR, h]
  have hj := Fintype.card_le_of_injective γL injL
  have hm := Fintype.card_le_of_injective γR injR
  simp only [Fintype.card_fin] at hj hm
  obtain rfl : a = j := by omega
  obtain rfl : s = m := by omega
  have bijL : Function.Bijective γL := Finite.injective_iff_bijective.1 injL
  have bijR : Function.Bijective γR := Finite.injective_iff_bijective.1 injR
  let σL := Equiv.ofBijective γL bijL
  let σR := Equiv.ofBijective γR bijR
  have eX : Px.submatrix ρ0 γ0 = (A.submatrix (ρ0.trans ρ) id).submatrix id σL := by
    ext r c
    simp [Px, hγL c, σL]
  have eY : Py.submatrix ρ0' γ0' = (B.submatrix (ρ0'.trans ρ) id).submatrix id σR := by
    ext r c
    simp [Py, hγR c, σR]
  rw [eX, eY, Matrix.det_permute', Matrix.det_permute']
  have hmem : (A.submatrix (ρ0.trans ρ) id).det * (B.submatrix (ρ0'.trans ρ) id).det ∈
      Q (σ := σ) (p := p) (D1 + D2) (cx * cy) := by
    refine ⟨uX (ρ0.trans ρ) * uY (ρ0'.trans ρ),
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdX _) (hdY _)), ?_⟩
    rw [map_mul, hX, hY]; ring
  rcases Int.units_eq_one_or (Equiv.Perm.sign σL) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σR) with h2 | h2 <;> rw [h1, h2]
  · simpa using hmem
  · simpa using (Q (σ := σ) (p := p) (D1 + D2) (cx * cy)).neg_mem hmem
  · simpa using (Q (σ := σ) (p := p) (D1 + D2) (cx * cy)).neg_mem hmem
  · simpa using hmem

end Laplace

section Final

theorem heightSubadd_proof (σ : Type) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fields.HeightSubadd σ p n := by
  classical
  intro X Y
  obtain ⟨s, c, A1, A2, τ, hBY, hA1τ, hA2τ, hcat⟩ := exists_adapted X Y
  obtain ⟨a, AX, cx, uX, hAX, hcx, hux, hdX⟩ := exists_basis_data X
  obtain ⟨cy, uY, hcy, huy, hdY⟩ := exists_poly_vec hBY
  let u1 : (Fin s ↪ Fin n) → PolyRing σ p := fun ρ' =>
    if h : ∀ i t, ρ' i ≠ τ t then
      uY (Classical.choose (det_cat_block A1 A2 τ hA1τ hA2τ ρ' h)) else 0
  have hu1 : ∀ ρ', algebraMap (PolyRing σ p) (RatFn σ p) (u1 ρ') =
      cy * (A1.submatrix ρ' id).det := by
    intro ρ'
    by_cases h : ∀ i t, ρ' i ≠ τ t
    · simp only [u1, dite_eq_left_iff, dif_pos h]
      rw [huy, Classical.choose_spec (det_cat_block A1 A2 τ hA1τ hA2τ ρ' h)]
    · simp only [u1, dif_neg h]
      push Not at h
      obtain ⟨i, t, hit⟩ := h
      have : (A1.submatrix ρ' id).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero i
        intro j; simp [hit, hA1τ]
      rw [this, mul_zero, map_zero]
  have hdu1 : ∀ ρ', (u1 ρ').totalDegree ≤ spaceHeight Y := by
    intro ρ'
    by_cases h : ∀ i t, ρ' i ≠ τ t
    · simp only [u1, dite_eq_left_iff, dif_pos h]; exact hdY _
    · simp only [u1, dif_neg h]; simp
  have hmem : ∀ ρ : Fin (a + s) ↪ Fin n, ∃ q : PolyRing σ p,
      q.totalDegree ≤ spaceHeight X + spaceHeight Y ∧
      algebraMap (PolyRing σ p) (RatFn σ p) q = (cx * cy) * ((catM AX A1).submatrix ρ id).det :=
    fun ρ => cat_det_mem AX A1 cx cy _ _ uX u1 hux hu1 hdX hdu1 ρ
  choose u hu1' hu2' using hmem
  exact height_le_of_basis (hcat AX hAX) (mul_ne_zero hcx hcy) u hu2' _ hu1'

end Final

section Wrappers

open RestrictedKAP.PIT.AppASteps

theorem step12_h_proof (d : ℕ) :
    ∃ C₁ C₂ Ch : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < Ch ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (∀ h, U (-h) = U h) ∧
              (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
                C₁ * lam⁻¹ * meanTri (rP P) ∧
              CutEst (rP P) U (C₂ * lam * meanTri (rP P)) ∧
              (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) := by
  obtain ⟨C₁, C₂, Ch, h1, h2, h3, H⟩ := Fields.step12_h_of d
  refine ⟨C₁, C₂, Ch, h1, h2, h3, ?_⟩
  intro p _ hp nn G _ _ n P hbm hs ho lam hl0 hl1
  exact H p hp nn G n P hbm hs ho (heightSubadd_proof _ p n) (polyColHeight_proof d nn p n)
    (Fields.spaceHeight_bot n) lam hl0 hl1

theorem step4a_h_proof (d : ℕ) :
    ∀ C₁ C₂ C₃ Ch : ℝ, 0 < C₁ → 0 < C₂ → 0 < C₃ → 0 < Ch → ∃ C₄ C₄h : ℝ, 0 < C₄ ∧ 0 < C₄h ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∀ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
            (∀ h, U (-h) = U h) →
            (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
              C₁ * lam⁻¹ * meanTri (rP P) →
            CutEst (rP P) U (C₂ * lam * meanTri (rP P)) →
            (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) →
            ∀ J : G → G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ a b, InTensor (U a) (J a b)) →
              LiftEst (rP P) U J (C₃ * lam * meanTri (rP P)) →
            ∃ D : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) ≤
                C₄ * (lam ^ 3)⁻¹ * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G,
                (Module.finrank (RatFn (BlockVars nn) p) (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                  Submodule (RatFn (BlockVars nn) p) ((Fin n → RatFn (BlockVars nn) p) ⧸ D))) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) ∧
              (spaceHeight D : ℝ) ≤ C₄h * (lam ^ 3)⁻¹ * meanTri (rP P) := by
  intro C₁ C₂ C₃ Ch h1 h2 h3 h4
  obtain ⟨C₄, C₄h, g1, g2, H⟩ := Fields.step4a_h_of d C₁ C₂ C₃ Ch h1 h2 h3 h4
  refine ⟨C₄, C₄h, g1, g2, ?_⟩
  intro p _ hp nn G _ _ n P hbm hs ho lam hl0 hl1
  exact H p hp nn G n P hbm hs ho (heightSubadd_proof _ p n) (Fields.spaceHeight_bot n) lam hl0 hl1


end Wrappers

end RestrictedKAP.PIT.AppBSteps.SpaceHeight
