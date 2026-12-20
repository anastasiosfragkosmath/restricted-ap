module

public import RestrictedKAP.PIT.ChenYeSchur

/-!
# `prop_relativeschur` (Chen-Ye, Prop. `prop:relativeschur`)

Auxiliary development for `prop_relativeschur_proof`.
-/

@[expose] public noncomputable section
set_option linter.unusedSectionVars false

namespace RestrictedKAP.PIT.ChenYe.Schur2

open RestrictedAPInverse RestrictedKAP.PIT.ChenYe RestrictedKAP.PIT.ChenYe.Partial
  RestrictedKAP.PIT.ChenYe.Schur



theorem indep_val {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    (r : Submodule F M) {ι : Type*} [Fintype ι] (bR : Module.Basis ι F r) :
    LinearIndependent F (fun s => (bR s : M)) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have h0 : ∑ s, c s • bR s = 0 := by
    apply Subtype.ext
    simpa using hc
  exact Fintype.linearIndependent_iff.1 bR.linearIndependent c h0

theorem pi_surj_of_linearIndependent {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {ℓ : ℕ} (φ : Fin ℓ → (W →ₗ[F] F)) (hφ : LinearIndependent F φ) :
    Function.Surjective (LinearMap.pi φ : W →ₗ[F] (Fin ℓ → F)) := by
  classical
  rw [← LinearMap.dualMap_injective_iff]
  rw [← LinearMap.ker_eq_bot]
  rw [LinearMap.ker_eq_bot']
  intro l hl0
  have hc : ∀ s, l (Pi.single s 1) = 0 := by
    have hli := Fintype.linearIndependent_iff.1 hφ
    refine hli _ ?_
    apply LinearMap.ext
    intro w
    have h1 := LinearMap.congr_fun hl0 w
    simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at h1
    have h2 : l (LinearMap.pi φ w) = ∑ s, φ s w * l (Pi.single s 1) := by
      conv_lhs => rw [show LinearMap.pi φ w = ∑ s, φ s w • (Pi.single s 1 : Fin ℓ → F) from by
        ext t; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, mul_comm]
    rw [h2] at h1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun s _ => by ring
  apply LinearMap.ext
  intro v
  have : v = ∑ s, v s • (Pi.single s 1 : Fin ℓ → F) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  simp [map_sum, hc]

theorem exists_normal_form {F : Type*} [Field F] {V W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (B : V →ₗ[F] W →ₗ[F] F) :
    ∃ (ℓ m' n' : ℕ) (bV : Module.Basis (Fin ℓ ⊕ Fin m') F V)
      (bW : Module.Basis (Fin ℓ ⊕ Fin n') F W),
      ℓ = Module.finrank F (LinearMap.range B) ∧
      ∀ s t, B (bV s) (bW t) = (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
        (Fin ℓ ⊕ Fin n') F) s t := by
  classical
  set r := LinearMap.range B with hr
  have : Module.Free F r := by have := Module.Free.of_divisionRing F r; exact this
  let bR : Module.Basis (Fin (Module.finrank F r)) F r := Module.finBasis F r
  set ℓ := Module.finrank F r with hℓ
  have hex : ∀ s, ∃ v : V, B v = (bR s : W →ₗ[F] F) := fun s => (bR s).2
  choose e heB using hex
  have hφ : LinearIndependent F (fun s => B (e s)) := by
    have := indep_val r bR
    simpa [heB] using this
  let Φ : W →ₗ[F] (Fin ℓ → F) := LinearMap.pi (fun s => B (e s))
  have hΦ : ∀ w s, Φ w s = B (e s) w := fun w s => rfl
  have hsurj : Function.Surjective Φ := pi_surj_of_linearIndependent _ hφ
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_rightInverse_of_surjective Φ (LinearMap.range_eq_top.2 hsurj)
  let f : Fin ℓ → W := fun t => Ψ (Pi.single t 1)
  have hΦf : ∀ t, Φ (f t) = Pi.single t 1 := fun t => by
    have := LinearMap.congr_fun hΨ (Pi.single t 1)
    simpa [f] using this
  have hBef : ∀ s t, B (e s) (f t) = if s = t then 1 else 0 := by
    intro s t
    rw [← hΦ, hΦf]
    simp [Pi.single_apply, eq_comm]
  -- V side
  have : Module.Free F (LinearMap.ker B) := by
    have := Module.Free.of_divisionRing F (LinearMap.ker B); exact this
  let kb := Module.finBasis F (LinearMap.ker B)
  let m' := Module.finrank F (LinearMap.ker B)
  have heli : LinearIndependent F e := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    refine Fintype.linearIndependent_iff.1 hφ c ?_
    have := congrArg B hc
    simpa [map_sum] using this
  have hkli : LinearIndependent F (fun j => ((kb j : LinearMap.ker B) : V)) := indep_val _ kb
  have hdisjV : Disjoint (Submodule.span F (Set.range e))
      (Submodule.span F (Set.range (fun j => ((kb j : LinearMap.ker B) : V)))) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hx2' : x ∈ LinearMap.ker B := by
      refine (Submodule.span_le.2 ?_) hx2
      rintro _ ⟨j, rfl⟩
      exact (kb j).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx1
    obtain ⟨c, rfl⟩ := hx1
    have h0 : ∑ s, c s • B (e s) = 0 := by
      simpa [map_sum] using LinearMap.mem_ker.1 hx2'
    have := Fintype.linearIndependent_iff.1 hφ c h0
    simp [funext this]
  have hliV : LinearIndependent F (Sum.elim e (fun j => ((kb j : LinearMap.ker B) : V))) :=
    LinearIndependent.sum_type heli hkli hdisjV
  have hdimV : Module.finrank F (LinearMap.range B) + Module.finrank F (LinearMap.ker B) =
      Module.finrank F V := LinearMap.finrank_range_add_finrank_ker B
  have hcardV : Fintype.card (Fin ℓ ⊕ Fin m') = Module.finrank F V := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact hdimV
  let bV : Module.Basis (Fin ℓ ⊕ Fin m') F V := Module.Basis.mk hliV
    (le_of_eq (hliV.span_eq_top_of_card_eq_finrank' hcardV).symm)
  -- W side
  have : Module.Free F (LinearMap.ker Φ) := by
    have := Module.Free.of_divisionRing F (LinearMap.ker Φ); exact this
  let kb' := Module.finBasis F (LinearMap.ker Φ)
  let n' := Module.finrank F (LinearMap.ker Φ)
  have hfli : LinearIndependent F f := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h1 := congrArg Φ hc
    simp only [map_sum, map_smul, hΦf] at h1
    intro t
    have h3 := congrFun h1 t
    simpa [Finset.sum_apply, Pi.single_apply] using h3
  have hkli' : LinearIndependent F (fun j => ((kb' j : LinearMap.ker Φ) : W)) :=
    indep_val _ kb'
  have hdisjW : Disjoint (Submodule.span F (Set.range f))
      (Submodule.span F (Set.range (fun j => ((kb' j : LinearMap.ker Φ) : W)))) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hx2' : x ∈ LinearMap.ker Φ := by
      refine (Submodule.span_le.2 ?_) hx2
      rintro _ ⟨j, rfl⟩
      exact (kb' j).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx1
    obtain ⟨c, rfl⟩ := hx1
    have h0 : c = 0 := by
      have := LinearMap.mem_ker.1 hx2'
      simp only [map_sum, map_smul, hΦf] at this
      ext t
      have h3 := congrFun this t
      simpa [Finset.sum_apply, Pi.single_apply] using h3
    simp [h0]
  have hliW : LinearIndependent F (Sum.elim f (fun j => ((kb' j : LinearMap.ker Φ) : W))) :=
    LinearIndependent.sum_type hfli hkli' hdisjW
  have hdimW : Module.finrank F (LinearMap.range Φ) + Module.finrank F (LinearMap.ker Φ) =
      Module.finrank F W := LinearMap.finrank_range_add_finrank_ker Φ
  have hrangeΦ : Module.finrank F (LinearMap.range Φ) = ℓ := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun]
  have hcardW : Fintype.card (Fin ℓ ⊕ Fin n') = Module.finrank F W := by
    simp [← hdimW, hrangeΦ, n']
  let bW : Module.Basis (Fin ℓ ⊕ Fin n') F W := Module.Basis.mk hliW
    (le_of_eq (hliW.span_eq_top_of_card_eq_finrank' hcardW).symm)
  refine ⟨ℓ, m', n', bV, bW, rfl, ?_⟩
  intro s t
  have hbV : ∀ s, bV s = Sum.elim e (fun j => ((kb j : LinearMap.ker B) : V)) s := fun s => by
    simp [bV]
  have hbW : ∀ t, bW t = Sum.elim f (fun j => ((kb' j : LinearMap.ker Φ) : W)) t := fun t => by
    simp [bW]
  rw [hbV, hbW]
  rcases s with s | j <;> rcases t with t | j'
  · simp only [Sum.elim_inl, hBef, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
  · have : B (e s) (kb' j' : W) = Φ (kb' j') s := rfl
    simp only [Sum.elim_inl, Sum.elim_inr, this, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [LinearMap.mem_ker.1 (kb' j').2]; rfl
  · have : B ((kb j : LinearMap.ker B) : V) = 0 := LinearMap.mem_ker.1 (kb j).2
    simp [this]
  · have : B ((kb j : LinearMap.ker B) : V) = 0 := LinearMap.mem_ker.1 (kb j).2
    simp [this]


section FormAlg

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

lemma isFormOn_zero (I : Finset ι) : IsFormOn p I (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

lemma isFormOn_const (c : ZMod p) : IsFormOn p (∅ : Finset ι) (fun _ : (∀ i, G i) => c) :=
  ⟨fun _ _ _ => rfl, fun _ hi => absurd hi (Finset.notMem_empty _)⟩

lemma isFormOn_add {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x + g x) := by
  refine ⟨fun x y h => by simp only [hf.1 x y h, hg.1 x y h], fun i hi x a b => ?_⟩
  simp only [hf.2 i hi x a b, hg.2 i hi x a b]; ring

lemma isFormOn_neg {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    IsFormOn p I (fun x => - f x) := by
  refine ⟨fun x y h => by simp only [hf.1 x y h], fun i hi x a b => ?_⟩
  simp only [hf.2 i hi x a b]; ring

lemma isFormOn_sub {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using isFormOn_add hf (isFormOn_neg hg)

lemma isFormOn_sum {I : Finset ι} {κ : Type*} (s : Finset κ) {f : κ → (∀ i, G i) → ZMod p}
    (hf : ∀ j ∈ s, IsFormOn p I (f j)) : IsFormOn p I (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFormOn_zero (G := G) I
  | insert j s hj ih =>
    have := isFormOn_add (hf j (Finset.mem_insert_self _ _))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj'))
    simpa [Finset.sum_insert hj] using this

lemma isFormOn_mul {I J : Finset ι} {f g : (∀ i, G i) → ZMod p} (hIJ : Disjoint I J)
    (hf : IsFormOn p I f) (hg : IsFormOn p J g) : IsFormOn p (I ∪ J) (fun x => f x * g x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · simp only [hf.1 x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      hg.1 x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  · rcases Finset.mem_union.1 hi with hi | hi
    · have hiJ : i ∉ J := Finset.disjoint_left.1 hIJ hi
      have e : ∀ a, g (Function.update x i a) = g x := fun a =>
        hg.1 _ _ (fun j hj => Function.update_of_ne (by rintro rfl; exact hiJ hj) _ _)
      simp only [e, hf.2 i hi x a b]; ring
    · have hiI : i ∉ I := Finset.disjoint_right.1 hIJ hi
      have e : ∀ a, f (Function.update x i a) = f x := fun a =>
        hf.1 _ _ (fun j hj => Function.update_of_ne (by rintro rfl; exact hiI hj) _ _)
      simp only [e, hg.2 i hi x a b]; ring

lemma isFormOn_congr {I J : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hIJ : I = J) (hfg : ∀ x, f x = g x) : IsFormOn p J g := by
  subst hIJ
  have : f = g := funext hfg
  subst this; exact hf

lemma isFormOn_coord [∀ i, Module (ZMod p) (G i)] (i : ι) (φ : G i →ₗ[ZMod p] ZMod p) :
    IsFormOn p {i} (fun w : (∀ i, G i) => φ (w i)) := by
  refine ⟨fun x y h => ?_, fun j hj x a b => ?_⟩
  · show φ (x i) = φ (y i)
    rw [h i (Finset.mem_singleton_self _)]
  have hji : j = i := Finset.mem_singleton.1 hj
  subst hji
  simp

end FormAlg

section Series

variable {p : ℕ} [Fact p.Prime] {k a : ℕ}

/-- the squarefree exponent of `J` -/
def sq (J : Finset (Fin k)) : Fin k →₀ ℕ := J.sum fun i => Finsupp.single i 1

lemma sq_apply (J : Finset (Fin k)) (i : Fin k) : sq J i = if i ∈ J then 1 else 0 := by
  classical
  simp [sq, Finset.sum_apply', Finsupp.single_apply]

lemma sq_injective : Function.Injective (sq : Finset (Fin k) → _) := by
  intro J J' h
  ext i
  have := congrArg (fun m : Fin k →₀ ℕ => m i) h
  simp only [sq_apply] at this
  by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ J' <;> simp_all

lemma sqfreeCoeff_apply (J : Finset (Fin k)) (f : MvPowerSeries (Fin k) (ZMod p)) :
    sqfreeCoeff J f = MvPowerSeries.coeff (sq J) f := rfl

lemma sq_add_sdiff {J J1 : Finset (Fin k)} (h : J1 ⊆ J) : sq J1 + sq (J \ J1) = sq J := by
  classical
  unfold sq
  rw [add_comm]
  exact Finset.sum_sdiff h

lemma antidiag_decomp {J : Finset (Fin k)} {m : (Fin k →₀ ℕ) × (Fin k →₀ ℕ)}
    (hm : m ∈ Finset.antidiagonal (sq J)) :
    m.1 = sq m.1.support ∧ m.2 = sq (J \ m.1.support) ∧ m.1.support ⊆ J := by
  classical
  rw [Finset.mem_antidiagonal] at hm
  have hle : ∀ i, m.1 i ≤ if i ∈ J then 1 else 0 := by
    intro i
    have := congrArg (fun q : Fin k →₀ ℕ => q i) hm
    simp only [Finsupp.add_apply, sq_apply] at this
    omega
  have hsub : m.1.support ⊆ J := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    by_contra hiJ
    have := hle i
    simp [hiJ] at this
    exact hi this
  have h1 : m.1 = sq m.1.support := by
    ext i
    rw [sq_apply]
    by_cases hi : i ∈ m.1.support
    · rw [if_pos hi]
      have := hle i
      rw [Finsupp.mem_support_iff] at hi
      by_cases hiJ : i ∈ J <;> simp [hiJ] at this <;> omega
    · rw [if_neg hi]
      simpa using hi
  refine ⟨h1, ?_, hsub⟩
  have h2 := sq_add_sdiff hsub
  rw [← h1] at h2
  exact add_left_cancel (hm.trans h2.symm)

lemma sqfreeCoeff_mul (J : Finset (Fin k)) (f g : MvPowerSeries (Fin k) (ZMod p)) :
    sqfreeCoeff J (f * g) = ∑ J1 ∈ J.powerset, sqfreeCoeff J1 f * sqfreeCoeff (J \ J1) g := by
  classical
  simp only [sqfreeCoeff_apply]
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_bij' (fun m _ => m.1.support) (fun J1 _ => (sq J1, sq (J \ J1)))
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_powerset.2 (antidiag_decomp hm).2.2
  · intro J1 hJ1
    rw [Finset.mem_antidiagonal]
    exact sq_add_sdiff (Finset.mem_powerset.1 hJ1)
  · intro m hm
    obtain ⟨h1, h2, -⟩ := antidiag_decomp hm
    exact Prod.ext h1.symm h2.symm
  · intro J1 hJ1
    ext i
    simp [sq_apply, Finsupp.mem_support_iff]
  · intro m hm
    obtain ⟨h1, h2, -⟩ := antidiag_decomp hm
    rw [← h1, ← h2]


variable (E : Fin k ↪ Fin a) {G : Fin a → Type} [∀ i, AddCommGroup (G i)]

lemma term_form {J J1 : Finset (Fin k)} (h : J1 ⊆ J) {f g : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p (J1.map E) f) (hg : IsFormOn p ((J \ J1).map E) g) :
    IsFormOn p (J.map E) (fun w => f w * g w) :=
  isFormOn_congr (isFormOn_mul ((Finset.disjoint_map E).2 Finset.sdiff_disjoint.symm) hf hg)
    (by rw [← Finset.map_union, Finset.union_sdiff_of_subset h]) (fun _ => rfl)

/-- The subring of `x`-dependent power series all of whose squarefree coefficients are forms. -/
def Good (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)] :
    Subring ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)) where
  carrier := {f | ∀ J : Finset (Fin k), IsFormOn p (J.map E) (fun w => sqfreeCoeff J (f w))}
  mul_mem' := by
    intro f g hf hg J
    refine isFormOn_congr (isFormOn_sum J.powerset fun J1 hJ1 =>
      term_form E (Finset.mem_powerset.1 hJ1) (hf J1) (hg (J \ J1))) rfl (fun w => ?_)
    simp only [Pi.mul_apply]
    exact (sqfreeCoeff_mul J (f w) (g w)).symm
  one_mem' := by
    intro J
    by_cases hJ : J = ∅
    · subst hJ
      refine isFormOn_congr (isFormOn_const (1 : ZMod p)) (by simp) (fun w => ?_)
      simp [sqfreeCoeff_apply, sq]
    · refine isFormOn_congr (isFormOn_zero _) rfl (fun w => ?_)
      have : sq J ≠ 0 := fun h => hJ (sq_injective (h.trans (by simp [sq])))
      simp [sqfreeCoeff_apply, MvPowerSeries.coeff_one, this]
  add_mem' := by
    intro f g hf hg J
    have := isFormOn_add (hf J) (hg J)
    simpa using this
  zero_mem' := by
    intro J
    simpa using isFormOn_zero (G := G) (J.map E)
  neg_mem' := by
    intro f hf J
    have := isFormOn_neg (hf J)
    simpa using this


lemma good_inv {f : (∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)} (hf : f ∈ Good E p G)
    (h1 : ∀ w, MvPowerSeries.constantCoeff (f w) = 1) :
    (fun w => (f w)⁻¹) ∈ Good E p G := by
  classical
  have hfg : ∀ w, f w * (f w)⁻¹ = 1 := fun w =>
    MvPowerSeries.mul_inv_cancel _ (by rw [h1 w]; exact one_ne_zero)
  have key : ∀ n : ℕ, ∀ J : Finset (Fin k), J.card = n →
      IsFormOn p (J.map E) (fun w => sqfreeCoeff J ((f w)⁻¹)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro J hJ
      have hrec : ∀ w, sqfreeCoeff J ((f w)⁻¹) = sqfreeCoeff J (1 : MvPowerSeries (Fin k) (ZMod p)) -
          ∑ J1 ∈ J.powerset.erase ∅, sqfreeCoeff J1 (f w) * sqfreeCoeff (J \ J1) ((f w)⁻¹) := by
        intro w
        have h2 := congrArg (sqfreeCoeff J) (hfg w)
        rw [sqfreeCoeff_mul, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.2 (Finset.empty_subset J))]
          at h2
        have h3 : sqfreeCoeff (∅ : Finset (Fin k)) (f w) = 1 := by
          rw [sqfreeCoeff_apply]
          have : sq (∅ : Finset (Fin k)) = 0 := by simp [sq]
          rw [this, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h1 w]
        rw [h3, one_mul, Finset.sdiff_empty] at h2
        rw [← h2]; ring
      refine isFormOn_congr (isFormOn_sub ((Good E p G).one_mem J) (isFormOn_sum _ fun J1 hJ1 => ?_))
        rfl (fun w => (hrec w).symm)
      rw [Finset.mem_erase, Finset.mem_powerset] at hJ1
      have hne : J1.Nonempty := Finset.nonempty_iff_ne_empty.2 hJ1.1
      refine term_form E hJ1.2 (hf J1) (ih _ ?_ _ rfl)
      rw [← hJ]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hJ1.2 hne)
  intro J
  exact key _ J rfl

end Series



section Bil

variable {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : 2 ≤ a) {G : Fin a → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

lemma yIdx_ne_zIdx : yIdx ha ≠ zIdx ha := by
  intro h
  have := congrArg Fin.val h
  simp [yIdx, zIdx] at this
  omega

/-- `T` with the coordinates `y`, `z` put in the last two slots of `w`. -/
def ev (T : (∀ i, G i) → ZMod p) (w : ∀ i, G i) (y : G (yIdx ha)) (z : G (zIdx ha)) : ZMod p :=
  T (Function.update (Function.update w (yIdx ha) y) (zIdx ha) z)

variable {ha}

lemma ev_add_left {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) (w : ∀ i, G i)
    (y y' : G (yIdx ha)) (z : G (zIdx ha)) :
    ev ha T w (y + y') z = ev ha T w y z + ev ha T w y' z := by
  unfold ev
  rw [Function.update_comm (yIdx_ne_zIdx ha), Function.update_comm (yIdx_ne_zIdx ha),
    Function.update_comm (yIdx_ne_zIdx ha)]
  exact hT.2 _ (Finset.mem_univ _) _ _ _

lemma ev_smul_left {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) (w : ∀ i, G i)
    (c : ZMod p) (y : G (yIdx ha)) (z : G (zIdx ha)) :
    ev ha T w (c • y) z = c * ev ha T w y z := by
  unfold ev
  rw [Function.update_comm (yIdx_ne_zIdx ha), Function.update_comm (yIdx_ne_zIdx ha)]
  exact hT.map_update_smul (Finset.mem_univ _) _ _ _

lemma ev_add_right {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) (w : ∀ i, G i)
    (y : G (yIdx ha)) (z z' : G (zIdx ha)) :
    ev ha T w y (z + z') = ev ha T w y z + ev ha T w y z' := by
  unfold ev
  exact hT.2 _ (Finset.mem_univ _) _ _ _

lemma ev_smul_right {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) (w : ∀ i, G i)
    (c : ZMod p) (y : G (yIdx ha)) (z : G (zIdx ha)) :
    ev ha T w y (c • z) = c * ev ha T w y z := by
  unfold ev
  exact hT.map_update_smul (Finset.mem_univ _) _ _ _

/-- the bilinear form `(y, z) ↦ T(w; y, z)` -/
def bilin {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) (w : ∀ i, G i) :
    G (yIdx ha) →ₗ[ZMod p] G (zIdx ha) →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (ev ha T w) (ev_add_left hT w) (ev_smul_left hT w)
    (ev_add_right hT w) (ev_smul_right hT w)

lemma bilin_apply {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) (w : ∀ i, G i)
    (y : G (yIdx ha)) (z : G (zIdx ha)) : bilin (ha := ha) hT w y z = ev ha T w y z := rfl

/-- `fiberRank` is the dimension of the range of the bilinear form. -/
theorem fiberRank_eq_finrank {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T)
    (w : ∀ i, G i) :
    fiberRank p ha T w = Module.finrank (ZMod p) (LinearMap.range (bilin (ha := ha) hT w)) := by
  classical
  let κ : (G (zIdx ha) →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (G (zIdx ha) → ZMod p) :=
    { toFun := fun f => ⇑f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hκ : Function.Injective κ := fun f g h => DFunLike.coe_injective h
  have hspan : Submodule.span (ZMod p) (Set.range fun y : G (yIdx ha) => fun z : G (zIdx ha) =>
        T (Function.update (Function.update w (yIdx ha) y) (zIdx ha) z)) =
      Submodule.map κ (LinearMap.range (bilin (ha := ha) hT w)) := by
    have : (Set.range fun y : G (yIdx ha) => fun z : G (zIdx ha) =>
        T (Function.update (Function.update w (yIdx ha) y) (zIdx ha) z)) =
        κ '' (Set.range (bilin (ha := ha) hT w)) := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, ← LinearMap.coe_range, Submodule.span_eq]
  unfold fiberRank
  rw [hspan]
  exact (Submodule.equivMapOfInjective κ hκ _).finrank_eq.symm

/-- `fiberRank` is the rank of the matrix of the bilinear form in any pair of bases. -/
theorem fiberRank_eq_rank {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T)
    {ρ γ : Type} [Fintype ρ] [Fintype γ] [DecidableEq ρ] [DecidableEq γ]
    (bY : Module.Basis ρ (ZMod p) (G (yIdx ha))) (bZ : Module.Basis γ (ZMod p) (G (zIdx ha)))
    (w : ∀ i, G i) :
    fiberRank p ha T w = (Matrix.of fun s t => ev ha T w (bY s) (bZ t)).rank := by
  classical
  rw [fiberRank_eq_finrank hT]
  have h1 := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix bY bZ.dualBasis (bilin (ha := ha) hT w)) bZ.dualBasis bY
  rw [Matrix.toLin_toMatrix] at h1
  rw [← h1, ← Matrix.rank_transpose]
  congr 1
  ext s t
  simp [LinearMap.toMatrix_apply, bilin_apply, ev]

end Bil



section SchurAlg

variable {R : Type*} [CommRing R] {ℓ m' n' : ℕ}

/-- the lower-right block of `M - (A;C) A⁻¹ (A B)`, with `A⁻¹ = dinv • adj A`. -/
def schurQ (A : Matrix (Fin ℓ) (Fin ℓ) R) (B : Matrix (Fin ℓ) (Fin n') R)
    (C : Matrix (Fin m') (Fin ℓ) R) (D : Matrix (Fin m') (Fin n') R) (dinv : R) :
    Matrix (Fin m') (Fin n') R :=
  dinv • (A.det • D - C * A.adjugate * B)

lemma schur_decomp (A : Matrix (Fin ℓ) (Fin ℓ) R) (B : Matrix (Fin ℓ) (Fin n') R)
    (C : Matrix (Fin m') (Fin ℓ) R) (D : Matrix (Fin m') (Fin n') R) (dinv : R)
    (h : A.det * dinv = 1) :
    Matrix.fromBlocks A B C D =
      Matrix.fromRows A C * Matrix.fromCols (1 : Matrix (Fin ℓ) (Fin ℓ) R)
        ((dinv • A.adjugate) * B) + Matrix.fromBlocks 0 0 0 (schurQ A B C D dinv) := by
  have hA : A * (dinv • A.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, h, one_smul]
  have hA' : (dinv • A.adjugate) * A = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, h, one_smul]
  rw [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
  congr 1
  · simp
  · rw [← Matrix.mul_assoc, hA, Matrix.one_mul]; simp
  · simp
  · unfold schurQ
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, smul_sub, smul_smul,
      mul_comm dinv, h, one_smul]
    abel

end SchurAlg



section Core

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {G : Fin a → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- the embedding of the base coordinates `Fin (a-2)` into `Fin a` -/
def Eb (a : ℕ) : Fin (a - 2) ↪ Fin a :=
  ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun i j h => by
    have := congrArg Fin.val h
    exact Fin.ext this⟩

@[simp] lemma Eb_val (i : Fin (a - 2)) : ((Eb a i : Fin a) : ℕ) = i.1 := rfl

lemma Eb_ne_y (ha : 2 ≤ a) (i : Fin (a - 2)) : Eb a i ≠ yIdx ha := by
  intro h
  have := congrArg Fin.val h
  have h2 := i.2
  simp [yIdx] at this
  omega

lemma Eb_ne_z (ha : 2 ≤ a) (i : Fin (a - 2)) : Eb a i ≠ zIdx ha := by
  intro h
  have := congrArg Fin.val h
  have h2 := i.2
  simp [zIdx] at this
  omega

/-- the point with coordinates `x_i` for `i ∈ J` (base coordinates) and `a0_i` elsewhere -/
def pt (a0 x : ∀ i, G i) (J : Finset (Fin (a - 2))) : ∀ i, G i :=
  (J.map (Eb a)).piecewise x a0

lemma pt_update {a0 x : ∀ i, G i} {J : Finset (Fin (a - 2))} {i : Fin a} (hi : i ∈ J.map (Eb a))
    (c : G i) : pt a0 (Function.update x i c) J = Function.update (pt a0 x J) i c := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [pt, hi]
  · by_cases hjJ : j ∈ J.map (Eb a) <;> simp [pt, Finset.piecewise, hjJ, Function.update_of_ne hj]

lemma pt_congr {a0 x x' : ∀ i, G i} {J : Finset (Fin (a - 2))}
    (h : ∀ i ∈ J.map (Eb a), x i = x' i) : pt a0 x J = pt a0 x' J := by
  funext j
  by_cases hjJ : j ∈ J.map (Eb a)
  · simp [pt, hjJ, h j hjJ]
  · simp [pt, hjJ]

lemma isFormOn_ev (ha : 2 ≤ a) {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T)
    (a0 : ∀ i, G i) (J : Finset (Fin (a - 2))) (y : G (yIdx ha)) (z : G (zIdx ha)) :
    IsFormOn p (J.map (Eb a)) (fun x => ev ha T (pt a0 x J) y z) := by
  refine ⟨fun x x' h => ?_, fun i hi x u v => ?_⟩
  · simp only [pt_congr h]
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    have hY := Eb_ne_y ha j
    have hZ := Eb_ne_z ha j
    have key : ∀ c, ev ha T (pt a0 (Function.update x (Eb a j) c) J) y z =
        T (Function.update (Function.update (Function.update (pt a0 x J) (yIdx ha) y)
          (zIdx ha) z) (Eb a j) c) := by
      intro c
      unfold ev
      rw [pt_update hi, Function.update_comm hY, Function.update_comm hZ]
    simp only [key]
    exact hT.2 _ (Finset.mem_univ _) _ _ _


section Lw

variable {ρ γ : Type} [Fintype ρ] [Fintype γ]

/-- The polynomial matrix `L_x(u) = M_T(a0 + u ⊙ x)` in the variables `u_i`, `i < a - 2`. -/
def Lw (ha : 2 ≤ a) (T : (∀ i, G i) → ZMod p) (a0 : ∀ i, G i) (bY : ρ → G (yIdx ha))
    (bZ : γ → G (zIdx ha)) (x : ∀ i, G i) : Matrix ρ γ (MvPolynomial (Fin (a - 2)) (ZMod p)) :=
  Matrix.of fun s t => ∑ J : Finset (Fin (a - 2)),
    MvPolynomial.monomial (sq J) (ev ha T (pt a0 x J) (bY s) (bZ t))

lemma coeff_Lw (ha : 2 ≤ a) (T : (∀ i, G i) → ZMod p) (a0 : ∀ i, G i) (bY : ρ → G (yIdx ha))
    (bZ : γ → G (zIdx ha)) (x : ∀ i, G i) (s : ρ) (t : γ) (J : Finset (Fin (a - 2))) :
    (Lw ha T a0 bY bZ x s t).coeff (sq J) = ev ha T (pt a0 x J) (bY s) (bZ t) := by
  classical
  simp only [Lw, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single J]
  · simp
  · intro J' _ hJ'
    have : sq J' ≠ sq J := fun h => hJ' (sq_injective h)
    simp [this]
  · simp

lemma constantCoeff_Lw (ha : 2 ≤ a) (T : (∀ i, G i) → ZMod p) (a0 : ∀ i, G i)
    (bY : ρ → G (yIdx ha)) (bZ : γ → G (zIdx ha)) (x : ∀ i, G i) (s : ρ) (t : γ) :
    MvPolynomial.constantCoeff (Lw ha T a0 bY bZ x s t) = ev ha T a0 (bY s) (bZ t) := by
  classical
  have : sq (∅ : Finset (Fin (a - 2))) = 0 := by simp [sq]
  have h := coeff_Lw ha T a0 bY bZ x s t ∅
  rw [this, ← MvPolynomial.constantCoeff_eq] at h
  rw [h]
  have : pt a0 x (∅ : Finset (Fin (a - 2))) = a0 := by
    funext j; simp [pt, Finset.piecewise]
  rw [this]

lemma degreeOf_Lw (ha : 2 ≤ a) (T : (∀ i, G i) → ZMod p) (a0 : ∀ i, G i)
    (bY : ρ → G (yIdx ha)) (bZ : γ → G (zIdx ha)) (x : ∀ i, G i) (s : ρ) (t : γ)
    (v : Fin (a - 2)) : MvPolynomial.degreeOf v (Lw ha T a0 bY bZ x s t) ≤ 1 := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  simp only [Lw, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
  obtain ⟨J, -, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have : sq J = m := by
    by_contra h
    exact hJ (by simp [h])
  subst this
  rw [sq_apply]
  split_ifs <;> simp

lemma aeval_Lw (ha : 2 ≤ a) (T : (∀ i, G i) → ZMod p) (a0 : ∀ i, G i) (bY : ρ → G (yIdx ha))
    (bZ : γ → G (zIdx ha)) (x : ∀ i, G i) (s : ρ) (t : γ) (u : Fin (a - 2) → ZMod p) :
    MvPolynomial.aeval u (Lw ha T a0 bY bZ x s t) =
      ∑ J : Finset (Fin (a - 2)), (∏ i ∈ J, u i) * ev ha T (pt a0 x J) (bY s) (bZ t) := by
  classical
  simp only [Lw, Matrix.of_apply, map_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finsupp.prod_of_support_subset (sq J) (s := J) ?_ _ (fun i _ => pow_zero _)]
  · simp [sq_apply, mul_comm]
  · intro i hi
    rw [Finsupp.mem_support_iff, sq_apply] at hi
    by_contra h
    simp [h] at hi

end Lw

end Core



section Expand

variable {p : ℕ} [Fact p.Prime] {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] (E : κ ↪ ι)

lemma expand_aux {g : (∀ i, G i) → ZMod p} (hg : IsFormOn p (Finset.univ.map E) g)
    (x : ∀ i, G i) (uu : ι → ZMod p) (R : Finset κ) :
    ∀ a0 : ∀ i, G i, g (fun i => if i ∈ R.map E then a0 i + uu i • x i else a0 i) =
      ∑ K ∈ R.powerset, (∏ i ∈ K, uu (E i)) * g ((K.map E).piecewise x a0) := by
  induction R using Finset.induction_on with
  | empty =>
    intro a0
    simp only [Finset.map_empty, Finset.notMem_empty, if_false, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty, one_mul]
    congr 1
  | insert r R hr ih =>
    intro a0
    have hmem : E r ∈ Finset.univ.map E := Finset.mem_map.2 ⟨r, Finset.mem_univ _, rfl⟩
    have hnot : E r ∉ R.map E := fun h => hr (by
      obtain ⟨r', hr', hrr⟩ := Finset.mem_map.1 h
      rw [E.injective hrr] at hr'; exact hr')
    set P : ∀ i, G i := fun i => if i ∈ R.map E then a0 i + uu i • x i else a0 i with hP
    have hP1 : (fun i => if i ∈ (insert r R).map E then a0 i + uu i • x i else a0 i) =
        Function.update P (E r) (a0 (E r) + uu (E r) • x (E r)) := by
      funext i
      by_cases hi : i = E r
      · subst hi
        have : E r ∈ (insert r R).map E := Finset.mem_map.2 ⟨r, Finset.mem_insert_self _ _, rfl⟩
        simp only [this, if_true, Function.update_self]
      · have h1 : i ∈ (insert r R).map E ↔ i ∈ R.map E := by
          rw [Finset.map_insert, Finset.mem_insert]; simp [hi]
        simp only [Function.update_of_ne hi, hP, h1]
    have hPr : P (E r) = a0 (E r) := by simp only [hP]; exact if_neg hnot
    rw [hP1]
    rw [hg.2 (E r) hmem P (a0 (E r)) (uu (E r) • x (E r)), hg.map_update_smul hmem P (uu (E r)) (x (E r))]
    have e1 : Function.update P (E r) (a0 (E r)) = P := by
      rw [← hPr]; exact Function.update_eq_self _ _
    have e2 : Function.update P (E r) (x (E r)) =
        fun i => if i ∈ R.map E then (Function.update a0 (E r) (x (E r))) i +
          uu i • x i else (Function.update a0 (E r) (x (E r))) i := by
      funext i
      by_cases hi : i = E r
      · subst hi; simp only [Function.update_self, hnot, if_false]
      · simp only [Function.update_of_ne hi, hP]
    rw [e1, e2, ih a0, ih (Function.update a0 (E r) (x (E r))), Finset.sum_powerset_insert hr,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun K hK => ?_
      have hrK : r ∉ K := fun h => hr (Finset.mem_powerset.1 hK h)
      rw [Finset.prod_insert hrK]
      have : ((insert r K).map E).piecewise x a0 =
          (K.map E).piecewise x (Function.update a0 (E r) (x (E r))) := by
        funext i
        by_cases hi : i = E r
        · subst hi
          have : E r ∉ K.map E := fun h => hrK (by
            obtain ⟨r', hr', hrr⟩ := Finset.mem_map.1 h
            rw [E.injective hrr] at hr'; exact hr')
          simp [Finset.piecewise, this]
        · simp only [Finset.piecewise, Finset.map_insert, Finset.mem_insert, Function.update_of_ne hi]
          simp [hi]
      rw [this]; ring


lemma expand_form {g : (∀ i, G i) → ZMod p} (hg : IsFormOn p (Finset.univ.map E) g)
    (a0 x : ∀ i, G i) (uu : ι → ZMod p) :
    g (fun i => a0 i + uu i • x i) =
      ∑ K : Finset κ, (∏ i ∈ K, uu (E i)) * g ((K.map E).piecewise x a0) := by
  have := expand_aux E hg x uu Finset.univ a0
  rw [Finset.powerset_univ] at this
  rw [← this]
  refine hg.1 _ _ fun i hi => ?_
  simp [hi]

end Expand



section SubringMat

variable {R : Type*} [CommRing R] (S : Subring R)

lemma subring_det_mem {n : Type*} [DecidableEq n] [Fintype n] (M : Matrix n n R)
    (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  let M' : Matrix n n S := Matrix.of fun i j => ⟨M i j, h i j⟩
  have h1 := RingHom.map_det S.subtype M'
  have h2 : S.subtype.mapMatrix M' = M := rfl
  rw [h2] at h1
  rw [← h1]
  exact (M'.det).2

lemma subring_mul_mem {m n o : Type*} [Fintype n] (M : Matrix m n R) (N : Matrix n o R)
    (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) : ∀ i j, (M * N) i j ∈ S := by
  intro i j
  rw [Matrix.mul_apply]
  exact S.sum_mem fun k _ => S.mul_mem (hM _ _) (hN _ _)

lemma subring_adj_mem {n : Type*} [DecidableEq n] [Fintype n] (M : Matrix n n R)
    (h : ∀ i j, M i j ∈ S) : ∀ i j, M.adjugate i j ∈ S := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply subring_det_mem
  intro i' j'
  rw [Matrix.updateRow_apply]
  split_ifs
  · by_cases hj : j' = i
    · subst hj; simp [S.one_mem]
    · simp [Pi.single_apply, hj, S.zero_mem]
  · exact h _ _

lemma subring_smul_mem {m n : Type*} (c : R) (hc : c ∈ S) (M : Matrix m n R)
    (h : ∀ i j, M i j ∈ S) : ∀ i j, (c • M) i j ∈ S := fun i j => S.mul_mem hc (h i j)

lemma subring_sub_mem {m n : Type*} (M N : Matrix m n R)
    (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) : ∀ i j, (M - N) i j ∈ S :=
  fun i j => S.sub_mem (hM i j) (hN i j)

end SubringMat


section EvLemmas

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {ha : 2 ≤ a}

lemma ev_congr (T : (∀ i, G i) → ZMod p) {w w' : ∀ i, G i}
    (h : ∀ i, i ≠ yIdx ha → i ≠ zIdx ha → w i = w' i) (y : G (yIdx ha)) (z : G (zIdx ha)) :
    ev ha T w y z = ev ha T w' y z := by
  unfold ev
  congr 1
  funext i
  by_cases hz : i = zIdx ha
  · subst hz; simp
  · by_cases hy : i = yIdx ha
    · subst hy; simp [Function.update_of_ne hz]
    · simp [Function.update_of_ne hz, Function.update_of_ne hy, h i hy hz]

lemma pt_univ_eq_ev (T : (∀ i, G i) → ZMod p) (a0 w : ∀ i, G i) (y : G (yIdx ha))
    (z : G (zIdx ha)) :
    ev ha T (pt a0 w Finset.univ) y z = ev ha T w y z := by
  refine ev_congr T (fun i hy hz => ?_) y z
  have hi : i.val < a - 2 := by
    have h1 : i.val ≠ a - 2 := fun h => hy (Fin.ext (by simpa [yIdx] using h))
    have h2 : i.val ≠ a - 1 := fun h => hz (Fin.ext (by simpa [zIdx] using h))
    have := i.2
    omega
  have : i ∈ (Finset.univ : Finset (Fin (a - 2))).map (Eb a) :=
    Finset.mem_map.2 ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [pt, this]

lemma form_expand {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) {ρ γ : Type}
    [Fintype ρ] [Fintype γ] (bY : Module.Basis ρ (ZMod p) (G (yIdx ha)))
    (bZ : Module.Basis γ (ZMod p) (G (zIdx ha))) (w : ∀ i, G i) :
    T w = ∑ s, ∑ t, bY.repr (w (yIdx ha)) s * bZ.repr (w (zIdx ha)) t *
      ev ha T w (bY s) (bZ t) := by
  have h1 : T w = bilin (ha := ha) hT w (w (yIdx ha)) (w (zIdx ha)) := by
    show T w = T (Function.update (Function.update w (yIdx ha) (w (yIdx ha))) (zIdx ha)
      (w (zIdx ha)))
    simp
  rw [h1]
  conv_lhs => rw [← bY.sum_repr (w (yIdx ha)), ← bZ.sum_repr (w (zIdx ha))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [bilin_apply]; ring

end EvLemmas

section Sets

variable {a : ℕ} {ha : 2 ≤ a}

lemma i_cases (ha : 2 ≤ a) (i : Fin a) :
    (∃ j : Fin (a - 2), Eb a j = i) ∨ i = yIdx ha ∨ i = zIdx ha := by
  have := i.2
  by_cases h1 : i.val < a - 2
  · exact Or.inl ⟨⟨i.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : i.val = a - 2
    · exact Or.inr (Or.inl (Fin.ext (by simp [yIdx, h2])))
    · exact Or.inr (Or.inr (Fin.ext (by simp [zIdx]; omega)))

lemma disj_yz_base (ha : 2 ≤ a) :
    Disjoint ({yIdx ha} ∪ {zIdx ha} : Finset (Fin a)) ((Finset.univ : Finset (Fin (a - 2))).map (Eb a)) := by
  rw [Finset.disjoint_left]
  intro i hi hi2
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi2
  simp only [Finset.mem_union, Finset.mem_singleton] at hi
  rcases hi with h | h
  · exact Eb_ne_y ha j h
  · exact Eb_ne_z ha j h

lemma base_union (ha : 2 ≤ a) :
    ({yIdx ha} ∪ {zIdx ha} : Finset (Fin a)) ∪ (Finset.univ : Finset (Fin (a - 2))).map (Eb a) =
      Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and,
    iff_true]
  rcases i_cases ha i with ⟨j, hj⟩ | h | h
  · exact Or.inr ⟨j, hj⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

lemma compl_eq (ha : 2 ≤ a) (I : Finset (Fin (a - 2))) :
    ({yIdx ha} ∪ I.map (Eb a))ᶜ = {zIdx ha} ∪ (Finset.univ \ I).map (Eb a) := by
  ext i
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, Finset.mem_map,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hyz : yIdx ha ≠ zIdx ha := yIdx_ne_zIdx ha
  rcases i_cases ha i with ⟨j, rfl⟩ | rfl | rfl
  · have hy := Eb_ne_y ha j
    have hz := Eb_ne_z ha j
    constructor
    · intro h
      right
      refine ⟨j, ?_, rfl⟩
      intro hjI
      exact h (Or.inr ⟨j, hjI, rfl⟩)
    · rintro (h | ⟨j', hj', hjj'⟩) (h2 | ⟨j'', hj'', hjj''⟩)
      · exact hz h
      · exact hz h
      · exact absurd h2 hy
      · have := (Eb a).injective (hjj'.trans hjj''.symm)
        exact hj' (this ▸ hj'')
  · constructor
    · intro h; exact absurd (Or.inl rfl) h
    · rintro (h | ⟨j', hj', hjj'⟩)
      · first | exact absurd h hyz | exact absurd h.symm hyz
      · exact absurd hjj' (Eb_ne_y ha j')
  · constructor
    · intro _; exact Or.inl rfl
    · intro _ h
      rcases h with h | ⟨j', hj', hjj'⟩
      · exact hyz h.symm
      · exact Eb_ne_z ha j' hjj'

end Sets

section Main

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {ℓ m' n' : ℕ} (ha : 2 ≤ a) (T : (∀ i, G i) → ZMod p)
  (a0 : ∀ i, G i) (bY : (Fin ℓ ⊕ Fin m') → G (yIdx ha)) (bZ : (Fin ℓ ⊕ Fin n') → G (zIdx ha))

/-- the matrix `M_T(a0 + u ⊙ x)` as a matrix of power series in `u`, depending on `x`. -/
def MP : Matrix (Fin ℓ ⊕ Fin m') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p)) :=
  Matrix.of fun s t x => ((Lw ha T a0 bY bZ x s t : MvPolynomial (Fin (a - 2)) (ZMod p)) :
    MvPowerSeries (Fin (a - 2)) (ZMod p))

abbrev APi := (MP ha T a0 bY bZ).toBlocks₁₁
abbrev BPi := (MP ha T a0 bY bZ).toBlocks₁₂
abbrev CPi := (MP ha T a0 bY bZ).toBlocks₂₁
abbrev DPi := (MP ha T a0 bY bZ).toBlocks₂₂

def dPi : (∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p) := (APi ha T a0 bY bZ).det

def dinv : (∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p) := fun x => (dPi ha T a0 bY bZ x)⁻¹

def QPi : Matrix (Fin m') (Fin n') ((∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p)) :=
  schurQ (APi ha T a0 bY bZ) (BPi ha T a0 bY bZ) (CPi ha T a0 bY bZ) (DPi ha T a0 bY bZ)
    (dinv ha T a0 bY bZ)

def WPi : Matrix (Fin ℓ) (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p)) :=
  Matrix.fromCols 1 ((dinv ha T a0 bY bZ • (APi ha T a0 bY bZ).adjugate) * BPi ha T a0 bY bZ)

lemma sqfreeCoeff_MP (J : Finset (Fin (a - 2))) (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n')
    (x : ∀ i, G i) :
    sqfreeCoeff J (MP ha T a0 bY bZ s t x) = ev ha T (pt a0 x J) (bY s) (bZ t) := by
  show MvPowerSeries.coeff (sq J) ((Lw ha T a0 bY bZ x s t : MvPolynomial (Fin (a - 2))
    (ZMod p)) : MvPowerSeries (Fin (a - 2)) (ZMod p)) = _
  rw [MvPolynomial.coeff_coe]
  exact coeff_Lw ha T a0 bY bZ x s t J

lemma MP_mem (hT : IsFormOn p Finset.univ T) (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n') :
    MP ha T a0 bY bZ s t ∈ Good (Eb a) p G := by
  intro J
  refine isFormOn_congr (isFormOn_ev ha hT a0 J (bY s) (bZ t)) rfl (fun x => ?_)
  rw [sqfreeCoeff_MP]

lemma cc_coe {σ : Type*} {F : Type*} [Field F] (φ : MvPolynomial σ F) :
    MvPowerSeries.constantCoeff (φ : MvPowerSeries σ F) = MvPolynomial.constantCoeff φ := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  rfl

variable {ha T a0 bY bZ}

lemma dPi_cc (hnorm : ∀ s t, ev ha T a0 (bY s) (bZ t) =
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
      (Fin ℓ ⊕ Fin n') (ZMod p)) s t) (x : ∀ i, G i) :
    MvPowerSeries.constantCoeff (dPi ha T a0 bY bZ x) = 1 := by
  let ψ : ((∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p)) →+* ZMod p :=
    MvPowerSeries.constantCoeff.comp (Pi.evalRingHom (fun _ : (∀ i, G i) =>
      MvPowerSeries (Fin (a - 2)) (ZMod p)) x)
  have h1 : ψ (dPi ha T a0 bY bZ) = MvPowerSeries.constantCoeff (dPi ha T a0 bY bZ x) := rfl
  rw [← h1, dPi, RingHom.map_det]
  have : ψ.mapMatrix (APi ha T a0 bY bZ) = 1 := by
    ext s t
    show MvPowerSeries.constantCoeff (MP ha T a0 bY bZ (Sum.inl s) (Sum.inl t) x) = _
    unfold MP
    simp only [Matrix.of_apply, cc_coe, constantCoeff_Lw, hnorm]
    simp [Matrix.one_apply]
  rw [this]; simp


variable (hT : IsFormOn p Finset.univ T)
  (hnorm : ∀ s t, ev ha T a0 (bY s) (bZ t) =
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
      (Fin ℓ ⊕ Fin n') (ZMod p)) s t)

include hT in
lemma dPi_mem : dPi ha T a0 bY bZ ∈ Good (Eb a) p G :=
  subring_det_mem _ _ fun s t => MP_mem ha T a0 bY bZ hT (Sum.inl s) (Sum.inl t)

include hT hnorm in
lemma dinv_mem : dinv ha T a0 bY bZ ∈ Good (Eb a) p G :=
  good_inv (Eb a) (dPi_mem hT) (dPi_cc hnorm)

include hnorm in
lemma dPi_mul_dinv : dPi ha T a0 bY bZ * dinv ha T a0 bY bZ = 1 := by
  funext x
  exact MvPowerSeries.mul_inv_cancel _ (by rw [dPi_cc hnorm x]; exact one_ne_zero)

include hT hnorm in
lemma QPi_mem : ∀ i j, QPi ha T a0 bY bZ i j ∈ Good (Eb a) p G := by
  have hA : ∀ i j, APi ha T a0 bY bZ i j ∈ Good (Eb a) p G :=
    fun i j => MP_mem ha T a0 bY bZ hT _ _
  have hB : ∀ i j, BPi ha T a0 bY bZ i j ∈ Good (Eb a) p G :=
    fun i j => MP_mem ha T a0 bY bZ hT _ _
  have hC : ∀ i j, CPi ha T a0 bY bZ i j ∈ Good (Eb a) p G :=
    fun i j => MP_mem ha T a0 bY bZ hT _ _
  have hD : ∀ i j, DPi ha T a0 bY bZ i j ∈ Good (Eb a) p G :=
    fun i j => MP_mem ha T a0 bY bZ hT _ _
  unfold QPi schurQ
  refine subring_smul_mem _ _ (dinv_mem hT hnorm) _ ?_
  refine subring_sub_mem _ _ _ (subring_smul_mem _ _ (dPi_mem hT) _ hD) ?_
  exact subring_mul_mem _ _ _ (subring_mul_mem _ _ _ hC (subring_adj_mem _ _ hA)) hB

include hT hnorm in
lemma WPi_mem : ∀ i j, WPi ha T a0 bY bZ i j ∈ Good (Eb a) p G := by
  have hA : ∀ i j, APi ha T a0 bY bZ i j ∈ Good (Eb a) p G :=
    fun i j => MP_mem ha T a0 bY bZ hT _ _
  have hB : ∀ i j, BPi ha T a0 bY bZ i j ∈ Good (Eb a) p G :=
    fun i j => MP_mem ha T a0 bY bZ hT _ _
  intro i j
  rcases j with j | j
  · show (Matrix.fromCols 1 _ : Matrix _ _ _) i (Sum.inl j) ∈ _
    simp only [Matrix.fromCols_apply_inl, Matrix.one_apply]
    split_ifs
    · exact (Good (Eb a) p G).one_mem
    · exact (Good (Eb a) p G).zero_mem
  · show (Matrix.fromCols 1 _ : Matrix _ _ _) i (Sum.inr j) ∈ _
    simp only [Matrix.fromCols_apply_inr]
    exact subring_mul_mem _ _ _ (subring_smul_mem _ _ (dinv_mem hT hnorm) _
      (subring_adj_mem _ _ hA)) hB i j

variable (ha T a0 bY bZ) in
/-- the matrix `Q` extended by zeros -/
def Qfull : Matrix (Fin ℓ ⊕ Fin m') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p)) :=
  Matrix.fromBlocks 0 0 0 (QPi ha T a0 bY bZ)

include hnorm in
lemma MP_decomp : MP ha T a0 bY bZ = Matrix.fromRows (APi ha T a0 bY bZ) (CPi ha T a0 bY bZ) *
      WPi ha T a0 bY bZ + Qfull ha T a0 bY bZ := by
  have := schur_decomp (APi ha T a0 bY bZ) (BPi ha T a0 bY bZ) (CPi ha T a0 bY bZ)
    (DPi ha T a0 bY bZ) (dinv ha T a0 bY bZ) (dPi_mul_dinv hnorm)
  rw [Matrix.fromBlocks_toBlocks] at this
  exact this


include hnorm in
lemma coeff_decomp (x : ∀ i, G i) (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n') :
    sqfreeCoeff Finset.univ (MP ha T a0 bY bZ s t x) =
      ∑ r : Fin ℓ, ∑ I ∈ (Finset.univ : Finset (Fin (a - 2))).powerset,
        sqfreeCoeff I (MP ha T a0 bY bZ s (Sum.inl r) x) *
          sqfreeCoeff (Finset.univ \ I) (WPi ha T a0 bY bZ r t x) +
      sqfreeCoeff Finset.univ (Qfull ha T a0 bY bZ s t x) := by
  have h := congrArg (fun M => sqfreeCoeff Finset.univ (M s t x)) (MP_decomp (hnorm := hnorm))
  simp only [Matrix.add_apply, Matrix.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
    map_add, map_sum, sqfreeCoeff_mul] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have : Matrix.fromRows (APi ha T a0 bY bZ) (CPi ha T a0 bY bZ) s r =
      MP ha T a0 bY bZ s (Sum.inl r) := by rcases s with s | s <;> rfl
  rw [this]

end Main



section PRank

lemma partitionRankLE_of_sum {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] {κ : Type*} [Fintype κ] (I : κ → Finset ι)
    (β γ : κ → (∀ i, G i) → ZMod p)
    (h : ∀ j, (I j).Nonempty ∧ (I j)ᶜ.Nonempty ∧ IsFormOn p (I j) (β j) ∧
      IsFormOn p (I j)ᶜ (γ j)) (α : (∀ i, G i) → ZMod p)
    (hα : ∀ x, α x = ∑ j, β j x * γ j x) : PartitionRankLE p α (Fintype.card κ) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  refine ⟨Fintype.card κ, le_rfl, fun j => I (e.symm j), fun j => β (e.symm j),
    fun j => γ (e.symm j), fun j => h _, fun x => ?_⟩
  rw [hα x]
  exact (Fintype.sum_equiv e.symm _ _ (fun j => rfl)).symm

end PRank

lemma sum4_comm {M : Type*} [AddCommMonoid M] {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d
      = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact Finset.sum_comm

section SDef

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {ℓ m' n' : ℕ} (ha : 2 ≤ a) (T : (∀ i, G i) → ZMod p)
  (a0 : ∀ i, G i) (bY : Module.Basis (Fin ℓ ⊕ Fin m') (ZMod p) (G (yIdx ha)))
  (bZ : Module.Basis (Fin ℓ ⊕ Fin n') (ZMod p) (G (zIdx ha)))

/-- the base-coordinate coefficient of the form `S` -/
def qf (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n') (x : ∀ i, G i) : ZMod p :=
  sqfreeCoeff Finset.univ (Qfull ha T a0 bY bZ s t x)

/-- the form `S` of the proposition -/
def Sdef (x : ∀ i, G i) : ZMod p :=
  ∑ s, ∑ t, bY.repr (x (yIdx ha)) s * bZ.repr (x (zIdx ha)) t * qf ha T a0 bY bZ s t x

variable {ha T a0 bY bZ}
variable (hT : IsFormOn p Finset.univ T)
  (hnorm : ∀ s t, ev ha T a0 (bY s) (bZ t) =
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
      (Fin ℓ ⊕ Fin n') (ZMod p)) s t)

include hT hnorm in
lemma Qfull_mem : ∀ s t, Qfull ha T a0 bY bZ s t ∈ Good (Eb a) p G := by
  intro s t
  rcases s with s | s <;> rcases t with t | t
  · exact (Good (Eb a) p G).zero_mem
  · exact (Good (Eb a) p G).zero_mem
  · exact (Good (Eb a) p G).zero_mem
  · exact QPi_mem hT hnorm s t

include hT hnorm in
lemma qf_form (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n') :
    IsFormOn p ((Finset.univ : Finset (Fin (a - 2))).map (Eb a)) (qf ha T a0 bY bZ s t) :=
  Qfull_mem hT hnorm s t Finset.univ

include hT hnorm in
lemma Sdef_form : IsFormOn p Finset.univ (Sdef ha T a0 bY bZ) := by
  have key : ∀ s t, IsFormOn p Finset.univ (fun x : (∀ i, G i) =>
      bY.coord s (x (yIdx ha)) * bZ.coord t (x (zIdx ha)) * qf ha T a0 bY bZ s t x) := by
    intro s t
    have h1 := isFormOn_mul (Finset.disjoint_singleton.2 (yIdx_ne_zIdx ha))
      (isFormOn_coord (p := p) (yIdx ha) (bY.coord s))
      (isFormOn_coord (p := p) (zIdx ha) (bZ.coord t))
    have h2 := isFormOn_mul (disj_yz_base ha) h1 (qf_form hT hnorm s t)
    exact isFormOn_congr h2 (base_union ha) (fun _ => rfl)
  have := isFormOn_sum (Finset.univ : Finset (Fin ℓ ⊕ Fin m')) fun s _ =>
    isFormOn_sum (Finset.univ : Finset (Fin ℓ ⊕ Fin n')) fun t _ => key s t
  refine isFormOn_congr this rfl (fun x => ?_)
  simp [Sdef, Module.Basis.coord_apply]


/-- the left factor of the `(r, I)`-term -/
def betaT (r : Fin ℓ) (I : Finset (Fin (a - 2))) (x : ∀ i, G i) : ZMod p :=
  ∑ s, bY.coord s (x (yIdx ha)) * sqfreeCoeff I (MP ha T a0 bY bZ s (Sum.inl r) x)

/-- the right factor of the `(r, I)`-term -/
def gammaT (r : Fin ℓ) (I : Finset (Fin (a - 2))) (x : ∀ i, G i) : ZMod p :=
  ∑ t, bZ.coord t (x (zIdx ha)) * sqfreeCoeff (Finset.univ \ I) (WPi ha T a0 bY bZ r t x)

include hT hnorm in
lemma T_sub_S (x : ∀ i, G i) :
    T x - Sdef ha T a0 bY bZ x = ∑ r : Fin ℓ, ∑ I : Finset (Fin (a - 2)),
      betaT (ha := ha) (T := T) (a0 := a0) (bY := bY) (bZ := bZ) r I x *
        gammaT (ha := ha) (T := T) (a0 := a0) (bY := bY) (bZ := bZ) r I x := by
  have hev : ∀ s t, ev ha T x (bY s) (bZ t) =
      sqfreeCoeff Finset.univ (MP ha T a0 bY bZ s t x) := by
    intro s t
    rw [sqfreeCoeff_MP, pt_univ_eq_ev]
  have h1 : T x - Sdef ha T a0 bY bZ x = ∑ s, ∑ t, ∑ r : Fin ℓ, ∑ I : Finset (Fin (a - 2)),
      (bY.coord s (x (yIdx ha)) * sqfreeCoeff I (MP ha T a0 bY bZ s (Sum.inl r) x)) *
        (bZ.coord t (x (zIdx ha)) * sqfreeCoeff (Finset.univ \ I) (WPi ha T a0 bY bZ r t x)) := by
    rw [form_expand hT bY bZ x, Sdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hev, coeff_decomp hnorm]
    simp only [qf, Finset.powerset_univ, Module.Basis.coord_apply]
    rw [mul_add, add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [h1]
  simp only [betaT, gammaT, Finset.sum_mul_sum]
  exact sum4_comm _ _ _ _ _


include hT hnorm in
theorem prank_T_sub_S :
    PartitionRankLE p (fun x => T x - Sdef ha T a0 bY bZ x) (ℓ * 2 ^ (a - 2)) := by
  have hYnot : ∀ I : Finset (Fin (a - 2)), yIdx ha ∉ I.map (Eb a) := by
    intro I h
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
    exact Eb_ne_y ha j hj
  have hβ : ∀ (r : Fin ℓ) (I : Finset (Fin (a - 2))),
      IsFormOn p ({yIdx ha} ∪ I.map (Eb a))
        (betaT (ha := ha) (T := T) (a0 := a0) (bY := bY) (bZ := bZ) r I) := by
    intro r I
    refine isFormOn_sum _ fun s _ => ?_
    exact isFormOn_mul (Finset.disjoint_singleton_left.2 (hYnot I))
      (isFormOn_coord (p := p) (yIdx ha) (bY.coord s))
      (MP_mem ha T a0 bY bZ hT s (Sum.inl r) I)
  have hγ : ∀ (r : Fin ℓ) (I : Finset (Fin (a - 2))),
      IsFormOn p ({yIdx ha} ∪ I.map (Eb a))ᶜ
        (gammaT (ha := ha) (T := T) (a0 := a0) (bY := bY) (bZ := bZ) r I) := by
    intro r I
    rw [compl_eq ha I]
    have hZnot : zIdx ha ∉ ((Finset.univ : Finset (Fin (a - 2))) \ I).map (Eb a) := by
      intro h
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
      exact Eb_ne_z ha j hj
    refine isFormOn_sum _ fun t _ => ?_
    exact isFormOn_mul (Finset.disjoint_singleton_left.2 hZnot)
      (isFormOn_coord (p := p) (zIdx ha) (bZ.coord t))
      (WPi_mem hT hnorm r t (Finset.univ \ I))
  have hZ' : ∀ I : Finset (Fin (a - 2)), zIdx ha ∉ ({yIdx ha} ∪ I.map (Eb a) : Finset (Fin a)) := by
    intro I h
    rcases Finset.mem_union.1 h with h | h
    · exact yIdx_ne_zIdx ha (Finset.mem_singleton.1 h).symm
    · obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
      exact Eb_ne_z ha j hj
  have := partitionRankLE_of_sum (p := p) (G := G) (κ := Fin ℓ × Finset (Fin (a - 2)))
    (fun q => {yIdx ha} ∪ q.2.map (Eb a))
    (fun q => betaT (ha := ha) (T := T) (a0 := a0) (bY := bY) (bZ := bZ) q.1 q.2)
    (fun q => gammaT (ha := ha) (T := T) (a0 := a0) (bY := bY) (bZ := bZ) q.1 q.2)
    (fun q => ⟨⟨yIdx ha, by simp⟩, ⟨zIdx ha, Finset.mem_compl.2 (hZ' q.2)⟩, hβ q.1 q.2,
      hγ q.1 q.2⟩) (fun x => T x - Sdef ha T a0 bY bZ x) (fun x => by
        rw [T_sub_S hT hnorm x, Fintype.sum_prod_type])
  simpa [Fintype.card_prod, Fintype.card_finset] using this

end SDef



section SchurMap

variable {R S : Type*} [CommRing R] [CommRing S] {ℓ m' n' : ℕ}

lemma schurQ_map (φ : R →+* S) (A : Matrix (Fin ℓ) (Fin ℓ) R) (B : Matrix (Fin ℓ) (Fin n') R)
    (C : Matrix (Fin m') (Fin ℓ) R) (D : Matrix (Fin m') (Fin n') R) (d : R) :
    (schurQ A B C D d).map φ = schurQ (A.map φ) (B.map φ) (C.map φ) (D.map φ) (φ d) := by
  have hadj : A.adjugate.map φ = (A.map φ).adjugate := RingHom.map_adjugate φ A
  have hdet : φ A.det = (A.map φ).det := RingHom.map_det φ A
  have hm : (C * A.adjugate * B).map φ = C.map φ * (A.map φ).adjugate * B.map φ := by
    rw [Matrix.map_mul, Matrix.map_mul, hadj]
  ext i j
  have h2 := congrFun (congrFun hm i) j
  simp only [Matrix.map_apply] at h2
  simp only [schurQ, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul,
    map_sub, h2, hdet]

end SchurMap

section AffineEval

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {ha : 2 ≤ a}

/-- extension of `u : Fin (a-2) → F` by `0` to `Fin a` -/
def ext0 (u : Fin (a - 2) → ZMod p) (i : Fin a) : ZMod p :=
  if h : i.val < a - 2 then u ⟨i.val, h⟩ else 0

lemma ext0_Eb (u : Fin (a - 2) → ZMod p) (j : Fin (a - 2)) : ext0 u (Eb a j) = u j := by
  simp [ext0]

lemma pt_piecewise (a0 x : ∀ i, G i) (K : Finset (Fin (a - 2))) :
    pt a0 ((K.map (Eb a)).piecewise x a0) Finset.univ = pt a0 x K := by
  funext i
  by_cases hK : i ∈ K.map (Eb a)
  · have : i ∈ (Finset.univ : Finset (Fin (a - 2))).map (Eb a) := by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hK
      exact Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩
    simp [pt, hK, this]
  · by_cases hU : i ∈ (Finset.univ : Finset (Fin (a - 2))).map (Eb a) <;> simp [pt, hK, hU]

lemma matrix_aeval_eq (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T) (a0 x : ∀ i, G i)
    (y : G (yIdx ha)) (z : G (zIdx ha)) (u : Fin (a - 2) → ZMod p) :
    ∑ J : Finset (Fin (a - 2)), (∏ i ∈ J, u i) * ev ha T (pt a0 x J) y z =
      ev ha T (fun i => a0 i + ext0 u i • x i) y z := by
  have h := expand_form (Eb a) (isFormOn_ev ha hT a0 Finset.univ y z) a0 x (ext0 u)
  simp only [ext0_Eb, pt_piecewise] at h
  rw [pt_univ_eq_ev] at h
  exact h.symm

end AffineEval

section QEval

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {ℓ m' n' : ℕ} {ha : 2 ≤ a} {T : (∀ i, G i) → ZMod p}
  {a0 : ∀ i, G i} {bY : (Fin ℓ ⊕ Fin m') → G (yIdx ha)} {bZ : (Fin ℓ ⊕ Fin n') → G (zIdx ha)}

lemma QPi_eval (x : ∀ i, G i)
    (hA : MvPolynomial.constantCoeff (Lw ha T a0 bY bZ x).toBlocks₁₁.det ≠ 0) (i : Fin m')
    (j : Fin n') :
    QPi ha T a0 bY bZ i j x = (schurRat (Lw ha T a0 bY bZ x).toBlocks₁₁
      (Lw ha T a0 bY bZ x).toBlocks₁₂ (Lw ha T a0 bY bZ x).toBlocks₂₁
      (Lw ha T a0 bY bZ x).toBlocks₂₂ hA).series i j := by
  let ι : MvPolynomial (Fin (a - 2)) (ZMod p) →+* MvPowerSeries (Fin (a - 2)) (ZMod p) :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  let ψ : ((∀ i, G i) → MvPowerSeries (Fin (a - 2)) (ZMod p)) →+*
      MvPowerSeries (Fin (a - 2)) (ZMod p) :=
    Pi.evalRingHom (fun _ : (∀ i, G i) => MvPowerSeries (Fin (a - 2)) (ZMod p)) x
  set L := Lw ha T a0 bY bZ x with hL
  have hAm : (APi ha T a0 bY bZ).map ψ = L.toBlocks₁₁.map ι := rfl
  have hBm : (BPi ha T a0 bY bZ).map ψ = L.toBlocks₁₂.map ι := rfl
  have hCm : (CPi ha T a0 bY bZ).map ψ = L.toBlocks₂₁.map ι := rfl
  have hDm : (DPi ha T a0 bY bZ).map ψ = L.toBlocks₂₂.map ι := rfl
  have h1 := schurQ_map ψ (APi ha T a0 bY bZ) (BPi ha T a0 bY bZ) (CPi ha T a0 bY bZ)
    (DPi ha T a0 bY bZ) (dinv ha T a0 bY bZ)
  rw [hAm, hBm, hCm, hDm] at h1
  have hd : ψ (dinv ha T a0 bY bZ) = (ι L.toBlocks₁₁.det)⁻¹ := by
    show (dPi ha T a0 bY bZ x)⁻¹ = _
    have : dPi ha T a0 bY bZ x = ψ (dPi ha T a0 bY bZ) := rfl
    rw [this, dPi, RingHom.map_det]
    rw [RingHom.map_det ι]
    congr 2
  rw [hd] at h1
  have hnum := schurQ_map ι L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂ 1
  have h2 := congrFun (congrFun h1 i) j
  have h3 := congrFun (congrFun hnum i) j
  simp only [Matrix.map_apply] at h2 h3
  have : QPi ha T a0 bY bZ i j x = ψ (schurQ (APi ha T a0 bY bZ) (BPi ha T a0 bY bZ)
      (CPi ha T a0 bY bZ) (DPi ha T a0 bY bZ) (dinv ha T a0 bY bZ) i j) := rfl
  rw [this, h2]
  simp only [schurQ, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_one, one_mul] at h3 ⊢
  simp only [RatMat.series, schurRat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm]
  rw [← h3]
  rfl

end QEval

section RankS

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {ℓ m' n' : ℕ} {ha : 2 ≤ a} {T : (∀ i, G i) → ZMod p}
  {a0 : ∀ i, G i} {bY : Module.Basis (Fin ℓ ⊕ Fin m') (ZMod p) (G (yIdx ha))}
  {bZ : Module.Basis (Fin ℓ ⊕ Fin n') (ZMod p) (G (zIdx ha))}
  (hT : IsFormOn p Finset.univ T)
  (hnorm : ∀ s t, ev ha T a0 (bY s) (bZ t) =
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
      (Fin ℓ ⊕ Fin n') (ZMod p)) s t)

include hT hnorm in
lemma ev_Sdef (x : ∀ i, G i) (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n') :
    ev ha (Sdef ha T a0 bY bZ) x (bY s) (bZ t) = qf ha T a0 bY bZ s t x := by
  have hq : ∀ s' t', qf ha T a0 bY bZ s' t'
      (Function.update (Function.update x (yIdx ha) (bY s)) (zIdx ha) (bZ t)) =
      qf ha T a0 bY bZ s' t' x := by
    intro s' t'
    refine (qf_form hT hnorm s' t').1 _ _ (fun i hi => ?_)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    rw [Function.update_of_ne (Eb_ne_z ha j), Function.update_of_ne (Eb_ne_y ha j)]
  unfold ev Sdef
  simp only [hq, Function.update_self, Function.update_of_ne (yIdx_ne_zIdx ha),
    Module.Basis.repr_self, Finsupp.single_apply]
  simp


lemma rank_fromBlocks_zero_le {K : Type*} [Field K] {ℓ m' n' : ℕ}
    (D : Matrix (Fin m') (Fin n') K) :
    (Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) K) 0 0 D).rank ≤ D.rank := by
  have h : Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) K) 0 0 D =
      (Matrix.fromRows (0 : Matrix (Fin ℓ) (Fin m') K) (1 : Matrix (Fin m') (Fin m') K)) * D *
        (Matrix.fromCols (0 : Matrix (Fin n') (Fin ℓ) K) (1 : Matrix (Fin n') (Fin n') K)) := by
    rw [Matrix.fromRows_mul, Matrix.mul_fromCols]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)


include hT hnorm in
theorem fiberRank_S_le (hk : 1 ≤ a - 2) (hp : a - 2 < p) (hℓ : fiberRank p ha T a0 = ℓ)
    (x : ∀ i, G i)
    (hfib : ∀ u : Fin (a - 2) → ZMod p, fiberRank p ha T (fun i => a0 i + ext0 u i • x i) ≤ ℓ) :
    (fiberRank p ha (Sdef ha T a0 bY bZ) x : ℝ) ≤
      ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 2 - 1) * ℓ / ((p : ℝ) - ((a - 2 : ℕ) : ℝ)) := by
  classical
  set L := Lw ha T a0 bY bZ x with hLdef
  have hLb : Matrix.fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂ = L :=
    Matrix.fromBlocks_toBlocks L
  have hc0 : L.map MvPolynomial.constantCoeff =
      Matrix.of fun s t => ev ha T a0 (bY s) (bZ t) := by
    ext s t; simp [hLdef, constantCoeff_Lw]
  have hA : MvPolynomial.constantCoeff L.toBlocks₁₁.det ≠ 0 := by
    rw [RingHom.map_det]
    have : MvPolynomial.constantCoeff.mapMatrix L.toBlocks₁₁ = 1 := by
      ext s t
      have := congrFun (congrFun hc0 (Sum.inl s)) (Sum.inl t)
      simp only [Matrix.map_apply, Matrix.of_apply, hnorm] at this
      show MvPolynomial.constantCoeff (L (Sum.inl s) (Sum.inl t)) = _
      simpa [Matrix.one_apply] using this
    rw [this]; simp
  have hdeg : ∀ i j v, ((Matrix.fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁
      L.toBlocks₂₂) i j).degreeOf v ≤ 1 := by
    intro i j v
    rw [hLb]
    exact degreeOf_Lw ha T a0 bY bZ x i j v
  have hℓ' : ((Matrix.fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁
      L.toBlocks₂₂).map MvPolynomial.constantCoeff).rank = ℓ := by
    rw [hLb, hc0, ← fiberRank_eq_rank hT bY bZ a0]
    exact hℓ
  have hrk : ∀ a' ∈ (Finset.univ : Finset (ZMod p)), ∀ I : Finset (Fin (a - 2)), I.Nonempty →
      ((Matrix.fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂).map
        (MvPolynomial.aeval fun i => if i ∈ I then a' else (0 : ZMod p))).rank ≤ ℓ := by
    intro a' _ I _
    rw [hLb]
    have : L.map (MvPolynomial.aeval fun i => if i ∈ I then a' else (0 : ZMod p)) =
        Matrix.of fun s t => ev ha T (fun i => a0 i + ext0 (fun i => if i ∈ I then a' else (0 : ZMod p)) i • x i)
          (bY s) (bZ t) := by
      ext s t
      simp only [Matrix.map_apply, Matrix.of_apply, hLdef]
      rw [aeval_Lw, matrix_aeval_eq T hT a0 x]
    rw [this, ← fiberRank_eq_rank hT bY bZ]
    exact hfib _
  have hΔ : a - 2 < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]; exact hp
  have key := lem_schur_coefficient_proof (F := ZMod p) hk Finset.univ (Finset.mem_univ 0) hΔ
    L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂ hdeg hA hℓ' hrk
  have hcard : (((Finset.univ : Finset (ZMod p)).card : ℕ) : ℝ) = p := by
    rw [Finset.card_univ, ZMod.card]
  rw [hcard] at key
  rw [fiberRank_eq_rank (Sdef_form hT hnorm) bY bZ]
  have hmat : (Matrix.of fun s t => ev ha (Sdef ha T a0 bY bZ) x (bY s) (bZ t)) =
      Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0
        (((schurRat L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂ hA).coeffMat
          Finset.univ)) := by
    ext s t
    rw [Matrix.of_apply, ev_Sdef hT hnorm]
    rcases s with s | s <;> rcases t with t | t
    · simp [qf, Qfull]
    · simp [qf, Qfull]
    · simp [qf, Qfull]
    · simp only [qf, Qfull, Matrix.fromBlocks_apply₂₂, RatMat.coeffMat, Matrix.map_apply]
      rw [← QPi_eval x hA]
  rw [hmat]
  refine le_trans ?_ key
  exact Nat.cast_le.2 (rank_fromBlocks_zero_le _)

end RankS



lemma baseSet_eq_map (a : ℕ) :
    baseSet a = (Finset.univ : Finset (Fin (a - 2))).map (Eb a) := by
  ext i
  simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
  · rintro ⟨j, rfl⟩
    have := j.2
    simp only [Eb_val]
    omega

lemma baseSet_card (a : ℕ) : (baseSet a).card = a - 2 := by
  rw [baseSet_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Proposition `prop:relativeschur` (chenye.tex L444-L452), `k = d - 2 = a - 2`, `q = p > k`.
`β` is any upper bound for the ranks `rk M_T(x)`, `x ∈ Z(Γ)` (the paper takes the maximum; the
conclusions are monotone in `β`).  `Γ'` is again homogeneous (the proof of `lem:refine`
only produces equations on nonempty subsets of supports). -/
theorem prop_relativeschur_proof (a : ℕ) (ha : 3 ≤ a) (p : ℕ) [Fact p.Prime] (hp : a - 2 < p)
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T)
    {s : ℕ} (Γ : MixedLinearMap p G s) (hΓh : Γ.IsHomogeneous)
    (hΓ : ∀ j, Γ.supp j ⊆ baseSet a) (β : ℕ)
    (hβ : ∀ x ∈ Γ.zeroSet, fiberRank p (by omega) T x ≤ β) :
    ∃ (s' : ℕ) (Γ' : MixedLinearMap p G s') (S : (∀ i, G i) → ZMod p),
      IsFormOn p Finset.univ S ∧ Γ'.IsHomogeneous ∧ (∀ j, Γ'.supp j ⊆ baseSet a) ∧
      Γ'.zeroSet ⊆ Γ.zeroSet ∧ s' ≤ (2 ^ (a - 2) - 1) * s ∧
      PartitionRankLE p (fun x => T x - S x) (2 ^ (a - 2) * β) ∧
      ∀ x ∈ Γ'.zeroSet, (fiberRank p (by omega) S x : ℝ) ≤
        ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β / ((p : ℝ) - ((a - 2 : ℕ) : ℝ)) := by
  classical
  have ha2 : 2 ≤ a := by omega
  by_cases hne : Γ.zeroSet.Nonempty
  · -- choose a point of maximal fiber rank
    obtain ⟨a0, ha0Z, hmax⟩ : ∃ a0 ∈ Γ.zeroSet, ∀ x ∈ Γ.zeroSet,
        fiberRank p ha2 T x ≤ fiberRank p ha2 T a0 := by
      have hbdd : BddAbove ((fun x => fiberRank p ha2 T x) '' Γ.zeroSet) :=
        ⟨β, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx⟩
      obtain ⟨a0, ha0, h⟩ := Nat.sSup_mem (hne.image _) hbdd
      exact ⟨a0, ha0, fun x hx => le_trans (le_csSup hbdd ⟨x, hx, rfl⟩) h.ge⟩
    have : ∀ i, Finite (G i) := fun i => inferInstance
    have : FiniteDimensional (ZMod p) (G (yIdx ha2)) := Module.Finite.of_finite
    have : FiniteDimensional (ZMod p) (G (zIdx ha2)) := Module.Finite.of_finite
    obtain ⟨ℓ, m', n', bY, bZ, hℓeq, hB⟩ := exists_normal_form (bilin (ha := ha2) hT a0)
    have hnorm : ∀ s t, ev ha2 T a0 (bY s) (bZ t) =
        (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
          (Fin ℓ ⊕ Fin n') (ZMod p)) s t := fun s t => hB s t
    have hℓ : fiberRank p ha2 T a0 = ℓ := by
      rw [fiberRank_eq_finrank hT a0, hℓeq]
    have hℓβ : ℓ ≤ β := hℓ ▸ hβ a0 ha0Z
    obtain ⟨s', Γa, hs', hsupp, hhom, hsub, hprop⟩ :=
      lem_refine_proof p Γ (baseSet a) hΓ a0 ha0Z
    refine ⟨s', Γa, Sdef ha2 T a0 bY bZ, Sdef_form hT hnorm, hhom hΓh, hsupp, hsub, ?_, ?_, ?_⟩
    · rw [baseSet_card] at hs'; exact hs'
    · refine (prank_T_sub_S hT hnorm).mono ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hℓβ
    · intro x hx
      have hfib : ∀ u : Fin (a - 2) → ZMod p,
          fiberRank p ha2 T (fun i => a0 i + ext0 u i • x i) ≤ ℓ := by
        intro u
        have hcZ := hprop x hx (fun i => a0 i + ext0 u i • x i) (fun i _ =>
          Submodule.mem_span_pair.2 ⟨1, ext0 u i, by simp⟩)
        rw [← hℓ]
        exact hmax _ hcZ
      have hk : 1 ≤ a - 2 := by omega
      have key := fiberRank_S_le hT hnorm hk hp hℓ x hfib
      refine key.trans ?_
      have hpos : (0 : ℝ) < (p : ℝ) - ((a - 2 : ℕ) : ℝ) := by
        have : ((a - 2 : ℕ) : ℝ) < p := by exact_mod_cast hp
        linarith
      have h3 : a - 2 - 1 = a - 3 := by omega
      rw [h3]
      apply div_le_div_of_nonneg_right _ hpos.le
      have : (ℓ : ℝ) ≤ β := by exact_mod_cast hℓβ
      have h0 : (0 : ℝ) ≤ ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) := by positivity
      exact mul_le_mul_of_nonneg_left this h0
  · -- no point in the variety: take `S = T`
    rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨s, Γ, T, hT, hΓh, hΓ, subset_rfl, ?_, ?_, ?_⟩
    · have h2 : 2 ≤ 2 ^ (a - 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.le_mul_of_pos_left s (by omega)
    · have : PartitionRankLE p (fun x => T x - T x) 0 := by
        rw [partitionRankLE_zero_iff]; intro x; simp
      exact this.mono (Nat.zero_le _)
    · intro x hx
      rw [hne] at hx
      exact absurd hx (Set.notMem_empty x)



end RestrictedKAP.PIT.ChenYe.Schur2
