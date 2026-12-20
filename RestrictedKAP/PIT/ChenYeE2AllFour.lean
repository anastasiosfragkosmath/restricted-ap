module

public import RestrictedKAP.PIT.ChenYeE2Kernel
public import RestrictedKAP.PIT.ChenYeE1a

/-!
# `prop_all` for `d ≥ 4` over an arbitrary finite field `F`

E-version of `ChenYeAllFour3` (Chen-Ye, arXiv 2611.30721, Prop `prop:all` (ii)); the proof is the
descending induction of the original, applying `lem_kernel_E` at each step.
-/

@[expose] public noncomputable section
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace RestrictedKAP.PIT.ChenYe.E

namespace A4

open RestrictedAPInverse RestrictedKAP.PIT.ChenYe RestrictedKAP.PIT.ChenYe.Partial
  RestrictedKAP.PIT.ChenYe.Small RestrictedKAP.PIT.ChenYe.E.K

lemma PRLE_zero_E {F : Type*} [Field F] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)] :
    PRLE F (fun _ : (∀ i, G i) => (0 : F)) 0 :=
  PRLE_zero (fun _ => rfl)

/-! ## Vocabulary -/

/-- the first `j` coordinates -/
def lowSet (a j : ℕ) : Finset (Fin a) := Finset.univ.filter fun i => i.val < j

/-- the coordinates of index `≥ j` -/
def highSet (a j : ℕ) : Finset (Fin a) := Finset.univ.filter fun i => j ≤ i.val

lemma lowSet_eq_kX (k l : ℕ) : lowSet (k + 1 + l) k = kX k l := rfl

lemma highSet_eq_kW (k l : ℕ) : highSet (k + 1 + l) (k + 1) = kW k l := rfl

lemma highSet_eq_insert (k l : ℕ) : highSet (k + 1 + l) k = insert (kY k l) (kW k l) := by
  ext i
  simp only [highSet, kW, kY, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

/-! ## Elementary tools -/

lemma exists_beta {X : Type*} [Fintype X] (Z : Set X) (f : X → ℝ) (mset : ℕ → Prop)
    (c bd : ℕ → ℝ) (hbd : ∀ m, mset m → 0 ≤ bd m)
    (h : ∀ m, mset m → ∀ x ∈ Z, c m * f x ≤ bd m) :
    ∃ β : ℝ, 0 ≤ β ∧ (∀ x ∈ Z, f x ≤ β) ∧ ∀ m, mset m → c m * β ≤ bd m := by
  classical
  by_cases hne : ∃ x, x ∈ Z
  · obtain ⟨x1, hx1⟩ := hne
    obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun x => x ∈ Z) f
      ⟨x1, by simpa using hx1⟩
    have hx0' : x0 ∈ Z := by simpa using hx0
    refine ⟨max (f x0) 0, le_max_right _ _, fun x hx => ?_, fun m hm => ?_⟩
    · exact (hmax x (by simpa using hx)).trans (le_max_left _ _)
    · rcases le_total (f x0) 0 with h0 | h0
      · rw [max_eq_right h0, mul_zero]; exact hbd m hm
      · rw [max_eq_left h0]; exact h m hm x0 hx0'
  · refine ⟨0, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim, fun m hm => ?_⟩
    rw [mul_zero]; exact hbd m hm

lemma num_step (M kk D E sj A β bd sub : ℝ) (hkk : 1 ≤ kk) (hM : 2 * kk ≤ M) (hD : 1 ≤ D)
    (hE : 0 ≤ E) (hsj0 : 0 ≤ sj) (hsjA : sj ≤ A) (hβ : 0 ≤ β) (hbd : M * M * β ≤ bd)
    (hsub : sub ≤ E * sj / (M - kk) + (1 + (D - 1) * (M - 1)) * β) :
    M * sub ≤ 2 * E * A + D * bd := by
  have hMk : 0 < M - kk := by linarith
  have hM0 : 0 ≤ M := by linarith
  have h1 : M * (E * sj / (M - kk)) ≤ 2 * E * sj := by
    rw [mul_div_assoc', div_le_iff₀ hMk]
    nlinarith [mul_nonneg (mul_nonneg hE hsj0) (by linarith : (0 : ℝ) ≤ M - 2 * kk)]
  have h2 : M * ((1 + (D - 1) * (M - 1)) * β) ≤ D * (M * M * β) := by
    have h3 : 1 + (D - 1) * (M - 1) ≤ D * M := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hM0 hβ)
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left hsub hM0
  have h6 := mul_le_mul_of_nonneg_left hsjA (by positivity : (0 : ℝ) ≤ 2 * E)
  have h7 := mul_le_mul_of_nonneg_left hbd (by linarith : (0 : ℝ) ≤ D)
  nlinarith

section Forms

variable {F : Type*} [Field F] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]

lemma eq_sliceLin' {i : ι} {f : (∀ i, G i) → F} (hf : IsFormOnE F {i} f) (x : ∀ j, G j) :
    f x = sliceLin hf (Finset.mem_singleton_self i) 0 (x i) := by
  refine hf.1 _ _ fun j hj => ?_
  rw [Finset.mem_singleton] at hj
  subst hj
  simp

lemma form_sub {I : Finset ι} {f : (∀ i, G i) → F} (hf : IsFormOnE F I f) {i : ι}
    (hi : i ∈ I) (x : ∀ j, G j) (u c : G i) :
    f (Function.update x i (u - c)) = f (Function.update x i u) - f (Function.update x i c) := by
  have := hf.2.1 i hi x (u - c) c
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma form_indep {I : Finset ι} {f : (∀ i, G i) → F} (hf : IsFormOnE F I f) {i : ι}
    (hi : i ∉ I) (x : ∀ j, G j) (u : G i) : f (Function.update x i u) = f x :=
  hf.1 _ _ fun j hj => Function.update_of_ne (fun e => hi (by rw [← e]; exact hj)) _ _

lemma isAffineOn_of_form {I J : Finset ι} {f : (∀ i, G i) → F} (hf : IsFormOnE F I f)
    (hIJ : I ⊆ J) : IsAffineOnE F J f := by
  refine ⟨fun x y h => hf.1 x y fun i hi => h i (hIJ hi), fun i _ => ⟨fun x b c d => ?_,
    fun x b v u => ?_⟩⟩
  · by_cases hi : i ∈ I
    · rw [form_sub hf hi, hf.2.1 i hi]
    · rw [form_indep hf hi, form_indep hf hi, form_indep hf hi, form_indep hf hi]; ring
  · by_cases hi : i ∈ I
    · rw [hf.2.1 i hi x b (u • v), hf.2.2 i hi x u v, hf.2.1 i hi x b v]; ring
    · rw [form_indep hf hi, form_indep hf hi, form_indep hf hi]; ring

end Forms

/-! ## Sub-biases over one and two coordinates; the base case -/

section Base

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]

lemma sb_empty {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (F) (G i)] [∀ i, Fintype (G i)]
    (T : (∀ i, G i) → F) (x : ∀ i, G i) : sb p ∅ T x = (psiE p F (T x)).re := by
  unfold sb
  simp

lemma sb_singleton {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (F) (G i)] [∀ i, Fintype (G i)]
    {T : (∀ i, G i) → F} (hT : IsFormOnE F Finset.univ T) (c : ι) (x : ∀ i, G i) :
    sb p {c} T x = if (∀ y : G c, T (Function.update x c y) = 0) then (1 : ℝ) else 0 := by
  rw [show ({c} : Finset ι) = insert c ∅ from (insert_empty_eq c).symm,
    sb_insert _ (Finset.notMem_empty c)]
  simp only [sb_empty]
  rw [← Complex.re_expect, expect_psiE_slice (p := p) hT (Finset.mem_univ c) x]
  split_ifs <;> simp

variable {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (F) (G i)] [∀ i, Fintype (G i)]

lemma yIdx_ne_zIdx (ha : 2 ≤ a) : yIdx ha ≠ zIdx ha := by
  simp only [yIdx, zIdx, ne_eq, Fin.ext_iff]
  omega

lemma density_fiber' (ha : 2 ≤ a) (T : (∀ i, G i) → F) (hT : IsFormOnE F Finset.univ T)
    (x : ∀ i, G i) :
    (𝔼 y : G (yIdx ha), if (∀ w : G (zIdx ha),
        T (Function.update (Function.update x (yIdx ha) y) (zIdx ha) w) = 0)
      then (1 : ℝ) else 0) = ((Fintype.card F : ℝ) ^ fiberRank F ha T x)⁻¹ := by
  classical
  have hne := yIdx_ne_zIdx ha
  let φ : G (yIdx ha) →ₗ[F] (G (zIdx ha) → F) :=
    LinearMap.pi fun w => sliceLin hT (Finset.mem_univ (yIdx ha)) (Function.update x (zIdx ha) w)
  have hφ : ∀ y w, φ y w = T (Function.update (Function.update x (yIdx ha) y) (zIdx ha) w) := by
    intro y w
    simp only [φ, LinearMap.pi_apply, sliceLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Function.update_comm hne]
  have hrank : fiberRank F ha T x = Module.finrank (F) (LinearMap.range φ) := by
    unfold fiberRank
    have : (Set.range fun y : G (yIdx ha) => fun z : G (zIdx ha) =>
        T (Function.update (Function.update x (yIdx ha) y) (zIdx ha) z))
        = (LinearMap.range φ : Set (G (zIdx ha) → F)) := by
      ext f
      simp only [SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, funext fun w => hφ y w⟩
      · rintro ⟨y, rfl⟩; exact ⟨y, (funext fun w => (hφ y w).symm)⟩
    rw [this, Submodule.span_eq]
  have hfilt : (Finset.univ.filter fun y : G (yIdx ha) => ∀ w : G (zIdx ha),
      T (Function.update (Function.update x (yIdx ha) y) (zIdx ha) w) = 0) =
        Finset.univ.filter fun y => y ∈ LinearMap.ker φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
    constructor
    · intro h; funext w; rw [hφ]; exact h w
    · intro h w; rw [← hφ, h]; rfl
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, hfilt]
  have h4 : (Finset.univ.filter fun y : G (yIdx ha) => y ∈ LinearMap.ker φ).card =
      Nat.card (LinearMap.ker φ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfin := LinearMap.finrank_range_add_finrank_ker φ
  have hc1 : Nat.card (LinearMap.ker φ) = Fintype.card F ^ Module.finrank (F) (LinearMap.ker φ) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  have hc2 : Nat.card (G (yIdx ha)) = Fintype.card F ^ Module.finrank (F) (G (yIdx ha)) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  have hp : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [h4, Finset.card_univ, ← Nat.card_eq_fintype_card, hc1, hc2, ← hfin, hrank]
  push_cast
  rw [pow_add]
  field_simp

lemma highSet_base (ha : 2 ≤ a) : highSet a (a - 2) = insert (yIdx ha) {zIdx ha} := by
  ext i
  simp only [highSet, yIdx, zIdx, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- `ar(T(x, ·, ·)) = rk M_T(x)` (only `≤` is needed). -/
lemma sub_le_fiber (ha : 2 ≤ a) (T : (∀ i, G i) → F) (hT : IsFormOnE F Finset.univ T)
    (x : ∀ i, G i) : subARankE p (highSet a (a - 2)) T x ≤ fiberRank F ha T x := by
  apply subARankE_le_of_le
  have hp : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [highSet_base ha, sb_insert _ (by simpa using yIdx_ne_zIdx ha)]
  simp only [sb_singleton hT]
  rw [density_fiber' ha T hT, Real.rpow_neg hp.le, Real.rpow_natCast]

end Base

/-! ## One step: `lem:kernel` applied to `Γ_j = Γ_j^0 ∪ L` -/

section KStep

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {k l : ℕ} {G : Fin (k + 1 + l) → Type}

theorem kstep [Fact p.Prime] [∀ i, AddCommGroup (G i)] [∀ i, Module (F) (G i)]
    [∀ i, Fintype (G i)] (hk : 1 ≤ k) (hl : 2 ≤ l) {s : ℕ} (Γ : MixedLinearMapE F G s)
    (hΓh : Γ.IsHomogeneous) (hΓ : ∀ j, Γ.supp j ⊆ lowSet (k + 1 + l) (k + 1))
    (T : (∀ i, G i) → F) (hT : IsFormOnE F Finset.univ T) (β : ℝ)
    (hβ : ∀ x ∈ Γ.zeroSet, subARankE p (kW k l) T x ≤ β) :
    ∃ (s' : ℕ) (Γ' : MixedLinearMapE F G s') (T' : (∀ i, G i) → F),
      s' ≤ (2 ^ k - 1) * s ∧ Γ'.IsHomogeneous ∧ (∀ j, Γ'.supp j ⊆ kX k l) ∧
      IsFormOnE F Finset.univ T' ∧
      PRLE F (fun x => T x - T' x) (2 ^ k * s) ∧
      ∀ s₀ : ℕ, k < s₀ → s₀ ≤ Fintype.card F → ∀ x ∈ Γ'.zeroSet,
        subARankE p (insert (kY k l) (kW k l)) T' x ≤
          k * 2 ^ (k - 1) * s / ((s₀ : ℝ) - k) + (1 + (2 ^ k - 1) * ((s₀ : ℝ) - 1)) * β := by
  classical
  let S0 := {c : Fin s // kY k l ∉ Γ.supp c}
  let e : Fin (Fintype.card S0) ≃ S0 := (Fintype.equivFin S0).symm
  let Γ0 : MixedLinearMapE F G (Fintype.card S0) :=
    ⟨fun c => Γ.supp (e c).1, fun c => Γ.comp (e c).1, fun c => Γ.isFormOn _⟩
  have hn0 : Fintype.card S0 ≤ s := by
    have := Fintype.card_subtype_le fun c : Fin s => kY k l ∉ Γ.supp c
    rwa [Fintype.card_fin] at this
  let Lc : Fin s → (∀ i, G i) → F := fun c =>
    if kY k l ∈ Γ.supp c then Γ.comp c else fun _ => 0
  have hLpos : ∀ c, kY k l ∈ Γ.supp c → Lc c = Γ.comp c := fun c h => by simp only [Lc, h, ite_true]
  have hLneg : ∀ c, kY k l ∉ Γ.supp c → Lc c = fun _ => 0 := fun c h => by simp only [Lc, h, ite_false]
  have hsub : ∀ c, Γ.supp c ⊆ insert (kY k l) (kX k l) := by
    intro c i hi
    have := hΓ c hi
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp only [kX, kY, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]
    omega
  have hΓ0h : Γ0.IsHomogeneous := fun c => hΓh _
  have hΓ0 : ∀ j, Γ0.supp j ⊆ kX k l := by
    intro c i hi
    have h1 : i ∈ Γ.supp (e c).1 := hi
    have h2 := hsub _ h1
    rcases Finset.mem_insert.1 h2 with h3 | h3
    · exact absurd (h3 ▸ h1) (e c).2
    · exact h3
  have hLaff : ∀ c, IsAffineOnE F (insert (kY k l) (kX k l)) (Lc c) := by
    intro c
    by_cases h : kY k l ∈ Γ.supp c
    · rw [hLpos c h]; exact isAffineOn_of_form (Γ.isFormOn c) (hsub c)
    · rw [hLneg c h]
      exact ⟨fun _ _ _ => rfl, fun i _ => ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩⟩
  have hLlin : ∀ c (x : ∀ i, G i) (u v : G (kY k l)),
      Lc c (Function.update x (kY k l) (u + v)) =
        Lc c (Function.update x (kY k l) u) + Lc c (Function.update x (kY k l) v) := by
    intro c x u v
    by_cases h : kY k l ∈ Γ.supp c
    · rw [hLpos c h]; exact (Γ.isFormOn c).2.1 _ h x u v
    · rw [hLneg c h]; simp
  have hLsmul : ∀ c (x : ∀ i, G i) (r : F) (y : G (kY k l)),
      Lc c (Function.update x (kY k l) (r • y)) = r * Lc c (Function.update x (kY k l) y) := by
    intro c x r y
    by_cases h : kY k l ∈ Γ.supp c
    · rw [hLpos c h]; exact (Γ.isFormOn c).2.2 _ h x r y
    · rw [hLneg c h]; simp
  have hℓ : ∀ x ∈ Γ0.zeroSet, matRankE F (k := k) (l := l) Lc x ≤ s := by
    intro x _
    unfold matRankE
    exact (Submodule.finrank_le _).trans (by simp)
  have hβ' : ∀ x ∈ Γ0.zeroSet, ∀ y : G (kY k l),
      (∀ c, Lc c (Function.update x (kY k l) y) = 0) →
        subARankE p (kW k l) T (Function.update x (kY k l) y) ≤ β := by
    intro x hx y hy
    refine hβ _ fun c => ?_
    by_cases h : kY k l ∈ Γ.supp c
    · have := hy c
      rwa [hLpos c h] at this
    · rw [form_indep (Γ.isFormOn c) h]
      have := hx (e.symm ⟨c, h⟩)
      simpa [Γ0] using this
  obtain ⟨s', Γ', T', hs', hh', hsupp', -, hT', hpr', hbound⟩ :=
    K.lem_kernel_proof hk hl Γ0 hΓ0h hΓ0 Lc hLaff hLlin hLsmul T hT β s hℓ hβ'
  exact ⟨s', Γ', T', hs'.trans (Nat.mul_le_mul_left _ hn0), hh', hsupp', hT', hpr', hbound⟩

end KStep

/-! ## The inductive claim -/

/-- The claim of the proof of `prop:all` at level `j`: a system `Γ'` on the first `j`
coordinates and a form `T'` with `|Γ'| + pr(T - T') ≤ A` and
`m^{2^{j-1}} ar(T'(x, ·)) ≤ bd m` on `Z(Γ')` for all admissible `m`. -/
def Claim (a : ℕ) (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → F) (j : ℕ) (A : ℝ) (bd : ℕ → ℝ)
    (mset : ℕ → Prop) : Prop :=
  ∃ (s' : ℕ) (Γ' : MixedLinearMapE F G s') (T' : (∀ i, G i) → F) (r : ℕ),
    Γ'.IsHomogeneous ∧ (∀ c, Γ'.supp c ⊆ lowSet a j) ∧ IsFormOnE F Finset.univ T' ∧
    PRLE F (fun x => T x - T' x) r ∧ (s' : ℝ) + r ≤ A ∧
    ∀ m, mset m → ∀ x ∈ Γ'.zeroSet,
      (m : ℝ) ^ (2 ^ (j - 1)) * subARankE p (highSet a j) T' x ≤ bd m

lemma Claim.mono {a p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {G : Fin a → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]
    [∀ i, Fintype (G i)] {T : (∀ i, G i) → F} {j : ℕ} {A A' : ℝ} {bd bd' : ℕ → ℝ}
    {mset : ℕ → Prop} (h : Claim a p F G T j A bd mset) (hA : A ≤ A')
    (hbd : ∀ m, mset m → bd m ≤ bd' m) : Claim a p F G T j A' bd' mset := by
  obtain ⟨s', Γ', T', r, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s', Γ', T', r, h1, h2, h3, h4, h5.trans hA,
    fun m hm x hx => (h6 m hm x hx).trans (hbd m hm)⟩

theorem step_k {p k l : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (hk : 1 ≤ k) (hl : 2 ≤ l)
    {G : Fin (k + 1 + l) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (F) (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → F) (A : ℝ) (bd : ℕ → ℝ) (mset : ℕ → Prop)
    (hm : ∀ m, mset m → 2 * k ≤ m ^ (2 ^ (k - 1)) ∧ m ^ (2 ^ (k - 1)) ≤ Fintype.card F ∧ 0 ≤ bd m)
    (h : Claim (k + 1 + l) p F G T (k + 1) A bd mset) :
    Claim (k + 1 + l) p F G T k (2 ^ (k + 1) * A)
      (fun m => k * 2 ^ k * A + 2 ^ k * bd m) mset := by
  obtain ⟨sj, Γj, Tj, r, hh, hsupp, hTj, hpr, hA, hb⟩ := h
  have hb' : ∀ m, mset m → ∀ x ∈ Γj.zeroSet,
      (m : ℝ) ^ (2 ^ k) * subARankE p (kW k l) Tj x ≤ bd m := fun m hmm x hx => hb m hmm x hx
  obtain ⟨β, hβ0, hβ1, hβ2⟩ := exists_beta Γj.zeroSet (fun x => subARankE p (kW k l) Tj x) mset
    (fun m => (m : ℝ) ^ (2 ^ k)) bd (fun m h => (hm m h).2.2) hb'
  obtain ⟨s', Γ', T', hs', hh', hsupp', hT', hpr', hbound⟩ :=
    kstep hk hl Γj hh hsupp Tj hTj β hβ1
  have hsj0 : (0 : ℝ) ≤ sj := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨s', Γ', T', r + 2 ^ k * sj, hh', hsupp', hT', ?_, ?_, ?_⟩
  · have e : (fun x => T x - T' x) = fun x => (T x - Tj x) + (Tj x - T' x) := by
      funext x; ring
    rw [e]
    exact PRLE_add hpr hpr'
  · have h1 : (s' : ℝ) ≤ 2 ^ k * sj := by
      exact_mod_cast hs'.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    push_cast
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 2 * 2 ^ k)
    nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 2 * 2 ^ k - 1)]
  · intro m hmm x hx
    obtain ⟨h2k, hMp, hbd⟩ := hm m hmm
    have hsub := hbound (m ^ (2 ^ (k - 1))) (by omega) hMp x hx
    rw [highSet_eq_insert]
    push_cast at hsub
    have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ]; ring
    have hMM : (m : ℝ) ^ (2 ^ (k - 1)) * (m : ℝ) ^ (2 ^ (k - 1)) = (m : ℝ) ^ (2 ^ k) := by
      rw [← pow_add, hpow]
    have hk2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ]; ring
    have hM : 2 * (k : ℝ) ≤ (m : ℝ) ^ (2 ^ (k - 1)) := by exact_mod_cast h2k
    have hkk : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmain := num_step ((m : ℝ) ^ (2 ^ (k - 1))) k (2 ^ k) (k * 2 ^ (k - 1)) sj A β (bd m)
      _ hkk hM hD (by positivity) hsj0 (by linarith) hβ0 (by rw [hMM]; exact hβ2 m hmm) hsub
    have e2 : (k : ℝ) * 2 ^ k * A = 2 * (k * 2 ^ (k - 1)) * A := by rw [hk2]; ring
    show (m : ℝ) ^ (2 ^ (k - 1)) * _ ≤ (k : ℝ) * 2 ^ k * A + 2 ^ k * bd m
    rw [e2]
    exact hmain

theorem step_cast (a k : ℕ) (hk : 1 ≤ k) (hka : k + 3 ≤ a) {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    {G : Fin a → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (F) (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → F) (A : ℝ) (bd : ℕ → ℝ) (mset : ℕ → Prop)
    (hm : ∀ m, mset m → 2 * k ≤ m ^ (2 ^ (k - 1)) ∧ m ^ (2 ^ (k - 1)) ≤ Fintype.card F ∧ 0 ≤ bd m)
    (h : Claim a p F G T (k + 1) A bd mset) :
    Claim a p F G T k (2 ^ (k + 1) * A) (fun m => k * 2 ^ k * A + 2 ^ k * bd m) mset := by
  obtain ⟨l, rfl⟩ : ∃ l, a = k + 1 + l := ⟨a - (k + 1), by omega⟩
  exact step_k hk (by omega) T A bd mset hm h

/-! ## The final step: projection onto `Z(Γ_1)` -/

section Final

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {a : ℕ} {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (F) (G i)] [∀ i, Fintype (G i)]

theorem final_step (ha : 3 ≤ a) (T : (∀ i, G i) → F)
    (hT : IsFormOnE F Finset.univ T) {s : ℕ} (Γ : MixedLinearMapE F G s) (hΓh : Γ.IsHomogeneous)
    (hΓ : ∀ j, Γ.supp j ⊆ lowSet a 1) (β : ℝ)
    (hβ : ∀ x ∈ Γ.zeroSet, subARankE p (highSet a 1) T x ≤ β) :
    ∃ T' : (∀ i, G i) → F, IsFormOnE F Finset.univ T' ∧
      PRLE F (fun x => T x - T' x) s ∧ arankE p F T' ≤ β := by
  classical
  let i0 : Fin a := ⟨0, by omega⟩
  have hbase : lowSet a 1 = {i0} := by
    ext i
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, i0]
    omega
  have hsupp : ∀ j, Γ.supp j = {i0} := fun j =>
    ((hΓh j).subset_singleton_iff).1 (hbase ▸ hΓ j)
  have hF : ∀ j, IsFormOnE F {i0} (Γ.comp j) := fun j => by
    have := Γ.isFormOn j
    rwa [hsupp j] at this
  let ℓ : Fin s → G i0 →ₗ[F] F := fun j =>
    sliceLin (hF j) (Finset.mem_singleton_self i0) 0
  have hcomp : ∀ j x, Γ.comp j x = ℓ j (x i0) := fun j x => eq_sliceLin' (hF j) x
  let Λ : G i0 →ₗ[F] (Fin s → F) := LinearMap.pi ℓ
  have hmem : ∀ x, x ∈ Γ.zeroSet ↔ Λ (x i0) = 0 := by
    intro x
    simp only [MixedLinearMapE.zeroSet, Set.mem_ofPred_eq, hcomp, funext_iff, Λ, LinearMap.pi_apply,
      Pi.zero_apply]
  let Λ' : G i0 →ₗ[F] LinearMap.range Λ := Λ.rangeRestrict
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective Λ' (LinearMap.range_rangeRestrict Λ)
  have hσ' : ∀ r, Λ' (σ r) = r := fun r => by
    simpa using LinearMap.congr_fun hσ r
  let Pm : G i0 →ₗ[F] G i0 := LinearMap.id - σ ∘ₗ Λ'
  have hPm : ∀ u, Pm u = u - σ (Λ' u) := fun u => rfl
  have hP : ∀ u, Λ (Pm u) = 0 := by
    intro u
    have h1 : Λ (σ (Λ' u)) = Λ u := by
      have := congrArg Subtype.val (hσ' (Λ' u))
      simpa [Λ'] using this
    rw [hPm, map_sub, h1, sub_self]
  let T' : (∀ i, G i) → F := fun x => T (Function.update x i0 (Pm (x i0)))
  have hT'upd : ∀ i : Fin a, i ≠ i0 → ∀ x v,
      T' (Function.update x i v) =
        T (Function.update (Function.update x i0 (Pm (x i0))) i v) := by
    intro i hi x v
    simp only [T']
    rw [Function.update_of_ne (Ne.symm hi), Function.update_comm (Ne.symm hi)]
  have hT'form : IsFormOnE F Finset.univ T' := by
    refine ⟨fun x y h => ?_, fun i _ x u v => ?_, fun i _ x c u => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      subst this; rfl
    · by_cases hi : i = i0
      · subst hi
        simp only [T', Function.update_self, Function.update_idem, map_add]
        exact hT.2.1 _ (Finset.mem_univ _) x (Pm u) (Pm v)
      · rw [hT'upd i hi, hT'upd i hi, hT'upd i hi]
        exact hT.2.1 i (Finset.mem_univ _) _ u v
    · by_cases hi : i = i0
      · subst hi
        simp only [T', Function.update_self, Function.update_idem, map_smul]
        exact hT.2.2 _ (Finset.mem_univ _) x c (Pm u)
      · rw [hT'upd i hi, hT'upd i hi]
        exact hT.2.2 i (Finset.mem_univ _) _ c u
  have hr : Module.finrank (F) (LinearMap.range Λ) ≤ s := by
    have := Submodule.finrank_le (LinearMap.range Λ)
    simpa using this
  let b := Module.finBasis (F) (LinearMap.range Λ)
  have hdec : ∀ u : G i0, σ (Λ' u) = ∑ k, b.coord k (Λ' u) • σ (b k) := by
    intro u
    have h := b.sum_repr (Λ' u)
    calc σ (Λ' u) = σ (∑ k, b.repr (Λ' u) k • b k) := by rw [h]
      _ = _ := by rw [map_sum]; simp
  have hnot : i0 ∉ highSet a 1 := by simp [highSet, i0]
  refine ⟨T', hT'form, ?_, ?_⟩
  · refine ⟨Module.finrank (F) (LinearMap.range Λ), hr, fun _ => {i0},
      fun k x => b.coord k (Λ' (x i0)), fun k x => T (Function.update x i0 (σ (b k))), ?_, ?_⟩
    · intro k
      have h01 : ∀ i : Fin a, i ∈ ({i0} : Finset (Fin a))ᶜ ↔ i ≠ i0 := by
        intro i; simp
      refine ⟨Finset.singleton_nonempty _,
        ⟨⟨1, by omega⟩, (h01 _).2 (by simp [Fin.ext_iff, i0])⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · intro x y h
        simp [h i0 (by simp)]
      · intro i hi x u c
        obtain rfl : i = i0 := by simpa using hi
        simp
      · intro i hi x c u
        obtain rfl : i = i0 := by simpa using hi
        simp
      · intro x y h
        refine hT.1 _ _ fun i _ => ?_
        by_cases hi : i = i0
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          exact h i ((h01 i).2 hi)
      · intro i hi x u c
        have hi' := (h01 i).1 hi
        have e : ∀ v, Function.update (Function.update x i v) i0 (σ (b k)) =
            Function.update (Function.update x i0 (σ (b k))) i v := fun v =>
          Function.update_comm hi' _ _ _
        simp only [e]
        exact hT.2.1 i (Finset.mem_univ _) _ u c
      · intro i hi x c u
        have hi' := (h01 i).1 hi
        have e : ∀ v, Function.update (Function.update x i v) i0 (σ (b k)) =
            Function.update (Function.update x i0 (σ (b k))) i v := fun v =>
          Function.update_comm hi' _ _ _
        simp only [e]
        exact hT.2.2 i (Finset.mem_univ _) _ c u
    · intro x
      have h1 := hT.2.1 i0 (Finset.mem_univ i0) x (Pm (x i0)) (σ (Λ' (x i0)))
      rw [show Pm (x i0) + σ (Λ' (x i0)) = x i0 by simp [hPm], Function.update_eq_self] at h1
      have h2 : T x - T' x = sliceLin hT (Finset.mem_univ i0) x (σ (Λ' (x i0))) := by
        show T x - T (Function.update x i0 (Pm (x i0))) =
          T (Function.update x i0 (σ (Λ' (x i0))))
        rw [h1]; ring
      change T x - T' x = _
      rw [h2, hdec]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
  · have hzero : ∀ (x : ∀ i, G i) (y : G i0), Function.update x i0 (Pm y) ∈ Γ.zeroSet :=
      fun x y => (hmem _).2 (by simpa using hP y)
    have hp1 : (1 : ℝ) < Fintype.card F := card_one_lt
    have hp0 : (0 : ℝ) < Fintype.card F := by linarith
    have hi0v : i0.val = 0 := rfl
    have hins : (Finset.univ : Finset (Fin a)) = insert i0 (highSet a 1) := by
      ext i
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert]
      by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · refine Or.inr ?_
        simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    have hcard : 2 ≤ (highSet a 1).card :=
      Finset.one_lt_card.2 ⟨⟨1, by omega⟩, by simp [highSet], ⟨2, by omega⟩, by simp [highSet],
        by simp [Fin.ext_iff]⟩
    have hpt : ∀ (w : ∀ i, G i) (y : G i0),
        T' ((highSet a 1).piecewise w (Function.update 0 i0 y)) =
          T ((highSet a 1).piecewise w (Function.update 0 i0 (Pm y))) := by
      intro w y
      have e1 : ((highSet a 1).piecewise w (Function.update 0 i0 y)) i0 = y := by
        simp [Finset.piecewise, hnot]
      simp only [T']
      rw [e1]
      congr 1
      funext i
      by_cases hi : i = i0
      · subst hi; simp [Finset.piecewise, hnot]
      · by_cases hJ : i ∈ highSet a 1 <;> simp [Finset.piecewise, hi, hJ]
    have hsb : ∀ y : G i0, sb p (highSet a 1) T' (Function.update 0 i0 y) =
        sb p (highSet a 1) T (Function.update 0 i0 (Pm y)) := by
      intro y
      unfold sb
      simp only [hpt]
    have h1 : sb p Finset.univ T' 0 =
        𝔼 y : G i0, sb p (highSet a 1) T' (Function.update 0 i0 y) := by
      rw [hins]
      exact sb_insert _ hnot T' 0
    have h2 : ∀ y : G i0, (Fintype.card F : ℝ) ^ (-β) ≤ sb p (highSet a 1) T' (Function.update 0 i0 y) := by
      intro y
      rw [hsb]
      exact le_sb_of_subARankE hcard hT _ β (hβ _ (hzero _ y))
    have hlow : (Fintype.card F : ℝ) ^ (-β) ≤ sb p Finset.univ T' 0 := by
      rw [h1]
      have h3 : (𝔼 _y : G i0, (Fintype.card F : ℝ) ^ (-β)) = (Fintype.card F : ℝ) ^ (-β) :=
        Finset.expect_const Finset.univ_nonempty _
      rw [← h3]
      exact Finset.expect_le_expect fun y _ => h2 y
    have hlog := Real.logb_le_logb_of_le hp1 (Real.rpow_pos_of_pos hp0 _) hlow
    rw [Real.logb_rpow hp0 hp1.ne'] at hlog
    rw [arankE_eq_sb T' 0]
    linarith

end Final

/-! ## The induction and the proposition -/

lemma pow_le_prime {p a m e : ℕ} (hm : 1 ≤ m) (he : e ≤ a - 4)
    (hm2 : (m : ℝ) ≤ (p : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4))) : m ^ (2 ^ e) ≤ p := by
  have h1 : m ^ (2 ^ e) ≤ m ^ (2 ^ (a - 4)) :=
    Nat.pow_le_pow_right hm (Nat.pow_le_pow_right (by norm_num) he)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have h2 : (m : ℝ) ^ (2 ^ (a - 4)) ≤ p := by
    calc (m : ℝ) ^ (2 ^ (a - 4)) ≤ ((p : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4))) ^ (2 ^ (a - 4)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm2 _
      _ = (p : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
          have : ((1 : ℝ) / 2) ^ (a - 4) * ((2 ^ (a - 4) : ℕ) : ℝ) = 1 := by
            push_cast
            rw [← mul_pow]; norm_num
          rw [this, Real.rpow_one]
  have h3 : m ^ (2 ^ (a - 4)) ≤ p := by exact_mod_cast h2
  exact h1.trans h3

theorem claim_all (a : ℕ) (ha : 4 ≤ a) (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] (G : Fin a → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Module (F) (G i)] [∀ i, Fintype (G i)]
    (T : (∀ i, G i) → F) (hT : IsFormOnE F Finset.univ T) {s : ℕ}
    (Γ : MixedLinearMapE F G s) (hΓh : Γ.IsHomogeneous) (hΓ : ∀ j, Γ.supp j ⊆ baseSet a)
    (t : ℝ) (ht : ∀ x ∈ Γ.zeroSet, (fiberRank F (by omega) T x : ℝ) ≤ t)
    (i : ℕ) (hi : i + 3 ≤ a) :
    Claim a p F G T (a - 2 - i) (((a : ℝ) * 2 ^ (a + 1)) ^ i * s)
      (fun m => ((a : ℝ) * 2 ^ (a + 1)) ^ i * (s + (m : ℝ) ^ (2 ^ (a - 3)) * t))
      (fun m => 2 * (a - 3) ≤ m ∧ (m : ℝ) ≤ (Fintype.card F : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4))) := by
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) (ht 0 (K.zero_mem_zeroSetE hΓh))
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hK1 : (1 : ℝ) ≤ (a : ℝ) * 2 ^ (a + 1) := by
    have : (1 : ℝ) ≤ 2 ^ (a + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hc1 : ∀ k : ℕ, k + 1 ≤ a → (2 : ℝ) ^ (k + 1) ≤ (a : ℝ) * 2 ^ (a + 1) := by
    intro k hk
    have h2k1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℝ) < 2 ^ (a + 1) := by positivity
    nlinarith
  have hc2 : ∀ k : ℕ, k + 1 ≤ a → (k : ℝ) * 2 ^ k + 2 ^ k ≤ (a : ℝ) * 2 ^ (a + 1) := by
    intro k hk
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    have hka : (k : ℝ) + 1 ≤ a := by exact_mod_cast hk
    have := mul_le_mul hka h2k h2pos.le (by linarith)
    linarith
  generalize (a : ℝ) * 2 ^ (a + 1) = K at hK1 hc1 hc2 ⊢
  induction i with
  | zero =>
    refine ⟨s, Γ, T, 0, hΓh, fun c j hj => ?_, hT, ?_, by simp, fun m _ x hx => ?_⟩
    · have := hΓ c hj
      simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simpa using PRLE_zero_E (F := F) (G := G)
    · have e : a - 2 - 1 = a - 3 := by omega
      simp only [Nat.sub_zero, e, pow_zero, one_mul]
      have h1 := (sub_le_fiber (p := p) (by omega : 2 ≤ a) T hT x).trans (ht x hx)
      have h2 : (0 : ℝ) ≤ (m : ℝ) ^ (2 ^ (a - 3)) := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2
      linarith
  | succ i ih =>
    have ih' := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, a - 2 - i = k + 1 := ⟨a - 3 - i, by omega⟩
    rw [hk] at ih'
    have hk1 : 1 ≤ k := by omega
    have hX : ∀ m : ℕ, (0 : ℝ) ≤ (m : ℝ) ^ (2 ^ (a - 3)) * t := fun m => by positivity
    have hKi : (0 : ℝ) ≤ K ^ i := by positivity
    have hstep := step_cast a k hk1 (by omega) T _ _ _ (fun m hm => ?_) ih'
    · have e : a - 2 - (i + 1) = k := by omega
      rw [e]
      have hc1' := hc1 k (by omega)
      have hc2' := hc2 k (by omega)
      refine hstep.mono ?_ fun m _ => ?_
      · rw [show K ^ (i + 1) = K * K ^ i from pow_succ' K i]
        have := mul_le_mul_of_nonneg_right hc1' (mul_nonneg hKi hs0)
        linarith
      · have hY := hX m
        have h5 : K ^ i * (s : ℝ) ≤ K ^ i * (s + (m : ℝ) ^ (2 ^ (a - 3)) * t) :=
          mul_le_mul_of_nonneg_left (by linarith) hKi
        have h6 := mul_le_mul_of_nonneg_right hc2'
          (mul_nonneg hKi (by linarith : (0 : ℝ) ≤ s + (m : ℝ) ^ (2 ^ (a - 3)) * t))
        have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (k : ℝ) * 2 ^ k)
        show (k : ℝ) * 2 ^ k * (K ^ i * s) +
          2 ^ k * (K ^ i * (s + (m : ℝ) ^ (2 ^ (a - 3)) * t)) ≤
            K ^ (i + 1) * (s + (m : ℝ) ^ (2 ^ (a - 3)) * t)
        rw [show K ^ (i + 1) = K * K ^ i from pow_succ' K i]
        nlinarith
    · obtain ⟨hm1, hm2⟩ := hm
      have hm0 : 1 ≤ m := by omega
      refine ⟨?_, pow_le_prime hm0 (by omega) hm2, ?_⟩
      · have : m ≤ m ^ (2 ^ (k - 1)) := Nat.le_self_pow (by positivity) m
        omega
      · have := hX m
        exact mul_nonneg hKi (by linarith)

theorem prop_all_ge_four_proof (a : ℕ) (ha : 4 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (F) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → F),
        IsFormOnE F Finset.univ T → ∀ {s : ℕ} (Γ : MixedLinearMapE F G s), Γ.IsHomogeneous →
          (∀ j, Γ.supp j ⊆ baseSet a) → ∀ t : ℝ,
          (∀ x ∈ Γ.zeroSet, (fiberRank F (by omega) T x : ℝ) ≤ t) →
          ∃ T' : (∀ i, G i) → F, IsFormOnE F Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C * s ∧ PRLE F (fun x => T x - T' x) r) ∧
            ∀ m : ℕ, 2 * (a - 3) ≤ m → (m : ℝ) ≤ (Fintype.card F : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4)) →
              arankE p F T' ≤ C * ((s : ℝ) / m + (m : ℝ) ^ (2 ^ (a - 3) - 1) * t) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hK1 : (1 : ℝ) ≤ (a : ℝ) * 2 ^ (a + 1) := by
    have : (1 : ℝ) ≤ 2 ^ (a + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨((a : ℝ) * 2 ^ (a + 1)) ^ (a - 3), pow_pos (by linarith) _, ?_⟩
  intro p _ F _ _ _ G _ _ _ T hT s Γ hΓh hΓ t ht
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) (ht 0 (K.zero_mem_zeroSetE hΓh))
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hcl := claim_all a ha p F G T hT Γ hΓh hΓ t ht (a - 3) (by omega)
  have e : a - 2 - (a - 3) = 1 := by omega
  rw [e] at hcl
  set C : ℝ := ((a : ℝ) * 2 ^ (a + 1)) ^ (a - 3) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨s1, Γ1, T1, r, hh, hsupp, hT1, hpr, hA, hb⟩ := hcl
  obtain ⟨β, -, hβ1, hβ2⟩ := exists_beta Γ1.zeroSet (fun x => subARankE p (highSet a 1) T1 x)
    (fun m => 2 * (a - 3) ≤ m ∧ (m : ℝ) ≤ (Fintype.card F : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4)))
    (fun m => (m : ℝ) ^ (2 ^ (1 - 1)))
    (fun m => C * (s + (m : ℝ) ^ (2 ^ (a - 3)) * t))
    (fun m _ => mul_nonneg hC0 (by positivity)) hb
  obtain ⟨T', hT', hpr', har⟩ := final_step (by omega) T1 hT1 Γ1 hh hsupp β hβ1
  refine ⟨T', hT', ⟨r + s1, ?_, ?_⟩, fun m hm1 hm2 => ?_⟩
  · push_cast; linarith
  · have e2 : (fun x => T x - T' x) = fun x => (T x - T1 x) + (T1 x - T' x) := by
      funext x; ring
    rw [e2]
    exact PRLE_add hpr hpr'
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 := hβ2 m ⟨hm1, hm2⟩
    simp only [Nat.sub_self, pow_zero, pow_one] at h1
    have hN : 2 ^ (a - 3) = (2 ^ (a - 3) - 1) + 1 := by
      have : 0 < 2 ^ (a - 3) := by positivity
      omega
    have h2 : C * (s + (m : ℝ) ^ (2 ^ (a - 3)) * t) =
        (m : ℝ) * (C * ((s : ℝ) / m + (m : ℝ) ^ (2 ^ (a - 3) - 1) * t)) := by
      conv_lhs => rw [hN, pow_succ]
      field_simp
    rw [h2] at h1
    exact har.trans (le_of_mul_le_mul_left h1 hm0)

end A4

alias prop_all_ge_four_E := A4.prop_all_ge_four_proof

end RestrictedKAP.PIT.ChenYe.E
