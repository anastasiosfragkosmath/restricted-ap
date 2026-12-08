module

public import RestrictedAPInverse.Rank.ConvMass
public import RestrictedAPInverse.Rank.TypeTransport
public import RestrictedAPInverse.Rank.Bohr
public import RestrictedAPInverse.Rank.ColumnsMain

/-!
# Applying `BohrApproxSim`, `Inner` and `Columns` to maps that ignore some coordinates

Preparation for the step `l-1 → l` of `Conv` ([LukaRank] L612-L648), where the three theorems are applied to maps on
`G_{[k] ∖ {l}}` and `G_{[k] ∖ {l-1}}`, written here as multiaffine functions of the full point that ignore the removed
coordinates (`AgreeOn J f`: `f` depends only on the coordinates in `J`).

For `J : Finset ι` and `e : Fin m ≃ ↥J`, `restr e` restricts a point of `G_ι` to the coordinates `e a`, and `subPt e` extends by
`0`. Transport lemmas: `restr_update_e`, `subPt_update`, `isMultiaffine_comp_restr`, `isMultiaffine_comp_subPt`, and averaging
(`expect_restr`, `card_filter_restr_le`: densities are preserved).

* `bohrSim_ignoring` (`BohrApproxSim` on `G_J`), `innerWith_ignoring` (`Inner(j+1)` on `G_J`, `|J| = j + 1`),
  `columnsWith_ignoring` (`Columns(j+1)` on `G_J`, the columns in direction `d = e (last j)`; the layer map ignores `J ∖ {d}`).
  `Columns` is stated through `ColumnsWith`, the body of `ColumnsInv`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Kit

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
  {J : Finset ι} {m : ℕ} (e : Fin m ≃ ↥J)

/-- The point of `G_ι` with the given coordinates `y_a` at `e a` and `0` elsewhere. -/
def subPt (y : ∀ a : Fin m, G (e a).val) : ∀ i, G i :=
  fun i => if h : i ∈ J then (Equiv.piCongrLeft (fun s : ↥J => G s.val) e y) ⟨i, h⟩ else 0

/-- The restriction to the coordinates `e a`. -/
def restr (x : ∀ i, G i) : ∀ a : Fin m, G (e a).val := fun a => x (e a).val

lemma subPt_apply_e (y : ∀ a : Fin m, G (e a).val) (a : Fin m) : subPt e y (e a).val = y a := by
  have hmem : (e a).val ∈ J := (e a).2
  simp only [subPt, dif_pos hmem]
  exact Equiv.piCongrLeft_apply_apply (fun s : ↥J => G s.val) e y a

lemma subPt_apply_of_notMem (y : ∀ a : Fin m, G (e a).val) {i : ι} (hi : i ∉ J) : subPt e y i = 0 := by
  simp only [subPt, dif_neg hi]

lemma restr_subPt (y : ∀ a : Fin m, G (e a).val) : restr e (subPt e y) = y :=
  funext fun a => subPt_apply_e e y a

lemma subPt_restr (x : ∀ i, G i) {i : ι} (hi : i ∈ J) : subPt e (restr e x) i = x i := by
  obtain ⟨a, ha⟩ := e.surjective ⟨i, hi⟩
  have : i = (e a).val := by rw [ha]
  subst this
  exact subPt_apply_e e (restr e x) a

lemma restr_update_e (x : ∀ i, G i) (a : Fin m) (v : G (e a).val) :
    restr e (Function.update x (e a).val v) = Function.update (restr e x) a v := by
  funext a'
  by_cases hii : a' = a
  · subst hii; simp [restr]
  · show Function.update x (e a).val v (e a').val = Function.update (restr e x) a v a'
    rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (e.injective (Subtype.ext h)))]
    rfl

lemma restr_update_of_notMem (x : ∀ i, G i) {i : ι} (hi : i ∉ J) (v : G i) :
    restr e (Function.update x i v) = restr e x := by
  funext a
  simp only [restr]
  exact Function.update_of_ne (fun h => hi (by rw [← h]; exact (e a).2)) v x

lemma subPt_update (y : ∀ a : Fin m, G (e a).val) (a : Fin m) (v : G (e a).val) :
    subPt e (Function.update y a v) = Function.update (subPt e y) (e a).val v := by
  funext t
  by_cases ht : t ∈ J
  · obtain ⟨a', ha'⟩ := e.surjective ⟨t, ht⟩
    have : t = (e a').val := by rw [ha']
    subst this
    rw [subPt_apply_e]
    by_cases hii : a' = a
    · subst hii; simp
    · rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (e.injective (Subtype.ext h))),
        subPt_apply_e]
  · rw [subPt_apply_of_notMem e _ ht, Function.update_of_ne (fun h => ht (by rw [h]; exact (e a).2)),
      subPt_apply_of_notMem e _ ht]

/-- The splitting `G_ι ≃ G_J × G_{ι ∖ J}`. -/
def splitEquiv : (∀ i, G i) ≃ (∀ a : Fin m, G (e a).val) × (∀ i : {i // i ∉ J}, G i) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) G).trans
    ((Equiv.piCongrLeft (fun s : ↥J => G s.val) e).symm.prodCongr (Equiv.refl _))

lemma splitEquiv_fst (x : ∀ i, G i) : (splitEquiv e x).1 = restr e x := by
  funext a
  simp [splitEquiv, restr, Equiv.piCongrLeft_symm_apply]

/-- Averaging a function of the restriction. -/
lemma expect_restr {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V] (g : (∀ a : Fin m, G (e a).val) → V) :
    𝔼 x : (∀ i, G i), g (restr e x) = 𝔼 y : (∀ a : Fin m, G (e a).val), g y := by
  have h1 := Fintype.expect_equiv (splitEquiv e) (fun x => g (restr e x)) (fun z => g z.1)
    (fun x => by simp [splitEquiv_fst])
  rw [h1, expect_prod_univ_gen]
  simp [Finset.expect_const]

/-- `f` depends only on the coordinates in `J`. -/
def AgreeOn {V : Type*} (J : Finset ι) (f : (∀ i, G i) → V) : Prop :=
  ∀ x y : (∀ i, G i), (∀ i ∈ J, x i = y i) → f x = f y

lemma agreeOn_comp_restr {V : Type*} (g : (∀ a : Fin m, G (e a).val) → V) :
    AgreeOn J (fun x => g (restr e x)) :=
  fun x y h => congrArg g (funext fun a => h (e a).val (e a).2)

lemma agreeOn_apply_subPt {V : Type*} {f : (∀ i, G i) → V} (hf : AgreeOn J f) (x : ∀ i, G i) :
    f (subPt e (restr e x)) = f x :=
  hf _ _ fun i hi => subPt_restr e x hi

/-- Counting along the restriction. -/
lemma card_filter_restr (pr : (∀ a : Fin m, G (e a).val) → Prop) :
    ((Finset.univ.filter fun x : (∀ i, G i) => pr (restr e x)).card : ℝ) / Fintype.card (∀ i, G i) =
      ((Finset.univ.filter pr).card : ℝ) / Fintype.card (∀ a : Fin m, G (e a).val) := by
  have h := expect_restr e (fun y => if pr y then (1 : ℝ) else 0)
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ] at h
  simpa using h

lemma card_filter_restr_le (pr : (∀ a : Fin m, G (e a).val) → Prop) {ε : ℝ}
    (h : ((Finset.univ.filter pr).card : ℝ) ≤ ε * Fintype.card (∀ a : Fin m, G (e a).val)) :
    ((Finset.univ.filter fun x : (∀ i, G i) => pr (restr e x)).card : ℝ) ≤ ε * Fintype.card (∀ i, G i) := by
  have h1 := card_filter_restr e pr
  have hN : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card (∀ a : Fin m, G (e a).val) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff hN.ne' hM.ne'] at h1
  have : ((Finset.univ.filter fun x : (∀ i, G i) => pr (restr e x)).card : ℝ) *
      Fintype.card (∀ a : Fin m, G (e a).val) ≤
      ε * Fintype.card (∀ i, G i) * Fintype.card (∀ a : Fin m, G (e a).val) := by
    rw [h1]
    calc ((Finset.univ.filter pr).card : ℝ) * Fintype.card (∀ i, G i) ≤
        (ε * Fintype.card (∀ a : Fin m, G (e a).val)) * Fintype.card (∀ i, G i) :=
          mul_le_mul_of_nonneg_right h hN.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hM

lemma isMultiaffine_comp_restr {V : Type*} [AddCommGroup V] {f : (∀ a : Fin m, G (e a).val) → V}
    (hf : IsMultiaffine f) : IsMultiaffine (fun x => f (restr e x)) := by
  intro d x a b c
  by_cases hd : d ∈ J
  · obtain ⟨a₀, ha₀⟩ := e.surjective ⟨d, hd⟩
    have hd' : d = (e a₀).val := by rw [ha₀]
    subst hd'
    simp only [restr_update_e]
    exact hf a₀ (restr e x) a b c
  · simp only [restr_update_of_notMem e x hd]
    abel

lemma isMultiaffine_comp_subPt {V : Type*} [AddCommGroup V] {f : (∀ i, G i) → V} (hf : IsMultiaffine f) :
    IsMultiaffine (fun y : (∀ a : Fin m, G (e a).val) => f (subPt e y)) := by
  intro a y u v w
  simp only [subPt_update]
  exact hf (e a).val (subPt e y) u v w

end Kit

section Sim

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {J : Finset ι} {m : ℕ} {H : Type*} [AddCommGroup H] [Module (ZMod p) H]
  [Finite H]

/-- **`BohrApproxSim` on a sub-product** ([LukaRank] L303-L314, used at L621): for multiaffine maps depending only on the
coordinates in `J`, the approximating maps can be taken multiaffine and depending only on `J`. -/
theorem bohrSim_ignoring (e : Fin m ≃ ↥J) (r : ℕ) (A : Fin r → (∀ i, G i) → H) (hA : ∀ j, IsMultiaffine (A j))
    (hAg : ∀ j, AgreeOn J (A j)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ u : ℕ, (u : ℝ) < r + Real.logb p ε⁻¹ + 1 ∧ ∃ τ : Fin r → (∀ i, G i) → (Fin u → ZMod p),
      (∀ j, IsMultiaffine (τ j)) ∧ (∀ j, AgreeOn J (τ j)) ∧
      ∀ lam : Fin r → ZMod p,
        {x | ∑ j, lam j • A j x = 0} ⊆ {x | ∑ j, lam j • τ j x = 0} ∧
        ((Finset.univ.filter fun x : (∀ i, G i) => ∑ j, lam j • τ j x = 0 ∧ ∑ j, lam j • A j x ≠ 0).card : ℝ) ≤
          ε * Fintype.card (∀ i, G i) := by
  obtain ⟨u, hu, τ', hτ'ma, hτ'⟩ := bohrApproxSim (p := p) (G := fun a : Fin m => G (e a).val) r
    (fun j y => A j (subPt e y)) (fun j => isMultiaffine_comp_subPt e (hA j)) ε hε hε1
  refine ⟨u, hu, fun j x => τ' j (restr e x), fun j => isMultiaffine_comp_restr e (hτ'ma j),
    fun j => agreeOn_comp_restr e (τ' j), fun lam => ⟨fun x hx => ?_, ?_⟩⟩
  · have hx' : ∑ j, lam j • A j x = 0 := hx
    have h1 : ∑ j, lam j • A j (subPt e (restr e x)) = 0 := by
      simpa only [agreeOn_apply_subPt e (hAg _)] using hx'
    exact (hτ' lam).1 h1
  · have := card_filter_restr_le e (fun y : (∀ a : Fin m, G (e a).val) =>
      ∑ j, lam j • τ' j y = 0 ∧ ∑ j, lam j • A j (subPt e y) ≠ 0)
      (by convert (hτ' lam).2 using 3; ext y; simp)
    refine le_trans (le_of_eq ?_) this
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, agreeOn_apply_subPt e (hAg _)]

end Sim

section Inner

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {J : Finset ι}

/-- **`Inner` on a sub-product**: `InnerWith j C D` applied to multiaffine maps `B_j : G_ι → H` that depend only on the
`j + 1` coordinates of `J`; the layer map `φ` is multiaffine and depends only on `J`. -/
theorem innerWith_ignoring {j : ℕ} {Ci Di : ℝ} (hI : InnerWith j Ci Di) (e : Fin (j + 1) ≃ ↥J) (H : Type)
    [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (ε : ℝ) (hε : 0 < ε) (r : ℕ)
    (B : Fin r → (∀ i, G i) → H) (hB : ∀ j, IsMultiaffine (B j)) (hBg : ∀ j, AgreeOn J (B j)) :
    ∃ s : ℕ, (s : ℝ) ≤ Ci * ((r : ℝ) * Real.logb p (p / ε)) ^ Di ∧
      ∃ φ : (∀ i, G i) → Fin s → ZMod p, IsMultiaffine φ ∧ AgreeOn J φ ∧
        ∀ lam : Fin r → ZMod p, IntApprox φ {x | ∑ j, lam j • B j x = 0} ε := by
  obtain ⟨s, hs, β', hβ'ma, hint⟩ := hI p (fun a : Fin (j + 1) => G (e a).val) H ε hε r
    (fun j y => B j (subPt e y)) (fun j => isMultiaffine_comp_subPt e (hB j))
  refine ⟨s, hs, fun x => β' (restr e x), isMultiaffine_comp_restr e hβ'ma, agreeOn_comp_restr e β',
    fun lam => ?_⟩
  obtain ⟨L, hL1, hL2⟩ := hint lam
  refine ⟨L, fun x hx => ?_, ?_⟩
  · have h1 := hL1 (restr e x) hx
    have h2 : ∑ j, lam j • B j (subPt e (restr e x)) = 0 := h1
    show ∑ j, lam j • B j x = 0
    simpa only [agreeOn_apply_subPt e (hBg _)] using h2
  · have := card_filter_restr_le e (fun y : (∀ a : Fin (j + 1), G (e a).val) =>
      y ∈ {y | ∑ j, lam j • B j (subPt e y) = 0} ∧ β' y ∉ L) (by convert hL2 using 3; ext y; simp)
    refine le_trans (le_of_eq ?_) this
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, agreeOn_apply_subPt e (hBg _)]

end Inner

section Init

variable {j : ℕ} {G' : Fin (j + 1) → Type*} [∀ i, Fintype (G' i)] [∀ i, Nonempty (G' i)]

lemma expect_init (g : (∀ i : Fin j, G' i.castSucc) → ℝ) :
    𝔼 y : (∀ a : Fin (j + 1), G' a), g (Fin.init y) = 𝔼 y' : (∀ i : Fin j, G' i.castSucc), g y' := by
  have h1 := Fintype.expect_equiv (Fin.snocEquiv G')
    (fun z : G' (Fin.last j) × (∀ i : Fin j, G' i.castSucc) => g z.2)
    (fun y => g (Fin.init y)) (fun z => by simp)
  rw [← h1, expect_prod_univ_gen]
  simp [Finset.expect_const]

lemma card_filter_init_le (pr : (∀ i : Fin j, G' i.castSucc) → Prop) {ε : ℝ}
    (h : ((Finset.univ.filter pr).card : ℝ) ≤ ε * Fintype.card (∀ i : Fin j, G' i.castSucc)) :
    ((Finset.univ.filter fun y : (∀ a : Fin (j + 1), G' a) => pr (Fin.init y)).card : ℝ) ≤
      ε * Fintype.card (∀ a : Fin (j + 1), G' a) := by
  have h1 := expect_init (G' := G') (fun y' => if pr y' then (1 : ℝ) else 0)
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ] at h1
  have hN : (0 : ℝ) < Fintype.card (∀ a : Fin (j + 1), G' a) := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card (∀ i : Fin j, G' i.castSucc) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff hN.ne' hM.ne'] at h1
  have : ((Finset.univ.filter fun y : (∀ a : Fin (j + 1), G' a) => pr (Fin.init y)).card : ℝ) *
      Fintype.card (∀ i : Fin j, G' i.castSucc) ≤
      ε * Fintype.card (∀ a : Fin (j + 1), G' a) * Fintype.card (∀ i : Fin j, G' i.castSucc) := by
    rw [show ((Finset.univ.filter fun y : (∀ a : Fin (j + 1), G' a) => pr (Fin.init y)).card : ℝ) *
      Fintype.card (∀ i : Fin j, G' i.castSucc) = ((Finset.univ.filter pr).card : ℝ) *
        Fintype.card (∀ a : Fin (j + 1), G' a) by simpa using h1]
    calc ((Finset.univ.filter pr).card : ℝ) * Fintype.card (∀ a : Fin (j + 1), G' a) ≤
        (ε * Fintype.card (∀ i : Fin j, G' i.castSucc)) * Fintype.card (∀ a : Fin (j + 1), G' a) :=
          mul_le_mul_of_nonneg_right h hN.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hM

end Init

section ColumnsExt

/-- `Columns(j+1)` with the explicit constants `C, D` (the body of `ColumnsInv`). -/
def ColumnsWith (j : ℕ) (C D : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Fin (j + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (ε : ℝ), 0 < ε → ∀ (r : ℕ) (α : (∀ i, G i) → Fin r → ZMod p), IsMultiaffine α →
    ∀ S : Set (Fin r → ZMod p), ColumnsAt p G C D ε r α S

theorem columnsInv_iff (j : ℕ) : ColumnsInv j ↔ ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ColumnsWith j C D := Iff.rfl

lemma isMultiaffine_comp_init {j : ℕ} {G' : Fin (j + 1) → Type*} [∀ i, AddCommGroup (G' i)] {V : Type*}
    [AddCommGroup V] {f : (∀ i : Fin j, G' i.castSucc) → V} (hf : IsMultiaffine f) :
    IsMultiaffine (fun y : (∀ a : Fin (j + 1), G' a) => f (Fin.init y)) := by
  intro d x a b c
  rcases Fin.eq_castSucc_or_eq_last d with ⟨i, rfl⟩ | rfl
  · simp only [Fin.init_update_castSucc]
    exact hf i (Fin.init x) a b c
  · simp only [Fin.init_update_last]
    abel

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

lemma pull_int {J : Finset ι} {j : ℕ} (e : Fin (j + 1) ≃ ↥J) {s : ℕ}
    {β' : (∀ i : Fin j, G (e i.castSucc).val) → Fin s → ZMod p}
    {X : Set (∀ i, G i)} {X' : Set (∀ i : Fin j, G (e i.castSucc).val)} {ε : ℝ}
    (hX : ∀ x, x ∈ X ↔ Fin.init (restr e x) ∈ X') (h : IntApprox β' X' ε) :
    IntApprox (fun x => β' (Fin.init (restr e x))) X ε := by
  obtain ⟨L, hL1, hL2⟩ := h
  refine ⟨L, fun x hx => (hX x).2 (hL1 _ hx), ?_⟩
  have h3 := card_filter_init_le (G' := fun a : Fin (j + 1) => G (e a).val)
    (fun y' => y' ∈ X' ∧ β' y' ∉ L) (by convert hL2 using 3; ext y; simp)
  have h4 := card_filter_restr_le e (fun y => (fun y' => y' ∈ X' ∧ β' y' ∉ L) (Fin.init y)) h3
  have heq : (Finset.univ.filter fun x : (∀ i, G i) => x ∈ X ∧ β' (Fin.init (restr e x)) ∉ L) =
      Finset.univ.filter fun x : (∀ i, G i) => (fun y' => y' ∈ X' ∧ β' y' ∉ L) (Fin.init (restr e x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hX x]
  rw [heq]
  convert h4 using 3
  ext x
  simp

lemma pull_ext {J : Finset ι} {j : ℕ} (e : Fin (j + 1) ≃ ↥J) {s : ℕ}
    {β' : (∀ i : Fin j, G (e i.castSucc).val) → Fin s → ZMod p}
    {X : Set (∀ i, G i)} {X' : Set (∀ i : Fin j, G (e i.castSucc).val)} {ε : ℝ}
    (hX : ∀ x, x ∈ X ↔ Fin.init (restr e x) ∈ X') (h : ExtApprox β' X' ε) :
    ExtApprox (fun x => β' (Fin.init (restr e x))) X ε := by
  obtain ⟨L, hL1, hL2⟩ := h
  refine ⟨L, fun x hx => hL1 _ ((hX x).1 hx), ?_⟩
  have h3 := card_filter_init_le (G' := fun a : Fin (j + 1) => G (e a).val)
    (fun y' => β' y' ∈ L ∧ y' ∉ X') (by convert hL2 using 3; ext y; simp)
  have h4 := card_filter_restr_le e (fun y => (fun y' => β' y' ∈ L ∧ y' ∉ X') (Fin.init y)) h3
  have heq : (Finset.univ.filter fun x : (∀ i, G i) => β' (Fin.init (restr e x)) ∈ L ∧ x ∉ X) =
      Finset.univ.filter fun x : (∀ i, G i) => (fun y' => β' y' ∈ L ∧ y' ∉ X') (Fin.init (restr e x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hX x]
  rw [heq]
  convert h4 using 3
  ext x
  simp

lemma colX_iff {J : Finset ι} {j : ℕ} (e : Fin (j + 1) ≃ ↥J) {r : ℕ} (α : (∀ i, G i) → Fin r → ZMod p)
    (hαg : AgreeOn J α) (S : Set (Fin r → ZMod p)) (ε : ℝ) (x : ∀ i, G i) :
    (ε * Fintype.card (G (e (Fin.last j)).val) ≤
      ((Finset.univ.filter fun z : G (e (Fin.last j)).val =>
        α (Function.update x (e (Fin.last j)).val z) ∈ S).card : ℝ)) ↔
      Fin.init (restr e x) ∈ {x' : (∀ i : Fin j, G (e i.castSucc).val) |
        ε * Fintype.card (G (e (Fin.last j)).val) ≤ ((Finset.univ.filter fun y : G (e (Fin.last j)).val =>
          α (subPt e (Fin.snoc x' y)) ∈ S).card : ℝ)} := by
  have : ∀ z : G (e (Fin.last j)).val, α (Function.update x (e (Fin.last j)).val z) =
      α (subPt e (Fin.snoc (Fin.init (restr e x)) z)) := by
    intro z
    refine hαg _ _ fun i hi => ?_
    obtain ⟨a, ha⟩ := e.surjective ⟨i, hi⟩
    have hia : i = (e a).val := by rw [ha]
    subst hia
    have h1 : Fin.snoc (Fin.init (restr e x)) z = Function.update (restr e x) (Fin.last j) z := by
      have := Fin.update_snoc_last (α := fun a : Fin (j + 1) => G (e a).val) (p := Fin.init (restr e x))
        (x := restr e x (Fin.last j)) (z := z)
      rw [Fin.snoc_init_self] at this
      exact this.symm
    rw [h1, subPt_update]
    by_cases hal : a = Fin.last j
    · subst hal; simp
    · have hne : (e a).val ≠ (e (Fin.last j)).val := fun h => hal (e.injective (Subtype.ext h))
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact (subPt_restr e x (e a).2).symm
  simp only [Set.mem_ofPred_eq, this]

variable [∀ i, Module (ZMod p) (G i)]

/-- **`Columns` on a sub-product**: `ColumnsWith j C D` applied to multiaffine maps `α : G_ι → F^r` that depend only on the
`j + 1` coordinates of `J`, the last being the coordinate `d = e (last j)` of the columns; the layer map `δ` is multiaffine and
depends only on `J ∖ {d}`. -/
theorem columnsWith_ignoring {j : ℕ} {C D : ℝ} (hC : ColumnsWith j C D) {J : Finset ι} (e : Fin (j + 1) ≃ ↥J) {d : ι}
    (hd : (e (Fin.last j)).val = d) (ε : ℝ) (hε : 0 < ε) (r : ℕ) (α : (∀ i, G i) → Fin r → ZMod p)
    (hα : IsMultiaffine α) (hαg : AgreeOn J α) (S : Set (Fin r → ZMod p)) :
    ∃ w : ℕ, (w : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
      ∃ δ : (∀ i, G i) → Fin w → ZMod p, IsMultiaffine δ ∧ AgreeOn (J.erase d) δ ∧
        IntApprox δ {x | ε * Fintype.card (G d) ≤
          ((Finset.univ.filter fun z : G d => α (Function.update x d z) ∈ S).card : ℝ)} ε ∧
        ExtApprox δ {x | ε * Fintype.card (G d) ≤
          ((Finset.univ.filter fun z : G d => α (Function.update x d z) ∈ S).card : ℝ)} ε := by
  subst hd
  obtain ⟨w, hw, β', hβ'ma, hint, hext⟩ := hC p (fun a : Fin (j + 1) => G (e a).val) ε hε r
    (fun y => α (subPt e y)) (isMultiaffine_comp_subPt e hα) S
  have hag : AgreeOn (J.erase (e (Fin.last j)).val) (fun x : (∀ i, G i) => β' (Fin.init (restr e x))) := by
    intro x y hxy
    refine congrArg β' (funext fun i => ?_)
    refine hxy _ (Finset.mem_erase.2 ⟨fun h => ?_, (e i.castSucc).2⟩)
    exact absurd (e.injective (Subtype.ext h)) (Fin.castSucc_ne_last i)
  exact ⟨w, hw, fun x => β' (Fin.init (restr e x)),
    isMultiaffine_comp_restr e (isMultiaffine_comp_init hβ'ma), hag,
    pull_int e (fun x => colX_iff e α hαg S ε x) hint, pull_ext e (fun x => colX_iff e α hαg S ε x) hext⟩

end ColumnsExt

end RestrictedAPInverse.Rank
