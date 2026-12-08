module

public import RestrictedAPInverse.Mil26F.Phase2LemmaGRankMain

/-!
# [Mil26] Phase 2 (`changecategorystep`), the one-shot construction: the varieties `Ṽ_x`

The new varieties, peeling and terminal step of `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1425).

For a grid `E = (e, f)` the variety `Ṽ_x` of the system `φ̃_x(y, h) = dot(φ_x(y), h)` is
`{ y : φ̃_x(y_S, e_{j(i)}, f_{j_h}) = 0 for all non-empty S ⊆ [k], j : [k] → [s], j_h ∈ [s] }`, a homogeneous
mixed-linear map (`Vmap`) with `|VIdx| ≤ 2^k s^{k+1}` components.

* `altForm_gen_of_mem`: linearity in `φ_x`: a common zero `y` of `Ṽ_{q_i}` makes `T_q = ∑ (-1)^i φ̃_{q_i}` vanish on the
  generators (so `⋂ Ṽ_{q_i} ⊆ Ṽ(T_q, E)` once the generators are expanded);
* `gridVan_of_gen`: a form vanishing on generator tuples vanishes on all coefficient tuples (`GridVan`, multilinear
  expansion), so `GridVan` (all combinations) is equivalent to the vanishing on the generators.

Deviation from the source argument: the index of a component records `j(i)` for every `i ∈ [k]` (also for `i ∈ S`, where it is unused),
so the codimension bound is `2^k s^{k+1}` instead of `2^k s^k`; only the polynomial degree changes.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Var

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]
  [Module (ZMod p) H] [Fintype H] {G₀ : Type} [AddCommGroup G₀]

/-- The index set of the components of `Ṽ_x`: a non-empty `S ⊆ [k]` and the generators `e_{i,j(i)}`, `f_{j_h}`. -/
abbrev VIdx (ι : Type) [DecidableEq ι] [Fintype ι] (s : ℕ) : Type :=
  {S : Finset ι // S.Nonempty} × (ι → Fin s) × Fin s

/-- The component `y ↦ φ̃_x(y_S, e_{j(i)}, f_{j_h})` of `Ṽ_x`. -/
def vcomp (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) (e : ∀ i, Fin s → G i) (f : Fin s → H) (x : G₀)
    (a : VIdx ι s) (y : ∀ i, G i) : ZMod p :=
  dot (φ x (a.1.1.piecewise y (fun i => e i (a.2.1 i)))) (f a.2.2)

lemma isFormOn_vcomp (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) (e : ∀ i, Fin s → G i)
    (f : Fin s → H) (x : G₀) (hφ : IsMultilinearOn Set.univ (φ x)) (a : VIdx ι s) :
    IsFormOn p a.1.1 (vcomp dot φ e f x a) := by
  refine ⟨fun y y' hy => ?_, fun i hi y u v => ?_⟩
  · unfold vcomp
    congr 3
    funext i
    by_cases hiS : i ∈ a.1.1
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hiS]; exact hy i hiS
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hiS]
  · unfold vcomp
    simp only [← Finset.update_piecewise_of_mem a.1.1 y _ hi]
    rw [← hφ i _ u v trivial trivial trivial, map_add, AddMonoidHom.add_apply]

/-- The variety `Ṽ_x` as a homogeneous mixed-linear map with `|VIdx|` components. -/
def Vmap (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) (hφ : ∀ x, IsMultilinearOn Set.univ (φ x))
    (e : ∀ i, Fin s → G i) (f : Fin s → H) (x : G₀) : MixedLinearMap p G (Fintype.card (VIdx ι s)) where
  supp m := ((Fintype.equivFin (VIdx ι s)).symm m).1.1
  comp m y := vcomp dot φ e f x ((Fintype.equivFin (VIdx ι s)).symm m) y
  isFormOn _ := isFormOn_vcomp dot φ e f x (hφ x) _

lemma Vmap_homogeneous (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) (e : ∀ i, Fin s → G i) (f : Fin s → H) (x : G₀) :
    (Vmap dot φ hφ e f x).IsHomogeneous :=
  fun m => ((Fintype.equivFin (VIdx ι s)).symm m).1.2

lemma mem_zeroSet_Vmap (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) (e : ∀ i, Fin s → G i) (f : Fin s → H) (x : G₀) (y : ∀ i, G i) :
    y ∈ (Vmap dot φ hφ e f x).zeroSet ↔ ∀ a : VIdx ι s, vcomp dot φ e f x a y = 0 := by
  constructor
  · intro h a
    have := h (Fintype.equivFin (VIdx ι s) a)
    simpa [Vmap] using this
  · intro h m
    exact h _

/-- The number of components is at most `2^k s^{k+1}`. -/
lemma card_VIdx_le : Fintype.card (VIdx ι s) ≤ 2 ^ Fintype.card ι * s ^ (Fintype.card ι + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h1 : Fintype.card {S : Finset ι // S.Nonempty} ≤ 2 ^ Fintype.card ι := by
    calc _ ≤ Fintype.card (Finset ι) := Fintype.card_subtype_le _
      _ = _ := Fintype.card_finset
  calc Fintype.card {S : Finset ι // S.Nonempty} * (s ^ Fintype.card ι * s)
      ≤ 2 ^ Fintype.card ι * (s ^ Fintype.card ι * s) := Nat.mul_le_mul_right _ h1
    _ = _ := by rw [pow_succ]

/-- The alternating sum form `T_q(y, h) = dot (∑ (-1)^i φ_{q_i}(y)) h` (`= ∑ (-1)^i φ̃_{q_i}`). -/
def altForm (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀) : Frm p G H :=
  fun y h => dot (altMap φ q y) h

lemma altForm_isFormOnD (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) {n : ℕ} (q : Fin n → G₀) :
    IsFormOnD p (∅ : Finset ι)ᶜ (altForm dot φ q) := by
  refine ⟨fun y y' hy h => ?_, fun i _ y a b h => ?_, fun y h h' => ?_⟩
  · have : y = y' := funext fun i => hy i (by simp)
    rw [this]
  · unfold altForm altMap
    have : ∀ t : Fin n, φ (q t) (Function.update y i (a + b)) =
        φ (q t) (Function.update y i a) + φ (q t) (Function.update y i b) := fun t =>
      (hφ (q t) i y a b trivial trivial trivial).symm
    simp only [this, smul_add, Finset.sum_add_distrib, map_add, AddMonoidHom.add_apply]
  · unfold altForm
    exact map_add _ _ _

lemma altForm_vcomp (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀)
    (e : ∀ i, Fin s → G i) (f : Fin s → H) (a : VIdx ι s) (y : ∀ i, G i) :
    altForm dot φ q (a.1.1.piecewise y (fun i => e i (a.2.1 i))) (f a.2.2) =
      ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • vcomp dot φ e f (q i) a y := by
  unfold altForm altMap vcomp
  simp only [map_sum, AddMonoidHom.finsetSum_apply, map_zsmul, AddMonoidHom.smul_apply]

/-- Common zero of the `Ṽ_{q_i}` gives vanishing of `T_q` on the generators. -/
lemma altForm_gen_of_mem (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) {n : ℕ} (q : Fin n → G₀) (e : ∀ i, Fin s → G i) (f : Fin s → H)
    (y : ∀ i, G i) (hy : ∀ i, y ∈ (Vmap dot φ hφ e f (q i)).zeroSet) (S : Finset ι) (hS : S.Nonempty)
    (j : ι → Fin s) (jh : Fin s) : altForm dot φ q (S.piecewise y (fun i => e i (j i))) (f jh) = 0 := by
  have := altForm_vcomp dot φ q e f (⟨S, hS⟩, j, jh) y
  simp only at this
  rw [this]
  exact Finset.sum_eq_zero fun i _ => by
    rw [(mem_zeroSet_Vmap dot φ hφ e f (q i) y).1 (hy i) (⟨S, hS⟩, j, jh), smul_zero]

lemma zmod_smul_map {M : Type} [AddCommGroup M] [Module (ZMod p) M] (g : M →+ ZMod p) (c : ZMod p) (x : M) :
    g (c • x) = c * g x := by
  have h1 : c • x = (c.val : ℕ) • x := by
    calc c • x = ((c.val : ℕ) : ZMod p) • x := by rw [ZMod.natCast_zmod_val]
      _ = _ := Nat.cast_smul_eq_nsmul _ _ _
  rw [h1, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- A form vanishing on the generator tuples vanishes on all coefficient tuples (multilinear expansion). -/
lemma gridVan_of_gen {T : Frm p G H} (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (e : ∀ i, Fin s → G i)
    (f : Fin s → H) (z : ∀ i, G i)
    (hgen : ∀ S : Finset ι, S.Nonempty → ∀ (j : ι → Fin s) (jh : Fin s),
      T (S.piecewise z (fun i => e i (j i))) (f jh) = 0) : GridVan T e f z := by
  intro S hSne c d
  have hmain : ∀ U : Finset ι, ∀ (c : ι → Fin s → ZMod p) (j : ι → Fin s) (jh : Fin s),
      T (S.piecewise z (fun i => if i ∈ U then ∑ a, c i a • e i a else e i (j i))) (f jh) = 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro c j jh
      simpa using hgen S hSne j jh
    | insert u U hu ih =>
      intro c j jh
      set y0 : ∀ i, G i := fun i => if i ∈ U then ∑ a, c i a • e i a else e i (j i) with hy0
      have hins : (fun i => if i ∈ insert u U then ∑ a, c i a • e i a else e i (j i)) =
          Function.update y0 u (∑ a, c u a • e u a) := by
        funext i
        by_cases hiu : i = u
        · subst hiu; simp
        · simp [hy0, Function.update_of_ne hiu, hiu]
      rw [hins]
      by_cases huS : u ∈ S
      · have : S.piecewise z (Function.update y0 u (∑ a, c u a • e u a)) = S.piecewise z y0 := by
          funext i
          by_cases hiu : i = u
          · subst hiu; simp [Finset.piecewise_eq_of_mem _ _ _ huS]
          · simp only [Finset.piecewise]
            split_ifs
            · rfl
            · exact Function.update_of_ne hiu _ _
        rw [this]
        exact ih c j jh
      · have hup : S.piecewise z (Function.update y0 u (∑ a, c u a • e u a)) =
            Function.update (S.piecewise z y0) u (∑ a, c u a • e u a) :=
          (Finset.update_piecewise_of_notMem S z y0 huS _).symm
        rw [hup]
        let g : G u →+ ZMod p := AddMonoidHom.mk' (fun v => T (Function.update (S.piecewise z y0) u v) (f jh))
          (fun a b => hT.2.1 u (by simp) _ a b _)
        have hg : ∀ a, g (e u a) = 0 := by
          intro a
          have h1 := ih c (Function.update j u a) jh
          have : S.piecewise z (fun i => if i ∈ U then ∑ a, c i a • e i a else e i (Function.update j u a i)) =
              Function.update (S.piecewise z y0) u (e u a) := by
            funext i
            by_cases hiu : i = u
            · subst hiu; simp [Finset.piecewise_eq_of_notMem _ _ _ huS, hu]
            · by_cases hiS : i ∈ S
              · simp [Finset.piecewise_eq_of_mem _ _ _ hiS, Function.update_of_ne hiu]
              · simp [Finset.piecewise_eq_of_notMem _ _ _ hiS, hy0, Function.update_of_ne hiu]
          rw [this] at h1
          exact h1
        show g (∑ a, c u a • e u a) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun a _ => by rw [zmod_smul_map, hg, mul_zero]
  have hpt := hmain Finset.univ c
  have hh : ∀ b : Fin s, T (S.piecewise z (ptHom (p := p) c e)) (f b) = 0 := by
    intro jh
    have := hpt (fun _ => jh) jh
    simp only [Finset.mem_univ, ite_true] at this
    rw [show ptHom (p := p) c e = fun i => ∑ a, c i a • e i a from funext fun i => ptHom_apply c e i]
    exact this
  let g : H →+ ZMod p := AddMonoidHom.mk' (fun h => T (S.piecewise z (ptHom (p := p) c e)) h) (hT.2.2 _)
  show g (hHom d f) = 0
  show g (∑ j, d j • f j) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [zmod_smul_map]; show d a * T _ (f a) = 0; rw [hh, mul_zero]

end Var

end RestrictedAPInverse.Mil26F
