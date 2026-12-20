module

public import RestrictedKAP.PIT.Thm14S5Shift1
public import RestrictedKAP.PIT.Thm14S5Stage

/-!
# (S5) at arity four: the transfer of rows to a regularized list (§4 of `Thm14S5.lean`)

Item 4 of §8 of `Thm14S5.lean`.  Everything here is proved (no `sorry`, no hypothesis left).

## The dictionary between lists and the tensor language

* `vec4`, `tenOf`: a form on the four slots as a `Ten` (`tenOf_apply`, `tenOf_add`).
* `CoefL J φ c`, `TernL J φ θ`: the coefficient tensors `c : Coef4`, `θ : Tern4` take their values
  in the spaces `qS J φ a b`, `tS J φ a b c` of the list `(J, φ)` (a list of proper factors, not
  necessarily strong).  `fixedOf hs : Fixed4` is the fixed list of the shifts for a list with the
  tensor slopes `hs : Slopes4 J φ L`; `CoefIn (fixedOf hs) c ↔ CoefL J φ c` (`coefIn_fixedOf`).
* `phi_mem_idl`: for `CoefL J φ c`, `TernL J φ θ` the 4-linear form `phi c θ` lies in the ideal
  `idl p (gens J φ) univ` of the list.
* `exists_coef_of_idl`: conversely an element of the ideal of a list of proper factors is, on
  the box `yBox` of the list, `phi c' θ'` with `CoefL`, `TernL` (`tab4_row` at rank `0`).

## The transfer

* `yBox_le_of_genLE`: `GenLE (gens J φ) (gens J' φ')` gives `yBox J' φ' ≤ yBox J φ`.
* `transfer_coef`: for `GenLE (gens J φ) (gens J' φ')`, coefficients `(c, θ)` of `(J, φ)` are
  replaced by coefficients `(c', θ')` of `(J', φ')` with `phi c θ = phi c' θ'` on `yBox J' φ'`.
* `holds_transfer`: the row identity passes to the fixed box `X₀ ⊓ yBox J' φ'`, with the same
  `T`, `E`, `N`, `K`, `𝒰`;  `cd4_transfer_le`, `cd4_fixed_le`, `cdim_transfer_le`: the costs
  `cd(X₀, N)`, the caps `cdim (X₀)_j K_j` and `cd(Y, X₀)` do not increase.

The extended lists (`extJ`, `extφ`), the new ternary factors `c_k` of the shifts of type 1
(`ternL_ext1`, `shift1_out_ext`), the regularization `transfer_reg` (from `regOK_four`) and the
composition `shift1_reg` are in `Thm14S5TransferReg.lean`; the initial state (§3) is in
`Thm14S5Init.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5.Transfer
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High

/-! ### Linear algebra -/

/-- A linear section of a linear map on its range. -/
theorem exists_sec {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (f : V →ₗ[F] W) :
    ∃ g : W →ₗ[F] V, ∀ w ∈ LinearMap.range f, f (g w) = w := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  refine ⟨s ∘ₗ g', fun w hw => ?_⟩
  have h1 : g' w = ⟨w, hw⟩ := LinearMap.congr_fun hg' ⟨w, hw⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs ⟨w, hw⟩)
  rw [LinearMap.comp_apply, h1]
  exact h2

section Dict

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-! ### Points and 4-linear forms -/

/-- The point with the given four coordinates. -/
def vec4 (a : G 0) (b : G 1) (c : G 2) (d : G 3) : ∀ i, G i
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

@[simp] theorem vec4_0 (a : G 0) (b : G 1) (c : G 2) (d : G 3) : vec4 a b c d 0 = a := rfl
@[simp] theorem vec4_1 (a : G 0) (b : G 1) (c : G 2) (d : G 3) : vec4 a b c d 1 = b := rfl
@[simp] theorem vec4_2 (a : G 0) (b : G 1) (c : G 2) (d : G 3) : vec4 a b c d 2 = c := rfl
@[simp] theorem vec4_3 (a : G 0) (b : G 1) (c : G 2) (d : G 3) : vec4 a b c d 3 = d := rfl

theorem vec4_eta (x : ∀ i, G i) : vec4 (x 0) (x 1) (x 2) (x 3) = x := by
  funext i
  fin_cases i <;> rfl

theorem vec4_upd0 (a a' : G 0) (b : G 1) (c : G 2) (d : G 3) :
    Function.update (vec4 a b c d) 0 a' = vec4 a' b c d := by
  funext i
  fin_cases i <;> simp [Function.update]

theorem vec4_upd1 (a : G 0) (b b' : G 1) (c : G 2) (d : G 3) :
    Function.update (vec4 a b c d) 1 b' = vec4 a b' c d := by
  funext i
  fin_cases i <;> simp [Function.update]

theorem vec4_upd2 (a : G 0) (b : G 1) (c c' : G 2) (d : G 3) :
    Function.update (vec4 a b c d) 2 c' = vec4 a b c' d := by
  funext i
  fin_cases i <;> simp [Function.update]

theorem vec4_upd3 (a : G 0) (b : G 1) (c : G 2) (d d' : G 3) :
    Function.update (vec4 a b c d) 3 d' = vec4 a b c d' := by
  funext i
  fin_cases i <;> simp [Function.update]

/-- A form on the four slots is a 4-linear map. -/
theorem exists_ten {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) :
    ∃ T : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3), ∀ a b c d, T a b c d = f (vec4 a b c d) := by
  have l0 : ∀ a b c d, IsLinearMap (ZMod p) (fun y => f (vec4 y b c d)) := fun a b c d => by
    have := lin_of_form hf (Finset.mem_univ 0) (vec4 a b c d)
    simpa only [vec4_upd0] using this
  have l1 : ∀ a b c d, IsLinearMap (ZMod p) (fun y => f (vec4 a y c d)) := fun a b c d => by
    have := lin_of_form hf (Finset.mem_univ 1) (vec4 a b c d)
    simpa only [vec4_upd1] using this
  have l2 : ∀ a b c d, IsLinearMap (ZMod p) (fun y => f (vec4 a b y d)) := fun a b c d => by
    have := lin_of_form hf (Finset.mem_univ 2) (vec4 a b c d)
    simpa only [vec4_upd2] using this
  have l3 : ∀ a b c d, IsLinearMap (ZMod p) (fun y => f (vec4 a b c y)) := fun a b c d => by
    have := lin_of_form hf (Finset.mem_univ 3) (vec4 a b c d)
    simpa only [vec4_upd3] using this
  refine ⟨LinearMap.mk₂ (ZMod p) (fun a b => LinearMap.mk₂ (ZMod p) (fun c d => f (vec4 a b c d))
      (fun c c' d => (l2 a b c d).map_add c c') (fun r c d => (l2 a b c d).map_smul r c)
      (fun c d d' => (l3 a b c d).map_add d d') (fun r c d => (l3 a b c d).map_smul r d))
    (fun a a' b => by
      ext c d
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply]
      exact (l0 a b c d).map_add a a')
    (fun r a b => by
      ext c d
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply]
      exact (l0 a b c d).map_smul r a)
    (fun a b b' => by
      ext c d
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply]
      exact (l1 a b c d).map_add b b')
    (fun r a b => by
      ext c d
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply]
      exact (l1 a b c d).map_smul r b), fun a b c d => rfl⟩

open Classical in
/-- A form on the four slots as a 4-linear map (`0` if the function is not a form). -/
def tenOf (f : (∀ i, G i) → ZMod p) : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3) :=
  if hf : IsFormOn p Finset.univ f then Classical.choose (exists_ten hf) else 0

theorem tenOf_apply {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) (a : G 0) (b : G 1)
    (c : G 2) (d : G 3) : tenOf f a b c d = f (vec4 a b c d) := by
  unfold tenOf
  rw [dif_pos hf]
  exact Classical.choose_spec (exists_ten hf) a b c d

theorem tenOf_eval {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) (x : ∀ i, G i) :
    tenOf f (x 0) (x 1) (x 2) (x 3) = f x := by
  rw [tenOf_apply hf, vec4_eta]

/-- The 4-linear maps of a pencil are additive in the label. -/
theorem tenOf_add {Λ : Type} [AddCommGroup Λ] {T : Λ → (∀ i, G i) → ZMod p}
    (hT : IsTensorPencil p T) (h a : Λ) : tenOf (T (h + a)) = tenOf (T h) + tenOf (T a) := by
  ext x1 x2 x3 x4
  simp only [LinearMap.add_apply]
  rw [tenOf_apply (hT.2 _), tenOf_apply (hT.2 _), tenOf_apply (hT.2 _)]
  exact hT.1 h a _

variable {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {m' : ℕ} {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

/-! ### Coefficients with values in the spaces of a list -/

/-- The binary coefficient tensors take their values in the spaces `qS` of the list. -/
def CoefL (J : Fin m → Finset (Fin 4)) (φ : Fin m → (∀ i, G i) → ZMod p)
    (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) : Prop :=
  (∀ a b, c.τ2 a b ∈ qS J φ 0 1) ∧ (∀ a b, c.τ3 a b ∈ qS J φ 0 2) ∧
  (∀ a b, c.τ4 a b ∈ qS J φ 0 3) ∧ (∀ a b, c.σ23 a b ∈ qS J φ 1 2) ∧
  (∀ a b, c.σ24 a b ∈ qS J φ 1 3) ∧ (∀ a b, c.σ34 a b ∈ qS J φ 2 3)

/-- The ternary coefficient maps take their values in the spaces `tS` of the list. -/
def TernL (J : Fin m → Finset (Fin 4)) (φ : Fin m → (∀ i, G i) → ZMod p)
    (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) : Prop :=
  θ.In (tS J φ 1 2 3) (tS J φ 0 2 3) (tS J φ 0 1 3) (tS J φ 0 1 2)

/-- **The fixed list of the shifts** for a list with the tensor slopes. -/
def fixedOf {L : ℕ} (hs : Slopes4 J φ L) : Fixed4 (ZMod p) (G 0) (G 1) (G 2) (G 3) where
  Y := toBox4 (yBox J φ)
  L := L
  𝒬12 := qS J φ 0 1
  𝒬13 := qS J φ 0 2
  𝒬14 := qS J φ 0 3
  𝒬23 := qS J φ 1 2
  𝒬24 := qS J φ 1 3
  𝒬34 := qS J φ 2 3
  h12 := hs.s01
  h13 := hs.s02
  h14 := hs.s03
  h23 := hs.s12
  h24 := hs.s13
  h34 := hs.s23
  𝒯1 := tS J φ 1 2 3
  𝒯2 := tS J φ 0 2 3
  𝒯3 := tS J φ 0 1 3
  𝒯4 := tS J φ 0 1 2
  hT1 := hs.t123
  hT2 := hs.t023
  hT3 := hs.t013
  hT4 := hs.t012

theorem coefIn_fixedOf {L : ℕ} (hs : Slopes4 J φ L) (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) :
    CoefIn (fixedOf hs) c ↔ CoefL J φ c := Iff.rfl

theorem ternIn_fixedOf {L : ℕ} (hs : Slopes4 J φ L) (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) :
    θ.In (fixedOf hs).𝒯1 (fixedOf hs).𝒯2 (fixedOf hs).𝒯3 (fixedOf hs).𝒯4 ↔ TernL J φ θ := Iff.rfl

@[simp] theorem fixedOf_Y {L : ℕ} (hs : Slopes4 J φ L) : (fixedOf hs).Y = toBox4 (yBox J φ) := rfl

@[simp] theorem fixedOf_L {L : ℕ} (hs : Slopes4 J φ L) : (fixedOf hs).L = L := rfl

/-! ### `phi c θ` lies in the ideal of the list -/

/-- A binary term `τ(x_c, x_e)(x_a, x_b)` with `τ` valued in `qS J φ a b` lies in the ideal. -/
theorem bin_mem_idl (hP : ProperFactors p J φ) {a b c e : Fin 4} (hab : a ≠ b) (hce : c ≠ e)
    (hcomp : (Finset.univ : Finset (Fin 4)) \ {a, b} = {c, e})
    (τ : Ten (ZMod p) (G c) (G e) (G a) (G b)) (hτ : ∀ u v, τ u v ∈ qS J φ a b) :
    (fun x : ∀ i, G i => τ (x c) (x e) (x a) (x b)) ∈ idl p (gens J φ) Finset.univ := by
  classical
  obtain ⟨g, hg⟩ := exists_sec (evB J φ a b)
  have e1 : (fun x : ∀ i, G i => τ (x c) (x e) (x a) (x b)) =
      ∑ j, fun x : ∀ i, G i => if J j = {a, b} then φ j x * g (τ (x c) (x e)) j else 0 := by
    funext x
    rw [Finset.sum_apply]
    have h1 := hg _ (hτ (x c) (x e))
    have h2 := evB_eval hP hab (g (τ (x c) (x e))) x
    rw [h1] at h2
    rw [h2]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs
    · ring
    · rfl
  rw [e1]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases h : J j = {a, b}
  · simp only [if_pos h]
    refine Submodule.subset_span ⟨(J j, φ j), ⟨j, rfl⟩, Finset.subset_univ _,
      fun x => g (τ (x c) (x e)) j, ?_, rfl⟩
    show IsFormOn p (Finset.univ \ J j) _
    rw [h, hcomp]
    exact isFormOn_bil hce (fun u v => g (τ u v) j) (fun v u u' => by simp)
      (fun u v v' => by simp)
  · simp only [if_neg h]
    exact Submodule.zero_mem _

/-- A ternary term `θ(x_v)(x_a, x_b, x_c)` with `θ` valued in `tS J φ a b c` lies in the ideal. -/
theorem tern_mem_idl (hP : ProperFactors p J φ) {v a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hcomp : (Finset.univ : Finset (Fin 4)) \ {a, b, c} = {v})
    (θ : G v →ₗ[ZMod p] Tri (ZMod p) (G a) (G b) (G c)) (hθ : ∀ u, θ u ∈ tS J φ a b c) :
    (fun x : ∀ i, G i => θ (x v) (x a) (x b) (x c)) ∈ idl p (gens J φ) Finset.univ := by
  classical
  obtain ⟨g, hg⟩ := exists_sec (evT J φ a b c)
  have e1 : (fun x : ∀ i, G i => θ (x v) (x a) (x b) (x c)) =
      ∑ j, fun x : ∀ i, G i => if J j = {a, b, c} then φ j x * g (θ (x v)) j else 0 := by
    funext x
    rw [Finset.sum_apply]
    have h1 := hg _ (hθ (x v))
    have h2 := evT_eval hP hab hac hbc (g (θ (x v))) x
    rw [h1] at h2
    rw [h2]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs
    · ring
    · rfl
  rw [e1]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases h : J j = {a, b, c}
  · simp only [if_pos h]
    refine Submodule.subset_span ⟨(J j, φ j), ⟨j, rfl⟩, Finset.subset_univ _,
      fun x => g (θ (x v)) j, ?_, rfl⟩
    show IsFormOn p (Finset.univ \ J j) _
    rw [h, hcomp]
    exact isFormOn_slot v (LinearMap.proj j ∘ₗ g ∘ₗ θ)
  · simp only [if_neg h]
    exact Submodule.zero_mem _

/-- **`phi c θ` lies in the ideal of the list** (the first step of the transfer of §4). -/
theorem phi_mem_idl (hP : ProperFactors p J φ) {c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    {θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hc : CoefL J φ c) (hθ : TernL J φ θ) :
    (fun x : ∀ i, G i => phi c θ (x 0) (x 1) (x 2) (x 3)) ∈ idl p (gens J φ) Finset.univ := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  obtain ⟨t1, t2, t3, t4⟩ := hθ
  have b1 := bin_mem_idl hP (a := 0) (b := 1) (c := 2) (e := 3) (by decide) (by decide)
    (by decide) c.τ2 c1
  have b2 := bin_mem_idl hP (a := 2) (b := 3) (c := 0) (e := 1) (by decide) (by decide)
    (by decide) c.σ34 c6
  have b3 := bin_mem_idl hP (a := 0) (b := 2) (c := 1) (e := 3) (by decide) (by decide)
    (by decide) c.τ3 c2
  have b4 := bin_mem_idl hP (a := 1) (b := 3) (c := 0) (e := 2) (by decide) (by decide)
    (by decide) c.σ24 c5
  have b5 := bin_mem_idl hP (a := 0) (b := 3) (c := 1) (e := 2) (by decide) (by decide)
    (by decide) c.τ4 c3
  have b6 := bin_mem_idl hP (a := 1) (b := 2) (c := 0) (e := 3) (by decide) (by decide)
    (by decide) c.σ23 c4
  have s1 := tern_mem_idl hP (v := 0) (a := 1) (b := 2) (c := 3) (by decide) (by decide)
    (by decide) (by decide) θ.θ1 t1
  have s2 := tern_mem_idl hP (v := 1) (a := 0) (b := 2) (c := 3) (by decide) (by decide)
    (by decide) (by decide) θ.θ2 t2
  have s3 := tern_mem_idl hP (v := 2) (a := 0) (b := 1) (c := 3) (by decide) (by decide)
    (by decide) (by decide) θ.θ3 t3
  have s4 := tern_mem_idl hP (v := 3) (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) (by decide) θ.θ4 t4
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ b1 b2)
    (Submodule.add_mem _ b3 b4)) (Submodule.add_mem _ b5 b6))
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ s1 s2) s3) s4)

/-! ### From the ideal back to coefficients, on the box of the list -/

/-- **An element of the ideal of a list of proper factors is `phi c' θ'` on the box of the
list**, with coefficients in the spaces of the list (`tab4_row` with rank `0`). -/
theorem exists_coef_of_idl (hP' : ProperFactors p J' φ') {α : (∀ i, G i) → ZMod p}
    (hα : α ∈ idl p (gens J' φ') Finset.univ) :
    ∃ (c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (θ' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)),
      CoefL J' φ' c' ∧ TernL J' φ' θ' ∧
      ∀ x : ∀ i, G i, (∀ i, x i ∈ yBox J' φ' i) → α x = phi c' θ' (x 0) (x 1) (x 2) (x 3) := by
  have hI := inIdealOn_of_mem hα
  have hrel : RelRankLE p J' φ' α 0 := by
    refine ⟨fun _ => 0, ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0,
      fun x => by simp⟩, ?_⟩
    simpa only [sub_zero] using hI
  obtain ⟨row⟩ := tab4_row hP' hrel
  have hcount := row.hcount
  have he2 : row.e2 = 0 := by omega
  have he3 : row.e3 = 0 := by omega
  have he4 : row.e4 = 0 := by omega
  have hK : ∀ s, row.K s = ⊤ := by
    intro s
    have h0 : ∑ s, finrank (ZMod p) (G s ⧸ row.K s) = 0 := by omega
    have h1 : finrank (ZMod p) (G s ⧸ row.K s) = 0 :=
      (Finset.sum_eq_zero_iff.1 h0) s (Finset.mem_univ s)
    have h2 := Submodule.finrank_quotient_add_finrank (row.K s)
    exact Submodule.eq_top_of_finrank_eq (by omega)
  refine ⟨⟨row.τ2, row.τ3, row.τ4, row.σ23, row.σ24, row.σ34⟩,
    ⟨row.θ1, row.θ2, row.θ3, row.θ4⟩,
    ⟨row.hτ2, row.hτ3, row.hτ4, row.hσ23, row.hσ24, row.hσ34⟩,
    ⟨row.hθ1, row.hθ2, row.hθ3, row.hθ4⟩, fun x hx => ?_⟩
  have hs := row.hsum x hx
  have hA : ∑ s, row.A s x = 0 :=
    Finset.sum_eq_zero (fun s _ => row.hvan s x (by rw [hK s]; trivial))
  haveI i2 : IsEmpty (Fin row.e2) := by rw [he2]; infer_instance
  haveI i3 : IsEmpty (Fin row.e3) := by rw [he3]; infer_instance
  haveI i4 : IsEmpty (Fin row.e4) := by rw [he4]; infer_instance
  rw [hA, Finset.univ_eq_empty, Finset.univ_eq_empty, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.sum_empty, Finset.sum_empty] at hs
  rw [hs]
  simp only [phi]
  ring

/-! ### The boxes -/

/-- An element of the ideal on a single slot vanishes on the box of the list. -/
theorem idl_single_van (hP' : ProperFactors p J' φ') (u : Fin 4) {f : (∀ i, G i) → ZMod p}
    (hf : f ∈ idl p (gens J' φ') {u}) (x : ∀ i, G i) (hx : x u ∈ yBox J' φ' u) : f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, ⟨j, rfl⟩, hgu, ψ, hψ, rfl⟩ := hf
    have hj : J' j = {u} := by
      rcases Finset.subset_singleton_iff.1 hgu with h | h
      · exact absurd h (hP' j).1.ne_empty
      · exact h
    show φ' j x * ψ x = 0
    rw [yBox_spec hP' hj hx, zero_mul]
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf, ihg]
  | smul c f _ ih => simp [ih]

/-- **The box of a dominating list is smaller.** -/
theorem yBox_le_of_genLE (hP : ProperFactors p J φ) (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens J φ) (gens J' φ')) (u : Fin 4) : yBox J' φ' u ≤ yBox J φ u := by
  intro y hy
  show unMap J φ u y = 0
  funext j
  show unMap J φ u y j = 0
  unfold unMap
  rw [LinearMap.pi_apply]
  split_ifs with h
  · have hf : IsFormOn p {u} (φ j) := h ▸ (hP j).2.2
    rw [slotLin_apply hf (Finset.mem_singleton_self u)]
    have hm : φ j ∈ idl p (gens J' φ') {u} := by
      have := hG (J j, φ j) ⟨j, rfl⟩
      rwa [h] at this
    exact idl_single_van hP' u hm _ (by rw [Function.update_self]; exact hy)
  · rfl

/-! ### The transfer -/

/-- **Transfer of the coefficients** (§4 of `Thm14S5.lean`): if the list `(J', φ')` of proper
factors dominates `(J, φ)`, coefficients of `(J, φ)` are replaced by coefficients of `(J', φ')`
with the same `phi` on the box of `(J', φ')`. -/
theorem transfer_coef (hP : ProperFactors p J φ) (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens J φ) (gens J' φ')) {c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    {θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hc : CoefL J φ c) (hθ : TernL J φ θ) :
    ∃ (c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (θ' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)),
      CoefL J' φ' c' ∧ TernL J' φ' θ' ∧
      ∀ x1 ∈ yBox J' φ' 0, ∀ x2 ∈ yBox J' φ' 1, ∀ x3 ∈ yBox J' φ' 2, ∀ x4 ∈ yBox J' φ' 3,
        phi c θ x1 x2 x3 x4 = phi c' θ' x1 x2 x3 x4 := by
  obtain ⟨c', θ', hc', hθ', h⟩ :=
    exists_coef_of_idl hP' (idl_le_of_genLE hG _ (phi_mem_idl hP hc hθ))
  refine ⟨c', θ', hc', hθ', fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_⟩
  have := h (vec4 x1 x2 x3 x4) (fun i => by fin_cases i <;> assumption)
  simpa only [vec4_0, vec4_1, vec4_2, vec4_3] using this

/-- **Transfer of a row**: the row identity with the new coefficients, on the fixed box
`X₀ ⊓ yBox J' φ'`, with the same `T`, `E`, free box, kernel box and pattern family. -/
theorem holds_transfer {T : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    {c c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    {θ θ' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} {E : G 0 → G 1 → G 2 → G 3 → ZMod p}
    {N K X₀ Y' : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    (h : Holds T c θ E N K X₀ 𝒰)
    (he : ∀ x1 ∈ Y'.s1, ∀ x2 ∈ Y'.s2, ∀ x3 ∈ Y'.s3, ∀ x4 ∈ Y'.s4,
      phi c θ x1 x2 x3 x4 = phi c' θ' x1 x2 x3 x4) :
    Holds T c' θ' E N K (binf X₀ Y') 𝒰 := by
  intro x1 h1 x2 h2 x3 h3 x4 h4 hp
  rw [h x1 ⟨h1.1, h1.2.1⟩ x2 ⟨h2.1, h2.2.1⟩ x3 ⟨h3.1, h3.2.1⟩ x4 ⟨h4.1, h4.2.1⟩ hp,
    he x1 h1.2.2 x2 h2.2.2 x3 h3.2.2 x4 h4.2.2]

end Dict

section Cost

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

theorem binf_le_left (X₀ Y' : Box4 F X1 X2 X3 X4) : (binf X₀ Y').le X₀ :=
  ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩

theorem binf_le_right (X₀ Y' : Box4 F X1 X2 X3 X4) : (binf X₀ Y').le Y' :=
  ⟨inf_le_right, inf_le_right, inf_le_right, inf_le_right⟩

/-- The cost `cd(X₀, N)` of a free box does not increase when the fixed box shrinks. -/
theorem cd4_transfer_le (X₀ Y' N : Box4 F X1 X2 X3 X4) : cd4 (binf X₀ Y') N ≤ cd4 X₀ N := by
  have h1 := cdim_mono_left (inf_le_left : X₀.s1 ⊓ Y'.s1 ≤ X₀.s1) N.s1
  have h2 := cdim_mono_left (inf_le_left : X₀.s2 ⊓ Y'.s2 ≤ X₀.s2) N.s2
  have h3 := cdim_mono_left (inf_le_left : X₀.s3 ⊓ Y'.s3 ≤ X₀.s3) N.s3
  have h4 := cdim_mono_left (inf_le_left : X₀.s4 ⊓ Y'.s4 ≤ X₀.s4) N.s4
  show cdim (X₀.s1 ⊓ Y'.s1) N.s1 + cdim (X₀.s2 ⊓ Y'.s2) N.s2 + cdim (X₀.s3 ⊓ Y'.s3) N.s3 +
    cdim (X₀.s4 ⊓ Y'.s4) N.s4 ≤ cdim X₀.s1 N.s1 + cdim X₀.s2 N.s2 + cdim X₀.s3 N.s3 +
      cdim X₀.s4 N.s4
  omega

/-- The cap `cdim (X₀)_j K_j` of a kernel box does not increase when the fixed box shrinks. -/
theorem cdim_transfer_le {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V V' K : Submodule F E) : cdim (V ⊓ V') K ≤ cdim V K :=
  cdim_mono_left inf_le_left K

/-- The cost `cd(Y, X₀)` of the fixed box does not increase: `cd(Y', X₀ ⊓ Y') ≤ cd(Y, X₀)` for
`Y' ≤ Y`. -/
theorem cd4_fixed_le {Y Y' : Box4 F X1 X2 X3 X4} (hY : Y'.le Y) (X₀ : Box4 F X1 X2 X3 X4) :
    cd4 Y' (binf X₀ Y') ≤ cd4 Y X₀ := by
  have h1 := cdim_mono_left hY.1 X₀.s1
  have h2 := cdim_mono_left hY.2.1 X₀.s2
  have h3 := cdim_mono_left hY.2.2.1 X₀.s3
  have h4 := cdim_mono_left hY.2.2.2 X₀.s4
  have e1 := cdim_inf_self Y'.s1 X₀.s1
  have e2 := cdim_inf_self Y'.s2 X₀.s2
  have e3 := cdim_inf_self Y'.s3 X₀.s3
  have e4 := cdim_inf_self Y'.s4 X₀.s4
  show cdim Y'.s1 (X₀.s1 ⊓ Y'.s1) + cdim Y'.s2 (X₀.s2 ⊓ Y'.s2) + cdim Y'.s3 (X₀.s3 ⊓ Y'.s3) +
    cdim Y'.s4 (X₀.s4 ⊓ Y'.s4) ≤ cdim Y.s1 X₀.s1 + cdim Y.s2 X₀.s2 + cdim Y.s3 X₀.s3 +
      cdim Y.s4 X₀.s4
  omega

end Cost

end RestrictedKAP.PIT.Thm14.S5.Transfer
