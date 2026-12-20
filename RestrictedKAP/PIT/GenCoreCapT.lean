module

public import RestrictedKAP.PIT.GenCoreClean
public import RestrictedKAP.PIT.CapAdjoin

/-!
# `CoreStmt`: transport of forms between a set of slots and `Fin q`

Let `e : Fin q → ι` be injective and `K` a box on the slots `ι`.  The spaces of the `q` slots
are the subspaces `K (e a)`.

* `upT e y : ∀ i, G i` : the point with coordinates `y a` at `e a` and `0` elsewhere;
* `dnT π e x` : the point `(π (x (e a)))_a` (`π` projections onto the box);
* `fo_pull`, `fo_push` : forms on `B` give forms on `preT e B`, forms on `B'` give forms on
  `B'.image e`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse

section Transport

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {q : ℕ} {K : Bx p G}
  {e : Fin q → ι}

/-- The point with coordinates `y a` at the slots `e a`, zero elsewhere. -/
def upT (e : Fin q → ι) (y : ∀ a, K (e a)) : ∀ i, G i :=
  ∑ a, Pi.single (e a) (y a : G (e a))

/-- The point of the `q` slots given by a global point and projections to the box. -/
def dnT (π : ∀ i, G i →ₗ[ZMod p] K i) (e : Fin q → ι) (x : ∀ i, G i) : ∀ a, K (e a) :=
  fun a => π (e a) (x (e a))

/-- The slots of `Fin q` over a set of slots. -/
def preT (e : Fin q → ι) (B : Finset ι) : Finset (Fin q) := Finset.univ.filter fun a => e a ∈ B

theorem mem_preT {B : Finset ι} {a : Fin q} : a ∈ preT e B ↔ e a ∈ B := by
  simp [preT]

theorem upT_apply (he : Function.Injective e) (y : ∀ a, K (e a)) (a : Fin q) :
    upT e y (e a) = y a := by
  simp only [upT, Finset.sum_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => Pi.single_eq_of_ne (fun h => hb (he h).symm) _)
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]

theorem upT_out (y : ∀ a, K (e a)) (i : ι) (hi : ∀ a, e a ≠ i) : upT e y i = 0 := by
  simp only [upT, Finset.sum_apply]
  exact Finset.sum_eq_zero fun b _ => Pi.single_eq_of_ne (fun h => hi b h.symm) _

theorem upT_mem (he : Function.Injective e) (y : ∀ a, K (e a)) (i : ι) : upT e y i ∈ K i := by
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [upT_apply he]
    exact (y a).2
  · rw [upT_out y i fun a h => hi ⟨a, h⟩]
    exact (K i).zero_mem

theorem dnT_upT (he : Function.Injective e) {π : ∀ i, G i →ₗ[ZMod p] K i}
    (hπ : ∀ i (y : K i), π i (y : G i) = y) (y : ∀ a, K (e a)) : dnT π e (upT e y) = y := by
  funext a
  simp only [dnT]
  rw [upT_apply he, hπ]

theorem upT_dnT (he : Function.Injective e) {π : ∀ i, G i →ₗ[ZMod p] K i}
    (hπ : ∀ i (y : K i), π i (y : G i) = y) (x : ∀ i, G i) (a : Fin q)
    (hx : x (e a) ∈ K (e a)) : upT e (dnT π e x) (e a) = x (e a) := by
  rw [upT_apply he]
  simp only [dnT]
  exact congrArg Subtype.val (hπ (e a) ⟨x (e a), hx⟩)

theorem upT_update (he : Function.Injective e) (y : ∀ a, K (e a)) (a : Fin q) (v : K (e a)) :
    upT e (Function.update y a v) = Function.update (upT e y) (e a) (v : G (e a)) := by
  funext i
  by_cases hi : i = e a
  · subst hi
    rw [upT_apply he, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi]
    simp only [upT, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = a
    · subst hb
      rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
    · rw [Function.update_of_ne hb]

theorem dnT_update (he : Function.Injective e) (π : ∀ i, G i →ₗ[ZMod p] K i) (x : ∀ i, G i)
    (a : Fin q) (v : G (e a)) :
    dnT π e (Function.update x (e a) v) = Function.update (dnT π e x) a (π (e a) v) := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp only [dnT, Function.update_self]
  · rw [Function.update_of_ne hb]
    simp only [dnT]
    rw [Function.update_of_ne (fun h => hb (he h))]

/-- Pulling a form back to the `q` slots. -/
theorem fo_pull (he : Function.Injective e) {B : Finset ι} {F : (∀ i, G i) → ZMod p}
    (hF : IsFormOn p B F) :
    IsFormOn p (preT e B) (fun y : ∀ a, K (e a) => F (upT e y)) := by
  refine ⟨fun y y' h => hF.1 _ _ fun i hi => ?_, fun a ha y u v => ?_⟩
  · by_cases hi' : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi'
      rw [upT_apply he, upT_apply he, h a (mem_preT.2 hi)]
    · rw [upT_out y i fun a h => hi' ⟨a, h⟩, upT_out y' i fun a h => hi' ⟨a, h⟩]
  · simp only [upT_update he, Submodule.coe_add]
    exact hF.2 (e a) (mem_preT.1 ha) _ _ _

/-- Pushing a form of the `q` slots to the slots `ι`. -/
theorem fo_push (he : Function.Injective e) (π : ∀ i, G i →ₗ[ZMod p] K i) {B' : Finset (Fin q)}
    {F' : (∀ a, K (e a)) → ZMod p} (hF' : IsFormOn p B' F') :
    IsFormOn p (B'.image e) (fun x : ∀ i, G i => F' (dnT π e x)) := by
  refine ⟨fun x x' h => hF'.1 _ _ fun a ha => ?_, fun i hi x u v => ?_⟩
  · simp only [dnT]
    rw [h (e a) (Finset.mem_image_of_mem e ha)]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    simp only [dnT_update he, map_add]
    exact hF'.2 a ha _ _ _

/-- A form on slots in the range of `e` does not change under `upT ∘ dnT` at the points of the
box. -/
theorem eval_upT_dnT (he : Function.Injective e) {π : ∀ i, G i →ₗ[ZMod p] K i}
    (hπ : ∀ i (y : K i), π i (y : G i) = y) {B : Finset ι} {F : (∀ i, G i) → ZMod p}
    (hF : IsFormOn p B F) (hB : ∀ i ∈ B, ∃ a, e a = i) (x : ∀ i, G i) (hx : OnS B K x) :
    F (upT e (dnT π e x)) = F x := by
  refine hF.1 _ _ fun i hi => ?_
  obtain ⟨a, rfl⟩ := hB i hi
  exact upT_dnT he hπ x a (hx _ hi)

/-! ### Sets of slots -/

theorem image_preT {A B : Finset ι} (hA : ∀ i ∈ A, ∃ a, e a = i) (hB : B ⊆ A) :
    (preT e B).image e = B := by
  ext i
  simp only [Finset.mem_image, mem_preT]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hi
    obtain ⟨a, rfl⟩ := hA i (hB hi)
    exact ⟨a, hi, rfl⟩

theorem preT_image (he : Function.Injective e) (B' : Finset (Fin q)) :
    preT e (B'.image e) = B' := by
  ext a
  simp only [mem_preT, Finset.mem_image]
  exact ⟨fun ⟨b, hb, h⟩ => he h ▸ hb, fun h => ⟨a, h, rfl⟩⟩

theorem preT_sdiff (B B' : Finset ι) : preT e (B \ B') = preT e B \ preT e B' := by
  ext a
  simp only [mem_preT, Finset.mem_sdiff]

theorem preT_univ {A : Finset ι} (hA : ∀ a, e a ∈ A) : preT e A = Finset.univ := by
  ext a
  simp only [mem_preT, hA, Finset.mem_univ]

theorem card_preT (he : Function.Injective e) {A B : Finset ι} (hA : ∀ i ∈ A, ∃ a, e a = i)
    (hB : B ⊆ A) : (preT e B).card = B.card := by
  rw [← Finset.card_image_of_injective _ he, image_preT hA hB]

theorem preT_ssubset (he : Function.Injective e) {A B B' : Finset ι}
    (hA : ∀ i ∈ A, ∃ a, e a = i) (hB' : B' ⊆ A) (h : B ⊂ B') : preT e B ⊂ preT e B' := by
  refine ⟨fun a ha => mem_preT.2 (h.1 (mem_preT.1 ha)), fun hsub => h.2 fun i hi => ?_⟩
  obtain ⟨a, rfl⟩ := hA i (hB' hi)
  exact mem_preT.1 (hsub (mem_preT.2 hi))

end Transport

end RestrictedKAP.PIT.Gen14
