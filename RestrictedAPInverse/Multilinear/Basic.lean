module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Finset.Pi

/-!
# Multilinear, multiaffine and Freiman maps on products
The spaces of [Mil26] are finite F_p-vector spaces `G i` indexed by a finite type `ι`; points of `G_ι = ∏ G_i` are
dependent functions `x : ∀ i, G i`, and changing coordinate `i` is `Function.update x i`. Sub-products `G_I` are other
instances of the same definitions (with `ι` replaced by the subtype of `I`).

* `IsMultilinearOn S f` — [Mil26] L447: `f(x) + f(y) = f(z)` for all `x, y, z ∈ S` that differ only in one coordinate `i`
  with `x_i + y_i = z_i`. With `S = Set.univ` this is a global multilinear map (over `F_p`, additivity in each coordinate
  is multilinearity); `isMultilinearOn_univ_of_multilinearMap` is the bridge from Mathlib's `MultilinearMap`.
* `IsMultiaffine Φ` — [GM] L266, [Mil26] L273: affine in each variable, `Φ(a + b - c) = Φ(a) + Φ(b) - Φ(c)` in every
  coordinate.
* `IsFreimanMultihom A φ` — [Mil26] L269-L271, [GM] L262: in every direction `d` and on every fibre of `A`, the map
  respects additive quadruples. On the whole product this is `IsMultiaffine` (`isFreimanMultihom_univ_iff`), as
  [Mil26] L273 remarks.
-/

@[expose] public section

namespace RestrictedAPInverse

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- [Mil26] L447: `f` is multilinear on `S`: `f(x) + f(y) = f(z)` whenever `x, y, z ∈ S` differ only in one coordinate `i`
and `x_i + y_i = z_i`. -/
def IsMultilinearOn (S : Set (∀ i, G i)) (f : (∀ i, G i) → H) : Prop :=
  ∀ (i : ι) (x : ∀ j, G j) (a b : G i),
    Function.update x i a ∈ S → Function.update x i b ∈ S → Function.update x i (a + b) ∈ S →
      f (Function.update x i a) + f (Function.update x i b) = f (Function.update x i (a + b))

/-- A Mathlib multilinear map is multilinear on the whole product. -/
lemma isMultilinearOn_univ_of_multilinearMap {R : Type*} [Semiring R] [∀ i, Module R (G i)] [Module R H]
    (f : MultilinearMap (RingHom.id R) G H) : IsMultilinearOn Set.univ f := by
  intro i x a b _ _ _
  exact (f.map_update_add x i a b).symm

lemma IsMultilinearOn.mono {S T : Set (∀ i, G i)} {f : (∀ i, G i) → H} (hf : IsMultilinearOn T f) (hST : S ⊆ T) :
    IsMultilinearOn S f :=
  fun i x a b ha hb hab => hf i x a b (hST ha) (hST hb) (hST hab)

/-- `f` is multilinear on `S` in the coordinates of `J` only: the [Mil26] L447 condition for the directions `i ∈ J`. A map
on a sub-product `G_J`, written as a function of the full point that ignores the other coordinates, is multilinear in
this sense (e.g. a slice map, `IsMultilinearOn.slice`). -/
def IsMultilinearOnCoords (J : Set ι) (S : Set (∀ i, G i)) (f : (∀ i, G i) → H) : Prop :=
  ∀ i ∈ J, ∀ (x : ∀ j, G j) (a b : G i),
    Function.update x i a ∈ S → Function.update x i b ∈ S → Function.update x i (a + b) ∈ S →
      f (Function.update x i a) + f (Function.update x i b) = f (Function.update x i (a + b))

lemma isMultilinearOnCoords_univ_iff {S : Set (∀ i, G i)} {f : (∀ i, G i) → H} :
    IsMultilinearOnCoords Set.univ S f ↔ IsMultilinearOn S f :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

/-- [GM] L266 and [Mil26] L273: `Φ` is (globally) multiaffine, i.e. affine in each variable. -/
def IsMultiaffine (Φ : (∀ i, G i) → H) : Prop :=
  ∀ (d : ι) (x : ∀ i, G i) (a b c : G d),
    Φ (Function.update x d (a + b - c)) =
      Φ (Function.update x d a) + Φ (Function.update x d b) - Φ (Function.update x d c)

/-- [Mil26] L269-L271: `φ` is a Freiman multihomomorphism on `A`: for every direction `d` and every choice of the other
coordinates, the fibre map respects every additive quadruple of the fibre. This is the order-2 notion; [GM] L262-L264
defines order `k` and uses order 2 by default ("as with Freiman homomorphisms, it should be understood that `k = 2`"). -/
def IsFreimanMultihom (A : Set (∀ i, G i)) (φ : (∀ i, G i) → H) : Prop :=
  ∀ (d : ι) (x : ∀ i, G i) (a₁ a₂ a₃ a₄ : G d), a₁ + a₂ = a₃ + a₄ →
    Function.update x d a₁ ∈ A → Function.update x d a₂ ∈ A → Function.update x d a₃ ∈ A →
    Function.update x d a₄ ∈ A →
      φ (Function.update x d a₁) + φ (Function.update x d a₂) =
        φ (Function.update x d a₃) + φ (Function.update x d a₄)

/-- On the whole product, Freiman multihomomorphisms are exactly the multiaffine maps ([Mil26] L273). -/
theorem isFreimanMultihom_univ_iff (Φ : (∀ i, G i) → H) : IsFreimanMultihom Set.univ Φ ↔ IsMultiaffine Φ := by
  constructor
  · intro h d x a b c
    have := h d x (a + b - c) c a b (by abel) trivial trivial trivial trivial
    rw [eq_sub_iff_add_eq]
    exact this
  · intro h d x a₁ a₂ a₃ a₄ hq _ _ _ _
    have e : a₁ = a₃ + a₄ - a₂ := eq_sub_of_add_eq hq
    rw [e, h d x a₃ a₄ a₂]
    abel

lemma IsFreimanMultihom.mono {A B : Set (∀ i, G i)} {φ : (∀ i, G i) → H} (hφ : IsFreimanMultihom B φ)
    (hAB : A ⊆ B) : IsFreimanMultihom A φ :=
  fun d x a₁ a₂ a₃ a₄ hq h₁ h₂ h₃ h₄ => hφ d x a₁ a₂ a₃ a₄ hq (hAB h₁) (hAB h₂) (hAB h₃) (hAB h₄)

end RestrictedAPInverse
