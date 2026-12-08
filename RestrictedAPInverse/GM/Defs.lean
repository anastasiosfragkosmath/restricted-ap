module

public import RestrictedAPInverse.Multilinear.Basic
public import RestrictedAPInverse.Multilinear.BoxNorm

/-!
# [GM] §1 and §12.3: the definitions used by the deduction

* `GM.IsFreimanHom k A φ` — [GM] L255 (a Freiman homomorphism of order `k`); `GM.IsFreimanMultihomOrder k A φ` —
  the Freiman multi-homomorphism of order `k` ([GM] L262): for every direction `d` and every choice of the other coordinates the slice map
  is a Freiman homomorphism of order `k`. [GM] L264: "multi-homomorphism" means `k = 2`; `isFreimanMultihomOrder_two_iff`
  identifies this with `IsFreimanMultihom` (additive-quadruple form), which is what the later statements use.
* `GM.IsAffineMap φ` and `GM.IsMultiaffineOn A φ` — affine and multiaffine maps ([GM] L266-L268): `φ` is affine if
  `φ(a + b - c) = φ(a) + φ(b) - φ(c)`; `φ : A → H` is multiaffine if every slice map is the restriction of an affine map
  `G_d → H`; a *global* map is one with `A` the whole product. `isMultiaffineOn_univ_iff` identifies global multiaffine
  maps with `IsMultiaffine`; `isAffineMap_iff_isFreimanHom_univ` is the remark at L270.
* The box norm ([GM] L4134-L4136) is `boxNormPow` / `boxNorm` (`boxNormPow_def`).
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse
namespace GM

section freiman

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- [GM] L255: `φ : A → H` is a Freiman homomorphism of order `k`: `∑ a_i = ∑ b_i` with all `a_i, b_i ∈ A` implies
`∑ φ(a_i) = ∑ φ(b_i)`. -/
def IsFreimanHom (k : ℕ) (A : Set G) (φ : G → H) : Prop :=
  ∀ a b : Fin k → G, (∀ i, a i ∈ A) → (∀ i, b i ∈ A) → ∑ i, a i = ∑ i, b i → ∑ i, φ (a i) = ∑ i, φ (b i)

/-- A global affine map: `φ(a + b - c) = φ(a) + φ(b) - φ(c)` ([GM] L266). -/
def IsAffineMap (φ : G → H) : Prop := ∀ a b c : G, φ (a + b - c) = φ a + φ b - φ c

/-- A global Freiman homomorphism of order 2 is an affine map ([GM] L270). -/
theorem isAffineMap_iff_isFreimanHom_univ (φ : G → H) : IsAffineMap φ ↔ IsFreimanHom 2 Set.univ φ := by
  constructor
  · intro h a b _ _ hab
    simp only [Fin.sum_univ_two] at hab ⊢
    have e : a 0 = b 0 + b 1 - a 1 := eq_sub_of_add_eq hab
    rw [e, h]
    abel
  · intro h a b c
    have := h ![a + b - c, c] ![a, b] (fun _ => trivial) (fun _ => trivial) (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [eq_sub_iff_add_eq]
    exact this

end freiman

section multi

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- **`GM.def-freiman-multihom`** ([GM] L262): `φ : A → H` is a Freiman multi-homomorphism of order `k`: for every direction `d`
and every choice `x` of the other coordinates, the slice map `y ↦ φ(x_{≠d}, y)` on `{y : (x_{≠d}, y) ∈ A}` is a Freiman
homomorphism of order `k`. -/
def IsFreimanMultihomOrder (k : ℕ) (A : Set (∀ i, G i)) (φ : (∀ i, G i) → H) : Prop :=
  ∀ (d : ι) (x : ∀ i, G i),
    IsFreimanHom k {y : G d | Function.update x d y ∈ A} (fun y => φ (Function.update x d y))

/-- [GM] L264: multi-homomorphisms (order `2`) are exactly `IsFreimanMultihom`. -/
theorem isFreimanMultihomOrder_two_iff (A : Set (∀ i, G i)) (φ : (∀ i, G i) → H) :
    IsFreimanMultihomOrder 2 A φ ↔ IsFreimanMultihom A φ := by
  constructor
  · intro h d x a₁ a₂ a₃ a₄ hq h₁ h₂ h₃ h₄
    have := h d x ![a₁, a₂] ![a₃, a₄]
      (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa)
      (by simpa [Fin.sum_univ_two] using hq)
    simpa [Fin.sum_univ_two] using this
  · intro h d x a b ha hb hab
    simp only [Fin.sum_univ_two] at hab ⊢
    exact h d x (a 0) (a 1) (b 0) (b 1) hab (ha 0) (ha 1) (hb 0) (hb 1)

/-- **`GM.def-affine-multiaffine`** ([GM] L266-L268): `φ : A → H` is multiaffine if for every direction `d` and every choice
`x` of the other coordinates, the slice map `y ↦ φ(x_{≠d}, y)` on `{y : (x_{≠d}, y) ∈ A}` is the restriction of an affine
map `G_d → H`. (`φ` is *global* when `A` is the whole product.) -/
def IsMultiaffineOn (A : Set (∀ i, G i)) (φ : (∀ i, G i) → H) : Prop :=
  ∀ (d : ι) (x : ∀ i, G i), ∃ α : G d → H, IsAffineMap α ∧ ∀ y : G d, Function.update x d y ∈ A →
    φ (Function.update x d y) = α y

/-- A global multiaffine map is `IsMultiaffine`. -/
theorem isMultiaffineOn_univ_iff (φ : (∀ i, G i) → H) : IsMultiaffineOn Set.univ φ ↔ IsMultiaffine φ := by
  constructor
  · intro h d x a b c
    obtain ⟨α, hα, hφ⟩ := h d x
    rw [hφ _ trivial, hφ _ trivial, hφ _ trivial, hφ _ trivial, hα]
  · intro h d x
    refine ⟨fun y => φ (Function.update x d y), fun a b c => h d x a b c, fun y _ => rfl⟩

end multi

section box

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- **`GM.def-box-norm`** ([GM] L4134-L4136): the box norm is `boxNormPow` (`‖f‖_{□^k}^{2^k} = 𝔼_{x,y}
∏_{I ⊆ [k]} Conj^{|I|} f(x_I, y_{[k]∖I})`, with `(x_I, y_{[k]∖I}) = I.piecewise x y`) and `boxNorm` (its `2^{-k}`-th power of
the norm); no second definition is introduced. -/
theorem boxNormPow_def (f : (∀ i, X i) → ℂ) :
    boxNormPow f = 𝔼 x, 𝔼 y, ∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (f (I.piecewise x y)) := rfl

end box

end GM
end RestrictedAPInverse
