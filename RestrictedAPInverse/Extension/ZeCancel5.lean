module

public import RestrictedAPInverse.Extension.ZeCancel4

/-!
# [MultilinearExtensions] Proposition `zeCancelation`, part 5: the two-coordinate instance
`nonzeroPtLemma` is applied on the product `G_{c1} × G_{c2}`, realised as the index type `↥{c1, c2}`: `extPt W y` is the
point of `G_{[k]}` that agrees with `y` on `{c1, c2}` and with `W` elsewhere. Forms `f ∘ extPt` are multilinear when `f`
is additive in the coordinates `c1, c2` (`isFormOn_extPt`), and `expect_extPt` computes the average over `↥{c1, c2}` as the
iterated average over `(y_{c1}, y_{c2})` that appears in `innerAvg`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}

/-- The two-element set of coordinates. -/
abbrev sPair (c1 c2 : ι) : Finset ι := {c1, c2}

/-- The coordinate `c1` as an element of `↥{c1, c2}`. -/
def i1 (c1 c2 : ι) : ↥(sPair c1 c2) := ⟨c1, by simp [sPair]⟩

/-- The coordinate `c2` as an element of `↥{c1, c2}`. -/
def i2 (c1 c2 : ι) : ↥(sPair c1 c2) := ⟨c2, by simp [sPair]⟩

/-- The point agreeing with `y` on `{c1, c2}` and with `W` elsewhere. -/
def extPt (c1 c2 : ι) (W : ∀ i, G i) (y : ∀ i : ↥(sPair c1 c2), G i.1) : ∀ i, G i :=
  fun j => if h : j ∈ sPair c1 c2 then y ⟨j, h⟩ else W j

lemma extPt_update (c1 c2 : ι) (W : ∀ i, G i) (y : ∀ i : ↥(sPair c1 c2), G i.1) (i : ↥(sPair c1 c2))
    (a : G i.1) :
    extPt c1 c2 W (Function.update y i a) = Function.update (extPt c1 c2 W y) i.1 a := by
  obtain ⟨i, hi⟩ := i
  funext j
  by_cases hj : j = i
  · subst hj; simp [extPt, hi]
  · by_cases h : j ∈ sPair c1 c2
    · have hne : (⟨j, h⟩ : ↥(sPair c1 c2)) ≠ ⟨i, hi⟩ := fun h' => hj (by simpa using h')
      simp [extPt, h, hj, Function.update_of_ne hne]
    · simp [extPt, h, hj]

lemma extPt_pair (c1 c2 : ι) (hc : c1 ≠ c2) (W : ∀ i, G i) (y : ∀ i : ↥(sPair c1 c2), G i.1) (a : G c1)
    (b : G c2) :
    extPt c1 c2 W (Function.update (Function.update y (i1 c1 c2) a) (i2 c1 c2) b) = pt2 W c1 c2 a b := by
  funext j
  by_cases h2 : j = c2
  · subst h2; simp [extPt, pt2, i2]
  · by_cases h1 : j = c1
    · subst h1
      have hne : (i1 j c2) ≠ i2 j c2 := fun h => hc (by simpa [i1, i2] using h)
      simp [extPt, pt2, i1, i2, hc, Function.update_of_ne h2]
    · have h : j ∉ sPair c1 c2 := by simp [h1, h2]
      simp [extPt, pt2, h, h1, h2, Function.update_of_ne h1, Function.update_of_ne h2]

lemma isFormOn_extPt (c1 c2 : ι) (W : ∀ i, G i) {f : (∀ i, G i) → ZMod p}
    (hadd : ∀ c ∈ sPair c1 c2, ∀ (x : ∀ i, G i) (a b : G c),
      f (Function.update x c (a + b)) = f (Function.update x c a) + f (Function.update x c b)) :
    IsFormOn (ι := ↥(sPair c1 c2)) (G := fun i : ↥(sPair c1 c2) => G i.1) p Finset.univ
      (fun y => f (extPt c1 c2 W y)) := by
  refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    subst this; rfl
  · simp only [extPt_update]
    exact hadd i.1 i.2 _ a b

/-- The average over `↥{c1, c2}` is the iterated average over `(y_{c1}, y_{c2})`. -/
lemma expect_extPt (c1 c2 : ι) (hc : c1 ≠ c2) (W : ∀ i, G i) (F : (∀ i, G i) → ℂ) :
    𝔼 y : (∀ i : ↥(sPair c1 c2), G i.1), F (extPt c1 c2 W y) =
      𝔼 a : G c1, 𝔼 b : G c2, F (pt2 W c1 c2 a b) := by
  let H : (∀ i : ↥(sPair c1 c2), G i.1) → ℂ := fun y => F (extPt c1 c2 W y)
  have h1 := expect_expect_update (G := fun i : ↥(sPair c1 c2) => G i.1) H (i2 c1 c2)
  let K : (∀ i : ↥(sPair c1 c2), G i.1) → ℂ := fun y => 𝔼 b : G c2, H (Function.update y (i2 c1 c2) b)
  have h2 := expect_expect_update (G := fun i : ↥(sPair c1 c2) => G i.1) K (i1 c1 c2)
  calc 𝔼 y : (∀ i : ↥(sPair c1 c2), G i.1), F (extPt c1 c2 W y) = 𝔼 y, H y := rfl
    _ = 𝔼 y, K y := h1.symm
    _ = 𝔼 y : (∀ i : ↥(sPair c1 c2), G i.1), 𝔼 a : G c1, K (Function.update y (i1 c1 c2) a) := h2.symm
    _ = 𝔼 y : (∀ i : ↥(sPair c1 c2), G i.1), 𝔼 a : G c1, 𝔼 b : G c2, F (pt2 W c1 c2 a b) := by
        refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun a _ =>
          Finset.expect_congr rfl fun b _ => ?_
        show F (extPt c1 c2 W (Function.update (Function.update y (i1 c1 c2) a) (i2 c1 c2) b)) = _
        rw [extPt_pair c1 c2 hc]
    _ = 𝔼 a : G c1, 𝔼 b : G c2, F (pt2 W c1 c2 a b) := by simp

lemma extPt_eq_pt2 (c1 c2 : ι) (hc : c1 ≠ c2) (W : ∀ i, G i) (y : ∀ i : ↥(sPair c1 c2), G i.1) :
    extPt c1 c2 W y = pt2 W c1 c2 (y (i1 c1 c2)) (y (i2 c1 c2)) := by
  have := extPt_pair c1 c2 hc W y (y (i1 c1 c2)) (y (i2 c1 c2))
  rw [Function.update_eq_self, Function.update_eq_self] at this
  exact this

end RestrictedAPInverse.Extension
