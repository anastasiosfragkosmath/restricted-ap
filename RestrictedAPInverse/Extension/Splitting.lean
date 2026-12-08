module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# [MultilinearExtensions] Lemma `splittingEqnLemma` and display `eqSplitOrth` (`arXiv:1906.04807v1/main.tex` L285-L318)

The lemma concerns a bilinear map `φ` on `B⁰ = {(x,y) ∈ U × V : β(x,y) = 0, ρ(x,y) = 0}` and nine points
`{x,z,u} × {y,w,v}`. It is stated here for an abstract domain `D ⊆ X × Y` of pairs and a map `φ : X → Y → H` that is
additive and homogeneous in each variable on `D` (`hadd₁ hadd₂ hhom₁ hhom₂`; for `D = B⁰` these are the hypothesis that `φ`
is bilinear on `B⁰`). The source remark "our hypotheses imply that all the points where we evaluate `φ` do indeed belong
to `B⁰`" is the hypothesis `hD`: every pair of combinations `(a_x x + a_z z + a_u u, b_y y + b_w w + b_v v)` with
`a_x b_y + a_z b_w + a_u b_v = 0` lies in `D`. This holds for `D = B⁰` when `(x,y), (z,w), (u,v)` have `ρ = 1`, the six
other points of the grid have `ρ = 0`, and all nine points of the grid lie in the variety `{β = 0}` (the source states
only that the three diagonal points lie in `B`; the other six are needed, as the application in `zeCancelation` provides).
The proof is the printed induction on `l` (for natural `l`, then `l = p ≡ 0`), written on coefficient vectors.
-/

@[expose] public section

namespace RestrictedAPInverse.Extension

variable (p : ℕ) {X Y H : Type*} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
  [Module (ZMod p) Y] [AddCommGroup H] [Module (ZMod p) H]

/-- The hypotheses of the splitting lemma, as a structure, to keep statements short. -/
structure SplitData (D : Set (X × Y)) (φ : X → Y → H) (x z u : X) (y w v : Y) : Prop where
  hadd₁ : ∀ a a' b, (a, b) ∈ D → (a', b) ∈ D → (a + a', b) ∈ D → φ a b + φ a' b = φ (a + a') b
  hadd₂ : ∀ a b b', (a, b) ∈ D → (a, b') ∈ D → (a, b + b') ∈ D → φ a b + φ a b' = φ a (b + b')
  hhom₁ : ∀ (c : ZMod p) a b, (a, b) ∈ D → φ (c • a) b = c • φ a b
  hhom₂ : ∀ (c : ZMod p) a b, (a, b) ∈ D → φ a (c • b) = c • φ a b
  hD : ∀ ax az au bx bz bu : ZMod p, ax * bx + az * bz + au * bu = 0 →
    (ax • x + az • z + au • u, bx • y + bz • w + bu • v) ∈ D

variable {p}

namespace SplitData

variable {D : Set (X × Y)} {φ : X → Y → H} {x z u : X} {y w v : Y}

/-- `φ` on the grid combinations. -/
def F (φ : X → Y → H) (x z u : X) (y w v : Y) (ax az au bx bz bu : ZMod p) : H :=
  φ (ax • x + az • z + au • u) (bx • y + bz • w + bu • v)

lemma F_add₁ (h : SplitData p D φ x z u y w v) {ax az au ax' az' au' bx bz bu : ZMod p}
    (h1 : ax * bx + az * bz + au * bu = 0) (h2 : ax' * bx + az' * bz + au' * bu = 0) :
    F φ x z u y w v (ax + ax') (az + az') (au + au') bx bz bu =
      F φ x z u y w v ax az au bx bz bu + F φ x z u y w v ax' az' au' bx bz bu := by
  have e : (ax + ax') • x + (az + az') • z + (au + au') • u =
      (ax • x + az • z + au • u) + (ax' • x + az' • z + au' • u) := by module
  unfold F
  rw [e, ← h.hadd₁ _ _ _ (h.hD _ _ _ _ _ _ h1) (h.hD _ _ _ _ _ _ h2)
    (by rw [← e]; exact h.hD _ _ _ _ _ _ (by linear_combination h1 + h2))]

lemma F_add₂ (h : SplitData p D φ x z u y w v) {ax az au bx bz bu bx' bz' bu' : ZMod p}
    (h1 : ax * bx + az * bz + au * bu = 0) (h2 : ax * bx' + az * bz' + au * bu' = 0) :
    F φ x z u y w v ax az au (bx + bx') (bz + bz') (bu + bu') =
      F φ x z u y w v ax az au bx bz bu + F φ x z u y w v ax az au bx' bz' bu' := by
  have e : (bx + bx') • y + (bz + bz') • w + (bu + bu') • v =
      (bx • y + bz • w + bu • v) + (bx' • y + bz' • w + bu' • v) := by module
  unfold F
  rw [e, ← h.hadd₂ _ _ _ (h.hD _ _ _ _ _ _ h1) (h.hD _ _ _ _ _ _ h2)
    (by rw [← e]; exact h.hD _ _ _ _ _ _ (by linear_combination h1 + h2))]

lemma F_hom₁ (h : SplitData p D φ x z u y w v) (c : ZMod p) {ax az au bx bz bu : ZMod p}
    (h1 : ax * bx + az * bz + au * bu = 0) :
    F φ x z u y w v (c * ax) (c * az) (c * au) bx bz bu = c • F φ x z u y w v ax az au bx bz bu := by
  have e : (c * ax) • x + (c * az) • z + (c * au) • u = c • (ax • x + az • z + au • u) := by module
  unfold F
  rw [e, h.hhom₁ _ _ _ (h.hD _ _ _ _ _ _ h1)]

lemma F_hom₂ (h : SplitData p D φ x z u y w v) (c : ZMod p) {ax az au bx bz bu : ZMod p}
    (h1 : ax * bx + az * bz + au * bu = 0) :
    F φ x z u y w v ax az au (c * bx) (c * bz) (c * bu) = c • F φ x z u y w v ax az au bx bz bu := by
  have e : (c * bx) • y + (c * bz) • w + (c * bu) • v = c • (bx • y + bz • w + bu • v) := by module
  unfold F
  rw [e, h.hhom₂ _ _ _ (h.hD _ _ _ _ _ _ h1)]

lemma F_add₁' (h : SplitData p D φ x z u y w v) {ax az au ax' az' au' ax'' az'' au'' bx bz bu : ZMod p}
    (hx : ax'' = ax + ax') (hz : az'' = az + az') (hu : au'' = au + au')
    (h1 : ax * bx + az * bz + au * bu = 0) (h2 : ax' * bx + az' * bz + au' * bu = 0) :
    F φ x z u y w v ax'' az'' au'' bx bz bu =
      F φ x z u y w v ax az au bx bz bu + F φ x z u y w v ax' az' au' bx bz bu := by
  subst hx hz hu; exact F_add₁ h h1 h2

lemma F_add₂' (h : SplitData p D φ x z u y w v) {ax az au bx bz bu bx' bz' bu' bx'' bz'' bu'' : ZMod p}
    (hx : bx'' = bx + bx') (hz : bz'' = bz + bz') (hu : bu'' = bu + bu')
    (h1 : ax * bx + az * bz + au * bu = 0) (h2 : ax * bx' + az * bz' + au * bu' = 0) :
    F φ x z u y w v ax az au bx'' bz'' bu'' =
      F φ x z u y w v ax az au bx bz bu + F φ x z u y w v ax az au bx' bz' bu' := by
  subst hx hz hu; exact F_add₂ h h1 h2

lemma F_hom₁' (h : SplitData p D φ x z u y w v) (c : ZMod p) {ax az au ax' az' au' bx bz bu : ZMod p}
    (hx : ax' = c * ax) (hz : az' = c * az) (hu : au' = c * au)
    (h1 : ax * bx + az * bz + au * bu = 0) :
    F φ x z u y w v ax' az' au' bx bz bu = c • F φ x z u y w v ax az au bx bz bu := by
  subst hx hz hu; exact F_hom₁ h c h1

lemma F_hom₂' (h : SplitData p D φ x z u y w v) (c : ZMod p) {ax az au bx bz bu bx' bz' bu' : ZMod p}
    (hx : bx' = c * bx) (hz : bz' = c * bz) (hu : bu' = c * bu)
    (h1 : ax * bx + az * bz + au * bu = 0) :
    F φ x z u y w v ax az au bx' bz' bu' = c • F φ x z u y w v ax az au bx bz bu := by
  subst hx hz hu; exact F_hom₂ h c h1

local notation "𝔽" => F (p := p) φ x z u y w v

/-- The right-hand side of the first display of `splittingEqnLemma`, on the grid. -/
local notation "RHS[" l "]" =>
  𝔽 1 (-1) 0 1 1 0 + (l - 1) • 𝔽 1 0 (-1) 1 0 1 - (l - 1) • 𝔽 0 1 (-1) 0 1 1 - (l - 1) • 𝔽 1 0 0 0 0 1 -
    (l ^ 2 - 1) • 𝔽 0 1 0 1 0 0 + (l - 1) • 𝔽 0 0 1 1 0 0 + (l - 1) • 𝔽 0 1 0 0 0 1 - (l - 1) • 𝔽 0 0 1 0 1 0

/-- The inductive step `P(l) → P(l+1)` of the printed proof. -/
lemma step (h : SplitData p D φ x z u y w v) (l : ZMod p)
    (IH : 𝔽 1 (-l) 0 l 1 0 = RHS[l]) : 𝔽 1 (-(l + 1)) 0 (l + 1) 1 0 = RHS[l + 1] := by
  have s1 : 𝔽 1 (-(l + 1)) 0 (l + 1) 1 1 = 𝔽 1 (-(l + 1)) 0 (l + 1) 1 0 + 𝔽 1 (-(l + 1)) 0 0 0 1 :=
    F_add₂' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s2 : 𝔽 1 (-(l + 1)) 0 0 0 1 = 𝔽 1 0 0 0 0 1 + 𝔽 0 (-(l + 1)) 0 0 0 1 :=
    F_add₁' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s2b : 𝔽 0 (-(l + 1)) 0 0 0 1 = (-(l + 1)) • 𝔽 0 1 0 0 0 1 :=
    F_hom₁' h _ (by ring) (by ring) (by ring) (by ring)
  have s3 : 𝔽 1 (-(l + 1)) 0 (l + 1) 1 1 = 𝔽 1 (-l) (-1) (l + 1) 1 1 + 𝔽 0 (-1) 1 (l + 1) 1 1 :=
    F_add₁' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s4 : 𝔽 0 (-1) 1 (l + 1) 1 1 = (-1 : ZMod p) • 𝔽 0 1 (-1) (l + 1) 1 1 :=
    F_hom₁' h _ (by ring) (by ring) (by ring) (by ring)
  have s5 : 𝔽 0 1 (-1) (l + 1) 1 1 = 𝔽 0 1 (-1) 0 1 1 + 𝔽 0 1 (-1) (l + 1) 0 0 :=
    F_add₂' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s5b : 𝔽 0 1 (-1) (l + 1) 0 0 = (l + 1) • 𝔽 0 1 (-1) 1 0 0 :=
    F_hom₂' h _ (by ring) (by ring) (by ring) (by ring)
  have s6 : 𝔽 0 1 (-1) 1 0 0 = 𝔽 0 1 0 1 0 0 + 𝔽 0 0 (-1) 1 0 0 :=
    F_add₁' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s6b : 𝔽 0 0 (-1) 1 0 0 = (-1 : ZMod p) • 𝔽 0 0 1 1 0 0 :=
    F_hom₁' h _ (by ring) (by ring) (by ring) (by ring)
  have s7 : 𝔽 1 (-l) (-1) (l + 1) 1 1 = 𝔽 1 (-l) (-1) l 1 0 + 𝔽 1 (-l) (-1) 1 0 1 :=
    F_add₂' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s8 : 𝔽 1 (-l) (-1) l 1 0 = 𝔽 1 (-l) 0 l 1 0 + 𝔽 0 0 (-1) l 1 0 :=
    F_add₁' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s8b : 𝔽 0 0 (-1) l 1 0 = (-1 : ZMod p) • 𝔽 0 0 1 l 1 0 :=
    F_hom₁' h _ (by ring) (by ring) (by ring) (by ring)
  have s9 : 𝔽 0 0 1 l 1 0 = 𝔽 0 0 1 l 0 0 + 𝔽 0 0 1 0 1 0 :=
    F_add₂' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s9b : 𝔽 0 0 1 l 0 0 = l • 𝔽 0 0 1 1 0 0 :=
    F_hom₂' h _ (by ring) (by ring) (by ring) (by ring)
  have s10 : 𝔽 1 (-l) (-1) 1 0 1 = 𝔽 1 0 (-1) 1 0 1 + 𝔽 0 (-l) 0 1 0 1 :=
    F_add₁' h (by ring) (by ring) (by ring) (by ring) (by ring)
  have s10b : 𝔽 0 (-l) 0 1 0 1 = (-l) • 𝔽 0 1 0 1 0 1 :=
    F_hom₁' h _ (by ring) (by ring) (by ring) (by ring)
  have s11 : 𝔽 0 1 0 1 0 1 = 𝔽 0 1 0 1 0 0 + 𝔽 0 1 0 0 0 1 :=
    F_add₂' h (by ring) (by ring) (by ring) (by ring) (by ring)
  linear_combination (norm := module) -s1 + s3 - s2 - s2b + s4 - s5 - s5b - (l + 1) • s6 - (l + 1) • s6b +
    s7 + s8 + s8b - s9 - s9b + s10 + s10b - l • s11 + IH

lemma display₁_nat (h : SplitData p D φ x z u y w v) :
    ∀ n : ℕ, 1 ≤ n → 𝔽 1 (-(n : ZMod p)) 0 (n : ZMod p) 1 0 = RHS[(n : ZMod p)] := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    push_cast
    exact step h _ ih

lemma display₁ [Fact p.Prime] (h : SplitData p D φ x z u y w v) (l : ZMod p) :
    𝔽 1 (-l) 0 l 1 0 = RHS[l] := by
  have hp : 1 ≤ l.val + p := by
    have := (Fact.out : p.Prime).pos
    omega
  have := display₁_nat h (l.val + p) hp
  simpa [ZMod.natCast_self] using this

end SplitData

open SplitData in
/-- **`MLExt.splittingEqnLemma`** ([MultilinearExtensions] Lemma `splittingEqnLemma`, `arXiv:1906.04807v1/main.tex`
L285-L318, first display), `F = F_p`, in the abstract form described in the module docstring: for every `l ∈ F_p`,
`φ(x - l z, l y + w) = φ(x - z, y + w) + (l-1) φ(x - u, y + v) - (l-1) φ(z - u, w + v) - (l-1) φ(x, v) - (l²-1) φ(z, y)
+ (l-1) φ(u, y) + (l-1) φ(z, v) - (l-1) φ(u, w)`. -/
theorem splittingEqnLemma [Fact p.Prime] {D : Set (X × Y)} {φ : X → Y → H} {x z u : X} {y w v : Y}
    (h : SplitData p D φ x z u y w v) (l : ZMod p) :
    φ (x - l • z) (l • y + w) = φ (x - z) (y + w) + (l - 1) • φ (x - u) (y + v) -
      (l - 1) • φ (z - u) (w + v) - (l - 1) • φ x v - (l ^ 2 - 1) • φ z y + (l - 1) • φ u y +
      (l - 1) • φ z v - (l - 1) • φ u w := by
  have h1 := display₁ h l
  have e : ∀ (a b c d e f : ZMod p) (X' : X) (Y' : Y),
      a • x + b • z + c • u = X' → d • y + e • w + f • v = Y' →
      F (p := p) φ x z u y w v a b c d e f = φ X' Y' := by
    intro a b c d e f X' Y' hX hY
    unfold F; rw [hX, hY]
  rw [e 1 (-l) 0 l 1 0 (x - l • z) (l • y + w) (by module) (by module)] at h1
  rw [e 1 (-1) 0 1 1 0 (x - z) (y + w) (by module) (by module),
    e 1 0 (-1) 1 0 1 (x - u) (y + v) (by module) (by module),
    e 0 1 (-1) 0 1 1 (z - u) (w + v) (by module) (by module),
    e 1 0 0 0 0 1 x v (by module) (by module), e 0 1 0 1 0 0 z y (by module) (by module),
    e 0 0 1 1 0 0 u y (by module) (by module), e 0 1 0 0 0 1 z v (by module) (by module),
    e 0 0 1 0 1 0 u w (by module) (by module)] at h1
  exact h1

open SplitData in
/-- **`MLExt.eq.eqSplitOrth`** ([MultilinearExtensions] display `eqSplitOrth`, `arXiv:1906.04807v1/main.tex` L292): the
splitting identity in the form used for the orthogonal point, obtained from `splittingEqnLemma` at `l = 0`:
`φ(x - l z, l y + w) = l φ(x - u, y + v) - l φ(z - u, w + v) + φ(x, w) - l φ(x, v) - l² φ(z, y) + l φ(u, y)
+ l φ(z, v) - l φ(u, w)`. -/
theorem eqSplitOrth [Fact p.Prime] {D : Set (X × Y)} {φ : X → Y → H} {x z u : X} {y w v : Y}
    (h : SplitData p D φ x z u y w v) (l : ZMod p) :
    φ (x - l • z) (l • y + w) = l • φ (x - u) (y + v) - l • φ (z - u) (w + v) + φ x w - l • φ x v -
      l ^ 2 • φ z y + l • φ u y + l • φ z v - l • φ u w := by
  have h1 := splittingEqnLemma h l
  have h0 := splittingEqnLemma h 0
  simp only [zero_smul, sub_zero, zero_add] at h0
  rw [h1]
  linear_combination (norm := module) -h0

end RestrictedAPInverse.Extension
