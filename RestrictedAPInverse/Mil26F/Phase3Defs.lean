module

public import RestrictedAPInverse.Mil26F.GCSRemoval
public import RestrictedAPInverse.Mil26E.LinSysSplit
public import RestrictedAPInverse.Rank.Downset
public import RestrictedAPInverse.Rank.Basic
public import RestrictedAPInverse.Multilinear.Variety
public import RestrictedAPInverse.Multilinear.Rank

/-!
# [Mil26] Phase 3: the data of Proposition `inductivemlbogstep`

Shared definitions for the regularization claim `mlbogregularization` (arXiv:2609.33733v2/multihom2.tex L1523-L1567) of the
proof of Proposition `inductivemlbogstep` (L1493-L1501).

* `MLBogData p k m r G₀ G` ([Mil26] L1493-L1503): the index type is `Fin k` (`[k]`), the spaces are `G : Fin k → Type` and
  `G₀`; the forms `θ_i : G₀ × G_{I_i} → F_p` (a form on `I_i` for each `x`, additive in `x`) and `γ_i : G_{J_i} → F_p`
  for `i ∈ [m]`; for each `x ∈ G₀` the sets `A_x, B_x ⊆ [m]` of size at most `r`; the down-set `𝒟` with the maximal set
  `I ∈ 𝒟`; the `(𝒟 ∖ {I})`-dependent mixed-linear maps `V'_x` (`r` components each, homogeneous or zero) and the forms
  `α_x : G_I → F_p^r` (`r` components, forms on `I`), so that `V_x = V'_x ∩ ({α_x = 0} × G_{[k] ∖ I})`.
* `padVar`: the variety `{y : ∀ i ∈ A, Φ_i(y) = 0}` of a family of forms with an index set `A ⊆ [m]`, written as a
  mixed-linear map with `m` components (the components outside `A` have empty coordinate set and are `0`).
* `MLBogData.Cvar`, `Lvar`: `C_x`, `L_x` ([Mil26] L1493-L1500); `Dvar a x`: `D_{a,x} = (C_{x+a} ∩ C_x) ∩ (L_{x+a} ∩ L_x) ∩
  (V'_{x+a} ∩ V'_x)` (L1511-L1513) as the `zeroSet` of an `append`; `Dpair a x y`: `D_{a,x} ∩ D_{a,y}`;
  `Dslice a x y κ z z'`: `(D_{a,x} ∩ D_{a,y})_{z_κ} ∩ (D_{a,x} ∩ D_{a,y})_{z'_κ}` (slices at the coordinate `κ`).
* `MLBogData.Mform μ μ' ν ν' a x y`: `μ·α_{x+a} + μ'·α_x + ν·α_{y+a} + ν'·α_y`. Note that the printed
  `μ'·α_{x+a}` in (ii) at L1527, L1542, L1547, L1554 means `μ'·α_x`.
* `lamSpan`: `Λ_x = ⟨λ_{x,1}, …, λ_{x,s_x}⟩` (L1523).
* `MLBogData.CondII`: condition **(ii)** of `mlbogregularization` (L1527-L1529), literally: for all but at most
  `η |G₀|³` additive quadruples `(x+a, x, y+a, y)` in `X` (triples `(a, x, y)`), whenever `μ ∉ Λ_{x+a}` or `μ' ∉ Λ_x` or
  `ν ∉ Λ_{y+a}` or `ν' ∉ Λ_y`, for every direction `κ ∉ I` the form `M` is `η`-quasirandom with respect to the slices
  `(D_{a,x} ∩ D_{a,y})_{z_κ} ∩ (D_{a,x} ∩ D_{a,y})_{z'_κ}` for all but at most `η |G_κ|²` pairs `(z_κ, z'_κ)`.
  Here `Λ : G₀ → Submodule` is arbitrary (in the application it is `lamSpan`).

The slice at the point `z ∈ G_κ` is the slice of the mixed-linear map at the point `ptAt κ z` (`Function.update 0 κ z`) in
the coordinate set `{κ}` (`MixedLinearMap.slice`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E

section Pad

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {m : ℕ}

/-- The variety `{y : ∀ i ∈ A, Φ_i(y) = 0}` of the forms `Φ_i` (a form on `J_i`) indexed by `A ⊆ [m]`, as a mixed-linear
map with `m` components: the components outside `A` have empty coordinate set and are `0`. -/
def padVar (J : Fin m → Finset ι) (Φ : Fin m → (∀ i, G i) → ZMod p) (hΦ : ∀ i, IsFormOn p (J i) (Φ i))
    (A : Finset (Fin m)) : MixedLinearMap p G m where
  supp i := if i ∈ A then J i else ∅
  comp i := if i ∈ A then Φ i else fun _ => 0
  isFormOn i := by
    by_cases h : i ∈ A
    · simpa only [h, ↓reduceIte] using hΦ i
    · simpa only [h, ↓reduceIte] using Rank.isFormOn_zero (p := p) (G := G) ∅

lemma mem_zeroSet_padVar (J : Fin m → Finset ι) (Φ : Fin m → (∀ i, G i) → ZMod p)
    (hΦ : ∀ i, IsFormOn p (J i) (Φ i)) (A : Finset (Fin m)) (y : ∀ i, G i) :
    y ∈ (padVar J Φ hΦ A).zeroSet ↔ ∀ i ∈ A, Φ i y = 0 := by
  unfold MixedLinearMap.zeroSet padVar
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · simpa [hi] using h i
  · by_cases hi : i ∈ A
    · simpa [hi] using h i hi
    · simp [hi]

end Pad

/-- **The data of Proposition `inductivemlbogstep`** ([Mil26] L1493-L1503, with the notation of L1505-L1513): see the module
docstring. The varieties are `C_x = {γ_i = 0 : i ∈ A_x}`, `L_x = {θ_i(x, ·) = 0 : i ∈ B_x}` and `V_x = V'_x ∩ {α_x = 0}`. -/
structure MLBogData (p k m r : ℕ) (G₀ : Type) (G : Fin k → Type) [AddCommGroup G₀] [∀ i, AddCommGroup (G i)] where
  /-- The coordinate sets `I_i` of the forms `θ_i : G₀ × G_{I_i} → F_p`. -/
  Iθ : Fin m → Finset (Fin k)
  /-- The coordinate sets `J_i` of the forms `γ_i : G_{J_i} → F_p`. -/
  Jγ : Fin m → Finset (Fin k)
  /-- The forms `θ_i(x, ·)`. -/
  θ : Fin m → G₀ → (∀ i, G i) → ZMod p
  /-- The forms `γ_i`. -/
  γ : Fin m → (∀ i, G i) → ZMod p
  θ_form : ∀ i x, IsFormOn p (Iθ i) (θ i x)
  /-- `θ_i` is additive (multilinear) in `x`. -/
  θ_add : ∀ i x x' w, θ i (x + x') w = θ i x w + θ i x' w
  γ_form : ∀ i, IsFormOn p (Jγ i) (γ i)
  /-- The index sets `A_x`, `B_x ⊆ [m]` of size at most `r`. -/
  A : G₀ → Finset (Fin m)
  B : G₀ → Finset (Fin m)
  A_card : ∀ x, (A x).card ≤ r
  B_card : ∀ x, (B x).card ≤ r
  /-- The down-set `𝒟 ⊆ 𝒫[k]` and its maximal set `I`. -/
  𝒟 : Finset (Finset (Fin k))
  down : Rank.IsDownSet 𝒟
  I : Finset (Fin k)
  I_mem : I ∈ 𝒟
  I_max : ∀ J ∈ 𝒟, I ⊆ J → J = I
  /-- The `(𝒟 ∖ {I})`-dependent varieties `V'_x` (`r` components, each homogeneous or zero). -/
  V' : G₀ → MixedLinearMap p G r
  V'_dep : ∀ x j, (V' x).supp j ∈ 𝒟.erase I
  V'_adm : ∀ x j, ((V' x).supp j).Nonempty ∨ ∀ w, (V' x).comp j w = 0
  /-- The forms `α_x : G_I → F_p^r` (components `α_x j`, forms on `I`). -/
  α : G₀ → Fin r → (∀ i, G i) → ZMod p
  α_form : ∀ x j, IsFormOn p I (α x j)

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]

/-- The point of `G_{[k]}` with the coordinate `κ` equal to `z` and the others `0`. -/
def ptAt (κ : Fin k) (z : G κ) : ∀ i, G i := Function.update 0 κ z

/-- `C_x = {y : ∀ i ∈ A_x, γ_i(y) = 0}` ([Mil26] L1495). -/
def Cvar (d : MLBogData p k m r G₀ G) (x : G₀) : MixedLinearMap p G m :=
  padVar d.Jγ d.γ d.γ_form (d.A x)

/-- `L_x = {y : ∀ i ∈ B_x, θ_i(x, y) = 0}` ([Mil26] L1495). -/
def Lvar (d : MLBogData p k m r G₀ G) (x : G₀) : MixedLinearMap p G m :=
  padVar d.Iθ (fun i => d.θ i x) (fun i => d.θ_form i x) (d.B x)

/-- The variety `{α_x = 0} × G_{[k] ∖ I}` (`r` components, each a form on `I`). -/
def alphaVar (d : MLBogData p k m r G₀ G) (x : G₀) : MixedLinearMap p G r where
  supp _ := d.I
  comp j := d.α x j
  isFormOn j := d.α_form x j

/-- `V_x = V'_x ∩ ({α_x = 0} × G_{[k] ∖ I})` ([Mil26] L1508-L1509). -/
def Vvar (d : MLBogData p k m r G₀ G) (x : G₀) : MixedLinearMap p G (r + r) :=
  (d.V' x).append (d.alphaVar x)

/-- The number of components of `D_{a,x}`. -/
abbrev DN (m r : ℕ) : ℕ := (m + m) + ((m + m) + (r + r))

/-- **`D_{a,x}`** ([Mil26] L1511-L1513): `D_{a,x} = (C_{x+a} ∩ C_x) ∩ (L_{x+a} ∩ L_x) ∩ (V'_{x+a} ∩ V'_x)`, as an `append`. -/
def Dvar (d : MLBogData p k m r G₀ G) (a x : G₀) : MixedLinearMap p G (DN m r) :=
  ((d.Cvar (x + a)).append (d.Cvar x)).append
    (((d.Lvar (x + a)).append (d.Lvar x)).append ((d.V' (x + a)).append (d.V' x)))

/-- `D_{a,x} ∩ D_{a,y}`. -/
def Dpair (d : MLBogData p k m r G₀ G) (a x y : G₀) : MixedLinearMap p G (DN m r + DN m r) :=
  (d.Dvar a x).append (d.Dvar a y)

/-- `(D_{a,x} ∩ D_{a,y})_{z_κ} ∩ (D_{a,x} ∩ D_{a,y})_{z'_κ}` ([Mil26] L1527-L1528): the slices at the coordinate `κ`. -/
def Dslice (d : MLBogData p k m r G₀ G) (a x y : G₀) (κ : Fin k) (z z' : G κ) :
    MixedLinearMap p G ((DN m r + DN m r) + (DN m r + DN m r)) :=
  ((d.Dpair a x y).slice {κ} (ptAt κ z)).append ((d.Dpair a x y).slice {κ} (ptAt κ z'))

/-- The form `M = μ·α_{x+a} + μ'·α_x + ν·α_{y+a} + ν'·α_y` of condition (ii) (the printed second term
`μ'·α_{x+a}` means `μ'·α_x`). -/
def Mform (d : MLBogData p k m r G₀ G) (μ μ' ν ν' : Fin r → ZMod p) (a x y : G₀) : (∀ i, G i) → ZMod p :=
  fun w => comb (d.α (x + a)) μ w + comb (d.α x) μ' w + comb (d.α (y + a)) ν w + comb (d.α y) ν' w

end MLBogData

/-- `Λ_x = ⟨λ_{x,1}, …, λ_{x,s_x}⟩`, the span of the independent vectors `λ_{x,i} ∈ F_p^r` ([Mil26] L1523). -/
def lamSpan {p r : ℕ} {G₀ : Type} {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (x : G₀) :
    Submodule (ZMod p) (Fin r → ZMod p) :=
  Submodule.span (ZMod p) (Set.range (lam x))

section CondII

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- The conclusion of condition (ii) for the triple `(a, x, y)` ([Mil26] L1527-L1529): for all `μ, μ', ν, ν'` with
`μ ∉ Λ_{x+a}` or `μ' ∉ Λ_x` or `ν ∉ Λ_{y+a}` or `ν' ∉ Λ_y`, and all `κ ∉ I`, the form `M` is `η`-quasirandom with
respect to `(D_{a,x} ∩ D_{a,y})_{z_κ} ∩ (D_{a,x} ∩ D_{a,y})_{z'_κ}` for all but at most `η |G_κ|²` pairs `(z_κ, z'_κ)`. -/
def MLBogData.GoodTriple (d : MLBogData p k m r G₀ G) (η : ℝ) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p))
    (a x y : G₀) : Prop :=
  ∀ μ μ' ν ν' : Fin r → ZMod p, (μ ∉ Λ (x + a) ∨ μ' ∉ Λ x ∨ ν ∉ Λ (y + a) ∨ ν' ∉ Λ y) →
    ∀ κ : Fin k, κ ∉ d.I →
      (((Finset.univ : Finset (G κ × G κ)).filter fun π =>
          ¬ IsQuasirandomWrt p η (d.Mform μ μ' ν ν' a x y) (d.Dslice a x y κ π.1 π.2)).card : ℝ) ≤
        η * (Fintype.card (G κ) : ℝ) ^ 2

open Classical in
/-- **Condition (ii) of `mlbogregularization`** ([Mil26] L1527-L1529): all but at most `η |G₀|³` additive quadruples
`(x+a, x, y+a, y)` in `X` (triples `(a, x, y)` with `x + a, x, y + a, y ∈ X`) are good. -/
def MLBogData.CondII (d : MLBogData p k m r G₀ G) (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p))
    (η : ℝ) : Prop :=
  (((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun τ =>
      τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧
        ¬ d.GoodTriple η Λ τ.1 τ.2.1 τ.2.2).card : ℝ) ≤ η * (Fintype.card G₀ : ℝ) ^ 3

end CondII

end RestrictedAPInverse.Mil26F
