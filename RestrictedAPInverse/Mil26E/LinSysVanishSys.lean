module

public import RestrictedAPInverse.Mil26E.LinSysVanishCore
public import RestrictedAPInverse.Mil26E.LinSysSplit
public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] §3: linear systems of varieties and the split of the components

Source passages (arXiv:2609.33733v2/multihom2.tex L985-L1021): the data of `lin-sys-vanishing` and
its quasirandom split.

* `LinSys`: a linear system of multilinear varieties `(V_a)_{a ∈ G_0}` for `α : G_{[0,k]} → F_p^r` (L986): the components are
  forms `α_j(a, x)` on `{0} ∪ supp j`, additive in `a ∈ G_0 = A`, with `supp j ⊆ [k]` nonempty (each `V_a` is a multilinear
  variety).
* `LinSys.zeroSet`, `LinSys.zeroSetQ`: the slices `V_a` and the parts `V^𝒬_a` cut out by the components whose coordinate set
  lies in a down-set `𝒬` (`V'_a`, `V''_a` in the proof, L1002, L1005).
* `LinSys.alphaI`, `LinSys.combA`: the components `α'` with coordinate set exactly `I` and their combinations `κ · α'`.
* `sys_split`: the split of the proof (L1010-L1012): the maximal independent combinations `σ_i = λ_i · α'` of large bias, the
  complementary combinations `ρ_j = μ_j · α'`.

Deviation from the printed split: "fails `η`-quasirandomness with respect to the `𝒫`-dependent forms and the forms of `W ∩ Z`"
is replaced by "bias `≥ η`" (of the combination itself). By Lovett's lemma (`dom_x`) every combination of small bias is
`η`-quasirandom with respect to those forms (the combination has coordinate set `{0} ∪ I`, which no coordinate set of the
other forms contains), so the printed split is coarser than the one used; the replacement removes the dependence on `W`, which
the theorem needs (`Z` depends only on the system, `s` and `c`), and closes the gap in the source at `remove-biased-part`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

/-- A linear system of multilinear varieties `(V_a)_{a ∈ G_0}` ([Mil26] L986): `α : G_{[0,k]} → F_p^r` is a mixed-linear
map whose `j`-th component is a form on `{0} ∪ supp j` (`supp j ⊆ ι` the coordinates in `[k]`) that is additive (linear) in the
`G_0 = A` coordinate. `supp j` is nonempty: each `V_a = {α(a, ·) = 0}` is a multilinear variety (homogeneous mixed-linear
map; a component depending only on `G_0` would make `V_a` empty for some `a`, which is not a multilinear variety). -/
structure LinSys (p : ℕ) (A : Type) [AddCommGroup A] {ι : Type} [DecidableEq ι] (G : ι → Type)
    [∀ i, AddCommGroup (G i)] (r : ℕ) where
  /-- The coordinates in `[k]` on which the `j`-th component depends. -/
  supp : Fin r → Finset ι
  /-- The `j`-th component `α_j(a, x)`. -/
  comp : Fin r → A → (∀ i, G i) → ZMod p
  supp_nonempty : ∀ j, (supp j).Nonempty
  isFormOn : ∀ j a, IsFormOn p (supp j) (comp j a)
  additive : ∀ j x (a b : A), comp j (a + b) x = comp j a x + comp j b x

namespace LinSys

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {r : ℕ}

/-- `V_a = {x : α(a, x) = 0}`. -/
def zeroSet (α : LinSys p A G r) (a : A) : Set (∀ i, G i) := {x | ∀ j, α.comp j a x = 0}

/-- The part `V^𝒬_a` of `V_a` cut out by the components whose coordinate set lies in `𝒬`. -/
def zeroSetQ (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (a : A) : Set (∀ i, G i) :=
  {x | ∀ j, α.supp j ∈ 𝒬 → α.comp j a x = 0}

/-- The components with coordinate set exactly `I`, the others replaced by `0`. -/
def alphaI (α : LinSys p A G r) (I : Finset ι) (j : Fin r) (a : A) (x : ∀ i, G i) : ZMod p :=
  if α.supp j = I then α.comp j a x else 0

/-- The combination `κ · α'` of the components with coordinate set `I`. -/
def combA (α : LinSys p A G r) (I : Finset ι) (κ : Fin r → ZMod p) (a : A) (x : ∀ i, G i) : ZMod p :=
  ∑ l, κ l * α.alphaI I l a x

lemma alphaI_isFormOn (α : LinSys p A G r) (I : Finset ι) (j : Fin r) (a : A) :
    IsFormOn p I (α.alphaI I j a) := by
  unfold alphaI
  by_cases h : α.supp j = I
  · simp only [h, ite_true]
    exact h ▸ α.isFormOn j a
  · simp only [h, ite_false]
    exact isFormOn_zero I

lemma alphaI_additive (α : LinSys p A G r) (I : Finset ι) (j : Fin r) (x : ∀ i, G i) (a b : A) :
    α.alphaI I j (a + b) x = α.alphaI I j a x + α.alphaI I j b x := by
  unfold alphaI
  by_cases h : α.supp j = I
  · simp only [h, ite_true]; exact α.additive j x a b
  · simp [h]

lemma combA_isFormOn (α : LinSys p A G r) (I : Finset ι) (κ : Fin r → ZMod p) (a : A) :
    IsFormOn p I (α.combA I κ a) := by
  unfold combA
  exact isFormOn_sum _ _ fun l _ => isFormOn_const_mul (α.alphaI_isFormOn I l a) _

lemma combA_additive (α : LinSys p A G r) (I : Finset ι) (κ : Fin r → ZMod p) (x : ∀ i, G i) (a b : A) :
    α.combA I κ (a + b) x = α.combA I κ a x + α.combA I κ b x := by
  unfold combA
  simp only [alphaI_additive, mul_add, Finset.sum_add_distrib]

end LinSys

/-- The bias of a function of `(a, x) ∈ A × G_{[k]}`. -/
def biasA {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, Fintype (G i)] (f : A → (∀ i, G i) → ZMod p) : ℂ :=
  𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (f a x)

section Split

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A] {ι : Type} [DecidableEq ι] [Fintype ι]
  {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- **`lin-sys-vanishing` (`quasirandom-split`)** ([Mil26] L1010-L1012), in the form needed by the proof of
`lin-sys-vanishing`: the maximal independent set `λ_1, …, λ_m` of the combinations `λ·α'` of bias at least `η`, completed by
`μ_1, …, μ_t` to a basis. The "bias" is the bias of the combination itself (as a form on `{0} ∪ I`), not the quasirandomness
with respect to the other forms: this makes the split independent of `W` and `Z` (see `dom_x`); every combination with a
nonzero `μ`-part has bias `< η`, and `{α' = 0} = {σ = 0} ∩ {ρ = 0}`. This is the engine of `quasirandom_split`
(`exists_maximal_split`, `not_mem_span_lam`) for the empty variety. -/
theorem sys_split (α : LinSys p A G r) (I : Finset ι) (η : ℝ) :
    ∃ (m t : ℕ) (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p), m + t = r ∧
      (∀ i, η ≤ ‖biasA (α.combA I (lam i))‖) ∧
      (∀ a x, (∀ l, α.alphaI I l a x = 0) ↔
        (∀ i, α.combA I (lam i) a x = 0) ∧ ∀ j, α.combA I (mu j) a x = 0) ∧
      (∀ (c : Fin m → ZMod p) (d : Fin t → ZMod p), d ≠ 0 →
        ‖biasA (fun a x => ∑ i, c i * α.combA I (lam i) a x + ∑ j, d j * α.combA I (mu j) a x)‖ < η) := by
  obtain ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, hspan⟩ :=
    exists_maximal_split (p := p) (s := r) (fun κ => η ≤ ‖biasA (α.combA I κ)‖)
  refine ⟨m, t, lam, mu, hmt, hB, ?_, ?_⟩
  · intro a x
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩ <;> simp [LinSys.combA, h]
    · rintro ⟨h1, h2⟩ l
      have hzero : combLin (fun l => α.alphaI I l a x) = 0 := by
        refine bs.ext fun k => ?_
        rcases k with i | j
        · rw [hl]; exact h1 i
        · rw [hm]; exact h2 j
      have := congrArg (fun f => f (Pi.single l 1)) hzero
      simpa [combLin, Pi.single_apply] using this
  · intro c d hd
    have hlin : ∀ a x, α.combA I (∑ i, c i • lam i + ∑ j, d j • mu j) a x =
        ∑ i, c i * α.combA I (lam i) a x + ∑ j, d j * α.combA I (mu j) a x := by
      intro a x
      show combLin (fun l => α.alphaI I l a x) (∑ i, c i • lam i + ∑ j, d j • mu j) = _
      simp [map_add, map_sum, map_smul, combLin, LinSys.combA]
    have hnot := not_mem_span_lam bs hl hm c d hd
    have : ¬ η ≤ ‖biasA (α.combA I (∑ i, c i • lam i + ∑ j, d j • mu j))‖ := fun h => hnot (hspan _ h)
    push Not at this
    have e : (fun a x => ∑ i, c i * α.combA I (lam i) a x + ∑ j, d j * α.combA I (mu j) a x) =
        α.combA I (∑ i, c i • lam i + ∑ j, d j • mu j) := by
      funext a x
      exact (hlin a x).symm
    rw [e]
    exact this

end Split

end RestrictedAPInverse.Mil26E
