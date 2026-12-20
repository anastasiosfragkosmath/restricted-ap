module

public import RestrictedKAP.PIT.Thm14S5Out
public import RestrictedKAP.PIT.Thm14S5Transfer

/-!
# (S5) at arity four, §5 of `Thm14S5.lean`: the terminal rows in the tensor language

The terminal state of `Thm14S5Out.lean` (`Fin4S`) is stated in the language of lists.  Here the
rows of the tensor language (`Holds`, `phi`, `BB` of `Thm14S5Row.lean`, with the dictionary
`tenOf`, `CoefL`, `TernL` of `Thm14S5Transfer.lean`) are translated:

* `boxFun`: a `Box4` as a family of subspaces; `fcd_boxFun`, `fcd_yBox_boxFun`.
* `pr_of_BB`: a sum of `k₂ + k₃ + k₄` binary-binary products has partition rank
  `≤ k₂ + k₃ + k₄`.
* `row_of_holds`: a row `Holds (tenOf f) c θ E N K X₀ 𝒰` with the family `𝒰` of all patterns,
  coefficients in the spaces of the list `𝔏'` and `BB E k₂ k₃ k₄` gives `f = E' + Φ` on
  `N ⊓ X₀`, with `E'` of partition rank `≤ k₂ + k₃ + k₄` and `Φ` in the ideal of `𝔏'`.
* `Fin4S.ofTensor`: the terminal state `Fin4S` from a terminal table of tensor rows, with
  `Xf = boxFun X₀`, `N h = boxFun (N h)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Ledger (idl gens GenLE inIdealOn_of_mem)
open RestrictedKAP.PIT.RanSteps.Three (cdim)
open RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T RestrictedKAP.PIT.Thm14.S5.Transfer

section OutT

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ m' : ℕ}
  {J₀ : Fin m₀ → Finset (Fin 4)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}
  {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}
  {Λ : Type} [AddCommGroup Λ]

/-- A `Box4` as a family of subspaces. -/
def boxFun (B : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) : ∀ i : Fin 4, Submodule (ZMod p) (G i)
  | 0 => B.s1
  | 1 => B.s2
  | 2 => B.s3
  | 3 => B.s4

theorem fcd_boxFun (X N : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) :
    fcd (boxFun X) (boxFun N) = cd4 X N := by
  simp [fcd, cd4, boxFun, Fin.sum_univ_four]

theorem fcd_yBox_boxFun (Y : ∀ i : Fin 4, Submodule (ZMod p) (G i))
    (X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) :
    fcd Y (boxFun X) = cd4 (toBox4 Y) X := by
  simp [fcd, cd4, boxFun, toBox4, Fin.sum_univ_four]

theorem compl01 : (Finset.univ \ {0, 1} : Finset (Fin 4)) = {2, 3} := by decide
theorem compl02 : (Finset.univ \ {0, 2} : Finset (Fin 4)) = {1, 3} := by decide
theorem compl03 : (Finset.univ \ {0, 3} : Finset (Fin 4)) = {1, 2} := by decide

theorem isFormOn_bil' {a b : Fin 4} (hab : a ≠ b) (A : Bil (ZMod p) (G a) (G b)) :
    IsFormOn p {a, b} (fun x : ∀ i, G i => A (x a) (x b)) :=
  isFormOn_bil hab (fun u v => A u v) (fun v u u' => by simp) (fun u v v' => by simp)

/-- A sum of binary-binary products has partition rank at most the number of the products. -/
theorem pr_of_BB {E : G 0 → G 1 → G 2 → G 3 → ZMod p} {k2 k3 k4 : ℕ} (hE : BB E k2 k3 k4) :
    CommonFactors.PartitionRankOnLE p Finset.univ
      (fun x : ∀ i, G i => E (x 0) (x 1) (x 2) (x 3)) (k2 + k3 + k4) := by
  obtain ⟨I2, I3, I4, _, _, _, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := hE
  refine RanSteps.Three.prOn_of_fintype (σ := I2 ⊕ I3 ⊕ I4) Finset.univ
    (Sum.elim (fun _ => {0, 1}) (Sum.elim (fun _ => {0, 2}) (fun _ => {0, 3})))
    (Sum.elim (fun i x => A2 i (x 0) (x 1))
      (Sum.elim (fun i x => A3 i (x 0) (x 2)) (fun i x => A4 i (x 0) (x 3))))
    (Sum.elim (fun i x => B2 i (x 2) (x 3))
      (Sum.elim (fun i x => B3 i (x 1) (x 3)) (fun i x => B4 i (x 1) (x 2)))) ?_ ?_ ?_
  · rintro (i | i | i)
    · refine ⟨(by decide : ({0, 1} : Finset (Fin 4)).Nonempty),
        (by decide : ({0, 1} : Finset (Fin 4)) ⊂ Finset.univ), isFormOn_bil' (by decide) (A2 i), ?_⟩
      show IsFormOn p (Finset.univ \ {0, 1}) _
      rw [compl01]
      exact isFormOn_bil' (by decide) (B2 i)
    · refine ⟨(by decide : ({0, 2} : Finset (Fin 4)).Nonempty),
        (by decide : ({0, 2} : Finset (Fin 4)) ⊂ Finset.univ), isFormOn_bil' (by decide) (A3 i), ?_⟩
      show IsFormOn p (Finset.univ \ {0, 2}) _
      rw [compl02]
      exact isFormOn_bil' (by decide) (B3 i)
    · refine ⟨(by decide : ({0, 3} : Finset (Fin 4)).Nonempty),
        (by decide : ({0, 3} : Finset (Fin 4)) ⊂ Finset.univ), isFormOn_bil' (by decide) (A4 i), ?_⟩
      show IsFormOn p (Finset.univ \ {0, 3}) _
      rw [compl03]
      exact isFormOn_bil' (by decide) (B4 i)
  · intro x
    rw [e]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring
  · simp only [Fintype.card_sum]
    omega

/-- **A terminal tensor row gives a terminal row** (in the language of lists). -/
theorem row_of_holds (hP' : ProperFactors p J' φ') {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p Finset.univ f) {c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    {θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hc : CoefL J' φ' c) (hθ : TernL J' φ' θ)
    {E : G 0 → G 1 → G 2 → G 3 → ZMod p} {k2 k3 k4 : ℕ} (hE : BB E k2 k3 k4)
    {N K X₀ : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    (h𝒰 : ∀ a b c d : Prop, 𝒰 a b c d) (h : Holds (tenOf f) c θ E N K X₀ 𝒰) :
    ∃ E' Φ : (∀ i, G i) → ZMod p,
      CommonFactors.PartitionRankOnLE p Finset.univ E' (k2 + k3 + k4) ∧ InIdealOf p J' φ' Φ ∧
      ∀ x : ∀ i, G i, (∀ i, x i ∈ boxFun N i) → (∀ i, x i ∈ boxFun X₀ i) → f x = E' x + Φ x := by
  refine ⟨fun x => E (x 0) (x 1) (x 2) (x 3), fun x => phi c θ (x 0) (x 1) (x 2) (x 3),
    pr_of_BB hE, ?_, fun x hN hX => ?_⟩
  · rw [← inIdealOn_univ_iff]
    exact inIdealOn_of_mem (phi_mem_idl hP' hc hθ)
  · have := h (x 0) ⟨hN 0, hX 0⟩ (x 1) ⟨hN 1, hX 1⟩ (x 2) ⟨hN 2, hX 2⟩ (x 3) ⟨hN 3, hX 3⟩
      (h𝒰 _ _ _ _)
    rw [tenOf_eval hf] at this
    rw [this]
    ring

/-- **The terminal state from a terminal table of tensor rows**: final list `𝔏'` (proper factors,
dominating `𝔏₀`), fixed box `X₀ ≤ yBox 𝔏'`, and for every good label a row with the family of
all patterns, coefficients in the spaces of `𝔏'` and at most `m h` binary-binary products. -/
def Fin4S.ofTensor {T : Λ → (∀ i, G i) → ZMod p} (hT : ∀ a, IsFormOn p Finset.univ (T a))
    (hP' : ProperFactors p J' φ') (hle : GenLE p (gens J₀ φ₀) (gens J' φ'))
    (X₀ : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (hX₀ : X₀.le (toBox4 (yBox J' φ')))
    (N : Λ → Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (m : Λ → ℕ) (good : Λ → Prop)
    (hrow : ∀ h, good h → ∃ (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
      (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (E : G 0 → G 1 → G 2 → G 3 → ZMod p)
      (K : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (k2 k3 k4 : ℕ),
      CoefL J' φ' c ∧ TernL J' φ' θ ∧ BB E k2 k3 k4 ∧ k2 + k3 + k4 ≤ m h ∧
        Holds (tenOf (T h)) c θ E (N h) K X₀ (fun _ _ _ _ => True)) :
    Fin4S J₀ φ₀ T where
  m' := m'
  J' := J'
  φ' := φ'
  hP := hP'
  hle := hle
  Xf := boxFun X₀
  hXf := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := hX₀
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  N := fun h => boxFun (N h)
  m := m
  good := good
  row := fun h hg => by
    obtain ⟨c, θ, E, K, k2, k3, k4, hc, hθ, hE, hk, hh⟩ := hrow h hg
    obtain ⟨E', Φ, ⟨r', hr', rest⟩, hΦ, heq⟩ :=
      row_of_holds hP' (hT h) hc hθ hE (fun _ _ _ _ => trivial) hh
    exact ⟨E', Φ, ⟨r', hr'.trans hk, rest⟩, hΦ, heq⟩

end OutT

end RestrictedKAP.PIT.Thm14.S5
