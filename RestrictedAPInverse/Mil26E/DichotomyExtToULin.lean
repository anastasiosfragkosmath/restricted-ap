module

public import RestrictedAPInverse.Mil26E.DichotomyThetaPrime
public import RestrictedAPInverse.Mil26E.DichotomyGlue

/-!
# [Mil26] §3: linearity of a slice extension in one direction

Step `extension-to-U` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1183-L1199).

* `etu_sum_smul`: a map additive in the direction `d` on `{M = 0}` is `F_p`-linear there on finite combinations (the
  intermediate points stay in `{M = 0}`);
* `etu_ePrime_zero`: the point `e'` of L1187-L1189 is annihilated by every `ψ` that is multilinear on the slice and vanishes
  at the `e^{(l)}` (the hypothesis `θ(e') = 0` of `claim_formula_length_slice`).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section ExtToULin

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

lemma etu_update_smul_mem {s : ℕ} (M : MixedLinearMap p G s) (u : ∀ i, G i) (d : ι) (a : G d) (c : ZMod p)
    (h : Function.update u d a ∈ M.zeroSet) : Function.update u d (c • a) ∈ M.zeroSet := by
  intro j
  by_cases hd : d ∈ M.supp j
  · rw [(M.isFormOn j).map_update_smul hd u c a, h j, mul_zero]
  · rw [(M.isFormOn j).1 (Function.update u d (c • a)) (Function.update u d a) (fun i hi => by
      have : i ≠ d := fun h => hd (h ▸ hi)
      simp [Function.update_of_ne this])]
    exact h j

/-- A map additive in the direction `d` on `{M = 0}` is linear there: finite `F_p`-combinations. -/
lemma etu_sum_smul {s : ℕ} (M : MixedLinearMap p G s) {J : Set ι} {f : (∀ i, G i) → H}
    (hf : IsMultilinearOnCoords J M.zeroSet f) {d : ι} (hd : d ∈ J) (u : ∀ i, G i) (a0 : G d)
    (h0 : Function.update u d a0 ∈ M.zeroSet) {κ : Type} (s' : Finset κ) (c : κ → ZMod p) (a : κ → G d)
    (ha : ∀ j ∈ s', Function.update u d (a j) ∈ M.zeroSet) :
    Function.update u d (∑ j ∈ s', c j • a j) ∈ M.zeroSet ∧
      f (Function.update u d (∑ j ∈ s', c j • a j)) = ∑ j ∈ s', c j • f (Function.update u d (a j)) := by
  classical
  have hz : Function.update u d (0 : G d) ∈ M.zeroSet := by
    have := etu_update_smul_mem M u d a0 0 h0
    rwa [zero_smul] at this
  have hf0 : f (Function.update u d (0 : G d)) = 0 := by
    have := hf d hd u 0 0 hz hz (by rwa [add_zero])
    rw [add_zero] at this
    exact add_eq_left.1 this
  have hns : ∀ a : G d, Function.update u d a ∈ M.zeroSet → ∀ n : ℕ,
      Function.update u d (n • a) ∈ M.zeroSet ∧
        f (Function.update u d (n • a)) = n • f (Function.update u d a) := by
    intro a ha n
    induction n with
    | zero => simpa [hf0] using hz
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hm : Function.update u d (n • a + a) ∈ M.zeroSet := update_add_mem_zeroSet M u d _ _ ih1 ha
      refine ⟨by rwa [succ_nsmul], ?_⟩
      rw [succ_nsmul, succ_nsmul, ← ih2]
      exact (hf d hd u (n • a) a ih1 ha hm).symm
  have hsm : ∀ a : G d, Function.update u d a ∈ M.zeroSet → ∀ c : ZMod p,
      Function.update u d (c • a) ∈ M.zeroSet ∧
        f (Function.update u d (c • a)) = c • f (Function.update u d a) := by
    intro a ha c
    have e1 : (c.val : ZMod p) • a = c.val • a := Nat.cast_smul_eq_nsmul (ZMod p) c.val a
    have e2 : (c.val : ZMod p) • f (Function.update u d a) = c.val • f (Function.update u d a) :=
      Nat.cast_smul_eq_nsmul (ZMod p) c.val _
    rw [← ZMod.natCast_zmod_val c, e1, e2]
    exact hns a ha c.val
  induction s' using Finset.induction_on with
  | empty => simpa [hf0] using hz
  | insert j s hj ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
    obtain ⟨m1, m2⟩ := hsm (a j) (ha j (Finset.mem_insert_self _ _)) (c j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hm : Function.update u d (c j • a j + ∑ k ∈ s, c k • a k) ∈ M.zeroSet :=
      update_add_mem_zeroSet M u d _ _ m1 ih1
    refine ⟨hm, ?_⟩
    rw [← hf d hd u _ _ m1 ih1 hm, m2, ih2]

lemma etu_piecewise_eq_right {I : Finset ι} {y z : ∀ i, G i} (h : ∀ k ∉ I, y k = z k) :
    Iᶜ.piecewise y z = z := by
  funext k
  by_cases hk : k ∈ Iᶜ
  · simp [Finset.piecewise_eq_of_mem _ _ _ hk, h k (by simpa using hk)]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hk]

/-- The point `e'` of the source is annihilated by every `ψ` that is multilinear on the slice and vanishes at the
`e^{(l)}` ([Mil26] L1187-L1189). -/
lemma etu_ePrime_zero {s t : ℕ} (W : MixedLinearMap p G s) {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (ht : 0 < t) (e : Fin t → ∀ i, G i)
    (hed : ∀ l l' i, i ≠ i₀ → e l i = e l' i) (y : ∀ i, G i)
    (he : ∀ j, Iᶜ.piecewise y (e j) ∈ W.zeroSet) (f : (∀ i, G i) → H)
    (hfd : ∀ a b : ∀ i, G i, (∀ i ∈ I, a i = b i) → f a = f b)
    (hf : IsMultilinearOnCoords (I : Set ι) (W.slice Iᶜ y).zeroSet f) (hfe : ∀ l, f (e l) = 0) :
    f (ePrime I i₀ ρ ht e y) = 0 := by
  set e0 := e ⟨0, ht⟩ with he0
  set z0 := Iᶜ.piecewise y e0 with hz0
  have hP : ∀ j, Function.update z0 i₀ (e j i₀) = Iᶜ.piecewise y (e j) := by
    intro j
    rw [hz0, ← piecewise_update_of_mem hi₀, update_e_eq e ht hed j]
  have hmem : ∀ j, Function.update z0 i₀ (e j i₀) ∈ (W.slice Iᶜ y).zeroSet := by
    intro j
    rw [hP j, MixedLinearMap.mem_zeroSet_slice, piecewise_idem]
    exact he j
  have hePe : ePrime I i₀ ρ ht e y = Function.update z0 i₀ (∑ j, ρ j y • e j i₀) := by
    rw [ePrime, piecewise_update_of_mem hi₀]
  rw [hePe]
  obtain ⟨-, h2⟩ := etu_sum_smul (W.slice Iᶜ y) hf (Finset.mem_coe.2 hi₀) z0 (e ⟨0, ht⟩ i₀) (hmem _)
    Finset.univ (fun j => ρ j y) (fun j => e j i₀) (fun j _ => hmem j)
  rw [h2]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hP j, hfd _ (e j) (fun k hk => by simp [Finset.piecewise_eq_of_notMem _ _ _ (show k ∉ Iᶜ by simpa using hk)]),
    hfe j, smul_zero]

end ExtToULin

end RestrictedAPInverse.Mil26E
