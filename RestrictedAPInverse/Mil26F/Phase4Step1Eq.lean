module

public import RestrictedAPInverse.Mil26F.Phase4Step1Chain
public import RestrictedAPInverse.Mil26F.Phase1Step1Dens

/-!
# [Mil26] Phase 4, `ph4step1`: the chain equality

Chain equality claim in `ph4step1` (arXiv:2609.33733v2/multihom2.tex L1771-L1780).

* `ph4s1_chain_eq`: if every quadruple of `QV α φ X S` has its form vanishing on `S ∩ ⋂ V_{q_j}`, then for `y ∈ 𝒵_{ℓ+1}^{(a)}`
  (`absgZ`) and `z ∈ S ∩ ⋂ V_{a_j} ∩ ⋂ V_{y_j}` we have `∑ (-1)^{i+1} φ_{a_i}(z) = ∑ (-1)^{i+1} φ_{y_i}(z)`. The induction follows
  the recursion of `absgZ`: the difference of the relations for `ℓ` and `ℓ - 1` is `± (q₂ + q₃)` (`sgn_step`); every intermediate
  element is a signed sum of entries of `a` and `y`, so `z` lies in its variety (`V_x` depends linearly on `x`).
* `ph4s1_absgZ_sum`: `∑ (-1)^{i+1} a_i = ∑ (-1)^{i+1} y_i` for `y ∈ 𝒵_{ℓ+1}^{(a)}` (the "first property": `y` is an additive
  tuple when `a` is).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section ChainEq

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] {H : Type} [AddCommGroup H] {r : ℕ}

/-- **The chain equality claim of `ph4step1`** ([Mil26] L1771-L1780): the chain equality for the collections `𝒵_{ℓ+1}^{(a)}` built
from `QV α φ X S`, on `S ∩ ⋂ V_{a_j} ∩ ⋂ V_{y_j}`. -/
theorem ph4s1_chain_eq (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (S : Set (∀ i, G i)) :
    ∀ (ℓ : ℕ) (a : Fin (ℓ + 1) → G₀) (y : Fin (3 * (ℓ + 1)) → G₀),
      y ∈ absgZ (X : Set G₀) (QV α φ X S) ℓ a → ∀ z ∈ S, (∀ j, z ∈ α.zeroSet (a j)) →
        (∀ j, z ∈ α.zeroSet (y j)) → sgnMap φ a z = sgnMap φ y z := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro a y hy z hzS hza hzy
    have hq : (a 0, y 0, y 2, y 1) ∈ QV α φ X S := hy.2
    have h := hq.2.2.2.2.2 z hzS (hza 0) (hzy 0) (hzy 2) (hzy 1)
    rw [← sub_eq_zero]
    have : sgnMap φ a z - sgnMap φ y z = - qformV φ (a 0, y 0, y 2, y 1) z := by
      simp only [sgnMap, qformV, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      simp
      abel
    rw [this, h, neg_zero]
  | succ ℓ ih =>
    intro a y hy z hzS hza hzy
    obtain ⟨hA, hsum, hq2, hq3, hrec⟩ := hy
    set al := a (Fin.last _) with hal
    have hzal : z ∈ α.zeroSet al := hza _
    have hz2 : z ∈ α.zeroSet (y ⟨3 * ℓ + 2, by omega⟩) := hzy _
    have hz3 : z ∈ α.zeroSet (y ⟨3 * ℓ + 3, by omega⟩) := hzy _
    have hz4 : z ∈ α.zeroSet (y ⟨3 * ℓ + 4, by omega⟩) := hzy _
    have hz5 : z ∈ α.zeroSet (y ⟨3 * ℓ + 5, by omega⟩) := hzy _
    have e2 := hq2.2.2.2.2.2 z hzS hzal (linSys_mem_sub α (linSys_mem_add α hzal hz4) hz5) hz5 hz4
    have e3 := hq3.2.2.2.2.2 z hzS hz2
      (linSys_mem_add α (linSys_mem_sub α (linSys_mem_add α (linSys_mem_sub α hz2 hz3) hz4) hz5) hzal) hz3
      (linSys_mem_add α (linSys_mem_sub α hz4 hz5) hzal)
    have hV' : ∀ j, z ∈ α.zeroSet ((Fin.snoc (α := fun _ => G₀)
        (fun j : Fin (3 * ℓ + 2) => y (Fin.castLE (by omega) j))
        (al + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
          - y ⟨3 * ℓ + 5, by omega⟩) : Fin (3 * (ℓ + 1)) → G₀) j) := by
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]
        exact linSys_mem_sub α (linSys_mem_add α (linSys_mem_sub α (linSys_mem_add α hzal hz2) hz3) hz4) hz5
      · rw [Fin.snoc_castSucc]
        exact hzy _
    have hih := ih (Fin.init a) _ hrec z hzS (fun j => hza _) hV'
    have hstep := sgn_step φ ℓ a y z
    rw [← sub_eq_zero, hstep, sub_eq_zero.2 hih, zero_add]
    have e2' : (φ (a (Fin.last _)) z
          - φ (a (Fin.last _) + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩) z
          - φ (y ⟨3 * ℓ + 5, by omega⟩) z + φ (y ⟨3 * ℓ + 4, by omega⟩) z) = 0 := e2
    have e3' : (φ (y ⟨3 * ℓ + 2, by omega⟩) z
          - φ (y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩
            + a (Fin.last _)) z
          - φ (y ⟨3 * ℓ + 3, by omega⟩) z
          + φ (y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩ + a (Fin.last _)) z) = 0 := e3
    rw [e2', e3', add_zero, smul_zero]

/-- The sum condition of `absgZ`: `∑ (-1)^{i+1} a_i = ∑ (-1)^{i+1} y_i` for `y ∈ 𝒵_{ℓ+1}^{(a)}`, for any collection of additive
quadruples. -/
theorem ph4s1_absgZ_sum (A : Set G₀) (Q : Set (G₀ × G₀ × G₀ × G₀)) (hQ : ∀ q ∈ Q, q.1 + q.2.2.2 = q.2.1 + q.2.2.1) :
    ∀ (ℓ : ℕ) (a : Fin (ℓ + 1) → G₀) (y : Fin (3 * (ℓ + 1)) → G₀), y ∈ absgZ A Q ℓ a →
      ∑ i : Fin (ℓ + 1), (-1 : ℤ) ^ (i.val + 1) • a i = ∑ i : Fin (3 * (ℓ + 1)), (-1 : ℤ) ^ (i.val + 1) • y i := by
  intro ℓ a y hy
  cases ℓ with
  | zero =>
    have hq := hQ _ hy.2
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simp
    have h0 : a 0 + y 1 = y 0 + y 2 := hq
    rw [← sub_eq_zero]
    have : -a 0 - (-y 0 + (y 1 + -y 2)) = -(a 0 + y 1) + (y 0 + y 2) := by abel
    rw [this, h0, neg_add_cancel]
  | succ ℓ => exact hy.2.1

end ChainEq

end RestrictedAPInverse.Mil26F
