module

public import RestrictedKAP.PIT.RanThree2Bridge

/-!
# Arity three: from a strong list to the dual data (system, box, slope, initial table)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse

section Pack

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem prOn_of_fintype {σ : Type} [Fintype σ] (I : Finset (Fin d)) {E : (∀ i, G i) → ZMod p}
    (S : σ → Finset (Fin d)) (β γ : σ → (∀ i, G i) → ZMod p)
    (h : ∀ q, (S q).Nonempty ∧ S q ⊂ I ∧ IsFormOn p (S q) (β q) ∧ IsFormOn p (I \ S q) (γ q))
    (hE : ∀ x, E x = ∑ q, β q x * γ q x) {k : ℕ} (hk : Fintype.card σ ≤ k) :
    PartitionRankOnLE p I E k :=
  ⟨Fintype.card σ, hk, fun j => S ((Fintype.equivFin σ).symm j),
    fun j => β ((Fintype.equivFin σ).symm j), fun j => γ ((Fintype.equivFin σ).symm j),
    fun j => h _, fun x => by
      rw [hE]
      exact (Equiv.sum_comp (Fintype.equivFin σ).symm (fun q => β q x * γ q x)).symm⟩

theorem inIdealOf_indexed {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) {α : (∀ i, G i) → ZMod p} {θ : Type} [Fintype θ]
    (idx : θ → Fin m) (ψ : θ → (∀ i, G i) → ZMod p)
    (hψ : ∀ q, IsFormOn p (J (idx q))ᶜ (ψ q)) (h : ∀ x, α x = ∑ q, φ (idx q) x * ψ q x) :
    InIdealOf p J φ α := by
  classical
  refine ⟨fun j x => ∑ q, if idx q = j then ψ q x else 0, fun j => ?_, fun x => ?_⟩
  · refine Ledger.isFormOn_sum _ (fun q x => if idx q = j then ψ q x else 0) (fun q _ => ?_)
    by_cases hq : idx q = j
    · subst hq
      simpa using hψ q
    · simp only [hq, if_false]
      exact Ledger.isFormOn_zero _
  · rw [h]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_ite_eq]
    simp

end Pack

section In

variable {p : ℕ} [Fact p.Prime] {G : Fin 3 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 3)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

theorem fin3_compl {s : Finset (Fin 3)} (hs : s.card = 2) {a : Fin 3} (ha : a ∉ s) :
    s = {a}ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact ha hx
  · rw [Finset.card_compl]
    simp [hs]

theorem single_ssub : ∀ u i : Fin 3, i ∈ ({u}ᶜ : Finset (Fin 3)) →
    ({i} : Finset (Fin 3)) ⊂ ({u}ᶜ : Finset (Fin 3)) := by decide

/-- The binary factors of the list. -/
abbrev BIdx (J₀ : Fin m₀ → Finset (Fin 3)) : Type := {j : Fin m₀ // (J₀ j).card = 2}

/-- A slot outside the support of the `j`-th factor. -/
def bv (hP : ProperFactors p J₀ φ₀) (j : Fin m₀) : Fin 3 := Classical.choose (hP j).2.1

theorem bv_spec (hP : ProperFactors p J₀ φ₀) (j : Fin m₀) : bv hP j ∉ J₀ j := by
  have := Classical.choose_spec (hP j).2.1
  simpa [bv] using this

theorem J_eq (hP : ProperFactors p J₀ φ₀) (j : BIdx J₀) : J₀ j.1 = {bv hP j.1}ᶜ :=
  fin3_compl j.2 (bv_spec hP j.1)

/-- The system of the binary factors of a list. -/
def sysOf (hP : ProperFactors p J₀ φ₀) : Sys (ZMod p) G (BIdx J₀) where
  v j := bv hP j.1
  φ j := φ₀ j.1
  indep j x y h := (hP j.1).2.2.1 x y (fun i hi => h i (by
    rintro rfl
    exact bv_spec hP j.1 hi))
  lin j i hi x := lin_of_form (hP j.1).2.2 (by
    rw [J_eq hP j]
    simpa using hi) x

/-- The unary factors of slot `u`, as a linear map. -/
def uMap (J₀ : Fin m₀ → Finset (Fin 3)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (u : Fin 3) :
    G u →ₗ[ZMod p] (Fin m₀ → ZMod p) :=
  LinearMap.pi fun j => if J₀ j = {u} then slotLin (φ₀ j) u else 0

theorem uMap_apply (hP : ProperFactors p J₀ φ₀) (u : Fin 3) (x : ∀ i, G i) (j : Fin m₀) :
    uMap J₀ φ₀ u (x u) j = if J₀ j = {u} then φ₀ j x else 0 := by
  unfold uMap
  rw [LinearMap.pi_apply]
  split_ifs with h
  · exact slotLin_eq (h ▸ (hP j).2.2) x
  · rfl

/-- The box cut out by the unary factors. -/
def Y0 (J₀ : Fin m₀ → Finset (Fin 3)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) : Box (ZMod p) G :=
  fun u => LinearMap.ker (uMap J₀ φ₀ u)

theorem Y0_spec (hP : ProperFactors p J₀ φ₀) {u : Fin 3} {j : Fin m₀} (hj : J₀ j = {u})
    {x : ∀ i, G i} (hx : x u ∈ Y0 J₀ φ₀ u) : φ₀ j x = 0 := by
  have h1 : uMap J₀ φ₀ u (x u) = 0 := hx
  have h2 := uMap_apply hP u x j
  rw [h1, if_pos hj] at h2
  exact h2.symm

/-- Extension by zero of a label of the binary factors. -/
def extB (J₀ : Fin m₀ → Finset (Fin 3)) : (BIdx J₀ → ZMod p) →ₗ[ZMod p] (Fin m₀ → ZMod p) where
  toFun c j := if h : (J₀ j).card = 2 then c ⟨j, h⟩ else 0
  map_add' a b := by
    funext j
    by_cases h : (J₀ j).card = 2 <;> simp [h]
  map_smul' a b := by
    funext j
    by_cases h : (J₀ j).card = 2 <;> simp [h]

theorem extB_val (c : BIdx J₀ → ZMod p) (j : BIdx J₀) : extB (p := p) J₀ c j.1 = c j := by
  show (if h : (J₀ j.1).card = 2 then c ⟨j.1, h⟩ else 0) = c j
  rw [dif_pos j.2]

theorem extB_not (c : BIdx J₀ → ZMod p) {j : Fin m₀} (h : ¬ (J₀ j).card = 2) :
    extB (p := p) J₀ c j = 0 := by
  show (if h : (J₀ j).card = 2 then c ⟨j, h⟩ else 0) = 0
  rw [dif_neg h]

theorem extB_inj : Function.Injective (extB (p := p) J₀) := by
  intro a b h
  funext j
  rw [← extB_val a j, ← extB_val b j, h]

theorem sum_extB (c : BIdx J₀ → ZMod p) (a : Fin m₀ → ZMod p) :
    ∑ j, extB J₀ c j * a j = ∑ j : BIdx J₀, c j * a j.1 := by
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j hj => ?_)
    (fun j => ?_)).symm
  · have : ¬ (J₀ j).card = 2 := fun h => hj ⟨⟨j, h⟩, rfl⟩
    rw [extB_not c this, zero_mul]
  · rw [extB_val]

end In

end RestrictedKAP.PIT.RanSteps.Three
