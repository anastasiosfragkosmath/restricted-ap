module

public import RestrictedAPInverse.Mil26E.QuasiRest
public import Mathlib.Basic.Complex.BigOperators

/-!
# [Mil26] Lemma `poscorvars` (Lovett, Claim 1.6)

Lemma `poscorvars` (arXiv:2609.33733v2/multihom2.tex L547-L549), proved by: subadditivity `bias(S+T) ≥ bias S · bias T` of the bias of forms on a
common coordinate set `I` (`bias_mul_le`, induction on `|I|` by slicing a coordinate, with character orthogonality
`expect_ep_addMonoidHom`), and the counting form for varieties defined by global multilinear maps
(`poscorvars`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The additive map `y ↦ S(x with coordinate c := y)` of a form on `I ∋ c`. -/
def sliceHom {I : Finset ι} {S : (∀ i, G i) → ZMod p} (hS : IsFormOn p I S) {c : ι} (hc : c ∈ I)
    (x : ∀ i, G i) : G c →+ ZMod p :=
  AddMonoidHom.mk' (fun y => S (Function.update x c y)) (fun a b => hS.2 c hc x a b)

open Classical in
lemma expect_ep_slice {I : Finset ι} {S : (∀ i, G i) → ZMod p} (hS : IsFormOn p I S) {c : ι} (hc : c ∈ I)
    (x : ∀ i, G i) :
    𝔼 y : G c, ep p (S (Function.update x c y)) =
      if (∀ y : G c, S (Function.update x c y) = 0) then 1 else 0 := by
  have h := expect_ep_addMonoidHom (sliceHom hS hc x)
  have hiff : sliceHom hS hc x = 0 ↔ ∀ y : G c, S (Function.update x c y) = 0 := by
    constructor
    · intro h0 y
      exact DFunLike.congr_fun h0 y
    · intro h0
      ext y
      exact h0 y
  simp only [hiff] at h
  exact h

open Classical in
/-- The bias of a form on `I ∋ c` is the density of the points `x` whose `c`-slice vanishes. -/
lemma bias_eq_expect_ind {I : Finset ι} {S : (∀ i, G i) → ZMod p} (hS : IsFormOn p I S) {c : ι}
    (hc : c ∈ I) :
    bias p S = 𝔼 x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) := by
  unfold bias
  rw [← expect_expect_update c (fun x => ep p (S x))]
  exact Finset.expect_congr rfl fun x _ => expect_ep_slice hS hc x

/-- For a form on a nonempty coordinate set, the bias is a nonnegative real. -/
lemma bias_real {I : Finset ι} (hI : I.Nonempty) {S : (∀ i, G i) → ZMod p} (hS : IsFormOn p I S) :
    ∃ b : ℝ, 0 ≤ b ∧ bias p S = b := by
  classical
  obtain ⟨c, hc⟩ := hI
  refine ⟨𝔼 x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℝ) else 0),
    Finset.expect_nonneg fun x _ => by split_ifs <;> norm_num, ?_⟩
  rw [bias_eq_expect_ind hS hc, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Fubini along the coordinate `c`: `bias S = 𝔼_y bias (S(· with c := y))`. -/
lemma bias_eq_expect_slice (S : (∀ i, G i) → ZMod p) (c : ι) :
    bias p S = 𝔼 y : G c, bias p (fun x => S (Function.update x c y)) := by
  unfold bias
  rw [Finset.expect_comm]
  exact (expect_expect_update c (fun x => ep p (S x))).symm

/-- Forms on the empty coordinate set are constants, and the bias is multiplicative. -/
lemma bias_mul_le_empty {S T : (∀ i, G i) → ZMod p} (hS : IsFormOn p ∅ S) (hT : IsFormOn p ∅ T) :
    (bias p S * bias p T).re ≤ (bias p (fun x => S x + T x)).re := by
  have hb : ∀ {U : (∀ i, G i) → ZMod p}, IsFormOn p ∅ U → bias p U = ep p (U 0) := by
    intro U hU
    unfold bias
    rw [Finset.expect_congr rfl (g := fun _ => ep p (U 0)) fun x _ => by
      rw [hU.1 x 0 (fun i hi => absurd hi (Finset.notMem_empty i))]]
    exact Finset.expect_const Finset.univ_nonempty _
  have hST : IsFormOn p ∅ (fun x => S x + T x) := isFormOn_add hS hT
  rw [hb hS, hb hT, hb hST, ← ep_add]

/-- **Subadditivity of the bias** (the proof document's Theorem SUB; the argument of Lovett's Claim 1.6): for forms `S`,
`T` on a common coordinate set `I`, `bias S · bias T ≤ bias (S + T)` (for `I ≠ ∅` all three are nonnegative reals;
for `I = ∅` the statement is on real parts). -/
theorem bias_mul_le : ∀ (n : ℕ) (I : Finset ι), I.card = n → ∀ {S T : (∀ i, G i) → ZMod p},
    IsFormOn p I S → IsFormOn p I T →
      (bias p S * bias p T).re ≤ (bias p (fun x => S x + T x)).re := by
  classical
  intro n
  induction n with
  | zero =>
    intro I hI S T hS hT
    have : I = ∅ := Finset.card_eq_zero.1 hI
    subst this
    exact bias_mul_le_empty hS hT
  | succ n ih =>
    intro I hI S T hS hT
    obtain ⟨c, hc⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    have hcard : (I.erase c).card = n := by rw [Finset.card_erase_of_mem hc]; omega
    have hST : IsFormOn p I (fun x => S x + T x) := isFormOn_add hS hT
    -- slice decomposition of the biases
    have e1 := bias_eq_expect_slice S c
    have e2 := bias_eq_expect_slice T c
    have hprod : bias p S * bias p T =
        𝔼 y : G c, 𝔼 z : G c, bias p (fun x => S (Function.update x c y)) *
          bias p (fun x => T (Function.update x c z)) := by
      rw [e1, e2, Finset.expect_mul_expect]
    have h1 : (bias p S * bias p T).re ≤
        𝔼 y : G c, 𝔼 z : G c, (bias p (fun x => S (Function.update x c y) +
          T (Function.update x c z))).re := by
      rw [hprod, Complex.re_expect]
      refine Finset.expect_le_expect fun y _ => ?_
      rw [Complex.re_expect]
      refine Finset.expect_le_expect fun z _ => ?_
      exact ih (I.erase c) hcard (isFormOn_slice hS c y) (isFormOn_slice hT c z)
    -- the same average as a density
    have h2 : 𝔼 y : G c, 𝔼 z : G c, bias p (fun x => S (Function.update x c y) +
          T (Function.update x c z)) =
        𝔼 x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) *
          (if (∀ y : G c, T (Function.update x c y) = 0) then (1 : ℂ) else 0) := by
      have h3 : ∀ x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) *
          (if (∀ y : G c, T (Function.update x c y) = 0) then (1 : ℂ) else 0) =
          𝔼 y : G c, 𝔼 z : G c, ep p (S (Function.update x c y)) * ep p (T (Function.update x c z)) := by
        intro x
        rw [← expect_ep_slice hS hc x, ← expect_ep_slice hT hc x, Finset.expect_mul_expect]
      simp_rw [h3]
      unfold bias
      simp_rw [ep_add]
      let F : G c → G c → (∀ i, G i) → ℂ := fun y z x =>
        ep p (S (Function.update x c y)) * ep p (T (Function.update x c z))
      show (𝔼 y : G c, 𝔼 z : G c, 𝔼 x : ∀ i, G i, F y z x) = 𝔼 x : ∀ i, G i, 𝔼 y : G c, 𝔼 z : G c, F y z x
      calc (𝔼 y : G c, 𝔼 z : G c, 𝔼 x : ∀ i, G i, F y z x) = 𝔼 y : G c, 𝔼 x : ∀ i, G i, 𝔼 z : G c, F y z x :=
            Finset.expect_congr rfl fun y _ => Finset.expect_comm _ _ _
        _ = _ := Finset.expect_comm _ _ _
    have h4 : (𝔼 x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) *
          (if (∀ y : G c, T (Function.update x c y) = 0) then (1 : ℂ) else 0)).re ≤
        (bias p (fun x => S x + T x)).re := by
      rw [bias_eq_expect_ind hST hc, Complex.re_expect, Complex.re_expect]
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases ha : ∀ y : G c, S (Function.update x c y) = 0
      · by_cases hb : ∀ y : G c, T (Function.update x c y) = 0
        · have hab : ∀ y : G c, S (Function.update x c y) + T (Function.update x c y) = 0 :=
            fun y => by rw [ha y, hb y, add_zero]
          simp [ha, hb, hab]
        · simp only [hb, ha, if_true, if_false, mul_zero, Complex.zero_re]
          split_ifs <;> simp
      · simp only [ha, if_false, zero_mul, Complex.zero_re]
        split_ifs <;> simp
    calc (bias p S * bias p T).re
        ≤ 𝔼 y : G c, 𝔼 z : G c, (bias p (fun x => S (Function.update x c y) +
          T (Function.update x c z))).re := h1
      _ = (𝔼 y : G c, 𝔼 z : G c, bias p (fun x => S (Function.update x c y) +
          T (Function.update x c z))).re := by
        rw [Complex.re_expect]
        exact Finset.expect_congr rfl fun y _ => (Complex.re_expect _ _).symm
      _ ≤ _ := by rw [h2]; exact h4

section Counting

variable {r s : ℕ}

open Classical in
/-- Indicator of a variety as an average of characters. -/
lemma ind_eq_expect (β : MixedLinearMap p G r) (x : ∀ i, G i) :
    (if x ∈ β.zeroSet then (1 : ℂ) else 0) =
      𝔼 lam : Fin r → ZMod p, ep p (∑ j, lam j * β.comp j x) := by
  rw [Extension.expect_ep_sum_mul]
  have : ((fun j => β.comp j x) = 0) ↔ x ∈ β.zeroSet :=
    ⟨fun h j => congrFun h j, fun h => funext h⟩
  simp only [this]

lemma card_div_eq (P : (∀ i, G i) → Prop) [DecidablePred P] :
    ((((univ.filter P).card : ℝ) / Fintype.card (∀ i, G i) : ℝ) : ℂ) =
      𝔼 x : ∀ i, G i, (if P x then (1 : ℂ) else 0) := by
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ]
  push_cast
  rfl

lemma isFormOn_phase_univ {r : ℕ} (β : MixedLinearMap p G r) (hβ : ∀ j, β.supp j = Finset.univ)
    (lam : Fin r → ZMod p) : IsFormOn p Finset.univ (fun x => ∑ j, lam j * β.comp j x) :=
  isFormOn_sum _ _ fun j _ => isFormOn_const_mul (by simpa [hβ j] using β.isFormOn j) (lam j)

open Classical in
/-- **`Mil26.poscorvars`** ([Mil26] L547-L549, Lovett's Claim 1.6): for multilinear varieties `U = {β = 0}`,
`V = {γ = 0}` of `G_{[k]}` defined by global multilinear maps (every component of `β`, `γ` is a form on all `k`
coordinates, `supp j = univ`), `|U ∩ V| |G_{[k]}| ≥ |U| |V|`. Proved via `bias_mul_le`; the case `k = 0` is included. -/
theorem poscorvars (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s)
    (hβ : ∀ j, β.supp j = Finset.univ) (hγ : ∀ j, γ.supp j = Finset.univ) :
    ((univ.filter fun x => x ∈ β.zeroSet).card : ℝ) * (univ.filter fun x => x ∈ γ.zeroSet).card ≤
      (univ.filter fun x => x ∈ β.zeroSet ∧ x ∈ γ.zeroSet).card * Fintype.card (∀ i, G i) := by
  set A : ℝ := (univ.filter fun x => x ∈ β.zeroSet).card / Fintype.card (∀ i, G i) with hA
  set B : ℝ := (univ.filter fun x => x ∈ γ.zeroSet).card / Fintype.card (∀ i, G i) with hB
  set C : ℝ := (univ.filter fun x => x ∈ β.zeroSet ∧ x ∈ γ.zeroSet).card / Fintype.card (∀ i, G i)
    with hC
  have hG : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have ha : (A : ℂ) = 𝔼 lam : Fin r → ZMod p, bias p (fun x => ∑ j, lam j * β.comp j x) := by
    rw [hA, card_div_eq]
    simp_rw [ind_eq_expect]
    unfold bias
    exact Finset.expect_comm _ _ _
  have hb : (B : ℂ) = 𝔼 mu : Fin s → ZMod p, bias p (fun x => ∑ j, mu j * γ.comp j x) := by
    rw [hB, card_div_eq]
    simp_rw [ind_eq_expect]
    unfold bias
    exact Finset.expect_comm _ _ _
  have hc : (C : ℂ) = 𝔼 lam : Fin r → ZMod p, 𝔼 mu : Fin s → ZMod p,
      bias p (fun x => (∑ j, lam j * β.comp j x) + ∑ j, mu j * γ.comp j x) := by
    rw [hC, card_div_eq]
    have h1 : ∀ x : ∀ i, G i, (if x ∈ β.zeroSet ∧ x ∈ γ.zeroSet then (1 : ℂ) else 0) =
        (if x ∈ β.zeroSet then (1 : ℂ) else 0) * (if x ∈ γ.zeroSet then (1 : ℂ) else 0) := by
      intro x; by_cases h1 : x ∈ β.zeroSet <;> by_cases h2 : x ∈ γ.zeroSet <;> simp [h1, h2]
    simp_rw [h1, ind_eq_expect, Finset.expect_mul_expect, ← ep_add]
    unfold bias
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun lam _ => Finset.expect_comm _ _ _
  have hre : A * B ≤ C := by
    have h0 : ((A * B : ℝ) : ℂ) = 𝔼 lam : Fin r → ZMod p, 𝔼 mu : Fin s → ZMod p,
        bias p (fun x => ∑ j, lam j * β.comp j x) * bias p (fun x => ∑ j, mu j * γ.comp j x) := by
      push_cast
      rw [ha, hb, Finset.expect_mul_expect]
    have h1 : A * B = (𝔼 lam : Fin r → ZMod p, 𝔼 mu : Fin s → ZMod p,
        bias p (fun x => ∑ j, lam j * β.comp j x) * bias p (fun x => ∑ j, mu j * γ.comp j x)).re := by
      rw [← h0]; simp
    have h2 : C = (𝔼 lam : Fin r → ZMod p, 𝔼 mu : Fin s → ZMod p,
        bias p (fun x => (∑ j, lam j * β.comp j x) + ∑ j, mu j * γ.comp j x)).re := by
      rw [← hc]; simp
    rw [h1, h2, Complex.re_expect, Complex.re_expect]
    refine Finset.expect_le_expect fun lam _ => ?_
    rw [Complex.re_expect, Complex.re_expect]
    refine Finset.expect_le_expect fun mu _ => ?_
    exact bias_mul_le _ Finset.univ rfl (isFormOn_phase_univ β hβ lam) (isFormOn_phase_univ γ hγ mu)
  have h3 := hre
  rw [hA, hB, hC, div_mul_div_comm, div_le_div_iff₀ (mul_pos hG hG) hG] at h3
  have h4 : ((univ.filter fun x => x ∈ β.zeroSet).card : ℝ) * (univ.filter fun x => x ∈ γ.zeroSet).card *
      Fintype.card (∀ i, G i) ≤
      (univ.filter fun x => x ∈ β.zeroSet ∧ x ∈ γ.zeroSet).card * Fintype.card (∀ i, G i) *
        Fintype.card (∀ i, G i) := by nlinarith [h3]
  exact le_of_mul_le_mul_right h4 hG

end Counting

end RestrictedAPInverse.Mil26E
