module

public import RestrictedKAP.PIT.GenHStageLin

/-!
# The unary halving stage at general arity: the shifted syzygy

[H] = `halving_general.tex`.  `PeelFor` is the conclusion of `Gen.PeelStmt p d` for one list;
`shift_core` is [H, Proposition 6.3, Step 4(c)]: if `F^Δ ∈ (𝔏)_{[d]}` and `F^Δ = -E^Δ` on a box
`B ≤ Y(𝔏)`, `pr E^Δ ≤ w`, and `M` is a linear map of the slot `i` into `Y(𝔏)_i`, then
`F^Δ(x^{M x_i}) = Φ(x) + E₁(x)` at all points `x` whose slots `≠ i` lie in `B`, with
`Φ ∈ (𝔏)_{[d]}` and `pr E₁ ≤ n ≤ C_pe (w + 2^d codim(B ≤ Y) / L)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply yBox_spec)
open RestrictedKAP.PIT.RanSteps.Three (cdim isFormOn_compSlot isFormOn_fix lin_of_form
  isFormOn_slot)

section Core

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- The conclusion of `PeelStmt p d` for the list `(J, φ)` at the threshold `L`, with the
constant `Cpe`. -/
def PeelFor (p : ℕ) [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (Cpe L : ℝ) {m : ℕ}
    (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p) : Prop :=
  ∀ (B : Box p G), B ≤ yBox J φ →
    ∀ (a : Fin m → (∀ i, G i) → ZMod p) (E : (∀ i, G i) → ZMod p) (w : ℕ),
    (∀ k, IsFormOn p (J k)ᶜ (a k)) → PartitionRankLE p E w →
    (∀ x, InBox B x →
      ∑ k ∈ Finset.univ.filter (fun k => 2 ≤ (J k).card), φ k x * a k x = E x) →
    ∃ (n : ℕ) (Js Cs : Fin n → Finset (Fin d)) (γ : Fin n → (∀ i, G i) → ZMod p)
      (b : Fin n → Fin m → (∀ i, G i) → ZMod p) (c : Fin m → Fin m → (∀ i, G i) → ZMod p),
      (n : ℝ) ≤ Cpe * (w + 2 ^ d * (bcodimIn B (yBox J φ) : ℝ) / L) ∧
      (∀ s, (Cs s).Nonempty ∧ Cs s ⊆ (Js s)ᶜ ∧ IsFormOn p (Cs s) (γ s) ∧
        ∀ k, IsFormOn p ((Js s)ᶜ \ Cs s) (b s k)) ∧
      (∀ k l, IsFormOn p ((J k)ᶜ \ J l) (c k l)) ∧
      ∀ k, 2 ≤ (J k).card → ∀ x, InBox B x →
        a k x = ∑ l ∈ Finset.univ.filter (fun l => 2 ≤ (J l).card ∧ J l ⊆ (J k)ᶜ),
            φ l x * c k l x +
          ∑ s ∈ Finset.univ.filter (fun s => Js s = J k), b s k x * γ s x

theorem peelFor_of_stmt {Cpe Lpe : ℝ}
    (h : ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (m : ℕ) (J : Fin m → Finset (Fin d))
      (φ : Fin m → (∀ i, G i) → ZMod p) (L : ℝ), Lpe ≤ L → StrongList p L J φ →
      PeelFor p Cpe L J φ)
    {m : ℕ} {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p} {L : ℝ}
    (hL : Lpe ≤ L) (hs : StrongList p L J φ) : PeelFor p Cpe L J φ :=
  h G m J φ L hL hs

/-- A form does not see a change of a slot outside its support. -/
theorem form_update_eq {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    {i : Fin d} (hi : i ∉ I) (x : ∀ i, G i) (v : G i) : f (Function.update x i v) = f x :=
  hf.1 _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact hi hj) _ _

/-- Two updates of the same slot agree for a form whose support misses the slot. -/
theorem form_update_eq₂ {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    {i : Fin d} (hi : i ∉ I) (x : ∀ i, G i) (v w : G i) :
    f (Function.update x i v) = f (Function.update x i w) := by
  rw [form_update_eq hf hi, form_update_eq hf hi]

/-- **[H, Proposition 6.3, Step 4(c)]**: the shifted syzygy. -/
theorem shift_core {Cpe L : ℝ} {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} (hP : ProperFactors p J φ)
    (hpeel : PeelFor p Cpe L J φ) {B : Box p G} (hB : B ≤ yBox J φ)
    {FΔ EΔ : (∀ i, G i) → ZMod p} {w : ℕ} (hFΔ : InIdealOf p J φ FΔ)
    (hEΔ : PartitionRankLE p EΔ w) (hvan : ∀ y, InBox B y → FΔ y + EΔ y = 0)
    (i : Fin d) (M : G i →ₗ[ZMod p] G i) (hM : ∀ v, M v ∈ yBox J φ i) :
    ∃ (Φ E₁ : (∀ i, G i) → ZMod p) (n : ℕ), InIdealOf p J φ Φ ∧ PartitionRankLE p E₁ n ∧
      (n : ℝ) ≤ Cpe * (w + 2 ^ d * (bcodimIn B (yBox J φ) : ℝ) / L) ∧
      ∀ x : ∀ i, G i, (∀ l, l ≠ i → x l ∈ B l) →
        FΔ (Function.update x i (M (x i))) = Φ x + E₁ x := by
  classical
  obtain ⟨ψ, hψ, hF⟩ := hFΔ
  have hφ : ∀ k, IsFormOn p (J k) (φ k) := fun k => (hP k).2.2
  -- the syzygy on `B`
  have hsyz : ∀ x, InBox B x →
      ∑ k ∈ Finset.univ.filter (fun k => 2 ≤ (J k).card), φ k x * ψ k x = (fun x => -EΔ x) x := by
    intro x hx
    have h1 := sum_nonunary hP ψ (y := x) (fun l => hB l (hx l))
    rw [Finset.sum_filter, ← h1, ← hF x]
    have := hvan x hx
    show FΔ x = -EΔ x
    linear_combination this
  obtain ⟨n, Js, Cs, γ, b, c, hn, hs, hc, hpe⟩ :=
    hpeel B hB ψ (fun x => -EΔ x) w hψ (partitionRankLE_neg hEΔ) hsyz
  -- the shifted point
  let sh : (∀ i, G i) → (∀ i, G i) := fun x => Function.update x i (M (x i))
  let NU : Fin m → Prop := fun k => 2 ≤ (J k).card
  -- the three parts
  let ψ' : Fin m → (∀ i, G i) → ZMod p := fun k x =>
    (if NU k ∧ i ∉ J k then ψ k (sh x) else 0) +
      ∑ k', (if NU k ∧ NU k' ∧ i ∈ J k' ∧ J k ⊆ (J k')ᶜ then φ k' (sh x) * c k' k x else 0)
  let g₁ : Fin n → (∀ i, G i) → ZMod p := fun s x =>
    ∑ k, (if NU k ∧ J k = Js s then φ k (sh x) * b s k x else 0)
  have hψ' : ∀ k, IsFormOn p (J k)ᶜ (ψ' k) := by
    intro k
    refine isFormOn_add ?_ (isFormOn_sum _ _ fun k' _ => ?_)
    · by_cases h : NU k ∧ i ∉ J k
      · simp only [if_pos h]
        exact isFormOn_compSlot (hψ k) i M
      · simp only [if_neg h]
        exact isFormOn_zero _
    · by_cases h : NU k ∧ NU k' ∧ i ∈ J k' ∧ J k ⊆ (J k')ᶜ
      · simp only [if_pos h]
        have hdis : Disjoint (J k') ((J k')ᶜ \ J k) :=
          Finset.disjoint_left.2 fun a ha hb => by
            have := (Finset.mem_sdiff.1 hb).1
            exact (Finset.mem_compl.1 this) ha
        have e : J k' ∪ ((J k')ᶜ \ J k) = (J k)ᶜ := by
          ext a
          have h4 := @h.2.2.2 a
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at h4 ⊢
          tauto
        rw [← e]
        exact isFormOn_mul hdis (isFormOn_compSlot (hφ k') i M) (hc k' k)
      · simp only [if_neg h]
        exact isFormOn_zero _
  have hg₁ : ∀ s, i ∈ Js s → IsFormOn p (Cs s)ᶜ (g₁ s) := by
    intro s hi
    refine isFormOn_sum _ _ fun k _ => ?_
    by_cases h : NU k ∧ J k = Js s
    · simp only [if_pos h]
      have hdis : Disjoint (J k) ((Js s)ᶜ \ Cs s) :=
        Finset.disjoint_left.2 fun a ha hb => by
          have := (Finset.mem_sdiff.1 hb).1
          rw [h.2] at ha
          exact (Finset.mem_compl.1 this) ha
      have e : J k ∪ ((Js s)ᶜ \ Cs s) = (Cs s)ᶜ := by
        ext a
        have h4 := @(hs s).2.1 a
        rw [h.2]
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at h4 ⊢
        tauto
      rw [← e]
      exact isFormOn_mul hdis (isFormOn_compSlot (hφ k) i M) ((hs s).2.2.2 k)
    · simp only [if_neg h]
      exact isFormOn_zero _
  refine ⟨fun x => ∑ k, φ k x * ψ' k x,
    fun x => ∑ s, if i ∈ Js s then γ s x * g₁ s x else 0, n, ⟨ψ', hψ', fun x => rfl⟩,
    partitionRankLE_ite_sum _ Cs γ g₁ (fun s hi => ⟨(hs s).1,
      ⟨i, Finset.mem_compl.2 fun hC => Finset.mem_compl.1 ((hs s).2.1 hC) hi⟩, (hs s).2.2.1,
      hg₁ s hi⟩), hn, fun x hx => ?_⟩
  -- the identity
  have hxsh : ∀ l, sh x l ∈ yBox J φ l := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [sh, Function.update_self]
      exact hM _
    · simp only [sh, Function.update_of_ne hl]
      exact hB l (hx l hl)
  have hy : InBox B (Function.update x i 0) := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self]
      exact Submodule.zero_mem _
    · simp only [Function.update_of_ne hl]
      exact hx l hl
  -- each term of `FΔ (sh x)`
  have hterm : ∀ k, φ k (sh x) * ψ k (sh x) =
      (if NU k ∧ i ∉ J k then φ k x * ψ k (sh x) else 0) +
        ∑ l, (if NU l ∧ NU k ∧ i ∈ J k ∧ J l ⊆ (J k)ᶜ then φ l x * (φ k (sh x) * c k l x)
          else 0) +
        ∑ s, (if i ∈ Js s ∧ NU k ∧ J k = Js s then γ s x * (φ k (sh x) * b s k x) else 0) := by
    intro k
    by_cases hk : NU k
    · by_cases hi : i ∈ J k
      · have h1 : ¬ (NU k ∧ i ∉ J k) := fun h => h.2 hi
        rw [if_neg h1, zero_add]
        have hic : i ∉ (J k)ᶜ := fun h => (Finset.mem_compl.1 h) hi
        have e1 : ψ k (sh x) = ψ k (Function.update x i 0) := form_update_eq₂ (hψ k) hic x _ _
        rw [e1, hpe k hk _ hy, mul_add, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
          Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : 2 ≤ (J l).card ∧ J l ⊆ (J k)ᶜ
          · have hil : i ∉ J l := fun h => hic (hl.2 h)
            have hil' : i ∉ (J k)ᶜ \ J l := fun h => hic (Finset.mem_sdiff.1 h).1
            rw [if_pos hl, if_pos (show NU l ∧ NU k ∧ i ∈ J k ∧ J l ⊆ (J k)ᶜ from
              ⟨hl.1, hk, hi, hl.2⟩), form_update_eq (hφ l) hil, form_update_eq (hc k l) hil']
            ring
          · rw [if_neg hl, if_neg (show ¬ (NU l ∧ NU k ∧ i ∈ J k ∧ J l ⊆ (J k)ᶜ) from
              fun h => hl ⟨h.1, h.2.2.2⟩), mul_zero]
        · refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hsk : Js s = J k
          · have his : i ∈ Js s := hsk ▸ hi
            have hib : i ∉ (Js s)ᶜ \ Cs s := fun h =>
              (Finset.mem_compl.1 (Finset.mem_sdiff.1 h).1) his
            have hig : i ∉ Cs s := fun h => (Finset.mem_compl.1 ((hs s).2.1 h)) his
            rw [if_pos hsk, if_pos (show i ∈ Js s ∧ NU k ∧ J k = Js s from ⟨his, hk, hsk.symm⟩),
              form_update_eq ((hs s).2.2.2 k) hib, form_update_eq (hs s).2.2.1 hig]
            ring
          · rw [if_neg hsk, if_neg (show ¬ (i ∈ Js s ∧ NU k ∧ J k = Js s) from
              fun h => hsk h.2.2.symm), mul_zero]
      · rw [if_pos (show NU k ∧ i ∉ J k from ⟨hk, hi⟩)]
        have e1 : φ k (sh x) = φ k x := form_update_eq (hφ k) hi x _
        have z1 : ∑ l, (if NU l ∧ NU k ∧ i ∈ J k ∧ J l ⊆ (J k)ᶜ then
            φ l x * (φ k (sh x) * c k l x) else 0) = 0 :=
          Finset.sum_eq_zero fun l _ => by
            rw [if_neg]; exact fun h => hi h.2.2.1
        have z2 : ∑ s, (if i ∈ Js s ∧ NU k ∧ J k = Js s then
            γ s x * (φ k (sh x) * b s k x) else 0) = 0 :=
          Finset.sum_eq_zero fun s _ => by
            rw [if_neg]; exact fun h => hi (h.2.2 ▸ h.1)
        rw [z1, z2, e1, add_zero, add_zero]
    · have h1 : (J k).card = 1 := by
        have := Finset.card_pos.2 (hP k).1
        have : ¬ 2 ≤ (J k).card := hk
        omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
      have z0 : φ k (sh x) = 0 := yBox_spec hP hu (hxsh u)
      have z1 : ∑ l, (if NU l ∧ NU k ∧ i ∈ J k ∧ J l ⊆ (J k)ᶜ then
          φ l x * (φ k (sh x) * c k l x) else 0) = 0 :=
        Finset.sum_eq_zero fun l _ => by
            rw [if_neg]; exact fun h => hk h.2.1
      have z2 : ∑ s, (if i ∈ Js s ∧ NU k ∧ J k = Js s then
          γ s x * (φ k (sh x) * b s k x) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ => by
            rw [if_neg]; exact fun h => hk h.2.1
      rw [z1, z2, z0, if_neg (show ¬ (NU k ∧ i ∉ J k) from fun h => hk h.1)]
      ring
  show FΔ (sh x) = (∑ k, φ k x * ψ' k x) + ∑ s, if i ∈ Js s then γ s x * g₁ s x else 0
  rw [hF (sh x), Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have eA : ∑ k, φ k x * ψ' k x =
      ∑ k, (if NU k ∧ i ∉ J k then φ k x * ψ k (sh x) else 0) +
        ∑ k, ∑ l, (if NU l ∧ NU k ∧ i ∈ J k ∧ J l ⊆ (J k)ᶜ then
          φ l x * (φ k (sh x) * c k l x) else 0) := by
    rw [Finset.sum_comm (f := fun k l => if NU l ∧ NU k ∧ i ∈ J k ∧ J l ⊆ (J k)ᶜ then
      φ l x * (φ k (sh x) * c k l x) else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    show φ k x * ((if NU k ∧ i ∉ J k then ψ k (sh x) else 0) +
      ∑ k', (if NU k ∧ NU k' ∧ i ∈ J k' ∧ J k ⊆ (J k')ᶜ then φ k' (sh x) * c k' k x else 0)) = _
    rw [mul_add, Finset.mul_sum]
    congr 1
    · by_cases h : NU k ∧ i ∉ J k
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, mul_zero]
    · refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases h : NU k ∧ NU k' ∧ i ∈ J k' ∧ J k ⊆ (J k')ᶜ
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, mul_zero]
  have eB : (∑ s, if i ∈ Js s then γ s x * g₁ s x else 0) =
      ∑ k, ∑ s, (if i ∈ Js s ∧ NU k ∧ J k = Js s then γ s x * (φ k (sh x) * b s k x)
        else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hi : i ∈ Js s
    · rw [if_pos hi]
      show γ s x * ∑ k, (if NU k ∧ J k = Js s then φ k (sh x) * b s k x else 0) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : NU k ∧ J k = Js s
      · rw [if_pos h, if_pos (show i ∈ Js s ∧ NU k ∧ J k = Js s from ⟨hi, h⟩)]
      · rw [if_neg h, if_neg (show ¬ (i ∈ Js s ∧ NU k ∧ J k = Js s) from fun h' => h h'.2),
          mul_zero]
    · rw [if_neg hi]
      exact (Finset.sum_eq_zero fun k _ => by rw [if_neg]; exact fun h => hi h.1).symm
  rw [eA, eB]

end Core

end RestrictedKAP.PIT.Gen
