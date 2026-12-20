module

public import RestrictedKAP.PIT.Interpolation
public import RestrictedKAP.PIT.RAssertionBridge

/-! # Definitions for Proposition 5.1 (jet chart); see `InterpSteps.lean` -/

@[expose] public noncomputable section

open scoped BigOperators TensorProduct ENNReal

namespace RestrictedKAP.PIT.InterpSteps

open RestrictedKAP.PIT RestrictedAPInverse

section Defs

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

open Classical in
/-- Allocations of the index set `J` to the components in `I`: `β i` is the block of variables
allocated to component `i` (empty outside `I`), pairwise disjoint with union `J`. -/
def Alloc (d : ℕ) (I J : Finset (Fin d)) : Finset (Fin d → Finset (Fin d)) :=
  Finset.univ.filter fun β =>
    (∀ i, i ∉ I → β i = ∅) ∧ (∀ i i', i ≠ i' → Disjoint (β i) (β i')) ∧
      Finset.univ.biUnion β = J

/-- The jet coefficient vector `v_J(x_J) ∈ V`: `a` for `J = ∅`; otherwise the raw variable (if
`|J| = 1`) plus the correction `∑_s u J s • lam J s` in the span of the public list `lam J`. -/
def jetVec {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (u : Finset (Fin d) → Fin M → ZMod p) (J : Finset (Fin d)) (x : ∀ i, V i) : ∀ i, V i :=
  open Classical in
  if J = ∅ then a else
    (if J.card = 1 then ∑ j ∈ J, Pi.single j (x j) else 0) + ∑ s, u J s • lam J s

/-- The chart on a pure tensor `⊗ xᵢ`, with correction coefficients `u`:
`∑_{β ∈ Alloc [d] [d]} ⊗ᵢ (jetVec (βᵢ))⁽ⁱ⁾` (`[t_{[d]}] ⊗ᵢ y⁽ⁱ⁾`, L1138-1140). -/
def chartImg {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (u : Finset (Fin d) → Fin M → ZMod p) (x : ∀ i, V i) : TensorU p V :=
  ∑ β ∈ Alloc d Finset.univ Finset.univ,
    PiTensorProduct.tprod (ZMod p) (fun i => jetVec a lam u (β i) x i)

/-- The jet kills the list `L`: `[t_J] E_k(y) = 0` for all `J ⊆ [d]` (including `J = ∅`, i.e.
`E_k(a) = 0`) and all raw inputs `x`, where the correction coefficients are `c J s x`. -/
def JetEq {M : ℕ} (L : FormList p V) (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p) : Prop :=
  ∀ (k : Fin L.m) (J : Finset (Fin d)) (x : ∀ i, V i),
    ∑ β ∈ Alloc d (L.supp k) J,
      L.form k (fun i => jetVec a lam (fun J' s => c J' s x) (β i) x i) = 0

open Classical in
/-- The uniform distribution on a nonempty finset. -/
def unifOn {α : Type*} (s : Finset α) (h : s.Nonempty) : PMF α :=
  ⟨fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0, by
    have h1 : (∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)) = 1 := by
      rw [Finset.sum_ite_of_true (fun a ha => ha)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using h.card_pos.ne') (by simp)
    rw [← h1]
    exact hasSum_sum_of_ne_finset_zero (fun a ha => by simp [ha])⟩

open Classical in
/-- The common zeros of the forms of `L` (the initial anchors, L1062). -/
def zeroSet [∀ i, Fintype (V i)] (L : FormList p V) : Finset (∀ i, V i) :=
  Finset.univ.filter fun a => ∀ k, L.form k a = 0

end Defs

section Helpers

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma mem_support_unifOn {α : Type*} (s : Finset α) (h : s.Nonempty) (a : α) :
    a ∈ (unifOn s h).support ↔ a ∈ s := by
  classical
  rw [PMF.mem_support_iff]
  show (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) ≠ 0 ↔ a ∈ s
  by_cases ha : a ∈ s
  · simp [ha]
  · simp [ha]

/-- The chart sends a pure tensor to a sum of at most `2^(d*d)` pure tensors. -/
lemma pureSum_of_chart {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
    (ψ : TensorU p V →ₗ[ZMod p] TensorU p V)
    (hψ : ∀ x : ∀ i, V i,
      ψ (PiTensorProduct.tprod (ZMod p) x) = chartImg a lam (fun J s => c J s x) x) :
    PureSumBound (2 ^ (d * d)) ψ := by
  intro x
  classical
  set S := Alloc d Finset.univ Finset.univ with hS
  refine ⟨S.card, ?_, fun s i => jetVec a lam (fun J s => c J s x) ((S.equivFin.symm s).1 i) x i, ?_⟩
  · calc S.card ≤ Fintype.card (Fin d → Finset (Fin d)) := Finset.card_le_univ S
      _ = 2 ^ (d * d) := by simp [Fintype.card_finset, pow_mul]
  · rw [hψ x, chartImg]
    rw [← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp S.equivFin.symm
      (fun β : S => PiTensorProduct.tprod (ZMod p)
        (fun i => jetVec a lam (fun J s => c J s x) (β.1 i) x i))).symm

lemma isFormOn_zero {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] (I : Finset ι) :
    IsFormOn p I (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

end Helpers

end RestrictedKAP.PIT.InterpSteps
