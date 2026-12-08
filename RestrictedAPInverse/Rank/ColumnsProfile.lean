module

public import RestrictedAPInverse.Rank.Induction
public import RestrictedAPInverse.Rank.LinAlg
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# `Inner ⇒ Columns`: the abstract part ([LukaRank] L583-L605)

* `exists_eq_iff_dual`: `solCrit` for functionals (no dot product);
* `card_preimage_aux`: counting along an additive map: `#{y | a + L y ∈ S} = #{L = 0} · #{w ∈ range L | a + w ∈ S}`;
* `profile_approx`: the "profile lemma": if a set `X` is cut out by `(T, a)` where `{T = M} = W_M ∖ ⋃_{M' > M} W_{M'}` and
  each `W_M` is sandwiched by a `b`-measurable and a `c`-measurable set that agree with `W_M` outside a bad set of
  size `≤ δ`, then `X` is sandwiched by sets measurable w.r.t. `(a, b, c)`, with excess `≤ δ` on each side;
* `intApprox_of_sets`, `extApprox_of_sets`: from sets of values to `IntApprox`/`ExtApprox`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Dual

variable {p : ℕ} [Fact p.Prime] {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y]

/-- `LukaRank.solCrit` for functionals: `ℓ_m y = w_m` is solvable iff `∑ μ_m ℓ_m = 0` implies `∑ μ_m w_m = 0`. -/
theorem exists_eq_iff_dual {r : ℕ} (ℓ : Fin r → Module.Dual (ZMod p) Y) (w : Fin r → ZMod p) :
    (∃ y : Y, ∀ m, ℓ m y = w m) ↔ ∀ μ : Fin r → ZMod p, ∑ m, μ m • ℓ m = 0 → ∑ m, μ m * w m = 0 := by
  have : Module.Finite (ZMod p) Y := Module.Finite.of_finite
  obtain ⟨dot, hdot, -⟩ := exists_dot (ZMod p) Y
  have hx : ∀ m, ∃ a : Y, dot a = ℓ m := fun m => exists_dot_vector dot hdot (ℓ m)
  choose x hx using hx
  have hsum : ∀ μ : Fin r → ZMod p, dot (∑ m, μ m • x m) = ∑ m, μ m • ℓ m := by
    intro μ
    simp only [map_sum, map_smul, hx]
  have key := solCrit dot hdot x w
  have e1 : (∃ y : Y, ∀ m, ℓ m y = w m) ↔ ∃ y : Y, ∀ m, dot (x m) y = w m := by
    simp only [hx]
  rw [e1, key]
  refine forall_congr' fun μ => ?_
  have e2 : ∑ m, μ m • x m = 0 ↔ ∑ m, μ m • ℓ m = 0 := by
    constructor
    · intro h; rw [← hsum, h, map_zero]
    · intro h
      apply hdot
      intro y
      have := hsum μ
      rw [h] at this
      simp [this]
  rw [e2]

end Dual

section Counting

variable {Y V : Type*} [AddCommGroup Y] [Fintype Y] [AddCommGroup V] [Fintype V]

/-- Counting along an additive map `L : Y → V`: the fibres over the range `R` all have the size `#{L = 0}`. -/
theorem card_preimage_aux (L : Y →+ V) (a : V) (S : Set V) (R : Finset V) (hR : ∀ w, w ∈ R ↔ w ∈ Set.range L) :
    (Finset.univ.filter fun y => a + L y ∈ S).card =
      (Finset.univ.filter fun y => L y = 0).card * (R.filter fun w : V => a + w ∈ S).card := by
  have hmaps : Set.MapsTo L ↑(Finset.univ.filter fun y => a + L y ∈ S) ↑(R.filter fun w : V => a + w ∈ S) := by
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨(hR _).2 ⟨y, rfl⟩, hy⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl (g := fun _ =>
    (Finset.univ.filter fun y => L y = 0).card), Finset.sum_const, smul_eq_mul, mul_comm]
  intro w hw
  simp only [Finset.mem_filter] at hw
  have : (Finset.univ.filter fun y => a + L y ∈ S ∧ L y = w) = Finset.univ.filter fun y => L y = w := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rw [h]; exact hw.2
  simp only [Finset.filter_filter]
  rw [this]
  exact AddMonoidHom.card_fiber_eq_of_mem_range L ((hR _).1 hw.1) ⟨0, map_zero L⟩

theorem card_eq_mul_aux (L : Y →+ V) (R : Finset V) (hR : ∀ w, w ∈ R ↔ w ∈ Set.range L) :
    Fintype.card Y = (Finset.univ.filter fun y => L y = 0).card * R.card := by
  have := card_preimage_aux L 0 Set.univ R hR
  simpa using this

end Counting

section Profile

variable {Ω ι Qa Qb Qc : Type*} [Fintype Ω]

/-- The profile lemma (see the file header). `δ` is an absolute bound on the number of bad points. -/
theorem profile_approx (a : Ω → Qa) (b : Ω → Qb) (c : Ω → Qc) (T : Ω → ι) (lt : ι → ι → Prop)
    (W : ι → Ω → Prop) (hE : ∀ x M, T x = M ↔ (W M x ∧ ∀ M', lt M M' → ¬ W M' x))
    (SI : ι → Set Qb) (SE : ι → Set Qc) (hI : ∀ M x, b x ∈ SI M → W M x) (hEx : ∀ M x, W M x → c x ∈ SE M)
    (P : ι → Set Qa) (X : Ω → Prop) (hX : ∀ x, X x ↔ a x ∈ P (T x)) (δ : ℝ)
    (hbad : ((Finset.univ.filter fun x : Ω =>
      ∃ M, ¬ ((b x ∈ SI M ↔ W M x) ∧ (W M x ↔ c x ∈ SE M))).card : ℝ) ≤ δ) :
    ∃ S1 S2 : Set (Qa × Qb × Qc),
      (∀ x, (a x, b x, c x) ∈ S1 → X x) ∧ (∀ x, X x → (a x, b x, c x) ∈ S2) ∧
      ((Finset.univ.filter fun x => X x ∧ (a x, b x, c x) ∉ S1).card : ℝ) ≤ δ ∧
      ((Finset.univ.filter fun x => (a x, b x, c x) ∈ S2 ∧ ¬ X x).card : ℝ) ≤ δ := by
  refine ⟨{q | ∃ M, q.2.1 ∈ SI M ∧ (∀ M', lt M M' → q.2.2 ∉ SE M') ∧ q.1 ∈ P M},
    {q | ∃ M, q.2.2 ∈ SE M ∧ (∀ M', lt M M' → q.2.1 ∉ SI M') ∧ q.1 ∈ P M}, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨M, hb, hc, ha⟩
    have hW : W M x := hI M x hb
    have hT : T x = M := (hE x M).2 ⟨hW, fun M' hM' hW' => hc M' hM' (hEx M' x hW')⟩
    rw [hX x, hT]; exact ha
  · intro x hx
    have h := (hE x (T x)).1 rfl
    refine ⟨T x, hEx _ x h.1, fun M' hM' hb => h.2 M' hM' (hI M' x hb), (hX x).1 hx⟩
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hbad
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, not_exists, not_and] at hx ⊢
    by_contra hno
    push Not at hno
    obtain ⟨hX1, hS⟩ := hx
    have h := (hE x (T x)).1 rfl
    refine hS (T x) ((hno _).1.2 h.1) (fun M' hM' hc => ?_) ((hX x).1 hX1)
    exact h.2 M' hM' (((hno M').2).2 hc)
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hbad
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    by_contra hno
    push Not at hno
    obtain ⟨⟨M, hc, hb, ha⟩, hX1⟩ := hx
    have hW : W M x := ((hno M).2).2 hc
    apply hX1
    have hT : T x = M := (hE x M).2 ⟨hW, fun M' hM' hW' => hb M' hM' (((hno M').1).2 hW')⟩
    rw [hX x, hT]; exact ha

end Profile

section OfSets

variable {Ω : Type*} [Fintype Ω] {p : ℕ} [Fact p.Prime] {s : ℕ}

theorem intApprox_of_sets (β : Ω → Fin s → ZMod p) (X : Set Ω) (S : Set (Fin s → ZMod p)) (ε : ℝ)
    (h1 : ∀ x, β x ∈ S → x ∈ X)
    (h2 : ((Finset.univ.filter fun x => x ∈ X ∧ β x ∉ S).card : ℝ) ≤ ε * Fintype.card Ω) :
    IntApprox β X ε := by
  refine ⟨Finset.univ.filter fun v => v ∈ S, fun x hx => h1 x (by simpa using hx), ?_⟩
  simpa using h2

theorem extApprox_of_sets (β : Ω → Fin s → ZMod p) (X : Set Ω) (S : Set (Fin s → ZMod p)) (ε : ℝ)
    (h1 : ∀ x, x ∈ X → β x ∈ S)
    (h2 : ((Finset.univ.filter fun x => β x ∈ S ∧ x ∉ X).card : ℝ) ≤ ε * Fintype.card Ω) :
    ExtApprox β X ε := by
  refine ⟨Finset.univ.filter fun v => v ∈ S, fun x hx => by simpa using h1 x hx, ?_⟩
  simpa using h2

end OfSets

end RestrictedAPInverse.Rank
