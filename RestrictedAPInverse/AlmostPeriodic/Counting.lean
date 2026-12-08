module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

/-!
# Convolution counts and the translate-counting argument
[CrootSisask] (`arXiv:1003.2978v2/prob-almost-periods.tex`), abelian case (finite abelian groups in additive notation):

* `indicatorFn`, `convFn`, `convFin`: the real-valued indicator `1_A`, the convolution `f * g (x) = ∑_y f(y) g(x - y)`
  and the `n+1`-fold convolution (local definitions, [CrootSisask] L246-L247, [SchSis] notation paragraph);
* the convolution count (L246-L247): `convFin_indicatorFn`;
* the translate-counting argument (L306-L313) and the existence of `C` (L314-L318): the argument is
  parametrised by the notion "`C` approximates `A`" (a predicate on `k`-subsets).
-/

@[expose] public noncomputable section

open Finset
open scoped Pointwise

namespace RestrictedAPInverse.AlmostPeriodic

section convolution

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- (Local definition; [SchSis] notation paragraph, [CrootSisask] L246.) The indicator function `1_A : G → ℝ`. -/
def indicatorFn (A : Finset G) : G → ℝ := fun x => if x ∈ A then 1 else 0

/-- (Local definition; [SchSis] notation paragraph (`f*g(x) := ∑_y f(y)g(x-y)`), the abelian case of the convolution
of [CrootSisask] L240-L247.) The convolution `f * g (x) = ∑_y f(y) g(x - y)` on a finite abelian group. -/
def convFn (f g : G → ℝ) : G → ℝ := fun x => ∑ y, f y * g (x - y)

/-- (Local definition; [CrootSisask] L246.) The `(n+1)`-fold convolution `f₀ * (f₁ * (⋯ * f_n))`, by recursion on the
number of factors (convolution is associative, so the bracketing is immaterial). -/
def convFin : ∀ n : ℕ, (Fin (n + 1) → G → ℝ) → G → ℝ
  | 0, f => f 0
  | n + 1, f => convFn (f 0) (convFin n (fun i => f i.succ))

lemma indicatorFn_mul_sum (A : Finset G) (g : G → ℝ) :
    ∑ y, indicatorFn A y * g y = ∑ y ∈ A, g y := by
  simp [indicatorFn, Finset.sum_ite_mem, ite_mul]

/-- **CrootSisask.eq.convolution-count** (arXiv:1003.2978v2/prob-almost-periods.tex L246-L247), abelian case:
`1_{A_0} * ⋯ * 1_{A_n} (x)` is the number of tuples `(a_0, …, a_n) ∈ A_0 × ⋯ × A_n` with `a_0 + ⋯ + a_n = x`. -/
theorem convFin_indicatorFn (n : ℕ) (A : Fin (n + 1) → Finset G) (x : G) :
    convFin n (fun i => indicatorFn (A i)) x =
      (((Fintype.piFinset A).filter (fun a => ∑ i, a i = x)).card : ℝ) := by
  induction n generalizing x with
  | zero =>
    simp only [convFin, indicatorFn]
    have : (Fintype.piFinset A).filter (fun a : Fin 1 → G => ∑ i, a i = x) =
        if x ∈ A 0 then {fun _ => x} else ∅ := by
      ext a
      simp only [mem_filter, Fintype.mem_piFinset, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      split_ifs with h
      · simp only [mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          funext i
          have : i = 0 := Fin.eq_zero i
          subst this; exact h2
        · rintro rfl
          exact ⟨fun i => by simpa [Fin.eq_zero i] using h, rfl⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        exact h (h2 ▸ h1 0)
    rw [this]
    split_ifs <;> simp_all
  | succ n ih =>
    simp only [convFin]
    unfold convFn
    have h1 : ∀ y : G, convFin n (fun i : Fin (n + 1) => indicatorFn (A i.succ)) (x - y) =
        ((((Fintype.piFinset fun i : Fin (n + 1) => A i.succ).filter
          (fun a => ∑ i, a i = x - y)).card : ℕ) : ℝ) := fun y => ih (fun i => A i.succ) (x - y)
    rw [Finset.sum_congr rfl (fun y _ => by rw [h1 y])]
    rw [indicatorFn_mul_sum (A 0) (fun y => ((((Fintype.piFinset fun i : Fin (n + 1) => A i.succ).filter
        (fun a => ∑ i, a i = x - y)).card : ℕ) : ℝ))]
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Fin (n + 2) → G => a 0) (t := A 0)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      refine Finset.card_bij (fun b _ => (Fin.cons y b : Fin (n + 2) → G)) ?_ ?_ ?_
      · intro b hb
        simp only [mem_filter, Fintype.mem_piFinset] at hb ⊢
        refine ⟨⟨fun i => ?_, ?_⟩, by simp⟩
        · refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hy
          · simpa using hb.1 j
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hb.2]; abel
      · intro b hb b' hb' hab
        have := congrArg Fin.tail hab
        simpa using this
      · intro a ha
        simp only [mem_filter, Fintype.mem_piFinset] at ha
        refine ⟨Fin.tail a, ?_, ?_⟩
        · simp only [mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i => ha.1.1 i.succ, ?_⟩
          have := ha.1.2
          rw [Fin.sum_univ_succ] at this
          simp only [Fin.tail]
          rw [← ha.2]
          exact eq_sub_of_add_eq' this
        · have h0 : a 0 = y := ha.2
          rw [← h0]
          exact Fin.cons_self_tail a
    · intro a ha
      exact (Fintype.mem_piFinset.mp (mem_filter.mp (Finset.mem_coe.mp ha)).1) 0

/-- The two-fold case: `1_C * 1_B (x) = |C ∩ (x - B)|`
(arXiv:1003.2978v2/prob-almost-periods.tex L248-L250, `1_A*1_B(x) = |A ∩ xB⁻¹|`, abelian case). -/
lemma convFn_indicatorFn (C B : Finset G) (x : G) :
    convFn (indicatorFn C) (indicatorFn B) x = ((C ∩ B.image (fun b => x - b)).card : ℝ) := by
  unfold convFn
  rw [indicatorFn_mul_sum]
  have : ∀ y ∈ C, indicatorFn B (x - y) = if y ∈ B.image (fun b => x - b) then 1 else 0 := by
    intro y _
    simp only [indicatorFn, mem_image]
    congr 1
    apply propext
    constructor
    · intro h; exact ⟨x - y, h, by abel⟩
    · rintro ⟨b, hb, rfl⟩; simpa using hb
  rw [Finset.sum_congr rfl this]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

end convolution

section translates

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The binomial ratio of the translate-counting argument: for `1 ≤ k`, `2k ≤ a ≤ b ≤ K a` one has `2 C(b,k) ≤ C(a,k) (2K)^k`
(equivalently `C(a,k)/C(b,k) ≥ 2^{1-k} K^{-k}`; the weaker `K^{-k}` is false). -/
lemma two_mul_choose_le {a b : ℕ} {K : ℝ} (hab : a ≤ b) (hbK : (b : ℝ) ≤ K * a) {k : ℕ} (hk : 1 ≤ k)
    (hka : 2 * k ≤ a) : 2 * (b.choose k : ℝ) ≤ (a.choose k : ℝ) * (2 * K) ^ k := by
  have haK : (1 : ℝ) ≤ K := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.choose_one_right, pow_one]
    nlinarith
  | succ k hk ih =>
    have ih := ih (by omega)
    have h1 : (a.choose (k + 1) : ℝ) * (k + 1) = a.choose k * (a - k) := by
      have := Nat.choose_succ_right_eq a k
      have h2 : (k : ℝ) ≤ a := by exact_mod_cast (show k ≤ a by omega)
      rw [← Nat.cast_sub (by omega : k ≤ a)]
      exact_mod_cast this
    have h1' : (b.choose (k + 1) : ℝ) * (k + 1) = b.choose k * (b - k) := by
      have := Nat.choose_succ_right_eq b k
      rw [← Nat.cast_sub (by omega : k ≤ b)]
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k + 1 := by positivity
    have hbk : (0 : ℝ) ≤ b - k := by
      have : (k : ℝ) ≤ b := by exact_mod_cast (show k ≤ b by omega)
      linarith
    have hak : (k : ℝ) ≤ a / 2 := by
      have : 2 * (k + 1 : ℝ) ≤ a := by exact_mod_cast hka
      linarith
    have hstep : (b : ℝ) - k ≤ 2 * K * (a - k) := by nlinarith
    have hx : 0 ≤ (a.choose k : ℝ) := by positivity
    have h2K : (0 : ℝ) ≤ (2 * K) ^ k := by positivity
    rw [← mul_le_mul_iff_of_pos_right hkpos]
    calc 2 * (b.choose (k + 1) : ℝ) * (k + 1) = 2 * (b.choose k * (b - k)) := by rw [mul_assoc, h1']
      _ = (2 * b.choose k) * (b - k) := by ring
      _ ≤ ((a.choose k : ℝ) * (2 * K) ^ k) * (b - k) := mul_le_mul_of_nonneg_right ih hbk
      _ ≤ ((a.choose k : ℝ) * (2 * K) ^ k) * (2 * K * (a - k)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (a.choose k * (a - k)) * (2 * K) ^ (k + 1) := by ring
      _ = (a.choose (k + 1) : ℝ) * (2 * K) ^ (k + 1) * (k + 1) := by rw [← h1]; ring

/-- **CrootSisask.L_2-local-left#translate-counting**
(arXiv:1003.2978v2/prob-almost-periods.tex L306-L313; abelian case, additive notation). Let `A`, `S` be finite,
`|S + A| ≤ K |A|`, `1 ≤ k ≤ |A|/2`, and let "`C` approximates `A`" be any property `P` of `k`-subsets `C` with
`P_{C ∈ binom(A,k)}(P C) ≥ 1/2`. Then for `t ∈ S⁻¹ = -S`, with `Y = S + A`,
`P_{C ∈ binom(Y,k)}(t + C approximates A) ≥ (2K)^{-k}` (here `t + C = C.map (t + ·)`). The two steps of the printed
display are `P_{C ∈ binom(tY,k)}(P C) ≥ binom(|A|,k) binom(|S+A|,k)^{-1} P_{binom(A,k)}(P C)` and the ratio estimate
`binom(|A|,k)/binom(|S+A|,k) ≥ 2^{1-k} K^{-k}` (`two_mul_choose_le`, which the source does not prove). -/
theorem translate_counting (A S : Finset G) {K : ℝ} (hK : ((S + A).card : ℝ) ≤ K * A.card) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ A.card) (P : Finset G → Prop) [DecidablePred P]
    (hP : (1 : ℝ) / 2 ≤
      (((A.powersetCard k).filter P).card : ℝ) / ((A.powersetCard k).card : ℝ))
    {t : G} (ht : t ∈ -S) :
    ((2 * K) ^ k)⁻¹ ≤
      ((((S + A).powersetCard k).filter (fun C => P (C.map (addLeftEmbedding t)))).card : ℝ) /
        (((S + A).powersetCard k).card : ℝ) := by
  classical
  have hAS : A.card ≤ (S + A).card := by
    have hmt : -t ∈ S := by simpa using ht
    calc A.card = (A.map (addLeftEmbedding (-t))).card := by simp
      _ ≤ (S + A).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [mem_map, addLeftEmbedding_apply] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact Finset.add_mem_add hmt ha
  have hApos : 0 < A.card := by omega
  have hCa : 0 < (A.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hCb : 0 < ((S + A).card.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hmt : -t ∈ S := by simpa using ht
  have hKpos : 1 ≤ K := by
    have ha0 : (0 : ℝ) < A.card := by exact_mod_cast hApos
    have : (A.card : ℝ) ≤ (S + A).card := by exact_mod_cast hAS
    nlinarith
  have hroundtrip : ∀ C' : Finset G,
      (C'.map (addLeftEmbedding (-t))).map (addLeftEmbedding t) = C' := by
    intro C'
    ext x
    simp only [mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      simpa using hc
    · intro hx
      exact ⟨-t + x, ⟨x, hx, rfl⟩, by abel⟩
  have hinj : ((A.powersetCard k).filter P).card ≤
      (((S + A).powersetCard k).filter (fun C => P (C.map (addLeftEmbedding t)))).card := by
    apply Finset.card_le_card_of_injOn (fun C' => C'.map (addLeftEmbedding (-t)))
    · intro C' hC'
      simp only [coe_filter, mem_powersetCard] at hC' ⊢
      refine ⟨⟨?_, by simp [hC'.1.2]⟩, by rw [hroundtrip]; exact hC'.2⟩
      intro x hx
      simp only [mem_map, addLeftEmbedding_apply] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact Finset.add_mem_add hmt (hC'.1.1 hc)
    · intro C1 _ C2 _ h
      exact Finset.map_injective _ h
  rw [Finset.card_powersetCard] at hP ⊢
  rw [le_div_iff₀ hCa] at hP
  have h2 := two_mul_choose_le hAS hK hk1 hk2
  have hKk : (0 : ℝ) < (2 * K) ^ k := by positivity
  rw [le_div_iff₀ hCb, inv_mul_le_iff₀ hKk]
  have hinj' : ((A.powersetCard k).filter P).card ≤
      (((S + A).powersetCard k).filter (fun C => P (C.map (addLeftEmbedding t)))).card := hinj
  have : (((A.powersetCard k).filter P).card : ℝ) ≤
      (((S + A).powersetCard k).filter (fun C => P (C.map (addLeftEmbedding t)))).card := by
    exact_mod_cast hinj'
  nlinarith

/-- **CrootSisask.L_2-local-left#existence-of-C** (arXiv:1003.2978v2/prob-almost-periods.tex L314-L318; abelian
case). If for every `t ∈ S⁻¹ = -S` the probability that `t + C` approximates `A`, for `C` uniform in `binom(Y,k)`,
`Y = S + A`, is at least `(2K)^{-k}`, then there is a `k`-subset `C` of `Y` for which
`T := {t ∈ S⁻¹ : t + C approximates A}` has size at least `|S|/(2K)^k` (summing over `t ∈ S⁻¹` and averaging over `C`). -/
theorem existence_of_C (A S : Finset G) (K : ℝ) {k : ℕ} (hk : k ≤ (S + A).card) (P : Finset G → Prop)
    [DecidablePred P]
    (hprob : ∀ t ∈ -S, ((2 * K) ^ k)⁻¹ ≤
      ((((S + A).powersetCard k).filter (fun C => P (C.map (addLeftEmbedding t)))).card : ℝ) /
        (((S + A).powersetCard k).card : ℝ)) :
    ∃ C ∈ (S + A).powersetCard k, (S.card : ℝ) / (2 * K) ^ k ≤
      (((-S).filter (fun t => P (C.map (addLeftEmbedding t)))).card : ℝ) := by
  classical
  set Y := S + A
  set N : ℝ := ((Y.powersetCard k).card : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN, Finset.card_powersetCard]
    exact_mod_cast Nat.choose_pos hk
  have hne : (Y.powersetCard k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]; exact Nat.choose_pos hk
  have hsum : ∑ t ∈ -S, (((2 * K) ^ k)⁻¹ * N) ≤
      ∑ t ∈ -S, ((((Y.powersetCard k).filter (fun C => P (C.map (addLeftEmbedding t)))).card : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have := hprob t ht
    rwa [le_div_iff₀ hNpos] at this
  have hswap : ∑ t ∈ -S, ((((Y.powersetCard k).filter (fun C => P (C.map (addLeftEmbedding t)))).card : ℕ) : ℝ)
      = ∑ C ∈ Y.powersetCard k, ((((-S).filter (fun t => P (C.map (addLeftEmbedding t)))).card : ℕ) : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap, Finset.sum_const, nsmul_eq_mul, Finset.card_neg] at hsum
  have hconst : (S.card : ℝ) * (((2 * K) ^ k)⁻¹ * N) =
      (Y.powersetCard k).card • ((S.card : ℝ) / (2 * K) ^ k) := by
    rw [nsmul_eq_mul, ← hN]; ring
  rw [hconst, ← Finset.sum_const] at hsum
  obtain ⟨C, hC, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨C, hC, hle⟩

end translates

end RestrictedAPInverse.AlmostPeriodic
