module

public import RestrictedAPInverse.AlmostPeriodic.Distributions
public import RestrictedAPInverse.AlmostPeriodic.Hoeffding
public import RestrictedAPInverse.AlmostPeriodic.BinomialMoments
public import RestrictedAPInverse.AlmostPeriodic.Counting
public import Mathlib.Analysis.MeanInequalities

/-!
# L^p almost-periodicity of Croot--Sisask, left translates

[CrootSisask] (`arXiv:1003.2978v2/prob-almost-periods.tex`), Proposition `L_p-local-left` (L336-L359) and the steps of
its proof, for a **finite abelian group in additive notation** (the source is written for arbitrary finite groups and
left translates; every consumer in this project is abelian).  In the abelian case `S⁻¹ = -S`,
`TT⁻¹ = T - T`, `tx = t + x`.

Covered here: the hypergeometric moments (L329-L332, L731-L732), the hypergeometric moment bound
(L344-L349), the sum and Markov step (L350-L353), the reuse of the translate argument (L354-L356), the bound for `λ` and the
choice of `k` (L356-L358) and `L_p-local-left` itself (L336-L342).

**Source issue (repair used).**  The printed bound `λ ≤ 2(m|A|/k)^m 3.05^m max(‖1_A*1_B‖_m, 20 m|AB||A|/k)^m` puts
`|AB|` inside the `m`-th power, so it yields `|AB|^m`, while the conclusion has `|AB|` to the first power.  The correct
form (Minkowski in `ℓ^m`) is `λ ≤ 2 (m|A|/k)^m (3‖1_A*1_B‖_m + (m|A|/k)|AB|^{1/m})^m`; with `k = ⌈49m/ε⌉` it implies the
stated conclusion (`4 (592/2401)^m ≤ 1`).
-/

@[expose] public noncomputable section

open Finset
open scoped Pointwise

namespace RestrictedAPInverse.AlmostPeriodic

/-- **CrootSisask.hyper_moments** (arXiv:1003.2978v2/prob-almost-periods.tex L329-L332, proof L731-L732): for `m ≥ 1`
and `X` hypergeometric with parameters `N`, `M`, `k` (`M ≤ N`, `k ≤ N`),
`E |X - kM/N|^{2m} ≤ 2 (3m kM/N + m²)^m`.  Proof: the comparison with the binomial law
(`hypergeometric_vs_binomial`) and the binomial moment bound (`binomial_moments` with `n = k`, `p = M/N`). -/
theorem hyper_moments {N M k : ℕ} (hM : M ≤ N) (hk : k ≤ N) {m : ℝ} (hm : 1 ≤ m) :
    hyperExpect N M k (fun x => |x - k * M / N| ^ (2 * m)) ≤
      2 * (3 * m * (k * M / N) + m ^ 2) ^ m := by
  have h1 := (hypergeometric_vs_binomial hM hk).2 m (by linarith)
  have hp0 : (0 : ℝ) ≤ (M : ℝ) / N := by positivity
  have hp1 : (M : ℝ) / N ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hM
  have h2 := binomial_moments (n := k) hp0 hp1 hm
  have e : (k : ℝ) * ((M : ℝ) / N) = k * M / N := by rw [mul_div_assoc]
  have h3 := h1.trans h2
  rwa [e] at h3

section lp

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- (Local definition; [CrootSisask] L295 and L347, `μ_C := 1_C |A| / k`.) The normalised indicator `μ_C` of a
`k`-subset `C` relative to the set `A`. -/
def muC (A : Finset G) (k : ℕ) (C : Finset G) : G → ℝ := fun x => (A.card : ℝ) / k * indicatorFn C x

/-- (Local abbreviation.) The convolution `1_A * 1_B` of the two indicator functions. -/
def convInd (A B : Finset G) : G → ℝ := convFn (indicatorFn A) (indicatorFn B)

/-- (Local definition; [CrootSisask] L350-L353.) The quantity `λ := 2 (m|A|/k)^m ∑_{x ∈ A + B} (3·1_A*1_B(x) + m|A|/k)^m`
bounding the expected `2m`-th moment `E ‖μ_C*1_B − 1_A*1_B‖_{2m}^{2m}`. -/
def lambdaCS (A B : Finset G) (m : ℝ) (k : ℕ) : ℝ :=
  2 * (m * A.card / k) ^ m * ∑ x ∈ A + B, (3 * convInd A B x + m * A.card / k) ^ m

lemma conv_muC (A : Finset G) (k : ℕ) (C : Finset G) (g : G → ℝ) (x : G) :
    convFn (muC A k C) g x = (A.card : ℝ) / k * convFn (indicatorFn C) g x := by
  unfold convFn muC
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma convInd_eq_card (A B : Finset G) (x : G) :
    convInd A B x = ((A ∩ B.image (fun b => x - b)).card : ℝ) := convFn_indicatorFn A B x

/-- **CrootSisask.L_p-local-left#hypergeometric-moment-bound**
(arXiv:1003.2978v2/prob-almost-periods.tex L344-L349; abelian case). For a uniform random `k`-subset `C` of `A`
(`1 ≤ k ≤ |A|`) and `x ∈ G`, the random variable `1_C*1_B(x) = |C ∩ (x - B)|` is hypergeometric with `N = |A|`,
`M = 1_A*1_B(x) = |A ∩ (x - B)|`, and
`E |μ_C*1_B(x) − 1_A*1_B(x)|^{2m} ≤ 2 (m|A|/k)^m (3·1_A*1_B(x) + m|A|/k)^m`; `E` is the average over `C ∈ binom(A,k)`. -/
theorem hypergeometric_moment_bound (A B : Finset G) {k : ℕ} (hk : 1 ≤ k) (hkA : k ≤ A.card) {m : ℝ}
    (hm : 1 ≤ m) (x : G) :
    (∑ C ∈ A.powersetCard k, |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m)) /
        (A.card.choose k : ℝ) ≤
      2 * (m * A.card / k) ^ m * (3 * convInd A B x + m * A.card / k) ^ m := by
  set Bx := B.image (fun b => x - b) with hBx
  set Z := A ∩ Bx with hZdef
  have hZ : Z ⊆ A := inter_subset_left
  have hN : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hconv : convInd A B x = Z.card := convInd_eq_card A B x
  have hterm : ∀ C ∈ A.powersetCard k,
      |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m) =
        ((A.card : ℝ) / k) ^ (2 * m) *
          (fun y : ℝ => |y - k * Z.card / A.card| ^ (2 * m)) ((C ∩ Z).card : ℝ) := by
    intro C hC
    have hCA : C ⊆ A := (mem_powersetCard.mp hC).1
    rw [conv_muC, convFn_indicatorFn, hconv]
    have hCZ : C ∩ Bx = C ∩ Z := by
      ext y
      simp only [mem_inter, hZdef]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hCA h1, h2⟩
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    rw [hCZ]
    have e : (A.card : ℝ) / k * ((C ∩ Z).card : ℝ) - Z.card =
        (A.card / k) * (((C ∩ Z).card : ℝ) - k * Z.card / A.card) := by
      field_simp
    rw [e, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (by positivity)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_powersetCard_apply_card_inter A Z hZ k hkA (fun y : ℝ => |y - k * Z.card / A.card| ^ (2 * m)),
    hconv]
  have hCpos : (0 : ℝ) < (A.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkA
  have hhyp := hyper_moments (N := A.card) (M := Z.card) (k := k) (card_le_card hZ) hkA hm
  have hc : (0 : ℝ) ≤ ((A.card : ℝ) / k) ^ (2 * m) := by positivity
  calc ((A.card : ℝ) / k) ^ (2 * m) *
          ((A.card.choose k : ℝ) * hyperExpect A.card Z.card k (fun y => |y - k * Z.card / A.card| ^ (2 * m))) /
          (A.card.choose k : ℝ)
      = ((A.card : ℝ) / k) ^ (2 * m) *
          hyperExpect A.card Z.card k (fun y => |y - k * Z.card / A.card| ^ (2 * m)) := by
        field_simp
    _ ≤ ((A.card : ℝ) / k) ^ (2 * m) * (2 * (3 * m * (k * Z.card / A.card) + m ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left hhyp hc
    _ = 2 * (m * A.card / k) ^ m * (3 * (Z.card : ℝ) + m * A.card / k) ^ m := by
        have h1 : ((A.card : ℝ) / k) ^ (2 * m) = (((A.card : ℝ) / k) ^ (2 : ℝ)) ^ m := by
          rw [Real.rpow_mul (by positivity)]
        have h2 : (m * A.card / k) ^ m * (3 * (Z.card : ℝ) + m * A.card / k) ^ m =
            ((m * A.card / k) * (3 * (Z.card : ℝ) + m * A.card / k)) ^ m := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
        have h3 : (((A.card : ℝ) / k) ^ (2 : ℝ)) ^ m * (3 * m * (k * Z.card / A.card) + m ^ 2) ^ m =
            ((m * A.card / k) * (3 * (Z.card : ℝ) + m * A.card / k)) ^ m := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [Real.rpow_two]
          field_simp
        rw [h1, mul_assoc 2 _ _, h2, ← h3]
        ring

lemma convFn_indicatorFn_eq_zero {A B C : Finset G} (hC : C ⊆ A) {x : G} (hx : x ∉ A + B) :
    convFn (indicatorFn C) (indicatorFn B) x = 0 := by
  rw [convFn_indicatorFn]
  have : C ∩ B.image (fun b => x - b) = ∅ := by
    ext y
    simp only [mem_inter, mem_image, Finset.notMem_empty, iff_false, not_and, not_exists]
    intro hy b hb hby
    apply hx
    have : x = y + b := by rw [← hby]; abel
    rw [this]
    exact Finset.add_mem_add (hC hy) hb
  rw [this]; simp

lemma convInd_nonneg (A B : Finset G) (x : G) : 0 ≤ convInd A B x := by
  rw [convInd_eq_card]; positivity

lemma lambdaCS_nonneg (A B : Finset G) (m : ℝ) (k : ℕ) (hm : 0 ≤ m) : 0 ≤ lambdaCS A B m k := by
  unfold lambdaCS
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  have := convInd_nonneg A B x
  positivity

/-- **CrootSisask.L_p-local-left#sum-and-markov** (arXiv:1003.2978v2/prob-almost-periods.tex L350-L353; abelian
case). Summing the pointwise moment bound over `x ∈ A + B` (outside `A + B` both functions vanish):
`E_C ‖μ_C*1_B − 1_A*1_B‖_{2m}^{2m} ≤ λ`, hence by Markov's inequality
`P_C(‖μ_C*1_B − 1_A*1_B‖_{2m}^{2m} ≤ 2λ) ≥ 1/2`; `C` is uniform in `binom(A,k)`. -/
theorem sum_and_markov (A B : Finset G) {k : ℕ} (hk : 1 ≤ k) (hkA : k ≤ A.card) {m : ℝ} (hm : 1 ≤ m) :
    (∑ C ∈ A.powersetCard k,
        ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m)) /
          (A.card.choose k : ℝ) ≤ lambdaCS A B m k ∧
    (1 : ℝ) / 2 ≤
      (((A.powersetCard k).filter (fun C =>
          ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m) ≤
            2 * lambdaCS A B m k)).card : ℝ) / (A.card.choose k : ℝ) := by
  classical
  have hCpos : (0 : ℝ) < (A.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkA
  have hm0 : 0 < 2 * m := by linarith
  set Q : Finset G → ℝ := fun C =>
    ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m) with hQ
  have hQnn : ∀ C, 0 ≤ Q C := fun C => Finset.sum_nonneg fun x _ => by positivity
  -- restriction of the sum to `A + B`
  have hrestr : ∀ C ∈ A.powersetCard k, Q C =
      ∑ x ∈ A + B, |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m) := by
    intro C hC
    have hCA : C ⊆ A := (mem_powersetCard.mp hC).1
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [conv_muC, convFn_indicatorFn_eq_zero hCA hx, convInd, convFn_indicatorFn_eq_zero subset_rfl hx]
    simp [Real.zero_rpow hm0.ne']
  have hE : (∑ C ∈ A.powersetCard k, Q C) / (A.card.choose k : ℝ) ≤ lambdaCS A B m k := by
    rw [Finset.sum_congr rfl hrestr, Finset.sum_comm, div_le_iff₀ hCpos]
    calc _ ≤ ∑ y ∈ A + B, (2 * (m * A.card / k) ^ m * (3 * convInd A B y + m * A.card / k) ^ m) *
            (A.card.choose k : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have := hypergeometric_moment_bound A B hk hkA hm y
          rwa [div_le_iff₀ hCpos] at this
      _ = lambdaCS A B m k * (A.card.choose k : ℝ) := by
          unfold lambdaCS
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨hE, ?_⟩
  by_contra hcon
  replace hcon := not_le.mp hcon
  have hlam := lambdaCS_nonneg A B m k (by linarith)
  set n : ℝ := (A.card.choose k : ℝ) with hn
  set Bad := (A.powersetCard k).filter (fun C => ¬ Q C ≤ 2 * lambdaCS A B m k) with hBad
  have hsplit := Finset.card_filter_add_card_filter_not (s := A.powersetCard k)
    (fun C => Q C ≤ 2 * lambdaCS A B m k)
  have hcard : ((A.powersetCard k).card : ℝ) = n := by rw [Finset.card_powersetCard]
  have hsplit' : (((A.powersetCard k).filter (fun C => Q C ≤ 2 * lambdaCS A B m k)).card : ℝ) +
      (Bad.card : ℝ) = n := by rw [← hcard]; exact_mod_cast hsplit
  rw [div_lt_iff₀ hCpos] at hcon
  have hbadhalf : n / 2 < Bad.card := by linarith
  have hBadne : Bad.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Bad.card := by linarith [hCpos]
    exact_mod_cast this
  have hlt : ∑ C ∈ Bad, 2 * lambdaCS A B m k < ∑ C ∈ Bad, Q C :=
    Finset.sum_lt_sum_of_nonempty hBadne fun C hC => by
      simpa [hBad] using (Finset.mem_filter.mp hC).2
  have hsub : ∑ C ∈ Bad, Q C ≤ ∑ C ∈ A.powersetCard k, Q C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C _ _ => hQnn C
  have hE' : ∑ C ∈ A.powersetCard k, Q C ≤ lambdaCS A B m k * n := by
    rwa [div_le_iff₀ hCpos] at hE
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  nlinarith

lemma convFn_indicatorFn_map_add (C : Finset G) (g : G → ℝ) (t x : G) :
    convFn (indicatorFn (C.map (addLeftEmbedding t))) g x = convFn (indicatorFn C) g (x - t) := by
  unfold convFn
  rw [← Fintype.sum_equiv (Equiv.addLeft t) (fun z => indicatorFn C z * g (x - t - z))
    (fun y => indicatorFn (C.map (addLeftEmbedding t)) y * g (x - y))]
  intro z
  have hmem : (t + z ∈ C.map (addLeftEmbedding t)) ↔ z ∈ C := by simp
  simp only [Equiv.coe_addLeft, indicatorFn, hmem, sub_add_eq_sub_sub]

lemma sum_translate_dist (A B : Finset G) (k : ℕ) (C : Finset G) (t : G) (p : ℝ) :
    ∑ x, |convFn (muC A k (C.map (addLeftEmbedding t))) (indicatorFn B) x - convInd A B x| ^ p =
      ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B (t + x)| ^ p := by
  simp_rw [conv_muC, convFn_indicatorFn_map_add]
  rw [← Fintype.sum_equiv (Equiv.addLeft t)
    (fun y => |(A.card : ℝ) / k * convFn (indicatorFn C) (indicatorFn B) y - convInd A B (t + y)| ^ p)
    (fun x => |(A.card : ℝ) / k * convFn (indicatorFn C) (indicatorFn B) (x - t) - convInd A B x| ^ p)]
  intro y
  simp

/-- **CrootSisask.L_p-local-left#reuse-translate-argument** (arXiv:1003.2978v2/prob-almost-periods.tex L354-L356;
abelian case). Take "`C` approximates `A`" to mean `‖μ_C*1_B − 1_A*1_B‖_{2m}^{2m} ≤ 2λ` for `k`-sets `C` (the `L^{2m}`
notion, `sum_and_markov` supplies the probability `≥ 1/2`), `|S + A| ≤ K|A|`, `1 ≤ k ≤ |A|/2`. Then
(`translate_counting`, `existence_of_C`) there is a `k`-subset `C` of `S + A` such that
`T := {t ∈ S⁻¹ : ‖μ_C*1_B(·) − 1_A*1_B(t + ·)‖_{2m}^{2m} ≤ 2λ}` has size at least `|S|/(2K)^k`. -/
theorem reuse_translate_argument (A B S : Finset G) (hS : S.Nonempty) {K : ℝ}
    (hK : ((S + A).card : ℝ) ≤ K * A.card) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ A.card) {m : ℝ} (hm : 1 ≤ m) :
    ∃ C ∈ (S + A).powersetCard k, (S.card : ℝ) / (2 * K) ^ k ≤
      (((-S).filter (fun t =>
        ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B (t + x)| ^ (2 * m) ≤
          2 * lambdaCS A B m k)).card : ℝ) := by
  classical
  have hmark := (sum_and_markov A B hk1 (by omega) hm).2
  have hAS : A.card ≤ (S + A).card := by
    obtain ⟨s, hs⟩ := hS
    calc A.card = (A.map (addLeftEmbedding s)).card := by simp
      _ ≤ (S + A).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [mem_map, addLeftEmbedding_apply] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact Finset.add_mem_add hs ha
  have hprob := fun t (ht : t ∈ -S) => translate_counting A S hK hk1 hk2
    (fun C => ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m) ≤
      2 * lambdaCS A B m k) (by rw [Finset.card_powersetCard]; exact hmark) ht
  obtain ⟨C, hC, hle⟩ := existence_of_C A S K (k := k) (by omega)
    (fun C => ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B x| ^ (2 * m) ≤
      2 * lambdaCS A B m k) hprob
  refine ⟨C, hC, ?_⟩
  refine hle.trans (le_of_eq ?_)
  congr 2
  refine Finset.filter_congr fun t _ => ?_
  simp only [sum_translate_dist]

/-- Triangle inequality in `ℓ^p` (`p ≥ 1`) for two approximations to a common function `g`. -/
lemma sum_rpow_dist_le_of_two {p : ℝ} (hp : 1 ≤ p) (a b g : G → ℝ) {X : ℝ} (hX : 0 ≤ X)
    (ha : ∑ x, |a x - g x| ^ p ≤ X) (hb : ∑ x, |g x - b x| ^ p ≤ X) :
    ∑ x, |a x - b x| ^ p ≤ 2 ^ p * X := by
  have hp0 : 0 < p := by linarith
  have hmink := Real.Lp_add_le (Finset.univ : Finset G) (fun x => a x - g x) (fun x => g x - b x) hp
  have e : ∀ x, a x - g x + (g x - b x) = a x - b x := fun x => by ring
  simp only [e] at hmink
  have h1 : (∑ x, |a x - g x| ^ p) ^ (1 / p) ≤ X ^ (1 / p) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => by positivity) ha (by positivity)
  have h2 : (∑ x, |g x - b x| ^ p) ^ (1 / p) ≤ X ^ (1 / p) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => by positivity) hb (by positivity)
  have h3 : (∑ x, |a x - b x| ^ p) ^ (1 / p) ≤ 2 * X ^ (1 / p) := by linarith
  have hS : 0 ≤ ∑ x, |a x - b x| ^ p := Finset.sum_nonneg fun x _ => by positivity
  calc ∑ x, |a x - b x| ^ p = ((∑ x, |a x - b x| ^ p) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hS, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    _ ≤ (2 * X ^ (1 / p)) ^ p := Real.rpow_le_rpow (by positivity) h3 hp0.le
    _ = 2 ^ p * X := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX, one_div,
          inv_mul_cancel₀ hp0.ne', Real.rpow_one]

lemma sum_rpow_shift {p : ℝ} (h : G → ℝ) (a : G) : ∑ x, |h (x + a)| ^ p = ∑ x, |h x| ^ p :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => rfl

/-- The Minkowski form of the bound for `λ` (repair of the printed bound at L356-L357):
`λ ≤ 2 (m|A|/k)^m (3 ‖1_A*1_B‖_m + (m|A|/k) |A + B|^{1/m})^m`. -/
lemma lambdaCS_le (A B : Finset G) {m : ℝ} (hm : 1 ≤ m) (k : ℕ) :
    lambdaCS A B m k ≤ 2 * (m * A.card / k) ^ m *
      (3 * (∑ x, convInd A B x ^ m) ^ (1 / m) + (m * A.card / k) * ((A + B).card : ℝ) ^ (1 / m)) ^ m := by
  have hm0 : 0 < m := by linarith
  set u : ℝ := m * A.card / k with hu
  have hu0 : 0 ≤ u := by positivity
  unfold lambdaCS
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmink := Real.Lp_add_le_of_nonneg (A + B) (f := fun x => 3 * convInd A B x) (g := fun _ => u) hm
    (fun x _ => by have := convInd_nonneg A B x; positivity) (fun _ _ => hu0)
  have hsupp : ∑ x ∈ A + B, convInd A B x ^ m = ∑ x, convInd A B x ^ m := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have : convInd A B x = 0 := convFn_indicatorFn_eq_zero subset_rfl hx
    rw [this, Real.zero_rpow hm0.ne']
  have hA : (∑ x ∈ A + B, (3 * convInd A B x) ^ m) ^ (1 / m) = 3 * (∑ x, convInd A B x ^ m) ^ (1 / m) := by
    simp_rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (convInd_nonneg A B _)]
    rw [← Finset.mul_sum, hsupp, Real.mul_rpow (by positivity)
      (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (convInd_nonneg A B x) m),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hm0.ne', Real.rpow_one]
  have hB : (∑ _x ∈ A + B, u ^ m) ^ (1 / m) = u * ((A + B).card : ℝ) ^ (1 / m) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hu0, mul_one_div_cancel hm0.ne', Real.rpow_one]
  rw [hA, hB] at hmink
  have hnn : 0 ≤ ∑ x ∈ A + B, (3 * convInd A B x + u) ^ m :=
    Finset.sum_nonneg fun x _ => by have := convInd_nonneg A B x; positivity
  calc ∑ x ∈ A + B, (3 * convInd A B x + u) ^ m
      = ((∑ x ∈ A + B, (3 * convInd A B x + u) ^ m) ^ (1 / m)) ^ m := by
        rw [← Real.rpow_mul hnn, one_div, inv_mul_cancel₀ hm0.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by simpa [mul_comm] using hmink) hm0.le

/-- The arithmetic of the last step of the proof of `L_p-local-left`: with `k ≥ 49m/ε`, the bound
`‖f_t − f‖_{2m}^{2m} ≤ 2^{2m}·2λ` and the Minkowski bound for `λ` give the stated right-hand side. -/
lemma final_arithmetic (A B : Finset G) {ε m : ℝ} (hε0 : 0 < ε) (hm : 1 ≤ m) {k : ℕ}
    (hk49 : 49 * m / ε ≤ k) :
    (2 : ℝ) ^ (2 * m) * (2 * lambdaCS A B m k) ≤
      max (ε ^ m * (A + B).card * A.card ^ m) (∑ x, convInd A B x ^ m) * (ε ^ m * A.card ^ m) := by
  have hm0 : 0 < m := by linarith
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk49
  have hk' : 49 * m ≤ k * ε := by rwa [div_le_iff₀ hε0] at hk49
  have hcard : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hcardB : (0 : ℝ) ≤ ((A + B).card : ℝ) := Nat.cast_nonneg _
  set u : ℝ := m * A.card / k with hu
  have hu0 : 0 ≤ u := by positivity
  have hu_le : u ≤ ε * A.card / 49 := by
    rw [hu, div_le_iff₀ hkpos]
    nlinarith
  have hfm : 0 ≤ ∑ x, convInd A B x ^ m :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (convInd_nonneg A B x) m
  set Mx : ℝ := max (ε ^ m * (A + B).card * A.card ^ m) (∑ x, convInd A B x ^ m) with hMx
  have hMx0 : 0 ≤ Mx := le_trans hfm (le_max_right _ _)
  set R : ℝ := Mx ^ (1 / m) with hR
  have hR0 : 0 ≤ R := by positivity
  have hRm : R ^ m = Mx := by
    rw [hR, ← Real.rpow_mul hMx0, one_div, inv_mul_cancel₀ hm0.ne', Real.rpow_one]
  have hN : (∑ x, convInd A B x ^ m) ^ (1 / m) ≤ R :=
    Real.rpow_le_rpow hfm (le_max_right _ _) (by positivity)
  set a : ℝ := ε * A.card * ((A + B).card : ℝ) ^ (1 / m) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha_pow : a ^ m = ε ^ m * (A + B).card * A.card ^ m := by
    rw [ha, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hε0.le hcard,
      ← Real.rpow_mul hcardB, one_div, inv_mul_cancel₀ hm0.ne', Real.rpow_one]
    ring
  have ha_le : a ≤ R := by
    calc a = (a ^ m) ^ (1 / m) := by
          rw [← Real.rpow_mul ha0, mul_one_div_cancel hm0.ne', Real.rpow_one]
      _ ≤ Mx ^ (1 / m) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          rw [ha_pow]; exact le_max_left _ _
  have hu_ab : u * ((A + B).card : ℝ) ^ (1 / m) ≤ R / 49 := by
    calc u * ((A + B).card : ℝ) ^ (1 / m) ≤ (ε * A.card / 49) * ((A + B).card : ℝ) ^ (1 / m) :=
          mul_le_mul_of_nonneg_right hu_le (by positivity)
      _ = a / 49 := by rw [ha]; ring
      _ ≤ R / 49 := by linarith
  have hbr : 3 * (∑ x, convInd A B x ^ m) ^ (1 / m) + u * ((A + B).card : ℝ) ^ (1 / m) ≤ (148 / 49) * R := by
    linarith
  have hlam : lambdaCS A B m k ≤ 2 * u ^ m * ((148 / 49) * R) ^ m := by
    refine (lambdaCS_le A B hm k).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow (by positivity) hbr hm0.le
  have e4 : (2 : ℝ) ^ (2 * m) = 4 ^ m := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  have hbase : (4 * u * ((148 / 49) * R)) ≤ (592 / 2401) * (ε * A.card) * R := by
    have : 4 * u * ((148 / 49) * R) = (592 / 49) * u * R := by ring
    rw [this]
    have h2 : (592 / 49) * u ≤ (592 / 49) * (ε * A.card / 49) := by linarith
    calc (592 / 49) * u * R ≤ (592 / 49) * (ε * A.card / 49) * R := mul_le_mul_of_nonneg_right h2 hR0
      _ = (592 / 2401) * (ε * A.card) * R := by ring
  have hsmall : (592 / 2401 : ℝ) ^ m ≤ 592 / 2401 := by
    calc (592 / 2401 : ℝ) ^ m ≤ (592 / 2401 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hm
      _ = 592 / 2401 := Real.rpow_one _
  calc (2 : ℝ) ^ (2 * m) * (2 * lambdaCS A B m k)
      ≤ 4 ^ m * (2 * (2 * u ^ m * ((148 / 49) * R) ^ m)) := by
        rw [e4]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * (4 * u * ((148 / 49) * R)) ^ m := by
        have h4 : (4 * u * ((148 / 49) * R)) ^ m = 4 ^ m * u ^ m * ((148 / 49) * R) ^ m := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hu0]
        rw [h4]
        ring
    _ ≤ 4 * ((592 / 2401) * (ε * A.card) * R) ^ m := by
        gcongr
    _ = 4 * (592 / 2401 : ℝ) ^ m * ((ε * A.card) ^ m * R ^ m) := by
        rw [Real.mul_rpow (by positivity) hR0, Real.mul_rpow (by positivity) (by positivity)]
        ring
    _ ≤ 1 * ((ε * A.card) ^ m * R ^ m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 592 / 2401) m]
    _ = Mx * (ε ^ m * A.card ^ m) := by
        rw [hRm, Real.mul_rpow hε0.le hcard]; ring

/-- **CrootSisask.L_p-local-left#bound-lambda-and-choose-k** (arXiv:1003.2978v2/prob-almost-periods.tex L356-L358;
abelian case; the printed argument is repaired here).
(1) `λ ≤ 2 (m|A|/k)^m (3 ‖1_A*1_B‖_m + (m|A|/k)|AB|^{1/m})^m` (Minkowski in `ℓ^m`; the printed
`2(m|A|/k)^m 3.05^m max(‖1_A*1_B‖_m, 20 m|AB||A|/k)^m` has `|AB|` inside the `m`-th power).
(2) With `k = ⌈49m/ε⌉`: if `T` is a set of translates with `‖μ_C*1_B(·) − 1_A*1_B(t + ·)‖_{2m}^{2m} ≤ 2λ` for `t ∈ T`
(the `T` and `C` of the reuse step), then for every `t ∈ T - T`
`‖1_A*1_B(t + ·) − 1_A*1_B‖_{2m}^{2m} ≤ max(ε^m|AB||A|^m, ‖1_A*1_B‖_m^m) ε^m|A|^m`, the stated bound with `|AB|` to the
first power (triangle inequality in `ℓ^{2m}`, `4 (592/2401)^m ≤ 1`). -/
theorem bound_lambda_and_choose_k (A B : Finset G) {ε m : ℝ} (hε0 : 0 < ε) (hm : 1 ≤ m) {k : ℕ}
    (hk : k = ⌈49 * m / ε⌉₊) :
    lambdaCS A B m k ≤ 2 * (m * A.card / k) ^ m *
      (3 * (∑ x, convInd A B x ^ m) ^ (1 / m) + (m * A.card / k) * ((A + B).card : ℝ) ^ (1 / m)) ^ m ∧
    ∀ T C : Finset G,
      (∀ t ∈ T, ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B (t + x)| ^ (2 * m) ≤
        2 * lambdaCS A B m k) →
      ∀ t ∈ T - T, ∑ x, |convInd A B (t + x) - convInd A B x| ^ (2 * m) ≤
        max (ε ^ m * (A + B).card * A.card ^ m) (∑ x, convInd A B x ^ m) * (ε ^ m * A.card ^ m) := by
  refine ⟨lambdaCS_le A B hm k, ?_⟩
  intro T C hT t ht
  have hk49 : 49 * m / ε ≤ k := by rw [hk]; exact Nat.le_ceil _
  obtain ⟨t1, ht1, t2, ht2, rfl⟩ := Finset.mem_sub.mp ht
  have hlam := lambdaCS_nonneg A B m k (by linarith)
  have hreidx : ∑ x, |convInd A B (t1 - t2 + x) - convInd A B x| ^ (2 * m) =
      ∑ x, |convInd A B (t1 + x) - convInd A B (t2 + x)| ^ (2 * m) := by
    rw [← sum_rpow_shift (fun x => convInd A B (t1 - t2 + x) - convInd A B x) t2]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : t1 - t2 + (t2 + x) = t1 + x := by abel
    simp only [add_comm x t2, e1]
  rw [hreidx]
  have h1 := hT t1 ht1
  have h2 := hT t2 ht2
  simp_rw [abs_sub_comm (convFn (muC A k C) (indicatorFn B) _)] at h1 h2
  have := sum_rpow_dist_le_of_two (p := 2 * m) (by linarith) (fun x => convInd A B (t1 + x))
    (fun x => convInd A B (t2 + x)) (convFn (muC A k C) (indicatorFn B)) (by linarith) h1
    (by simpa [abs_sub_comm] using h2)
  exact this.trans (final_arithmetic A B hε0 hm hk49)

/-- **CrootSisask.L_p-local-left** (arXiv:1003.2978v2/prob-almost-periods.tex L336-L342, proof L343-L359), the
abelian case in additive notation (`S⁻¹ = -S`, `TT⁻¹ = T - T`, `tx = t + x`, `‖f‖_p^p = ∑_x |f x|^p`).
Let `A, B` be finite subsets of the finite abelian group `G` (`A` non-empty, which is implicit in the source:
without it the statement fails for `K < 1/2`), `ε ∈ (0,1)`, `m ≥ 1` real, `S ⊆ G` with `|S + A| ≤ K|A|`.
Then there is `T ⊆ -S` with `|T| ≥ |S|/(2K)^{50m/ε}` such that for every `t ∈ T - T`
`‖1_A*1_B(t + ·) − 1_A*1_B‖_{2m}^{2m} ≤ max(ε^m |A+B| |A|^m, ‖1_A*1_B‖_m^m) ε^m |A|^m`.
The constants are explicit (the source has no `O(1)`). -/
theorem L_p_local_left (A B : Finset G) (hA : A.Nonempty) {ε m : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : 1 ≤ m) (S : Finset G) {K : ℝ} (hK : ((S + A).card : ℝ) ≤ K * A.card) :
    ∃ T ⊆ -S, (S.card : ℝ) / (2 * K) ^ (50 * m / ε) ≤ T.card ∧
      ∀ t ∈ T - T, ∑ x, |convInd A B (t + x) - convInd A B x| ^ (2 * m) ≤
        max (ε ^ m * (A + B).card * A.card ^ m) (∑ x, convInd A B x ^ m) * (ε ^ m * A.card ^ m) := by
  classical
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  have hm0 : 0 < m := by linarith
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨a0, ha0⟩ := hA
  have hAcard : 0 < A.card := Finset.card_pos.mpr ⟨a0, ha0⟩
  have hSA : S.card ≤ (S + A).card := by
    calc S.card = (S.map (addRightEmbedding a0)).card := by simp
      _ ≤ (S + A).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [mem_map, addRightEmbedding_apply] at hy
        obtain ⟨s, hs, rfl⟩ := hy
        exact Finset.add_mem_add hs ha0
  have hAS : A.card ≤ (S + A).card := by
    calc A.card = (A.map (addLeftEmbedding s0)).card := by simp
      _ ≤ (S + A).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [mem_map, addLeftEmbedding_apply] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact Finset.add_mem_add hs0 ha
  have hK1 : 1 ≤ K := by
    have h1 : (A.card : ℝ) ≤ (S + A).card := by exact_mod_cast hAS
    have h2 : (0 : ℝ) < A.card := by exact_mod_cast hAcard
    nlinarith
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  set k : ℕ := ⌈49 * m / ε⌉₊ with hk
  have hk49 : 49 * m / ε ≤ k := Nat.le_ceil _
  have hkup : (k : ℝ) < 49 * m / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmε : 1 ≤ m / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hkN : (k : ℝ) ≤ 50 * m / ε := by
    have : 49 * m / ε + 1 ≤ 50 * m / ε := by
      have : 50 * m / ε = 49 * m / ε + m / ε := by ring
      linarith
    linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ 49 * m / ε := by
      have : 49 * m / ε = 49 * (m / ε) := by ring
      linarith
    exact_mod_cast (this.trans hk49)
  by_cases hk2 : 2 * k ≤ A.card
  · -- main case
    obtain ⟨C, hC, hle⟩ := reuse_translate_argument A B S ⟨s0, hs0⟩ hK hk1 hk2 hm
    refine ⟨(-S).filter (fun t =>
        ∑ x, |convFn (muC A k C) (indicatorFn B) x - convInd A B (t + x)| ^ (2 * m) ≤
          2 * lambdaCS A B m k), Finset.filter_subset _ _, ?_, ?_⟩
    · refine le_trans ?_ hle
      have hpos : (0 : ℝ) < (2 * K) ^ k := by positivity
      have hmono : (2 * K) ^ k ≤ (2 * K) ^ (50 * m / ε) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hkN
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hmono
    · intro t ht
      exact (bound_lambda_and_choose_k A B hε0 hm hk).2 _ C (fun t ht => (Finset.mem_filter.mp ht).2) t ht
  · -- the case `k > |A|/2`: a single translate suffices
    refine ⟨{-s0}, by simpa using hs0, ?_, ?_⟩
    · rw [Finset.card_singleton, Nat.cast_one, div_le_one (by positivity)]
      have hN2 : (2 : ℝ) ≤ 50 * m / ε := by
        have : 50 * m / ε = 50 * (m / ε) := by ring
        linarith
      have hAlt : (A.card : ℝ) < 2 * k := by exact_mod_cast (not_le.mp hk2)
      have hAN : (A.card : ℝ) < 2 * (50 * m / ε) := by
        have : (k : ℝ) < 50 * m / ε := by
          have h50 : 49 * m / ε + 1 ≤ 50 * m / ε := by
            have : 50 * m / ε = 49 * m / ε + m / ε := by ring
            linarith
          linarith
        linarith
      set N : ℝ := 50 * m / ε with hNdef
      have hbern : N ≤ (2 : ℝ) ^ (N - 1) := by
        have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := N - 1) (by linarith)
        norm_num at this
        linarith
      have hpow : (2 : ℝ) ^ (N - 1) ≤ (2 * K) ^ (N - 1) :=
        Real.rpow_le_rpow (by norm_num) h2K (by linarith)
      have hS' : (S.card : ℝ) ≤ K * A.card := (by exact_mod_cast hSA : (S.card : ℝ) ≤ (S + A).card).trans hK
      have hKA : K * (A.card : ℝ) ≤ K * (2 * N) := mul_le_mul_of_nonneg_left hAN.le (by linarith)
      have hrs : (2 * K) ^ (N - 1) = (2 * K) ^ N / (2 * K) := Real.rpow_sub_one (by positivity) N
      rw [hrs, le_div_iff₀ (by positivity)] at hpow
      nlinarith
    · intro t ht
      have h0 : t = 0 := by
        obtain ⟨t1, ht1, t2, ht2, rfl⟩ := Finset.mem_sub.mp ht
        rw [Finset.mem_singleton] at ht1 ht2
        rw [ht1, ht2]; simp
      subst h0
      simp only [zero_add, sub_self, abs_zero]
      rw [Real.zero_rpow (by linarith)]
      simp only [Finset.sum_const_zero]
      have : 0 ≤ ε ^ m * ((A + B).card : ℝ) * A.card ^ m := by positivity
      exact mul_nonneg (le_max_of_le_left this) (by positivity)

end lp

end RestrictedAPInverse.AlmostPeriodic
