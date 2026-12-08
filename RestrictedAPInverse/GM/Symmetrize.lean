module

public import RestrictedAPInverse.GM.Transposition
public import RestrictedAPInverse.GM.Polarization
public import RestrictedAPInverse.GM.NormEquiv
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic

/-!
# [GM] §12.3: symmetrizing the multilinear part, discarding the rank part, twisting

Steps of the proof of `GM.UkInverseTheorem` ([GM] L4270-L4282), `k - 1 = m + 2` variables, `G = 𝔽_pⁿ`, `p > m + 2` (`p ≥ k`):

* `GM.symmetrize` — the symmetrization claim (not proved in the source): `symmArgumentCor` bounds `prank(φ^ml - φ^ml_π)`
  for each permutation only; the symmetric form is the average `σ = ((m+2)!)⁻¹ ∑_π φ^ml_π` (it needs `p ≥ k`), which is
  symmetric (`symAvg_symm`), multilinear (`symAvg_isFormOn`) and satisfies `φ^ml - σ = ((m+2)!)⁻¹ ∑_π (φ^ml - φ^ml_π)`, of
  partition rank at most `(m+2)! · C (log (2/c))^A` by subadditivity (`partitionRankLE_sum`, `partitionRankLE_smul`).
* `GM.discard_rank_part` — the claim discarding the rank part (not proved in the source): if `prank(φ - σ) ≤ R` and
  `c ≤ |𝔼_{a,x} d_a f(x) ω^{φ(a)}|` then `(c p^{-2R})^{2^{k-1}} ≤ |𝔼_{a,x} d_a f(x) ω^{σ(a)}|` (level sets, the `unifBound2`
  passage with the corrected phase, and Jensen).
* `GM.mderIter_twist`, `GM.twist_gowers_bound` — the key step of applying the induction hypothesis
  (not written out in the source): `d_a(f ω^g) = d_a f ω^{∑_I (-1)^{|I|} g(x - ∑_I a)}`; with the polarization `g` of the symmetric `σ`
  (`GM.polarization_backward`) `‖f ω^{g}‖_{U^{k-1}} ≥ c₃` whenever `c₃ ≤ |𝔼 d_a f ω^{σ}|`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section rank

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

omit [Fintype ι] in
/-- Scalar multiples of a form of partition rank `≤ r` have partition rank `≤ r`. -/
lemma partitionRankLE_smul {α : (∀ i, G i) → ZMod p} {r : ℕ} (κ : ZMod p) [∀ i, Fintype (G i)] [Fintype ι]
    (h : PartitionRankLE p α r) : PartitionRankLE p (fun x => κ * α x) r := by
  obtain ⟨r', hr', I, β, γ, hI, hsum⟩ := h
  refine ⟨r', hr', I, fun j x => κ * β j x, γ, fun j => ⟨(hI j).1, (hI j).2.1, ?_, (hI j).2.2.2⟩, fun x => ?_⟩
  · refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
    · simp only
      rw [(hI j).2.2.1.1 x y h]
    · simp only
      rw [(hI j).2.2.1.2 i hi x a b]
      ring
  · simp only
    rw [hsum x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

omit [Fintype ι] in
/-- Finite sums: partition rank is subadditive. -/
lemma partitionRankLE_sum {κ : Type*} [DecidableEq κ] [∀ i, Fintype (G i)] [Fintype ι] (s : Finset κ)
    (α : κ → (∀ i, G i) → ZMod p) (r : κ → ℕ) (h : ∀ i ∈ s, PartitionRankLE p (α i) (r i)) :
    PartitionRankLE p (fun x => ∑ i ∈ s, α i x) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [partitionRankLE_zero_iff]
    intro x; rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact partitionRankLE_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end rank

section sym

variable {p : ℕ} [Fact p.Prime] {n N : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- The average `σ = (N!)⁻¹ ∑_π ψ_π` of the permuted forms. -/
def symAvg (ψ : (Fin N → 𝔾) → ZMod p) : (Fin N → 𝔾) → ZMod p :=
  fun a => ((N.factorial : ZMod p))⁻¹ * ∑ π : Equiv.Perm (Fin N), psiPerm ψ π a

lemma symAvg_isFormOn {ψ : (Fin N → 𝔾) → ZMod p} (hψ : IsFormOn p Finset.univ ψ) :
    IsFormOn p Finset.univ (symAvg ψ) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  · simp only [symAvg]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    exact (isFormOn_psiPerm hψ π).2 i hi x a b

lemma symAvg_symm (ψ : (Fin N → 𝔾) → ZMod p) (τ : Equiv.Perm (Fin N)) (a : Fin N → 𝔾) :
    symAvg ψ (fun j => a (τ j)) = symAvg ψ a := by
  simp only [symAvg]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun π => rfl)

lemma sub_symAvg {ψ : (Fin N → 𝔾) → ZMod p} (hN : (N.factorial : ZMod p) ≠ 0) (a : Fin N → 𝔾) :
    ψ a - symAvg ψ a = ((N.factorial : ZMod p))⁻¹ * ∑ π : Equiv.Perm (Fin N), (ψ a - psiPerm ψ π a) := by
  simp only [symAvg]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

end sym

open Classical in
/-- **Symmetrization** ([GM] L4270): for a multilinear `φ` on `G^{m+2}` (`m + 2 < p`) with
`c ≤ |𝔼_{a,x} d_a f(x) ω^{φ(a)}|` there is a symmetric multilinear `σ` with `prank(φ - σ) ≤ C (log(2/c))^A`, `C, A`
depending on `m` only. Deviation from the source: the symmetric form is not named there (see the module docstring); it is
the average over the permutations. -/
theorem symmetrize (m : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime], m + 2 < p → ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ (φ : (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p), IsFormOn p Finset.univ φ →
        ∀ c : ℝ, 0 < c → c ≤ ‖𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
            mderIter (m + 2) a f x * ep p (φ a)‖ →
        ∃ σ : (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p, IsFormOn p Finset.univ σ ∧
          (∀ (π : Equiv.Perm (Fin (m + 2))) (a : Fin (m + 2) → (Fin n → ZMod p)), σ (fun j => a (π j)) = σ a) ∧
          ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧ PartitionRankLE p (fun a => φ a - σ a) r := by
  obtain ⟨C₀, A₀, hC₀, hA₀, hcor⟩ := symmArgumentCor m
  refine ⟨(m + 2).factorial * C₀, A₀, by positivity, hA₀, ?_⟩
  intro p _ hp n f hf φ hφ c hc hcorr
  have hN : ((m + 2).factorial : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd ((Nat.Prime.dvd_factorial (Fact.out : Nat.Prime p)).1 h) (by omega)
  refine ⟨symAvg φ, symAvg_isFormOn hφ, fun π a => symAvg_symm φ π a, ?_⟩
  choose r hr hrank using fun π : Equiv.Perm (Fin (m + 2)) => hcor p n f hf φ hφ c hc hcorr π
  refine ⟨∑ π, r π, ?_, ?_⟩
  · push_cast
    calc ∑ π, (r π : ℝ) ≤ ∑ _π : Equiv.Perm (Fin (m + 2)), C₀ * Real.log (2 / c) ^ A₀ :=
          Finset.sum_le_sum fun π _ => hr π
      _ = ((m + 2).factorial * C₀) * Real.log (2 / c) ^ A₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          ring
  · have h1 := partitionRankLE_sum Finset.univ (fun π a => φ a - psiPerm φ π a) r (fun π _ => hrank π)
    have h2 := partitionRankLE_smul (((m + 2).factorial : ZMod p)⁻¹) h1
    have e : (fun a => φ a - symAvg φ a) = fun a =>
        ((m + 2).factorial : ZMod p)⁻¹ * ∑ π : Equiv.Perm (Fin (m + 2)), (φ a - psiPerm φ π a) := by
      funext a
      exact sub_symAvg hN a
    rw [e]
    exact h2

section discard

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

open Classical in
/-- **Discarding the rank part** ([GM] L4272-L4278): `φ = σ + ∑_{j<R'} α_j β_j` (`prank(φ - σ) ≤ R`,
`R' ≤ R`) and `c ≤ |𝔼_{a,x} d_a f(x) ω^{φ(a)}|` give `(c p^{-2R})^{2^{k-1}} ≤ |𝔼_{a,x} d_a f(x) ω^{σ(a)}|` (`k - 1 = m + 2`;
the source's `δ₂^{O(1)} p^{-O(m')}`). -/
theorem discard_rank_part (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (φ σ : (Fin (m + 2) → 𝔾) → ZMod p) (hσ : IsFormOn p Finset.univ σ) (c : ℝ) (hc : 0 < c)
    (hcorr : c ≤ ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (φ a)‖)
    (R : ℕ) (hrank : PartitionRankLE p (fun a => φ a - σ a) R) :
    (c / (p : ℝ) ^ (2 * R)) ^ (2 ^ (m + 2)) ≤
      ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (σ a)‖ := by
  obtain ⟨R', hR', I, β, γ, hIf, hsum⟩ := hrank
  have hσadd : ∀ i x a b, σ (Function.update x i (a + b)) = σ (Function.update x i a) + σ (Function.update x i b) :=
    fun i x a b => hσ.2 i (Finset.mem_univ i) x a b
  have hdec : ∀ a, φ a - σ a = ∑ j, β j a * γ j a := hsum
  obtain ⟨ν, ν', hν⟩ := level_set_restriction p (m + 2) R' f φ σ β γ hdec c hcorr
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hδ0 : 0 < c / (p : ℝ) ^ (2 * R') := by positivity
  obtain ⟨h1, h2⟩ := box_norm_passage_level p (m + 1) f hf σ hσadd I β γ
    (fun j => ⟨(hIf j).1, (hIf j).2.1, (hIf j).2.2.1, (hIf j).2.2.2⟩) ν ν' _ hδ0.le hν
  have hZ : (c / (p : ℝ) ^ (2 * R')) ^ (2 ^ (m + 2)) ≤
      ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (σ a)‖ := by
    rw [← h2, Complex.norm_real]
    exact h1.trans (le_abs_self _)
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) hZ
  exact div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_right₀ hp1 (by omega))

/-- The twist rule: `d_{a_1}⋯d_{a_r}(f ω^{g})(x) = d_{a_1}⋯d_{a_r} f(x) ω^{∑_I (-1)^{|I|} g(x - ∑_I a)}`
([GM] L4280, the rule `d_a(h χ(u)) = d_a h χ(∇_a u)` unwritten in the source). -/
lemma mderIter_twist (r : ℕ) (f : 𝔾 → ℂ) (g : 𝔾 → ZMod p) (a : Fin r → 𝔾) (x : 𝔾) :
    mderIter r a (fun y => f y * ep p (g y)) x =
      mderIter r a f x *
        ep p (∑ I : Finset (Fin r), ((-1 : ℤ) ^ I.card) • g (x - ∑ i ∈ I, a i)) := by
  rw [mderIter_eq_prod_finset, mderIter_eq_prod_finset]
  simp only [iterate_conj_mul, conj_iterate_ep, Finset.prod_mul_distrib]
  rw [prod_ep]

/-- **Applying the induction hypothesis**, the twist ([GM] L4279-L4282): for a symmetric multilinear `σ`
(`m + 2 < p`) with `c₃ ≤ |𝔼_{a,x} d_a f(x) ω^{σ(a)}|` there is a polynomial `g` of total degree `≤ m + 2` (`= k - 1`) with
`c₃ ≤ ‖f ω^{g}‖_{U^{m+2}}` (the twist `f' = f ω^{g}` of the source, `d_a f' = d_a f ω^{σ(a)}`, and `x^{1/2^{k-1}} ≥ x` on `[0,1]`). -/
theorem twist_gowers_bound (m : ℕ) (hp : m + 2 < p) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (σ : (Fin (m + 2) → 𝔾) → ZMod p) (hσ : IsFormOn p Finset.univ σ)
    (hsym : ∀ (π : Equiv.Perm (Fin (m + 2))) (a : Fin (m + 2) → 𝔾), σ (fun j => a (π j)) = σ a)
    (c₃ : ℝ) (hcorr : c₃ ≤ ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (σ a)‖) :
    ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ m + 2 ∧
      c₃ ≤ gowersNorm (m + 2) (fun x => f x * ep p (MvPolynomial.eval x g)) := by
  obtain ⟨g, hg, hd⟩ := polarization_backward p (m + 2) hp σ hσ hsym
  refine ⟨g, hg, ?_⟩
  set f' : 𝔾 → ℂ := fun x => f x * ep p (MvPolynomial.eval x g) with hf'
  have hcube : gowersCubeAvg (m + 2) f' = 𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (σ a) := by
    rw [gowersCubeAvg_eq_expect_mderIter]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun x _ => ?_
    rw [hf', mderIter_twist, hd a x]
  obtain ⟨h0, h1⟩ := gowersCubeAvg_eq_ofReal (m + 2) (by omega) f'
  have hnorm : ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (σ a)‖ =
      gowersNorm (m + 2) f' ^ (2 ^ (m + 2)) := by
    rw [← hcube, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
  have hle1 : ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (σ a)‖ ≤ 1 :=
    corr_norm_le_one p (m + 2) f hf σ
  by_cases ht : gowersNorm (m + 2) f' ≤ 1
  · calc c₃ ≤ gowersNorm (m + 2) f' ^ (2 ^ (m + 2)) := hnorm ▸ hcorr
      _ ≤ gowersNorm (m + 2) f' := pow_le_of_le_one h0 ht (by positivity)
  · push Not at ht
    exact (hcorr.trans hle1).trans ht.le

end discard

end GM
end RestrictedAPInverse
