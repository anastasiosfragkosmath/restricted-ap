module

public import RestrictedAPInverse.Extension.OrthoStrong3

/-!
# [MultilinearExtensions] Proposition `orthoStrong`
The final counting (the missing step of the printed proof): the points with (i)-(iii) have density at
least `p^{-k(N0+1)}` (`goodPt_density`); for each pair `c1 ≠ c2` and each `λ` without zero entry the bad points have
density at most `p^m p^a (1/2k²) p^{-T}` (`bad_card_le`); there are at most `k²` pairs and `p^k` vectors `λ`, so the bad
points have density at most `(1/2) p^{k+m+a-T} < p^{-k(N0+1)}` because `T ≥ k(N0 + 1) + k + a + m + 1`
(`exponent_ineq`). Hence a point with (i)-(iv) exists.

The conditions (iv) are stated for `λ` with `λ_j ≠ 0` for `j ∉ {c1, c2}` (the coordinates `c1, c2` of `z - λ e` are
replaced by `y_{c1}, y_{c2}` in `innerAvg`, so `λ_{c1}, λ_{c2}` play no role); `innerAvg` is the printed average
`𝔼_{y_{c1}, y_{c2}} ep(ρ(y_{c1}, y_{c2}, (z_j - λ_j e_j)_j) - ∑_i μ_i β_i(y_{c1}, y_{c2}, (z_j - λ_j e_j)_j))`, with the sum over
all `i` and `μ_i = 0` unless `c1, c2 ∈ I_i` (the set `ℐ_{c1,c2}`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}

open Classical in
/-- The set of bad points for `(c1, c2, λ)`. -/
def badSet (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) (z : ∀ i, G i) (lam : ι → ZMod p) (c1 c2 : ι) :
    Finset (∀ i, G i) :=
  Finset.univ.filter fun e : ∀ i, G i => ∃ μ ∈ Mset β c1 c2,
    ((p : ℝ) ^ ((m + 1) * 2 ^ (Fintype.card ι + 2)))⁻¹ <
      ‖innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j)‖

/-- The real inequality of the final counting. -/
lemma final_ineq (P : ℝ) (hP : 2 ≤ P) (k m a E1 T : ℕ) (hT : E1 + k + a + m + 1 ≤ T) (hk : 1 ≤ k) :
    (k : ℝ) * k * P ^ k * (P ^ m * P ^ a * (1 / (2 * (k : ℝ) ^ 2) * (P ^ T)⁻¹)) < (P ^ E1)⁻¹ := by
  have hP0 : 0 < P := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set Y : ℝ := P ^ k * P ^ m * P ^ a * P ^ E1 with hY
  have hY0 : 0 < Y := by positivity
  have h1 : Y * P ≤ P ^ T := by
    have : Y * P = P ^ (k + m + a + E1 + 1) := by
      rw [hY, pow_succ, pow_add, pow_add, pow_add]
    rw [this]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1 / 2) * Y < P ^ T := by nlinarith [mul_le_mul_of_nonneg_left hP hY0.le]
  have hT0 : 0 < P ^ T := by positivity
  have hE0 : 0 < P ^ E1 := by positivity
  have e1 : (k : ℝ) * k * P ^ k * (P ^ m * P ^ a * (1 / (2 * (k : ℝ) ^ 2) * (P ^ T)⁻¹)) =
      (1 / 2) * (P ^ k * P ^ m * P ^ a) * (P ^ T)⁻¹ := by
    field_simp
  have e2 : (P ^ E1)⁻¹ - (1 / 2) * (P ^ k * P ^ m * P ^ a) * (P ^ T)⁻¹ =
      (P ^ T - (1 / 2) * Y) * ((P ^ T)⁻¹ * (P ^ E1)⁻¹) := by
    rw [hY]; field_simp
  rw [e1, ← sub_pos, e2]
  have : 0 < P ^ T - (1 / 2) * Y := by linarith
  positivity

open Classical in
/-- **`MLExt.orthoStrong`** ([MultilinearExtensions] Proposition `orthoStrong`, `arXiv:1906.04807v1/main.tex` L420-L466): let `ρ` satisfy the quasirandomness condition, `z` be a point and `pts` a family
of at most `2𝐬 + 2` points (the points `q^0, …, q^s` and `p^0, …, p^t` of two `𝐬`-good sequences). There is a point `e`
with (i) `ρ(e) = -1`, (ii) `ρ(e_I, pts_a) = 0` for all proper non-empty `I`, (iii) `β_j(e_J, pts_a) = 0` for all non-empty
`J ⊆ I_j` (including `J = I_j`), and (iv) for all `c1 ≠ c2`, all `λ` with `λ_j ≠ 0` for `j ∉ {c1, c2}` and all
`μ` supported on `ℐ_{c1,c2}`, `‖𝔼_{y_{c1}, y_{c2}} ep(ρ(y; z - λ e) - ∑ μ_i β_i(y; z - λ e))‖ ≤ p^{-(m+1)2^{k+2}}`. -/
theorem orthoStrong [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) (z : ∀ i, G i)
    {κp : Type*} [Fintype κp] (pts : κp → ∀ i, G i) (hn : Fintype.card κp ≤ 2 * pathBound ι + 2) :
    ∃ e : ∀ i, G i, ρ e = -1 ∧
      (∀ a, ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ρ (I.piecewise e (pts a)) = 0) ∧
      (∀ a (j : Fin m) (J : Finset ι), J.Nonempty → J ⊆ β.supp j → β.comp j (J.piecewise e (pts a)) = 0) ∧
      ∀ c1 c2 : ι, c1 ≠ c2 → ∀ lam : ι → ZMod p, (∀ j, j ≠ c1 → j ≠ c2 → lam j ≠ 0) →
        ∀ μ : Fin m → ZMod p, (∀ i, ¬ (c1 ∈ β.supp i ∧ c2 ∈ β.supp i) → μ i = 0) →
          ‖innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j)‖ ≤
            ((p : ℝ) ^ ((m + 1) * 2 ^ (Fintype.card ι + 2)))⁻¹ := by
  set k := Fintype.card ι with hk
  have hk1 : 1 ≤ k := Fintype.card_pos
  have hdens := goodPt_density hρ hqr pts hn
  have hT : k * (N0 ι m + 1) + k + (m + 1) * 2 ^ (k + 2) + m + 1 ≤
      (2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3) := exponent_ineq k m hk1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  -- the pairs and the vectors `λ`
  let Pairs : Finset (ι × ι) := (Finset.univ ×ˢ Finset.univ).filter fun q => q.1 ≠ q.2
  let Lams : Finset (ι → ZMod p) := Finset.univ.filter fun lam => ∀ j, lam j ≠ 0
  have hPairs : Pairs.card ≤ k * k := by
    calc Pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).card := Finset.card_filter_le _ _
      _ = k * k := by simp [Finset.card_product, hk]
  have hLams : Lams.card ≤ p ^ k := by
    calc Lams.card ≤ (Finset.univ : Finset (ι → ZMod p)).card := Finset.card_filter_le _ _
      _ = p ^ k := by simp [Finset.card_univ, Fintype.card_fun, ZMod.card, hk]
  let BadU : Finset (∀ i, G i) := (Pairs ×ˢ Lams).biUnion fun x => badSet ρ β z x.2 x.1.1 x.1.2
  set a : ℕ := (m + 1) * 2 ^ (k + 2) with ha
  set bound : ℝ := 1 / (2 * (k : ℝ) ^ 2) *
    ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹ with hbound
  have hbad : (BadU.card : ℝ) ≤ (k : ℝ) * k * (p : ℝ) ^ k *
      ((p : ℝ) ^ m * (p : ℝ) ^ a * bound * Fintype.card (∀ i, G i)) := by
    have h1 : (BadU.card : ℝ) ≤ ∑ x ∈ Pairs ×ˢ Lams, ((badSet ρ β z x.2 x.1.1 x.1.2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    have h2 : ∀ x ∈ Pairs ×ˢ Lams, ((badSet ρ β z x.2 x.1.1 x.1.2).card : ℝ) ≤
        (p : ℝ) ^ m * (p : ℝ) ^ a * bound * Fintype.card (∀ i, G i) := by
      intro x hx
      obtain ⟨_, hl⟩ := Finset.mem_product.1 hx
      have hl' : ∀ j, x.2 j ≠ 0 := (Finset.mem_filter.1 hl).2
      exact bad_card_le hρ hqr z x.2 hl' x.1.1 x.1.2
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product]
    have hB : 0 ≤ (p : ℝ) ^ m * (p : ℝ) ^ a * bound * Fintype.card (∀ i, G i) := by positivity
    have h3 : ((Pairs.card * Lams.card : ℕ) : ℝ) ≤ (k : ℝ) * k * (p : ℝ) ^ k := by
      have : ((Pairs.card * Lams.card : ℕ) : ℝ) ≤ ((k * k * p ^ k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hPairs hLams
      simpa using this
    exact mul_le_mul_of_nonneg_right h3 hB
  have hlt : (BadU.card : ℝ) < ((Finset.univ.filter fun e => GoodPt ρ β pts e).card : ℝ) := by
    refine lt_of_le_of_lt hbad (lt_of_lt_of_le ?_ hdens)
    have hD : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    have := final_ineq (p : ℝ) hp2 k m a (k * (N0 ι m + 1)) _ (by omega) hk1
    calc (k : ℝ) * k * (p : ℝ) ^ k * ((p : ℝ) ^ m * (p : ℝ) ^ a * bound * Fintype.card (∀ i, G i))
        = ((k : ℝ) * k * (p : ℝ) ^ k * ((p : ℝ) ^ m * (p : ℝ) ^ a * bound)) * Fintype.card (∀ i, G i) := by ring
      _ < ((p : ℝ) ^ (k * (N0 ι m + 1)))⁻¹ * Fintype.card (∀ i, G i) := by
          gcongr
  have hlt' : BadU.card < (Finset.univ.filter fun e => GoodPt ρ β pts e).card := by exact_mod_cast hlt
  obtain ⟨e, he, heB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  have hgood : GoodPt ρ β pts e := (Finset.mem_filter.1 he).2
  refine ⟨e, hgood.1, fun a I h1 h2 => hgood.mix_rho a h1 h2,
    fun a j J h1 h2 => hgood.mix_beta a j h1 h2, ?_⟩
  intro c1 c2 hc lam hlam μ hμ
  -- adjust `λ` at `c1, c2`
  let lam' : ι → ZMod p := fun j => if j = c1 ∨ j = c2 then 1 else lam j
  have hlam' : ∀ j, lam' j ≠ 0 := by
    intro j
    by_cases hj : j = c1 ∨ j = c2
    · simp [lam', hj]
    · push Not at hj
      simpa [lam', hj.1, hj.2] using hlam j hj.1 hj.2
  have hmem : ((c1, c2), lam') ∈ Pairs ×ˢ Lams := by
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · simpa [Pairs] using hc
    · simpa [Lams] using hlam'
  have hnb : e ∉ badSet ρ β z lam' c1 c2 := fun h =>
    heB (Finset.mem_biUnion.2 ⟨((c1, c2), lam'), hmem, h⟩)
  have hμM : μ ∈ Mset β c1 c2 := by simpa [Mset] using hμ
  have hnot : ¬ (((p : ℝ) ^ ((m + 1) * 2 ^ (Fintype.card ι + 2)))⁻¹ <
      ‖innerAvg ρ β μ c1 c2 (fun j => z j - lam' j • e j)‖) := fun h =>
    hnb (by simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨μ, hμM, h⟩)
  have heq : innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j) =
      innerAvg ρ β μ c1 c2 (fun j => z j - lam' j • e j) := by
    have hpt : ∀ (y1 : G c1) (y2 : G c2),
        Function.update (Function.update (fun j => z j - lam j • e j) c1 y1) c2 y2 =
          Function.update (Function.update (fun j => z j - lam' j • e j) c1 y1) c2 y2 := by
      intro y1 y2
      funext j
      by_cases h2 : j = c2
      · subst h2; simp
      · by_cases h1 : j = c1
        · subst h1; simp [Function.update_of_ne h2]
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, lam', h1, h2]
    simp only [innerAvg, hpt]
  rw [heq]
  exact not_lt.1 hnot

end RestrictedAPInverse.Extension
