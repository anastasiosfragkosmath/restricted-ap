module

public import RestrictedAPInverse.Rank.NzCommon

/-!
# `nonzeroConn`: good slices ([LukaRank] L368-L377)

`tau t lam` is the form `τ_{t,λ}` of L369-L370 on `G_{J∖i₀}`:
`τ_{t,λ}(x') = ρ(x'[t]) - ∑_{i : I'_i = J'} λ_i γ_i(x'[t])` where `I'_i = I_i ∖ {i₀}`, `J' = J ∖ {i₀}`;
for `i ∈ F'` (`I_i = J'`) `γ_i(x'[t]) = γ_i(x')`, so this is the printed `∑_{F'} λγ_i(x') + ∑_F λγ_i(x', t)`.
`goodT` is the set `T` of slices `t` with `|𝔼_{x'} ep(τ_{t,λ})| ≤ 2 p^{3r+2} η` for all `λ`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- The slice `x ↦ f(x[i₀ := t])`. -/
def sl (i₀ : ι) (t : G i₀) (f : (∀ i, G i) → ZMod p) : (∀ i, G i) → ZMod p :=
  fun x => f (Function.update x i₀ t)

/-- The restricted coordinate sets `I'_i = I_i ∖ {i₀}`. -/
def Ired (i₀ : ι) (I : Fin r → Finset ι) : Fin r → Finset ι := fun i => (I i).erase i₀

/-- `τ_{t,λ}` ([LukaRank] L369-L370). -/
def tau (J : Finset ι) (i₀ : ι) (ρ : (∀ i, G i) → ZMod p) (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p) (t : G i₀) (lam : Fin r → ZMod p) : (∀ i, G i) → ZMod p :=
  fun x => sl i₀ t ρ x - topSum (J.erase i₀) (Ired i₀ I) (fun i => sl i₀ t (γ i)) lam x

lemma sbias_form_nonneg {J : Finset ι} (hJ : J.Nonempty) (a : ∀ i, G i) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p J f) : (sbias p J a f).im = 0 ∧ 0 ≤ (sbias p J a f).re := by
  have := sbias_le_top J a (fun S x => if S = J then f x else 0) hJ (by
    intro S _
    by_cases h : S = J
    · subst h; simpa using hf
    · simpa [h] using isFormOn_zero S)
  simpa using this.2

lemma norm_sbias_form {J : Finset ι} (hJ : J.Nonempty) (a : ∀ i, G i) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p J f) : ‖sbias p J a f‖ = (sbias p J a f).re :=
  norm_eq_re_of_im_eq_zero (sbias_form_nonneg hJ a hf).1 (sbias_form_nonneg hJ a hf).2

lemma isFormOn_tau {J : Finset ι} {i₀ : ι} {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p J ρ)
    {I : Fin r → Finset ι} {γ : Fin r → (∀ i, G i) → ZMod p} (hγ : ∀ i, IsFormOn p (I i) (γ i)) (t : G i₀)
    (lam : Fin r → ZMod p) : IsFormOn p (J.erase i₀) (tau J i₀ ρ I γ t lam) := by
  unfold tau topSum
  refine isFormOn_sub (isFormOn_slice hρ i₀ t) (isFormOn_sum _ _ fun i hi => ?_)
  have hI : Ired i₀ I i = J.erase i₀ := (mem_filter.1 hi).2
  rw [← hI]
  exact isFormOn_const_mul (isFormOn_slice (hγ i) i₀ t) _

/-- Changing the base point in the coordinate `i₀ ∉ J'` does not change averages of functions ignoring `i₀`. -/
lemma sbias_update_base {J' : Finset ι} {i₀ : ι} (hi : i₀ ∉ J') (a : ∀ i, G i) (t : G i₀)
    {g : (∀ i, G i) → ZMod p} (hg : ∀ x z, g (Function.update x i₀ z) = g x) :
    sbias p J' (Function.update a i₀ t) g = sbias p J' a g := by
  have hcard : (slab J' (Function.update a i₀ t)).card = (slab J' a).card := by
    refine Finset.card_nbij' (fun x => Function.update x i₀ (a i₀)) (fun x => Function.update x i₀ t) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, Finset.mem_coe, mem_slab] at hx ⊢
      intro j hj
      by_cases h : j = i₀
      · subst h; simp
      · rw [Function.update_of_ne h]; simpa [Function.update_of_ne h] using hx j hj
    · intro x hx
      simp only [Finset.mem_coe, mem_slab] at hx ⊢
      intro j hj
      by_cases h : j = i₀
      · subst h; simp
      · rw [Function.update_of_ne h, hx j hj]; simp [Function.update_of_ne h]
    · intro x hx
      have h : x i₀ = t := by simpa using mem_slab.1 (Finset.mem_coe.1 hx) i₀ hi
      beta_reduce
      rw [Function.update_idem, ← h]; simp
    · intro x hx
      have h : x i₀ = a i₀ := mem_slab.1 (Finset.mem_coe.1 hx) i₀ hi
      beta_reduce
      rw [Function.update_idem, ← h]; simp
  rw [sbias_eq_sum_div, sbias_eq_sum_div, hcard]
  congr 1
  refine Finset.sum_nbij' (fun x => Function.update x i₀ (a i₀)) (fun x => Function.update x i₀ t) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, mem_slab] at hx ⊢
    intro j hj
    by_cases h : j = i₀
    · subst h; simp
    · rw [Function.update_of_ne h]; simpa [Function.update_of_ne h] using hx j hj
  · intro x hx
    simp only [Finset.mem_coe, mem_slab] at hx ⊢
    intro j hj
    by_cases h : j = i₀
    · subst h; simp
    · rw [Function.update_of_ne h, hx j hj]; simp [Function.update_of_ne h]
  · intro x hx
    have h : x i₀ = t := by simpa using mem_slab.1 hx i₀ hi
    beta_reduce
    rw [Function.update_idem, ← h]; simp
  · intro x hx
    have h : x i₀ = a i₀ := mem_slab.1 hx i₀ hi
    beta_reduce
    rw [Function.update_idem, ← h]; simp
  · intro x _
    rw [hg]

/-- The averaged bound `𝔼_t |𝔼_{x'} ep(τ_{t,λ})| ≤ η` ([LukaRank] L371-L375: `biasHomog` twice, the first time only for
its nonnegativity). -/
theorem avg_tau_le {J : Finset ι} (a : ∀ i, G i) {i₀ : ι} (hi₀ : i₀ ∈ J) (hJ2 : 2 ≤ J.card)
    {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p J ρ) {I : Fin r → Finset ι} (hI : ∀ i, I i ⊆ J)
    {γ : Fin r → (∀ i, G i) → ZMod p} (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hq : QuasiHyp J a ρ I γ)
    (lam : Fin r → ZMod p) :
    ∑ t : G i₀, ‖sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)‖ ≤ Fintype.card (G i₀) * eta p J.card r := by
  have hJne : J.Nonempty := ⟨i₀, hi₀⟩
  have hJ'ne : (J.erase i₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi₀]; omega
  set f : (∀ i, G i) → ZMod p := fun x => ρ x - topSum (J.erase i₀) (Ired i₀ I) γ lam x with hf
  have hτ : ∀ t, tau J i₀ ρ I γ t lam = fun x => f (Function.update x i₀ t) := fun t => rfl
  have hsplit := sbias_split (p := p) a hi₀ f
  have hg : (Fintype.card (G i₀) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ t : G i₀, sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam) =
      (Fintype.card (G i₀) : ℂ) * sbias p J a f := by
    rw [hsplit]; simp only [hτ]; field_simp
  have hnorm : ‖sbias p J a f‖ ≤ eta p J.card r := by
    let c : Fin r → ZMod p := fun i => -(if Ired i₀ I i = J.erase i₀ then lam i else 0)
    have h1 := sbias_top_bound hJne a ρ hρ I hI γ hγ c (K := ∅) (Finset.empty_subset _)
      (fun h => by simp [← h] at hJne) (fun _ => 0) (isFormOn_zero _)
    have e1 : sbias p J a f = sbias p J a (fun x => ρ x + ∑ i, c i * γ i x + 0) := by
      refine sbias_congr fun x _ => ?_
      simp only [hf, c, topSum, add_zero]
      have : ∑ i, (-(if Ired i₀ I i = J.erase i₀ then lam i else 0)) * γ i x =
          -∑ i ∈ univ.filter (fun i => Ired i₀ I i = J.erase i₀), lam i * γ i x := by
        simp only [neg_mul, ite_mul, zero_mul, Finset.sum_neg_distrib]
        rw [Finset.sum_filter]
      rw [this]; ring
    have e2 : (fun x => ρ x + ∑ i ∈ univ.filter (fun i => I i = J), c i * γ i x) =
        fun x => ρ x - topSum J I γ lam x := by
      funext x
      unfold topSum
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiJ : I i = J := (mem_filter.1 hi).2
      have : Ired i₀ I i = J.erase i₀ := by simp [Ired, hiJ]
      simp [c, this]
    rw [e2] at h1
    rw [e1]
    exact h1.trans (hq lam)
  have hnn : ∀ t, ‖sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)‖ =
      (sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)).re := fun t =>
    norm_sbias_form hJ'ne a (isFormOn_tau hρ hγ t lam)
  simp only [hnn]
  have : ∑ t : G i₀, (sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)).re =
      ((Fintype.card (G i₀) : ℂ) * sbias p J a f).re := by
    rw [← hsum, Complex.re_sum]
  rw [this]
  calc ((Fintype.card (G i₀) : ℂ) * sbias p J a f).re = Fintype.card (G i₀) * (sbias p J a f).re := by
        simp
    _ ≤ Fintype.card (G i₀) * ‖sbias p J a f‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg _)
    _ ≤ Fintype.card (G i₀) * eta p J.card r := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)

/-- The set `T` of good slices ([LukaRank] L376-L377). -/
def goodT (J : Finset ι) (i₀ : ι) (a : ∀ i, G i) (ρ : (∀ i, G i) → ZMod p) (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p) : Finset (G i₀) :=
  univ.filter fun t => ∀ lam : Fin r → ZMod p,
    ‖sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)‖ ≤ 2 * (p : ℝ) ^ (3 * r + 2) * eta p J.card r

/-- **Good slices** ([LukaRank] L368-L377): the set `T = goodT` has density at least
`1 - ½ p^{-2r-2}`. -/
theorem card_goodT_compl_le {J : Finset ι} (a : ∀ i, G i) {i₀ : ι} (hi₀ : i₀ ∈ J) (hJ2 : 2 ≤ J.card)
    {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p J ρ) {I : Fin r → Finset ι} (hI : ∀ i, I i ⊆ J)
    {γ : Fin r → (∀ i, G i) → ZMod p} (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hq : QuasiHyp J a ρ I γ) :
    (((univ.filter fun t => t ∉ goodT J i₀ a ρ I γ).card : ℕ) : ℝ) ≤
      (1 / 2) * ((p : ℝ) ^ (2 * r + 2))⁻¹ * Fintype.card (G i₀) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hη : 0 < eta p J.card r := eta_pos (Fact.out : p.Prime).pos _ _
  set M : ℝ := 2 * (p : ℝ) ^ (3 * r + 2) * eta p J.card r with hM
  have hMpos : 0 < M := by rw [hM]; positivity
  let Bad : (Fin r → ZMod p) → Finset (G i₀) := fun lam =>
    univ.filter fun t => M < ‖sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)‖
  have hsub : (univ.filter fun t => t ∉ goodT J i₀ a ρ I γ) ⊆ Finset.univ.biUnion Bad := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and, goodT, not_forall, not_le] at ht
    obtain ⟨lam, hlam⟩ := ht
    simp only [mem_biUnion, mem_univ, true_and, Bad, mem_filter]
    exact ⟨lam, hlam⟩
  have hBad : ∀ lam, ((Bad lam).card : ℝ) ≤ Fintype.card (G i₀) / (2 * (p : ℝ) ^ (3 * r + 2)) := by
    intro lam
    have h1 : (Bad lam).card • M ≤ ∑ t ∈ Bad lam, ‖sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)‖ :=
      Finset.card_nsmul_le_sum _ _ _ fun t ht => (mem_filter.1 ht).2.le
    have h2 : ∑ t ∈ Bad lam, ‖sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)‖ ≤
        ∑ t : G i₀, ‖sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _
    have h3 := avg_tau_le a hi₀ hJ2 hρ hI hγ hq lam
    rw [nsmul_eq_mul] at h1
    rw [le_div_iff₀ (by positivity)]
    have : ((Bad lam).card : ℝ) * (2 * (p : ℝ) ^ (3 * r + 2) * eta p J.card r) ≤
        Fintype.card (G i₀) * eta p J.card r := h1.trans (h2.trans h3)
    nlinarith [hη]
  calc (((univ.filter fun t => t ∉ goodT J i₀ a ρ I γ).card : ℕ) : ℝ)
      ≤ ((Finset.univ.biUnion Bad).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ((∑ lam : Fin r → ZMod p, (Bad lam).card : ℕ) : ℝ) := Nat.cast_le.2 Finset.card_biUnion_le
    _ ≤ ∑ _lam : Fin r → ZMod p, Fintype.card (G i₀) / (2 * (p : ℝ) ^ (3 * r + 2)) := by
        push_cast; exact Finset.sum_le_sum fun lam _ => hBad lam
    _ = (1 / 2) * ((p : ℝ) ^ (2 * r + 2))⁻¹ * Fintype.card (G i₀) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
          Fintype.card_fin]
        push_cast
        have : (p : ℝ) ^ (3 * r + 2) = (p : ℝ) ^ r * (p : ℝ) ^ (2 * r + 2) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        field_simp

/-- **`LukaRank.eq.xkrank`** ([LukaRank] L377): for every `t ∈ T` and every `λ`,
`𝔼_{x'} ep(ρ(x'[t]) - ∑_{F'} λγ_i(x') - ∑_F λγ_i(x'[t])) ≤ 2 p^{3r+2} η` (the bias is a nonnegative real,
`sbias_form_nonneg`, so its real part is its modulus). -/
theorem xkrank {J : Finset ι} (a : ∀ i, G i) {i₀ : ι} {ρ : (∀ i, G i) → ZMod p} {I : Fin r → Finset ι}
    {γ : Fin r → (∀ i, G i) → ZMod p} {t : G i₀} (ht : t ∈ goodT J i₀ a ρ I γ) (lam : Fin r → ZMod p) :
    (sbias p (J.erase i₀) a (tau J i₀ ρ I γ t lam)).re ≤ 2 * (p : ℝ) ^ (3 * r + 2) * eta p J.card r :=
  (Complex.re_le_norm _).trans ((mem_filter.1 ht).2 lam)

end RestrictedAPInverse.Rank
