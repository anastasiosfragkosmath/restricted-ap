module

public import RestrictedAPInverse.Rank.NzSetup

/-!
# `nonzeroConn`: common neighbours of pairs ([LukaRank] L343-L366)

`i₀` is the coordinate `k` split off; `x'[t]` is `Function.update x' i₀ t`, so `(x_{[k-1]}, t)` of the source is
`x'[t]` for a point `x'` of the slab `slab (J.erase i₀) a`. `AddIn i₀ f` says that `f` is additive in coordinate `i₀`
(the maps with `k ∈ I_i` are `γ_i(x_{I_i}) = Γ_i(x_{I_i∖k}) · x_k`; with `Γ_i` abstract, additivity in `i₀` is all that
the argument uses, and linear functionals replace the vectors `Γ_i` and `R`, avoiding a choice of dot product).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- `f` is additive in coordinate `j`. -/
def AddIn (j : ι) (f : (∀ i, G i) → ZMod p) : Prop :=
  ∀ (x : ∀ i, G i) (u v : G j), f (Function.update x j (u + v)) = f (Function.update x j u) + f (Function.update x j v)

lemma isFormOn_addIn {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {j : ι} (hj : j ∈ I) :
    AddIn j f := fun x u v => hf.2 j hj x u v

/-- The indices `i` with `i₀ ∈ I_i` (the maps depending on the split-off coordinate). -/
def depSet (I : Fin r → Finset ι) (i₀ : ι) : Finset (Fin r) := univ.filter fun i => i₀ ∈ I i

/-- `γ_i` for `i ∈ R`, `0` otherwise. -/
def maskR (R : Finset (Fin r)) (γ : Fin r → (∀ i, G i) → ZMod p) (i : Fin r) (x : ∀ i, G i) : ZMod p :=
  if i ∈ R then γ i x else 0

lemma sum_maskR (R : Finset (Fin r)) (γ : Fin r → (∀ i, G i) → ZMod p) (c : Fin r → ZMod p) (x : ∀ i, G i) :
    ∑ i, c i * maskR R γ i x = ∑ i ∈ R, c i * γ i x := by
  unfold maskR
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp

lemma addIn_maskR {R : Finset (Fin r)} {γ : Fin r → (∀ i, G i) → ZMod p} {j : ι}
    (h : ∀ i ∈ R, AddIn j (γ i)) (i : Fin r) : AddIn j (maskR R γ i) := by
  intro x u v
  unfold maskR
  split_ifs with hi
  · exact h i hi x u v
  · simp

/-- Orthogonality along an additive function: `𝔼_t ep(ℓ t) = 1` if `ℓ ≡ 0`, else `0`. -/
lemma expect_ep_additive {V : Type*} [AddCommGroup V] [Fintype V] (ℓ : V → ZMod p)
    (hℓ : ∀ u v, ℓ (u + v) = ℓ u + ℓ v) : 𝔼 t, ep p (ℓ t) = if ∀ t, ℓ t = 0 then 1 else 0 := by
  have := expect_ep_addMonoidHom (p := p) (AddMonoidHom.mk' ℓ hℓ)
  rw [show (𝔼 t, ep p (ℓ t)) = 𝔼 t, ep p ((AddMonoidHom.mk' ℓ hℓ) t) from rfl, this]
  by_cases h : ∀ t, ℓ t = 0
  · simp [h, show AddMonoidHom.mk' ℓ hℓ = 0 from AddMonoidHom.ext h]
  · have : ¬ AddMonoidHom.mk' ℓ hℓ = 0 := fun e => h fun t => by simpa using congrArg (fun f => f t) e
    simp [h, this]

/-- **LukaRank.eq.explDensRel** (arXiv:1902.09830v2/main.tex L359, derivation L354-L359), pointwise form: for a fixed pair
`(x', y')`, the indicator that `ρ(x'[t]) = ∑_{i∈R} λ_i γ_i(x'[t]) + ∑_{i∈R} μ_i γ_i(y'[t])` for all `t` (the source's
`R(x') = ∑ λ_i Γ_i(x') + ∑ μ_i Γ_i(y')`) is `𝔼_t ep(ρ(x'[t]) - ∑ λ γ(x'[t]) - ∑ μ γ(y'[t]))`. -/
lemma expect_indicator (i₀ : ι) (ρ : (∀ i, G i) → ZMod p) (hρ : AddIn i₀ ρ) (R : Finset (Fin r))
    (γ : Fin r → (∀ i, G i) → ZMod p) (hγ : ∀ i ∈ R, AddIn i₀ (γ i)) (lam mu : Fin r → ZMod p)
    (x' y' : ∀ i, G i) :
    𝔼 t : G i₀, ep p (ρ (Function.update x' i₀ t) - ∑ i ∈ R, lam i * γ i (Function.update x' i₀ t) -
        ∑ i ∈ R, mu i * γ i (Function.update y' i₀ t)) =
      if ∀ t, ρ (Function.update x' i₀ t) =
          ∑ i ∈ R, lam i * γ i (Function.update x' i₀ t) + ∑ i ∈ R, mu i * γ i (Function.update y' i₀ t)
      then 1 else 0 := by
  rw [expect_ep_additive]
  · simp only [sub_sub, sub_eq_zero]
  · intro u v
    have h1 : ∀ i ∈ R, lam i * γ i (Function.update x' i₀ (u + v)) =
        lam i * γ i (Function.update x' i₀ u) + lam i * γ i (Function.update x' i₀ v) := fun i hi => by
      rw [hγ i hi, mul_add]
    have h2 : ∀ i ∈ R, mu i * γ i (Function.update y' i₀ (u + v)) =
        mu i * γ i (Function.update y' i₀ u) + mu i * γ i (Function.update y' i₀ v) := fun i hi => by
      rw [hγ i hi, mul_add]
    rw [hρ, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring

/-- **LukaRank.eq.explDensRel** (arXiv:1902.09830v2/main.tex L359): the density of the pairs
`(x', y') ∈ G_{J∖i₀}²` with `R(x') = ∑_{i∈R} λ_i Γ_i(x') + ∑_{i∈R} μ_i Γ_i(y')` (as functionals of `t`, i.e.
`∀ t, ρ(x'[t]) = ∑ λ γ(x'[t]) + ∑ μ γ(y'[t])`) equals `𝔼_{x',y'} 𝔼_t ep(ρ(x'[t]) - ∑ λ γ(x'[t]) - ∑ μ γ(y'[t]))`. -/
theorem explDensRel (J : Finset ι) (a : ∀ i, G i) (i₀ : ι) (ρ : (∀ i, G i) → ZMod p) (hρ : AddIn i₀ ρ)
    (R : Finset (Fin r)) (γ : Fin r → (∀ i, G i) → ZMod p) (hγ : ∀ i ∈ R, AddIn i₀ (γ i))
    (lam mu : Fin r → ZMod p) :
    ((((slab (J.erase i₀) a ×ˢ slab (J.erase i₀) a).filter fun z =>
        ∀ t, ρ (Function.update z.1 i₀ t) =
          ∑ i ∈ R, lam i * γ i (Function.update z.1 i₀ t) +
            ∑ i ∈ R, mu i * γ i (Function.update z.2 i₀ t)).card : ℕ) : ℂ) /
        (((slab (J.erase i₀) a).card : ℂ) ^ 2) =
      𝔼 z ∈ slab (J.erase i₀) a ×ˢ slab (J.erase i₀) a, 𝔼 t : G i₀,
        ep p (ρ (Function.update z.1 i₀ t) - ∑ i ∈ R, lam i * γ i (Function.update z.1 i₀ t) -
          ∑ i ∈ R, mu i * γ i (Function.update z.2 i₀ t)) := by
  simp only [expect_indicator i₀ ρ hρ R γ hγ lam mu]
  rw [Finset.expect_eq_sum_div_card, Finset.card_product, Finset.sum_boole]
  push_cast
  rw [sq]

/-- The pair-density bound: for fixed `λ, μ` the density of `E(λ,μ)` is at most `η`
(`explDensRel` followed by `biasHomog`, [LukaRank] L361-L364). Here `R = {i : i₀ ∈ I_i}` and the form
`ρ` has support `J`. -/
theorem card_Eset_le {J : Finset ι} (a : ∀ i, G i) {i₀ : ι} (hi₀ : i₀ ∈ J) (hJ2 : 2 ≤ J.card)
    {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p J ρ) {I : Fin r → Finset ι} (hI : ∀ i, I i ⊆ J)
    {γ : Fin r → (∀ i, G i) → ZMod p} (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hq : QuasiHyp J a ρ I γ)
    (lam mu : Fin r → ZMod p) :
    ((((slab (J.erase i₀) a ×ˢ slab (J.erase i₀) a).filter fun z =>
        ∀ t, ρ (Function.update z.1 i₀ t) =
          ∑ i ∈ depSet I i₀, lam i * γ i (Function.update z.1 i₀ t) +
            ∑ i ∈ depSet I i₀, mu i * γ i (Function.update z.2 i₀ t)).card : ℕ) : ℝ) ≤
      eta p J.card r * ((slab (J.erase i₀) a).card : ℝ) ^ 2 := by
  set R := depSet I i₀ with hR
  have hγR : ∀ i ∈ R, AddIn i₀ (γ i) := fun i hi => isFormOn_addIn (hγ i) (mem_filter.1 hi).2
  have hρadd : AddIn i₀ ρ := isFormOn_addIn hρ hi₀
  have key := explDensRel J a i₀ ρ hρadd R γ hγR lam mu
  set P := slab (J.erase i₀) a with hP
  have hNpos : (0 : ℝ) < P.card := by exact_mod_cast card_slab_pos _ a
  have hg : (Fintype.card (G i₀) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNc : (P.card : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  -- the auxiliary forms
  let lam' : Fin r → ZMod p := fun i => if i ∈ R then lam i else 0
  let β : (∀ i, G i) → (∀ i, G i) → ZMod p := fun y' x =>
    ρ x - ∑ i ∈ R, lam i * γ i x - ∑ i ∈ R, mu i * γ i (Function.update y' i₀ (x i₀))
  have hβ : ∀ y' ∈ P, ‖sbias p J a (β y')‖ ≤ eta p J.card r := by
    intro y' _
    let δ : (∀ i, G i) → ZMod p := fun x => -∑ i ∈ R, mu i * γ i (Function.update y' i₀ (x i₀))
    have hδ : IsFormOn p {i₀} δ := by
      refine ⟨fun x y h => ?_, fun i hi x u v => ?_⟩
      · simp only [δ, h i₀ (mem_singleton_self _)]
      · have : i = i₀ := mem_singleton.1 hi
        subst this
        simp only [δ, Function.update_self]
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hγR j hj, mul_add]
    have hsum : ∀ x, β y' x = ρ x + ∑ i, (-lam' i) * γ i x + δ x := by
      intro x
      simp only [β, δ, lam']
      have : ∑ i, (-(if i ∈ R then lam i else 0)) * γ i x = -∑ i ∈ R, lam i * γ i x := by
        simp only [neg_mul, ite_mul, zero_mul, Finset.sum_neg_distrib]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [this]; ring
    have h1 := sbias_top_bound (J := J) ⟨i₀, hi₀⟩ a ρ hρ I hI γ hγ (fun i => -lam' i)
      (K := {i₀}) (singleton_subset_iff.2 hi₀)
      (fun h => by
        have : J.card = 1 := by rw [← h]; simp
        omega) δ hδ
    have h2 : sbias p J a (β y') = sbias p J a (fun x => ρ x + ∑ i, (-lam' i) * γ i x + δ x) :=
      sbias_congr fun x _ => hsum x
    rw [h2]
    have hfun : (fun x => ρ x + ∑ i ∈ univ.filter (fun i => I i = J), (-lam' i) * γ i x) =
        fun x => ρ x - topSum J I γ lam x := by
      funext x
      unfold topSum
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiJ : I i = J := (mem_filter.1 hi).2
      have : i ∈ R := by rw [hR, depSet, mem_filter]; exact ⟨mem_univ _, hiJ ▸ hi₀⟩
      simp [lam', this]
    rw [hfun] at h1
    exact h1.trans (hq lam)
  -- the rows
  have hrow : ∀ y' ∈ P, 𝔼 x' ∈ P, 𝔼 t : G i₀, ep p (ρ (Function.update x' i₀ t) -
      ∑ i ∈ R, lam i * γ i (Function.update x' i₀ t) - ∑ i ∈ R, mu i * γ i (Function.update y' i₀ t)) =
      sbias p J a (β y') := by
    intro y' _
    rw [sbias_split a hi₀]
    simp only [β, Function.update_self]
    simp only [sbias_eq_sum_div, Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ← Finset.sum_div, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  have hcomb : (((P ×ˢ P).filter fun z =>
        ∀ t, ρ (Function.update z.1 i₀ t) =
          ∑ i ∈ R, lam i * γ i (Function.update z.1 i₀ t) +
            ∑ i ∈ R, mu i * γ i (Function.update z.2 i₀ t)).card : ℂ) / ((P.card : ℂ) ^ 2) =
      𝔼 y' ∈ P, sbias p J a (β y') := by
    rw [key, Finset.expect_product, Finset.expect_comm]
    exact Finset.expect_congr rfl fun y' hy' => hrow y' hy'
  -- norm bound
  have hnorm : ‖(((P ×ˢ P).filter fun z =>
        ∀ t, ρ (Function.update z.1 i₀ t) =
          ∑ i ∈ R, lam i * γ i (Function.update z.1 i₀ t) +
            ∑ i ∈ R, mu i * γ i (Function.update z.2 i₀ t)).card : ℂ) / ((P.card : ℂ) ^ 2)‖ ≤
      eta p J.card r := by
    rw [hcomb, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hNpos]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y' ∈ P, ‖sbias p J a (β y')‖ ≤ ∑ _y' ∈ P, eta p J.card r :=
          Finset.sum_le_sum fun y' hy' => hβ y' hy'
      _ = eta p J.card r * P.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)] at hnorm
  exact hnorm

end RestrictedAPInverse.Rank
