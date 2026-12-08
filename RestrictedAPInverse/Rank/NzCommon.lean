module

public import RestrictedAPInverse.Rank.NzPairs

/-!
# `nonzeroConn`: common neighbours of pairs ([LukaRank] L343-L366)

For `x', y'` in the slab of `J∖{i₀}`, `Zset x' y'` is the set of `z ∈ G_{i₀}` with `(x'[z]), (y'[z]) ∈ S_1`
(`S_1 = {x : γ_i(x) = 0 for i ∈ R, ρ(x) ≠ 0}`, `R = {i : i₀ ∈ I_i}`).

* `card_Zset_ge`: a nonempty `Zset` has at least `p^{-2(r+1)}|G_{i₀}|` elements (it contains a coset of codimension at most
  `2(r+1)`, L365-L366);
* `card_bad_pairs_le`: at most a `2 p^{2r} η` proportion of the pairs have empty `Zset` (the observation `nonzeroObs`,
  the count over `(λ, μ)` of `explDensRel`, and `biasHomog`, L346-L364).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- The common neighbours `z ∈ G_{i₀}` of `x'` and `y'`: `(x'[z]), (y'[z]) ∈ S_1`. -/
def Zset (i₀ : ι) (R : Finset (Fin r)) (ρ : (∀ i, G i) → ZMod p) (γ : Fin r → (∀ i, G i) → ZMod p)
    (x' y' : ∀ i, G i) : Finset (G i₀) :=
  univ.filter fun z => (∀ i ∈ R, γ i (Function.update x' i₀ z) = 0 ∧ γ i (Function.update y' i₀ z) = 0) ∧
    ρ (Function.update x' i₀ z) ≠ 0 ∧ ρ (Function.update y' i₀ z) ≠ 0

lemma addIn_affine {j : ι} {f : (∀ i, G i) → ZMod p} (hf : AddIn j f) (x : ∀ i, G i) (a b c : G j) :
    f (Function.update x j (a + b - c)) =
      f (Function.update x j a) + f (Function.update x j b) - f (Function.update x j c) := by
  have h1 := hf x (a + b - c) c
  rw [sub_add_cancel, hf x a b] at h1
  linear_combination (-1 : ZMod p) * h1

/-- A nonempty `Zset` has at least `p^{-2(r+1)}|G_{i₀}|` elements. -/
theorem card_Zset_ge (i₀ : ι) {ρ : (∀ i, G i) → ZMod p} (hρ : AddIn i₀ ρ) (R : Finset (Fin r))
    {γ : Fin r → (∀ i, G i) → ZMod p} (hγ : ∀ i ∈ R, AddIn i₀ (γ i)) (x' y' : ∀ i, G i)
    (hne : (Zset i₀ R ρ γ x' y').Nonempty) :
    Fintype.card (G i₀) ≤ p ^ (2 * r + 2) * (Zset i₀ R ρ γ x' y').card := by
  obtain ⟨z₀, hz₀⟩ := hne
  simp only [Zset, mem_filter, mem_univ, true_and] at hz₀
  let A : G i₀ → ((Fin r → ZMod p) × (Fin r → ZMod p)) × (ZMod p × ZMod p) := fun z =>
    ((fun i => maskR R γ i (Function.update x' i₀ z), fun i => maskR R γ i (Function.update y' i₀ z)),
      (ρ (Function.update x' i₀ z) - ρ (Function.update x' i₀ z₀),
        ρ (Function.update y' i₀ z) - ρ (Function.update y' i₀ z₀)))
  have hA : ∀ a b c, A (a + b - c) = A a + A b - A c := by
    intro a b c
    simp only [A, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      exact addIn_affine (addIn_maskR hγ i) x' a b c
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      exact addIn_affine (addIn_maskR hγ i) y' a b c
    · rw [addIn_affine hρ x' a b c]; ring
    · rw [addIn_affine hρ y' a b c]; ring
  have hA0 : A z₀ = 0 := by
    simp only [A, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · funext i
      by_cases hi : i ∈ R
      · simp [maskR, hi, (hz₀.1 i hi).1]
      · simp [maskR, hi]
    · funext i
      by_cases hi : i ∈ R
      · simp [maskR, hi, (hz₀.1 i hi).2]
      · simp [maskR, hi]
    · simp
    · simp
  have := affine_fibre_card A hA hA0
  refine this.trans ?_
  have hcard : Nat.card (((Fin r → ZMod p) × (Fin r → ZMod p)) × (ZMod p × ZMod p)) = p ^ (2 * r + 2) := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_prod, ZMod.card]
    ring
  rw [hcard]
  refine Nat.mul_le_mul_left _ (Finset.card_le_card fun z hz => ?_)
  simp only [mem_filter, mem_univ, true_and, A, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  simp only [Zset, mem_filter, mem_univ, true_and]
  refine ⟨fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [maskR, hi] using congrFun h1 i
  · simpa [maskR, hi] using congrFun h2 i
  · rw [sub_eq_zero.1 h3]; exact hz₀.2.1
  · rw [sub_eq_zero.1 h4]; exact hz₀.2.2

/-- The linear functional `t ↦ f(x[j := t])` for `f` additive in coordinate `j`. -/
def fnl (j : ι) (f : (∀ i, G i) → ZMod p) (hf : AddIn j f) (x : ∀ i, G i) : Module.Dual (ZMod p) (G j) :=
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (fun t => f (Function.update x j t)) (fun u v => hf x u v))

lemma fnl_apply (j : ι) (f : (∀ i, G i) → ZMod p) (hf : AddIn j f) (x : ∀ i, G i) (t : G j) :
    fnl j f hf x t = f (Function.update x j t) := rfl

/-- If `Zset x' y'` is empty, `R(x')` or `R(y')` is a combination of the functionals `Γ_i(x'), Γ_i(y')`
(the observation `nonzeroObs`, L346-L348). -/
lemma exists_comb_of_Zset_empty (i₀ : ι) {ρ : (∀ i, G i) → ZMod p} (hρ : AddIn i₀ ρ) (R : Finset (Fin r))
    {γ : Fin r → (∀ i, G i) → ZMod p} (hγ : ∀ i ∈ R, AddIn i₀ (γ i)) (x' y' : ∀ i, G i)
    (hE : Zset i₀ R ρ γ x' y' = ∅) :
    ∃ lam mu : Fin r → ZMod p,
      (∀ t, ρ (Function.update x' i₀ t) = ∑ i ∈ R, lam i * γ i (Function.update x' i₀ t) +
          ∑ i ∈ R, mu i * γ i (Function.update y' i₀ t)) ∨
      (∀ t, ρ (Function.update y' i₀ t) = ∑ i ∈ R, lam i * γ i (Function.update y' i₀ t) +
          ∑ i ∈ R, mu i * γ i (Function.update x' i₀ t)) := by
  haveI : Module.Finite (ZMod p) (G i₀) := Module.Finite.of_finite
  let u : Fin r × Bool → Module.Dual (ZMod p) (G i₀) := fun ib =>
    fnl i₀ (maskR R γ ib.1) (addIn_maskR hγ ib.1) (if ib.2 then y' else x')
  by_contra hcon
  push Not at hcon
  have key : ∀ (v : (∀ i, G i) → ZMod p) (hv : AddIn i₀ v) (z : ∀ i, G i),
      fnl i₀ v hv z ∈ Submodule.span (ZMod p) (Set.range u) →
      ∃ c : Fin r × Bool → ZMod p, ∀ t, v (Function.update z i₀ t) =
        ∑ i ∈ R, c (i, false) * γ i (Function.update x' i₀ t) +
          ∑ i ∈ R, c (i, true) * γ i (Function.update y' i₀ t) := by
    intro v hv z hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hmem
    refine ⟨c, fun t => ?_⟩
    have := congrArg (fun f => f t) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, fnl_apply] at this
    have e1 : ∑ i ∈ R, c (i, false) * γ i (Function.update x' i₀ t) =
        ∑ i, c (i, false) * maskR R γ i (Function.update x' i₀ t) :=
      (sum_maskR R γ (fun i => c (i, false)) _).symm
    have e2 : ∑ i ∈ R, c (i, true) * γ i (Function.update y' i₀ t) =
        ∑ i, c (i, true) * maskR R γ i (Function.update y' i₀ t) :=
      (sum_maskR R γ (fun i => c (i, true)) _).symm
    rw [e1, e2, ← this, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, Fintype.sum_bool, fnl_apply, if_true, Bool.false_eq_true, if_false]
    ring
  have h1 : fnl i₀ ρ hρ x' ∉ Submodule.span (ZMod p) (Set.range u) := by
    intro hmem
    obtain ⟨c, hc⟩ := key ρ hρ x' hmem
    obtain ⟨t, ht⟩ := (hcon (fun i => c (i, false)) (fun i => c (i, true))).1
    exact ht (hc t)
  have h2 : fnl i₀ ρ hρ y' ∉ Submodule.span (ZMod p) (Set.range u) := by
    intro hmem
    obtain ⟨c, hc⟩ := key ρ hρ y' hmem
    obtain ⟨t, ht⟩ := (hcon (fun i => c (i, true)) (fun i => c (i, false))).2
    exact ht (by rw [hc t, add_comm])
  obtain ⟨z, hz1, hz2, hz3⟩ := nonzeroObs_dual _ _ u h1 h2
  have : z ∈ Zset i₀ R ρ γ x' y' := by
    simp only [Zset, mem_filter, mem_univ, true_and]
    refine ⟨fun i hi => ⟨?_, ?_⟩, by simpa [fnl_apply] using hz1, by simpa [fnl_apply] using hz2⟩
    · have := hz3 (i, false)
      simpa [u, fnl_apply, maskR, hi] using this
    · have := hz3 (i, true)
      simpa [u, fnl_apply, maskR, hi] using this
  rw [hE] at this
  exact absurd this (Finset.notMem_empty z)

/-- **Common neighbours of pairs** ([LukaRank] L343-L366): at most a `2 p^{2r} η` proportion
of the pairs `(x', y') ∈ G_{J∖i₀}²` have no common neighbour `z`. Together with `card_Zset_ge` (a nonempty `Zset` has
`≥ p^{-2(r+1)}|G_{i₀}|` elements) this is the claim; `R = {i : i₀ ∈ I_i}`, `ρ` has support `J`. -/
theorem card_bad_pairs_le {J : Finset ι} (a : ∀ i, G i) {i₀ : ι} (hi₀ : i₀ ∈ J) (hJ2 : 2 ≤ J.card)
    {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p J ρ) {I : Fin r → Finset ι} (hI : ∀ i, I i ⊆ J)
    {γ : Fin r → (∀ i, G i) → ZMod p} (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hq : QuasiHyp J a ρ I γ) :
    ((((slab (J.erase i₀) a ×ˢ slab (J.erase i₀) a).filter fun z =>
        Zset i₀ (depSet I i₀) ρ γ z.1 z.2 = ∅).card : ℕ) : ℝ) ≤
      2 * (p : ℝ) ^ (2 * r) * eta p J.card r * ((slab (J.erase i₀) a).card : ℝ) ^ 2 := by
  set R := depSet I i₀ with hR
  have hγR : ∀ i ∈ R, AddIn i₀ (γ i) := fun i hi => isFormOn_addIn (hγ i) (mem_filter.1 hi).2
  have hρadd : AddIn i₀ ρ := isFormOn_addIn hρ hi₀
  set P := slab (J.erase i₀) a with hP
  let E : (Fin r → ZMod p) × (Fin r → ZMod p) → (∀ i, G i) × (∀ i, G i) → Prop := fun m z =>
    ∀ t, ρ (Function.update z.1 i₀ t) = ∑ i ∈ R, m.1 i * γ i (Function.update z.1 i₀ t) +
      ∑ i ∈ R, m.2 i * γ i (Function.update z.2 i₀ t)
  let E1 : (Fin r → ZMod p) × (Fin r → ZMod p) → Finset ((∀ i, G i) × (∀ i, G i)) := fun m =>
    (P ×ˢ P).filter fun z => E m z
  let E2 : (Fin r → ZMod p) × (Fin r → ZMod p) → Finset ((∀ i, G i) × (∀ i, G i)) := fun m =>
    (P ×ˢ P).filter fun z => E m z.swap
  have hsub : (P ×ˢ P).filter (fun z => Zset i₀ R ρ γ z.1 z.2 = ∅) ⊆
      Finset.univ.biUnion fun m => E1 m ∪ E2 m := by
    intro z hz
    simp only [mem_filter] at hz
    obtain ⟨lam, mu, h⟩ := exists_comb_of_Zset_empty i₀ hρadd R hγR z.1 z.2 hz.2
    simp only [mem_biUnion, mem_univ, true_and, mem_union, E1, E2, mem_filter]
    refine ⟨(lam, mu), ?_⟩
    rcases h with h | h
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr ⟨hz.1, h⟩
  have hE1 : ∀ m, ((E1 m).card : ℝ) ≤ eta p J.card r * (P.card : ℝ) ^ 2 :=
    fun m => card_Eset_le a hi₀ hJ2 hρ hI hγ hq m.1 m.2
  have hE2 : ∀ m, (E2 m).card = (E1 m).card := by
    intro m
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro z hz
      simp only [coe_filter, mem_product, Set.mem_setOf_eq, E2, E1] at hz ⊢
      exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2⟩
    · intro z hz
      simp only [coe_filter, mem_product, Set.mem_setOf_eq, E2, E1] at hz ⊢
      exact ⟨⟨hz.1.2, hz.1.1⟩, by simpa using hz.2⟩
    · intro z _; simp
    · intro z _; simp
  calc ((((P ×ˢ P).filter fun z => Zset i₀ R ρ γ z.1 z.2 = ∅).card : ℕ) : ℝ)
      ≤ ((Finset.univ.biUnion fun m => E1 m ∪ E2 m).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ((∑ m : (Fin r → ZMod p) × (Fin r → ZMod p), (E1 m ∪ E2 m).card : ℕ) : ℝ) :=
        Nat.cast_le.2 Finset.card_biUnion_le
    _ ≤ ∑ m : (Fin r → ZMod p) × (Fin r → ZMod p), 2 * (eta p J.card r * (P.card : ℝ) ^ 2) := by
        push_cast
        refine Finset.sum_le_sum fun m _ => ?_
        have := (Finset.card_union_le (E1 m) (E2 m))
        have h3 : (((E1 m ∪ E2 m).card : ℕ) : ℝ) ≤ (E1 m).card + (E2 m).card := by exact_mod_cast this
        rw [hE2 m] at h3
        have := hE1 m
        linarith
    _ = 2 * (p : ℝ) ^ (2 * r) * eta p J.card r * (P.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun]
        simp only [ZMod.card, Fintype.card_fin]
        push_cast
        ring

end RestrictedAPInverse.Rank
