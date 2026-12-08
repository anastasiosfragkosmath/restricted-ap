module

public import RestrictedAPInverse.Rank.LinAlg
public import RestrictedAPInverse.Rank.Density

/-!
# Set-up for `nonzeroConn` ([LukaRank] L338-L384)

The proposition is proved by induction on the number of variables. To keep the index type fixed, the `k` variables
are a finset `J` of coordinates, and the sub-product `G_J` is the slab `slab J a`; the hypothesis `QuasiHyp`
(`𝔼 ep(ρ - ∑_{I_i = J} λ_i γ_i) ≤ η_k`) and the set `Sset` of the conclusion are stated on the slab.

* `eta p k r = 2^{-2k} p^{-(k+1)(3r+2)}`: the threshold of [LukaRank] L338-L341 (with `|F| = p`);
* `sbias_top_bound`: the use of `biasHomog` in the proof (L361-L364, L371-L375): a multiaffine form
  `ρ + ∑ c_i γ_i + δ` with `δ` a form on a proper subset of `J` has `|bias| ≤ 𝔼 ep(ρ + ∑_{I_i = J} c_i γ_i)`;
* `sbias_split`: averages over `G_J` as averages over `t ∈ G_{i₀}` of averages over `G_{J∖{i₀}}`;
* `expect_indicator`: the display `LukaRank.eq.explDensRel`, as a pointwise identity and in summed form.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- The threshold `η = 2^{-2k} |F|^{-(k+1)(3r+2)}` of [LukaRank] L338-L341 (`|F| = p`). -/
def eta (p k r : ℕ) : ℝ := ((2 : ℝ) ^ (2 * k))⁻¹ * ((p : ℝ) ^ ((k + 1) * (3 * r + 2)))⁻¹

lemma eta_pos (hp : 0 < p) (k r : ℕ) : 0 < eta p k r := by
  unfold eta
  have : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

/-- `∑_{i : I_i = J} λ_i γ_i(x)`. -/
def topSum (J : Finset ι) (I : Fin r → Finset ι) (γ : Fin r → (∀ i, G i) → ZMod p) (lam : Fin r → ZMod p)
    (x : ∀ i, G i) : ZMod p :=
  ∑ i ∈ univ.filter (fun i => I i = J), lam i * γ i x

/-- The hypothesis of `nonzeroConn` on `G_J` (slab `slab J a`): `𝔼 ep(ρ - ∑_{i ∈ F_0} λ_i γ_i) ≤ η_{|J|}` for
every `λ`, with `F_0 = {i : I_i = J}`. -/
def QuasiHyp (J : Finset ι) (a : ∀ i, G i) (ρ : (∀ i, G i) → ZMod p) (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p) : Prop :=
  ∀ lam : Fin r → ZMod p, (sbias p J a (fun x => ρ x - topSum J I γ lam x)).re ≤ eta p J.card r

/-- The set of the conclusion of `nonzeroConn`, on the slab `G_J`. -/
def Sset (J : Finset ι) (a : ∀ i, G i) (ρ : (∀ i, G i) → ZMod p) (γ : Fin r → (∀ i, G i) → ZMod p) :
    Set (∀ i, G i) :=
  {x | x ∈ slab J a ∧ (∀ i, γ i x = 0) ∧ ρ x ≠ 0}

/-- The use of `biasHomog` in `nonzeroConn`. -/
theorem sbias_top_bound {J : Finset ι} (hJ : J.Nonempty) (a : ∀ i, G i) (ρ : (∀ i, G i) → ZMod p)
    (hρ : IsFormOn p J ρ) (I : Fin r → Finset ι) (hI : ∀ i, I i ⊆ J) (γ : Fin r → (∀ i, G i) → ZMod p)
    (hγ : ∀ i, IsFormOn p (I i) (γ i)) (c : Fin r → ZMod p) {K : Finset ι} (hK : K ⊆ J) (hKJ : K ≠ J)
    (δ : (∀ i, G i) → ZMod p) (hδ : IsFormOn p K δ) :
    ‖sbias p J a (fun x => ρ x + ∑ i, c i * γ i x + δ x)‖ ≤
      (sbias p J a (fun x => ρ x + ∑ i ∈ univ.filter (fun i => I i = J), c i * γ i x)).re := by
  let αI : Finset ι → (∀ i, G i) → ZMod p := fun S x =>
    (if S = J then ρ x else 0) + ∑ i ∈ univ.filter (fun i => I i = S), c i * γ i x + (if S = K then δ x else 0)
  have hform : ∀ S ∈ J.powerset, IsFormOn p S (αI S) := by
    intro S _
    have h1 : IsFormOn p S (fun x => if S = J then ρ x else 0) := by
      by_cases h : S = J
      · subst h; simpa using hρ
      · simpa [h] using isFormOn_zero S
    have h2 : IsFormOn p S (fun x => ∑ i ∈ univ.filter (fun i => I i = S), c i * γ i x) := by
      refine isFormOn_sum _ _ fun i hi => ?_
      have : I i = S := (mem_filter.1 hi).2
      rw [← this]
      exact isFormOn_const_mul (hγ i) _
    have h3 : IsFormOn p S (fun x => if S = K then δ x else 0) := by
      by_cases h : S = K
      · subst h; simpa using hδ
      · simpa [h] using isFormOn_zero S
    exact isFormOn_add (isFormOn_add h1 h2) h3
  have := (sbias_le_top J a αI hJ hform).1
  have hsum : (fun x => ∑ S ∈ J.powerset, αI S x) = fun x => ρ x + ∑ i, c i * γ i x + δ x := by
    funext x
    simp only [αI]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp [Finset.mem_powerset]
      · rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := J.powerset) (g := I)
          (fun i _ => Finset.mem_powerset.2 (hI i))]
    · simp [Finset.mem_powerset, hK]
  have hJtop : αI J = fun x => ρ x + ∑ i ∈ univ.filter (fun i => I i = J), c i * γ i x := by
    funext x
    simp [αI, hKJ.symm]
  rw [hsum, hJtop] at this
  exact this

/-- Splitting off a coordinate `j ∈ J`: `𝔼_{G_J} = 𝔼_{t ∈ G_j} 𝔼_{G_{J∖j}}`. -/
lemma sbias_split {J : Finset ι} (a : ∀ i, G i) {j : ι} (hj : j ∈ J) (f : (∀ i, G i) → ZMod p) :
    sbias p J a f = ((Fintype.card (G j) : ℂ))⁻¹ *
      ∑ t : G j, sbias p (J.erase j) a (fun x => f (Function.update x j t)) := by
  have hN : ((slab (J.erase j) a).card : ℂ) ≠ 0 := by exact_mod_cast (card_slab_pos _ a).ne'
  have hg : (Fintype.card (G j) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sbias_eq_sum_div, sum_slab_split a hj, show ((slab J a).card : ℂ) =
    ((slab (J.erase j) a).card : ℂ) * (Fintype.card (G j) : ℂ) by exact_mod_cast card_slab_split a hj,
    Finset.sum_comm]
  simp only [sbias_eq_sum_div, ← Finset.sum_div]
  field_simp

/-- `sbias` only depends on the values of `f` on the slab. -/
lemma sbias_congr {J : Finset ι} {a : ∀ i, G i} {f g : (∀ i, G i) → ZMod p}
    (h : ∀ x ∈ slab J a, f x = g x) : sbias p J a f = sbias p J a g := by
  unfold sbias
  exact Finset.expect_congr rfl fun x hx => by rw [h x hx]

end RestrictedAPInverse.Rank
