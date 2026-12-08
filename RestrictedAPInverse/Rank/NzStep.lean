module

public import RestrictedAPInverse.Rank.NzSliceConn

/-!
# `nonzeroConn`: the large piece and the extension ([LukaRank] L380-L384)

Notation of the proof: `P = slab (J∖i₀) a` is `G_{[k-1]}`, `N = |P|`, `g = |G_{i₀}|`, `R = {i : i₀ ∈ I_i}`,
`η = eta p k r`, `δ = 2 p^r √η = delta p k r`, `x'[z] = update x' i₀ z`.

* `exists_goodX` : the set `X ⊆ P` of `x'` with at most `δN` partners `y'` without common neighbour has
  `|P ∖ X| ≤ (δ/2) N` (a Markov bound from `card_bad_pairs_le`; the printed `2|F|^r√η` is `δ`);
* `card_Szero_ge` : `S_0 = {x' : γ_i(x') = 0, i ∉ R}` has `≥ p^{-(k-1)r} N` points of `P` (`basicDensityL`, L382);
* `exists_near` : each `x ∈ S` is joined inside `S` by at most `k` moves to a point of `S` whose `P`-part lies in `X`
  (`basicDensityL` for the variety `{γ = 0, ρ = ρ(x)} ⊆ S` of codimension `r + 1`, L384).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- `δ = 2 p^r √η` ([LukaRank] L382: `2|F|^r √η`). -/
def delta (p k r : ℕ) : ℝ := 2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)

lemma delta_pos (hp : 0 < p) (k r : ℕ) : 0 < delta p k r := by
  unfold delta
  have : (0 : ℝ) < p := by exact_mod_cast hp
  have := eta_pos hp k r
  positivity

lemma mem_slab_update {J : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ J) {a u : ∀ i, G i} (hu : u ∈ slab (J.erase i₀) a)
    (t : G i₀) : Function.update u i₀ t ∈ slab J a := by
  rw [mem_slab] at hu ⊢
  intro j hj
  have hji : j ≠ i₀ := fun h => hj (h ▸ hi₀)
  rw [Function.update_of_ne hji]
  exact hu j (fun h => hj (Finset.mem_of_mem_erase h))

lemma coord_eq_of_mem_slab_erase {J : Finset ι} {i₀ : ι} {a u : ∀ i, G i} (hu : u ∈ slab (J.erase i₀) a) :
    u i₀ = a i₀ := mem_slab.1 hu i₀ (by simp)

/-- The points of `slab J a` whose `P`-part lies in `Q ⊆ P`: `|Q| g` of them. -/
lemma card_slab_update_mem {J : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ J) (a : ∀ i, G i)
    {Q : Finset (∀ i, G i)} (hQ : Q ⊆ slab (J.erase i₀) a) :
    ((slab J a).filter fun y => Function.update y i₀ (a i₀) ∈ Q).card = Q.card * Fintype.card (G i₀) := by
  rw [Finset.card_filter, sum_slab_split a hi₀]
  have : ∀ x' ∈ slab (J.erase i₀) a, (∑ t : G i₀, if Function.update (Function.update x' i₀ t) i₀ (a i₀) ∈ Q
      then 1 else 0) = (if x' ∈ Q then Fintype.card (G i₀) else 0) := by
    intro x' hx'
    have hx : Function.update x' i₀ (a i₀) = x' := by
      rw [← coord_eq_of_mem_slab_erase hx']; simp
    simp only [Function.update_idem, hx]
    by_cases h : x' ∈ Q <;> simp [h]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [show (slab (J.erase i₀) a).filter (fun x' => x' ∈ Q) = Q by
    ext x'; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hQ h, h⟩⟩]

section Step

variable {J : Finset ι} {a : ∀ i, G i} {i₀ : ι} {ρ : (∀ i, G i) → ZMod p} {I : Fin r → Finset ι}
  {γ : Fin r → (∀ i, G i) → ZMod p}

theorem exists_goodX (hi₀ : i₀ ∈ J) (hJ2 : 2 ≤ J.card) (hρ : IsFormOn p J ρ) (hI : ∀ i, I i ⊆ J)
    (hγ : ∀ i, IsFormOn p (I i) (γ i)) (hq : QuasiHyp J a ρ I γ) :
    ∃ X : Finset (∀ i, G i), X ⊆ slab (J.erase i₀) a ∧
      ((((slab (J.erase i₀) a) \ X).card : ℕ) : ℝ) ≤ delta p J.card r / 2 * (slab (J.erase i₀) a).card ∧
      ∀ x' ∈ X, (((slab (J.erase i₀) a).filter fun u => Zset i₀ (depSet I i₀) ρ γ x' u = ∅).card : ℝ) ≤
        delta p J.card r * (slab (J.erase i₀) a).card := by
  set P := slab (J.erase i₀) a with hP
  set R := depSet I i₀ with hR
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hδ := delta_pos hp J.card r
  set δ := delta p J.card r with hδdef
  have hNpos : (0 : ℝ) < P.card := by exact_mod_cast card_slab_pos _ a
  have hBad := card_bad_pairs_le a hi₀ hJ2 hρ hI hγ hq
  rw [← hP, ← hR] at hBad
  let cnt : (∀ i, G i) → ℕ := fun x' => (P.filter fun u => Zset i₀ R ρ γ x' u = ∅).card
  have hsum : ((P ×ˢ P).filter fun z => Zset i₀ R ρ γ z.1 z.2 = ∅).card = ∑ x' ∈ P, cnt x' := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [cnt, Finset.card_filter]
  refine ⟨P.filter fun x' => (cnt x' : ℝ) ≤ δ * P.card, filter_subset _ _, ?_, ?_⟩
  · -- Markov
    have hsub : P \ (P.filter fun x' => (cnt x' : ℝ) ≤ δ * P.card) =
        P.filter fun x' => δ * P.card < cnt x' := by
      ext x'; simp only [mem_sdiff, mem_filter, not_and, not_le]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
    rw [hsub]
    set B := P.filter fun x' => δ * P.card < cnt x' with hB
    have h1 : B.card • (δ * P.card) ≤ ∑ x' ∈ B, (cnt x' : ℝ) :=
      Finset.card_nsmul_le_sum _ _ _ fun x' hx' => (mem_filter.1 hx').2.le
    have h2 : ∑ x' ∈ B, (cnt x' : ℝ) ≤ ∑ x' ∈ P, (cnt x' : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : ∑ x' ∈ P, (cnt x' : ℝ) = (((P ×ˢ P).filter fun z => Zset i₀ R ρ γ z.1 z.2 = ∅).card : ℝ) := by
      rw [hsum]; push_cast; rfl
    have h4 : 2 * (p : ℝ) ^ (2 * r) * eta p J.card r = δ ^ 2 / 2 := by
      have := delta_sq (p := p) J.card r
      rw [hδdef, delta]; linarith
    rw [nsmul_eq_mul] at h1
    have h5 : (B.card : ℝ) * (δ * P.card) ≤ δ ^ 2 / 2 * (P.card : ℝ) ^ 2 := by
      calc (B.card : ℝ) * (δ * P.card) ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := h3
        _ ≤ 2 * (p : ℝ) ^ (2 * r) * eta p J.card r * (P.card : ℝ) ^ 2 := hBad
        _ = _ := by rw [h4]
    have hδN : 0 < δ * P.card := mul_pos hδ hNpos
    have : (B.card : ℝ) ≤ δ / 2 * P.card := by
      refine le_of_mul_le_mul_right ?_ hδN
      nlinarith [h5]
    exact_mod_cast this
  · intro x' hx'
    exact (mem_filter.1 hx').2

end Step

end RestrictedAPInverse.Rank
