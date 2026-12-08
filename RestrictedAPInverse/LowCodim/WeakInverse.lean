module

public import RestrictedAPInverse.LowCodim.BaseCase
public import RestrictedAPInverse.LowCodim.Step

/-!
# [LukaLowCodim] Theorem `weakinverse`

The induction on the arity and the theorem `weakinverse` (`arXiv:2512.14529v1/ml-vars.tex` L197, L246-L254).

* `Kseq n`: the constants of the induction, `K(1) = 1`, `K(k+1) = Kstep k K(k)` (`Kseq 0 = 1` for the trivial arity `0`).
* `weakInv_Kseq` (the induction): `WeakInv ι (Kseq n) n` for every finite index type `ι` and every `n`.
* `weakinverse` (the theorem): for each `n` there is a positive integer `K = K(n)`, independent of `p`, of `ι` and of the
  spaces, such that a multilinear variety `V = {β = 0}` (`β` a mixed-linear map) in `G_ι`, `|ι| = n`, with
  `|V| ≥ c|G_ι|`, contains a homogeneous multilinear variety `{γ = 0}` with at most `K(log_p c⁻¹ + 1)` forms.

**Deviation from the print (statement).** The statement as printed has
the density is `c = |V|/|G_{[k]}|`; here the hypothesis is the lower bound `c|G_ι| ≤ |V|` (equivalent: apply the
density version to `c := |V|/|G_ι|`, which is larger, so `log_p c⁻¹` is smaller), and "multilinear variety" is read in
the homogeneous sense for the conclusion (every defining form depends on a nonempty set of coordinates, so `0 ∈ V`),
while the hypothesis variety `{β = 0}` may be any zero set of a mixed-linear map (constants allowed; if `V ≠ ∅` the
constants vanish).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v

namespace RestrictedAPInverse.LowCodim

lemma Kstep_pos (k K : ℕ) : 0 < Kstep k K := by
  unfold Kstep Astep
  have : 0 < 2 ^ (k + 1) * ((k + 3) + (k + 1) * (2 ^ k * ((2 * k + 1) + 2 * k * K) + (k + 1) * K * 2)) := by
    positivity
  omega

/-- The constants of the induction on the arity: `K(1) = 1`, `K(k+1) = Kstep k K(k)`. -/
def Kseq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => Kstep (n + 1) (Kseq (n + 1))

lemma Kseq_pos : ∀ n, 0 < Kseq n
  | 0 => Nat.one_pos
  | 1 => Nat.one_pos
  | (_ + 2) => Kstep_pos _ _

section Induction

variable {ι : Type v} [DecidableEq ι] [Fintype ι]

open Classical in
/-- Arity `0`: a variety depending on no coordinate and nonempty is the whole space. -/
theorem weakinverse_zero : WeakInv.{u, v} ι 1 0 := by
  intro p hp G hG1 hG2 hG3 S hS x₀ Ψ hΨ c hc hV
  have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
  subst hS0
  have hOmpos : (0 : ℝ) < (Rank.slab (∅ : Finset ι) x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hc1 : c ≤ 1 := by
    by_contra h
    push Not at h
    have h2 : (((Rank.slab (∅ : Finset ι) x₀).filter (· ∈ zeroOf Ψ)).card : ℝ) ≤
        ((Rank.slab (∅ : Finset ι) x₀).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    nlinarith
  have hfpos : 0 < ((Rank.slab (∅ : Finset ι) x₀).filter (· ∈ zeroOf Ψ)).card := by
    have : (0 : ℝ) < (((Rank.slab (∅ : Finset ι) x₀).filter (· ∈ zeroOf Ψ)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hV
    exact_mod_cast this
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hfpos
  rw [Finset.mem_filter] at hv
  refine ⟨∅, ⟨Set.finite_empty, fun f hf => absurd hf (Set.notMem_empty f)⟩, ?_, ?_⟩
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : 0 ≤ Real.logb p c⁻¹ := Real.logb_nonneg hp1 (one_le_inv_iff₀.2 ⟨hc, hc1⟩)
    simp only [Set.ncard_empty, Nat.cast_zero, Nat.cast_one, one_mul]
    linarith
  · intro x _ f hf
    obtain ⟨I, hI, hfI⟩ := hΨ.2 f hf
    have hI0 : I = ∅ := Finset.subset_empty.1 hI
    subst hI0
    rw [hfI.1 x v (fun i hi => absurd hi (Finset.notMem_empty i))]
    exact hv.2 f hf

/-- **Induction on the arity** ([LukaLowCodim] L246-L248): the induction on the arity. -/
theorem weakInv_Kseq (n : ℕ) : WeakInv.{u, v} ι (Kseq n) n := by
  match n with
  | 0 => exact weakinverse_zero
  | 1 => exact weakinverse_base_case
  | (n + 2) => exact weakinverse_step (Nat.succ_le_succ (Nat.zero_le n)) (weakInv_Kseq (n + 1))

end Induction

section Theorem

variable {p : ℕ} [Fact p.Prime] {ι : Type v} [DecidableEq ι] {G : ι → Type u} [∀ i, AddCommGroup (G i)]

/-- A system on `S` is the zero set of a homogeneous mixed-linear map with `|Φ|` components, all supported in `S`. -/
lemma exists_mixed_of_isSys {S : Finset ι} {Φ : Set ((∀ i, G i) → ZMod p)} (hΦ : IsSys p S Φ) :
    ∃ γ : MixedLinearMap p G Φ.ncard, (∀ j, γ.supp j ⊆ S) ∧ γ.IsHomogeneous ∧ γ.zeroSet = zeroOf Φ := by
  classical
  obtain ⟨n, f, hf⟩ := hΦ.1.fin_embedding
  have hn : Φ.ncard = n := by
    rw [← hf, ← Set.image_univ, Set.ncard_image_of_injective _ f.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  subst hn
  have hmem : ∀ j, f j ∈ Φ := fun j => hf.subset (Set.mem_range_self j)
  refine ⟨⟨fun j => Classical.choose (hΦ.2 (f j) (hmem j)), f,
    fun j => (Classical.choose_spec (hΦ.2 (f j) (hmem j))).2.2⟩, ?_, ?_, ?_⟩
  · intro j
    exact (Classical.choose_spec (hΦ.2 (f j) (hmem j))).1
  · intro j
    exact (Classical.choose_spec (hΦ.2 (f j) (hmem j))).2.1
  · ext x
    simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, mem_zeroOf]
    constructor
    · intro h g hg
      obtain ⟨j, rfl⟩ := hf.ge hg
      exact h j
    · intro h j
      exact h _ (hmem j)

open Classical in
/-- **`LowCodim.weakinverse`** ([LukaLowCodim] Theorem `weakinverse`, L197). For each `n` there is a positive integer `K`
(depending on `n` only) such that for every finite index type `ι` with `n` elements, every prime `p` and finite
`F_p`-vector spaces `G_i` (`i ∈ ι`), every mixed-linear map `β : G_ι → F_p^r` with `|{β = 0}| ≥ c|G_ι|` (`c > 0`), the
variety `{β = 0}` contains the variety `{γ = 0}` of a homogeneous mixed-linear map `γ : G_ι → F_p^R` with
`R ≤ K(log_p c⁻¹ + 1)`. -/
theorem weakinverse (n : ℕ) : ∃ K : ℕ, 0 < K ∧
    ∀ (ι : Type v) [DecidableEq ι] [Fintype ι], Fintype.card ι = n →
    ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] {r : ℕ} (β : MixedLinearMap p G r) (c : ℝ), 0 < c →
      c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) →
      ∃ (R : ℕ) (γ : MixedLinearMap p G R), γ.IsHomogeneous ∧ (R : ℝ) ≤ K * (Real.logb p c⁻¹ + 1) ∧
        γ.zeroSet ⊆ β.zeroSet := by
  refine ⟨Kseq n, Kseq_pos n, ?_⟩
  intro ι _ _ hι p hp G _ _ _ r β c hc hV
  let Ψ : Set ((∀ i, G i) → ZMod p) := Set.range β.comp
  have hΨ : IsFormSet p Finset.univ Ψ :=
    ⟨Set.finite_range _, by rintro _ ⟨j, rfl⟩; exact ⟨β.supp j, Finset.subset_univ _, β.isFormOn j⟩⟩
  have hzero : zeroOf Ψ = β.zeroSet := by
    ext x
    simp only [mem_zeroOf, MixedLinearMap.zeroSet, Set.mem_ofPred_eq, Ψ]
    constructor
    · intro h j; exact h _ ⟨j, rfl⟩
    · rintro h _ ⟨j, rfl⟩; exact h j
  have hV' : c * (Rank.slab Finset.univ (fun i => (0 : G i))).card ≤
      ((Rank.slab Finset.univ (fun i => (0 : G i))).filter (· ∈ zeroOf Ψ)).card := by
    rw [Rank.slab_univ, hzero]
    simpa using hV
  obtain ⟨Φ, hΦ, hΦr, hΦsub⟩ := (weakInv_Kseq.{u, v} (ι := ι) n) p G Finset.univ
    (by rw [Finset.card_univ, hι]) (fun _ => 0) Ψ hΨ c hc hV'
  obtain ⟨γ, -, hγh, hγz⟩ := exists_mixed_of_isSys hΦ
  refine ⟨Φ.ncard, γ, hγh, hΦr, ?_⟩
  rw [hγz, ← hzero]
  exact hΦsub

end Theorem

end RestrictedAPInverse.LowCodim
