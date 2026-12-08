module

public import RestrictedAPInverse.LowCodim.WeakInverse
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Multilinear.Character

/-!
# [Mil26] `densetolowcodim`
Source passages `densetolowcodim` (specialization) and `densetolowcodim` itself (`arXiv:2609.33733v2/multihom2.tex` L525-L529),
both forms, from `LowCodim.weakinverse` (`WeakInv`).

* `exists_mixed_zeroSet_of_multilinearMap` (specialization, map form): the zero set `Z(Φ)` of a multilinear map
  `Φ : G_ι → H` is a multilinear variety (the coordinate forms of `Φ` in a basis of `H`).
* `bias_eq_density_of_fibre` (specialization, bias form, [LukaLowCodim] L200): for a multilinear form `φ` and a coordinate
  `i₀`, the set `Z = {y : φ(y, ·) ≡ 0}` (the zero set of the forms `y ↦ φ(y[i₀ := t])`, `t ∈ G_{i₀}`, a multilinear variety
  in the other coordinates) has density `bias φ` in `G_{ι∖{i₀}}`.
* `densetolowcodim_map`: zero-set form. `Φ : G_{[k-1]} → H` multilinear, `|Z(Φ)| ≥ c|G_{[k-1]}|` gives a (homogeneous)
  multilinear variety in `Z(Φ)` with at most `C log(2c⁻¹)` forms.
* `densetolowcodim_bias`: bias form. `φ : G_{[k]} → F_p` multilinear with `‖bias φ‖ ≥ c` gives a (homogeneous)
  multilinear variety `V` in the coordinates `ι ∖ {i₀}` with at most `C log(2c⁻¹)` forms and `V × G_{i₀} ⊆ {φ = 0}`.
* `densetolowcodim`: both, with the same constant `C`.

**Constants.** The source (L525-L529) says that `O(1)` depends only on `p` and `k`. Here `C` depends on `k` only
(`C = 2K/log 2` with `K = K(k)` the constant of `LowCodim.weakinverse`): `log_p c⁻¹ ≤ log(2c⁻¹)/log 2` because `p ≥ 2`.
`C` is chosen before `p`, `ι` and the spaces.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset RestrictedAPInverse.LowCodim

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v w

namespace RestrictedAPInverse.Mil26E

section Specialize

variable {p : ℕ} [Fact p.Prime] {ι : Type v} [DecidableEq ι] [Fintype ι] {G : ι → Type u}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **`densetolowcodim`, specialization, map form**: the zero set of a multilinear map `Φ : G_ι → H` into a finite
`F_p`-vector space `H` is the zero set of a mixed-linear map (the coordinate forms of `Φ` in a basis of `H`), all of
whose forms are defined on all of `ι`. -/
theorem exists_mixed_zeroSet_of_multilinearMap {H : Type w} [AddCommGroup H] [Module (ZMod p) H] [Finite H]
    (Φ : (∀ i, G i) → H) (hΦ : IsMultilinearOn Set.univ Φ) :
    ∃ (r : ℕ) (β : MixedLinearMap p G r), β.zeroSet = {x | Φ x = 0} := by
  haveI : Module.Finite (ZMod p) H := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) H
  refine ⟨Module.finrank (ZMod p) H, ⟨fun _ => Finset.univ, fun j x => b.equivFun (Φ x) j, fun j => ?_⟩, ?_⟩
  · refine ⟨fun x y h => ?_, fun i _ x a c => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    · have := hΦ i x a c trivial trivial trivial
      show b.equivFun (Φ (Function.update x i (a + c))) j =
        b.equivFun (Φ (Function.update x i a)) j + b.equivFun (Φ (Function.update x i c)) j
      rw [← this, map_add, Pi.add_apply]
  · ext x
    simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq]
    constructor
    · intro h
      have : b.equivFun (Φ x) = 0 := funext h
      exact (LinearEquiv.map_eq_zero_iff _).1 this
    · intro h j
      show b.equivFun (Φ x) j = 0
      rw [h]; simp

open Classical in
/-- **`densetolowcodim`, specialization, bias form** ([LukaLowCodim] L200): the density, in `G_{ι∖{i₀}}`
(`slab (univ.erase i₀) x₀`), of the variety `Z = {y : ∀ t, φ(y[i₀ := t]) = 0}` equals the bias of `φ`. -/
theorem bias_eq_density_of_fibre (i₀ : ι) (φ : (∀ i, G i) → ZMod p) (hφ : IsFormOn p Finset.univ φ)
    (x₀ : ∀ i, G i) :
    bias p φ = (((Rank.slab (Finset.univ.erase i₀) x₀).filter fun y => ∀ t : G i₀, φ (Function.update y i₀ t) = 0).card : ℂ) /
      (Rank.slab (Finset.univ.erase i₀) x₀).card := by
  have hcard : Fintype.card (∀ i, G i) = (Rank.slab (Finset.univ.erase i₀) x₀).card * Fintype.card (G i₀) := by
    have := Rank.card_slab_split (J := (Finset.univ : Finset ι)) x₀ (j := i₀) (Finset.mem_univ _)
    rw [Rank.slab_univ, Finset.card_univ] at this
    exact this
  have hsum : ∑ x : ∀ i, G i, ep p (φ x) = (Fintype.card (G i₀) : ℂ) *
      (((Rank.slab (Finset.univ.erase i₀) x₀).filter fun y => ∀ t : G i₀, φ (Function.update y i₀ t) = 0).card : ℂ) := by
    have h1 := Rank.sum_slab_split (M := ℂ) (J := (Finset.univ : Finset ι)) x₀ (j := i₀) (Finset.mem_univ _)
      (fun x => ep p (φ x))
    rw [Rank.slab_univ] at h1
    rw [show (∑ x : ∀ i, G i, ep p (φ x)) = ∑ x ∈ (Finset.univ : Finset (∀ i, G i)), ep p (φ x) from rfl, h1]
    have h2 : ∀ y : ∀ i, G i, ∑ t : G i₀, ep p (φ (Function.update y i₀ t)) =
        if ∀ t : G i₀, φ (Function.update y i₀ t) = 0 then (Fintype.card (G i₀) : ℂ) else 0 := by
      intro y
      have := Rank.sum_ep_update (p := p) i₀ (fun _ => 0) φ (fun _ _ => rfl) (fun x a b => hφ.2 i₀ (Finset.mem_univ _) x a b) y
      simpa [ep_zero] using this
    simp only [h2]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold bias
  rw [Fintype.expect_eq_sum_div_card, hsum, hcard]
  have hpos : (Fintype.card (G i₀) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpos' : ((Rank.slab (Finset.univ.erase i₀) x₀).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 (Rank.slab_nonempty _ _)).ne'
  push_cast
  field_simp

end Specialize

/-- The constant conversion `K(log_p c⁻¹ + 1) ≤ (2K/log 2) log(2c⁻¹)` (`p ≥ 2`, `0 < c ≤ 1`). -/
lemma logb_bound {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {K : ℝ} (hK : 0 ≤ K) :
    K * (Real.logb p c⁻¹ + 1) ≤ 2 * K / Real.log 2 * Real.log (2 * c⁻¹) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpl : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hcinv : 1 ≤ c⁻¹ := one_le_inv_iff₀.2 ⟨hc, hc1⟩
  have hlog2c : Real.log (2 * c⁻¹) = Real.log 2 + Real.log c⁻¹ := Real.log_mul (by norm_num) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.log c⁻¹ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log 2 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact Real.log_nonneg hcinv
  rw [← hl] at hl2 hpl
  have h1 : Real.logb p c⁻¹ ≤ m / l := by
    rw [Real.logb, ← hm]
    exact div_le_div_of_nonneg_left hm0 hl2 hpl
  have hu : 0 ≤ m / l := div_nonneg hm0 hl2.le
  rw [hlog2c, ← hm, ← hl]
  have e : 2 * K / l * (l + m) = 2 * K * (1 + m / l) := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hK]

section Main

open Classical in
/-- **`Mil26.densetolowcodim`, zero-set form** ([Mil26] L528-L529, L527): let `Φ : G_{[k-1]} → H` be a multilinear map with
`|Z(Φ)| ≥ c|G_{[k-1]}|` (`c > 0`; here `ι` has `k - 1 = n` elements). Then there is a homogeneous multilinear variety
`{γ = 0} ⊆ Z(Φ)` with `R ≤ C log(2c⁻¹)` forms; `C` depends on `n` only. -/
theorem densetolowcodim_map (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type v) [DecidableEq ι] [Fintype ι], Fintype.card ι = n →
    ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type w) [AddCommGroup H] [Module (ZMod p) H] [Finite H]
      (Φ : (∀ i, G i) → H), IsMultilinearOn Set.univ Φ → ∀ c : ℝ, 0 < c →
      c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun x => Φ x = 0).card : ℝ) →
      ∃ (R : ℕ) (γ : MixedLinearMap p G R), γ.IsHomogeneous ∧ (R : ℝ) ≤ C * Real.log (2 * c⁻¹) ∧
        γ.zeroSet ⊆ {x | Φ x = 0} := by
  obtain ⟨K, hKpos, hK⟩ := LowCodim.weakinverse.{u, v} n
  refine ⟨2 * K / Real.log 2, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity, ?_⟩
  intro ι _ _ hι p hp G _ _ _ H _ _ _ Φ hΦ c hc hZ
  obtain ⟨r, β, hβ⟩ := exists_mixed_zeroSet_of_multilinearMap (p := p) Φ hΦ
  have hc1 : c ≤ 1 := by
    by_contra h
    push Not at h
    have h2 : ((Finset.univ.filter fun x => Φ x = 0).card : ℝ) ≤ Fintype.card (∀ i, G i) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
    have : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hV : c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) := by
    rw [hβ]; exact hZ
  obtain ⟨R, γ, hγh, hγr, hγsub⟩ := hK ι hι p G β c hc hV
  refine ⟨R, γ, hγh, hγr.trans ?_, hβ ▸ hγsub⟩
  exact logb_bound (Fact.out : p.Prime).two_le hc hc1 (Nat.cast_nonneg _)

open Classical in
/-- **`Mil26.densetolowcodim`, bias form** ([Mil26] L525-L526): let `φ : G_{[k]} → F_p` be a multilinear form (`ι` has
`k = n + 1` elements, `i₀` the last coordinate) with `‖bias φ‖ ≥ c > 0`. Then there is a homogeneous multilinear variety
`V = {γ = 0}` in the other coordinates (`γ.supp j ⊆ ι ∖ {i₀}`) with `R ≤ C log(2c⁻¹)` forms and `V × G_{i₀} ⊆ {φ = 0}`. -/
theorem densetolowcodim_bias (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type v) [DecidableEq ι] [Fintype ι], Fintype.card ι = n + 1 → ∀ (i₀ : ι)
    (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (φ : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ φ → ∀ c : ℝ, 0 < c →
      c ≤ ‖bias p φ‖ →
      ∃ (R : ℕ) (γ : MixedLinearMap p G R), (∀ j, γ.supp j ⊆ Finset.univ.erase i₀) ∧ γ.IsHomogeneous ∧
        (R : ℝ) ≤ C * Real.log (2 * c⁻¹) ∧ ∀ x ∈ γ.zeroSet, φ x = 0 := by
  obtain ⟨K, hKpos⟩ : ∃ K : ℕ, K = Kseq n := ⟨_, rfl⟩
  have hKr : (0 : ℝ) < K := by rw [hKpos]; exact_mod_cast Kseq_pos n
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (K : ℝ) / Real.log 2, by positivity, ?_⟩
  intro ι _ _ hι i₀ p hp G _ _ _ φ hφ c hc hbias
  let x₀ : ∀ i, G i := fun _ => 0
  let S : Finset ι := Finset.univ.erase i₀
  have hS : S.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hι]; rfl
  let Ψ : Set ((∀ i, G i) → ZMod p) := Set.range fun t : G i₀ => fun y => φ (Function.update y i₀ t)
  have hΨ : IsFormSet p S Ψ := by
    refine ⟨Set.finite_range _, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨S, le_rfl, Rank.isFormOn_slice hφ i₀ t⟩
  have hzero : ∀ y, y ∈ zeroOf Ψ ↔ ∀ t : G i₀, φ (Function.update y i₀ t) = 0 := by
    intro y
    simp only [mem_zeroOf, Ψ, Set.forall_mem_range]
  have hdens := bias_eq_density_of_fibre i₀ φ hφ x₀
  have hΩpos : (0 : ℝ) < (Rank.slab S x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hbias' : bias p φ = (((((Rank.slab S x₀).filter fun y => y ∈ zeroOf Ψ).card : ℕ) : ℝ) /
      (Rank.slab S x₀).card : ℝ) := by
    rw [hdens]
    have : ((Rank.slab S x₀).filter fun y => ∀ t : G i₀, φ (Function.update y i₀ t) = 0) =
        (Rank.slab S x₀).filter fun y => y ∈ zeroOf Ψ := by
      ext y; simp [hzero]
    rw [this]
    push_cast
    rfl
  have hV : c * (Rank.slab S x₀).card ≤ ((Rank.slab S x₀).filter fun y => y ∈ zeroOf Ψ).card := by
    have h1 : ‖bias p φ‖ = (((Rank.slab S x₀).filter fun y => y ∈ zeroOf Ψ).card : ℝ) / (Rank.slab S x₀).card := by
      rw [hbias']
      rw [Complex.norm_real]
      exact Real.norm_of_nonneg (by positivity)
    rw [h1, le_div_iff₀ hΩpos] at hbias
    exact hbias
  obtain ⟨Φ, hΦ, hΦr, hΦsub⟩ := (weakInv_Kseq.{u, v} (ι := ι) n) p G S hS x₀ Ψ hΨ c hc hV
  obtain ⟨γ, hγs, hγh, hγz⟩ := exists_mixed_of_isSys hΦ
  have hc1 : c ≤ 1 := by
    have h2 : ((Rank.slab S x₀).filter fun y => y ∈ zeroOf Ψ).card ≤ (Rank.slab S x₀).card :=
      Finset.card_filter_le _ _
    have h3 : (((Rank.slab S x₀).filter fun y => y ∈ zeroOf Ψ).card : ℝ) ≤ (Rank.slab S x₀).card := by
      exact_mod_cast h2
    by_contra h
    push Not at h
    nlinarith
  refine ⟨Φ.ncard, γ, hγs, hγh, ?_, ?_⟩
  · refine hΦr.trans ?_
    rw [hKpos]
    exact logb_bound (Fact.out : p.Prime).two_le hc hc1 (Nat.cast_nonneg _)
  · intro x hx
    rw [hγz] at hx
    have := (hzero x).1 (hΦsub hx) (x i₀)
    simpa using this

open Classical in
/-- **`Mil26.densetolowcodim`** ([Mil26] L525-L529), both forms with a common constant `C = C(k)`, where the variety lives
in `ι` with `|ι| = n = k - 1` elements (the bias form is for `|ι| = n + 1 = k`). -/
theorem densetolowcodim (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    (∀ (ι : Type v) [DecidableEq ι] [Fintype ι], Fintype.card ι = n + 1 → ∀ (i₀ : ι)
      (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (φ : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ φ → ∀ c : ℝ, 0 < c →
        c ≤ ‖bias p φ‖ →
        ∃ (R : ℕ) (γ : MixedLinearMap p G R), (∀ j, γ.supp j ⊆ Finset.univ.erase i₀) ∧ γ.IsHomogeneous ∧
          (R : ℝ) ≤ C * Real.log (2 * c⁻¹) ∧ ∀ x ∈ γ.zeroSet, φ x = 0) ∧
    (∀ (ι : Type v) [DecidableEq ι] [Fintype ι], Fintype.card ι = n →
      ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type w) [AddCommGroup H] [Module (ZMod p) H] [Finite H]
        (Φ : (∀ i, G i) → H), IsMultilinearOn Set.univ Φ → ∀ c : ℝ, 0 < c →
        c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun x => Φ x = 0).card : ℝ) →
        ∃ (R : ℕ) (γ : MixedLinearMap p G R), γ.IsHomogeneous ∧ (R : ℝ) ≤ C * Real.log (2 * c⁻¹) ∧
          γ.zeroSet ⊆ {x | Φ x = 0}) := by
  obtain ⟨C₁, h₁, hb⟩ := densetolowcodim_bias.{u, v} n
  obtain ⟨C₂, h₂, hm⟩ := densetolowcodim_map.{u, v, w} n
  refine ⟨max C₁ C₂, lt_max_of_lt_left h₁, ?_, ?_⟩
  · intro ι _ _ hι i₀ p hp G _ _ _ φ hφ c hc hbias
    obtain ⟨R, γ, h1, h2, h3, h4⟩ := hb ι hι i₀ p G φ hφ c hc hbias
    refine ⟨R, γ, h1, h2, h3.trans ?_, h4⟩
    have : 0 ≤ Real.log (2 * c⁻¹) := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg h₁ hneg
      linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  · intro ι _ _ hι p hp G _ _ _ H _ _ _ Φ hΦ c hc hZ
    obtain ⟨R, γ, h1, h2, h3⟩ := hm ι hι p G H Φ hΦ c hc hZ
    refine ⟨R, γ, h1, h2.trans ?_, h3⟩
    have : 0 ≤ Real.log (2 * c⁻¹) := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg h₂ hneg
      linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) this

end Main

end RestrictedAPInverse.Mil26E
