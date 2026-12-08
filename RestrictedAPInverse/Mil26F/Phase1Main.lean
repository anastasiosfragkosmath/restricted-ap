module

public import RestrictedAPInverse.Mil26F.Phase1Step2Prop
public import RestrictedAPInverse.Mil26F.Phase1Step3
public import RestrictedAPInverse.Mil26F.Phase1MainBound

/-!
# [Mil26] Phase 1: the main result

The assembly (L1337-L1339) and the statement of `Mil26.phase1mainres` (L1217-L1220): `phase1mainres`.

The three steps are chained with `d = 8` (so that Step 1.1 gives `2d = 16`-tuples, as Step 1.3 needs):

1. `phase1step1prop 8` gives `X₁ ⊆ X` with `|X₁| ≥ (c/2)^{D₁}|G_0|`, `m ≤ (2/c)^{D₂}` maps `ψ_j` and, for every additive
   `16`-tuple in `X₁`, a `j` with `|Z(∑ (-1)^i φ_{x_i} - ψ_j)| ≥ (c/2)^{D₃}|G_{[k]}|`;
2. `phase1step2prop k`, applied to `X₁` with `c₂ = (c/2)^{max(D₁, D₃)}`, gives `X₂ ⊆ X₁` with `|X₁| ≤ p^{ℓ(kr+2)r^k}|X₂|` and all
   `16`-tuples of `X₂` being `c₂ p^{-(2kr+k+4)}`-respected; since `m ≤ (2/c)^{O(1)}`, `r = O(log(2/c))` and
   `ℓ ≤ log₂ m + 1 = O(log(2/c))`, so `p^{-ℓ(kr+2)r^k} = exp(-O(log^{k+2}(2/c)))` (`chain_bound`);
3. `phase1step3prop p`, applied to `X₂` with `c₃ = qpLower K₅ (k+2) c`, gives the subspace `U` and the maps `ψ_x`;
   the constants are composed in `qp_chain`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

open Classical in
/-- **`Mil26.phase1mainres`** ([Mil26] L1217-L1220), with the assembly `Mil26.phase1mainres#assembly` (L1337-L1339).

For `p`, `k` there are constants `K, A ≥ 0` (depending on `p, k` only, as in the source) such that: if `|ι| = k`,
`X ⊆ G_0`, `(φ_x)_{x ∈ X}` global multilinear maps and at least `c|G_0|³` additive quadruples in `X` are `c`-respected
(`0 < c`, the count hypothesis is `c |G_0|³ ≤ |respQuads φ X c|`), then there are `r ≤ K log(2/c)^A`, a subspace
`U ≤ G_0` of codimension at most `r`, global multilinear maps `ψ_x` (`x ∈ U`) with every additive quadruple of `U`
`exp(-r)`-respected, and for each `x ∈ U` at least `exp(-r)|G_0|³` quadruples in `X⁴` with `x_1 + x_2 - x_3 - x_4 = x`
and `|Z(ψ_x - φ_{x_1} - φ_{x_2} + φ_{x_3} + φ_{x_4})| ≥ exp(-r)|G_{[k]}|`.

Deviations from the printed statement:
* "codimension `r`" is read as codimension at most `r` (exact codimension `r` is impossible when `r > dim G_0`; when
  `r ≤ dim G_0` it follows by shrinking `U`);
* `r ≤ log^{O(1)}(2c⁻¹)` is `r ≤ qpUpper K A c = K (log(2/c))^A` (by design);
* the multilinearity of `ψ_x` is asserted for `x ∈ U` only (as for `φ_x`, `x ∈ X`);
* the hypothesis `0 < c` is implicit in the source; the source writes the respectedness hypothesis as a count of additive
  quadruples (the form of `respQuads`).

The constants of Step 1.3 depend on `p` (they come from `Mil26.rbrlemma`), hence `K, A` depend on `p`. -/
theorem phase1mainres (p : ℕ) [Fact p.Prime] (k : ℕ) : ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧
    ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] [DecidableEq G₀]
        (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H) (c : ℝ), 0 < c →
        (∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) →
        c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((respQuads φ X c).card : ℝ) →
        ∃ r : ℝ, 0 ≤ r ∧ r ≤ qpUpper K A c ∧
          ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ r ∧
            ∃ ψ : G₀ → (∀ i, G i) → H, (∀ x ∈ U, IsMultilinearOn Set.univ (ψ x)) ∧
              (∀ y : Fin 4 → G₀, (∀ i, y i ∈ U) → IsAdditiveTuple y → IsCRespected ψ (Real.exp (-r)) y) ∧
              ∀ x ∈ U, Real.exp (-r) * (Fintype.card G₀ : ℝ) ^ 3 ≤
                ((Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X x q ∧
                  Real.exp (-r) * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun y : ∀ i, G i =>
                    ψ x y - φ q.1 y - φ q.2.1 y + φ q.2.2.1 y + φ q.2.2.2 y = 0).card : ℝ)).card : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨D₁, D₂, D₃, hD₁, hD₂, hD₃, H1⟩ := phase1step1prop 8
  obtain ⟨C₂, hC₂, H2⟩ := phase1step2prop k
  obtain ⟨K₅, hK₅, Hcb⟩ := chain_bound p k hp2 D₁ D₂ (max D₁ D₃) C₂ hD₁ hD₂ (le_trans hD₁ (le_max_left _ _)) hC₂.le
  obtain ⟨C₁', C₂', C₃', hC₁', hC₂', hC₃', H3⟩ := phase1step3prop p
  obtain ⟨K, A, hK, hA, Hqp⟩ := qp_chain (K₅ := K₅) (A₅ := ((k + 2 : ℕ) : ℝ)) hK₅ (Nat.cast_nonneg _)
    hC₁'.le hC₂'.le hC₃'.le
  refine ⟨K, A, hK, hA, ?_⟩
  intro ι _ _ hk G _ _ _ H _ _ _ G₀ _ _ _ _ X φ c hc hφ hlarge
  have hc1 : c ≤ 1 := by
    have h1 : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ (Fintype.card G₀ : ℝ) ^ 3 :=
      le_trans hlarge (by exact_mod_cast respQuads_card_le φ X c)
    have h2 : (0 : ℝ) < (Fintype.card G₀ : ℝ) ^ 3 := by
      have : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
      positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  have hGpos : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hG₀pos : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  -- Step 1.1
  obtain ⟨X₁, hX₁X, hdens₁, m, hm, ψ, hψ, hyp₁⟩ := H1 p G H G₀ 8 le_rfl c hc X φ hφ hlarge
  -- the density `c₂ = (c/2)^D`
  have hcL : (0 : ℝ) < c / 2 := by positivity
  have hc2L : c / 2 ≤ 1 := by linarith
  set D : ℝ := max D₁ D₃ with hD
  set c₂ : ℝ := Real.exp (-(D * Real.log (2 / c))) with hc₂
  have hc₂pos : 0 < c₂ := Real.exp_pos _
  have hc₂eq : c₂ = (c / 2) ^ D := exp_neg_mul_log hc D
  have hc₂1 : c₂ ≤ (c / 2) ^ D₁ := by
    rw [hc₂eq]; exact Real.rpow_le_rpow_of_exponent_ge hcL hc2L (le_max_left _ _)
  have hc₂3 : c₂ ≤ (c / 2) ^ D₃ := by
    rw [hc₂eq]; exact Real.rpow_le_rpow_of_exponent_ge hcL hc2L (le_max_right _ _)
  have hdens₂ : c₂ * (Fintype.card G₀ : ℝ) ≤ X₁.card :=
    le_trans (mul_le_mul_of_nonneg_right hc₂1 hG₀pos.le) hdens₁
  have hhyp₂ : ∀ x : Fin (2 * 8) → G₀, (∀ i, x i ∈ X₁) → IsAdditiveTuple x →
      ∃ j, c₂ * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun z => altMap φ x z = ψ j z).card : ℝ) := by
    intro x hx hadd
    obtain ⟨j, hj⟩ := hyp₁ x hx hadd
    exact ⟨j, le_trans (mul_le_mul_of_nonneg_right hc₂3 hGpos.le) hj⟩
  -- Step 1.2
  obtain ⟨r₂, ℓ, hr₂, hℓ, X₂, hX₂X₁, hcard₂, hresp₂⟩ := H2 p hk G H G₀ 8 c₂ hc₂pos X₁ φ
    (fun x hx => hφ x (hX₁X hx)) hdens₂ m ψ hψ hhyp₂
  obtain ⟨hq3, hq4⟩ := Hcb c hc hc1 m r₂ ℓ hm hr₂ hℓ
  set q₅ : ℝ := qpLower K₅ ((k + 2 : ℕ) : ℝ) c with hq₅
  have hq₅pos : 0 < q₅ := qpLower_pos _ _ _
  have hq₅1 : q₅ ≤ 1 := qpLower_le_one hK₅ hc hc1
  -- all `16`-tuples of `X₂` are `q₅`-respected
  have hresp : ∀ z : Fin 16 → G₀, (∀ i, z i ∈ X₂) → IsAdditiveTuple z → IsCRespected φ q₅ z := by
    intro z hz hadd
    have h := hresp₂ z (fun i => hz i) hadd
    unfold IsCRespected
    exact le_trans (mul_le_mul_of_nonneg_right hq3 hGpos.le) h
  -- the density of `X₂`
  have hdens₃ : q₅ * (Fintype.card G₀ : ℝ) ≤ X₂.card := by
    have hpN : (0 : ℝ) < (p : ℝ) ^ (ℓ * (k * r₂ + 2) * r₂ ^ k) := by
      have : 0 < p := by omega
      positivity
    have h1 : (X₁.card : ℝ) ≤ (p : ℝ) ^ (ℓ * (k * r₂ + 2) * r₂ ^ k) * X₂.card := by exact_mod_cast hcard₂
    have h2 : (c / 2) ^ D₁ = Real.exp (-(D₁ * Real.log (2 / c))) := (exp_neg_mul_log hc D₁).symm
    calc q₅ * (Fintype.card G₀ : ℝ) ≤ ((p : ℝ) ^ (ℓ * (k * r₂ + 2) * r₂ ^ k))⁻¹ *
          Real.exp (-(D₁ * Real.log (2 / c))) * Fintype.card G₀ := mul_le_mul_of_nonneg_right hq4 hG₀pos.le
      _ = ((p : ℝ) ^ (ℓ * (k * r₂ + 2) * r₂ ^ k))⁻¹ * ((c / 2) ^ D₁ * Fintype.card G₀) := by
          rw [h2]; ring
      _ ≤ ((p : ℝ) ^ (ℓ * (k * r₂ + 2) * r₂ ^ k))⁻¹ * X₁.card :=
          mul_le_mul_of_nonneg_left hdens₁ (by positivity)
      _ ≤ ((p : ℝ) ^ (ℓ * (k * r₂ + 2) * r₂ ^ k))⁻¹ * ((p : ℝ) ^ (ℓ * (k * r₂ + 2) * r₂ ^ k) * X₂.card) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = X₂.card := by field_simp
  -- Step 1.3
  obtain ⟨U, hU, ψ', hψ', hquad, hcount⟩ := H3 G₀ G H X₂ q₅ hq₅pos hdens₃ φ
    (fun x hx => hφ x (hX₁X (hX₂X₁ hx))) hresp
  obtain ⟨ha, hb, hc'⟩ := Hqp c hc hc1
  have hexp : Real.exp (-(qpUpper K A c)) = qpLower K A c := rfl
  have hr0 : 0 ≤ qpUpper K A c := by
    unfold qpUpper
    have := Real.rpow_nonneg (log_two_div_pos hc hc1).le A
    positivity
  refine ⟨qpUpper K A c, hr0, le_rfl, U, hU.trans ha, ψ', hψ', ?_, ?_⟩
  · intro y hy hadd
    have h := hquad y hy hadd
    unfold IsCRespected at h ⊢
    rw [hexp]
    exact le_trans (mul_le_mul_of_nonneg_right hb hGpos.le) h
  · intro x hx
    rw [hexp]
    have h := hcount x hx
    have h1 : qpLower K A c * (Fintype.card G₀ : ℝ) ^ 3 ≤ (q₅ / 2) ^ C₃' * (Fintype.card G₀ : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    refine le_trans h1 (le_trans h (Nat.cast_le.2 (Finset.card_le_card ?_)))
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, hz⟩ := hq
    refine ⟨⟨hX₁X (hX₂X₁ a1), hX₁X (hX₂X₁ a2), hX₁X (hX₂X₁ a3), hX₁X (hX₂X₁ a4), a5⟩, ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right hb hGpos.le) hz

end RestrictedAPInverse.Mil26F
