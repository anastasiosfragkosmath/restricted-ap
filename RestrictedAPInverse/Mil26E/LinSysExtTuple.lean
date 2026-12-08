module

public import RestrictedAPInverse.Mil26E.LinSysExtMain

/-!
# [Mil26] §3: the tuple form of `linsystextns` with a product-form system

The tuple corollary (used at
arXiv:2609.33733v2/multihom2.tex L1805, L1868): Theorem `linsystextns` applied to the system `(V_{τ_1} ∩ ⋯ ∩ V_{τ_ℓ})` indexed by
`G_0^ℓ` returns a system `(Ṽ_τ)` whose forms `α̃_i(τ, x)` are additive in `τ ∈ G_0^ℓ`, not of the product form
`⋂_j Ṽ_{τ_j}` used afterwards. The conversion: `Ṽ'_b := V_b ∩ ⋂_{i, j} {x : α̃_i(ι_j b, x) = 0}` (`LinSys.spread`, `ι_j` the
`j`-th embedding `G_0 → G_0^ℓ`) is a linear system indexed by `G_0` of codimension `r + ℓ · codim α̃`, and
`⋂_j Ṽ'_{τ_j} ⊆ Ṽ_τ` because `α̃_i(τ, x) = ∑_j α̃_i(ι_j τ_j, x)`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

namespace LinSys

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {ℓ r : ℕ}

/-- The system indexed by `G_0` with the forms `α̃_i(ι_j b, x)` (`ι_j : G_0 → G_0^ℓ` the `j`-th embedding) of a system
indexed by `G_0^ℓ`. -/
def spread (β : LinSys p (Fin ℓ → A) G r) : LinSys p A G (ℓ * r) where
  supp k := β.supp (finProdFinEquiv.symm k).2
  comp k a x := β.comp (finProdFinEquiv.symm k).2 (Pi.single (finProdFinEquiv.symm k).1 a) x
  supp_nonempty _ := β.supp_nonempty _
  isFormOn _ _ := β.isFormOn _ _
  additive k x a b := by
    rw [Pi.single_add]
    exact β.additive _ x _ _

/-- `α̃_i(τ, x) = ∑_j α̃_i(ι_j τ_j, x)`. -/
lemma comp_sum_single (β : LinSys p (Fin ℓ → A) G r) (i : Fin r) (τ : Fin ℓ → A) (x : ∀ i, G i) :
    β.comp i τ x = ∑ j, β.comp i (Pi.single j (τ j)) x := by
  let f : (Fin ℓ → A) →+ ZMod p := AddMonoidHom.mk' (fun a => β.comp i a x) (fun a b => β.additive i x a b)
  have h := map_sum f (fun j => Pi.single j (τ j)) Finset.univ
  rw [Finset.univ_sum_single τ] at h
  exact h

/-- `⋂_j Ṽ'_{τ_j} ⊆ Ṽ_τ`. -/
lemma mem_zeroSet_of_spread (β : LinSys p (Fin ℓ → A) G r) (τ : Fin ℓ → A) (x : ∀ i, G i)
    (h : ∀ j, x ∈ β.spread.zeroSet (τ j)) : x ∈ β.zeroSet τ := by
  intro i
  rw [β.comp_sum_single i τ x]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := h j (finProdFinEquiv (j, i))
  simp only [spread, Equiv.symm_apply_apply] at this
  exact this

end LinSys

/-- **The tuple form of `Mil26.linsystextns` with a product-form system** (used at [Mil26] L1805, L1868). For a
linear system `(V_a)_{a ∈ G_0}` of codimension `r`, `ℓ ≥ 1`, `s` and `0 < c ≤ 1` there are a multilinear variety `Z` of
codimension `t ≤ C (r + s + log c⁻¹)^D` and a linear system `(Ṽ_a)_{a ∈ G_0}`, `Ṽ_a ⊆ V_a`, of codimension
`r' ≤ r + C (r + s + log c⁻¹)^D`, such that: whenever `X ⊆ G_0^ℓ`, `W` is a multilinear variety of codimension `s`,
`φ_τ` is multilinear on `W ∩ V_{τ_1} ∩ ⋯ ∩ V_{τ_ℓ}` for `τ ∈ X`, and `φ_τ = φ_σ` on `W ∩ ⋂_j V_{τ_j} ∩ ⋂_j V_{σ_j}` for at
least `c|G_0^ℓ|²` pairs `(τ, σ) ∈ X × X`, there is a multilinear `Ψ` on `W ∩ Z` with `Ψ = φ_τ` on
`W ∩ Z ∩ Ṽ_{τ_1} ∩ ⋯ ∩ Ṽ_{τ_ℓ}` for at least `(c/2)^E |G_0^ℓ|` tuples `τ ∈ X`. The constants: `E` depends on `k` only;
`C, D` depend on `k, p, ℓ`. -/
theorem linsystextns_tuple (k : ℕ) (hk : 0 < k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r) (s : ℕ)
        (c : ℝ), 0 < c → c ≤ 1 →
        ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (β : LinSys p A G r'), Z.IsHomogeneous ∧
          (t : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧
          (r' : ℝ) ≤ r + C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧ (∀ a, β.zeroSet a ⊆ α.zeroSet a) ∧
          ∀ (W : MixedLinearMap p G s), W.IsHomogeneous →
            GlueS p c ((c / 2) ^ E) W.zeroSet (fun τ : Fin ℓ → A => {x | ∀ j, x ∈ α.zeroSet (τ j)})
              Z.zeroSet (fun τ : Fin ℓ → A => {x | ∀ j, x ∈ β.zeroSet (τ j)}) := by
  obtain ⟨E, h⟩ := linsystextns k hk
  refine ⟨E, fun p _ => ?_⟩
  obtain ⟨C₀, D₀, hC₀, hD₀, h⟩ := h p
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  refine ⟨ℓ * (C₀ * (ℓ : ℝ) ^ D₀), D₀, by positivity, hD₀, ?_⟩
  intro G _ _ _ A _ _ _ r α s c hc hc1
  obtain ⟨t, Z, r₁, α₁, hZ, ht, hr₁, -, hG⟩ := h G (Fin ℓ → A) (ℓ * r) (α.tuple ℓ) s c hc hc1
  have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hle : (((ℓ * r : ℕ) : ℝ) + s + Real.log c⁻¹) ≤ ℓ * ((r : ℝ) + s + Real.log c⁻¹) := by
    push_cast
    nlinarith
  have hnn : (0 : ℝ) ≤ ((ℓ * r : ℕ) : ℝ) + s + Real.log c⁻¹ := by positivity
  have hB : C₀ * (((ℓ * r : ℕ) : ℝ) + s + Real.log c⁻¹) ^ D₀ ≤
      C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ := by
    calc C₀ * (((ℓ * r : ℕ) : ℝ) + s + Real.log c⁻¹) ^ D₀
        ≤ C₀ * ((ℓ : ℝ) * ((r : ℝ) + s + Real.log c⁻¹)) ^ D₀ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hle hD₀.le) hC₀.le
      _ = C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hB0 : 0 ≤ C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ := by
    have : 0 ≤ ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ := Real.rpow_nonneg (by positivity) _
    positivity
  have hBℓ : C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ ≤
      ℓ * (C₀ * (ℓ : ℝ) ^ D₀) * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ := by
    have e : ℓ * (C₀ * (ℓ : ℝ) ^ D₀) * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ =
        ℓ * (C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀) := by ring
    rw [e]
    exact le_mul_of_one_le_left hB0 hℓ1
  refine ⟨t, Z, r + ℓ * r₁, α.append α₁.spread, hZ, (ht.trans hB).trans hBℓ, ?_, ?_, ?_⟩
  · push_cast
    have h1 : (ℓ : ℝ) * r₁ ≤ ℓ * (C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀) :=
      mul_le_mul_of_nonneg_left (hr₁.trans hB) (by positivity)
    have e : ℓ * (C₀ * (ℓ : ℝ) ^ D₀) * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ =
        ℓ * (C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀) := by ring
    rw [e]
    linarith
  · intro a
    rw [LinSys.zeroSet_append]
    exact Set.inter_subset_left
  · intro W hW
    have hG' := hG W hW
    have e : (α.tuple ℓ).zeroSet = fun τ : Fin ℓ → A => {x | ∀ j, x ∈ α.zeroSet (τ j)} :=
      funext fun τ => Set.ext fun x => α.mem_tuple_zeroSet ℓ τ x
    rw [e] at hG'
    refine hG'.mono_LI (fun τ x hx => α₁.mem_zeroSet_of_spread τ x (fun j => ?_))
    have := hx j
    rw [LinSys.zeroSet_append] at this
    exact this.2

end RestrictedAPInverse.Mil26E
