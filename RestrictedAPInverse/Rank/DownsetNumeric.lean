module

public import RestrictedAPInverse.Rank.DownsetLovett
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Bookkeeping for the down-set proposition
* `numeric_step`: the count of [LukaRank] L563-L564 with explicit constants: if `s, t ≤ C (r L)^D`, `m ≤ t` and the
  `m` applications of Strong have sizes `≤ Cs · L_ν^{Ds}` with `L_ν ≤ s + n + L`, then `s + ρ, t + ρ ≤ C' (r L)^{D'}` for
  `C' = C (1 + Cs (C + n + 1)^{Ds})`, `D' = D (1 + Ds)`. (The printed `C_𝓕` of L526 does not follow from the printed count.)
* `exists_span_basis`: a maximal independent subfamily of a subset `S` of a finite-dimensional space, with `S ⊆` its span.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Rank

/-- The numerical bookkeeping of the step of the down-set proposition. -/
lemma numeric_step {C Cs : ℝ} {D Ds : ℕ} (hC : 0 < C) (hCs : 0 < Cs) (hD : 1 ≤ D) (n r : ℕ) {L : ℝ} (hL : 1 ≤ L)
    {s t m ρ Lν : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ C * ((r : ℝ) * L) ^ D) (ht0 : 0 ≤ t) (ht : t ≤ C * ((r : ℝ) * L) ^ D)
    (hm0 : 0 ≤ m) (hm : m ≤ t) (hLν : Lν ≤ s + n + L) (hLν0 : 0 ≤ Lν)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ m * (Cs * Lν ^ Ds)) :
    s + ρ ≤ C * (1 + Cs * (C + n + 1) ^ Ds) * ((r : ℝ) * L) ^ (D * (1 + Ds)) ∧
    t + ρ ≤ C * (1 + Cs * (C + n + 1) ^ Ds) * ((r : ℝ) * L) ^ (D * (1 + Ds)) := by
  set X : ℝ := (r : ℝ) * L with hXdef
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have hX0 : X = 0 := by simp [hXdef, hr]
    have hXD : X ^ D = 0 := by rw [hX0]; exact zero_pow (by omega)
    rw [hXD] at hs ht
    have hs' : s = 0 := le_antisymm (by linarith) hs0
    have ht' : t = 0 := le_antisymm (by linarith) ht0
    have hm' : m = 0 := le_antisymm (by linarith) hm0
    have hρ' : ρ = 0 := le_antisymm (by rw [hm'] at hρ; simpa using hρ) hρ0
    have : (0 : ℝ) ≤ C * (1 + Cs * (C + n + 1) ^ Ds) * X ^ (D * (1 + Ds)) := by
      have : 0 ≤ C * (1 + Cs * (C + n + 1) ^ Ds) := by positivity
      exact mul_nonneg this (by rw [hX0]; exact pow_nonneg le_rfl _)
    constructor <;> linarith
  · have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hX1 : 1 ≤ X := by rw [hXdef]; nlinarith
    have hLX : L ≤ X := by rw [hXdef]; nlinarith
    have hXD1 : 1 ≤ X ^ D := one_le_pow₀ hX1
    have hXXD : X ≤ X ^ D := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ D := pow_le_pow_right₀ hX1 hD
    have hLν' : Lν ≤ (C + n + 1) * X ^ D := by
      have hn : (n : ℝ) ≤ n * X ^ D := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have hLνD : Lν ^ Ds ≤ (C + n + 1) ^ Ds * X ^ (D * Ds) := by
      calc Lν ^ Ds ≤ ((C + n + 1) * X ^ D) ^ Ds := pow_le_pow_left₀ hLν0 hLν' Ds
        _ = (C + n + 1) ^ Ds * X ^ (D * Ds) := by rw [mul_pow, ← pow_mul]
    have hXpos : 0 ≤ X := by linarith
    have hρ' : ρ ≤ C * Cs * (C + n + 1) ^ Ds * X ^ (D + D * Ds) := by
      calc ρ ≤ m * (Cs * Lν ^ Ds) := hρ
        _ ≤ (C * X ^ D) * (Cs * ((C + n + 1) ^ Ds * X ^ (D * Ds))) := by
            refine mul_le_mul (hm.trans ht) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hLνD hCs.le
        _ = C * Cs * (C + n + 1) ^ Ds * X ^ (D + D * Ds) := by rw [pow_add]; ring
    have hexp : D + D * Ds = D * (1 + Ds) := by ring
    rw [hexp] at hρ'
    have hXe : X ^ D ≤ X ^ (D * (1 + Ds)) := pow_le_pow_right₀ hX1 (by nlinarith)
    have hCs' : 0 ≤ Cs * (C + n + 1) ^ Ds := by positivity
    have key : C * X ^ D + C * Cs * (C + n + 1) ^ Ds * X ^ (D * (1 + Ds)) ≤
        C * (1 + Cs * (C + n + 1) ^ Ds) * X ^ (D * (1 + Ds)) := by
      have : C * X ^ D ≤ C * X ^ (D * (1 + Ds)) := mul_le_mul_of_nonneg_left hXe hC.le
      nlinarith
    constructor <;> linarith

/-- A maximal independent subfamily of `S ⊆ V` (`V` a finite vector space): `S` lies in its span, and its size is at most
`dim V`. -/
lemma exists_span_basis {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite V] (S : Set V) :
    ∃ (κ : Type) (_ : Fintype κ) (lam : κ → V), Fintype.card κ ≤ Module.finrank K V ∧ (∀ k, lam k ∈ S) ∧
      ∀ μ : V, ∃ a : κ → K, μ ∈ S → μ = ∑ k, a k • lam k := by
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K S
  have : Finite b := Finite.of_injective (fun x : b => x.1) Subtype.val_injective
  have := Fintype.ofFinite b
  refine ⟨b, inferInstance, fun k => k.1, ?_, fun k => hbS k.2, fun μ => ?_⟩
  · have : Module.Finite K V := Module.Finite.of_finite
    exact hli.fintype_card_le_finrank
  · by_cases hμ : μ ∈ S
    · have : μ ∈ Submodule.span K (Set.range (fun k : b => k.1)) := by
        rw [Subtype.range_coe, hspan]; exact Submodule.subset_span hμ
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
      exact ⟨a, fun _ => ha.symm⟩
    · exact ⟨0, fun h => absurd h hμ⟩

end RestrictedAPInverse.Rank
