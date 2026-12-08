module

public import RestrictedAPInverse.GM.Quadruples
public import RestrictedAPInverse.GM.Defs
public import RestrictedAPInverse.Quasipoly.Basic

/-!
# [GM] §12.3: from the structure theorem to the multiaffine phase

* `GM.StrFmultStmt` — the statement of [Mil26] Theorem 4 (`RestrictedAPInverse.Mil26.strFmult`, frozen statement
  `RestrictedAPInverse/Frozen/Mil26/StrFmult.lean`), copied verbatim as a `Prop` for given `p` and `k`. The frozen file may not
  be imported here, so this `Prop` is the explicit argument of the conditional lemma below; the root assembly instantiates it
  with `Mil26.strFmult p k`.
* `GM.global_multiaffine_map_of_structure` — the global multiaffine map claim
  ([GM] L4255-L4258): *conditional* on `StrFmultStmt p (k-2)` (the structure theorem is supplied
  by the main inverse uniformity theorem of [Mil26]). It is a conditional helper and does not stand for the claim itself.
* `GM.correlation_with_multiaffine_phase` — the correlation with a multiaffine phase ([GM] L4259-L4261).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

open Classical in
/-- The statement of [Mil26] Theorem 4 (`strFmult`), copied from the frozen statement
`RestrictedAPInverse/Frozen/Mil26/StrFmult.lean` for the given `p` and `k`. -/
def StrFmultStmt (p : ℕ) [Fact p.Prime] (k : ℕ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ)

section step

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

open Classical in
/-- **Global multiaffine map** ([GM] L4255-L4258), conditional on the structure theorem
(`hSTR : StrFmultStmt p (m + 1)`, the case `k - 2 = m + 1` variables, `G_i = H = G = 𝔽_pⁿ`): there are constants `C, A > 0`
(those of the structure theorem, depending on `p` and `m` only) such that a map `φ` which is a Freiman multihomomorphism on a
set `A''` of density `δ₀` and has `|(d_a f)^(φ a)| ≥ δ''` on `A''`, agrees on a set `A' ⊆ A''` of density `qpLower C A δ₀`
with a global multiaffine `Φ`, and `|(d_a f)^(Φ a)| ≥ δ''` on `A'`. -/
theorem global_multiaffine_map_of_structure (m : ℕ) (hSTR : StrFmultStmt p (m + 1)) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (δ'' δ₀ : ℝ)
        (A'' : Finset (Fin (m + 1) → (Fin n → ZMod p))) (φ : (Fin (m + 1) → (Fin n → ZMod p)) → (Fin n → ZMod p)),
        0 < δ₀ → δ₀ * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) ≤ A''.card →
        IsFreimanMultihom (A'' : Set (Fin (m + 1) → (Fin n → ZMod p))) φ →
        (∀ a ∈ A'', δ'' ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (φ a)‖) →
        ∃ Φ : (Fin (m + 1) → (Fin n → ZMod p)) → (Fin n → ZMod p),
          IsMultiaffine (G := fun _ : Fin (m + 1) => (Fin n → ZMod p)) Φ ∧
          ∃ A' : Finset (Fin (m + 1) → (Fin n → ZMod p)), A' ⊆ A'' ∧
            qpLower C A δ₀ * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) ≤ A'.card ∧
            ∀ a ∈ A', Φ a = φ a ∧ δ'' ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (Φ a)‖ := by
  obtain ⟨C, A, hC, hA, h⟩ := hSTR
  refine ⟨C, A, hC, hA, fun n f δ'' δ₀ A'' φ hδ₀ hdens hFre hbd => ?_⟩
  obtain ⟨Φ, hΦ, hcard⟩ := h (fun _ => Fin n → ZMod p) (Fin n → ZMod p) A'' δ₀ hδ₀ hdens φ hFre
  refine ⟨Φ, hΦ, A''.filter fun x => φ x = Φ x, Finset.filter_subset _ _, by convert hcard, fun a ha => ?_⟩
  have h1 := (Finset.mem_filter.1 ha)
  exact ⟨h1.2.symm, by rw [h1.2.symm]; exact hbd a h1.1⟩

/-- **Correlation with a multiaffine phase** ([GM] L4259-L4261), `k = m + 3` (so `k - 2 = m + 1`
and `a_{[k-1]} ∈ G^{m+2}` with last coordinate `a_{k-1}`): for any map `Φ : G^{k-2} → G` (the source's `Φ` is global
multiaffine; this is not used in the identity),
`𝔼_{a_{[k-1]}} 𝔼_x d_{a_1}⋯d_{a_{k-1}} f(x) ω^{-Φ(a_{[k-2]})·a_{k-1}} = 𝔼_{a_{[k-2]}} |(d_{a_{[k-2]}} f)^(Φ(a_{[k-2]}))|² =: δ₂`,
and `δ₂ ≥ δ₁ (δ^{2^{k-1}}/2)²` if `|(d_a f)^(Φ a)| ≥ δ^{2^{k-1}}/2` on a set `A'` of density `δ₁`. -/
theorem correlation_with_multiaffine_phase (m : ℕ) (f : 𝔾 → ℂ) (δ δ₁ : ℝ)
    (Φ : (Fin (m + 1) → 𝔾) → 𝔾) (_hΦ : IsMultiaffine (G := fun _ : Fin (m + 1) => 𝔾) Φ)
    (A' : Finset (Fin (m + 1) → 𝔾))
    (hA' : δ₁ * (Fintype.card (Fin (m + 1) → 𝔾) : ℝ) ≤ A'.card)
    (hbd : ∀ a ∈ A', δ ^ (2 ^ (m + 2)) / 2 ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (Φ a)‖) (hδ : 0 ≤ δ) :
    (𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x *
        ep p (-(Φ (Fin.init a) ⬝ᵥ a (Fin.last (m + 1))))) =
      ((𝔼 a' : Fin (m + 1) → 𝔾, ‖fourierCoeff p (mderIter (m + 1) a' f) (Φ a')‖ ^ 2 : ℝ) : ℂ) ∧
    δ₁ * (δ ^ (2 ^ (m + 2)) / 2) ^ 2 ≤
      𝔼 a' : Fin (m + 1) → 𝔾, ‖fourierCoeff p (mderIter (m + 1) a' f) (Φ a')‖ ^ 2 := by
  have hid : (𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x *
        ep p (-(Φ (Fin.init a) ⬝ᵥ a (Fin.last (m + 1))))) =
      ((𝔼 a' : Fin (m + 1) → 𝔾, ‖fourierCoeff p (mderIter (m + 1) a' f) (Φ a')‖ ^ 2 : ℝ) : ℂ) := by
    rw [expect_insertNth (m + 1) (Fin.last (m + 1)), Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun a' _ => ?_
    rw [norm_fourierCoeff_sq_eq]
    simp only [mderIter_insertNth, Fin.insertNth_apply_same]
    have hinit : ∀ t : 𝔾,
        Fin.init (Fin.insertNth (α := fun _ : Fin (m + 2) => 𝔾) (Fin.last (m + 1)) t a') = a' := by
      intro t
      funext j
      simp [Fin.init]
    simp only [hinit]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun t _ => ?_
    simp [mder]
  refine ⟨hid, ?_⟩
  have hc : (0 : ℝ) < Fintype.card (Fin (m + 1) → 𝔾) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := δ ^ (2 ^ (m + 2)) / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  set N : ℝ := (Fintype.card (Fin (m + 1) → 𝔾) : ℝ)
  have h1 : (𝔼 a' : Fin (m + 1) → 𝔾, ‖fourierCoeff p (mderIter (m + 1) a' f) (Φ a')‖ ^ 2) =
      (∑ a', ‖fourierCoeff p (mderIter (m + 1) a' f) (Φ a')‖ ^ 2) / N := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  rw [h1, le_div_iff₀ hc]
  calc δ₁ * t ^ 2 * N = (δ₁ * N) * t ^ 2 := by ring
    _ ≤ A'.card * t ^ 2 := mul_le_mul_of_nonneg_right hA' (sq_nonneg _)
    _ = ∑ _a ∈ A', t ^ 2 := by simp
    _ ≤ ∑ a ∈ A', ‖fourierCoeff p (mderIter (m + 1) a f) (Φ a)‖ ^ 2 :=
        Finset.sum_le_sum fun a ha => pow_le_pow_left₀ ht0 (hbd a ha) 2
    _ ≤ ∑ a', ‖fourierCoeff p (mderIter (m + 1) a' f) (Φ a')‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end step

end GM
end RestrictedAPInverse
