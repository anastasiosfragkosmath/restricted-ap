module

public import RestrictedAPInverse.GM.BoxCore

/-!
# [GM] §12.3: discarding the lower-order parts of the multiaffine phase

The claim discarding the lower-order parts ([GM] L4264-L4268, label `ukmultilinearformbnd`), `k - 1 = m + 1`
variables, `G = 𝔽_pⁿ`, with the corrected phase:

`δ₂ ≤ |𝔼_{a,x} d_{a_1}⋯d_{a_{k-1}} f(x) ω^{φ^ml(a) + ∑_i φ_i(a)}|` (`φ_i` not depending on `a_i`) implies
`δ₂^{2^{k-1}} ≤ 𝔼_x ‖f̃_x‖_{□^{k-1}}^{2^{k-1}} = 𝔼_{x,a} d_{a_1}⋯d_{a_{k-1}} f(x) ω^{φ^ml(a)}`,
`f̃_x(a) = f(x - a_1 - ⋯ - a_{k-1}) ω^{φ^ml(-a)}` (the printed phase `φ^ml(a)` is wrong for odd `k - 1`).

The three steps the source leaves unwritten: (1) the reindexing `d_a f(x) = ∏_I Conj^{|I|} f(x - ∑_I a_i)` and the use of
`Conj^{k-1}` of the distinguished factor (`GM.norm_corr_le_boxNorm`, `GM.psi_neg_pow`); (2) the assignment of each factor
`f(x - ∑_I a)`, `I ≠ [k-1]`, and of each `ω^{φ_i}` to a coordinate it does not depend on (also in `norm_corr_le_boxNorm`);
(3) Jensen, `(𝔼_x ‖f̃_x‖_□)^{2^{k-1}} ≤ 𝔼_x ‖f̃_x‖_□^{2^{k-1}}` (`pow_expect_le_expect_pow`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

lemma neg_update_eq {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] (x : ∀ i, G i) (i : ι)
    (v : G i) : -(Function.update x i v) = Function.update (-x) i (-v) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- If `ψ` is additive in each coordinate, so is `a ↦ ψ(-a)`. -/
lemma additive_comp_neg {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (ψ : (∀ i, G i) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b)) :
    ∀ i x a b, (fun y => ψ (-y)) (Function.update x i (a + b)) =
      (fun y => ψ (-y)) (Function.update x i a) + (fun y => ψ (-y)) (Function.update x i b) := by
  intro i x a b
  simp only [neg_update_eq, neg_add]
  exact hψ i (-x) (-a) (-b)

/-- **Discarding the lower-order parts** ([GM] L4264-L4268, with corrected phase): `f : G → 𝔻`,
`φ^ml` a form (additive in each of the `m + 1 = k - 1` coordinates), `φ_i` not depending on the `i`-th coordinate,
`0 ≤ δ₂ ≤ |𝔼_{a,x} d_a f(x) ω^{φ^ml(a) + ∑_i φ_i(a)}|`. Then, with `f̃_x(a) = f(x - ∑_i a_i) ω^{φ^ml(-a)}`,
`δ₂^{2^{m+1}} ≤ 𝔼_x ‖f̃_x‖_{□^{m+1}}^{2^{m+1}}` and this average equals `𝔼_{a,x} d_{a_1}⋯d_{a_{m+1}} f(x) ω^{φ^ml(a)}`
(a nonnegative real). Deviation: the hypothesis is stated on the modulus of the correlation (the source writes `δ₂ ≤ 𝔼 …`,
the value being real), and the phase of `f̃_x` is `φ^ml(-a)`. -/
theorem discard_lower_order_parts (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (φml : (Fin (m + 1) → 𝔾) → ZMod p)
    (hφml : ∀ i x a b, φml (Function.update x i (a + b)) = φml (Function.update x i a) + φml (Function.update x i b))
    (φi : Fin (m + 1) → (Fin (m + 1) → 𝔾) → ZMod p)
    (hφi : ∀ i a v, φi i (Function.update a i v) = φi i a) (δ₂ : ℝ) (hδ : 0 ≤ δ₂)
    (hcorr : δ₂ ≤ ‖𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (φml a + ∑ i, φi i a)‖) :
    δ₂ ^ (2 ^ (m + 1)) ≤ 𝔼 x : 𝔾, boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (φml (-a))) ^ (2 ^ (m + 1)) ∧
    ((𝔼 x : 𝔾, boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (φml (-a))) ^ (2 ^ (m + 1)) : ℝ) : ℂ) =
      𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (φml a) := by
  set B : 𝔾 → ℝ := fun x => boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (φml (-a))) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => boxNorm_nonneg' _
  have hstep : ∀ x : 𝔾, ‖𝔼 a : Fin (m + 1) → 𝔾, mderIter (m + 1) a f x * ep p (φml a + ∑ i, φi i a)‖ ≤ B x := by
    intro x
    have := norm_corr_le_boxNorm p f hf φml hφml (T := Fin (m + 1)) id (fun i a => ep p (φi i a))
      (fun i a => (norm_ep p _).le) (fun i a v => by simp [hφi]) x
    have e : (𝔼 a : Fin (m + 1) → 𝔾, mderIter (m + 1) a f x * ep p (φml a + ∑ i, φi i a)) =
        𝔼 a : Fin (m + 1) → 𝔾, mderIter (m + 1) a f x * ep p (φml a) * ∏ i, ep p (φi i a) :=
      Finset.expect_congr rfl fun a _ => by rw [ep_add, prod_ep]; ring
    rw [e]
    exact this
  have h1 : δ₂ ≤ 𝔼 x, B x := by
    refine hcorr.trans ?_
    have hc : (𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (φml a + ∑ i, φi i a)) =
        𝔼 x : 𝔾, 𝔼 a : Fin (m + 1) → 𝔾, mderIter (m + 1) a f x * ep p (φml a + ∑ i, φi i a) :=
      Finset.expect_comm _ _ _
    rw [hc]
    exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun x _ => hstep x)
  refine ⟨?_, ?_⟩
  · calc δ₂ ^ (2 ^ (m + 1)) ≤ (𝔼 x, B x) ^ (2 ^ (m + 1)) := pow_le_pow_left₀ hδ h1 _
      _ ≤ 𝔼 x, B x ^ (2 ^ (m + 1)) := pow_expect_le_expect_pow B hB0 _
  · have hex := boxNormPow_expansion_corrected p (r := m + 1) (fun a => φml (-a)) (additive_comp_neg p φml hφml) f
    simp only [neg_neg] at hex
    rw [← hex, Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [boxNormPow_eq_ofReal, Fintype.card_fin]

end

end GM
end RestrictedAPInverse
