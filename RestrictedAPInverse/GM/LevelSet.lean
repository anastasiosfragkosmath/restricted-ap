module

public import RestrictedAPInverse.GM.Basic
public import RestrictedAPInverse.Fourier.Basic

/-!
# [GM] Corollary `symmArgumentCor`: splitting by the values of the rank-one pieces

The level set restriction claim of `symmArgumentCor` ([GM] L4232-L4238): if `ψ - ψ' = ∑_{i ∈ [r]} α_i β_i` and
`c ≤ |𝔼_{a,x} d_{a_1}⋯d_{a_m} f(x) ω^{ψ(a)}|`, then there are `ν, ν' ∈ 𝔽_p^r` with
`c p^{-2r} ≤ |𝔼_{a,x} d_a f(x) ω^{ψ'(a)} ∏_i 1(α_i(a) = ν_i) ∏_i 1(β_i(a) = ν'_i)|`.
(Here `m = k - 1`; the sources' `α_i(a_{J_i}), β_i(a_{[k-1]∖J_i})` are written as functions of the whole point `a`, and the
statement holds for arbitrary `α_i, β_i`: only the identity `ψ - ψ' = ∑ α_i β_i` is used. The pigeonhole is over the `p^{2r}`
pairs `(ν, ν')`.)
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

open Classical in
/-- Pointwise expansion of the rank-`r` phase over the values of the pieces. -/
lemma ep_sum_mul_eq (r : ℕ) (u w : Fin r → ZMod p) :
    ep p (∑ i, u i * w i) = ∑ ν : Fin r → ZMod p, ∑ ν' : Fin r → ZMod p,
      ep p (∑ i, ν i * ν' i) * ((if u = ν then 1 else 0) * (if w = ν' then 1 else 0)) := by
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

open Classical in
/-- **Level set restriction** ([GM] L4232-L4238), `m = k - 1`, `G = 𝔽_pⁿ`. -/
theorem level_set_restriction (m r : ℕ) (f : 𝔾 → ℂ) (ψ ψ' : (Fin m → 𝔾) → ZMod p)
    (α β : Fin r → (Fin m → 𝔾) → ZMod p) (hdecomp : ∀ a, ψ a - ψ' a = ∑ i, α i a * β i a) (c : ℝ)
    (hc : c ≤ ‖𝔼 a : Fin m → 𝔾, 𝔼 x : 𝔾, mderIter m a f x * ep p (ψ a)‖) :
    ∃ ν ν' : Fin r → ZMod p,
      c / (p : ℝ) ^ (2 * r) ≤ ‖𝔼 a : Fin m → 𝔾, 𝔼 x : 𝔾, mderIter m a f x * ep p (ψ' a) *
        ((∏ i, if α i a = ν i then (1 : ℂ) else 0) * ∏ i, if β i a = ν' i then (1 : ℂ) else 0)‖ := by
  set F : (Fin m → 𝔾) → ℂ := fun a => 𝔼 x : 𝔾, mderIter m a f x * ep p (ψ' a) with hF
  set U : (Fin m → 𝔾) → (Fin r → ZMod p) := fun a i => α i a with hU
  set W : (Fin m → 𝔾) → (Fin r → ZMod p) := fun a i => β i a with hW
  -- the indicator products
  have hind : ∀ (ν ν' : Fin r → ZMod p) (a : Fin m → 𝔾),
      ((∏ i, if α i a = ν i then (1 : ℂ) else 0) * ∏ i, if β i a = ν' i then (1 : ℂ) else 0) =
      (if U a = ν then 1 else 0) * (if W a = ν' then 1 else 0) := by
    intro ν ν' a
    have h1 : (∏ i, if α i a = ν i then (1 : ℂ) else 0) = if U a = ν then 1 else 0 := by
      rw [Finset.prod_ite_zero]
      simp [hU, funext_iff]
    have h2 : (∏ i, if β i a = ν' i then (1 : ℂ) else 0) = if W a = ν' then 1 else 0 := by
      rw [Finset.prod_ite_zero]
      simp [hW, funext_iff]
    rw [h1, h2]
  have hrew : ∀ ν ν' : Fin r → ZMod p, (𝔼 a : Fin m → 𝔾, 𝔼 x : 𝔾, mderIter m a f x * ep p (ψ' a) *
        ((∏ i, if α i a = ν i then (1 : ℂ) else 0) * ∏ i, if β i a = ν' i then (1 : ℂ) else 0)) =
      𝔼 a : Fin m → 𝔾, F a * ((if U a = ν then 1 else 0) * (if W a = ν' then 1 else 0)) := by
    intro ν ν'
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [hind, hF, Finset.expect_mul]
  simp only [hrew]
  -- the full average in terms of `F`
  have hfull : (𝔼 a : Fin m → 𝔾, 𝔼 x : 𝔾, mderIter m a f x * ep p (ψ a)) =
      ∑ ν : Fin r → ZMod p, ∑ ν' : Fin r → ZMod p, ep p (∑ i, ν i * ν' i) *
        𝔼 a : Fin m → 𝔾, F a * ((if U a = ν then 1 else 0) * (if W a = ν' then 1 else 0)) := by
    have h1 : ∀ a, (𝔼 x : 𝔾, mderIter m a f x * ep p (ψ a)) = F a * ep p (∑ i, U a i * W a i) := by
      intro a
      rw [hF, Finset.expect_mul]
      refine Finset.expect_congr rfl fun x _ => ?_
      have : ψ a = ψ' a + ∑ i, U a i * W a i := by
        rw [← hdecomp a]; ring
      rw [this, ep_add]
      simp only [hU, hW]
      ring
    have h2 : ∀ a : Fin m → 𝔾, ep p (∑ i, U a i * W a i) = ∑ ν : Fin r → ZMod p, ∑ ν' : Fin r → ZMod p,
        ep p (∑ i, ν i * ν' i) * ((if U a = ν then (1 : ℂ) else 0) * (if W a = ν' then 1 else 0)) :=
      fun a => ep_sum_mul_eq p r (U a) (W a)
    simp only [h1, h2]
    have e : ∀ a : Fin m → 𝔾, F a * (∑ ν : Fin r → ZMod p, ∑ ν' : Fin r → ZMod p,
        ep p (∑ i, ν i * ν' i) * ((if U a = ν then (1 : ℂ) else 0) * (if W a = ν' then 1 else 0))) =
        ∑ ν : Fin r → ZMod p, ∑ ν' : Fin r → ZMod p, ep p (∑ i, ν i * ν' i) *
          (F a * ((if U a = ν then (1 : ℂ) else 0) * (if W a = ν' then 1 else 0))) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν' _ => ?_
      ring
    simp only [e]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ν' _ => ?_
    rw [Finset.mul_expect]
  -- pigeonhole
  set N : ℝ := (p : ℝ) ^ (2 * r) with hN
  have hcard : (Fintype.card ((Fin r → ZMod p) × (Fin r → ZMod p)) : ℝ) = N := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, hN]
    push_cast
    ring
  have hNpos : 0 < N := by
    rw [hN]; exact pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hsum : c ≤ ∑ q : (Fin r → ZMod p) × (Fin r → ZMod p), ‖𝔼 a : Fin m → 𝔾, F a *
      ((if U a = q.1 then (1 : ℂ) else 0) * (if W a = q.2 then 1 else 0))‖ := by
    refine hc.trans ?_
    rw [hfull, ← Finset.univ_product_univ, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun ν' _ => ?_))
    rw [norm_mul, norm_ep, one_mul]
  have hsum' : ∑ _q : (Fin r → ZMod p) × (Fin r → ZMod p), c / N ≤
      ∑ q : (Fin r → ZMod p) × (Fin r → ZMod p), ‖𝔼 a : Fin m → 𝔾, F a *
        ((if U a = q.1 then (1 : ℂ) else 0) * (if W a = q.2 then 1 else 0))‖ := by
    refine le_trans (le_of_eq ?_) hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  obtain ⟨q, -, hq⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum'
  exact ⟨q.1, q.2, hq⟩

end GM
end RestrictedAPInverse
