module

public import RestrictedAPInverse.GM.LowerOrder
public import RestrictedAPInverse.Multilinear.Variety

/-!
# [GM] Corollary `symmArgumentCor`: the passage to a box-norm average

The box-norm passage claim of `symmArgumentCor` ([GM] L4239-L4242; the source only sketches it), with the corrected phase:
`f̃_x(a) = f(x - a_1 - ⋯ - a_{k-1}) ω^{ψ_{π'}(-a)}`.

* `GM.box_norm_passage` — for a 1-bounded `f`, a form `ψ` and a finite family of 1-bounded functions `h_t` each independent of
  one coordinate, `|𝔼_{a,x} d_a f(x) ω^{ψ(a)} ∏_t h_t(a)| ≥ δ` implies `δ^{2^{r}} ≤ 𝔼_x ‖f̃_x‖_{□^r}^{2^r} =
  𝔼_{x,a} d_a f(x) ω^{ψ(a)}` (`r = m + 1` coordinates), the three steps: `unifBound2` after assigning
  each factor to a coordinate it does not depend on (`GM.norm_corr_le_boxNorm`), the Jensen step, and the box-norm expansion
  (`boxNormPow_expansion_corrected`).
* `GM.box_norm_passage_level` — the claim itself: the factors are the indicators `1(α_i(a) = ν_i)` of a form on `J_i` and
  `1(β_i(a) = ν'_i)` of a form on `J_iᶜ`, `J_i` proper and nonempty (so each indicator misses a coordinate).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- The passage `δ ≤ |𝔼_{a,x} d_a f(x) ω^{ψ(a)} Q(a)|` ⟹ `δ^{2^r} ≤ 𝔼_x ‖f̃_x‖_□^{2^r} = 𝔼_{a,x} d_a f(x) ω^{ψ(a)}`, for
`Q = ∏_t h_t`, `h_t` 1-bounded and independent of the coordinate `c t`; `f̃_x(a) = f(x - ∑ a_i) ω^{ψ(-a)}`. -/
theorem box_norm_passage (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ψ : (Fin (m + 1) → 𝔾) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    {T : Type} [Fintype T] (c : T → Fin (m + 1)) (h : T → (Fin (m + 1) → 𝔾) → ℂ) (hh : ∀ t a, ‖h t a‖ ≤ 1)
    (hind : ∀ t a v, h t (Function.update a (c t) v) = h t a) (Q : (Fin (m + 1) → 𝔾) → ℂ)
    (hQ : ∀ a, Q a = ∏ t, h t a) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcorr : δ ≤ ‖𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (ψ a) * Q a‖) :
    δ ^ (2 ^ (m + 1)) ≤ 𝔼 x : 𝔾, boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (ψ (-a))) ^ (2 ^ (m + 1)) ∧
    ((𝔼 x : 𝔾, boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (ψ (-a))) ^ (2 ^ (m + 1)) : ℝ) : ℂ) =
      𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (ψ a) := by
  set B : 𝔾 → ℝ := fun x => boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (ψ (-a))) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => boxNorm_nonneg' _
  have hstep : ∀ x : 𝔾, ‖𝔼 a : Fin (m + 1) → 𝔾, mderIter (m + 1) a f x * ep p (ψ a) * Q a‖ ≤ B x := by
    intro x
    have := norm_corr_le_boxNorm p f hf ψ hψ c h hh hind x
    simpa only [hQ] using this
  have h1 : δ ≤ 𝔼 x, B x := by
    refine hcorr.trans ?_
    have hc : (𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (ψ a) * Q a) =
        𝔼 x : 𝔾, 𝔼 a : Fin (m + 1) → 𝔾, mderIter (m + 1) a f x * ep p (ψ a) * Q a :=
      Finset.expect_comm _ _ _
    rw [hc]
    exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun x _ => hstep x)
  refine ⟨?_, ?_⟩
  · calc δ ^ (2 ^ (m + 1)) ≤ (𝔼 x, B x) ^ (2 ^ (m + 1)) := pow_le_pow_left₀ hδ h1 _
      _ ≤ 𝔼 x, B x ^ (2 ^ (m + 1)) := pow_expect_le_expect_pow B hB0 _
  · have hex := boxNormPow_expansion_corrected p (r := m + 1) (fun a => ψ (-a)) (additive_comp_neg p ψ hψ) f
    simp only [neg_neg] at hex
    rw [← hex, Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [boxNormPow_eq_ofReal, Fintype.card_fin]

open Classical in
/-- **Box-norm passage in `symmArgumentCor`** ([GM] L4239-L4242, with corrected phase): the hypothesis of the
claim (`δ ≤` the modulus of the correlation with `ω^{ψ_{π'}}` and the level-set indicators of forms `α_i` on `J_i` and `β_i` on
`J_iᶜ`, `J_i` nonempty and proper) gives `δ^{2^{k-1}} ≤ 𝔼_x ‖f̃_x‖_{□^{k-1}}^{2^{k-1}} = 𝔼_{x,a} d_a f(x) ω^{ψ_{π'}(a)}`, with
`f̃_x(a) = f(x - ∑ a_i) ω^{ψ_{π'}(-a)}` (`k - 1 = m + 1`). The source's `c^{O(1)} p^{-O(r)}` is `δ^{2^{k-1}}` for
`δ = c p^{-2r}`. -/
theorem box_norm_passage_level (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ψ : (Fin (m + 1) → 𝔾) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    {r : ℕ} (J : Fin r → Finset (Fin (m + 1))) (α β : Fin r → (Fin (m + 1) → 𝔾) → ZMod p)
    (hJ : ∀ i, (J i).Nonempty ∧ (J i)ᶜ.Nonempty ∧ IsFormOn p (J i) (α i) ∧ IsFormOn p (J i)ᶜ (β i))
    (ν ν' : Fin r → ZMod p) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcorr : δ ≤ ‖𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (ψ a) *
      ((∏ i, if α i a = ν i then (1 : ℂ) else 0) * ∏ i, if β i a = ν' i then (1 : ℂ) else 0)‖) :
    δ ^ (2 ^ (m + 1)) ≤ 𝔼 x : 𝔾, boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (ψ (-a))) ^ (2 ^ (m + 1)) ∧
    ((𝔼 x : 𝔾, boxNorm (fun a : Fin (m + 1) → 𝔾 => f (x - ∑ i, a i) * ep p (ψ (-a))) ^ (2 ^ (m + 1)) : ℝ) : ℂ) =
      𝔼 a : Fin (m + 1) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 1) a f x * ep p (ψ a) := by
  let cα : Fin r → Fin (m + 1) := fun i => ((hJ i).2.1).choose
  let cβ : Fin r → Fin (m + 1) := fun i => ((hJ i).1).choose
  have hcα : ∀ i, cα i ∉ J i := fun i => Finset.mem_compl.1 ((hJ i).2.1).choose_spec
  have hcβ : ∀ i, cβ i ∈ J i := fun i => ((hJ i).1).choose_spec
  refine box_norm_passage p m f hf ψ hψ (T := Fin r ⊕ Fin r) (Sum.elim cα cβ)
    (Sum.elim (fun i a => if α i a = ν i then (1 : ℂ) else 0) (fun i a => if β i a = ν' i then (1 : ℂ) else 0))
    ?_ ?_ (fun a => (∏ i, if α i a = ν i then (1 : ℂ) else 0) * ∏ i, if β i a = ν' i then (1 : ℂ) else 0)
    (fun a => by rw [Fintype.prod_sum_type]; rfl) δ hδ hcorr
  · intro t a
    rcases t with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  · intro t a v
    rcases t with i | i
    · simp only [Sum.elim_inl]
      have : α i (Function.update a (cα i) v) = α i a := (hJ i).2.2.1.1 _ _ fun k hk => by
        rw [Function.update_of_ne]
        rintro rfl
        exact hcα i hk
      rw [this]
    · simp only [Sum.elim_inr]
      have : β i (Function.update a (cβ i) v) = β i a := (hJ i).2.2.2.1 _ _ fun k hk => by
        rw [Function.update_of_ne]
        rintro rfl
        exact (Finset.mem_compl.1 hk) (hcβ i)
      rw [this]

end

end GM
end RestrictedAPInverse
