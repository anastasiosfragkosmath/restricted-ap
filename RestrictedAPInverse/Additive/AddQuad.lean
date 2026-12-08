module

public import RestrictedAPInverse.Fourier.U2
public import RestrictedAPInverse.Toolbox.GowersRecursion
public import RestrictedAPInverse.Additive.VdC

/-!
# [GT] Proposition 5.1: large `U³` norm gives many additive quadruples

On `G = 𝔽_pⁿ` (`Fin n → ZMod p`), `N = p^n`: if `f : G → ℂ` is `1`-bounded with `‖f‖_{U³} ≥ η > 0`, then
there are a set `H ⊆ G` and a map `h ↦ ξ_h` such that the graph `Γ = {(h, ξ_h) : h ∈ H} ⊆ G × G` has at least
`2^{-8} η^{64} N³` additive quadruples, and `|𝔼_x f(x+h) conj f(x) e_p(-ξ_h · x)| ≥ η⁴/√2` for all `h ∈ H`.

The proof follows [GT] lines 794-839 step by step (the dual of `𝔽_pⁿ` is identified with `𝔽_pⁿ` through the
dot product). The constant in display `eq5.2e` is `2^{-8} η^{64}` (what squaring display `5.2c` gives, and what the later displays use) where [GT]
prints `2^{-28} η^{64}`.

Steps: the large set `H` and the choice of `ξ` (`exists_choice_large_H`), the square of the bias (`norm_sq_bias_eq`),
the two van der Corput steps (`Additive.vdcStep_chain`), Fourier inversion in `k` (`fourier_k_eq`), and the additive
quadruples (`card_quadruples_ge`).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse.Additive

open Finset

/-- The number of additive quadruples `(z₁, z₂, z₃, z₄) ∈ Γ⁴` with `z₁ + z₂ = z₃ + z₄`. -/
def quadrupleCount {α : Type*} [Add α] [DecidableEq α] (Γ : Finset α) : ℕ :=
  #((Γ ×ˢ Γ ×ˢ Γ ×ˢ Γ).filter fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

section helpers

lemma norm_fourierCoeff_le_one (g : (Fin n → ZMod p) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (ξ : Fin n → ZMod p) : ‖fourierCoeff p g ξ‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  calc 𝔼 x, ‖g x * ep p (-(ξ ⬝ᵥ x))‖ ≤ 𝔼 _x : Fin n → ZMod p, (1 : ℝ) :=
        Finset.expect_le_expect fun x _ => by rw [norm_mul, norm_ep, mul_one]; exact hg x
    _ = 1 := by simp

/-- `‖g‖_{U²}⁴ ≤ (max_ξ |ĝ(ξ)|)²` for `1`-bounded `g`: the right inequality of `GT.u2-inverse`,
in the form used by Proposition 5.1. -/
lemma gowersNorm_two_pow_four_le (g : (Fin n → ZMod p) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (ξ₀ : Fin n → ZMod p) (hmax : ∀ ξ, ‖fourierCoeff p g ξ‖ ≤ ‖fourierCoeff p g ξ₀‖) :
    gowersNorm 2 g ^ 4 ≤ ‖fourierCoeff p g ξ₀‖ ^ 2 := by
  set M := ‖fourierCoeff p g ξ₀‖ with hM
  have hpars : ∑ ξ, ‖fourierCoeff p g ξ‖ ^ 2 ≤ 1 := by
    rw [sum_norm_fourierCoeff_sq]
    calc 𝔼 x, ‖g x‖ ^ 2 ≤ 𝔼 _x : Fin n → ZMod p, (1 : ℝ) :=
          Finset.expect_le_expect fun x _ => pow_le_one₀ (norm_nonneg _) (hg x)
      _ = 1 := by simp
  rw [gowersNorm_two_pow_four]
  calc ∑ ξ, ‖fourierCoeff p g ξ‖ ^ 4 ≤ ∑ ξ, M ^ 2 * ‖fourierCoeff p g ξ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        have h1 : ‖fourierCoeff p g ξ‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hmax ξ) 2
        calc ‖fourierCoeff p g ξ‖ ^ 4 = ‖fourierCoeff p g ξ‖ ^ 2 * ‖fourierCoeff p g ξ‖ ^ 2 := by
              ring
          _ ≤ M ^ 2 * ‖fourierCoeff p g ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = M ^ 2 * ∑ ξ, ‖fourierCoeff p g ξ‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hpars (sq_nonneg _)
    _ = M ^ 2 := mul_one _

/-- The correlation `𝔼_x f(x+h) conj f(x) e_p(-ξ · x)` (display `eq5.2a`). -/
noncomputable def bias (f : (Fin n → ZMod p) → ℂ) (h ξ : Fin n → ZMod p) : ℂ :=
  𝔼 x, (f (x + h) * conj (f x)) * ep p (-(ξ ⬝ᵥ x))

/-- The bias at `-ξ` is the conjugate of the Fourier coefficient of `x ↦ f x conj f (x+h)` at `ξ`:
this relates [GT]'s `T^h f conj f` to the recursion form `f · conj T_h f` of the shared API. -/
lemma norm_bias_neg (f : (Fin n → ZMod p) → ℂ) (h ξ : Fin n → ZMod p) :
    ‖bias p f h (-ξ)‖ = ‖fourierCoeff p (fun x => f x * conj (f (x + h))) ξ‖ := by
  rw [← Complex.norm_conj, bias, fourierCoeff, map_expect]
  refine congrArg _ (Finset.expect_congr rfl fun x _ => ?_)
  simp only [map_mul, Complex.conj_conj, conj_ep, neg_dotProduct, neg_neg]
  ring

/-- **Square of the bias** (display `eq5.2b`): the identity
`|𝔼_x a(x) e(-ξ·x)|² = 𝔼_{x,k} a(x+k) conj a(x) e(-ξ·k)` for `a = T^h f conj f`. -/
lemma norm_sq_bias_eq (f : (Fin n → ZMod p) → ℂ) (h ξ : Fin n → ZMod p) :
    ((‖bias p f h ξ‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x, 𝔼 k, ((f (x + k + h) * conj (f (x + k))) * conj (f (x + h) * conj (f x))) *
        ep p (-(ξ ⬝ᵥ k)) := by
  rw [bias, sq_norm_expect_eq (fun x => (f (x + h) * conj (f x)) * ep p (-(ξ ⬝ᵥ x)))]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun k _ => ?_
  have : ep p (-(ξ ⬝ᵥ (x + k))) * conj (ep p (-(ξ ⬝ᵥ x))) = ep p (-(ξ ⬝ᵥ k)) := by
    rw [conj_ep, ← ep_add, dotProduct_add]
    congr 1
    ring
  calc _ = (f (x + k + h) * conj (f (x + k))) * (conj (f (x + h) * conj (f x))) *
        (ep p (-(ξ ⬝ᵥ (x + k))) * conj (ep p (-(ξ ⬝ᵥ x)))) := by
        simp only [map_mul]; ring
    _ = _ := by rw [this]


omit [Fact p.Prime] in
lemma conj_ite_one {P : Prop} [Decidable P] :
    conj (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp

/-- **Large set `H` and choice of `ξ`** (display `eih` and `eq5.2a`): if `‖f‖_{U³} ≥ η`, there are a
set `H` of density `≥ η⁸/2` and a map `ξ` with `|𝔼_x T^h f conj f e(-ξ_h · x)|² ≥ η⁸/2` on `H`. -/
theorem exists_choice_large_H (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hU : η ≤ gowersNorm 3 f) :
    ∃ (H : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)),
      η ^ 8 / 2 ≤ 𝔼 h : Fin n → ZMod p, (if h ∈ H then (1 : ℝ) else 0) ∧
        ∀ h ∈ H, η ^ 8 / 2 ≤ ‖bias p f h (ξ h)‖ ^ 2 := by
  classical
  set g : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun h x => f x * conj (f (x + h)) with hg
  have hgb : ∀ h x, ‖g h x‖ ≤ 1 := fun h x => by
    simp only [hg, norm_mul, Complex.norm_conj]
    nlinarith [hf x, hf (x + h), norm_nonneg (f x), norm_nonneg (f (x + h))]
  have hex : ∀ h, ∃ ξ, ∀ ξ', ‖fourierCoeff p (g h) ξ'‖ ≤ ‖fourierCoeff p (g h) ξ‖ := fun h => by
    obtain ⟨ξ, -, hξ⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → ZMod p))
      (fun ξ => ‖fourierCoeff p (g h) ξ‖) Finset.univ_nonempty
    exact ⟨ξ, fun ξ' => hξ ξ' (Finset.mem_univ _)⟩
  choose ξs hξs using hex
  set m : (Fin n → ZMod p) → ℝ := fun h => ‖fourierCoeff p (g h) (ξs h)‖ ^ 2 with hm
  have hm1 : ∀ h, m h ≤ 1 := fun h => by
    exact pow_le_one₀ (n := 2) (norm_nonneg _) (norm_fourierCoeff_le_one p (g h) (hgb h) (ξs h))
  have hmU : ∀ h, gowersNorm 2 (g h) ^ 4 ≤ m h := fun h =>
    gowersNorm_two_pow_four_le p (g h) (hgb h) (ξs h) (hξs h)
  have hE : η ^ 8 ≤ 𝔼 h, m h := by
    have h1 := gowersNorm_pow_eq_expect 3 (by norm_num) f
    norm_num at h1
    calc η ^ 8 ≤ gowersNorm 3 f ^ 8 := pow_le_pow_left₀ hη.le hU 8
      _ = 𝔼 h, gowersNorm 2 (g h) ^ 4 := h1
      _ ≤ 𝔼 h, m h := Finset.expect_le_expect fun h _ => hmU h
  refine ⟨Finset.univ.filter fun h => η ^ 8 / 2 ≤ m h, fun h => -ξs h, ?_, ?_⟩
  · have hpt : ∀ h, m h ≤ (if h ∈ Finset.univ.filter (fun h => η ^ 8 / 2 ≤ m h) then (1 : ℝ) else 0)
        + η ^ 8 / 2 := fun h => by
      by_cases hh : η ^ 8 / 2 ≤ m h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh, ite_true]
        have : 0 ≤ η ^ 8 / 2 := by positivity
        linarith [hm1 h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh, ite_false]
        linarith [not_le.1 hh]
    have := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin n → ZMod p)))
      (fun h _ => hpt h)
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at this
    linarith
  · intro h hh
    have hh' : η ^ 8 / 2 ≤ m h := (Finset.mem_filter.1 hh).2
    have : ‖bias p f h (-ξs h)‖ = ‖fourierCoeff p (g h) (ξs h)‖ := norm_bias_neg p f h (ξs h)
    rw [this]
    exact hh'

end helpers

section main

variable {p}

/-- The weight `c(k, h) = 1_H(h) e_p(-ξ_h · k)` carried through the van der Corput steps. -/
noncomputable def weight (H : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p))
    (k h : Fin n → ZMod p) : ℂ :=
  (if h ∈ H then 1 else 0) * ep p (-(ξ h ⬝ᵥ k))

/-- **Fourier inversion in `k`** (display `eq5.2f`): summing the second-difference phase over `k`
(Fourier inversion `𝔼_k e(ψ · k) = 1_{ψ = 0}`) gives the indicator that the second difference of `ξ`
vanishes at `h` in the directions `h₁, h₂`, together with membership of the four points in `H`. -/
theorem fourier_k_eq (H : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p))
    (h h₁ h₂ : Fin n → ZMod p) :
    𝔼 k, weight H ξ k (h + h₁ + h₂) * conj (weight H ξ k (h + h₂)) *
        conj (weight H ξ k (h + h₁)) * weight H ξ k h =
      if (h ∈ H ∧ h + h₁ ∈ H ∧ h + h₂ ∈ H ∧ h + h₁ + h₂ ∈ H ∧
          ξ (h + h₁ + h₂) - ξ (h + h₂) - ξ (h + h₁) + ξ h = 0) then 1 else 0 := by
  have key : ∀ k, weight H ξ k (h + h₁ + h₂) * conj (weight H ξ k (h + h₂)) *
        conj (weight H ξ k (h + h₁)) * weight H ξ k h =
      ((if h + h₁ + h₂ ∈ H then (1 : ℂ) else 0) * (if h + h₂ ∈ H then 1 else 0) *
        (if h + h₁ ∈ H then 1 else 0) * (if h ∈ H then 1 else 0)) *
        ep p ((-(ξ (h + h₁ + h₂) - ξ (h + h₂) - ξ (h + h₁) + ξ h)) ⬝ᵥ k) := by
    intro k
    have e : ep p (-(ξ (h + h₁ + h₂) ⬝ᵥ k)) * ep p (-(-(ξ (h + h₂) ⬝ᵥ k))) *
        ep p (-(-(ξ (h + h₁) ⬝ᵥ k))) * ep p (-(ξ h ⬝ᵥ k)) =
        ep p ((-(ξ (h + h₁ + h₂) - ξ (h + h₂) - ξ (h + h₁) + ξ h)) ⬝ᵥ k) := by
      rw [← ep_add, ← ep_add, ← ep_add]
      congr 1
      simp only [neg_dotProduct, add_dotProduct, sub_dotProduct]
      ring
    simp only [weight, map_mul, conj_ite_one, conj_ep]
    rw [← e]
    ring
  simp_rw [key]
  rw [← Finset.mul_expect, expect_ep_dotProduct]
  simp only [neg_eq_zero]
  by_cases h0 : ξ (h + h₁ + h₂) - ξ (h + h₂) - ξ (h + h₁) + ξ h = 0
  · simp only [h0, ite_true, mul_one]
    split_ifs <;> simp_all
  · simp [h0]

/-- The condition counted in display `eq5.2f`: the four points `h, h+h₁, h+h₂, h+h₁+h₂` lie in `H` and
the second difference of `ξ` vanishes. -/
def GoodTriple (H : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p))
    (h h₁ h₂ : Fin n → ZMod p) : Prop :=
  h ∈ H ∧ h + h₁ ∈ H ∧ h + h₂ ∈ H ∧ h + h₁ + h₂ ∈ H ∧
    ξ (h + h₁ + h₂) - ξ (h + h₂) - ξ (h + h₁) + ξ h = 0

instance (H : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p))
    (h h₁ h₂ : Fin n → ZMod p) : Decidable (GoodTriple H ξ h h₁ h₂) := by
  unfold GoodTriple; infer_instance

/-- **Additive quadruples**: each good triple `(h, h₁, h₂)` gives an additive quadruple
`z₁ + z₂ = z₃ + z₄` in the graph, `z₁ = (h, ξ_h)`, `z₂ = (h+h₁+h₂, ξ_{h+h₁+h₂})`,
`z₃ = (h+h₁, ξ_{h+h₁})`, `z₄ = (h+h₂, ξ_{h+h₂})`, injectively. -/
theorem card_goodTriple_le_quadrupleCount (H : Finset (Fin n → ZMod p))
    (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) :
    #((Finset.univ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p))).filter
        fun t => GoodTriple H ξ t.2.1 t.1 t.2.2) ≤
      quadrupleCount (H.image fun h => (h, ξ h)) := by
  unfold quadrupleCount
  refine Finset.card_le_card_of_injOn
    (fun t => ((t.2.1, ξ t.2.1), (t.2.1 + t.1 + t.2.2, ξ (t.2.1 + t.1 + t.2.2)),
      (t.2.1 + t.1, ξ (t.2.1 + t.1)), (t.2.1 + t.2.2, ξ (t.2.1 + t.2.2)))) ?_ ?_
  · rintro ⟨a, b, c⟩ ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    obtain ⟨-, hb, hba, hbc, hbac, hψ⟩ := ht
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_product, Finset.mem_image]
    refine ⟨⟨⟨b, hb, rfl⟩, ⟨b + a + c, hbac, rfl⟩, ⟨b + a, hba, rfl⟩, ⟨b + c, hbc, rfl⟩⟩, ?_⟩
    refine Prod.ext (by show b + (b + a + c) = b + a + (b + c); abel) ?_
    show ξ b + ξ (b + a + c) = ξ (b + a) + ξ (b + c)
    linear_combination hψ
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hb, -⟩, -, ⟨hba, -⟩, ⟨hbc, -⟩⟩ := h
    subst hb
    simp only [Prod.mk.injEq, true_and]
    exact ⟨add_left_cancel hba, add_left_cancel hbc⟩

/-- The left-hand side of `eq5.2b` in the shape fed to the van der Corput steps:
`𝔼_{k,x,h} 1_H(h) e(-ξ_h · k) a_k(x+h) conj a_k(x)` with `a_k = T^k f conj f` equals
`𝔼_h 1_H(h) |𝔼_x T^h f conj f e(-ξ_h · x)|²` (using `T^k(T^h f) conj T^h f conj T^k f f`
symmetric in `h` and `k`). -/
theorem square_sum_eq (f : (Fin n → ZMod p) → ℂ) (H : Finset (Fin n → ZMod p))
    (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) :
    𝔼 k, 𝔼 x, 𝔼 h, weight H ξ k h * (f (x + h + k) * conj (f (x + h))) *
        conj (f (x + k) * conj (f x)) =
      𝔼 h, (if h ∈ H then (1 : ℂ) else 0) * ((‖bias p f h (ξ h)‖ ^ 2 : ℝ) : ℂ) := by
  have e1 : ∀ k x h, weight H ξ k h * (f (x + h + k) * conj (f (x + h))) *
        conj (f (x + k) * conj (f x)) =
      (if h ∈ H then (1 : ℂ) else 0) *
        (((f (x + k + h) * conj (f (x + k))) * conj (f (x + h) * conj (f x))) *
          ep p (-(ξ h ⬝ᵥ k))) := by
    intro k x h
    simp only [weight, map_mul, Complex.conj_conj]
    rw [add_right_comm x h k]
    ring
  simp_rw [e1]
  calc 𝔼 k, 𝔼 x, 𝔼 h, (if h ∈ H then (1 : ℂ) else 0) *
          (((f (x + k + h) * conj (f (x + k))) * conj (f (x + h) * conj (f x))) *
            ep p (-(ξ h ⬝ᵥ k)))
      = 𝔼 h, 𝔼 k, 𝔼 x, (if h ∈ H then (1 : ℂ) else 0) *
          (((f (x + k + h) * conj (f (x + k))) * conj (f (x + h) * conj (f x))) *
            ep p (-(ξ h ⬝ᵥ k))) := by
        calc _ = 𝔼 k, 𝔼 h, 𝔼 x, (if h ∈ H then (1 : ℂ) else 0) *
              (((f (x + k + h) * conj (f (x + k))) * conj (f (x + h) * conj (f x))) *
                ep p (-(ξ h ⬝ᵥ k))) :=
              Finset.expect_congr rfl fun k _ => Finset.expect_comm _ _ _
          _ = _ := Finset.expect_comm _ _ _
    _ = _ := by
        refine Finset.expect_congr rfl fun h _ => ?_
        rw [norm_sq_bias_eq]
        simp only [← Finset.mul_expect]
        congr 1
        exact Finset.expect_comm _ _ _

lemma expect_ite_eq_card {G : Type*} [Fintype G] [Nonempty G] (P : G → G → G → Prop)
    [∀ a b c, Decidable (P a b c)] :
    𝔼 a, 𝔼 b, 𝔼 c, (if P a b c then (1 : ℂ) else 0) =
      (#(univ.filter fun t : G × G × G => P t.1 t.2.1 t.2.2) : ℂ) / (Fintype.card G : ℂ) ^ 3 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.expect_eq_sum_div_card, Finset.card_univ]
  simp only [← Finset.sum_div]
  field_simp

lemma expect_comm_four {G K : Type*} [Fintype G] [Fintype K] (F : K → G → G → G → ℂ) :
    𝔼 k, 𝔼 a, 𝔼 b, 𝔼 c, F k a b c = 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 k, F k a b c := by
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun b _ => ?_
  rw [Finset.expect_comm]

/-- **[GT] Proposition 5.1 (`GT.add-quad`).** Let `f : 𝔽_pⁿ → ℂ` be `1`-bounded with
`‖f‖_{U³} ≥ η > 0` and `N = p^n`. Then there are `H ⊆ 𝔽_pⁿ` and `ξ : 𝔽_pⁿ → 𝔽_pⁿ` such that the graph
`Γ = {(h, ξ_h) : h ∈ H}` has at least `2^{-8} η^{64} N³` additive quadruples
(`z₁ + z₂ = z₃ + z₄`), and `|𝔼_x f(x+h) conj f(x) e_p(-ξ_h · x)| ≥ η⁴/√2` for every `h ∈ H`.
(The constant `2^{-8}`, not `2^{-28}`, is the correct one in `eq5.2e`.) -/
theorem many_quadruples_of_U3 (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hU : η ≤ gowersNorm 3 f) :
    ∃ (H : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)),
      η ^ 64 * (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 / 2 ^ 8 ≤
          (quadrupleCount (H.image fun h => (h, ξ h)) : ℝ) ∧
        ∀ h ∈ H, η ^ 4 / Real.sqrt 2 ≤
          ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(ξ h ⬝ᵥ x))‖ := by
  obtain ⟨H, ξ, hH, hb⟩ := exists_choice_large_H p f hf hη hU
  refine ⟨H, ξ, ?_, ?_⟩
  · set A : ℝ := 𝔼 h : Fin n → ZMod p, (if h ∈ H then (1 : ℝ) else 0) * ‖bias p f h (ξ h)‖ ^ 2
      with hA
    have hA0 : η ^ 16 / 4 ≤ A := by
      calc η ^ 16 / 4 = (η ^ 8 / 2) * (η ^ 8 / 2) := by ring
        _ ≤ (η ^ 8 / 2) * 𝔼 h : Fin n → ZMod p, (if h ∈ H then (1 : ℝ) else 0) := by
            gcongr
        _ = 𝔼 h : Fin n → ZMod p, (if h ∈ H then (1 : ℝ) else 0) * (η ^ 8 / 2) := by
            rw [Finset.mul_expect]
            exact Finset.expect_congr rfl fun h _ => by ring
        _ ≤ A := by
            refine Finset.expect_le_expect fun h _ => ?_
            by_cases hh : h ∈ H
            · simp only [hh, ite_true, one_mul]; exact hb h hh
            · simp [hh]
    have hAnn : 0 ≤ A := (by positivity : (0 : ℝ) ≤ η ^ 16 / 4).trans hA0
    have hbd : ∀ k y, ‖(fun k y => f (y + k) * conj (f y)) k y‖ ≤ 1 := fun k y => by
      simp only [norm_mul, Complex.norm_conj]
      nlinarith [hf y, hf (y + k), norm_nonneg (f y), norm_nonneg (f (y + k))]
    obtain ⟨r, hr, hS⟩ := vdcStep_chain (fun k y => f (y + k) * conj (f y)) (weight H ξ) hbd
    have hSeq : (𝔼 k, 𝔼 x, 𝔼 h, weight H ξ k h * (f (x + h + k) * conj (f (x + h))) *
        conj (f (x + k) * conj (f x))) = (A : ℂ) := by
      rw [square_sum_eq, hA, Complex.ofReal_expect]
      refine Finset.expect_congr rfl fun h _ => ?_
      push_cast
      split_ifs <;> simp
    rw [hSeq, Complex.norm_real, Real.norm_of_nonneg hAnn] at hS
    have hr4 : η ^ 64 / 256 ≤ r := by
      calc η ^ 64 / 256 = (η ^ 16 / 4) ^ 4 := by ring
        _ ≤ A ^ 4 := by gcongr
        _ ≤ r := hS
    have hrc : (r : ℂ) = (#(Finset.univ.filter fun t :
          (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
          GoodTriple H ξ t.2.1 t.1 t.2.2) : ℂ) / (Fintype.card (Fin n → ZMod p) : ℂ) ^ 3 := by
      rw [hr, expect_comm_four, ← expect_ite_eq_card (fun a b c => GoodTriple H ξ b a c)]
      refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ =>
        Finset.expect_congr rfl fun c _ => ?_
      rw [fourier_k_eq]
      rfl
    have hrr : r * (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 =
        #(Finset.univ.filter fun t :
          (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
          GoodTriple H ξ t.2.1 t.1 t.2.2) := by
      have hc : (Fintype.card (Fin n → ZMod p) : ℂ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have : ((r * (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 : ℝ) : ℂ) =
          ((#(Finset.univ.filter fun t :
          (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
          GoodTriple H ξ t.2.1 t.1 t.2.2) : ℝ) : ℂ) := by
        push_cast
        rw [hrc]
        field_simp
      exact_mod_cast this
    have hcard := card_goodTriple_le_quadrupleCount H ξ
    have hcardR : (#(Finset.univ.filter fun t :
          (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
          GoodTriple H ξ t.2.1 t.1 t.2.2) : ℝ) ≤ quadrupleCount (H.image fun h => (h, ξ h)) := by
      exact_mod_cast hcard
    rw [← hrr] at hcardR
    have hN : (0 : ℝ) ≤ (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 := by positivity
    calc η ^ 64 * (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 / 2 ^ 8
        = (η ^ 64 / 256) * (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 := by ring
      _ ≤ r * (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 := by gcongr
      _ ≤ _ := hcardR
  · intro h hh
    have h1 : (η ^ 4 / Real.sqrt 2) ^ 2 ≤ ‖bias p f h (ξ h)‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      calc (η ^ 4) ^ 2 / 2 = η ^ 8 / 2 := by ring
        _ ≤ _ := hb h hh
    exact le_of_sq_le_sq h1 (norm_nonneg _)

end main

end RestrictedAPInverse.Additive
