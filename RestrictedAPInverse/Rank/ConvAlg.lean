module

public import RestrictedAPInverse.Rank.ConvMass
public import RestrictedAPInverse.Rank.Induction
public import RestrictedAPInverse.Multilinear.Character

/-!
# Algebra of one convolution step of `Conv`

Step `l-1 → l` of `Conv` ([LukaRank] L612-L632), the exact algebra and the two approximations of
the displayed chain:

* `linPart`: the additive map `z ↦ ρ(x[d := z]) - ρ(x[d := 0])` of a multiaffine form (the source's `Γ_i`);
* `expect_ep_affine`, `dirConv_expSum`: for `S = ∑ c_i χ(ρ_i)`,
  `conv_d S (x) = ∑_{i,j} c_i conj c_j χ(ρ_i x - ρ_j (x[d:=0])) 1[Γ_i = Γ_j]`;
* `dirConv_sub_le` (the two `ε/4`, `ε/2` approximations): if `‖F - S‖ ≤ θ` off `E`, `‖F‖, ‖S‖ ≤ 1` and the column of `x`
  in direction `d` meets `E` in density `< θ₃`, then `‖conv_d F x - conv_d S x‖ ≤ 2θ + 4θ₃`;
* `norm_convPrefix_le`: `‖conv_m ⋯ conv_1 f‖ ≤ 1` when `‖f‖ ≤ 1`; `convPrefix_one`: `conv_m ⋯ conv_1 1 = 1`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Affine

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

omit [Fintype ι] [∀ i, Fintype (G i)] in
lemma multiaffine_update_add {H : Type*} [AddCommGroup H] {Φ : (∀ i, G i) → H} (hΦ : IsMultiaffine Φ) (d : ι)
    (x : ∀ i, G i) (a b : G d) :
    Φ (Function.update x d (a + b)) =
      Φ (Function.update x d a) + Φ (Function.update x d b) - Φ (Function.update x d 0) := by
  have := hΦ d x a b 0
  rwa [sub_zero] at this

/-- The additive part `z ↦ Φ(x[d := z]) - Φ(x[d := 0])` of a multiaffine form in direction `d`. -/
def linPart {Φ : (∀ i, G i) → ZMod p} (hΦ : IsMultiaffine Φ) (d : ι) (x : ∀ i, G i) : G d →+ ZMod p :=
  AddMonoidHom.mk' (fun z => Φ (Function.update x d z) - Φ (Function.update x d 0)) (by
    intro a b
    rw [multiaffine_update_add hΦ]
    ring)

lemma linPart_apply {Φ : (∀ i, G i) → ZMod p} (hΦ : IsMultiaffine Φ) (d : ι) (x : ∀ i, G i) (z : G d) :
    linPart hΦ d x z = Φ (Function.update x d z) - Φ (Function.update x d 0) := rfl

lemma expect_ep_affine {ρ₁ ρ₂ : (∀ i, G i) → ZMod p} (h₁ : IsMultiaffine ρ₁) (h₂ : IsMultiaffine ρ₂) (d : ι)
    (x : ∀ i, G i) :
    𝔼 y : G d, ep p (ρ₁ (Function.update x d (y + x d)) - ρ₂ (Function.update x d y)) =
      ep p (ρ₁ x - ρ₂ (Function.update x d 0)) * (if linPart h₁ d x = linPart h₂ d x then 1 else 0) := by
  have key : ∀ y : G d, ρ₁ (Function.update x d (y + x d)) - ρ₂ (Function.update x d y) =
      (ρ₁ x - ρ₂ (Function.update x d 0)) + (linPart h₁ d x - linPart h₂ d x) y := by
    intro y
    have e1 := multiaffine_update_add h₁ d x y (x d)
    rw [Function.update_eq_self] at e1
    rw [e1, AddMonoidHom.sub_apply, linPart_apply, linPart_apply]
    ring
  simp only [key, ep_add]
  rw [← Finset.mul_expect, expect_ep_addMonoidHom, sub_eq_zero]

end Affine

section ConvSum

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- `conv_d` of an exponential sum `S = ∑ c_i χ(ρ_i)` ([LukaRank] L626-L630). -/
theorem dirConv_expSum {m : ℕ} (c : Fin m → ℂ) (ρ : Fin m → (∀ i, G i) → ZMod p) (hρ : ∀ i, IsMultiaffine (ρ i))
    (d : ι) (x : ∀ i, G i) :
    dirConv d (fun y => ∑ i, c i * ep p (ρ i y)) x =
      ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) *
        (ep p (ρ i x - ρ j (Function.update x d 0)) * (if linPart (hρ i) d x = linPart (hρ j) d x then 1 else 0)) := by
  unfold dirConv
  have h1 : ∀ y : G d, (∑ i, c i * ep p (ρ i (Function.update x d (y + x d)))) *
      (starRingEnd ℂ) (∑ j, c j * ep p (ρ j (Function.update x d y))) =
      ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) *
        ep p (ρ i (Function.update x d (y + x d)) - ρ j (Function.update x d y)) := by
    intro y
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_ep, sub_eq_add_neg, ep_add]
    ring
  simp only [h1]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_expect, expect_ep_affine (hρ i) (hρ j)]

end ConvSum

section Approx

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The two replacements of the displayed chain ([LukaRank] L622-L626). -/
theorem dirConv_sub_le (d : ι) (F S : (∀ i, G i) → ℂ) (E : (∀ i, G i) → Prop) [DecidablePred E] {θ θ₃ : ℝ}
    (hθ : 0 ≤ θ) (hF : ∀ x, ‖F x‖ ≤ 1) (hS : ∀ x, ‖S x‖ ≤ 1) (hFS : ∀ x, ¬ E x → ‖F x - S x‖ ≤ θ)
    (x : ∀ i, G i)
    (hx : ((Finset.univ.filter fun z : G d => E (Function.update x d z)).card : ℝ) <
      θ₃ * Fintype.card (G d)) :
    ‖dirConv d F x - dirConv d S x‖ ≤ 2 * θ + 4 * θ₃ := by
  have hcard : (0 : ℝ) < Fintype.card (G d) := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ z : G d, ‖F (Function.update x d z) - S (Function.update x d z)‖ ≤
      θ + 2 * (if E (Function.update x d z) then 1 else 0) := by
    intro z
    by_cases hz : E (Function.update x d z)
    · simp only [hz, ite_true]
      have := norm_sub_le (F (Function.update x d z)) (S (Function.update x d z))
      have h1 := hF (Function.update x d z)
      have h2 := hS (Function.update x d z)
      linarith
    · simp only [hz, ite_false]
      linarith [hFS _ hz]
  have hsum : dirConv d F x - dirConv d S x = 𝔼 y : G d,
      (F (Function.update x d (y + x d)) * (starRingEnd ℂ) (F (Function.update x d y)) -
        S (Function.update x d (y + x d)) * (starRingEnd ℂ) (S (Function.update x d y))) := by
    unfold dirConv
    rw [← Finset.expect_sub_distrib]
  have hbd : ∀ y : G d, ‖F (Function.update x d (y + x d)) * (starRingEnd ℂ) (F (Function.update x d y)) -
        S (Function.update x d (y + x d)) * (starRingEnd ℂ) (S (Function.update x d y))‖ ≤
      ‖F (Function.update x d (y + x d)) - S (Function.update x d (y + x d))‖ +
        ‖F (Function.update x d y) - S (Function.update x d y)‖ := by
    intro y
    set F1 := F (Function.update x d (y + x d))
    set F2 := F (Function.update x d y)
    set S1 := S (Function.update x d (y + x d))
    set S2 := S (Function.update x d y)
    have h : F1 * (starRingEnd ℂ) F2 - S1 * (starRingEnd ℂ) S2 =
        (F1 - S1) * (starRingEnd ℂ) F2 + S1 * (starRingEnd ℂ) (F2 - S2) := by
      rw [map_sub]; ring
    rw [h]
    calc ‖(F1 - S1) * (starRingEnd ℂ) F2 + S1 * (starRingEnd ℂ) (F2 - S2)‖
        ≤ ‖(F1 - S1) * (starRingEnd ℂ) F2‖ + ‖S1 * (starRingEnd ℂ) (F2 - S2)‖ := norm_add_le _ _
      _ ≤ ‖F1 - S1‖ * 1 + 1 * ‖F2 - S2‖ := by
        rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
        gcongr
        · exact hF _
        · exact hS _
      _ = _ := by ring
  have hind : ∀ f : G d → G d, Function.Bijective f →
      𝔼 y : G d, (if E (Function.update x d (f y)) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun z : G d => E (Function.update x d z)).card : ℝ) / Fintype.card (G d) := by
    intro f hf
    rw [Fintype.expect_equiv (Equiv.ofBijective f hf) (fun y => if E (Function.update x d (f y)) then (1 : ℝ) else 0)
      (fun z => if E (Function.update x d z) then (1 : ℝ) else 0) (fun y => rfl)]
    simp only [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ]
  have h1 := hind (fun y => y + x d) (add_left_injective (x d)).bijective_of_finite
  have h2 := hind id Function.bijective_id
  calc ‖dirConv d F x - dirConv d S x‖ = ‖𝔼 y : G d, _‖ := by rw [hsum]
    _ ≤ 𝔼 y : G d, ‖F (Function.update x d (y + x d)) * (starRingEnd ℂ) (F (Function.update x d y)) -
        S (Function.update x d (y + x d)) * (starRingEnd ℂ) (S (Function.update x d y))‖ :=
        RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 y : G d, ((2 * θ) + 2 * (if E (Function.update x d (y + x d)) then (1 : ℝ) else 0) +
          2 * (if E (Function.update x d y) then (1 : ℝ) else 0)) := by
        refine Finset.expect_le_expect fun y _ => ?_
        have := hbd y
        have a1 := hpt (y + x d)
        have a2 := hpt y
        linarith
    _ = 2 * θ + 2 * (((Finset.univ.filter fun z : G d => E (Function.update x d z)).card : ℝ) / Fintype.card (G d)) +
          2 * (((Finset.univ.filter fun z : G d => E (Function.update x d z)).card : ℝ) / Fintype.card (G d)) := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
        simp only [← Finset.mul_expect]
        rw [Finset.expect_const Finset.univ_nonempty, h1]
        simp only [id] at h2
        rw [h2]
    _ ≤ 2 * θ + 4 * θ₃ := by
        have : ((Finset.univ.filter fun z : G d => E (Function.update x d z)).card : ℝ) /
            Fintype.card (G d) ≤ θ₃ := by
          rw [div_le_iff₀ hcard]; exact hx.le
        linarith

lemma norm_dirConv_le (d : ι) (g : (∀ i, G i) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (x : ∀ i, G i) :
    ‖dirConv d g x‖ ≤ 1 := by
  unfold dirConv
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  have : ∀ y : G d, ‖g (Function.update x d (y + x d)) * (starRingEnd ℂ) (g (Function.update x d y))‖ ≤ 1 := by
    intro y
    rw [norm_mul, RCLike.norm_conj]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hg _) (hg _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ 𝔼 _y : G d, (1 : ℝ) := Finset.expect_le_expect fun y _ => this y
    _ = 1 := Finset.expect_const Finset.univ_nonempty _

end Approx

section Prefix

variable {n : ℕ} {G : Fin n → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma norm_convPrefix_le (f : (∀ i, G i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∀ (m : ℕ) (h : m ≤ n) (x : ∀ i, G i), ‖convPrefix f m h x‖ ≤ 1
  | 0, _, x => hf x
  | m + 1, h, x => by
    simp only [convPrefix]
    exact norm_dirConv_le _ _ (norm_convPrefix_le f hf m (Nat.le_of_succ_le h)) x

lemma dirConv_one (d : Fin n) (x : ∀ i, G i) : dirConv d (fun _ => (1 : ℂ)) x = 1 := by
  unfold dirConv
  simp

lemma convPrefix_one : ∀ (m : ℕ) (h : m ≤ n) (x : ∀ i, G i), convPrefix (fun _ => (1 : ℂ)) m h x = 1
  | 0, _, x => rfl
  | m + 1, h, x => by
    simp only [convPrefix]
    rw [show convPrefix (fun _ => (1 : ℂ)) m (Nat.le_of_succ_le h) = fun _ => 1 from
      funext (convPrefix_one m (Nat.le_of_succ_le h))]
    exact dirConv_one _ x

end Prefix

end RestrictedAPInverse.Rank
