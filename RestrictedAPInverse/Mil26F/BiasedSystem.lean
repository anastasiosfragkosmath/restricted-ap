module

public import RestrictedAPInverse.Mil26F.Displays
public import RestrictedAPInverse.Mil26E.PosCor
public import RestrictedAPInverse.Fourier.Basic
public import RestrictedAPInverse.Rank.Basic

/-!
# [Mil26] §6: the biased system, with the corrected display

Reduction step of `biasedsystemmm` ([Mil26] L1462-L1478) and display `eq:diraddquadsmultbogaux`
(L1476-L1478), for the corrected sign pattern. The printed display (all signs `+`, `X₁` four times) is false
(there is a counterexample; `Mil26F.Displays.DirAddQuadsBound` is the printed form and is not used). This file proves
the corrected form under distinct names:

* `DirAddQuadsBoundCorr p c X α`: `c⁸ ≤ 𝔼_{x,y,a} 1_X(x+a) 1_X(x) 1_X(y+a) 1_X(y) bias(α_{x+a} - α_x - α_{y+a} + α_y)`;
* `dirAddQuads_core`: the two Cauchy-Schwarz rounds for four families `f_i = α̃^{(i)}`;
* `dirAddQuads_bound_corrected`: from `BiasedSystemHyp` (display `eq:biasedsystemeqn`), absorbing `θ, γ`
  (`α̃^{(1)} = α^{(1)} + θ^{(3)} + γ`), `DirAddQuadsBoundCorr p c X₁ α̃^{(1)}`.

**The two rounds.** With `ω = e_p`, `u_{a,x} = 1_{X₁}(x+a) 1_{X₂}(x)`, `F_a(z) = 𝔼_x u_{a,x} ω(f₁_{x+a}(z) + f₂_x(z))` and `G_a(z)`
likewise for `(X₃, X₄, f₃, f₄)`, the quantity `S = 𝔼_{x,y,a} (…) bias(f₁_{x+a} + f₂_x + f₃_{y+a} + f₄_y)` equals
`𝔼_{a,z} F_a G_a`; `Re S ≥ c²` (the density hypothesis and the realness of biases of multilinear forms), and
`|S|² ≤ 𝔼_{a,z} |F_a|² = 𝔼_{x,y,a} (…) bias(f₁_{x+a} + f₂_x - f₁_{y+a} - f₂_y)` (the conjugate `F̄` produces the minus signs,
which the printed display misses). Writing `b = x - y`, `v = y + a`, this quantity is `𝔼_{b,z} P_b Q_b` with
`P_b(z) = 𝔼_v 1_{X₁}(v+b) 1_{X₁}(v) ω(f₁_{v+b} - f₁_v)` and `Q_b` the same for `(X₂, f₂)`, and a second round gives
`(…)² ≤ 𝔼_{b,z} |P_b|² = 𝔼_{v,v',b} (…) bias(f₁_{v+b} - f₁_v - f₁_{v'+b} + f₁_{v'})`. Hence `c⁸ ≤` the corrected display.
The second round passes from `(X₁, X₂)` to `X₁` alone by this change of variables (the printed text says only "another round
of such maneuvers").

The right-hand side is read on its real part, as in `Mil26F.Displays`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Generic

lemma sq_expect_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : (𝔼 i, f i) ^ 2 ≤ 𝔼 i, f i ^ 2 := by
  have := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f (fun _ => (1 : ℝ))
  simpa using this

/-- One Cauchy-Schwarz round: `|𝔼_{a,z} F G|² ≤ 𝔼_{a,z} |F|²` when `|G| ≤ 1`. -/
lemma norm_expect_mul_sq_le {A Z : Type*} [Fintype A] [Fintype Z] [Nonempty A] [Nonempty Z] (F G : A → Z → ℂ)
    (hG : ∀ a z, ‖G a z‖ ≤ 1) : ‖𝔼 a, 𝔼 z, F a z * G a z‖ ^ 2 ≤ 𝔼 a, 𝔼 z, ‖F a z‖ ^ 2 := by
  have h1 : ‖𝔼 a, 𝔼 z, F a z * G a z‖ ≤ 𝔼 a, 𝔼 z, ‖F a z‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    refine Finset.expect_le_expect fun a _ => ?_
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    refine Finset.expect_le_expect fun z _ => ?_
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hG a z)
  have h2 : (𝔼 a, 𝔼 z, ‖F a z‖) ^ 2 ≤ 𝔼 a, 𝔼 z, ‖F a z‖ ^ 2 := by
    calc (𝔼 a, 𝔼 z, ‖F a z‖) ^ 2 ≤ 𝔼 a, (𝔼 z, ‖F a z‖) ^ 2 := sq_expect_le _
      _ ≤ _ := Finset.expect_le_expect fun a _ => sq_expect_le _
  calc _ ≤ (𝔼 a, 𝔼 z, ‖F a z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

variable {p : ℕ} [Fact p.Prime]

/-- The second moment of `F_i(z) = 𝔼_j u_{ij} ω(φ_{ij}(z))`. -/
lemma second_moment {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] (u : I → J → ℝ)
    (φ : I → J → Z → ZMod p) :
    (((𝔼 i, 𝔼 z, ‖𝔼 j, (u i j : ℂ) * ep p (φ i j z)‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 i, 𝔼 j, 𝔼 j', ((u i j * u i j' : ℝ) : ℂ) * 𝔼 z, ep p (φ i j z - φ i j' z) := by
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [Complex.ofReal_expect]
  have h1 : ∀ z, (((‖𝔼 j, (u i j : ℂ) * ep p (φ i j z)‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 j, 𝔼 j', ((u i j * u i j' : ℝ) : ℂ) * ep p (φ i j z - φ i j' z) := by
    intro z
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    rw [map_expect, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl fun j _ => Finset.expect_congr rfl fun j' _ => ?_
    simp only [map_mul, Complex.conj_ofReal, conj_ep, sub_eq_add_neg, ep_add, Complex.ofReal_mul]
    ring
  simp_rw [h1]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j' _ => ?_
  rw [Finset.mul_expect]

lemma expect_pair {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℂ) :
    𝔼 t, f t = 𝔼 a, 𝔼 b, f (a, b) := by
  have := Finset.expect_product (Finset.univ : Finset A) (Finset.univ : Finset B) f
  rwa [Finset.univ_product_univ] at this

lemma expect_triple' {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (k : A → B → C → ℂ) :
    𝔼 s : A × B × C, k s.1 s.2.1 s.2.2 = 𝔼 a, 𝔼 b, 𝔼 c, k a b c := by
  rw [expect_pair]
  simp_rw [expect_pair]

lemma expect_triple {G₀ : Type*} [Fintype G₀] (f : G₀ × G₀ × G₀ → ℂ) :
    𝔼 t, f t = 𝔼 a, 𝔼 x, 𝔼 y, f (x, y, a) := by
  rw [expect_pair]
  simp_rw [expect_pair]
  calc 𝔼 x, 𝔼 y, 𝔼 a, f (x, y, a) = 𝔼 x, 𝔼 a, 𝔼 y, f (x, y, a) :=
        Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _
    _ = 𝔼 a, 𝔼 x, 𝔼 y, f (x, y, a) := Finset.expect_comm _ _ _

lemma two_family {A X Y Z : Type*} [Fintype A] [Fintype X] [Fintype Y] [Fintype Z] (u : A → X → ℝ) (v : A → Y → ℝ)
    (φ : A → X → Z → ZMod p) (ψ : A → Y → Z → ZMod p) :
    𝔼 a, 𝔼 x, 𝔼 y, ((u a x * v a y : ℝ) : ℂ) * 𝔼 z, ep p (φ a x z + ψ a y z) =
      𝔼 a, 𝔼 z, (𝔼 x, (u a x : ℂ) * ep p (φ a x z)) * (𝔼 y, (v a y : ℂ) * ep p (ψ a y z)) := by
  refine Finset.expect_congr rfl fun a _ => ?_
  simp_rw [Finset.expect_mul_expect]
  have h1 : ∀ x y, ((u a x * v a y : ℝ) : ℂ) * 𝔼 z, ep p (φ a x z + ψ a y z) =
      𝔼 z, ((u a x : ℂ) * ep p (φ a x z)) * ((v a y : ℂ) * ep p (ψ a y z)) := by
    intro x y
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [ep_add]; push_cast; ring
  simp_rw [h1]
  exact (Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _).trans (Finset.expect_comm _ _ _)

end Generic

section Core

variable {p : ℕ} [Fact p.Prime] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {ι : Type} [DecidableEq ι] [Fintype ι]
  {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma ind_swap (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    (if A ∧ B then (1 : ℝ) else 0) * (if C ∧ D then 1 else 0) =
      (if A ∧ C then (1 : ℝ) else 0) * (if B ∧ D then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp [hA, hB, hC, hD]

/-- Step A of the proof of `dirAddQuads_core`: from the density hypothesis, `c² ≤ Re S`. -/
lemma biased_lower (hne : Nonempty ι) (c : ℝ) (hc : 0 ≤ c) (D : G₀ × G₀ × G₀ → Prop) [DecidablePred D]
    (β : G₀ × G₀ × G₀ → (∀ i, G i) → ZMod p) (hβ : ∀ t, D t → IsFormOn p Finset.univ (β t))
    (h : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun t : G₀ × G₀ × G₀ =>
      D t ∧ c ≤ (bias p (β t)).re).card : ℝ)) :
    c ^ 2 ≤ (𝔼 t : G₀ × G₀ × G₀, if D t then bias p (β t) else 0).re := by
  have hN : (Fintype.card (G₀ × G₀ × G₀) : ℝ) = (Fintype.card G₀ : ℝ) ^ 3 := by
    simp [Fintype.card_prod]; ring
  have hpos : (0 : ℝ) < (Fintype.card G₀ : ℝ) ^ 3 := by
    have : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
    positivity
  rw [Complex.re_expect]
  have hterm : ∀ t, (if (D t ∧ c ≤ (bias p (β t)).re) then c else 0) ≤
      (if D t then bias p (β t) else 0).re := by
    intro t
    by_cases hDt : D t
    · obtain ⟨b, hb0, hb⟩ := Mil26E.bias_real (Finset.univ_nonempty_iff.2 hne) (hβ t hDt)
      simp only [hDt, true_and, ite_true]
      rw [hb]
      simp only [Complex.ofReal_re]
      split_ifs with h1
      · exact h1
      · exact hb0
    · simp [hDt]
  have h1 : 𝔼 t : G₀ × G₀ × G₀, (if (D t ∧ c ≤ (bias p (β t)).re) then c else 0) ≤
      𝔼 t : G₀ × G₀ × G₀, (if D t then bias p (β t) else 0).re :=
    Finset.expect_le_expect fun t _ => hterm t
  refine le_trans ?_ h1
  rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hN,
    le_div_iff₀ hpos]
  nlinarith

lemma norm_weighted_ep_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ZMod p) : ‖(u : ℂ) * ep p t‖ ≤ 1 := by
  rw [norm_mul, norm_ep, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
  exact hu1

open Classical in
/-- **Corrected form of the display `eq:diraddquadsmultbogaux`** ([Mil26] L1476-L1478), in terms of the four families
`f_i = α̃^{(i)}` after the absorption of `θ, γ` (L1462-L1463): if for at least `c|G_0|³` triples `(x, y, a)` the quadruple
`(x + a, x, y + a, y)` lies in `X₁ × X₂ × X₃ × X₄` and `Re bias(f₁_{x+a} + f₂_x + f₃_{y+a} + f₄_y) ≥ c`, then
`c⁸ ≤ 𝔼_{x,y,a} 1_{X₁}(x+a) 1_{X₁}(x) 1_{X₁}(y+a) 1_{X₁}(y) bias(f₁_{x+a} - f₁_x - f₁_{y+a} + f₁_y)`.
The printed display has all signs `+` (false); the sign pattern `(+,-,-,+)` is the one that two Cauchy-Schwarz rounds
give (`‖𝔼_{a,z} F_a(z) G_a(z)‖² ≤ 𝔼_{a,z} |F_a(z)|²`, expanded with `|F|² = F F̄`, which conjugates the `y`-terms). The
multilinearity hypotheses (forms on all coordinates, `k ≥ 1`) are those of the source; they make every bias a nonnegative real. -/
theorem dirAddQuads_core (hne : Nonempty ι) (c : ℝ) (hc : 0 ≤ c) (X₁ X₂ X₃ X₄ : Finset G₀)
    (f₁ f₂ f₃ f₄ : G₀ → (∀ i, G i) → ZMod p)
    (h₁ : ∀ x ∈ X₁, IsFormOn p Finset.univ (f₁ x)) (h₂ : ∀ x ∈ X₂, IsFormOn p Finset.univ (f₂ x))
    (h₃ : ∀ x ∈ X₃, IsFormOn p Finset.univ (f₃ x)) (h₄ : ∀ x ∈ X₄, IsFormOn p Finset.univ (f₄ x))
    (h : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun t : G₀ × G₀ × G₀ =>
      (t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₂ ∧ t.2.1 + t.2.2 ∈ X₃ ∧ t.2.1 ∈ X₄) ∧
        c ≤ (bias p fun z : ∀ i, G i => f₁ (t.1 + t.2.2) z + f₂ t.1 z + f₃ (t.2.1 + t.2.2) z + f₄ t.2.1 z).re).card : ℝ)) :
    c ^ 8 ≤ (𝔼 t : G₀ × G₀ × G₀, if t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₁ ∧ t.2.1 + t.2.2 ∈ X₁ ∧ t.2.1 ∈ X₁ then
      bias p (fun z : ∀ i, G i => f₁ (t.1 + t.2.2) z - f₁ t.1 z - f₁ (t.2.1 + t.2.2) z + f₁ t.2.1 z) else 0).re := by
  have : Nonempty G₀ := ⟨0⟩
  have : Nonempty (∀ i, G i) := ⟨0⟩
  -- Step A
  have hA := biased_lower hne c hc (fun t => t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₂ ∧ t.2.1 + t.2.2 ∈ X₃ ∧ t.2.1 ∈ X₄)
    (fun t z => f₁ (t.1 + t.2.2) z + f₂ t.1 z + f₃ (t.2.1 + t.2.2) z + f₄ t.2.1 z)
    (fun t ht => Rank.isFormOn_add (Rank.isFormOn_add (Rank.isFormOn_add (h₁ _ ht.1) (h₂ _ ht.2.1))
      (h₃ _ ht.2.2.1)) (h₄ _ ht.2.2.2)) h
  -- weights and phases
  obtain ⟨u1, hu1⟩ : ∃ u1 : G₀ → G₀ → ℝ, ∀ a x, u1 a x = if x + a ∈ X₁ ∧ x ∈ X₂ then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ u3 : G₀ → G₀ → ℝ, ∀ a y, u3 a y = if y + a ∈ X₃ ∧ y ∈ X₄ then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hu1b : ∀ a x, 0 ≤ u1 a x ∧ u1 a x ≤ 1 := by
    intro a x; rw [hu1]; split_ifs <;> norm_num
  have hu3b : ∀ a x, 0 ≤ u3 a x ∧ u3 a x ≤ 1 := by
    intro a x; rw [hu3]; split_ifs <;> norm_num
  obtain ⟨φ, hφ⟩ : ∃ φ : G₀ → G₀ → (∀ i, G i) → ZMod p, ∀ a x z, φ a x z = f₁ (x + a) z + f₂ x z :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : G₀ → G₀ → (∀ i, G i) → ZMod p, ∀ a y z, ψ a y z = f₃ (y + a) z + f₄ y z :=
    ⟨_, fun _ _ _ => rfl⟩
  -- Round 1
  have hpt : ∀ a x y, (if (x + a ∈ X₁ ∧ x ∈ X₂ ∧ y + a ∈ X₃ ∧ y ∈ X₄) then
        bias p (fun z => f₁ (x + a) z + f₂ x z + f₃ (y + a) z + f₄ y z) else 0) =
      ((u1 a x * u3 a y : ℝ) : ℂ) * 𝔼 z, ep p (φ a x z + ψ a y z) := by
    intro a x y
    by_cases hD : (x + a ∈ X₁ ∧ x ∈ X₂) ∧ (y + a ∈ X₃ ∧ y ∈ X₄)
    · have hD' : x + a ∈ X₁ ∧ x ∈ X₂ ∧ y + a ∈ X₃ ∧ y ∈ X₄ := ⟨hD.1.1, hD.1.2, hD.2.1, hD.2.2⟩
      simp [hD', hu1, hu3, bias]
      refine Finset.expect_congr rfl fun z _ => ?_
      rw [hφ, hψ]; congr 1; ring
    · have hD' : ¬ (x + a ∈ X₁ ∧ x ∈ X₂ ∧ y + a ∈ X₃ ∧ y ∈ X₄) := fun h' => hD ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩
      simp only [hD', ↓reduceIte]
      by_cases h1 : x + a ∈ X₁ ∧ x ∈ X₂
      · have h3 : ¬ (y + a ∈ X₃ ∧ y ∈ X₄) := fun h' => hD ⟨h1, h'⟩
        simp [hu3, h3]
      · simp [hu1, h1]
  have hS : (𝔼 t : G₀ × G₀ × G₀, if (t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₂ ∧ t.2.1 + t.2.2 ∈ X₃ ∧ t.2.1 ∈ X₄) then
      bias p (fun z : ∀ i, G i => f₁ (t.1 + t.2.2) z + f₂ t.1 z + f₃ (t.2.1 + t.2.2) z + f₄ t.2.1 z) else 0) =
      𝔼 a, 𝔼 z, (𝔼 x, (u1 a x : ℂ) * ep p (φ a x z)) * (𝔼 y, (u3 a y : ℂ) * ep p (ψ a y z)) := by
    rw [expect_triple, ← two_family u1 u3 φ ψ]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
    exact hpt a x y
  have hG : ∀ a z, ‖𝔼 y, (u3 a y : ℂ) * ep p (ψ a y z)‖ ≤ 1 := by
    intro a z
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    calc 𝔼 y, ‖(u3 a y : ℂ) * ep p (ψ a y z)‖ ≤ 𝔼 y : G₀, (1 : ℝ) :=
          Finset.expect_le_expect fun y _ => norm_weighted_ep_le _ (hu3b a y).1 (hu3b a y).2 _
      _ = 1 := by simp
  have hcs := norm_expect_mul_sq_le (fun a z => 𝔼 x, (u1 a x : ℂ) * ep p (φ a x z))
    (fun a z => 𝔼 y, (u3 a y : ℂ) * ep p (ψ a y z)) hG
  rw [← hS] at hcs
  have hSre : ‖(𝔼 t : G₀ × G₀ × G₀, if (t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₂ ∧ t.2.1 + t.2.2 ∈ X₃ ∧ t.2.1 ∈ X₄) then
      bias p (fun z : ∀ i, G i => f₁ (t.1 + t.2.2) z + f₂ t.1 z + f₃ (t.2.1 + t.2.2) z + f₄ t.2.1 z) else 0)‖ ^ 2 ≥
      c ^ 4 := by
    have h1 := le_trans hA (Complex.re_le_norm _)
    have h2 : (c ^ 2) ^ 2 ≤ ‖(𝔼 t : G₀ × G₀ × G₀, if (t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₂ ∧ t.2.1 + t.2.2 ∈ X₃ ∧ t.2.1 ∈ X₄) then
      bias p (fun z : ∀ i, G i => f₁ (t.1 + t.2.2) z + f₂ t.1 z + f₃ (t.2.1 + t.2.2) z + f₄ t.2.1 z) else 0)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ ≤ _ := h2
  -- the second moment
  have hR := second_moment (p := p) u1 φ
  set R : ℝ := 𝔼 a, 𝔼 z, ‖𝔼 x, (u1 a x : ℂ) * ep p (φ a x z)‖ ^ 2 with hRdef
  have hRge : c ^ 4 ≤ R := le_trans hSre hcs
  -- Round 2
  obtain ⟨w1, hw1⟩ : ∃ w1 : G₀ → G₀ → ℝ, ∀ b v, w1 b v = if v + b ∈ X₁ ∧ v ∈ X₁ then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2 : G₀ → G₀ → ℝ, ∀ b v, w2 b v = if v + b ∈ X₂ ∧ v ∈ X₂ then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hw1b : ∀ b v, 0 ≤ w1 b v ∧ w1 b v ≤ 1 := by
    intro b v; rw [hw1]; split_ifs <;> norm_num
  have hw2b : ∀ b v, 0 ≤ w2 b v ∧ w2 b v ≤ 1 := by
    intro b v; rw [hw2]; split_ifs <;> norm_num
  obtain ⟨φ', hφ'⟩ : ∃ φ' : G₀ → G₀ → (∀ i, G i) → ZMod p, ∀ b v z, φ' b v z = f₁ (v + b) z - f₁ v z :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : G₀ → G₀ → (∀ i, G i) → ZMod p, ∀ b v z, ψ' b v z = f₂ (v + b) z - f₂ v z :=
    ⟨_, fun _ _ _ => rfl⟩
  have hptw : ∀ b v y, ((w1 b v * w2 b y : ℝ) : ℂ) * 𝔼 z, ep p (φ' b v z + ψ' b y z) =
      ((u1 (v - y) (y + b) * u1 (v - y) y : ℝ) : ℂ) *
        𝔼 z, ep p (φ (v - y) (y + b) z - φ (v - y) y z) := by
    intro b v y
    have hx : y + b + (v - y) = v + b := by abel
    have hy : y + (v - y) = v := by abel
    have hw : w1 b v * w2 b y = u1 (v - y) (y + b) * u1 (v - y) y := by
      simp only [hw1, hw2, hu1, hx, hy]
      exact (ind_swap (v + b ∈ X₁) (y + b ∈ X₂) (v ∈ X₁) (y ∈ X₂)).symm
    rw [hw]
    congr 1
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [hφ', hψ', hφ, hφ, hx, hy]
    congr 1; ring
  let e : (G₀ × G₀ × G₀) ≃ (G₀ × G₀ × G₀) :=
    { toFun := fun s => (s.2.1 - s.2.2, s.2.2 + s.1, s.2.2)
      invFun := fun s => (s.2.1 - s.2.2, s.1 + s.2.2, s.2.2)
      left_inv := by rintro ⟨b, v, y⟩; simp
      right_inv := by rintro ⟨a, x, y⟩; simp }
  have hreidx : (𝔼 a, 𝔼 x, 𝔼 y, ((u1 a x * u1 a y : ℝ) : ℂ) * 𝔼 z, ep p (φ a x z - φ a y z)) =
      𝔼 b, 𝔼 v, 𝔼 y, ((w1 b v * w2 b y : ℝ) : ℂ) * 𝔼 z, ep p (φ' b v z + ψ' b y z) := by
    have h1 := expect_triple' (fun a x y => ((u1 a x * u1 a y : ℝ) : ℂ) * 𝔼 z, ep p (φ a x z - φ a y z))
    have h2 := expect_triple' (fun b v y => ((w1 b v * w2 b y : ℝ) : ℂ) * 𝔼 z, ep p (φ' b v z + ψ' b y z))
    rw [← h1, ← h2]
    refine (Fintype.expect_equiv e _ _ fun s => ?_).symm
    obtain ⟨b, v, y⟩ := s
    exact hptw b v y
  have hT2 : ((R : ℝ) : ℂ) = 𝔼 b, 𝔼 z, (𝔼 v, (w1 b v : ℂ) * ep p (φ' b v z)) *
      (𝔼 y, (w2 b y : ℂ) * ep p (ψ' b y z)) := by
    rw [hR, hreidx, two_family]
  have hG2 : ∀ b z, ‖𝔼 y, (w2 b y : ℂ) * ep p (ψ' b y z)‖ ≤ 1 := by
    intro b z
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    calc 𝔼 y, ‖(w2 b y : ℂ) * ep p (ψ' b y z)‖ ≤ 𝔼 y : G₀, (1 : ℝ) :=
          Finset.expect_le_expect fun y _ => norm_weighted_ep_le _ (hw2b b y).1 (hw2b b y).2 _
      _ = 1 := by simp
  have hcs2 := norm_expect_mul_sq_le (fun b z => 𝔼 v, (w1 b v : ℂ) * ep p (φ' b v z))
    (fun b z => 𝔼 y, (w2 b y : ℂ) * ep p (ψ' b y z)) hG2
  rw [← hT2] at hcs2
  have hRnn : 0 ≤ R := le_trans (by positivity) hRge
  have hnorm : ‖((R : ℝ) : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRnn]
  rw [hnorm] at hcs2
  set R2 : ℝ := 𝔼 b, 𝔼 z, ‖𝔼 v, (w1 b v : ℂ) * ep p (φ' b v z)‖ ^ 2 with hR2def
  have hR2 := second_moment (p := p) w1 φ'
  have htarget : (𝔼 t : G₀ × G₀ × G₀, if t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₁ ∧ t.2.1 + t.2.2 ∈ X₁ ∧ t.2.1 ∈ X₁ then
      bias p (fun z : ∀ i, G i => f₁ (t.1 + t.2.2) z - f₁ t.1 z - f₁ (t.2.1 + t.2.2) z + f₁ t.2.1 z) else 0) =
      ((R2 : ℝ) : ℂ) := by
    rw [hR2, expect_triple]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
    by_cases hD : x + a ∈ X₁ ∧ x ∈ X₁ ∧ y + a ∈ X₁ ∧ y ∈ X₁
    · simp only [hD, and_self, ↓reduceIte, hw1, mul_one, Complex.ofReal_one, one_mul, bias, hφ']
      refine Finset.expect_congr rfl fun z _ => ?_
      congr 1; ring
    · simp only [hD, ↓reduceIte]
      by_cases h1 : x + a ∈ X₁ ∧ x ∈ X₁
      · have h2 : ¬ (y + a ∈ X₁ ∧ y ∈ X₁) := fun h' => hD ⟨h1.1, h1.2, h'⟩
        simp [hw1, h2]
      · simp [hw1, h1]
  have hfin : c ^ 8 ≤ R2 := by
    calc c ^ 8 = (c ^ 4) ^ 2 := by ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hRge 2
      _ ≤ R2 := hcs2
  rw [htarget, Complex.ofReal_re]
  exact hfin

open Classical in
/-- **Corrected display `eq:diraddquadsmultbogaux`** ([Mil26] L1476-L1478): the sign pattern is `(+, -, -, +)`, not the
printed all-`+` pattern (which is false). `c⁸ ≤ 𝔼_{x,y,a} 1_X(x+a) 1_X(x) 1_X(y+a) 1_X(y)
bias(α_{x+a} - α_x - α_{y+a} + α_y)` (the right-hand side is read on its real part, as in `Mil26F.Displays`). -/
def DirAddQuadsBoundCorr (p : ℕ) (c : ℝ) (X : Finset G₀) (α : G₀ → (∀ i, G i) → ZMod p) : Prop :=
  c ^ 8 ≤ (𝔼 t : G₀ × G₀ × G₀,
    if t.1 + t.2.2 ∈ X ∧ t.1 ∈ X ∧ t.2.1 + t.2.2 ∈ X ∧ t.2.1 ∈ X then
      bias p (fun z : ∀ i, G i => α (t.1 + t.2.2) z - α t.1 z - α (t.2.1 + t.2.2) z + α t.2.1 z)
    else 0).re

/-- The absorbed first family `α̃^{(1)}_x = α^{(1)}_x + θ^{(3)}_x + γ` ([Mil26] L1462). -/
def absorbedAlpha (α₁ θ₃ : G₀ → (∀ i, G i) → ZMod p) (γ : (∀ i, G i) → ZMod p) (x : G₀) (z : ∀ i, G i) : ZMod p :=
  α₁ x z + θ₃ x z + γ z

open Classical in
/-- **The reduction step of `biasedsystemmm`, corrected** ([Mil26] L1462-L1478): under the hypothesis `BiasedSystemHyp`
(display `eq:biasedsystemeqn`), with `α̃^{(1)} = α^{(1)} + θ^{(3)} + γ`, the corrected display
`DirAddQuadsBoundCorr p c X₁ α̃^{(1)}` holds.

Hypotheses beyond `BiasedSystemHyp`, all part of the source statement: `α^{(i)}_x` (`x ∈ X_i`), `θ^{(1)}, θ^{(2)}, θ^{(3)}` and
`γ` are multilinear forms (`IsFormOn p univ`), `θ^{(3)} : G_{[0,k]} → F_p` is additive in the `G_0` variable
(`θ^{(3)}_{x+a} = θ^{(3)}_x + θ^{(3)}_a`, which is multilinearity in the coordinate `0`; used for the absorption
`θ^{(3)}_a = θ^{(3)}_{x+a} - θ^{(3)}_x`), and `k ≥ 1` (`Nonempty ι`; the source's spaces are `G_1, …, G_k`; for `k = 0` the forms
are constants and their biases are not real, so the argument does not apply). `0 ≤ c`. -/
theorem dirAddQuads_bound_corrected (hne : Nonempty ι) (c : ℝ) (hc : 0 ≤ c) (X₁ X₂ X₃ X₄ : Finset G₀)
    (α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ : G₀ → (∀ i, G i) → ZMod p) (γ : (∀ i, G i) → ZMod p)
    (hα₁ : ∀ x ∈ X₁, IsFormOn p Finset.univ (α₁ x)) (hα₂ : ∀ x ∈ X₂, IsFormOn p Finset.univ (α₂ x))
    (hα₃ : ∀ x ∈ X₃, IsFormOn p Finset.univ (α₃ x)) (hα₄ : ∀ x ∈ X₄, IsFormOn p Finset.univ (α₄ x))
    (hθ₁ : ∀ x, IsFormOn p Finset.univ (θ₁ x)) (hθ₂ : ∀ x, IsFormOn p Finset.univ (θ₂ x))
    (hθ₃ : ∀ x, IsFormOn p Finset.univ (θ₃ x)) (hθ₃add : ∀ x a z, θ₃ (x + a) z = θ₃ x z + θ₃ a z)
    (hγ : IsFormOn p Finset.univ γ)
    (h : BiasedSystemHyp p c X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ) :
    DirAddQuadsBoundCorr p c X₁ (absorbedAlpha α₁ θ₃ γ) := by
  refine dirAddQuads_core hne c hc X₁ X₂ X₃ X₄ (absorbedAlpha α₁ θ₃ γ) (fun x z => α₂ x z + θ₁ x z - θ₃ x z) α₃
    (fun x z => α₄ x z + θ₂ x z)
    (fun x hx => Rank.isFormOn_add (Rank.isFormOn_add (hα₁ x hx) (hθ₃ x)) hγ)
    (fun x hx => Rank.isFormOn_sub (Rank.isFormOn_add (hα₂ x hx) (hθ₁ x)) (hθ₃ x)) hα₃
    (fun x hx => Rank.isFormOn_add (hα₄ x hx) (hθ₂ x)) ?_
  refine le_trans h (Nat.cast_le.2 (Finset.card_le_card ?_))
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  obtain ⟨hD, hb⟩ := ht
  refine ⟨hD, ?_⟩
  have : (fun z : ∀ i, G i => absorbedAlpha α₁ θ₃ γ (t.1 + t.2.2) z + (α₂ t.1 z + θ₁ t.1 z - θ₃ t.1 z) +
      α₃ (t.2.1 + t.2.2) z + (α₄ t.2.1 z + θ₂ t.2.1 z)) =
      (fun z : ∀ i, G i => α₁ (t.1 + t.2.2) z + α₂ t.1 z + α₃ (t.2.1 + t.2.2) z + α₄ t.2.1 z +
        θ₁ t.1 z + θ₂ t.2.1 z + θ₃ t.2.2 z + γ z) := by
    funext z
    simp only [absorbedAlpha, hθ₃add t.1 t.2.2 z]
    ring
  rw [this]
  exact hb

end Core

end RestrictedAPInverse.Mil26F
