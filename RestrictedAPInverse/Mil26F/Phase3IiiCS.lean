module

public import RestrictedAPInverse.Mil26F.Phase3IiiFam
public import RestrictedAPInverse.Mil26F.Phase3Pair
public import RestrictedAPInverse.Mil26F.Displays
public import RestrictedAPInverse.Mil26F.Phase3Core

/-!
# [Mil26] §7, the biased structure claim, (iii) case: the abstract core

The abstract form of the two Cauchy-Schwarz steps, free of the data of Proposition `inductivemlbogstep`; [Mil26] L1561-L1563
("Two applications of the Cauchy-Schwarz inequality allow us to obtain the desired conclusion").

* `cplxEnergy_eq`: the energy identity `𝔼_{z,z',h} u(z) ū(z+h) ū(z') u(z'+h) = 𝔼_{a,x,y} u(x+a) ū(x) ū(y+a) u(y)`
  (`z = x + a`, `z' = y + a`, `h = -a`);
* `iiiCs4`: for the four kinds of the distinguished point, `‖𝔼_{a,x,y} U₀(x+a) U₁(x) U₂(y+a) U₃(y) K(a)‖⁴ ≤ Re (energy of
  U_s)` (`lemma_cs`, `lemma_cs_mirror`, and the exchange of `x` and `y`);
* `abstract_cs` (with `0 ≤ c`, the indicator in the product form `∏_ρ 1_{X_ρ}(v_ρ(q))`, `X_{ρ₀} = X₁`): with the roles
  `ρ = (i, kind)`, the points `rolePt q ρ`, phases `φ_ρ(v; w)` and `family_split` for the distinguished index,
  `c ≤ Re 𝔼_q |G₀| 1[Σ(-1)^i a_i = 0] ∏_ρ 1_{X_ρ}(v_ρ(q)) 𝔼_w ω(Σ_ρ φ_ρ(v_ρ(q); w))` gives a frozen point `t` with
  `c⁴ ≤ 𝔼_{a,x,y} 1_{X₁}^{⊗4} Re bias(β_{x+a} - β_x - β_{y+a} + β_y)`, `β_v(u) = φ_{ρ₀}(v; (u, t))`. The Jensen step
  is `GM.pow_expect_le_expect_pow`.
* `bsh_of_quad`: such a bound gives `BiasedSystemHyp p (c/2) X₁ X₁ X₁ X₁ β (-β) (-β) β 0 0 0 0`
  (the triple order `(a, x, y)` becomes `(x, y, a)`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Energy

variable {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀]

/-- The four points `(x + a, x, y + a, y)` of the triple `t = (a, x, y)`. -/
def iiiXs (t : G₀ × G₀ × G₀) : Fin 4 → G₀ := ![t.2.1 + t.1, t.2.1, t.2.2 + t.1, t.2.2]

/-- The change of variables `(a, x, y) ↦ (z, z', h) = (x + a, y + a, -a)`. -/
def iiiEnergyEquiv : G₀ × G₀ × G₀ ≃ G₀ × G₀ × G₀ where
  toFun s := (s.2.1 + s.1, s.2.2 + s.1, -s.1)
  invFun e := (-e.2.2, e.1 + e.2.2, e.2.1 + e.2.2)
  left_inv s := by obtain ⟨a, x, y⟩ := s; simp
  right_inv e := by obtain ⟨z, z', h⟩ := e; simp

/-- **The energy identity**: `𝔼_{z,z',h} u(z) ū(z+h) ū(z') u(z'+h) = 𝔼_{a,x,y} u(x+a) ū(x) ū(y+a) u(y)`
(`z = x + a`, `z' = y + a`, `h = -a`). -/
lemma cplxEnergy_eq (u : G₀ → ℂ) :
    cplxEnergy u = 𝔼 s : G₀ × G₀ × G₀,
      u (s.2.1 + s.1) * conj (u s.2.1) * conj (u (s.2.2 + s.1)) * u s.2.2 := by
  unfold cplxEnergy
  rw [← expect_triple' (fun z z' h => u z * conj (u (z + h)) * conj (u z') * u (z' + h))]
  refine (Fintype.expect_equiv iiiEnergyEquiv _ _ fun s => ?_).symm
  simp [iiiEnergyEquiv]

lemma iiiExpectForm (U0 U1 U2 U3 K : G₀ → ℂ) :
    𝔼 t : G₀ × G₀ × G₀, (U0 (t.2.1 + t.1) * U1 t.2.1 * U2 (t.2.2 + t.1) * U3 t.2.2) * K t.1 =
      𝔼 z, 𝔼 x, U0 z * U1 x * (K (z - x) * 𝔼 y, U2 (y + (z - x)) * U3 y) := by
  rw [expect_triple' (fun a x y => (U0 (x + a) * U1 x * U2 (y + a) * U3 y) * K a), Finset.expect_comm,
    Finset.expect_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun z x => U0 z * U1 x * (K (z - x) * 𝔼 y, U2 (y + (z - x)) * U3 y))]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← expect_add_left x (fun z => U0 z * U1 x * (K (z - x) * 𝔼 y, U2 (y + (z - x)) * U3 y))]
  refine Finset.expect_congr rfl fun a _ => ?_
  simp only [add_sub_cancel_left]
  rw [Finset.mul_expect, Finset.mul_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  ring

lemma iiiCs4First (U0 U1 U2 U3 K : G₀ → ℂ) (h0 : ∀ v, ‖U0 v‖ ≤ 1) (h1 : ∀ v, ‖U1 v‖ ≤ 1)
    (h2 : ∀ v, ‖U2 v‖ ≤ 1) (h3 : ∀ v, ‖U3 v‖ ≤ 1) (hK : ∀ v, ‖K v‖ ≤ 1) :
    ‖𝔼 t : G₀ × G₀ × G₀, (U0 (t.2.1 + t.1) * U1 t.2.1 * U2 (t.2.2 + t.1) * U3 t.2.2) * K t.1‖ ^ 4 ≤
        (cplxEnergy U0).re ∧
      ‖𝔼 t : G₀ × G₀ × G₀, (U0 (t.2.1 + t.1) * U1 t.2.1 * U2 (t.2.2 + t.1) * U3 t.2.2) * K t.1‖ ^ 4 ≤
        (cplxEnergy U1).re := by
  rw [iiiExpectForm]
  have hW : ∀ a, ‖K a * 𝔼 y, U2 (y + a) * U3 y‖ ≤ 1 := fun a => by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_expect_le_one _ fun y => ?_)).trans (hK a)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h2 _)).trans (h3 _)
  exact ⟨lemma_cs U0 U1 (fun a => K a * 𝔼 y, U2 (y + a) * U3 y) h1 hW,
    lemma_cs_mirror U0 U1 (fun a => K a * 𝔼 y, U2 (y + a) * U3 y) h0 hW⟩

lemma iiiSwapXY (f : G₀ → G₀ → G₀ → ℂ) :
    𝔼 t : G₀ × G₀ × G₀, f t.1 t.2.1 t.2.2 = 𝔼 t : G₀ × G₀ × G₀, f t.1 t.2.2 t.2.1 := by
  rw [expect_triple' (fun a x y => f a x y), expect_triple' (fun a x y => f a y x)]
  refine Finset.expect_congr rfl fun a _ => ?_
  exact Finset.expect_comm _ _ _

lemma iiiCs4 (U : Fin 4 → G₀ → ℂ) (hU : ∀ j v, ‖U j v‖ ≤ 1) (K : G₀ → ℂ) (hK : ∀ v, ‖K v‖ ≤ 1) (s0 : Fin 4) :
    ‖𝔼 t : G₀ × G₀ × G₀, (∏ s : Fin 4, U s (iiiXs t s)) * K t.1‖ ^ 4 ≤ (cplxEnergy (U s0)).re := by
  have e1 : 𝔼 t : G₀ × G₀ × G₀, (∏ s : Fin 4, U s (iiiXs t s)) * K t.1 =
      𝔼 t : G₀ × G₀ × G₀, (U 0 (t.2.1 + t.1) * U 1 t.2.1 * U 2 (t.2.2 + t.1) * U 3 t.2.2) * K t.1 := by
    refine Finset.expect_congr rfl fun t _ => ?_
    simp [Fin.prod_univ_four, iiiXs]
  have e2 : 𝔼 t : G₀ × G₀ × G₀, (U 0 (t.2.1 + t.1) * U 1 t.2.1 * U 2 (t.2.2 + t.1) * U 3 t.2.2) * K t.1 =
      𝔼 t : G₀ × G₀ × G₀, (U 2 (t.2.1 + t.1) * U 3 t.2.1 * U 0 (t.2.2 + t.1) * U 1 t.2.2) * K t.1 := by
    rw [iiiSwapXY (fun a x y => (U 0 (x + a) * U 1 x * U 2 (y + a) * U 3 y) * K a)]
    refine Finset.expect_congr rfl fun t _ => ?_
    ring
  rw [e1]
  fin_cases s0
  · exact (iiiCs4First (U 0) (U 1) (U 2) (U 3) K (hU 0) (hU 1) (hU 2) (hU 3) hK).1
  · exact (iiiCs4First (U 0) (U 1) (U 2) (U 3) K (hU 0) (hU 1) (hU 2) (hU 3) hK).2
  · rw [e2]
    exact (iiiCs4First (U 2) (U 3) (U 0) (U 1) K (hU 2) (hU 3) (hU 0) (hU 1) hK).1
  · rw [e2]
    exact (iiiCs4First (U 2) (U 3) (U 0) (U 1) K (hU 2) (hU 3) (hU 0) (hU 1) hK).2

end Energy

section Abstract

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {n : ℕ}

/-- The point `v_ρ(q)` of the role `ρ = (i, kind)` in the tuple `q = (a_i, x_i, y_i)_i`:
`x_i + a_i, x_i, y_i + a_i, y_i` for the kinds `0, 1, 2, 3`. -/
def rolePt (q : Fin n → G₀ × G₀ × G₀) (ρ : Fin n × Fin 4) : G₀ := iiiXs (q ρ.1) ρ.2

open Classical in
/-- The set `X_ρ` of admissible points of the role `ρ`: `X₁` for the distinguished role `ρ₀`, `X` otherwise. -/
def roleSet (ρ0 : Fin n × Fin 4) (X X₁ : Finset G₀) (ρ : Fin n × Fin 4) : Finset G₀ :=
  if ρ = ρ0 then X₁ else X

lemma iiiEpQuad (a b c d : ZMod p) :
    ep p a * ep p (-b) * ep p (-c) * ep p d = ep p (a - b - c + d) := by
  simp only [← ep_add]
  congr 1
  ring

open Classical in
/-- **The abstract core of the (iii) case** For roles
`ρ = (i, kind)` with phases `φ_ρ(v; w)`, a distinguished role `ρ₀` with admissible set `X₁` (the others `X`), and
`0 ≤ c ≤ Re 𝔼_q |G₀| 1[Σ (-1)^i a_i = 0] ∏_ρ 1_{X_ρ}(v_ρ(q)) 𝔼_w ω(Σ_ρ φ_ρ(v_ρ(q); w))`, there is a frozen point `t`
with `c⁴ ≤ 𝔼_{a,x,y} 1_{X₁}(x+a) 1_{X₁}(x) 1_{X₁}(y+a) 1_{X₁}(y) Re bias(β_{x+a} - β_x - β_{y+a} + β_y)`, where
`β_v(u) = φ_{ρ₀}(v; (u, t))` (the coordinates in `I` are `u`, the others frozen at `t`). -/
theorem abstract_cs (hn : 2 ≤ n) (ρ0 : Fin n × Fin 4) (X X₁ : Finset G₀)
    (φ : Fin n × Fin 4 → G₀ → (∀ i, G i) → ZMod p) (c : ℝ) (hc0 : 0 ≤ c) (I : Finset ι)
    (hc : c ≤ (𝔼 q : Fin n → G₀ × G₀ × G₀,
        (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
        (∏ ρ, if rolePt q ρ ∈ roleSet ρ0 X X₁ ρ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ ρ, φ ρ (rolePt q ρ) w)).re) :
    ∃ t : ∀ i, G i, c ^ 4 ≤ 𝔼 s : G₀ × G₀ × G₀,
      (if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
        (bias p (fun u : ∀ i : I, G i =>
          φ ρ0 (s.2.1 + s.1) (sliceI I t u) - φ ρ0 s.2.1 (sliceI I t u) -
            φ ρ0 (s.2.2 + s.1) (sliceI I t u) + φ ρ0 s.2.2 (sliceI I t u))).re else 0) := by
  set u : (∀ i, G i) → Fin n × Fin 4 → G₀ → ℂ := fun w ρ v =>
    (if v ∈ roleSet ρ0 X X₁ ρ then (1 : ℂ) else 0) * ep p (φ ρ v w) with hu
  have hu1 : ∀ w ρ v, ‖u w ρ v‖ ≤ 1 := by
    intro w ρ v
    simp only [hu, norm_mul, norm_ep, mul_one]
    split_ifs <;> simp
  have hpt : ∀ q : Fin n → G₀ × G₀ × G₀,
      (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
        (∏ ρ, if rolePt q ρ ∈ roleSet ρ0 X X₁ ρ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ ρ, φ ρ (rolePt q ρ) w) =
      𝔼 w : ∀ i, G i, (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
        ∏ i, ∏ s : Fin 4, u w (i, s) (iiiXs (q i) s) := by
    intro q
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun w _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Fintype.prod_prod_type (fun ρ => u w ρ (iiiXs (q ρ.1) ρ.2))]
    simp only [hu, Finset.prod_mul_distrib, GM.prod_ep]
    rfl
  have hF : ∀ w (i : Fin n) (t : G₀ × G₀ × G₀), ‖∏ s : Fin 4, u w (i, s) (iiiXs t s)‖ ≤ 1 := by
    intro w i t
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => hu1 _ _ _
  choose K hK1 hK2 using fun w => family_split ρ0.1 hn (fun i t => ∏ s : Fin 4, u w (i, s) (iiiXs t s)) (hF w)
  have hstep : ∀ w : ∀ i, G i, ‖𝔼 q : Fin n → G₀ × G₀ × G₀,
      (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
        ∏ i, ∏ s : Fin 4, u w (i, s) (iiiXs (q i) s)‖ ^ 4 ≤ (cplxEnergy (u w ρ0)).re := by
    intro w
    rw [hK2 w]
    have := iiiCs4 (fun s => u w (ρ0.1, s)) (fun s v => hu1 _ _ _) (K w) (hK1 w) ρ0.2
    simpa using this
  have h1 : c ≤ 𝔼 w : ∀ i, G i, ‖𝔼 q : Fin n → G₀ × G₀ × G₀,
      (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
        ∏ i, ∏ s : Fin 4, u w (i, s) (iiiXs (q i) s)‖ := by
    refine hc.trans ((Complex.re_le_norm _).trans ?_)
    rw [Finset.expect_congr rfl (fun q _ => hpt q), Finset.expect_comm]
    exact RCLike.norm_expect_le (K := ℂ)
  have h2 : c ^ 4 ≤ 𝔼 w : ∀ i, G i, (cplxEnergy (u w ρ0)).re := by
    calc c ^ 4 ≤ (𝔼 w : ∀ i, G i, ‖𝔼 q : Fin n → G₀ × G₀ × G₀,
          (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
            ∏ i, ∏ s : Fin 4, u w (i, s) (iiiXs (q i) s)‖) ^ 4 := pow_le_pow_left₀ hc0 h1 4
      _ ≤ 𝔼 w : ∀ i, G i, ‖𝔼 q : Fin n → G₀ × G₀ × G₀,
          (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
            ∏ i, ∏ s : Fin 4, u w (i, s) (iiiXs (q i) s)‖ ^ 4 :=
          GM.pow_expect_le_expect_pow _ (fun _ => norm_nonneg _) 4
      _ ≤ _ := Finset.expect_le_expect fun w _ => hstep w
  -- the energy as a bias average
  have hE : ∀ (s : G₀ × G₀ × G₀) (w : ∀ i, G i),
      u w ρ0 (s.2.1 + s.1) * conj (u w ρ0 s.2.1) * conj (u w ρ0 (s.2.2 + s.1)) * u w ρ0 s.2.2 =
        if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
          ep p (φ ρ0 (s.2.1 + s.1) w - φ ρ0 s.2.1 w - φ ρ0 (s.2.2 + s.1) w + φ ρ0 s.2.2 w) else 0 := by
    intro s w
    simp only [hu, roleSet, ite_true, map_mul, conj_ep, apply_ite conj, map_one, map_zero]
    by_cases h1 : s.2.1 + s.1 ∈ X₁ <;> by_cases h2 : s.2.1 ∈ X₁ <;> by_cases h3 : s.2.2 + s.1 ∈ X₁ <;>
      by_cases h4 : s.2.2 ∈ X₁ <;> simp [h1, h2, h3, h4, iiiEpQuad]
  have h3 : 𝔼 w : ∀ i, G i, (cplxEnergy (u w ρ0)).re = 𝔼 t : ∀ i, G i, 𝔼 s : G₀ × G₀ × G₀,
      (if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
        (bias p (fun u : ∀ i : I, G i =>
          φ ρ0 (s.2.1 + s.1) (sliceI I t u) - φ ρ0 s.2.1 (sliceI I t u) -
            φ ρ0 (s.2.2 + s.1) (sliceI I t u) + φ ρ0 s.2.2 (sliceI I t u))).re else 0) := by
    simp only [cplxEnergy_eq, Complex.re_expect]
    refine (Finset.expect_comm _ _ _).trans (Eq.trans ?_ (Finset.expect_comm _ _ _))
    refine Finset.expect_congr rfl fun s _ => ?_
    simp only [hE]
    split_ifs with hs
    · rw [← Complex.re_expect, expect_eq_expect_sliceI I (fun x => ep p (φ ρ0 (s.2.1 + s.1) x - φ ρ0 s.2.1 x -
        φ ρ0 (s.2.2 + s.1) x + φ ρ0 s.2.2 x)), Complex.re_expect]
      rfl
    · simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty (h2.trans_eq h3)
  exact ⟨t, ht⟩

end Abstract

section Bridge

variable {p : ℕ} [Fact p.Prime] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]

open Classical in
/-- Counting: `g ≤ 1` with mean `≥ e ≥ 0` is `≥ e/2` on at least `(e/2)|A|` points. -/
lemma iiiCountGe {A : Type*} [Fintype A] (g : A → ℝ) (hg : ∀ a, g a ≤ 1) (e : ℝ) (he : 0 ≤ e) (hm : e ≤ 𝔼 a, g a) :
    (e / 2) * Fintype.card A ≤ ((Finset.univ.filter fun a => e / 2 ≤ g a).card : ℝ) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : e * Fintype.card A ≤ ∑ a, g a := by
    rw [Finset.expect_eq_sum_div_card, le_div_iff₀ (by simpa using hcard)] at hm
    simpa using hm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => e / 2 ≤ g a)] at h1
  have h2 : ∑ a ∈ Finset.univ.filter (fun a => e / 2 ≤ g a), g a ≤
      ((Finset.univ.filter fun a => e / 2 ≤ g a).card : ℝ) := by
    calc _ ≤ ∑ a ∈ Finset.univ.filter (fun a => e / 2 ≤ g a), (1 : ℝ) := Finset.sum_le_sum fun a _ => hg a
      _ = _ := by simp
  have h3 : ∑ a ∈ Finset.univ.filter (fun a => ¬ e / 2 ≤ g a), g a ≤ (e / 2) * Fintype.card A := by
    calc _ ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ e / 2 ≤ g a), (e / 2) :=
          Finset.sum_le_sum fun a ha => (not_le.1 (Finset.mem_filter.1 ha).2).le
      _ = (e / 2) * (Finset.univ.filter (fun a => ¬ e / 2 ≤ g a)).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (e / 2) * Fintype.card A := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast Finset.card_le_univ _
  linarith

/-- The change of the order of the triple: `(x, y, a) ↦ (a, x, y)`. -/
def iiiTripleEquiv : G₀ × G₀ × G₀ ≃ G₀ × G₀ × G₀ where
  toFun t := (t.2.2, t.1, t.2.1)
  invFun s := (s.2.1, s.2.2, s.1)
  left_inv t := by obtain ⟨x, y, a⟩ := t; rfl
  right_inv s := by obtain ⟨a, x, y⟩ := s; rfl

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **From the energy bound to `BiasedSystemHyp`**: if
`c ≤ 𝔼_{a,x,y} 1_{X₁}^{⊗ 4} Re bias(β_{x+a} - β_x - β_{y+a} + β_y)` with `0 < c`, then `BiasedSystemHyp p (c/2)` holds
for `X₁, X₁, X₁, X₁`, the forms `(β, -β, -β, β)` and `θ = γ = 0`. -/
theorem bsh_of_quad (c : ℝ) (hc : 0 < c) (X₁ : Finset G₀) (β : G₀ → (∀ i, G i) → ZMod p)
    (h : c ≤ 𝔼 s : G₀ × G₀ × G₀,
      (if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
        (bias p (fun u : ∀ i, G i => β (s.2.1 + s.1) u - β s.2.1 u - β (s.2.2 + s.1) u + β s.2.2 u)).re
      else 0)) :
    BiasedSystemHyp p (c / 2) X₁ X₁ X₁ X₁ β (fun v u => - β v u) (fun v u => - β v u) β
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) := by
  set g : G₀ × G₀ × G₀ → ℝ := fun s =>
    (if s.2.1 + s.1 ∈ X₁ ∧ s.2.1 ∈ X₁ ∧ s.2.2 + s.1 ∈ X₁ ∧ s.2.2 ∈ X₁ then
        (bias p (fun u : ∀ i, G i => β (s.2.1 + s.1) u - β s.2.1 u - β (s.2.2 + s.1) u + β s.2.2 u)).re
      else 0) with hg
  have hg1 : ∀ s, g s ≤ 1 := by
    intro s
    simp only [hg]
    split_ifs
    · exact (Complex.re_le_norm _).trans (norm_bias_le_one _)
    · exact zero_le_one
  have hm : c ≤ 𝔼 t : G₀ × G₀ × G₀, g (iiiTripleEquiv t) := by
    rw [Fintype.expect_equiv iiiTripleEquiv (fun t => g (iiiTripleEquiv t)) g (fun _ => rfl)]
    exact h
  have := iiiCountGe (fun t => g (iiiTripleEquiv t)) (fun t => hg1 _) c hc.le hm
  unfold BiasedSystemHyp
  have hcardG : (Fintype.card (G₀ × G₀ × G₀) : ℝ) = (Fintype.card G₀ : ℝ) ^ 3 := by
    simp only [Fintype.card_prod]; push_cast; ring
  rw [hcardG] at this
  refine this.trans (Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_))
  rw [Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have h1 := ht.2
  simp only [hg, iiiTripleEquiv, Equiv.coe_fn_mk] at h1
  by_cases hcond : t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₁ ∧ t.2.1 + t.2.2 ∈ X₁ ∧ t.2.1 ∈ X₁
  · simp only [hcond, and_self, ↓reduceIte] at h1
    refine ⟨hcond, ?_⟩
    convert h1 using 3
    funext z
    ring
  · simp only [hcond, ↓reduceIte] at h1
    linarith

end Bridge

end RestrictedAPInverse.Mil26F
