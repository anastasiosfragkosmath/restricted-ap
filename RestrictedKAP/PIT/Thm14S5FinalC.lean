module

public import RestrictedKAP.PIT.Thm14S5FinalB

/-!
# (S5) at arity four, §6 of `Thm14S5.lean`: the assembly, part C (the chain of the stages)

* `init_tab`, `exists_S0`: the table and the state after (S4) for given lists of anchors (the
  rows are chosen from the lists alone: a label has a row iff a row with the bounds of
  `init_state` exists).
* `Reach 𝔗 L ω β R₁ W₀ e₀ 𝒰 N j`: after `j` shifts there is a decoder from the transcripts
  `Fin N → Λ` to states with the family `𝒰` such that for every subspace `𝒦` of labels with a
  row there is a transcript in `𝒦` with cap `3^j R₁`, weight `≤ W₀ + 3^j R₁ ω²`, fixed cost
  `≤ (n_β + 3) 3^j R₁` and mean cost `≤ κ^j e₀ + j κ^j 3^j R₁ Q`.
* `reach_base` (from `init_state`), `reach_step` (one step), `reach_nine` (the nine shifts of
  §2 of `Thm14S5.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5.Final
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S4 RestrictedKAP.PIT.Thm14.S5.Transfer RestrictedKAP.PIT.Thm14.S5
open RestrictedKAP.PIT.Thm14.S5.Init

/-! ### Small lemmas -/

theorem le_of_cdim_eq_zero {F E : Type} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {V A : Submodule F E} (h : cdim V A = 0) : V ≤ A := by
  have h1 := cdim_add V A
  rw [h, zero_add] at h1
  have h2 : A ⊓ V = V := Submodule.eq_of_le_of_finrank_eq inf_le_right h1
  exact inf_eq_right.1 h2

theorem cd4_self {F : Type} [Field F] {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1]
    [FiniteDimensional F X1] [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
    [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3] [AddCommGroup X4] [Module F X4]
    [FiniteDimensional F X4] (X : Box4 F X1 X2 X3 X4) : cd4 X X = 0 := by
  simp [cd4, cdim_of_le]

theorem budget_lin (p t n : ℕ) : budget p t n = t * budget p 1 n := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    simp only [budget]
    rw [ih]
    ring

theorem ofFn_getD {α : Type} [Zero α] {l : List α} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun k : Fin n => l.getD k.1 0) = l := by
  subst h
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  simp [List.getD_eq_getElem?_getD, h2]

/-- The largest `r` with `(2p - 1)^n r ≤ p^n R₀`. -/
def rstar (p n R₀ : ℕ) : ℕ := p ^ n * R₀ / (2 * p - 1) ^ n

/-- The numerical core of one step of the mean recursion. -/
theorem mean_arith {κ D β Lf nb ρ e₀ c s s' cY : ℝ} {j : ℕ} (hκ : 1 ≤ κ) (hD : 0 ≤ D)
    (hβ : 0 ≤ β) (hLf : 0 < Lf) (hnb : 0 ≤ nb) (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hcY : cY ≤ (nb + 3) * ρ)
    (hs : s ≤ c * (κ ^ j * e₀ + j * κ ^ j * ρ * (β + D * (nb + 15) / Lf)))
    (hs' : s' ≤ κ * s + c * (β * ρ + D * ((cY + 12 * ρ) / Lf))) :
    s' ≤ c * (κ ^ (j + 1) * e₀ +
      ((j + 1 : ℕ) : ℝ) * κ ^ (j + 1) * (3 * ρ) * (β + D * (nb + 15) / Lf)) := by
  set Q : ℝ := β + D * (nb + 15) / Lf with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hP1 : 1 ≤ κ ^ j := one_le_pow₀ hκ
  have hκ0 : 0 ≤ κ := by linarith
  have h1 : β * ρ + D * ((cY + 12 * ρ) / Lf) ≤ ρ * Q := by
    have e : ρ * Q = β * ρ + D * (((nb + 3) * ρ + 12 * ρ) / Lf) := by
      rw [hQ]; field_simp; ring
    rw [e]
    have : (cY + 12 * ρ) / Lf ≤ ((nb + 3) * ρ + 12 * ρ) / Lf :=
      div_le_div_of_nonneg_right (by linarith) hLf.le
    have := mul_le_mul_of_nonneg_left this hD
    linarith
  have h2 : κ * s ≤ κ * (c * (κ ^ j * e₀ + j * κ ^ j * ρ * Q)) :=
    mul_le_mul_of_nonneg_left hs hκ0
  have h3 : c * (β * ρ + D * ((cY + 12 * ρ) / Lf)) ≤ c * (ρ * Q) :=
    mul_le_mul_of_nonneg_left h1 hc
  have hx : 0 ≤ ρ * Q := mul_nonneg hρ hQ0
  have hy : ρ * Q ≤ κ * κ ^ j * (ρ * Q) := by
    have : 1 ≤ κ * κ ^ j := by nlinarith
    nlinarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h4 : (j : ℝ) * (κ * κ ^ j * (ρ * Q)) + ρ * Q ≤
      ((j : ℝ) + 1) * (κ * κ ^ j * (3 * (ρ * Q))) := by
    have hy0 : 0 ≤ κ * κ ^ j * (ρ * Q) := le_trans hx hy
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hc
  have e1 : κ ^ (j + 1) = κ * κ ^ j := by rw [pow_succ]; ring
  rw [e1]
  push_cast
  calc s' ≤ κ * s + c * (β * ρ + D * ((cY + 12 * ρ) / Lf)) := hs'
    _ ≤ κ * (c * (κ ^ j * e₀ + j * κ ^ j * ρ * Q)) + c * (ρ * Q) := by linarith
    _ = c * (κ * κ ^ j * e₀) + c * ((j : ℝ) * (κ * κ ^ j * (ρ * Q)) + ρ * Q) := by ring
    _ ≤ c * (κ * κ ^ j * e₀) + c * (((j : ℝ) + 1) * (κ * κ ^ j * (3 * (ρ * Q)))) := by linarith
    _ = _ := by ring

section Chain

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {T : Λ → (∀ i, G i) → ZMod p} {R₀ : ℕ}

local notation "B4" => Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)

/-- The rows of the state after (S4) for given lists of anchors. -/
def InitRow (𝔗 : Tab4 J₀ φ₀ T R₀) (n R₁ r : ℕ) (l2 l3 l4 : List Λ) (h : Λ) : Prop :=
  ∃ (N : B4) (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
    (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (E : G 0 → G 1 → G 2 → G 3 → ZMod p)
    (k2 k3 k4 : ℕ), N.le (toBox4 (yBox J₀ φ₀)) ∧ cd4 (toBox4 (yBox J₀ φ₀)) N ≤ R₁ ∧
      (k2 ≤ r ∧ k3 ≤ r ∧ k4 ≤ r) ∧ BB E k2 k3 k4 ∧
      CoefL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) c ∧
      TernL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) θ ∧
      Holds (tenOf (T h)) c θ E (topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) N
        (toBox4 (yBox J₀ φ₀)) U0

/-- **The table after (S4)** for given lists of anchors. -/
theorem init_tab (𝔗 : Tab4 J₀ φ₀ T R₀) (n R₁ r : ℕ) (l2 l3 l4 : List Λ) :
    ∃ 𝔗₀ : Tab5 (fun h => tenOf (T h)) (CoefL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4))
        (TernL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4)) U0 (toBox4 (yBox J₀ φ₀)) R₁,
      (∀ h, 𝔗₀.has h ↔ InitRow 𝔗 n R₁ r l2 l3 l4 h) ∧
      ∀ h, 𝔗₀.has h → 𝔗₀.N h = topBox (ZMod p) (G 0) (G 1) (G 2) (G 3) ∧
        cd4 (toBox4 (yBox J₀ φ₀)) (𝔗₀.K h) ≤ R₁ ∧ 𝔗₀.k2 h + 𝔗₀.k3 h + 𝔗₀.k4 h ≤ 3 * r := by
  classical
  haveI : Nonempty B4 := ⟨⟨⊤, ⊤, ⊤, ⊤⟩⟩
  haveI : Nonempty (Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
  haveI : Nonempty (Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) := ⟨⟨0, 0, 0, 0⟩⟩
  have key : ∀ h, InitRow 𝔗 n R₁ r l2 l3 l4 h → ∃ (N : B4)
      (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
      (E : G 0 → G 1 → G 2 → G 3 → ZMod p) (k2 k3 k4 : ℕ), N.le (toBox4 (yBox J₀ φ₀)) ∧
      cd4 (toBox4 (yBox J₀ φ₀)) N ≤ R₁ ∧ (k2 ≤ r ∧ k3 ≤ r ∧ k4 ≤ r) ∧ BB E k2 k3 k4 ∧
      CoefL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) c ∧
      TernL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) θ ∧
      Holds (tenOf (T h)) c θ E (topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) N
        (toBox4 (yBox J₀ φ₀)) U0 := fun h hh => hh
  choose! Nf cf θf Ef k2f k3f k4f a1 a2 a3 a4 a5 a6 a7 using key
  refine ⟨{ has := InitRow 𝔗 n R₁ r l2 l3 l4, c := cf, θ := θf, E := Ef
            N := fun _ => topBox (ZMod p) (G 0) (G 1) (G 2) (G 3), K := Nf
            k2 := k2f, k3 := k3f, k4 := k4f, hc := a5, hθ := a6, hE := a4, row := a7
            hK := fun h hh => by
              have := a2 h hh
              unfold cd4 at this
              exact ⟨by omega, by omega, by omega, by omega⟩ },
    fun h => Iff.rfl, fun h hh => ⟨rfl, a2 h hh, ?_⟩⟩
  have := a3 h hh
  show k2f h + k3f h + k4f h ≤ 3 * r
  omega

variable {L ω β : ℝ}

/-- **The state after (S4) and the regularization** for given lists of anchors. -/
theorem exists_S0 (hP : ProperFactors p J₀ φ₀) (hL : 0 ≤ L) (hreg : RegOK p 4 L ω)
    (𝔗 : Tab4 J₀ φ₀ T R₀) (n R₁ r : ℕ) (l2 l3 l4 : List Λ) :
    ∃ S : St T J₀ φ₀ L U0, S.R = R₁ ∧ (∀ h, S.tab.has h ↔ InitRow 𝔗 n R₁ r l2 l3 l4 h) ∧
      (∀ h, S.tab.has h → S.tab.cost h ≤ 3 * r) ∧
      wlen ω S.J ≤ wlen ω J₀ + (6 * n * R₀ : ℕ) * ω ∧ S.cY = 0 := by
  obtain ⟨𝔗₀, hhas, hrow⟩ := init_tab 𝔗 n R₁ r l2 l3 l4
  obtain ⟨S, e1, e2, e3, e4, e5⟩ := St.ofTab (J₀ := J₀) (φ₀ := φ₀) hL hreg
    (proper_init hP (n := n) 𝔗 l2 l3 l4) (genLE_init 𝔗 l2 l3 l4) 𝔗₀ (fun c h => h)
    (fun θ h => h)
  refine ⟨S, e1, fun h => (e2 h).trans (hhas h), fun h hh => (e3 h).trans ?_, ?_, ?_⟩
  · obtain ⟨hN, -, hk⟩ := hrow h ((e2 h).1 hh)
    show cd4 _ (𝔗₀.N h) + (𝔗₀.k2 h + 𝔗₀.k3 h + 𝔗₀.k4 h) ≤ 3 * r
    rw [hN, cd4_topBox]
    omega
  · rw [wlen_init] at e4
    exact e4
  · have := e5 (toBox4 (yBox J₀ φ₀)) ⟨yBox_init_le hP 𝔗 l2 l3 l4 0, yBox_init_le hP 𝔗 l2 l3 l4 1,
      yBox_init_le hP 𝔗 l2 l3 l4 2, yBox_init_le hP 𝔗 l2 l3 l4 3⟩
    rw [cd4_self] at this
    omega

/-- **The invariant of the chain of the stages.** -/
def Reach (𝔗 : Tab4 J₀ φ₀ T R₀) (L ω β : ℝ) (R₁ : ℕ) (W₀ e₀ : ℝ)
    (𝒰 : Prop → Prop → Prop → Prop → Prop) (N j : ℕ) : Prop :=
  ∃ dec : (Fin N → Λ) → St T J₀ φ₀ L 𝒰,
    ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, 𝔗.has h) →
      ∃ t : Fin N → Λ, (∀ i, t i ∈ 𝒦) ∧ (∀ h ∈ 𝒦, (dec t).tab.has h) ∧
        (dec t).R = 3 ^ j * R₁ ∧
        wlen ω (dec t).J ≤ W₀ + (3 : ℝ) ^ j * R₁ * ω ^ 2 ∧
        ((dec t).cY : ℝ) ≤ (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 3) * (3 : ℝ) ^ j * R₁ ∧
        ∑ h : 𝒦, (((dec t).tab.cost h : ℕ) : ℝ) ≤ Fintype.card 𝒦 *
          (κc ^ j * e₀ + (j : ℝ) * κc ^ j * (3 : ℝ) ^ j * R₁ *
            (β + Dc * ((((⌈1 / β⌉₊ + 1 : ℕ) : ℝ)) + 15) / (⌊L⌋₊ : ℝ)))

theorem one_le_κc : 1 ≤ κc := by unfold κc CRm; norm_num
theorem Dc_nonneg : 0 ≤ Dc := by unfold Dc CRm; norm_num

/-- **The base of the chain**: the state after (S4), from `init_state`. -/
theorem reach_base (hT : IsTensorPencil p T) (hP : ProperFactors p J₀ φ₀) (hL : 0 ≤ L)
    (hreg : RegOK p 4 L ω) (Ct : ℕ)
    (hCt : ∀ (Ln : ℕ) (hs : Slopes4 J₀ φ₀ Ln) (hLn : 866602 ≤ Ln) (𝔗 : Tab4 J₀ φ₀ T R₀)
      (𝒦 : Submodule (ZMod p) Λ) (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (n : ℕ),
      ∃ l2 l3 l4 : List Λ, (l2.length = n ∧ l3.length = n ∧ l4.length = n) ∧
        ((∀ a ∈ l2, a ∈ 𝒦) ∧ (∀ a ∈ l3, a ∈ 𝒦) ∧ (∀ a ∈ l4, a ∈ 𝒦)) ∧
        ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R₀ ∧
          ∀ h ∈ 𝒦, InitRow 𝔗 n (R₀ + 3 * budget p (Ct * (1 + R₀)) n) r l2 l3 l4 h)
    (Ln : ℕ) (hs : Slopes4 J₀ φ₀ Ln) (hLn : 866602 ≤ Ln) (𝔗 : Tab4 J₀ φ₀ T R₀) (n : ℕ) :
    Reach 𝔗 L ω β (R₀ + 3 * budget p (Ct * (1 + R₀)) n)
      (wlen ω J₀ + (6 * n * R₀ : ℕ) * ω) (3 * (rstar p n R₀ : ℝ)) U0 (n + n + n) 0 := by
  classical
  have hp2 : 0 < (2 * p - 1) ^ n := by
    have := (Fact.out : p.Prime).two_le
    exact pow_pos (by omega) n
  choose S0 b1 b2 b3 b4 b5 using fun l2 l3 l4 : List Λ =>
    exists_S0 (T := T) (ω := ω) hP hL hreg 𝔗 n (R₀ + 3 * budget p (Ct * (1 + R₀)) n)
      (rstar p n R₀) l2 l3 l4
  refine ⟨fun t => S0 (List.ofFn fun k : Fin n => t (Fin.castAdd n (Fin.castAdd n k)))
    (List.ofFn fun k : Fin n => t (Fin.castAdd n (Fin.natAdd n k)))
    (List.ofFn fun k : Fin n => t (Fin.natAdd (n + n) k)), fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨l2, l3, l4, hlen, hin, r, hr, H⟩ := hCt Ln hs hLn 𝔗 𝒦 h𝒦 n
  have hrs : r ≤ rstar p n R₀ := by
    unfold rstar
    rw [Nat.le_div_iff_mul_le hp2, mul_comm]
    exact hr
  set t : Fin (n + n + n) → Λ := Fin.append (Fin.append (fun k : Fin n => l2.getD k.1 0)
    (fun k : Fin n => l3.getD k.1 0)) (fun k : Fin n => l4.getD k.1 0) with ht
  have e2 : (List.ofFn fun k : Fin n => t (Fin.castAdd n (Fin.castAdd n k))) = l2 := by
    simp only [ht, Fin.append_left]
    exact ofFn_getD hlen.1
  have e3 : (List.ofFn fun k : Fin n => t (Fin.castAdd n (Fin.natAdd n k))) = l3 := by
    simp only [ht, Fin.append_left, Fin.append_right]
    exact ofFn_getD hlen.2.1
  have e4 : (List.ofFn fun k : Fin n => t (Fin.natAdd (n + n) k)) = l4 := by
    simp only [ht, Fin.append_right]
    exact ofFn_getD hlen.2.2
  have hmem : ∀ (l : List Λ), l.length = n → (∀ a ∈ l, a ∈ 𝒦) → ∀ k : Fin n,
      l.getD k.1 0 ∈ 𝒦 := by
    intro l hl hl𝒦 k
    have hk : k.1 < l.length := hl ▸ k.2
    have e : l.getD k.1 0 = l[k.1] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [e]
    exact hl𝒦 _ (List.getElem_mem hk)
  refine ⟨t, fun i => ?_, ?_⟩
  · rw [ht]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hmem l2 hlen.1 hin.1 i
      · rw [Fin.append_right]; exact hmem l3 hlen.2.1 hin.2.1 i
    · rw [Fin.append_right]; exact hmem l4 hlen.2.2 hin.2.2 i
  · beta_reduce
    rw [e2, e3, e4]
    have hhas : ∀ h ∈ 𝒦, (S0 l2 l3 l4).tab.has h := by
      intro h hh
      obtain ⟨N, c, θ, E, k2, k3, k4, q1, q2, q3, q4, q5, q6, q7⟩ := H h hh
      exact (b2 l2 l3 l4 h).2 ⟨N, c, θ, E, k2, k3, k4, q1, q2,
        ⟨q3.1.trans hrs, q3.2.1.trans hrs, q3.2.2.trans hrs⟩, q4, q5, q6, q7⟩
    refine ⟨hhas, by rw [b1]; simp, ?_, ?_, ?_⟩
    · have := b4 l2 l3 l4
      have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ 0 * ((R₀ + 3 * budget p (Ct * (1 + R₀)) n : ℕ) : ℝ) * ω ^ 2 := by
        positivity
      linarith
    · rw [b5]
      simp only [Nat.cast_zero]
      positivity
    · have h1 : ∑ h : 𝒦, (((S0 l2 l3 l4).tab.cost h : ℕ) : ℝ) ≤
          ∑ _h : 𝒦, (3 * (rstar p n R₀ : ℝ)) :=
        Finset.sum_le_sum (fun h _ => by exact_mod_cast b3 l2 l3 l4 h (hhas h h.2))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      simpa using h1

/-- **One step of the chain.** -/
theorem reach_step {𝔗 : Tab4 J₀ φ₀ T R₀} {R₁ : ℕ} {W₀ e₀ : ℝ}
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} {N j : ℕ} (hβ : 0 < β) (hLf : 0 < ⌊L⌋₊)
    (h : Reach 𝔗 L ω β R₁ W₀ e₀ 𝒰 N j) (hstep : ∀ S : St T J₀ φ₀ L 𝒰, StepAt ω β 𝒰' S) :
    Reach 𝔗 L ω β R₁ W₀ e₀ 𝒰' (N + (⌈1 / β⌉₊ + 1 + 1)) (j + 1) := by
  classical
  obtain ⟨dec, hdec⟩ := h
  choose nxt hnxt using hstep
  refine ⟨fun t => nxt (dec (fun i => t (Fin.castAdd _ i)))
    (fun k => t (Fin.natAdd N (Fin.castSucc k))) (t (Fin.natAdd N (Fin.last _))),
    fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨t₁, ht₁, hhas, hR, hw, hc, hm⟩ := hdec 𝒦 h𝒦
  obtain ⟨t₂, a, ht₂, ha, hhas', hR', hw', hc', hm'⟩ := hnxt (dec t₁) 𝒦 hhas
  set t : Fin (N + (⌈1 / β⌉₊ + 1 + 1)) → Λ :=
    Fin.append t₁ (Fin.snoc (α := fun _ => Λ) t₂ a) with ht
  have e1 : (fun i => t (Fin.castAdd _ i)) = t₁ := funext fun i => by
    rw [ht, Fin.append_left]
  have e2 : (fun k => t (Fin.natAdd N (Fin.castSucc k))) = t₂ := funext fun k => by
    rw [ht, Fin.append_right, Fin.snoc_castSucc]
  have e3 : t (Fin.natAdd N (Fin.last _)) = a := by
    rw [ht, Fin.append_right, Fin.snoc_last]
  refine ⟨t, fun i => ?_, ?_⟩
  · rw [ht]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact ht₁ i
    · rw [Fin.append_right]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last]; exact ha
      · rw [Fin.snoc_castSucc]; exact ht₂ k
  · beta_reduce
    rw [e1, e2, e3]
    have hRr : (((dec t₁).R : ℕ) : ℝ) = (3 : ℝ) ^ j * R₁ := by rw [hR]; push_cast; ring
    have hρ : (0 : ℝ) ≤ (3 : ℝ) ^ j * R₁ := by positivity
    have e3' : (3 : ℝ) ^ (j + 1) = 3 * (3 : ℝ) ^ j := by rw [pow_succ]; ring
    refine ⟨hhas', ?_, ?_, ?_, ?_⟩
    · rw [hR', hR, pow_succ]; ring
    · rw [hRr] at hw'
      rw [e3']
      nlinarith [mul_nonneg hρ (sq_nonneg ω)]
    · have hc'' : (((nxt (dec t₁) t₂ a).cY : ℕ) : ℝ) ≤ ((dec t₁).cY : ℝ) +
          (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 3) * ((dec t₁).R : ℝ) := by exact_mod_cast hc'
      rw [hRr] at hc''
      rw [e3']
      have hn0 : (0 : ℝ) ≤ (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 3) * ((3 : ℝ) ^ j * R₁) := by positivity
      nlinarith
    · rw [hRr] at hm'
      have hcY : ((dec t₁).cY : ℝ) ≤ ((((⌈1 / β⌉₊ + 1 : ℕ) : ℝ)) + 3) * ((3 : ℝ) ^ j * R₁) := by
        linarith
      have hm0 : ∑ h : 𝒦, (((dec t₁).tab.cost h : ℕ) : ℝ) ≤ Fintype.card 𝒦 *
          (κc ^ j * e₀ + (j : ℝ) * κc ^ j * ((3 : ℝ) ^ j * R₁) *
            (β + Dc * ((((⌈1 / β⌉₊ + 1 : ℕ) : ℝ)) + 15) / (⌊L⌋₊ : ℝ))) := by
        refine hm.trans (le_of_eq ?_)
        ring
      have key := mean_arith (j := j) one_le_κc Dc_nonneg hβ.le
        (by exact_mod_cast hLf : (0 : ℝ) < (⌊L⌋₊ : ℝ))
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((⌈1 / β⌉₊ + 1 : ℕ) : ℝ)) hρ
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ (Fintype.card 𝒦 : ℝ)) hcY hm0 hm'
      refine key.trans (le_of_eq ?_)
      rw [e3']
      ring

end Chain

end RestrictedKAP.PIT.Thm14.S5.Final
