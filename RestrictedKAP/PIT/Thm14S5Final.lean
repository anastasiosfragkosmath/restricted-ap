module

public import RestrictedKAP.PIT.Thm14S5FinalC

/-!
# (S5) at arity four, §6 of `Thm14S5.lean`: the assembly, final part

* `reach_nine`: the nine shifts of §2 of `Thm14S5.lean` (type 1 at the slots `1, 2, 3, 4`,
  type 2 at the slots `1, 2, 3`, type 3 at the slots `1, 2`), with the families
  `𝒰₀ → 𝒰₁ → 𝒰₂ → 𝒰₃ → Pat3 → 𝒰₅ → 𝒰₆ → Pat2 → 𝒰₈ → all`.
* `fin4S_of_reach`: the terminal state `Fin4S` of a terminal state of the chain.
* `dec_zero`: the case `R₀ = 0`.
* `stageF_exists`: **`∃ L₀ ω C_w C_x N₁, 1 ≤ ω ∧ 12 ω² ≤ L₀ ∧ StageF p L₀ ω C_w C_x N₁`**.
* `meanStmtFour`: **`RanSteps.Cross.MeanStmtFour p` for every prime `p ≥ 3`**.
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

/-! ### Numerical lemmas -/

theorem rstar_le {p : ℕ} (hp : 3 ≤ p) (n R₀ : ℕ) :
    (rstar p n R₀ : ℝ) ≤ (3 / 5 : ℝ) ^ n * R₀ := by
  have hc : 0 < (2 * p - 1) ^ n := pow_pos (by omega) n
  have h1 : (2 * p - 1) ^ n * rstar p n R₀ ≤ p ^ n * R₀ := by
    unfold rstar
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have h2 : 5 ^ n * p ^ n ≤ 3 ^ n * (2 * p - 1) ^ n := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) n
  have h3 : 5 ^ n * rstar p n R₀ ≤ 3 ^ n * R₀ := by
    refine Nat.le_of_mul_le_mul_right ?_ hc
    calc 5 ^ n * rstar p n R₀ * (2 * p - 1) ^ n
        = 5 ^ n * ((2 * p - 1) ^ n * rstar p n R₀) := by ring
      _ ≤ 5 ^ n * (p ^ n * R₀) := Nat.mul_le_mul_left _ h1
      _ = 5 ^ n * p ^ n * R₀ := by ring
      _ ≤ 3 ^ n * (2 * p - 1) ^ n * R₀ := Nat.mul_le_mul_right _ h2
      _ = 3 ^ n * R₀ * (2 * p - 1) ^ n := by ring
  have h4 : (5 : ℝ) ^ n * (rstar p n R₀ : ℝ) ≤ (3 : ℝ) ^ n * R₀ := by exact_mod_cast h3
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem R1_le (p Ct n : ℕ) {R₀ : ℕ} (h : 1 ≤ R₀) :
    R₀ + 3 * budget p (Ct * (1 + R₀)) n ≤ (1 + 6 * Ct * budget p 1 n) * R₀ := by
  rw [budget_lin]
  have h1 : 1 + R₀ ≤ 2 * R₀ := by omega
  have h2 := Nat.mul_le_mul_left (3 * (Ct * budget p 1 n)) h1
  nlinarith [h2]

theorem final_arith {κ D β Lf nb e₀ R₁ R₀ Bn : ℝ} (hκ : 1 ≤ κ) (hD : 0 ≤ D) (hnb : 0 ≤ nb)
    (hR₀ : 0 ≤ R₀) (hR₁ : R₁ ≤ Bn * R₀) (hBn : 1 ≤ Bn)
    (hβ : β = 1 / (16 * (9 * κ ^ 9 * 3 ^ 9 * Bn)))
    (hLf : 16 * (9 * κ ^ 9 * 3 ^ 9 * Bn) * D * (nb + 15) ≤ Lf) (hLf0 : 0 < Lf)
    (he : κ ^ 9 * e₀ ≤ R₀ / 8) :
    κ ^ 9 * e₀ + ((9 : ℕ) : ℝ) * κ ^ 9 * 3 ^ 9 * R₁ * (β + D * (nb + 15) / Lf) ≤ R₀ / 4 := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 9 * κ ^ 9 * 3 ^ 9 * Bn := ⟨_, rfl⟩
  rw [← hM] at hβ hLf
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = β + D * (nb + 15) / Lf := ⟨_, rfl⟩
  rw [← hQd]
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQd]; positivity
  have hQ : M * Q ≤ 1 / 8 := by
    have a1 : M * β = 1 / 16 := by rw [hβ]; field_simp
    have a2 : M * (D * (nb + 15) / Lf) ≤ 1 / 16 := by
      have : M * (D * (nb + 15) / Lf) = (M * D * (nb + 15)) / Lf := by ring
      rw [this, div_le_iff₀ hLf0]
      linarith
    rw [hQd, mul_add]
    linarith
  have h1 : (9 : ℝ) * κ ^ 9 * 3 ^ 9 * R₁ * Q ≤ M * Q * R₀ := by
    have h0 : (0 : ℝ) ≤ 9 * κ ^ 9 * 3 ^ 9 * Q := by positivity
    have := mul_le_mul_of_nonneg_left hR₁ h0
    calc (9 : ℝ) * κ ^ 9 * 3 ^ 9 * R₁ * Q = 9 * κ ^ 9 * 3 ^ 9 * Q * R₁ := by ring
      _ ≤ 9 * κ ^ 9 * 3 ^ 9 * Q * (Bn * R₀) := this
      _ = M * Q * R₀ := by rw [hM]; ring
  have h2 : M * Q * R₀ ≤ 1 / 8 * R₀ := mul_le_mul_of_nonneg_right hQ hR₀
  push_cast
  linarith

section Fin

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {T : Λ → (∀ i, G i) → ZMod p} {R₀ : ℕ} {L ω β : ℝ}

local notation "B4" => Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)

/-- **The nine shifts** of §2 of `Thm14S5.lean`. -/
theorem reach_nine (hT : IsTensorPencil p T) (hp3 : 3 ≤ p) (hL : 0 ≤ L)
    (hLf : 866602 ≤ ⌊L⌋₊) (hreg : RegOK p 4 L ω) (hβ : 0 < β) {𝔗 : Tab4 J₀ φ₀ T R₀} {R₁ : ℕ}
    {W₀ e₀ : ℝ} {N : ℕ} (h0 : Reach 𝔗 L ω β R₁ W₀ e₀ U0 N 0) :
    Reach 𝔗 L ω β R₁ W₀ e₀ (fun _ _ _ _ => True)
      (N + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
        (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
        (⌈1 / β⌉₊ + 1 + 1)) 9 := by
  have hLp : 0 < ⌊L⌋₊ := by omega
  have r1 := reach_step (𝒰' := Fam.U1) hβ hLp h0 (fun S => step_t1s1 hT hp3 hL hLf hreg hβ
    mono4_U0 ⟨trivial, trivial, trivial, trivial⟩ (fun a b c d h => Or.inr h) S)
  have r2 := reach_step (𝒰' := Fam.U2) hβ hLp r1 (fun S => step_t1s2 hT hp3 hL hLf hreg hβ
    mono4_U1 ⟨trivial, trivial, trivial⟩ (fun a b c d h => Fam.t1_slot2 h) S)
  have r3 := reach_step (𝒰' := Fam.U3) hβ hLp r2 (fun S => step_t1s3 hT hp3 hL hLf hreg hβ
    mono4_U2 (Or.inl ⟨trivial, trivial, trivial⟩) (fun a b c d h => Fam.t1_slot3 h) S)
  have r4 := reach_step (𝒰' := Pat3) hβ hLp r3 (fun S => step_t1s4 hT hp3 hL hLf hreg hβ
    mono4_U3 (Or.inl ⟨trivial, trivial, trivial⟩) (fun a b c d h => Fam.t1_slot4 h) S)
  have r5 := reach_step (𝒰' := Fam.U5) hβ hLp r4 (fun S => step_t2s1 hT hp3 hL hLf hreg hβ
    mono4_Pat3 (fun a b c d h => h) (fun a b c d h => Fam.t2_slot1 h)
    (fun a b c d h _ => Fam.t2_slot1_bt h) S)
  have r6 := reach_step (𝒰' := Fam.U6) hβ hLp r5 (fun S => step_t2s2 hT hp3 hL hLf hreg hβ
    mono4_U5 (fun a b c d h => Fam.pat3_le_U5 h) (fun a b c d h => Fam.t2_slot2 h)
    (fun a b c d h hb => Fam.t2_slot2_bt h hb) S)
  have r7 := reach_step (𝒰' := Pat2) hβ hLp r6 (fun S => step_t2s3 hT hp3 hL hLf hreg hβ
    mono4_U6 (fun a b c d h => Fam.pat3_le_U6 h) (fun a b c d h => Fam.t2_slot3 h)
    (fun a b c d h hc => Fam.t2_slot3_bt h hc) S)
  have r8 := reach_step (𝒰' := Fam.U8) hβ hLp r7 (fun S => step_t3s1 hT hp3 hL hLf hreg hβ
    mono4_Pat2 (fun a b c d h => h) (fun a b c d h => Fam.t3_slot1 h) S)
  have r9 := reach_step (𝒰' := fun _ _ _ _ => True) hβ hLp r8 (fun S => step_t3s2 hT hp3 hL hLf
    hreg hβ mono4_U8 (fun a b c d h => Fam.pat2_le_U8 h) (fun a b c d _ => Fam.t3_slot2) S)
  exact r9

/-- **The terminal state `Fin4S` of a terminal state of the chain.** -/
theorem fin4S_of_reach (hT : IsTensorPencil p T) {𝔗 : Tab4 J₀ φ₀ T R₀} {R₁ : ℕ} {W₀ e₀ : ℝ}
    {N j : ℕ} (h : Reach 𝔗 L ω β R₁ W₀ e₀ (fun _ _ _ _ => True) N j) :
    ∃ dec : (Fin N → Λ) → Fin4S J₀ φ₀ T,
      ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, 𝔗.has h) →
        ∃ t : Fin N → Λ, (∀ i, t i ∈ 𝒦) ∧ (∀ h ∈ 𝒦, (dec t).good h) ∧
          wlen ω (dec t).J' ≤ W₀ + (3 : ℝ) ^ j * R₁ * ω ^ 2 ∧
          (fcd (yBox (dec t).J' (dec t).φ') (dec t).Xf : ℝ) ≤
            (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 3) * (3 : ℝ) ^ j * R₁ ∧
          ∑ h : 𝒦, ((fcd (dec t).Xf ((dec t).N h) + (dec t).m h : ℕ) : ℝ) ≤ Fintype.card 𝒦 *
            (κc ^ j * e₀ + (j : ℝ) * κc ^ j * (3 : ℝ) ^ j * R₁ *
              (β + Dc * ((((⌈1 / β⌉₊ + 1 : ℕ) : ℝ)) + 15) / (⌊L⌋₊ : ℝ))) := by
  obtain ⟨dec, hdec⟩ := h
  refine ⟨fun t => Fin4S.ofTensor hT.2 (dec t).hs.1 (dec t).hle (dec t).X (dec t).hX
    (dec t).tab.N (fun h => (dec t).tab.k2 h + (dec t).tab.k3 h + (dec t).tab.k4 h)
    (dec t).tab.has (fun h hh => ⟨(dec t).tab.c h, (dec t).tab.θ h, (dec t).tab.E h,
      (dec t).tab.K h, (dec t).tab.k2 h, (dec t).tab.k3 h, (dec t).tab.k4 h,
      (dec t).tab.hc h hh, (dec t).tab.hθ h hh, (dec t).tab.hE h hh, le_rfl,
      (dec t).tab.row h hh⟩), fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨t, ht, hhas, hR, hw, hc, hm⟩ := hdec 𝒦 h𝒦
  refine ⟨t, ht, hhas, hw, ?_, ?_⟩
  · show ((fcd (yBox (dec t).J (dec t).φ) (boxFun (dec t).X) : ℕ) : ℝ) ≤ _
    rw [fcd_yBox_boxFun]
    exact hc
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_)) hm
    show ((fcd (boxFun (dec t).X) (boxFun ((dec t).tab.N h)) +
      ((dec t).tab.k2 h + (dec t).tab.k3 h + (dec t).tab.k4 h) : ℕ) : ℝ) = _
    rw [fcd_boxFun]
    rfl

/-- **The case `R₀ = 0`**: no shift is needed. -/
theorem dec_zero (hT : IsTensorPencil p T) (hP : ProperFactors p J₀ φ₀) (Ct : ℕ)
    (𝔗 : Tab4 J₀ φ₀ T 0)
    (hCt : ∀ (𝒦 : Submodule (ZMod p) Λ) (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h),
      ∃ l2 l3 l4 : List Λ, (l2.length = 0 ∧ l3.length = 0 ∧ l4.length = 0) ∧
        ((∀ a ∈ l2, a ∈ 𝒦) ∧ (∀ a ∈ l3, a ∈ 𝒦) ∧ (∀ a ∈ l4, a ∈ 𝒦)) ∧
        ∃ r : ℕ, (2 * p - 1) ^ 0 * r ≤ p ^ 0 * 0 ∧
          ∀ h ∈ 𝒦, InitRow 𝔗 0 (0 + 3 * budget p (Ct * (1 + 0)) 0) r l2 l3 l4 h)
    (N₁ : ℕ) (ω : ℝ) :
    ∃ dec : (Fin N₁ → Λ) → Fin4S J₀ φ₀ T,
      ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, 𝔗.has h) →
        ∃ t : Fin N₁ → Λ, (∀ i, t i ∈ 𝒦) ∧ (∀ h ∈ 𝒦, (dec t).good h) ∧
          wlen ω (dec t).J' ≤ wlen ω J₀ ∧
          fcd (yBox (dec t).J' (dec t).φ') (dec t).Xf = 0 ∧
          ∀ h, fcd (dec t).Xf ((dec t).N h) + (dec t).m h = 0 := by
  classical
  have hR : 0 + 3 * budget p (Ct * (1 + 0)) 0 = 0 := by simp [budget]
  obtain ⟨𝔗₀, hhas0, hrow0⟩ := init_tab 𝔗 0 (0 + 3 * budget p (Ct * (1 + 0)) 0) 0 [] [] []
  have hPi := proper_init hP (n := 0) 𝔗 [] [] []
  have hrow : ∀ h, 𝔗₀.has h → ∃ (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
      (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (E : G 0 → G 1 → G 2 → G 3 → ZMod p)
      (K : B4) (k2 k3 k4 : ℕ),
      CoefL (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] []) c ∧
      TernL (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] []) θ ∧ BB E k2 k3 k4 ∧ k2 + k3 + k4 ≤ 0 ∧
        Holds (tenOf (T h)) c θ E (topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) K
          (binf (toBox4 (yBox J₀ φ₀))
            (toBox4 (yBox (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] []))))
          (fun _ _ _ _ => True) := by
    intro h hh
    obtain ⟨hN, hK, hk⟩ := hrow0 h hh
    refine ⟨𝔗₀.c h, 𝔗₀.θ h, 𝔗₀.E h, 𝔗₀.K h, 𝔗₀.k2 h, 𝔗₀.k3 h, 𝔗₀.k4 h, 𝔗₀.hc h hh,
      𝔗₀.hθ h hh, 𝔗₀.hE h hh, by omega, ?_⟩
    have hK := hK.trans (le_of_eq hR)
    unfold cd4 at hK
    have k1 : (toBox4 (yBox J₀ φ₀)).s1 ≤ (𝔗₀.K h).s1 := le_of_cdim_eq_zero (by omega)
    have k2 : (toBox4 (yBox J₀ φ₀)).s2 ≤ (𝔗₀.K h).s2 := le_of_cdim_eq_zero (by omega)
    have k3 : (toBox4 (yBox J₀ φ₀)).s3 ≤ (𝔗₀.K h).s3 := le_of_cdim_eq_zero (by omega)
    have k4 : (toBox4 (yBox J₀ φ₀)).s4 ≤ (𝔗₀.K h).s4 := le_of_cdim_eq_zero (by omega)
    have hr := 𝔗₀.row h hh
    rw [hN] at hr
    intro x1 h1 x2 h2 x3 h3 x4 h4 _
    exact hr x1 ⟨h1.1, h1.2.1⟩ x2 ⟨h2.1, h2.2.1⟩ x3 ⟨h3.1, h3.2.1⟩ x4 ⟨h4.1, h4.2.1⟩
      ⟨k1 h1.2.1, k2 h2.2.1, k3 h3.2.1, k4 h4.2.1⟩
  refine ⟨fun _ => Fin4S.ofTensor hT.2 hPi (genLE_init 𝔗 [] [] [])
    (binf (toBox4 (yBox J₀ φ₀)) (toBox4 (yBox (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] []))))
    (binf_le_right _ _) (fun _ => topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) (fun _ => 0)
    𝔗₀.has hrow, fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨l2, l3, l4, hlen, -, r, hr, H⟩ := hCt 𝒦 h𝒦
  obtain rfl := List.eq_nil_of_length_eq_zero hlen.1
  obtain rfl := List.eq_nil_of_length_eq_zero hlen.2.1
  obtain rfl := List.eq_nil_of_length_eq_zero hlen.2.2
  have hr0 : r = 0 := by simpa using hr
  subst hr0
  refine ⟨fun _ => 0, fun _ => 𝒦.zero_mem, fun h hh => (hhas0 h).2 (H h hh), ?_, ?_, fun h => ?_⟩
  · show wlen ω (initJ J₀ 0 0) ≤ wlen ω J₀
    rw [wlen_init]
    simp
  · show fcd (yBox (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] [])) (boxFun (binf (toBox4 (yBox J₀ φ₀))
      (toBox4 (yBox (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] []))))) = 0
    rw [fcd_yBox_boxFun]
    have := cd4_fixed_le (Y := toBox4 (yBox J₀ φ₀))
      (Y' := toBox4 (yBox (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] [])))
      ⟨yBox_init_le hP 𝔗 [] [] [] 0, yBox_init_le hP 𝔗 [] [] [] 1,
        yBox_init_le hP 𝔗 [] [] [] 2, yBox_init_le hP 𝔗 [] [] [] 3⟩ (toBox4 (yBox J₀ φ₀))
    rw [cd4_self] at this
    omega
  · show fcd (boxFun (binf (toBox4 (yBox J₀ φ₀))
      (toBox4 (yBox (initJ J₀ 0 0) (initφ (n := 0) 𝔗 [] [] []))))) (boxFun (topBox (ZMod p)
        (G 0) (G 1) (G 2) (G 3))) + 0 = 0
    rw [fcd_boxFun, cd4_topBox]

end Fin

/-! ### The statement of the stages -/

open Classical in
/-- **The stages up to the terminal state** (§6 of `Thm14S5.lean`): the statement `StageF` holds
with suitable constants, `ω ≥ 1` and `L₀ ≥ 12 ω²`. -/
theorem stageF_exists (p : ℕ) [Fact p.Prime] :
    ∃ (L₀ ω Cw Cx : ℝ) (N₁ : ℕ), 1 ≤ ω ∧ 12 * ω ^ 2 ≤ L₀ ∧ StageF p L₀ ω Cw Cx N₁ := by
  by_cases hp : 3 ≤ p
  swap
  · exact ⟨12, 1, 0, 0, 0, le_rfl, by norm_num, fun h => absurd h hp⟩
  obtain ⟨Ct, hCt⟩ := init_state (p := p) hp
  obtain ⟨Ls, As, hLs, hAs, hregall⟩ := regOK_four p hp
  have hκ := one_le_κc
  have hκ0 : 0 < κc := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (3 / 5 : ℝ) ^ n < 1 / (24 * κc ^ 9) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have hBn : ∀ R₀ : ℕ, 1 ≤ R₀ → R₀ + 3 * budget p (Ct * (1 + R₀)) n ≤
      (1 + 6 * Ct * budget p 1 n) * R₀ := fun R₀ h => R1_le p Ct n h
  obtain ⟨Bn, hBnd⟩ : ∃ Bn : ℕ, Bn = 1 + 6 * Ct * budget p 1 n := ⟨_, rfl⟩
  rw [← hBnd] at hBn
  have hBn1 : (1 : ℝ) ≤ (Bn : ℝ) := by
    have : 1 ≤ Bn := by omega
    exact_mod_cast this
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = 1 / (16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ))) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβd]; positivity
  obtain ⟨Lf, hLfd⟩ : ∃ Lf : ℕ, Lf = 866602 + ⌈Ls⌉₊ +
      ⌈16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ)) * Dc * (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 15)⌉₊ := ⟨_, rfl⟩
  have hfl : ⌊(Lf : ℝ)⌋₊ = Lf := Nat.floor_natCast Lf
  have hL : (0 : ℝ) ≤ (Lf : ℝ) := Nat.cast_nonneg _
  have hLf : 866602 ≤ ⌊(Lf : ℝ)⌋₊ := by rw [hfl]; omega
  have hLs' : Ls ≤ (Lf : ℝ) := by
    have h1 := Nat.le_ceil Ls
    have h2 : (⌈Ls⌉₊ : ℝ) ≤ (Lf : ℝ) := by
      have : ⌈Ls⌉₊ ≤ Lf := by omega
      exact_mod_cast this
    linarith
  have hLf2 : 16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ)) * Dc * (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 15) ≤
      (Lf : ℝ) := by
    have h1 := Nat.le_ceil
      (16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ)) * Dc * (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 15))
    have h2 : (⌈16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ)) * Dc *
        (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 15)⌉₊ : ℝ) ≤ (Lf : ℝ) := by
      have : ⌈16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ)) * Dc *
        (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 15)⌉₊ ≤ Lf := by omega
      exact_mod_cast this
    linarith
  have hLf0 : (0 : ℝ) < (Lf : ℝ) := by
    have : 0 < Lf := by omega
    exact_mod_cast this
  obtain ⟨ω, hωd⟩ : ∃ ω : ℝ, ω = As * (Lf : ℝ) + 1 := ⟨_, rfl⟩
  have hω : 1 ≤ ω := by
    have := mul_nonneg hAs hL
    linarith
  have hreg : RegOK p 4 (Lf : ℝ) ω := hregall _ _ hLs' (le_of_eq hωd.symm)
  refine ⟨12 * ω ^ 2 + 866602, ω, 6 * n * ω + 3 ^ 9 * Bn * ω ^ 2,
    (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 3) * 3 ^ 9 * Bn,
    n + n + n + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
      (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
      (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1), hω, by linarith, ?_⟩
  intro _ G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs₀ R₀ 𝔗
  have hP := hs₀.1
  have hL₀ : (0 : ℝ) ≤ 12 * ω ^ 2 + 866602 := by positivity
  have hsl := slopes4_of_strong hL₀ hs₀
  have hLn : 866602 ≤ ⌊12 * ω ^ 2 + 866602⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    nlinarith [sq_nonneg ω]
  have hCt' : ∀ (R₀ : ℕ) (𝔗 : Tab4 J₀ φ₀ T R₀) (𝒦 : Submodule (ZMod p) Λ)
      (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) (n : ℕ),
      ∃ l2 l3 l4 : List Λ, (l2.length = n ∧ l3.length = n ∧ l4.length = n) ∧
        ((∀ a ∈ l2, a ∈ 𝒦) ∧ (∀ a ∈ l3, a ∈ 𝒦) ∧ (∀ a ∈ l4, a ∈ 𝒦)) ∧
        ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R₀ ∧
          ∀ h ∈ 𝒦, InitRow 𝔗 n (R₀ + 3 * budget p (Ct * (1 + R₀)) n) r l2 l3 l4 h := by
    intro R₀ 𝔗 𝒦 h𝒦 n
    obtain ⟨l2, l3, l4, hlen, hin, r, hr, H⟩ :=
      hCt G Λ T hT m₀ J₀ φ₀ hP _ hsl hLn R₀ 𝔗 𝒦 h𝒦 n
    refine ⟨l2, l3, l4, hlen, hin, r, hr, fun h hh => ?_⟩
    obtain ⟨N, c, θ, E, k2, k3, k4, q1, q2, q3, q4, q5, -, q6, q7⟩ := H h hh
    exact ⟨N, c, θ, E, k2, k3, k4, q1, q2, q3, q4, q5, q6, q7⟩
  by_cases hR₀ : R₀ = 0
  · subst hR₀
    obtain ⟨dec, hdec⟩ := dec_zero hT hP Ct 𝔗 (fun 𝒦 h𝒦 => hCt' 0 𝔗 𝒦 h𝒦 0)
      (n + n + n + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
      (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
      (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1)) ω
    refine ⟨dec, fun 𝒦 h𝒦 => ?_⟩
    obtain ⟨t, ht, hg, hw, hx, hm⟩ := hdec 𝒦 h𝒦
    refine ⟨t, ht, hg, by simpa using hw, by rw [hx]; simp, ?_⟩
    refine le_of_eq_of_le (Finset.sum_eq_zero fun h _ => ?_) (by positivity)
    exact_mod_cast hm h
  · have hR₀1 : 1 ≤ R₀ := Nat.one_le_iff_ne_zero.2 hR₀
    have base := reach_base (L := (Lf : ℝ)) (ω := ω) (β := β) hT hP hL hreg Ct
      (fun Ln hs hLn 𝔗 𝒦 h𝒦 n => hCt' R₀ 𝔗 𝒦 h𝒦 n) _ hsl hLn 𝔗 n
    obtain ⟨dec, hdec⟩ := fin4S_of_reach hT (reach_nine hT hp hL hLf hreg hβ base)
    refine ⟨dec, fun 𝒦 h𝒦 => ?_⟩
    obtain ⟨t, ht, hg, hw, hx, hm⟩ := hdec 𝒦 h𝒦
    have hR₁ : ((R₀ + 3 * budget p (Ct * (1 + R₀)) n : ℕ) : ℝ) ≤ (Bn : ℝ) * R₀ := by
      exact_mod_cast hBn R₀ hR₀1
    have hR₀0 : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg _
    refine ⟨t, ht, hg, ?_, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hR₁ (sq_nonneg ω)
      push_cast at hw h1 ⊢
      nlinarith
    · refine hx.trans ?_
      have h0 : (0 : ℝ) ≤ (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 3) * (3 : ℝ) ^ 9 := by positivity
      have := mul_le_mul_of_nonneg_left hR₁ h0
      linarith
    · refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [hfl]
      refine final_arith hκ Dc_nonneg (Nat.cast_nonneg _) hR₀0 hR₁ hBn1 hβd hLf2 hLf0 ?_
      have h1 := rstar_le hp n R₀
      have h2 : (3 / 5 : ℝ) ^ n * (24 * κc ^ 9) < 1 := by
        rwa [lt_div_iff₀ (by positivity)] at hn
      have hK : (0 : ℝ) < κc ^ 9 := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 hK.le
      have h4 : κc ^ 9 * ((3 / 5 : ℝ) ^ n * R₀) ≤ R₀ / 24 := by
        have := mul_le_mul_of_nonneg_right h2.le hR₀0
        linarith
      linarith

/-- **The mean raw halving at arity four**, for every prime `p ≥ 3`. -/
theorem meanStmtFour (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : RanSteps.Cross.MeanStmtFour p := by
  obtain ⟨L₀, ω, Cw, Cx, N₁, hω, hL, h⟩ := stageF_exists p
  exact meanStmtFour_of_stageF p hp hω hL h

end RestrictedKAP.PIT.Thm14.S5.Final
