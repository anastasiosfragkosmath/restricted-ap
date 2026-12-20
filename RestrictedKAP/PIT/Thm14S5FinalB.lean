module

public import RestrictedKAP.PIT.Thm14S5FinalA

/-!
# (S5) at arity four, §6 of `Thm14S5.lean`: the assembly, part B (states and steps)

* `St T J₀ φ₀ L 𝒰`: **a state** (§1): a list strong at `L` which dominates `𝔏₀`, a fixed box
  `X ≤ yBox`, a cap `R` and a table of rows (`Tab5`) for the family `𝒰`.  `St.cY = cd(Y, X)`.
* `St.ofTab`: **the regularization of a table** (§4): a table whose coefficients lie in the
  spaces of a list of proper factors is replaced by a state (`transfer_reg`).
* `StepAt`: the statement of one table-level shift with its decoder: the next state is a
  function of the training tuple and the anchor; for every subspace `𝒦` of labels with a row
  there are a tuple and an anchor in `𝒦` with the bounds (H) of §2.
* `step_gen`: the generic step, from `Tab5.shift`, `Tab5.shift_mean`.
* `step_t1s1`, …, `step_t1s4`, `step_t2s1`, …, `step_t2s3`, `step_t3s1`, `step_t3s2`: the nine
  kinds of steps (type and slot).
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

section LA

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

theorem kop2_le (Kh Ka Kb : Box4 F X1 X2 X3 X4) : (binf (binf Kh Ka) Kb).le (binf Kh Kb) :=
  ⟨inf_le_inf_right _ inf_le_left, inf_le_inf_right _ inf_le_left,
    inf_le_inf_right _ inf_le_left, inf_le_inf_right _ inf_le_left⟩

end LA

/-- The largest constant of Lemma R. -/
def CRm : ℕ := 7130043161695288268
/-- The multiplicative constant of the mean recursion (H). -/
def κc : ℝ := 3 * (2 + 8 * (CRm : ℝ))
/-- The constant of the fixed cost in (H). -/
def Dc : ℝ := 8 * (CRm : ℝ)

section St

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

local notation "B4" => Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)

/-- **A state of (S5)** (§1 of `Thm14S5.lean`). -/
structure St (T : Λ → (∀ i, G i) → ZMod p) (J₀ : Fin m₀ → Finset (Fin 4))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (L : ℝ) (𝒰 : Prop → Prop → Prop → Prop → Prop) where
  m : ℕ
  J : Fin m → Finset (Fin 4)
  φ : Fin m → (∀ i, G i) → ZMod p
  hs : StrongList p L J φ
  hle : GenLE p (gens J₀ φ₀) (gens J φ)
  X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)
  hX : X.le (toBox4 (yBox J φ))
  R : ℕ
  tab : Tab5 (fun h => tenOf (T h)) (CoefL J φ) (TernL J φ) 𝒰 X R

variable {T : Λ → (∀ i, G i) → ZMod p} {L ω β : ℝ}
  {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop}

/-- The cost of the fixed box: `cd(Y, X)`. -/
def St.cY (S : St T J₀ φ₀ L 𝒰) : ℕ := cd4 (toBox4 (yBox S.J S.φ)) S.X

/-- **The regularization of a table** (§4 of `Thm14S5.lean`). -/
theorem St.ofTab (hL : 0 ≤ L) (hreg : RegOK p 4 L ω) {m : ℕ} {Je : Fin m → Finset (Fin 4)}
    {φe : Fin m → (∀ i, G i) → ZMod p} (hPe : ProperFactors p Je φe)
    (hle : GenLE p (gens J₀ φ₀) (gens Je φe)) {X : B4} {R : ℕ}
    {Cok : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3) → Prop}
    {Tok : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3) → Prop}
    (𝔗 : Tab5 (fun h => tenOf (T h)) Cok Tok 𝒰 X R) (hC : ∀ c, Cok c → CoefL Je φe c)
    (hTk : ∀ θ, Tok θ → TernL Je φe θ) :
    ∃ S : St T J₀ φ₀ L 𝒰, S.R = R ∧ (∀ h, S.tab.has h ↔ 𝔗.has h) ∧
      (∀ h, S.tab.cost h ≤ 𝔗.cost h) ∧ wlen ω S.J ≤ wlen ω Je ∧
      ∀ Y : B4, (toBox4 (yBox Je φe)).le Y → S.cY ≤ cd4 Y X := by
  classical
  obtain ⟨m', J', φ', hs, hG, hw, hY, H⟩ := transfer_reg hreg hL hPe
  haveI : Nonempty (Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
  haveI : Nonempty (Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) := ⟨⟨0, 0, 0, 0⟩⟩
  have key : ∀ h, 𝔗.has h → ∃ (c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
      (θ' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)), CoefL J' φ' c' ∧ TernL J' φ' θ' ∧
      Holds (tenOf (T h)) c' θ' (𝔗.E h) (𝔗.N h) (𝔗.K h) (binf X (toBox4 (yBox J' φ'))) 𝒰 := by
    intro h hh
    obtain ⟨c', θ', hc', hθ', hr⟩ := H (𝔗.c h) (𝔗.θ h) (hC _ (𝔗.hc h hh)) (hTk _ (𝔗.hθ h hh))
    exact ⟨c', θ', hc', hθ', hr _ _ _ _ _ _ (𝔗.row h hh)⟩
  choose! cf θf h1 h2 h3 using key
  refine ⟨{ m := m', J := J', φ := φ', hs := hs, hle := genLE_trans hle hG
            X := binf X (toBox4 (yBox J' φ')), hX := binf_le_right _ _, R := R
            tab := { has := 𝔗.has, c := cf, θ := θf, E := 𝔗.E, N := 𝔗.N, K := 𝔗.K
                     k2 := 𝔗.k2, k3 := 𝔗.k3, k4 := 𝔗.k4, hc := h1, hθ := h2, hE := 𝔗.hE
                     row := h3
                     hK := fun h hh => ⟨(cdim_transfer_le _ _ _).trans (𝔗.hK h hh).1,
                       (cdim_transfer_le _ _ _).trans (𝔗.hK h hh).2.1,
                       (cdim_transfer_le _ _ _).trans (𝔗.hK h hh).2.2.1,
                       (cdim_transfer_le _ _ _).trans (𝔗.hK h hh).2.2.2⟩ } },
    rfl, fun h => Iff.rfl, fun h => ?_, hw, fun Y hYle => ?_⟩
  · exact Nat.add_le_add_right (cd4_transfer_le _ _ _) _
  · exact cd4_fixed_le (Y := Y) (Y' := toBox4 (yBox J' φ'))
      ⟨(hY 0).trans hYle.1, (hY 1).trans hYle.2.1, (hY 2).trans hYle.2.2.1,
        (hY 3).trans hYle.2.2.2⟩ X

/-- **One table-level shift with its decoder**: the next state is a function of the training
tuple and of the anchor. -/
def StepAt (ω β : ℝ) (𝒰' : Prop → Prop → Prop → Prop → Prop) (S : St T J₀ φ₀ L 𝒰) : Prop :=
  ∃ nxt : (Fin (⌈1 / β⌉₊ + 1) → Λ) → Λ → St T J₀ φ₀ L 𝒰',
    ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, S.tab.has h) →
      ∃ (t : Fin (⌈1 / β⌉₊ + 1) → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧
        (∀ h ∈ 𝒦, (nxt t a).tab.has h) ∧ (nxt t a).R = 3 * S.R ∧
        wlen ω (nxt t a).J ≤ wlen ω S.J + S.R * ω ^ 2 ∧
        (nxt t a).cY ≤ S.cY + (⌈1 / β⌉₊ + 1 + 3) * S.R ∧
        ∑ h : 𝒦, (((nxt t a).tab.cost h : ℕ) : ℝ) ≤
          κc * ∑ h : 𝒦, ((S.tab.cost h : ℕ) : ℝ) +
            Fintype.card 𝒦 * (β * S.R + Dc * (((S.cY : ℝ) + 12 * S.R) / (⌊L⌋₊ : ℝ)))

variable (hTp : IsTensorPencil p T) (hp3 : 3 ≤ p) (hL : 0 ≤ L) (hLf : 866602 ≤ ⌊L⌋₊)
  (hreg : RegOK p 4 L ω) (hβ : 0 < β)

include hTp hp3 hL hLf hreg hβ

/-- **The generic step.** -/
theorem step_gen {E : Type} [AddCommGroup E] [Module (ZMod p) E] [FiniteDimensional (ZMod p) E]
    (π : B4 → Submodule (ZMod p) E) (hπ : ∀ (X K : B4) (R : ℕ), Cap X K R → cdim (π X) (π K) ≤ R)
    (S : St T J₀ φ₀ L 𝒰) (X' : (Fin (⌈1 / β⌉₊ + 1) → Λ) → Λ → B4)
    (hX'le : ∀ t a, (X' t a).le S.X)
    (hX'π : ∀ t a, π (X' t a) = π S.X ⊓ ⨅ k, π (S.tab.K (t k)))
    (hX'cd : ∀ t a, (∀ k, S.tab.has (t k)) → S.tab.has a →
      cd4 (toBox4 (yBox S.J S.φ)) (X' t a) ≤
        cd4 (toBox4 (yBox S.J S.φ)) S.X + (⌈1 / β⌉₊ + 1 + 3) * S.R)
    {CR A γ : ℕ} (hCR : CR ≤ CRm) (hB : 3 * A + 2 * γ ≤ 8)
    (Kop : B4 → B4 → B4 → B4) (hKop : ∀ Kh Ka Kb, (binf (binf Kh Ka) Kb).le (Kop Kh Ka Kb))
    (Cok' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3) → Prop)
    (Tok' : Λ → Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3) → Prop)
    (Anc : (Fin (⌈1 / β⌉₊ + 1) → Λ) → Λ → Ten (ZMod p) (G 0) (G 1) (G 2) (G 3) →
      Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3) → Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3) →
      (G 0 → G 1 → G 2 → G 3 → ZMod p) → B4 → B4 → Prop)
    (hOS : ∀ t a, OneShift ⌊L⌋₊ (toBox4 (yBox S.J S.φ)) 𝒰 𝒰' (CoefL S.J S.φ) (TernL S.J S.φ)
      Cok' (Tok' a) S.X (X' t a) (Anc t a) Kop (slotGap π (X' t a)) CR A γ)
    (hanc : ∀ t a, S.tab.has a →
      Anc t a (tenOf (T a)) (S.tab.c a) (S.tab.θ a) (S.tab.E a) (S.tab.N a) (S.tab.K a))
    (fin : ∀ t a (𝔗' : Tab5 (fun h => tenOf (T h)) Cok' (Tok' a) 𝒰' (X' t a) (3 * S.R)),
      ∃ S' : St T J₀ φ₀ L 𝒰', S'.R = 3 * S.R ∧ (∀ h, S'.tab.has h ↔ 𝔗'.has h) ∧
        (∀ h, S'.tab.cost h ≤ 𝔗'.cost h) ∧ wlen ω S'.J ≤ wlen ω S.J + S.R * ω ^ 2 ∧
        S'.cY ≤ cd4 (toBox4 (yBox S.J S.φ)) (X' t a)) :
    StepAt ω β 𝒰' S := by
  classical
  have hL1 : 1 ≤ ⌊L⌋₊ := le_trans (by norm_num) hLf
  have key : ∀ t a, ∃ (S' : St T J₀ φ₀ L 𝒰')
      (𝔗' : Tab5 (fun h => tenOf (T h)) Cok' (Tok' a) 𝒰' (X' t a) (3 * S.R)),
      ShiftSpec5 ⌊L⌋₊ (toBox4 (yBox S.J S.φ)) (slotGap π (X' t a)) CR A γ a S.tab 𝔗' ∧
      S'.R = 3 * S.R ∧ (∀ h, S'.tab.has h ↔ 𝔗'.has h) ∧
      (∀ h, S'.tab.cost h ≤ 𝔗'.cost h) ∧ wlen ω S'.J ≤ wlen ω S.J + S.R * ω ^ 2 ∧
      S'.cY ≤ cd4 (toBox4 (yBox S.J S.φ)) (X' t a) := by
    intro t a
    obtain ⟨𝔗', -, hspec⟩ := Tab5.shift (fun h a => tenOf_add hTp h a) (hOS t a) hKop
      (hX'le t a) S.tab a (hanc t a)
    obtain ⟨S', e1, e2, e3, e4, e5⟩ := fin t a 𝔗'
    exact ⟨S', 𝔗', hspec, e1, e2, e3, e4, e5⟩
  choose nxt 𝔗n hspec hR hhas hcost hw hc using key
  refine ⟨nxt, fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨t, a, ht, ha, hmean⟩ := Tab5.shift_mean π S.tab (toBox4 (yBox S.J S.φ)) hL1 CR A γ 𝒦
    h𝒦 (fun h hh => hπ _ _ _ (S.tab.hK h (h𝒦 h hh))) β hβ
  have E := hmean (X' t a) (hX'π t a) Cok' (Tok' a) 𝒰' _ (𝔗n t a) (hspec t a)
  refine ⟨t, a, ht, ha, fun h hh => (hhas t a h).2 (((hspec t a).1 h).2
    ⟨h𝒦 h hh, h𝒦 a ha, h𝒦 _ (𝒦.add_mem hh ha)⟩), hR t a, hw t a,
    (hc t a).trans (hX'cd t a (fun k => h𝒦 _ (ht k)) (h𝒦 a ha)), ?_⟩
  have hb : (3 * (A : ℝ) + 2 * γ) * CR ≤ 8 * (CRm : ℝ) := by
    have : (3 * A + 2 * γ) * CR ≤ 8 * CRm := Nat.mul_le_mul hB hCR
    exact_mod_cast this
  have s0 : (0 : ℝ) ≤ ∑ h : 𝒦, ((S.tab.cost h : ℕ) : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have q0 : (0 : ℝ) ≤ ((cd4 (toBox4 (yBox S.J S.φ)) S.X : ℝ) + 12 * S.R) / (⌊L⌋₊ : ℝ) := by
    positivity
  have c0 : (0 : ℝ) ≤ (Fintype.card 𝒦 : ℝ) := Nat.cast_nonneg _
  have g1 := mul_le_mul_of_nonneg_right hb s0
  have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb q0) c0
  have g3 : ∑ h : 𝒦, (((nxt t a).tab.cost h : ℕ) : ℝ) ≤ ∑ h : 𝒦, (((𝔗n t a).cost h : ℕ) : ℝ) :=
    Finset.sum_le_sum (fun h _ => by exact_mod_cast hcost t a h)
  unfold κc Dc St.cY
  linarith

/-- The final part of a step of type 2 or 3: the list does not change. -/
theorem fin_same (S : St T J₀ φ₀ L 𝒰) {X' : B4} (hX' : X'.le S.X)
    (𝔗' : Tab5 (fun h => tenOf (T h)) (CoefL S.J S.φ) (TernL S.J S.φ) 𝒰' X' (3 * S.R)) :
    ∃ S' : St T J₀ φ₀ L 𝒰', S'.R = 3 * S.R ∧ (∀ h, S'.tab.has h ↔ 𝔗'.has h) ∧
      (∀ h, S'.tab.cost h ≤ 𝔗'.cost h) ∧ wlen ω S'.J ≤ wlen ω S.J + S.R * ω ^ 2 ∧
      S'.cY ≤ cd4 (toBox4 (yBox S.J S.φ)) X' :=
  ⟨{ m := S.m, J := S.J, φ := S.φ, hs := S.hs, hle := S.hle, X := X'
     hX := Box4.le_trans hX' S.hX, R := 3 * S.R, tab := 𝔗' }, rfl, fun _ => Iff.rfl,
    fun _ => le_rfl, le_add_of_nonneg_right (by positivity), le_rfl⟩

/-- The final part of a step of type 1: the list is extended by the new ternary factors of the
anchor and regularized. -/
theorem fin_ext (S : St T J₀ φ₀ L 𝒰) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hne : ({a, b, c} : Finset (Fin 4)).Nonempty) (hco : ({a, b, c} : Finset (Fin 4))ᶜ.Nonempty)
    (hcard : ({a, b, c} : Finset (Fin 4)).card = 3) {r : ℕ} (hr : r ≤ S.R)
    (cc : Fin r → Tri (ZMod p) (G a) (G b) (G c))
    {Tok' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3) → Prop}
    (hTok : ∀ θ, Tok' θ → TernL (extJ S.J (fun _ : Fin r => ({a, b, c} : Finset (Fin 4))))
      (extφ S.φ (fun k => triF a b c (cc k))) θ) {X' : B4} (hX' : X'.le S.X)
    (𝔗' : Tab5 (fun h => tenOf (T h)) (CoefL S.J S.φ) Tok' 𝒰' X' (3 * S.R)) :
    ∃ S' : St T J₀ φ₀ L 𝒰', S'.R = 3 * S.R ∧ (∀ h, S'.tab.has h ↔ 𝔗'.has h) ∧
      (∀ h, S'.tab.cost h ≤ 𝔗'.cost h) ∧ wlen ω S'.J ≤ wlen ω S.J + S.R * ω ^ 2 ∧
      S'.cY ≤ cd4 (toBox4 (yBox S.J S.φ)) X' := by
  have hP := S.hs.1
  have hPe := proper_ext_tri hP hab hac hbc hne hco cc
  obtain ⟨S', e1, e2, e3, e4, e5⟩ := St.ofTab (J₀ := J₀) (φ₀ := φ₀) hL hreg hPe
    (genLE_trans S.hle (genLE_ext _ _)) 𝔗'
    (fun c hc => coefL_mono hPe (gens_subset_ext _ _) hc) hTok
  refine ⟨S', e1, e2, e3, ?_, e5 _ ?_⟩
  · rw [wlen_ext_tri ω hcard] at e4
    have h1 : (r : ℝ) ≤ S.R := by exact_mod_cast hr
    nlinarith [sq_nonneg ω]
  · exact ⟨Transfer.yBox_le_of_genLE hP hPe (genLE_ext _ _) 0,
      Transfer.yBox_le_of_genLE hP hPe (genLE_ext _ _) 1,
      Transfer.yBox_le_of_genLE hP hPe (genLE_ext _ _) 2,
      Transfer.yBox_le_of_genLE hP hPe (genLE_ext _ _) 3⟩

/-! ### Type 1 -/

/-- A shift of type 1 at the slot `1`. -/
theorem step_t1s1 (hmono : Mono4 𝒰) (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (a ∧ 𝒰 a b c d) ∨ (b ∧ c ∧ d))
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  have anc : ∀ a, ∃ (r : ℕ) (ℓ : Fin r → G 0 →ₗ[ZMod p] ZMod p)
      (c : Fin r → Tri (ZMod p) (G 1) (G 2) (G 3)), r ≤ S.R ∧ (S.tab.has a →
      ∀ z ∈ (S.tab.N a).s1 ⊓ S.X.s1, ∀ x2 ∈ ((S.tab.N a).s2 ⊓ S.X.s2) ⊓ (S.tab.K a).s2,
        ∀ x3 ∈ ((S.tab.N a).s3 ⊓ S.X.s3) ⊓ (S.tab.K a).s3,
        ∀ x4 ∈ ((S.tab.N a).s4 ⊓ S.X.s4) ⊓ (S.tab.K a).s4,
          tenOf (T a) z x2 x3 x4 = phi (S.tab.c a) (S.tab.θ a) z x2 x3 x4 +
            S.tab.E a z x2 x3 x4 + ∑ k, ℓ k z * c k x2 x3 x4) := by
    intro a
    by_cases ha : S.tab.has a
    · obtain ⟨r, ℓ, c, hr, h⟩ := anchor_row hmono h4 (tenOf (T a)) (S.tab.c a) (S.tab.θ a)
        (S.tab.E a) (S.tab.hE a ha) (S.tab.N a) (S.tab.K a) S.X (S.tab.row a ha)
      exact ⟨r, ℓ, c, hr.trans (S.tab.hK a ha).1, fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun h => absurd h ha⟩
  choose rA ℓA cA hrA hexp using anc
  have hP := S.hs.1
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s1 (fun X K R h => h.1) S
    (fun t _ => trainBox1 S.X S.tab.K t) (fun t a => trainBox1_le _ _ _) (fun t a => rfl)
    (fun t a ht ha => (cd4_trainBox1 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (R := S.R) (fun k => S.tab.hK _ (ht k))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
    (CR := 36923523516958) (A := 1) (γ := 1) (by norm_num [CRm]) (by norm_num)
    (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (fun _ _ _ => Box4.le_refl _) (CoefL S.J S.φ)
    (fun a θ => θ.In (tS S.J S.φ 1 2 3 ⊔ Submodule.span (ZMod p) (Set.range (cA a)))
      (tS S.J S.φ 0 2 3) (tS S.J S.φ 0 1 3) (tS S.J S.φ 0 1 2))
    (fun t a Ta ca θa Ea Na Ka => ∀ z ∈ Na.s1 ⊓ S.X.s1, ∀ x2 ∈ (Na.s2 ⊓ S.X.s2) ⊓ Ka.s2,
        ∀ x3 ∈ (Na.s3 ⊓ S.X.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ S.X.s4) ⊓ Ka.s4,
          Ta z x2 x3 x4 = phi ca θa z x2 x3 x4 + Ea z x2 x3 x4 + ∑ k, ℓA a k z * cA a k x2 x3 x4)
    (fun t a => oneShift1_slot1 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h4 h𝒰' S.X
      (trainBox1 S.X S.tab.K t) S.hX (trainBox1_le _ _ _) (ℓA a) (cA a))
    (fun t a ha => hexp a ha)
    (fun t a 𝔗' => fin_ext hTp hp3 hL hLf hreg hβ S (a := 1) (b := 2) (c := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hrA a) (cA a)
      (fun θ hθ => ⟨fun x => tS_ext_tri hP (by decide) (by decide) (by decide) (by decide)
          (by decide) (cA a) (hθ.1 x),
        fun x => tS_mono (proper_ext_tri hP (by decide) (by decide) (by decide) (by decide)
          (by decide) (cA a)) (gens_subset_ext _ _) _ _ _ (hθ.2.1 x),
        fun x => tS_mono (proper_ext_tri hP (by decide) (by decide) (by decide) (by decide)
          (by decide) (cA a)) (gens_subset_ext _ _) _ _ _ (hθ.2.2.1 x),
        fun x => tS_mono (proper_ext_tri hP (by decide) (by decide) (by decide) (by decide)
          (by decide) (cA a)) (gens_subset_ext _ _) _ _ _ (hθ.2.2.2 x)⟩)
      (trainBox1_le _ _ _) 𝔗')

/-- A shift of type 1 at the slot `2`. -/
theorem step_t1s2 (hmono : Mono4 𝒰) (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (b ∧ 𝒰 a b c d) ∨ (a ∧ c ∧ d))
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  have anc : ∀ a, ∃ (r : ℕ) (ℓ : Fin r → G 1 →ₗ[ZMod p] ZMod p)
      (c : Fin r → Tri (ZMod p) (G 0) (G 2) (G 3)), r ≤ S.R ∧ (S.tab.has a →
      ∀ z ∈ (S.tab.N a).s2 ⊓ S.X.s2, ∀ x1 ∈ ((S.tab.N a).s1 ⊓ S.X.s1) ⊓ (S.tab.K a).s1, ∀ x3 ∈ ((S.tab.N a).s3 ⊓ S.X.s3) ⊓ (S.tab.K a).s3, ∀ x4 ∈ ((S.tab.N a).s4 ⊓ S.X.s4) ⊓ (S.tab.K a).s4,
          tenOf (T a) x1 z x3 x4 = phi (S.tab.c a) (S.tab.θ a) x1 z x3 x4 +
            S.tab.E a x1 z x3 x4 + ∑ k, ℓ k z * c k x1 x3 x4) := by
    intro a
    by_cases ha : S.tab.has a
    · obtain ⟨r, ℓ, c, hr, h⟩ := anchor_row2 hmono h4 (tenOf (T a)) (S.tab.c a) (S.tab.θ a)
        (S.tab.E a) (S.tab.hE a ha) (S.tab.N a) (S.tab.K a) S.X (S.tab.row a ha)
      exact ⟨r, ℓ, c, hr.trans (S.tab.hK a ha).2.1, fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun h => absurd h ha⟩
  choose rA ℓA cA hrA hexp using anc
  have hP := S.hs.1
  have hm : ∀ a (i j k : Fin 4), tS S.J S.φ i j k ≤
      tS (extJ S.J (fun _ : Fin (rA a) => ({0, 2, 3} : Finset (Fin 4))))
        (extφ S.φ (fun k => triF 0 2 3 (cA a k))) i j k := fun a i j k =>
    tS_mono (proper_ext_tri hP (by decide) (by decide) (by decide) (by decide) (by decide)
      (cA a)) (gens_subset_ext _ _) i j k
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s2 (fun X K R h => h.2.1) S
    (fun t _ => trainBox2 S.X S.tab.K t) (fun t a => trainBox2_le _ _ _) (fun t a => rfl)
    (fun t a ht ha => (cd4_trainBox2 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (R := S.R) (fun k => S.tab.hK _ (ht k))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
    (CR := 36923523516958) (A := 1) (γ := 1) (by norm_num [CRm]) (by norm_num)
    (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (fun _ _ _ => Box4.le_refl _) (CoefL S.J S.φ)
    (fun a θ => θ.In (tS S.J S.φ 1 2 3) (tS S.J S.φ 0 2 3 ⊔ Submodule.span (ZMod p) (Set.range (cA a))) (tS S.J S.φ 0 1 3) (tS S.J S.φ 0 1 2))
    (fun t a Ta ca θa Ea Na Ka => ∀ z ∈ Na.s2 ⊓ S.X.s2, ∀ x1 ∈ (Na.s1 ⊓ S.X.s1) ⊓ Ka.s1, ∀ x3 ∈ (Na.s3 ⊓ S.X.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ S.X.s4) ⊓ Ka.s4,
          Ta x1 z x3 x4 = phi ca θa x1 z x3 x4 + Ea x1 z x3 x4 +
            ∑ k, ℓA a k z * cA a k x1 x3 x4)
    (fun t a => oneShift1_slot2 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h4 h𝒰' S.X
      (trainBox2 S.X S.tab.K t) S.hX (trainBox2_le _ _ _) (ℓA a) (cA a))
    (fun t a ha => hexp a ha)
    (fun t a 𝔗' => fin_ext hTp hp3 hL hLf hreg hβ S (a := 0) (b := 2) (c := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hrA a) (cA a)
      (fun θ hθ => ⟨fun x => hm a _ _ _ (hθ.1 x),
        fun x => tS_ext_tri hP (by decide) (by decide) (by decide) (by decide)
          (by decide) (cA a) (hθ.2.1 x),
        fun x => hm a _ _ _ (hθ.2.2.1 x),
        fun x => hm a _ _ _ (hθ.2.2.2 x)⟩)
      (trainBox2_le _ _ _) 𝔗')

/-- A shift of type 1 at the slot `3`. -/
theorem step_t1s3 (hmono : Mono4 𝒰) (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (c ∧ 𝒰 a b c d) ∨ (a ∧ b ∧ d))
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  have anc : ∀ a, ∃ (r : ℕ) (ℓ : Fin r → G 2 →ₗ[ZMod p] ZMod p)
      (c : Fin r → Tri (ZMod p) (G 0) (G 1) (G 3)), r ≤ S.R ∧ (S.tab.has a →
      ∀ z ∈ (S.tab.N a).s3 ⊓ S.X.s3, ∀ x1 ∈ ((S.tab.N a).s1 ⊓ S.X.s1) ⊓ (S.tab.K a).s1, ∀ x2 ∈ ((S.tab.N a).s2 ⊓ S.X.s2) ⊓ (S.tab.K a).s2, ∀ x4 ∈ ((S.tab.N a).s4 ⊓ S.X.s4) ⊓ (S.tab.K a).s4,
          tenOf (T a) x1 x2 z x4 = phi (S.tab.c a) (S.tab.θ a) x1 x2 z x4 +
            S.tab.E a x1 x2 z x4 + ∑ k, ℓ k z * c k x1 x2 x4) := by
    intro a
    by_cases ha : S.tab.has a
    · obtain ⟨r, ℓ, c, hr, h⟩ := anchor_row3 hmono h4 (tenOf (T a)) (S.tab.c a) (S.tab.θ a)
        (S.tab.E a) (S.tab.hE a ha) (S.tab.N a) (S.tab.K a) S.X (S.tab.row a ha)
      exact ⟨r, ℓ, c, hr.trans (S.tab.hK a ha).2.2.1, fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun h => absurd h ha⟩
  choose rA ℓA cA hrA hexp using anc
  have hP := S.hs.1
  have hm : ∀ a (i j k : Fin 4), tS S.J S.φ i j k ≤
      tS (extJ S.J (fun _ : Fin (rA a) => ({0, 1, 3} : Finset (Fin 4))))
        (extφ S.φ (fun k => triF 0 1 3 (cA a k))) i j k := fun a i j k =>
    tS_mono (proper_ext_tri hP (by decide) (by decide) (by decide) (by decide) (by decide)
      (cA a)) (gens_subset_ext _ _) i j k
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s3 (fun X K R h => h.2.2.1) S
    (fun t _ => trainBox3 S.X S.tab.K t) (fun t a => trainBox3_le _ _ _) (fun t a => rfl)
    (fun t a ht ha => (cd4_trainBox3 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (R := S.R) (fun k => S.tab.hK _ (ht k))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
    (CR := 36923523516958) (A := 1) (γ := 1) (by norm_num [CRm]) (by norm_num)
    (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (fun _ _ _ => Box4.le_refl _) (CoefL S.J S.φ)
    (fun a θ => θ.In (tS S.J S.φ 1 2 3) (tS S.J S.φ 0 2 3) (tS S.J S.φ 0 1 3 ⊔ Submodule.span (ZMod p) (Set.range (cA a))) (tS S.J S.φ 0 1 2))
    (fun t a Ta ca θa Ea Na Ka => ∀ z ∈ Na.s3 ⊓ S.X.s3, ∀ x1 ∈ (Na.s1 ⊓ S.X.s1) ⊓ Ka.s1, ∀ x2 ∈ (Na.s2 ⊓ S.X.s2) ⊓ Ka.s2, ∀ x4 ∈ (Na.s4 ⊓ S.X.s4) ⊓ Ka.s4,
          Ta x1 x2 z x4 = phi ca θa x1 x2 z x4 + Ea x1 x2 z x4 +
            ∑ k, ℓA a k z * cA a k x1 x2 x4)
    (fun t a => oneShift1_slot3 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h4 h𝒰' S.X
      (trainBox3 S.X S.tab.K t) S.hX (trainBox3_le _ _ _) (ℓA a) (cA a))
    (fun t a ha => hexp a ha)
    (fun t a 𝔗' => fin_ext hTp hp3 hL hLf hreg hβ S (a := 0) (b := 1) (c := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hrA a) (cA a)
      (fun θ hθ => ⟨fun x => hm a _ _ _ (hθ.1 x),
        fun x => hm a _ _ _ (hθ.2.1 x),
        fun x => tS_ext_tri hP (by decide) (by decide) (by decide) (by decide)
          (by decide) (cA a) (hθ.2.2.1 x),
        fun x => hm a _ _ _ (hθ.2.2.2 x)⟩)
      (trainBox3_le _ _ _) 𝔗')

/-- A shift of type 1 at the slot `4`. -/
theorem step_t1s4 (hmono : Mono4 𝒰) (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (d ∧ 𝒰 a b c d) ∨ (a ∧ b ∧ c))
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  have anc : ∀ a, ∃ (r : ℕ) (ℓ : Fin r → G 3 →ₗ[ZMod p] ZMod p)
      (c : Fin r → Tri (ZMod p) (G 0) (G 1) (G 2)), r ≤ S.R ∧ (S.tab.has a →
      ∀ z ∈ (S.tab.N a).s4 ⊓ S.X.s4, ∀ x1 ∈ ((S.tab.N a).s1 ⊓ S.X.s1) ⊓ (S.tab.K a).s1, ∀ x2 ∈ ((S.tab.N a).s2 ⊓ S.X.s2) ⊓ (S.tab.K a).s2, ∀ x3 ∈ ((S.tab.N a).s3 ⊓ S.X.s3) ⊓ (S.tab.K a).s3,
          tenOf (T a) x1 x2 x3 z = phi (S.tab.c a) (S.tab.θ a) x1 x2 x3 z +
            S.tab.E a x1 x2 x3 z + ∑ k, ℓ k z * c k x1 x2 x3) := by
    intro a
    by_cases ha : S.tab.has a
    · obtain ⟨r, ℓ, c, hr, h⟩ := anchor_row4 hmono h4 (tenOf (T a)) (S.tab.c a) (S.tab.θ a)
        (S.tab.E a) (S.tab.hE a ha) (S.tab.N a) (S.tab.K a) S.X (S.tab.row a ha)
      exact ⟨r, ℓ, c, hr.trans (S.tab.hK a ha).2.2.2, fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun h => absurd h ha⟩
  choose rA ℓA cA hrA hexp using anc
  have hP := S.hs.1
  have hm : ∀ a (i j k : Fin 4), tS S.J S.φ i j k ≤
      tS (extJ S.J (fun _ : Fin (rA a) => ({0, 1, 2} : Finset (Fin 4))))
        (extφ S.φ (fun k => triF 0 1 2 (cA a k))) i j k := fun a i j k =>
    tS_mono (proper_ext_tri hP (by decide) (by decide) (by decide) (by decide) (by decide)
      (cA a)) (gens_subset_ext _ _) i j k
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s4 (fun X K R h => h.2.2.2) S
    (fun t _ => trainBox4 S.X S.tab.K t) (fun t a => trainBox4_le _ _ _) (fun t a => rfl)
    (fun t a ht ha => (cd4_trainBox4 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (R := S.R) (fun k => S.tab.hK _ (ht k))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
    (CR := 36923523516958) (A := 1) (γ := 1) (by norm_num [CRm]) (by norm_num)
    (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (fun _ _ _ => Box4.le_refl _) (CoefL S.J S.φ)
    (fun a θ => θ.In (tS S.J S.φ 1 2 3) (tS S.J S.φ 0 2 3) (tS S.J S.φ 0 1 3) (tS S.J S.φ 0 1 2 ⊔ Submodule.span (ZMod p) (Set.range (cA a))))
    (fun t a Ta ca θa Ea Na Ka => ∀ z ∈ Na.s4 ⊓ S.X.s4, ∀ x1 ∈ (Na.s1 ⊓ S.X.s1) ⊓ Ka.s1, ∀ x2 ∈ (Na.s2 ⊓ S.X.s2) ⊓ Ka.s2, ∀ x3 ∈ (Na.s3 ⊓ S.X.s3) ⊓ Ka.s3,
          Ta x1 x2 x3 z = phi ca θa x1 x2 x3 z + Ea x1 x2 x3 z +
            ∑ k, ℓA a k z * cA a k x1 x2 x3)
    (fun t a => oneShift1_slot4 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h4 h𝒰' S.X
      (trainBox4 S.X S.tab.K t) S.hX (trainBox4_le _ _ _) (ℓA a) (cA a))
    (fun t a ha => hexp a ha)
    (fun t a 𝔗' => fin_ext hTp hp3 hL hLf hreg hβ S (a := 0) (b := 1) (c := 2) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hrA a) (cA a)
      (fun θ hθ => ⟨fun x => hm a _ _ _ (hθ.1 x),
        fun x => hm a _ _ _ (hθ.2.1 x),
        fun x => hm a _ _ _ (hθ.2.2.1 x),
        fun x => tS_ext_tri hP (by decide) (by decide) (by decide) (by decide)
          (by decide) (cA a) (hθ.2.2.2 x)⟩)
      (trainBox4_le _ _ _) 𝔗')

/-! ### Types 2 and 3 -/

/-- A shift of type 2 at the slot `1`. -/
theorem step_t2s1 (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 True b c d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ a → (c ∨ d) ∧ (b ∨ d) ∧ (b ∨ c))
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s1 (fun X K R h => h.1) S
    (fun t a => shiftBox1 S.X S.tab.K t a) (fun t a => shiftBox1_le _ _ _ _) (fun t a => rfl)
    (fun t a ht ha => cd4_shiftBox1 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (a := a) (R := S.R) (fun k => S.tab.hK _ (ht k)) (S.tab.hK a ha))
    (CR := 23224896292167062) (A := 1) (γ := 2) (by norm_num [CRm]) (by norm_num)
    (fun Kh _ Kb => binf Kh Kb) kop2_le (CoefL S.J S.φ) (fun _ => TernL S.J S.φ)
    (fun t a _ _ _ _ _ Ka => (shiftBox1 S.X S.tab.K t a).s2 ≤ Ka.s2 ∧ (shiftBox1 S.X S.tab.K t a).s3 ≤ Ka.s3 ∧ (shiftBox1 S.X S.tab.K t a).s4 ≤ Ka.s4)
    (fun t a => oneShift2_slot1 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h3 h𝒰' hbt S.X
      (shiftBox1 S.X S.tab.K t a) S.hX (shiftBox1_le _ _ _ _))
    (fun t a ha => ⟨inf_le_right, inf_le_right, inf_le_right⟩)
    (fun t a 𝔗' => fin_same hTp hp3 hL hLf hreg hβ S (shiftBox1_le _ _ _ _) 𝔗')

/-- A shift of type 2 at the slot `2`. -/
theorem step_t2s2 (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a True c d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ b → (c ∨ d) ∧ (a ∨ d) ∧ (a ∨ c))
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s2 (fun X K R h => h.2.1) S
    (fun t a => shiftBox2 S.X S.tab.K t a) (fun t a => shiftBox2_le _ _ _ _) (fun t a => rfl)
    (fun t a ht ha => cd4_shiftBox2 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (a := a) (R := S.R) (fun k => S.tab.hK _ (ht k)) (S.tab.hK a ha))
    (CR := 23224896292167062) (A := 1) (γ := 2) (by norm_num [CRm]) (by norm_num)
    (fun Kh _ Kb => binf Kh Kb) kop2_le (CoefL S.J S.φ) (fun _ => TernL S.J S.φ)
    (fun t a _ _ _ _ _ Ka => (shiftBox2 S.X S.tab.K t a).s1 ≤ Ka.s1 ∧ (shiftBox2 S.X S.tab.K t a).s3 ≤ Ka.s3 ∧ (shiftBox2 S.X S.tab.K t a).s4 ≤ Ka.s4)
    (fun t a => oneShift2_slot2 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h3 h𝒰' hbt S.X
      (shiftBox2 S.X S.tab.K t a) S.hX (shiftBox2_le _ _ _ _))
    (fun t a ha => ⟨inf_le_right, inf_le_right, inf_le_right⟩)
    (fun t a 𝔗' => fin_same hTp hp3 hL hLf hreg hβ S (shiftBox2_le _ _ _ _) 𝔗')

/-- A shift of type 2 at the slot `3`. -/
theorem step_t2s3 (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a b True d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ c → (b ∨ d) ∧ (a ∨ d) ∧ (a ∨ b))
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s3 (fun X K R h => h.2.2.1) S
    (fun t a => shiftBox3 S.X S.tab.K t a) (fun t a => shiftBox3_le _ _ _ _) (fun t a => rfl)
    (fun t a ht ha => cd4_shiftBox3 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (a := a) (R := S.R) (fun k => S.tab.hK _ (ht k)) (S.tab.hK a ha))
    (CR := 23224896292167062) (A := 1) (γ := 2) (by norm_num [CRm]) (by norm_num)
    (fun Kh _ Kb => binf Kh Kb) kop2_le (CoefL S.J S.φ) (fun _ => TernL S.J S.φ)
    (fun t a _ _ _ _ _ Ka => (shiftBox3 S.X S.tab.K t a).s1 ≤ Ka.s1 ∧ (shiftBox3 S.X S.tab.K t a).s2 ≤ Ka.s2 ∧ (shiftBox3 S.X S.tab.K t a).s4 ≤ Ka.s4)
    (fun t a => oneShift2_slot3 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h3 h𝒰' hbt S.X
      (shiftBox3 S.X S.tab.K t a) S.hX (shiftBox3_le _ _ _ _))
    (fun t a ha => ⟨inf_le_right, inf_le_right, inf_le_right⟩)
    (fun t a 𝔗' => fin_same hTp hp3 hL hLf hreg hβ S (shiftBox3_le _ _ _ _) 𝔗')

/-- A shift of type 3 at the slot `1`. -/
theorem step_t3s1 (hmono : Mono4 𝒰)
    (h2 : ∀ a b c d : Prop, Pat2 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 True b c d)
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s1 (fun X K R h => h.1) S
    (fun t a => shiftBox1 S.X S.tab.K t a) (fun t a => shiftBox1_le _ _ _ _) (fun t a => rfl)
    (fun t a ht ha => cd4_shiftBox1 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (a := a) (R := S.R) (fun k => S.tab.hK _ (ht k)) (S.tab.hK a ha))
    (CR := 7130043161695288268) (A := 2) (γ := 1) (by norm_num [CRm]) (by norm_num)
    (fun Kh _ Kb => binf Kh Kb) kop2_le (CoefL S.J S.φ) (fun _ => TernL S.J S.φ)
    (fun t a _ _ _ _ _ Ka => (shiftBox1 S.X S.tab.K t a).s2 ≤ Ka.s2 ∧ (shiftBox1 S.X S.tab.K t a).s3 ≤ Ka.s3 ∧ (shiftBox1 S.X S.tab.K t a).s4 ≤ Ka.s4)
    (fun t a => oneShift3_slot1 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h2 h𝒰' S.X
      (shiftBox1 S.X S.tab.K t a) S.hX (shiftBox1_le _ _ _ _))
    (fun t a ha => ⟨inf_le_right, inf_le_right, inf_le_right⟩)
    (fun t a 𝔗' => fin_same hTp hp3 hL hLf hreg hβ S (shiftBox1_le _ _ _ _) 𝔗')

/-- A shift of type 3 at the slot `2`. -/
theorem step_t3s2 (hmono : Mono4 𝒰)
    (h2 : ∀ a b c d : Prop, Pat2 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a True c d)
    (S : St T J₀ φ₀ L 𝒰) : StepAt ω β 𝒰' S := by
  classical
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp3
  exact step_gen hTp hp3 hL hLf hreg hβ Box4.s2 (fun X K R h => h.2.1) S
    (fun t a => shiftBox2 S.X S.tab.K t a) (fun t a => shiftBox2_le _ _ _ _) (fun t a => rfl)
    (fun t a ht ha => cd4_shiftBox2 (X₀ := S.X) (Y := toBox4 (yBox S.J S.φ)) (K := S.tab.K)
      (t := t) (a := a) (R := S.R) (fun k => S.tab.hK _ (ht k)) (S.tab.hK a ha))
    (CR := 7130043161695288268) (A := 2) (γ := 1) (by norm_num [CRm]) (by norm_num)
    (fun Kh _ Kb => binf Kh Kb) kop2_le (CoefL S.J S.φ) (fun _ => TernL S.J S.φ)
    (fun t a _ _ _ _ _ Ka => (shiftBox2 S.X S.tab.K t a).s1 ≤ Ka.s1 ∧ (shiftBox2 S.X S.tab.K t a).s3 ≤ Ka.s3 ∧ (shiftBox2 S.X S.tab.K t a).s4 ≤ Ka.s4)
    (fun t a => oneShift3_slot2 hF (fixedOf (slopes4_of_strong hL S.hs)) hLf hmono h2 h𝒰' S.X
      (shiftBox2 S.X S.tab.K t a) S.hX (shiftBox2_le _ _ _ _))
    (fun t a ha => ⟨inf_le_right, inf_le_right, inf_le_right⟩)
    (fun t a 𝔗' => fin_same hTp hp3 hL hLf hreg hβ S (shiftBox2_le _ _ _ _) 𝔗')

end St

end RestrictedKAP.PIT.Thm14.S5.Final
