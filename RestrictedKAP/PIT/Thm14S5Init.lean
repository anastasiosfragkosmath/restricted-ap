module

public import RestrictedKAP.PIT.Thm14S5TransferReg

/-!
# (S5) at arity four: the initial state from (S4) (§3 of `Thm14S5.lean`)

Item 3 of §8 of `Thm14S5.lean`.  Everything here is proved (no `sorry`, no hypothesis left).

* `tabOf hs hT 𝔗 𝒦 h𝒦 : Table (fixedOf hs) 𝒦 R₀`: the canonical table of (S4) built from the
  initial table `𝔗 : Tab4 J₀ φ₀ T R₀` of (S1), for a subspace `𝒦` of labels with a row:
  `T h = tenOf (T h)`, `U h = K_h ⊓ yBox`, the products padded by zeros to `R₀` (`padA2`, …,
  `padB4`; these do not depend on `𝒦`).
* `anchJ n R₀`, `anchφ 𝔗 l2 l3 l4`: the `6 n R₀` binary forms of the anchors of the three cuts
  (the factors of the padded products of the labels of the lists `l2, l3, l4`), and
  `initJ`, `initφ`: the list `𝔏' = 𝔏₀ ++ anchors`.  `proper_init`, `gens_init`, `genLE_init`,
  `wlen_init` (`wlen ω 𝔏' = wlen ω 𝔏₀ + 6 n R₀ ω`), `yBox_init_le`.
* `init_state`: **the state after (S4)**, from `s4_cuts`: there are three lists of `n` anchors
  in `𝒦` and `r` with `(2p - 1)^n r ≤ p^n R₀` such that every `h ∈ 𝒦` has a row
  `Holds (tenOf (T h)) c θ E ⊤ N_h (yBox 𝔏₀) 𝒰₀`, `𝒰₀ = {[4]}`, with free box `⊤`, kernel box
  `N_h ≤ yBox 𝔏₀` of codimension `≤ R₁ = R₀ + 3 budget p (Ct (1 + R₀)) n`, binary coefficients in
  the spaces of `𝔏'`, ternary coefficients in the spaces of `𝔏₀` (hence of `𝔏'`), and
  `E` a sum of `k₂, k₃, k₄ ≤ r` binary-binary products.
* `init_state_reg`: the same after the regularization of `𝔏'` (`transfer_reg`): a list strong at
  `L'`, the rows in the format of `shift{1,2,3}_slot1`, on the fixed box
  `yBox 𝔏₀ ⊓ yBox 𝔏''` (which is the box `yBox 𝔏''`: `yBox 𝔏'' ≤ yBox 𝔏₀`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5.Init
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S4 RestrictedKAP.PIT.Thm14.S5.Transfer

/-! ### Padding -/

/-- A family indexed by `Fin e`, padded by zeros to `Fin R`. -/
def pad {α : Type} [Zero α] {e : ℕ} (R : ℕ) (f : Fin e → α) : Fin R → α :=
  fun i => if h : i.1 < e then f ⟨i.1, h⟩ else 0

theorem sum_dite_fin {K : Type} [AddCommMonoid K] {e R : ℕ} (he : e ≤ R) (f : Fin e → K) :
    ∑ i : Fin R, (if h : i.1 < e then f ⟨i.1, h⟩ else 0) = ∑ j, f j := by
  have h1 : ∑ j, f j = ∑ j : Fin e,
      (fun i : Fin R => if h : i.1 < e then f ⟨i.1, h⟩ else 0) (Fin.castLE he j) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp
  have h2 := Finset.sum_map Finset.univ ⟨Fin.castLE he, Fin.castLE_injective he⟩
    (fun i : Fin R => if h : i.1 < e then f ⟨i.1, h⟩ else 0)
  rw [h1]
  refine Eq.trans ?_ h2
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
  rw [dif_neg]
  intro h
  exact hi (Finset.mem_map.2 ⟨⟨i.1, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- The sum of the padded products is the sum of the products. -/
theorem sum_pad {F A B C D : Type} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D] {e R : ℕ}
    (he : e ≤ R) (P : Fin e → Bil F A B) (Q : Fin e → Bil F C D) (a : A) (b : B) (c : C)
    (d : D) : ∑ i, pad R P i a b * pad R Q i c d = ∑ j, P j a b * Q j c d := by
  rw [← sum_dite_fin he (fun j => P j a b * Q j c d)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold pad
  split_ifs
  · rfl
  · simp

theorem cdim_le_quot {F E : Type} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (Y K : Submodule F E) : cdim Y (K ⊓ Y) ≤ finrank F (E ⧸ K) := by
  have h1 := cdim_inf_self Y K
  have h2 := cdim_mono_left (le_top : Y ≤ ⊤) K
  have h3 := cdim_add (⊤ : Submodule F E) K
  have h4 := Submodule.finrank_quotient_add_finrank K
  rw [inf_top_eq, finrank_top] at h3
  omega

section Tab

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]
  {T : Λ → (∀ i, G i) → ZMod p} {R₀ : ℕ}

/-! ### The padded products of the initial table (independent of the subspace of labels) -/

open Classical in
/-- The first factors of the products of the cut `12|34`, padded to `R₀`. -/
def padA2 (𝔗 : Tab4 J₀ φ₀ T R₀) (h : Λ) : Fin R₀ → Bil (ZMod p) (G 0) (G 1) :=
  if hh : 𝔗.has h then pad R₀ (𝔗.row h hh).A2 else 0

open Classical in
/-- The second factors of the products of the cut `12|34`, padded to `R₀`. -/
def padB2 (𝔗 : Tab4 J₀ φ₀ T R₀) (h : Λ) : Fin R₀ → Bil (ZMod p) (G 2) (G 3) :=
  if hh : 𝔗.has h then pad R₀ (𝔗.row h hh).B2 else 0

open Classical in
/-- The first factors of the products of the cut `13|24`, padded to `R₀`. -/
def padA3 (𝔗 : Tab4 J₀ φ₀ T R₀) (h : Λ) : Fin R₀ → Bil (ZMod p) (G 0) (G 2) :=
  if hh : 𝔗.has h then pad R₀ (𝔗.row h hh).A3 else 0

open Classical in
/-- The second factors of the products of the cut `13|24`, padded to `R₀`. -/
def padB3 (𝔗 : Tab4 J₀ φ₀ T R₀) (h : Λ) : Fin R₀ → Bil (ZMod p) (G 1) (G 3) :=
  if hh : 𝔗.has h then pad R₀ (𝔗.row h hh).B3 else 0

open Classical in
/-- The first factors of the products of the cut `14|23`, padded to `R₀`. -/
def padA4 (𝔗 : Tab4 J₀ φ₀ T R₀) (h : Λ) : Fin R₀ → Bil (ZMod p) (G 0) (G 3) :=
  if hh : 𝔗.has h then pad R₀ (𝔗.row h hh).A4 else 0

open Classical in
/-- The second factors of the products of the cut `14|23`, padded to `R₀`. -/
def padB4 (𝔗 : Tab4 J₀ φ₀ T R₀) (h : Λ) : Fin R₀ → Bil (ZMod p) (G 1) (G 2) :=
  if hh : 𝔗.has h then pad R₀ (𝔗.row h hh).B4 else 0

/-! ### The canonical table of (S4) -/

open Classical in
/-- **The canonical table of (S4) from the initial table of (S1)** (§3 of `Thm14S5.lean`). -/
def tabOf {L : ℕ} (hs : Slopes4 J₀ φ₀ L) (hT : IsTensorPencil p T) (𝔗 : Tab4 J₀ φ₀ T R₀)
    (𝒦 : Submodule (ZMod p) Λ) (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h) : Table (fixedOf hs) 𝒦 R₀ where
  T := fun h => tenOf (T h)
  hadd := fun h _ a _ => tenOf_add hT h a
  U := fun h => if hh : 𝔗.has h then
    ⟨(𝔗.row h hh).K 0 ⊓ yBox J₀ φ₀ 0, (𝔗.row h hh).K 1 ⊓ yBox J₀ φ₀ 1,
      (𝔗.row h hh).K 2 ⊓ yBox J₀ φ₀ 2, (𝔗.row h hh).K 3 ⊓ yBox J₀ φ₀ 3⟩
    else toBox4 (yBox J₀ φ₀)
  hUY := fun h hh => by
    rw [dif_pos (h𝒦 h hh)]
    exact ⟨inf_le_right, inf_le_right, inf_le_right, inf_le_right⟩
  hUc := fun h hh => by
    rw [dif_pos (h𝒦 h hh)]
    have hc := (𝔗.row h (h𝒦 h hh)).hcount
    rw [Fin.sum_univ_four] at hc
    have h0 := cdim_le_quot (yBox J₀ φ₀ 0) ((𝔗.row h (h𝒦 h hh)).K 0)
    have h1 := cdim_le_quot (yBox J₀ φ₀ 1) ((𝔗.row h (h𝒦 h hh)).K 1)
    have h2 := cdim_le_quot (yBox J₀ φ₀ 2) ((𝔗.row h (h𝒦 h hh)).K 2)
    have h3 := cdim_le_quot (yBox J₀ φ₀ 3) ((𝔗.row h (h𝒦 h hh)).K 3)
    show cdim (yBox J₀ φ₀ 0) ((𝔗.row h (h𝒦 h hh)).K 0 ⊓ yBox J₀ φ₀ 0) +
      cdim (yBox J₀ φ₀ 1) ((𝔗.row h (h𝒦 h hh)).K 1 ⊓ yBox J₀ φ₀ 1) +
      cdim (yBox J₀ φ₀ 2) ((𝔗.row h (h𝒦 h hh)).K 2 ⊓ yBox J₀ φ₀ 2) +
      cdim (yBox J₀ φ₀ 3) ((𝔗.row h (h𝒦 h hh)).K 3 ⊓ yBox J₀ φ₀ 3) ≤ R₀
    omega
  τ2 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).τ2 else 0
  τ3 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).τ3 else 0
  τ4 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).τ4 else 0
  σ23 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).σ23 else 0
  σ24 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).σ24 else 0
  σ34 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).σ34 else 0
  hτ2 := fun h hh c d => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hτ2 c d
  hτ3 := fun h hh c d => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hτ3 c d
  hτ4 := fun h hh c d => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hτ4 c d
  hσ23 := fun h hh c d => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hσ23 c d
  hσ24 := fun h hh c d => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hσ24 c d
  hσ34 := fun h hh c d => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hσ34 c d
  θ1 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).θ1 else 0
  θ2 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).θ2 else 0
  θ3 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).θ3 else 0
  θ4 := fun h => if hh : 𝔗.has h then (𝔗.row h hh).θ4 else 0
  hθ1 := fun h hh x => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hθ1 x
  hθ2 := fun h hh x => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hθ2 x
  hθ3 := fun h hh x => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hθ3 x
  hθ4 := fun h hh x => by rw [dif_pos (h𝒦 h hh)]; exact (𝔗.row h _).hθ4 x
  A2 := padA2 𝔗
  B2 := padB2 𝔗
  A3 := padA3 𝔗
  B3 := padB3 𝔗
  A4 := padA4 𝔗
  B4 := padB4 𝔗
  hrel := fun h hh x1 h1 x2 h2 x3 h3 x4 h4 => by
    have hh' := h𝒦 h hh
    rw [dif_pos hh'] at h1 h2 h3 h4
    simp only [dif_pos hh', padA2, padB2, padA3, padB3, padA4, padB4]
    have hc := (𝔗.row h hh').hcount
    rw [sum_pad (by omega), sum_pad (by omega), sum_pad (by omega)]
    rw [tenOf_apply (hT.2 h)]
    have hs' := (𝔗.row h hh').hsum (vec4 x1 x2 x3 x4) (fun i => by
      fin_cases i
      · exact h1.2
      · exact h2.2
      · exact h3.2
      · exact h4.2)
    have hA : ∑ s, (𝔗.row h hh').A s (vec4 x1 x2 x3 x4) = 0 :=
      Finset.sum_eq_zero (fun s _ => (𝔗.row h hh').hvan s _ (by
        fin_cases s
        · exact h1.1
        · exact h2.1
        · exact h3.1
        · exact h4.1))
    rw [hA] at hs'
    simp only [vec4_0, vec4_1, vec4_2, vec4_3] at hs'
    rw [hs']
    ring

/-! ### The list of the anchors -/

/-- The supports of the binary forms of the anchors: `6 n R₀` forms, on the six pairs. -/
def anchJ (n R₀ : ℕ) : Fin 6 × Fin n × Fin R₀ → Finset (Fin 4) := fun q =>
  match q.1 with
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {0, 2}
  | 3 => {1, 3}
  | 4 => {0, 3}
  | 5 => {1, 2}

/-- The binary forms of the anchors: the factors of the padded products of the labels of the
three lists of anchors (the label `0` if a list is too short). -/
def anchφ {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀) (l2 l3 l4 : List Λ) :
    Fin 6 × Fin n × Fin R₀ → (∀ i, G i) → ZMod p := fun q =>
  match q.1 with
  | 0 => bilF 0 1 (padA2 𝔗 (l2.getD q.2.1 0) q.2.2)
  | 1 => bilF 2 3 (padB2 𝔗 (l2.getD q.2.1 0) q.2.2)
  | 2 => bilF 0 2 (padA3 𝔗 (l3.getD q.2.1 0) q.2.2)
  | 3 => bilF 1 3 (padB3 𝔗 (l3.getD q.2.1 0) q.2.2)
  | 4 => bilF 0 3 (padA4 𝔗 (l4.getD q.2.1 0) q.2.2)
  | 5 => bilF 1 2 (padB4 𝔗 (l4.getD q.2.1 0) q.2.2)

/-- The supports of the list `𝔏' = 𝔏₀ ++ anchors` after (S4). -/
def initJ (J₀ : Fin m₀ → Finset (Fin 4)) (n R₀ : ℕ) :
    Fin (Fintype.card (Fin m₀ ⊕ (Fin 6 × Fin n × Fin R₀))) → Finset (Fin 4) :=
  extJ J₀ (anchJ n R₀)

/-- The forms of the list `𝔏' = 𝔏₀ ++ anchors` after (S4). -/
def initφ {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀) (l2 l3 l4 : List Λ) :
    Fin (Fintype.card (Fin m₀ ⊕ (Fin 6 × Fin n × Fin R₀))) → (∀ i, G i) → ZMod p :=
  extφ φ₀ (anchφ (n := n) 𝔗 l2 l3 l4)

theorem anch_proper {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀) (l2 l3 l4 : List Λ)
    (q : Fin 6 × Fin n × Fin R₀) :
    (anchJ n R₀ q).Nonempty ∧ (anchJ n R₀ q)ᶜ.Nonempty ∧
      IsFormOn p (anchJ n R₀ q) (anchφ 𝔗 l2 l3 l4 q) := by
  obtain ⟨t, i, e⟩ := q
  fin_cases t
  · exact ⟨(by decide : ({0, 1} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 1} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 0) (b := 1) (by decide) _⟩
  · exact ⟨(by decide : ({2, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({2, 3} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 2) (b := 3) (by decide) _⟩
  · exact ⟨(by decide : ({0, 2} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 2} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 0) (b := 2) (by decide) _⟩
  · exact ⟨(by decide : ({1, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({1, 3} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 1) (b := 3) (by decide) _⟩
  · exact ⟨(by decide : ({0, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 3} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 0) (b := 3) (by decide) _⟩
  · exact ⟨(by decide : ({1, 2} : Finset (Fin 4)).Nonempty),
      (by decide : ({1, 2} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 1) (b := 2) (by decide) _⟩

theorem anch_card (n R₀ : ℕ) (q : Fin 6 × Fin n × Fin R₀) : (anchJ n R₀ q).card = 2 := by
  obtain ⟨t, i, e⟩ := q
  fin_cases t <;> rfl

/-- The list after (S4) is a list of proper factors. -/
theorem proper_init (hP : ProperFactors p J₀ φ₀) {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀)
    (l2 l3 l4 : List Λ) : ProperFactors p (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) :=
  proper_ext hP (anch_proper 𝔗 l2 l3 l4)

theorem gens_init {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀) (l2 l3 l4 : List Λ) :
    gens (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) =
      gens J₀ φ₀ ∪ Set.range (fun q => (anchJ n R₀ q, anchφ (n := n) 𝔗 l2 l3 l4 q)) :=
  gens_ext _ _

theorem genLE_init {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀) (l2 l3 l4 : List Λ) :
    GenLE p (gens J₀ φ₀) (gens (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4)) :=
  genLE_ext _ _

/-- The weighted length of the list after (S4): `6 n R₀` new binary forms. -/
theorem wlen_init (ω : ℝ) (n R₀ : ℕ) :
    wlen ω (initJ J₀ n R₀) = wlen ω J₀ + (6 * n * R₀ : ℕ) * ω := by
  unfold initJ
  rw [wlen_ext_card ω _ 2 (anch_card n R₀)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  norm_num

theorem yBox_init_le (hP : ProperFactors p J₀ φ₀) {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀)
    (l2 l3 l4 : List Λ) (u : Fin 4) :
    yBox (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) u ≤ yBox J₀ φ₀ u :=
  yBox_le_of_genLE hP (proper_init hP 𝔗 l2 l3 l4) (genLE_init 𝔗 l2 l3 l4) u

/-- An element of a list of length `n` is `getD` at an index `< n`. -/
theorem mem_getD {l : List Λ} {n : ℕ} (hl : l.length = n) {a : Λ} (ha : a ∈ l) :
    ∃ k : Fin n, l.getD k.1 0 = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact ⟨⟨i, hl ▸ hi⟩, by simp [List.getD_eq_getElem?_getD, hi]⟩

/-- The span of the anchors' factors lies in the space of the list after (S4). -/
theorem dsp_le_init (hP : ProperFactors p J₀ φ₀) {n : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀)
    (l2 l3 l4 : List Λ) {a b : Fin 4} (hab : a ≠ b) (t : Fin 6)
    (Af : Λ → Fin R₀ → Bil (ZMod p) (G a) (G b)) (l : List Λ) (hl : l.length = n)
    (hJ : ∀ i e, anchJ n R₀ (t, i, e) = {a, b})
    (hφ : ∀ i e, anchφ (n := n) 𝔗 l2 l3 l4 (t, i, e) = bilF a b (Af (l.getD i.1 0) e)) :
    Dsp (qS J₀ φ₀ a b) Af l ≤ qS (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) a b := by
  have hPe := proper_init hP (n := n) 𝔗 l2 l3 l4
  refine sup_le (qS_mono hPe (gens_subset_ext _ _) a b) (Submodule.span_le.2 ?_)
  rintro q ⟨x, hx, e, rfl⟩
  obtain ⟨k, rfl⟩ := mem_getD hl hx
  exact bil_mem_qS_ext hPe hab _ (t, k, e) (hJ k e) (hφ k e)

end Tab

/-! ### The state after (S4) -/

section Main

variable {p : ℕ} [Fact p.Prime]

/-- The pattern family `𝒰₀ = {[4]}` of the initial state. -/
def U0 (a b c d : Prop) : Prop := a ∧ b ∧ c ∧ d

theorem mono4_U0 : Mono4 U0 :=
  fun a b c d a' b' c' d' ha hb hc hd h => ⟨ha h.1, hb h.2.1, hc h.2.2.1, hd h.2.2.2⟩

/-- The free box of the initial state. -/
def topBox (F : Type) [Field F] (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1]
    [AddCommGroup X2] [Module F X2] [AddCommGroup X3] [Module F X3] [AddCommGroup X4]
    [Module F X4] : Box4 F X1 X2 X3 X4 := ⟨⊤, ⊤, ⊤, ⊤⟩

theorem cd4_topBox {F : Type} [Field F] {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1]
    [FiniteDimensional F X1] [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
    [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3] [AddCommGroup X4] [Module F X4]
    [FiniteDimensional F X4] (X₀ : Box4 F X1 X2 X3 X4) : cd4 X₀ (topBox F X1 X2 X3 X4) = 0 := by
  simp [cd4, topBox, cdim_top]

/-- **The state after (S4)** (§3 of `Thm14S5.lean`), from `s4_cuts`.  `Ct` depends on `p` only.
For a list with the tensor slopes `L ≥ 866602`, an initial table `𝔗` of relative rank `R₀` and a
subspace `𝒦` of labels with a row, and every `n`: three lists of `n` anchors in `𝒦` and `r`
with `(2p - 1)^n r ≤ p^n R₀` such that every `h ∈ 𝒦` has a row for the family `𝒰₀ = {[4]}` on
the fixed box `yBox 𝔏₀`, with free box `⊤`, kernel box `N ≤ yBox 𝔏₀` of codimension
`≤ R₀ + 3 budget p (Ct (1 + R₀)) n`, binary coefficients in the spaces of the list
`𝔏' = 𝔏₀ ++ anchors` (`initJ`, `initφ`), ternary coefficients in the spaces of `𝔏₀` and
`k₂, k₃, k₄ ≤ r` binary-binary products. -/
theorem init_state (hp : 3 ≤ p) : ∃ Ct : ℕ,
    ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p) (hT : IsTensorPencil p T)
      (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
      (hP : ProperFactors p J₀ φ₀) (L : ℕ) (hs : Slopes4 J₀ φ₀ L) (hL : 866602 ≤ L)
      (R₀ : ℕ) (𝔗 : Tab4 J₀ φ₀ T R₀) (𝒦 : Submodule (ZMod p) Λ) (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h)
      (n : ℕ),
      ∃ l2 l3 l4 : List Λ, (l2.length = n ∧ l3.length = n ∧ l4.length = n) ∧
        ((∀ a ∈ l2, a ∈ 𝒦) ∧ (∀ a ∈ l3, a ∈ 𝒦) ∧ (∀ a ∈ l4, a ∈ 𝒦)) ∧
        ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R₀ ∧
          ∀ h ∈ 𝒦, ∃ (N : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (E : G 0 → G 1 → G 2 → G 3 → ZMod p) (k2 k3 k4 : ℕ),
            N.le (toBox4 (yBox J₀ φ₀)) ∧
            cd4 (toBox4 (yBox J₀ φ₀)) N ≤ R₀ + 3 * budget p (Ct * (1 + R₀)) n ∧
            (k2 ≤ r ∧ k3 ≤ r ∧ k4 ≤ r) ∧ BB E k2 k3 k4 ∧
            CoefL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) c ∧
            TernL J₀ φ₀ θ ∧ TernL (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) θ ∧
            Holds (tenOf (T h)) c θ E (topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) N
              (toBox4 (yBox J₀ φ₀)) U0 := by
  classical
  obtain ⟨Ct, hcuts⟩ := s4_cuts (p := p) hp
  refine ⟨Ct, ?_⟩
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hP L hs hL R₀ 𝔗 𝒦 h𝒦 n
  set 𝕋 : Table (fixedOf hs) 𝒦 R₀ := tabOf hs hT 𝔗 𝒦 h𝒦 with h𝕋
  obtain ⟨l2, l3, l4, hlen, hin, r, hr, H⟩ :=
    hcuts (G 0) (G 1) (G 2) (G 3) Λ (fixedOf hs) hL 𝒦 R₀ 𝕋 n
  refine ⟨l2, l3, l4, hlen, hin, r, hr, fun h hh => ?_⟩
  obtain ⟨N, hNY, hcd, k2, k3, k4, hk, ρ2, ρ3, ρ4, ρ23, ρ24, ρ34, A2, B2, A3, B3, A4, B4,
    ⟨q2, q3, q4, q23, q24, q34⟩, hrel⟩ := H h hh
  have hPe := proper_init hP (n := n) 𝔗 l2 l3 l4
  have d12 : Dsp (qS J₀ φ₀ 0 1) (padA2 𝔗) l2 ≤ qS (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) 0 1 :=
    dsp_le_init hP 𝔗 l2 l3 l4 (by decide) 0 (padA2 𝔗) l2 hlen.1 (fun i e => rfl)
      (fun i e => rfl)
  have d34 : Dsp (qS J₀ φ₀ 2 3) (padB2 𝔗) l2 ≤ qS (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) 2 3 :=
    dsp_le_init hP 𝔗 l2 l3 l4 (by decide) 1 (padB2 𝔗) l2 hlen.1 (fun i e => rfl)
      (fun i e => rfl)
  have d13 : Dsp (qS J₀ φ₀ 0 2) (padA3 𝔗) l3 ≤ qS (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) 0 2 :=
    dsp_le_init hP 𝔗 l2 l3 l4 (by decide) 2 (padA3 𝔗) l3 hlen.2.1 (fun i e => rfl)
      (fun i e => rfl)
  have d24 : Dsp (qS J₀ φ₀ 1 3) (padB3 𝔗) l3 ≤ qS (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) 1 3 :=
    dsp_le_init hP 𝔗 l2 l3 l4 (by decide) 3 (padB3 𝔗) l3 hlen.2.1 (fun i e => rfl)
      (fun i e => rfl)
  have d14 : Dsp (qS J₀ φ₀ 0 3) (padA4 𝔗) l4 ≤ qS (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) 0 3 :=
    dsp_le_init hP 𝔗 l2 l3 l4 (by decide) 4 (padA4 𝔗) l4 hlen.2.2 (fun i e => rfl)
      (fun i e => rfl)
  have d23 : Dsp (qS J₀ φ₀ 1 2) (padB4 𝔗) l4 ≤ qS (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4) 1 2 :=
    dsp_le_init hP 𝔗 l2 l3 l4 (by decide) 5 (padB4 𝔗) l4 hlen.2.2 (fun i e => rfl)
      (fun i e => rfl)
  have hθ : TernL J₀ φ₀ ⟨𝕋.θ1 h, 𝕋.θ2 h, 𝕋.θ3 h, 𝕋.θ4 h⟩ :=
    ⟨𝕋.hθ1 h hh, 𝕋.hθ2 h hh, 𝕋.hθ3 h hh, 𝕋.hθ4 h hh⟩
  refine ⟨N, ⟨ρ2, ρ3, ρ4, ρ23, ρ24, ρ34⟩, ⟨𝕋.θ1 h, 𝕋.θ2 h, 𝕋.θ3 h, 𝕋.θ4 h⟩,
    fun x1 x2 x3 x4 => ∑ j, A2 j x1 x2 * B2 j x3 x4 + ∑ j, A3 j x1 x3 * B3 j x2 x4 +
      ∑ j, A4 j x1 x4 * B4 j x2 x3, k2, k3, k4, hNY, hcd, hk, ?_,
    ⟨fun a b => d12 (q2 a b), fun a b => d13 (q3 a b), fun a b => d14 (q4 a b),
      fun a b => d23 (q23 a b), fun a b => d24 (q24 a b), fun a b => d34 (q34 a b)⟩,
    hθ, ternL_mono hPe (gens_subset_ext _ _) hθ, ?_⟩
  · exact (((BB.cut2 (X3 := G 2) (X4 := G 3) A2 B2).add
      (BB.cut3 (X2 := G 1) (X4 := G 3) A3 B3)).add
      (BB.cut4 (X2 := G 1) (X3 := G 2) A4 B4)).mono (by omega) (by omega) (by omega)
  · intro x1 h1 x2 h2 x3 h3 x4 h4 hpat
    exact hrel x1 hpat.1 x2 hpat.2.1 x3 hpat.2.2.1 x4 hpat.2.2.2

/-- **The first state of (S5): (S4) followed by the regularization** (§3 and §4 of
`Thm14S5.lean`).  As `init_state`, with the list `𝔏' = 𝔏₀ ++ anchors` replaced by a list
`(J', φ')` strong at `L'` (from the list ledger `RegOK p 4 L' ω`): it dominates `𝔏₀`, its
weighted length is at most `wlen ω 𝔏₀ + 6 n R₀ ω`, its box is contained in `yBox 𝔏₀`, and the
rows have their coefficients in the `Fixed4` of `(J', φ')` (the format of the shifts), on the
fixed box `yBox 𝔏₀ ⊓ yBox (J', φ')`. -/
theorem init_state_reg (hp : 3 ≤ p) : ∃ Ct : ℕ,
    ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p) (hT : IsTensorPencil p T)
      (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
      (hP : ProperFactors p J₀ φ₀) (L : ℕ) (hs : Slopes4 J₀ φ₀ L) (hL : 866602 ≤ L)
      (R₀ : ℕ) (𝔗 : Tab4 J₀ φ₀ T R₀) (𝒦 : Submodule (ZMod p) Λ) (h𝒦 : ∀ h ∈ 𝒦, 𝔗.has h)
      (n : ℕ) (L' ω : ℝ) (hreg : RegOK p 4 L' ω) (hL' : 0 ≤ L'),
      ∃ l2 l3 l4 : List Λ, (l2.length = n ∧ l3.length = n ∧ l4.length = n) ∧
        ((∀ a ∈ l2, a ∈ 𝒦) ∧ (∀ a ∈ l3, a ∈ 𝒦) ∧ (∀ a ∈ l4, a ∈ 𝒦)) ∧
        ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R₀ ∧
        ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p)
          (hs' : StrongList p L' J' φ'),
          GenLE p (gens (initJ J₀ n R₀) (initφ (n := n) 𝔗 l2 l3 l4)) (gens J' φ') ∧
          GenLE p (gens J₀ φ₀) (gens J' φ') ∧
          wlen ω J' ≤ wlen ω J₀ + (6 * n * R₀ : ℕ) * ω ∧
          (∀ u, yBox J' φ' u ≤ yBox J₀ φ₀ u) ∧
          ∀ h ∈ 𝒦, ∃ (N : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (E : G 0 → G 1 → G 2 → G 3 → ZMod p) (k2 k3 k4 : ℕ),
            N.le (toBox4 (yBox J₀ φ₀)) ∧
            cd4 (toBox4 (yBox J₀ φ₀)) N ≤ R₀ + 3 * budget p (Ct * (1 + R₀)) n ∧
            (k2 ≤ r ∧ k3 ≤ r ∧ k4 ≤ r) ∧ BB E k2 k3 k4 ∧
            CoefIn (fixedOf (slopes4_of_strong hL' hs')) c ∧
            θ.In (fixedOf (slopes4_of_strong hL' hs')).𝒯1
              (fixedOf (slopes4_of_strong hL' hs')).𝒯2 (fixedOf (slopes4_of_strong hL' hs')).𝒯3
              (fixedOf (slopes4_of_strong hL' hs')).𝒯4 ∧
            Holds (tenOf (T h)) c θ E (topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) N
              (binf (toBox4 (yBox J₀ φ₀)) (toBox4 (yBox J' φ'))) U0 := by
  obtain ⟨Ct, hinit⟩ := init_state (p := p) hp
  refine ⟨Ct, ?_⟩
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hP L hs hL R₀ 𝔗 𝒦 h𝒦 n L' ω hreg hL'
  obtain ⟨l2, l3, l4, hlen, hin, r, hr, H⟩ := hinit G Λ T hT m₀ J₀ φ₀ hP L hs hL R₀ 𝔗 𝒦 h𝒦 n
  have hPe := proper_init hP (n := n) 𝔗 l2 l3 l4
  obtain ⟨m', J', φ', hs', hG, hw, hY, Htr⟩ := transfer_reg hreg hL' hPe
  have hG0 : GenLE p (gens J₀ φ₀) (gens J' φ') := genLE_trans (genLE_init 𝔗 l2 l3 l4) hG
  refine ⟨l2, l3, l4, hlen, hin, r, hr, m', J', φ', hs', hG, hG0, ?_,
    yBox_le_of_genLE hP hs'.1 hG0, fun h hh => ?_⟩
  · rw [wlen_init] at hw
    exact hw
  · obtain ⟨N, c, θ, E, k2, k3, k4, hNY, hcd, hk, hE, hc, -, hθ, hrow⟩ := H h hh
    obtain ⟨c', θ', hc', hθ', hrow'⟩ := Htr c θ hc hθ
    exact ⟨N, c', θ', E, k2, k3, k4, hNY, hcd, hk, hE, hc', hθ', hrow' _ _ _ _ _ _ hrow⟩

end Main

end RestrictedKAP.PIT.Thm14.S5.Init
