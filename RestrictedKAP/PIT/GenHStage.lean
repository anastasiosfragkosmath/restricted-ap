module

public import RestrictedKAP.PIT.GenHStageLabel

/-!
# `HStageStmt p d` for every `d ≥ 2` from `PeelStmt p d` ([H, Proposition 6.3, Corollary 6.4])

[H] = `halving_general.tex`.  One shift at the slot `i = lev`:

* `stage_state`: for the training labels `t`, the anchor `a` (in the domain) the new state of
  level `lev + 1`: the anchor forms `c^S_k = D^S_a(e_k, ·)` (at most `2^{lev} ⌊R⌋` forms on
  `[d] ∖ {i}`), the ledger `RegOK p d L ω`, the fixed box
  `X₀'' = X₀' ∩ Y(𝔏'')`, the rows of `shift_label`, and the bounds for the costs
  ([H, (6.2), (6.3)]).
* `hStageStmt_of_peel`: `2 ≤ d → PeelStmt p d → HStageStmt p d` (training `train_var`, anchor
  `exists_anchor`, total decoder).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply yBox_spec)
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_add cdim_inf_le cdim_mono_left cdim_anti
  cdim_chain cdim_inf_self cdim_inf_self' exists_anchor isFormOn_fix)

/-! ### Counting and summation helpers -/

section Helpers

/-- There are at most `2^j` patterns of level `j`. -/
theorem card_pat_le (d j : ℕ) [Fintype {Sp : Finset (Fin d) // Pat j Sp}] :
    Fintype.card {Sp : Finset (Fin d) // Pat j Sp} ≤ 2 ^ j := by
  classical
  set U : Finset (Fin d) := Finset.univ.filter (fun l => l.val < j) with hUdef
  have hU : U.card ≤ j := by
    have := Finset.card_le_card_of_injOn (s := U) (t := Finset.range j) (fun l => l.val)
      (fun l hl => Finset.mem_range.2 (Finset.mem_filter.1 hl).2) (fun a _ b _ h => Fin.ext h)
    simpa using this
  let f : {Sp : Finset (Fin d) // Pat j Sp} → {A // A ∈ U.powerset} := fun Sp =>
    ⟨Sp.1.filter (fun l => l.val < j), Finset.mem_powerset.2 fun l hl =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hl).2⟩⟩
  have hf : Function.Injective f := by
    intro A B hAB
    have h0 : A.1.filter (fun l => l.val < j) = B.1.filter (fun l => l.val < j) :=
      congrArg Subtype.val hAB
    apply Subtype.ext
    ext l
    by_cases hl : l.val < j
    · have := Finset.ext_iff.1 h0 l
      simp only [Finset.mem_filter, hl, and_true] at this
      exact this
    · exact ⟨fun _ => B.2 l (by omega), fun _ => A.2 l (by omega)⟩
  have h1 := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Finset.card_powerset] at h1
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) hU)

theorem sum_slot_nat {d : ℕ} (f a b c : Fin d → ℕ) (g : ℕ) (i : Fin d)
    (h : ∀ l, f l ≤ 2 * (a l + b l + c l) + if l = i then g else 0) :
    ∑ l, f l ≤ 2 * (∑ l, a l + ∑ l, b l + ∑ l, c l) + g := by
  calc ∑ l, f l ≤ ∑ l, (2 * (a l + b l + c l) + if l = i then g else 0) :=
        Finset.sum_le_sum fun l _ => h l
    _ = 2 * (∑ l, a l + ∑ l, b l + ∑ l, c l) + g := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem sum_slot_real {d : ℕ} (f g : Fin d → ℝ) (u c : ℝ) (i : Fin d)
    (h : ∀ l, f l ≤ g l + (if l = i then u else 0) + c) :
    ∑ l, f l ≤ ∑ l, g l + u + d * c := by
  calc ∑ l, f l ≤ ∑ l, (g l + (if l = i then u else 0) + c) :=
        Finset.sum_le_sum fun l _ => h l
    _ = ∑ l, g l + u + d * c := by
        simp [Finset.sum_add_distrib]

end Helpers

section Stage

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}

/-- The cap of a state, in terms of `cdim`. -/
theorem cdimK_le (S : HState T J₀ φ₀ L) {c : Λ} (hc : S.has c) (l : Fin d) :
    (cdim (S.X0 l) (S.K c l) : ℝ) ≤ S.cap := by
  have h1 := (S.hK c hc).2 l
  rw [cdim_eq_sub ((S.hK c hc).1 l)]
  exact h1

theorem bcodimIn_eq_sum (B B' : Box p G) : bcodimIn B B' = ∑ l, cdim (B' l) (B l) := rfl

/-- **[H, Proposition 6.3 and the ledger of Corollary 6.4]**: the state after one shift at the
slot `i = lev`, for the training labels `t` and the anchor `a`. -/
theorem stage_state (hd : 2 ≤ d) (hT : IsTensorPencil p T) (S : HState T J₀ φ₀ L) (i : Fin d)
    (hi : i.val = S.lev) (hcap : 0 ≤ S.cap) {Cpe : ℝ} (hCpe : 0 ≤ Cpe) (hL : 0 < L)
    (h2L : (2 : ℝ) ^ d ≤ L) (hpeel : PeelFor p Cpe L S.J S.φ) {ω : ℝ} (hω : 1 ≤ ω)
    (hreg : RegOK p d L ω) (q : ℕ) (t : Fin q → Λ) (a : Λ) (ha : S.has a) :
    ∃ S' : HState T J₀ φ₀ L, S'.lev = S.lev + 1 ∧ S'.cap = 2 * S.cap ∧
      wlen ω S'.J ≤ wlen ω S.J + 2 ^ S.lev * S.cap * ω ^ (d - 2) ∧
      ((∀ k, S.has (t k)) → (S'.fcost : ℝ) ≤ S.fcost + ((q : ℝ) + d) * S.cap) ∧
      ∀ h, S.has h → S.has (h + a) → S'.has h ∧ ((∀ k, S.has (t k)) →
        (S'.rcost h : ℝ) ≤ (2 + 2 * Cpe) * (S.rcost h + S.rcost a + S.rcost (h + a)) +
          (cdim (S.X0 i ⊓ ⨅ k, S.K (t k) i)
            ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i)) ⊔
              (S.K (h + a) i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i))) : ℝ) +
          2 ^ d * Cpe / L * (S.fcost + ((q : ℝ) + 4 * d) * S.cap)) := by
  classical
  have hφ : ∀ k, IsFormOn p (S.J k) (S.φ k) := fun k => (S.hs.1 k).2.2
  -- coordinates for the anchor
  set n₀ : ℕ := ⌊S.cap⌋₊ with hn₀
  have hn₀le : (n₀ : ℝ) ≤ S.cap := Nat.floor_le hcap
  have hcN : cdim (S.N a i) (S.K a i) ≤ n₀ := by
    refine Nat.le_floor (le_trans ?_ (cdimK_le S ha i))
    exact_mod_cast cdim_mono_left ((S.hN a ha) i) (S.K a i)
  obtain ⟨e, ℓ, he, hel0⟩ := exists_coords_in (S.N a i) (S.K a i) n₀
  have hel := hel0 hcN
  -- the anchor forms
  let PatT : Type := {Sp : Finset (Fin d) // Pat S.lev Sp}
  let κ : Type := PatT × Fin n₀
  let nD : ℕ := Fintype.card κ
  let eκ : κ ≃ Fin nD := Fintype.equivFin κ
  let cf : PatT → Fin n₀ → (∀ i, G i) → ZMod p := fun Sp k x =>
    T a (Function.update x i (e (fun j => if k = j then 1 else 0))) -
      S.F a Sp.1 (Function.update x i (e (fun j => if k = j then 1 else 0))) -
      S.E a Sp.1 (Function.update x i (e (fun j => if k = j then 1 else 0)))
  let JD : Fin nD → Finset (Fin d) := fun _ => {i}ᶜ
  let φD : Fin nD → (∀ i, G i) → ZMod p := fun j => cf (eκ.symm j).1 (eκ.symm j).2
  have hDa : ∀ Sp, Pat S.lev Sp →
      IsFormOn p Finset.univ (fun y => T a y - S.F a Sp y - S.E a Sp y) := fun Sp hSp =>
    isFormOn_sub' (isFormOn_sub' (hT.2 a) (isFormOn_univ_of_inIdealOf_GenHStage hφ (S.hF a ha Sp hSp)))
      (isFormOn_univ_of_pr (S.hE a ha Sp hSp))
  have hcfform : ∀ Sp k, IsFormOn p {i}ᶜ (cf Sp k) := fun Sp k => by
    rw [Finset.compl_eq_univ_sdiff]
    exact isFormOn_fix (hDa Sp.1 Sp.2) i _
  obtain ⟨l₀, hl₀⟩ : ∃ l : Fin d, l ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (by rw [← e])⟩
  have hPD : ProperFactors p JD φD := fun j =>
    ⟨⟨l₀, Finset.mem_compl.2 (by simpa using hl₀)⟩, ⟨i, by simp [JD]⟩, hcfform _ _⟩
  -- the ledger
  obtain ⟨m'', J'', φ'', hs'', hle'', hw''⟩ :=
    hreg G (S.m + nD) (Fin.append S.J JD) (Fin.append S.φ φD) (properFactors_append S.hs.1 hPD)
  have hleS : GenLE p (gens S.J S.φ) (gens J'' φ'') :=
    genLE_trans (genLE_append_left S.J S.φ JD φD) hle''
  have hcf : ∀ Sp, Pat S.lev Sp → ∀ k : Fin n₀,
      (fun x : ∀ i, G i =>
        T a (Function.update x i (e (fun j => if k = j then 1 else 0))) -
          S.F a Sp (Function.update x i (e (fun j => if k = j then 1 else 0))) -
          S.E a Sp (Function.update x i (e (fun j => if k = j then 1 else 0)))) ∈
        idl p (gens J'' φ'') {i}ᶜ := by
    intro Sp hSp k
    have h1 : φD (eκ (⟨Sp, hSp⟩, k)) ∈ idl p (gens J'' φ'') {i}ᶜ :=
      hle'' (JD (eκ (⟨Sp, hSp⟩, k)), φD (eκ (⟨Sp, hSp⟩, k)))
        ⟨Fin.natAdd S.m (eκ (⟨Sp, hSp⟩, k)),
          Prod.ext (Fin.append_right _ _ _) (Fin.append_right _ _ _)⟩
    have e1 : φD (eκ (⟨Sp, hSp⟩, k)) = cf ⟨Sp, hSp⟩ k := by
      simp only [φD, Equiv.symm_apply_apply]
    rw [e1] at h1
    exact h1
  -- the weighted length
  have hnD : (nD : ℝ) ≤ 2 ^ S.lev * S.cap := by
    have h1 : nD = Fintype.card PatT * n₀ := by
      simp only [nD, κ, Fintype.card_prod, Fintype.card_fin]
    have h2 : Fintype.card PatT ≤ 2 ^ S.lev := card_pat_le d S.lev
    have h3 : ((Fintype.card PatT : ℕ) : ℝ) ≤ 2 ^ S.lev := by exact_mod_cast h2
    rw [h1]
    push_cast
    exact mul_le_mul h3 hn₀le (Nat.cast_nonneg _) (by positivity)
  have hwD : wlen ω JD ≤ nD * ω ^ (d - 2) :=
    wlen_le_of_card hω JD (fun k => by
      show ({i}ᶜ : Finset (Fin d)).card < d
      rw [Finset.card_compl]
      simp
      omega)
  have hw : wlen ω J'' ≤ wlen ω S.J + 2 ^ S.lev * S.cap * ω ^ (d - 2) := by
    rw [wlen_append] at hw''
    have h1 : (nD : ℝ) * ω ^ (d - 2) ≤ 2 ^ S.lev * S.cap * ω ^ (d - 2) :=
      mul_le_mul_of_nonneg_right hnD (pow_nonneg (by linarith) _)
    linarith
  -- the boxes
  have hYY : ∀ l, yBox J'' φ'' l ≤ yBox S.J S.φ l := yBox_le_of_genLE S.hs.1 hs''.1 hleS
  let X0' : Box p G :=
    Function.update (fun l => S.X0 l ⊓ S.K a l) i (S.X0 i ⊓ ⨅ k, S.K (t k) i)
  have hX0'i : X0' i = S.X0 i ⊓ ⨅ k, S.K (t k) i := Function.update_self _ _ _
  have hX0'ne : ∀ l, l ≠ i → X0' l = S.X0 l ⊓ S.K a l := fun l hl =>
    Function.update_of_ne hl _ _
  have hX0'le : X0' ≤ S.X0 := fun l => by
    by_cases hl : l = i
    · subst hl
      rw [hX0'i]
      exact inf_le_left
    · rw [hX0'ne l hl]
      exact inf_le_left
  have hX0a : ∀ l, l ≠ i → X0' l ≤ S.K a l := fun l hl => by
    rw [hX0'ne l hl]
    exact inf_le_right
  -- the rows
  have key : ∀ h, (S.has h ∧ S.has (h + a)) → ∀ P, Pat (S.lev + 1) P →
      ∃ F' E' : (∀ i, G i) → ZMod p, InIdealOf p J'' φ'' F' ∧
        PartitionRankLE p E' (mnew S Cpe X0' a h) ∧
        ∀ x : ∀ i, G i, (∀ l, l ≠ i → x l ∈ nbox S X0' a h l) →
          x i ∈ (S.K h i ⊓ nbox S X0' a h i) ⊔ (S.K (h + a) i ⊓ nbox S X0' a h i) →
          (∀ l ∈ P, x l ∈ S.K h l ⊓ S.K (h + a) l ⊓ X0' l) → T h x = F' x + E' x :=
    fun h hh P hP => shift_label hT S i hi hCpe hL hpeel hh.1 ha hh.2 hX0'le hX0a e ℓ hel hleS
      hcf P hP
  choose! Ff Ef hFf hEf hrowf using key
  let N' : Λ → Box p G := fun h => Function.update (nbox S X0' a h) i
    ((S.K h i ⊓ nbox S X0' a h i) ⊔ (S.K (h + a) i ⊓ nbox S X0' a h i))
  have hN'i : ∀ h, N' h i =
      (S.K h i ⊓ nbox S X0' a h i) ⊔ (S.K (h + a) i ⊓ nbox S X0' a h i) := fun h =>
    Function.update_self _ _ _
  have hN'ne : ∀ h l, l ≠ i → N' h l = nbox S X0' a h l := fun h l hl =>
    Function.update_of_ne hl _ _
  have hWle : ∀ h, (S.K h i ⊓ nbox S X0' a h i) ⊔ (S.K (h + a) i ⊓ nbox S X0' a h i) ≤
      nbox S X0' a h i := fun h => sup_le inf_le_right inf_le_right
  have hnX : ∀ h l, nbox S X0' a h l ≤ X0' l := fun h l => inf_le_right
  have hN'le : ∀ h l, N' h l ≤ X0' l := fun h l => by
    by_cases hl : l = i
    · subst hl
      rw [hN'i]
      exact (hWle h).trans (hnX h l)
    · rw [hN'ne h l hl]
      exact hnX h l
  have hKcap : ∀ h, (S.has h ∧ S.has (h + a)) → ∀ l,
      ((finrank (ZMod p) ↥(X0' l ⊓ yBox J'' φ'' l) -
        finrank (ZMod p) ↥(S.K h l ⊓ S.K (h + a) l ⊓ X0' l ⊓ yBox J'' φ'' l) : ℕ) : ℝ) ≤
        2 * S.cap := by
    intro h hh l
    have e1 : finrank (ZMod p) ↥(X0' l ⊓ yBox J'' φ'' l) -
        finrank (ZMod p) ↥(S.K h l ⊓ S.K (h + a) l ⊓ X0' l ⊓ yBox J'' φ'' l) =
        cdim (X0' l ⊓ yBox J'' φ'' l) (S.K h l ⊓ S.K (h + a) l) := by
      unfold cdim
      rw [inf_assoc (S.K h l ⊓ S.K (h + a) l) (X0' l) (yBox J'' φ'' l)]
    have hle : X0' l ⊓ yBox J'' φ'' l ≤ S.X0 l := inf_le_left.trans (hX0'le l)
    have h1 : cdim (X0' l ⊓ yBox J'' φ'' l) (S.K h l ⊓ S.K (h + a) l) ≤
        cdim (S.X0 l) (S.K h l) + cdim (S.X0 l) (S.K (h + a) l) :=
      (cdim_inf_le _ _ _).trans (add_le_add (cdim_mono_left hle _) (cdim_mono_left hle _))
    have h2 := cdimK_le S hh.1 l
    have h3 := cdimK_le S hh.2 l
    rw [e1]
    have h4 : ((cdim (X0' l ⊓ yBox J'' φ'' l) (S.K h l ⊓ S.K (h + a) l) : ℕ) : ℝ) ≤
        (cdim (S.X0 l) (S.K h l) : ℝ) + cdim (S.X0 l) (S.K (h + a) l) := by exact_mod_cast h1
    linarith
  let S' : HState T J₀ φ₀ L :=
    { m := m'', J := J'', φ := φ'', hs := hs'', hle := genLE_trans S.hle hleS
      lev := S.lev + 1, cap := 2 * S.cap
      X0 := fun l => X0' l ⊓ yBox J'' φ'' l
      hX0 := fun l => inf_le_right
      has := fun h => S.has h ∧ S.has (h + a)
      N := fun h l => N' h l ⊓ yBox J'' φ'' l
      K := fun h l => S.K h l ⊓ S.K (h + a) l ⊓ X0' l ⊓ yBox J'' φ'' l
      F := Ff, E := Ef, mm := fun h => mnew S Cpe X0' a h
      hN := fun h hh l => inf_le_inf_right _ (hN'le h l)
      hK := fun h hh => ⟨fun l => inf_le_inf_right _ inf_le_right, hKcap h hh⟩
      hF := fun h hh P hP => hFf h hh P hP
      hE := fun h hh P hP => hEf h hh P hP
      row := fun h hh P hP x hx hK => hrowf h hh P hP x
        (fun l hl => by
          have := (hx l).1
          rw [hN'ne h l hl] at this
          exact this)
        (by
          have := (hx i).1
          rw [hN'i h] at this
          exact this)
        (fun l hl => (hK l hl).1) }
  -- slotwise codimension of the new fixed box in the old one
  have hX0'cd : (∀ k, S.has (t k)) → ∀ l,
      (cdim (S.X0 l) (X0' l) : ℝ) ≤ (if l = i then (q : ℝ) * S.cap else 0) + S.cap := by
    intro ht l
    by_cases hl : l = i
    · subst hl
      rw [if_pos rfl, hX0'i, cdim_inf_self']
      have h1 : cdim (S.X0 l) (⨅ k, S.K (t k) l) ≤ ∑ k, cdim (S.X0 l) (S.K (t k) l) :=
        cdim_iInf_le _ _
      have h2 : ((∑ k, cdim (S.X0 l) (S.K (t k) l) : ℕ) : ℝ) ≤ ∑ _k : Fin q, S.cap := by
        push_cast
        exact Finset.sum_le_sum fun k _ => cdimK_le S (ht k) l
      have h3 : ((cdim (S.X0 l) (⨅ k, S.K (t k) l) : ℕ) : ℝ) ≤
          ((∑ k, cdim (S.X0 l) (S.K (t k) l) : ℕ) : ℝ) := by exact_mod_cast h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith
    · rw [if_neg hl, hX0'ne l hl, cdim_inf_self']
      have := cdimK_le S ha l
      linarith
  have hNb : ∀ h l, cdim (X0' l) (nbox S X0' a h l) ≤
      cdim (S.X0 l) (S.N h l) + cdim (S.X0 l) (S.N a l) + cdim (S.X0 l) (S.N (h + a) l) := by
    intro h l
    have h0 : cdim (X0' l) (nbox S X0' a h l) =
        cdim (X0' l) (S.N h l ⊓ S.N a l ⊓ S.N (h + a) l) := cdim_inf_self _ _
    have h1 := cdim_inf_le (X0' l) (S.N h l ⊓ S.N a l) (S.N (h + a) l)
    have h2 := cdim_inf_le (X0' l) (S.N h l) (S.N a l)
    have h3 := cdim_mono_left (hX0'le l) (S.N h l)
    have h4 := cdim_mono_left (hX0'le l) (S.N a l)
    have h5 := cdim_mono_left (hX0'le l) (S.N (h + a) l)
    omega
  refine ⟨S', rfl, rfl, hw, fun ht => ?_, fun h hh hb => ⟨⟨hh, hb⟩, fun ht => ?_⟩⟩
  · -- the fixed cost
    show ((bcodimIn (fun l => X0' l ⊓ yBox J'' φ'' l) (yBox J'' φ'') : ℕ) : ℝ) ≤
      (bcodimIn S.X0 (yBox S.J S.φ) : ℝ) + ((q : ℝ) + d) * S.cap
    rw [bcodimIn_eq_sum, bcodimIn_eq_sum]
    push_cast
    have hs := sum_slot_real (fun l => (cdim (yBox J'' φ'' l) (X0' l ⊓ yBox J'' φ'' l) : ℝ))
      (fun l => (cdim (yBox S.J S.φ l) (S.X0 l) : ℝ)) ((q : ℝ) * S.cap) S.cap i (fun l => by
        have h1 : cdim (yBox J'' φ'' l) (X0' l ⊓ yBox J'' φ'' l) = cdim (yBox J'' φ'' l) (X0' l) :=
          cdim_inf_self _ _
        have h2 : cdim (yBox J'' φ'' l) (X0' l) ≤ cdim (yBox S.J S.φ l) (X0' l) :=
          cdim_mono_left (hYY l) _
        have h3 := cdim_chain (yBox S.J S.φ l) (S.X0 l) (X0' l)
        rw [inf_eq_left.2 (hX0'le l)] at h3
        have h4 : ((cdim (yBox J'' φ'' l) (X0' l ⊓ yBox J'' φ'' l) : ℕ) : ℝ) ≤
            (cdim (yBox S.J S.φ l) (S.X0 l) : ℝ) + cdim (S.X0 l) (X0' l) := by
          rw [h1]
          exact_mod_cast h2.trans h3
        have h5 := hX0'cd ht l
        show (cdim (yBox J'' φ'' l) (X0' l ⊓ yBox J'' φ'' l) : ℝ) ≤
          (cdim (yBox S.J S.φ l) (S.X0 l) : ℝ) + (if l = i then (q : ℝ) * S.cap else 0) + S.cap
        linarith)
    linarith
  · -- the cost of a row
    -- (1) the free box
    have hfree : bcodimIn (fun l => N' h l ⊓ yBox J'' φ'' l) (fun l => X0' l ⊓ yBox J'' φ'' l) ≤
        2 * (bcodimIn (S.N h) S.X0 + bcodimIn (S.N a) S.X0 + bcodimIn (S.N (h + a)) S.X0) +
          cdim (S.X0 i ⊓ ⨅ k, S.K (t k) i)
            ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i)) ⊔
              (S.K (h + a) i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i))) := by
      simp only [bcodimIn_eq_sum]
      refine sum_slot_nat _ _ _ _ _ i (fun l => ?_)
      have h1 : cdim (X0' l ⊓ yBox J'' φ'' l) (N' h l ⊓ yBox J'' φ'' l) ≤
          cdim (X0' l) (N' h l) := by
        have a1 : cdim (X0' l ⊓ yBox J'' φ'' l) (N' h l ⊓ yBox J'' φ'' l) ≤
            cdim (X0' l ⊓ yBox J'' φ'' l) (N' h l ⊓ (X0' l ⊓ yBox J'' φ'' l)) :=
          cdim_anti _ (inf_le_inf_left _ inf_le_right)
        rw [cdim_inf_self] at a1
        exact a1.trans (cdim_mono_left inf_le_left _)
      have h2 := hNb h l
      by_cases hl : l = i
      · subst hl
        rw [if_pos rfl]
        have h1' : cdim (X0' l) (N' h l) = cdim (S.X0 l ⊓ ⨅ k, S.K (t k) l)
            ((S.K h l ⊓ nbox S X0' a h l) ⊔ (S.K (h + a) l ⊓ nbox S X0' a h l)) := by
          rw [hN'i, hX0'i]
        have h3 := cdim_trans (hWle h) (hnX h l)
        have h4 := cdim_shift_le (hnX h l) (S.K h l) (S.K (h + a) l)
        rw [hX0'i] at h2 h3 h4
        omega
      · rw [if_neg hl]
        have h1' : cdim (X0' l) (N' h l) = cdim (X0' l) (nbox S X0' a h l) := by
          rw [hN'ne h l hl]
        omega
    -- (2) the codimension of the box of the triangles
    have hcX : (bcodimIn (xfull S X0' a h) (yBox S.J S.φ) : ℝ) ≤
        (S.fcost : ℝ) + ((bcodimIn (S.N h) S.X0 : ℝ) + bcodimIn (S.N a) S.X0 +
          bcodimIn (S.N (h + a)) S.X0) + ((q : ℝ) + 4 * d) * S.cap := by
      show (bcodimIn (xfull S X0' a h) (yBox S.J S.φ) : ℝ) ≤
        (bcodimIn S.X0 (yBox S.J S.φ) : ℝ) + ((bcodimIn (S.N h) S.X0 : ℝ) +
          bcodimIn (S.N a) S.X0 + bcodimIn (S.N (h + a)) S.X0) + ((q : ℝ) + 4 * d) * S.cap
      simp only [bcodimIn_eq_sum]
      push_cast
      have hs := sum_slot_real (fun l => (cdim (yBox S.J S.φ l) (xfull S X0' a h l) : ℝ))
        (fun l => (cdim (yBox S.J S.φ l) (S.X0 l) : ℝ) + ((cdim (S.X0 l) (S.N h l) : ℝ) +
          cdim (S.X0 l) (S.N a l) + cdim (S.X0 l) (S.N (h + a) l)))
        ((q : ℝ) * S.cap) (4 * S.cap) i (fun l => by
          have hxle : xfull S X0' a h l ≤ S.X0 l :=
            inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
              ((hnX h l).trans (hX0'le l))))
          have h1 := cdim_chain (yBox S.J S.φ l) (S.X0 l) (xfull S X0' a h l)
          rw [inf_eq_left.2 hxle] at h1
          have h2 : cdim (S.X0 l) (xfull S X0' a h l) ≤
              cdim (S.X0 l) (S.N h l) + cdim (S.X0 l) (S.N a l) +
                cdim (S.X0 l) (S.N (h + a) l) + cdim (S.X0 l) (X0' l) +
                cdim (S.X0 l) (S.K h l) + cdim (S.X0 l) (S.K a l) +
                cdim (S.X0 l) (S.K (h + a) l) := by
            have a1 := cdim_inf_le (S.X0 l)
              (nbox S X0' a h l ⊓ S.K h l ⊓ S.K a l) (S.K (h + a) l)
            have a2 := cdim_inf_le (S.X0 l) (nbox S X0' a h l ⊓ S.K h l) (S.K a l)
            have a3 := cdim_inf_le (S.X0 l) (nbox S X0' a h l) (S.K h l)
            have a4 := cdim_inf_le (S.X0 l) (S.N h l ⊓ S.N a l ⊓ S.N (h + a) l) (X0' l)
            have a5 := cdim_inf_le (S.X0 l) (S.N h l ⊓ S.N a l) (S.N (h + a) l)
            have a6 := cdim_inf_le (S.X0 l) (S.N h l) (S.N a l)
            have e0 : xfull S X0' a h l =
                nbox S X0' a h l ⊓ S.K h l ⊓ S.K a l ⊓ S.K (h + a) l := rfl
            have e1 : cdim (S.X0 l) (nbox S X0' a h l) =
                cdim (S.X0 l) (S.N h l ⊓ S.N a l ⊓ S.N (h + a) l ⊓ X0' l) := rfl
            rw [e0]
            omega
          have h3 := cdimK_le S hh l
          have h4 := cdimK_le S ha l
          have h5 := cdimK_le S hb l
          have h6 := hX0'cd ht l
          have h7 : ((cdim (yBox S.J S.φ l) (xfull S X0' a h l) : ℕ) : ℝ) ≤
              (cdim (yBox S.J S.φ l) (S.X0 l) : ℝ) + ((cdim (S.X0 l) (S.N h l) : ℝ) +
                cdim (S.X0 l) (S.N a l) + cdim (S.X0 l) (S.N (h + a) l) +
                cdim (S.X0 l) (X0' l) + cdim (S.X0 l) (S.K h l) + cdim (S.X0 l) (S.K a l) +
                cdim (S.X0 l) (S.K (h + a) l)) := by
            exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
          show (cdim (yBox S.J S.φ l) (xfull S X0' a h l) : ℝ) ≤
            (cdim (yBox S.J S.φ l) (S.X0 l) : ℝ) + ((cdim (S.X0 l) (S.N h l) : ℝ) +
              cdim (S.X0 l) (S.N a l) + cdim (S.X0 l) (S.N (h + a) l)) +
              (if l = i then (q : ℝ) * S.cap else 0) + 4 * S.cap
          linarith)
      simp only [Finset.sum_add_distrib] at hs
      linarith
    -- (3) arithmetic
    set nh : ℝ := (bcodimIn (S.N h) S.X0 : ℝ) with hnh
    set na : ℝ := (bcodimIn (S.N a) S.X0 : ℝ) with hna
    set nb : ℝ := (bcodimIn (S.N (h + a)) S.X0 : ℝ) with hnb
    set g : ℝ := (cdim (S.X0 i ⊓ ⨅ k, S.K (t k) i)
      ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i)) ⊔
        (S.K (h + a) i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i))) : ℝ) with hg
    set cX : ℝ := (bcodimIn (xfull S X0' a h) (yBox S.J S.φ) : ℝ) with hcXdef
    set c0 : ℝ := (S.fcost : ℝ) with hc0
    have hfree' : ((bcodimIn (fun l => N' h l ⊓ yBox J'' φ'' l)
        (fun l => X0' l ⊓ yBox J'' φ'' l) : ℕ) : ℝ) ≤ 2 * (nh + na + nb) + g := by
      rw [hnh, hna, hnb, hg]
      exact_mod_cast hfree
    have hnh0 : 0 ≤ nh := Nat.cast_nonneg _
    have hna0 : 0 ≤ na := Nat.cast_nonneg _
    have hnb0 : 0 ≤ nb := Nat.cast_nonneg _
    have hcX0 : 0 ≤ cX := Nat.cast_nonneg _
    have hmh0 : (0 : ℝ) ≤ S.mm h := Nat.cast_nonneg _
    have hma0 : (0 : ℝ) ≤ S.mm a := Nat.cast_nonneg _
    have hmb0 : (0 : ℝ) ≤ S.mm (h + a) := Nat.cast_nonneg _
    have hu1 : (2 : ℝ) ^ d / L ≤ 1 := (div_le_one hL).2 h2L
    have hu0 : (0 : ℝ) ≤ 2 ^ d / L := by positivity
    have harg : 0 ≤ Cpe * (((S.mm h + S.mm a + S.mm (h + a) : ℕ) : ℝ) + 2 ^ d * cX / L) := by
      refine mul_nonneg hCpe (add_nonneg (Nat.cast_nonneg _) ?_)
      positivity
    have hm : ((mnew S Cpe X0' a h : ℕ) : ℝ) ≤ (S.mm h : ℝ) +
        ((S.mm h : ℝ) + S.mm a + S.mm (h + a)) +
        Cpe * (((S.mm h : ℝ) + S.mm a + S.mm (h + a)) + 2 ^ d * cX / L) := by
      have h1 := Nat.floor_le harg
      unfold mnew
      push_cast at h1 ⊢
      linarith
    have hu : 2 ^ d * cX / L ≤
        2 ^ d * (c0 + ((q : ℝ) + 4 * d) * S.cap) / L + (nh + na + nb) := by
      have e1 : 2 ^ d * cX / L = 2 ^ d / L * cX := by ring
      have e2 : 2 ^ d * (c0 + ((q : ℝ) + 4 * d) * S.cap) / L =
          2 ^ d / L * (c0 + ((q : ℝ) + 4 * d) * S.cap) := by ring
      rw [e1, e2]
      have h1 : 2 ^ d / L * cX ≤ 2 ^ d / L * (c0 + (nh + na + nb) + ((q : ℝ) + 4 * d) * S.cap) :=
        mul_le_mul_of_nonneg_left hcX hu0
      have h2 : 2 ^ d / L * (nh + na + nb) ≤ 1 * (nh + na + nb) :=
        mul_le_mul_of_nonneg_right hu1 (by linarith)
      linarith
    have hCu := mul_le_mul_of_nonneg_left hu hCpe
    show (((bcodimIn (fun l => N' h l ⊓ yBox J'' φ'' l) (fun l => X0' l ⊓ yBox J'' φ'' l) +
        mnew S Cpe X0' a h : ℕ) : ℝ)) ≤
      (2 + 2 * Cpe) * ((((bcodimIn (S.N h) S.X0 + S.mm h : ℕ) : ℝ)) +
        ((bcodimIn (S.N a) S.X0 + S.mm a : ℕ) : ℝ) +
        ((bcodimIn (S.N (h + a)) S.X0 + S.mm (h + a) : ℕ) : ℝ)) + g +
        2 ^ d * Cpe / L * (c0 + ((q : ℝ) + 4 * d) * S.cap)
    push_cast
    have e3 : 2 ^ d * Cpe / L * (c0 + ((q : ℝ) + 4 * d) * S.cap) =
        Cpe * (2 ^ d * (c0 + ((q : ℝ) + 4 * d) * S.cap) / L) := by ring
    rw [e3]
    have p1 := mul_nonneg hCpe hnh0
    have p2 := mul_nonneg hCpe hna0
    have p3 := mul_nonneg hCpe hnb0
    have p4 := mul_nonneg hCpe hmh0
    have p5 := mul_nonneg hCpe hma0
    have p6 := mul_nonneg hCpe hmb0
    nlinarith

end Stage

/-! ### The stage statement -/

/-- **[H, Corollary 6.4]**: `HStageStmt p d` for `d ≥ 2`, from the peeling `PeelStmt p d`
([H, Proposition 4.1]). -/
theorem hStageStmt_of_peel (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hpe : PeelStmt p d) :
    HStageStmt p d := by
  classical
  obtain ⟨Cpe, Lpe, hCpe1, hLpe1, hpeel⟩ := hpe
  have hCpe : 0 ≤ Cpe := by linarith
  refine ⟨2 + 2 * Cpe, Cpe, max Lpe (2 ^ d), by linarith, hCpe, le_max_of_le_left hLpe1, ?_⟩
  intro β hβ hβ1 L ω hL hω hreg G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ S hlev hcap
  have hLpe : Lpe ≤ L := (le_max_left _ _).trans hL
  have h2L : (2 : ℝ) ^ d ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) h2L
  have hpf : PeelFor p Cpe L S.J S.φ := hpeel G S.m S.J S.φ L hLpe S.hs
  set qβ : ℕ := ⌈1 / β⌉₊ with hqβ
  set i : Fin d := ⟨S.lev, hlev⟩ with hi
  have hst := fun (q : ℕ) (t : Fin q → Λ) (a : Λ) (ha : S.has a) =>
    stage_state hd hT S i rfl hcap hCpe hL0 h2L hpf hω hreg q t a ha
  choose stg hstg using hst
  let dflt : HState T J₀ φ₀ L :=
    { m := S.m, J := S.J, φ := S.φ, hs := S.hs, hle := S.hle, lev := S.lev + 1
      cap := 2 * S.cap, X0 := S.X0, hX0 := S.hX0, has := fun _ => False, N := S.N, K := S.K
      F := S.F, E := S.E, mm := S.mm
      hN := fun _ h => h.elim, hK := fun _ h => h.elim, hF := fun _ h => h.elim
      hE := fun _ h => h.elim, row := fun _ h => h.elim }
  let nxt : (Fin (qβ + 1) → Λ) × Fin (qβ + 1) → HState T J₀ φ₀ L := fun c =>
    if ha : S.has (c.1 (Fin.last qβ)) then
      stg c.2.val (fun k => c.1 (Fin.castLE c.2.2.le k)) (c.1 (Fin.last qβ)) ha
    else dflt
  refine ⟨nxt, fun c => ?_, fun 𝒦 _ h𝒦 => ?_⟩
  · by_cases ha : S.has (c.1 (Fin.last qβ))
    · have e : nxt c = stg c.2.val (fun k => c.1 (Fin.castLE c.2.2.le k))
          (c.1 (Fin.last qβ)) ha := dif_pos ha
      rw [e]
      exact ⟨(hstg _ _ _ ha).1, (hstg _ _ _ ha).2.1⟩
    · have e : nxt c = dflt := dif_neg ha
      rw [e]
      exact ⟨rfl, rfl⟩
  · -- training and anchor
    have hR : ∀ h ∈ 𝒦, cdim (S.X0 i) (S.K h i) ≤ ⌊S.cap⌋₊ := fun h hh =>
      Nat.le_floor (cdimK_le S (h𝒦 h hh) i)
    obtain ⟨q, t, hq, ht𝒦, htrain⟩ :=
      train_var 𝒦 (fun h => S.K h i) (S.X0 i) ⌊S.cap⌋₊ hR β hβ
    obtain ⟨a, ha𝒦, hanch⟩ := exists_anchor 𝒦 (fun h => (S.rcost h : ℝ))
      (fun h h' => (cdim (S.X0 i ⊓ ⨅ k, S.K (t k) i)
        ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i)) ⊔
          (S.K h' i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t k) i))) : ℝ))
      (β * (⌊S.cap⌋₊ : ℝ)) htrain
    -- the conclusion for the state of `(q, t, a)`
    have key : ∀ (t' : Fin q → Λ) (a' : Λ) (ha' : S.has a'), t' = t → a' = a →
        (∀ h ∈ 𝒦, (stg q t' a' ha').has h) ∧
        wlen ω (stg q t' a' ha').J ≤ wlen ω S.J + 2 ^ S.lev * S.cap * ω ^ (d - 2) ∧
        ((stg q t' a' ha').fcost : ℝ) ≤ S.fcost + ((qβ : ℝ) + d) * S.cap ∧
        ∑ h : 𝒦, ((stg q t' a' ha').rcost h : ℝ) ≤
          3 * (2 + 2 * Cpe) * ∑ h : 𝒦, (S.rcost h : ℝ) +
            Fintype.card 𝒦 * ((2 + 2 * Cpe) * β * S.cap +
              2 ^ d * Cpe / L * (S.fcost + ((qβ : ℝ) + 4 * d) * S.cap)) := by
      rintro t' a' ha' rfl rfl
      obtain ⟨-, -, hw, hfc, hrow⟩ := hstg q t' a' ha'
      have htS : ∀ k, S.has (t' k) := fun k => h𝒦 _ (ht𝒦 k)
      have hqr : (q : ℝ) ≤ qβ := by exact_mod_cast hq
      have hfl : ((⌊S.cap⌋₊ : ℕ) : ℝ) ≤ S.cap := Nat.floor_le hcap
      have hc0 : (0 : ℝ) ≤ S.fcost := Nat.cast_nonneg _
      have htail : 2 ^ d * Cpe / L * (S.fcost + ((q : ℝ) + 4 * d) * S.cap) ≤
          2 ^ d * Cpe / L * (S.fcost + ((qβ : ℝ) + 4 * d) * S.cap) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
      refine ⟨fun h hh => (hrow h (h𝒦 h hh) (h𝒦 _ (𝒦.add_mem hh ha𝒦))).1, hw,
        (hfc htS).trans (by nlinarith), ?_⟩
      set A : ℝ := 2 + 2 * Cpe with hA
      have hA1 : 1 ≤ A := by linarith
      set tail : ℝ := 2 ^ d * Cpe / L * (S.fcost + ((qβ : ℝ) + 4 * d) * S.cap) with htaildef
      have hterm : ∀ h : 𝒦, ((stg q t' a' ha').rcost h : ℝ) ≤
          A * (S.rcost h : ℝ) + A * ((S.rcost a' : ℝ) + S.rcost ((h : Λ) + a') +
            (cdim (S.X0 i ⊓ ⨅ k, S.K (t' k) i)
              ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i)) ⊔
                (S.K ((h : Λ) + a') i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i))) : ℝ)) + tail := by
        intro h
        have h1 := (hrow h (h𝒦 h h.2) (h𝒦 _ (𝒦.add_mem h.2 ha𝒦))).2 htS
        have hg0 : (0 : ℝ) ≤ (cdim (S.X0 i ⊓ ⨅ k, S.K (t' k) i)
            ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i)) ⊔
              (S.K ((h : Λ) + a') i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i))) : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg (sub_nonneg.2 hA1) hg0]
      calc ∑ h : 𝒦, ((stg q t' a' ha').rcost h : ℝ)
          ≤ ∑ h : 𝒦, (A * (S.rcost h : ℝ) + A * ((S.rcost a' : ℝ) + S.rcost ((h : Λ) + a') +
            (cdim (S.X0 i ⊓ ⨅ k, S.K (t' k) i)
              ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i)) ⊔
                (S.K ((h : Λ) + a') i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i))) : ℝ)) + tail) :=
            Finset.sum_le_sum fun h _ => hterm h
        _ = A * ∑ h : 𝒦, (S.rcost h : ℝ) + A * ∑ h : 𝒦, ((S.rcost a' : ℝ) +
              S.rcost ((h : Λ) + a') +
              (cdim (S.X0 i ⊓ ⨅ k, S.K (t' k) i)
                ((S.K h i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i)) ⊔
                  (S.K ((h : Λ) + a') i ⊓ (S.X0 i ⊓ ⨅ k, S.K (t' k) i))) : ℝ)) +
              Fintype.card 𝒦 * tail := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ A * ∑ h : 𝒦, (S.rcost h : ℝ) + A * (2 * ∑ h : 𝒦, (S.rcost h : ℝ) +
              β * (⌊S.cap⌋₊ : ℝ) * Fintype.card 𝒦) + Fintype.card 𝒦 * tail := by
            have := mul_le_mul_of_nonneg_left hanch (by linarith : (0 : ℝ) ≤ A)
            linarith
        _ ≤ 3 * A * ∑ h : 𝒦, (S.rcost h : ℝ) + Fintype.card 𝒦 * (A * β * S.cap + tail) := by
            have hK0 : (0 : ℝ) ≤ Fintype.card 𝒦 := Nat.cast_nonneg _
            have h1 : A * β * (⌊S.cap⌋₊ : ℝ) * Fintype.card 𝒦 ≤ A * β * S.cap * Fintype.card 𝒦 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfl (by positivity)) hK0
            linarith
    -- the transcript
    have hqlt : q < qβ + 1 := by omega
    let c : (Fin (qβ + 1) → Λ) × Fin (qβ + 1) :=
      (fun j => if hj : j.val < q then t ⟨j.val, hj⟩ else a, ⟨q, hqlt⟩)
    have hca : c.1 (Fin.last qβ) = a := dif_neg (by simp only [Fin.val_last]; omega)
    have hct : (fun k : Fin q => c.1 (Fin.castLE hqlt.le k)) = t := funext fun k => by
      show (if hj : (Fin.castLE hqlt.le k).val < q then t ⟨(Fin.castLE hqlt.le k).val, hj⟩
        else a) = t k
      rw [dif_pos (show (Fin.castLE hqlt.le k).val < q from k.2)]
      rfl
    have hac : S.has (c.1 (Fin.last qβ)) := hca ▸ h𝒦 a ha𝒦
    refine ⟨c, ?_⟩
    have e : nxt c = stg c.2.val (fun k => c.1 (Fin.castLE c.2.2.le k))
        (c.1 (Fin.last qβ)) hac := dif_pos hac
    rw [e]
    exact key _ _ hac hct hca

end RestrictedKAP.PIT.Gen
