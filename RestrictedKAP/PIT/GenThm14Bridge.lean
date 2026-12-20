module

public import RestrictedKAP.PIT.GenStmts
public import RestrictedKAP.PIT.GenThm14Unary

/-!
# Theorem 1.4 at general arity: the bridge to `EstimateStmt` (`FormList` language)

Reference: [G] = `thm14_general.tex`.

* `slope_of_hasSlope` : `Coordinates.HasSlopeAtLeast` gives the slope of `GenThm14Elem.lean`.
* `estimateStmt_of_mfull` : `M(d, h)` for all `2 ≤ h < d` in the internal language (`MFull`, on
  the slots `Fin d`) gives `Gen.EstimateStmt p d`.
* `CoreStmt p ι` : the remaining hard statement, `M_{d-2}(d, h)` for `2 ≤ h ≤ d - 2`
  ([G, §5.1 (i)]; empty for `d ≤ 3`).
* `estimateStmt_of_core` : `CoreStmt p (Fin d) → EstimateStmt p d` for `d ≥ 3`
  ([G, Theorem 5.3, Proposition 3.6]).
* `estimateStmt_le_two`, **`estimateStmt_three`** : `EstimateStmt p d` for `d ≤ 3` and every
  prime `p`, with no hypothesis ([G, Corollary 6.1(b)]).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim)

section Proj

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- Extension of a form on a box by projections ([G, Lemma 3.1], `f^π`). -/
def extF {Y : Bx p G} (π : ∀ i, G i →ₗ[ZMod p] Y i) (f : (∀ i, Y i) → ZMod p) :
    (∀ i, G i) → ZMod p :=
  fun x => f (fun i => π i (x i))

/-- Restriction of a global form to a box. -/
def resF (Y : Bx p G) (f : (∀ i, G i) → ZMod p) : (∀ i, Y i) → ZMod p :=
  fun y => f (fun i => (y i : G i))

theorem fo_extF {Y : Bx p G} (π : ∀ i, G i →ₗ[ZMod p] Y i) {I : Finset ι}
    {f : (∀ i, Y i) → ZMod p} (hf : IsFormOn p I f) : IsFormOn p I (extF π f) := by
  refine ⟨fun x y h => hf.1 _ _ (fun i hi => by rw [h i hi]), fun i hi x a b => ?_⟩
  have key : ∀ v : G i, (fun j => π j (Function.update x i v j)) =
      Function.update (fun j => π j (x j)) i (π i v) := by
    intro v
    funext j
    exact Function.apply_update (fun j (v : G j) => π j v) x i v j
  unfold extF
  simp only [key, map_add]
  exact hf.2 i hi _ _ _

theorem fo_resF (Y : Bx p G) {I : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) : IsFormOn p I (resF Y f) := by
  refine ⟨fun x y hxy => hf.1 _ _ (fun i hi => congrArg Subtype.val (hxy i hi)), ?_⟩
  intro i hi x a b
  have key : ∀ (y : ∀ i, Y i) (v : Y i),
      (fun j => ((Function.update y i v j : Y j) : G j)) =
        Function.update (fun j => (y j : G j)) i (v : G i) := by
    intro y v
    funext j
    exact Function.apply_update (fun j (v : Y j) => (v : G j)) y i v j
  unfold resF
  simp only [key]
  simpa using hf.2 i hi (fun j => (x j : G j)) (a : G i) (b : G i)

theorem exists_proj (Y : Bx p G) :
    ∃ π : ∀ i, G i →ₗ[ZMod p] Y i, ∀ i (y : Y i), π i (y : G i) = y := by
  have : ∀ i, ∃ π : G i →ₗ[ZMod p] Y i, ∀ y : Y i, π (y : G i) = y := by
    intro i
    obtain ⟨π, hπ⟩ := (Y i).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    exact ⟨π, fun y => by
      have := congrArg (fun f => f y) hπ
      simpa using this⟩
  choose π hπ using this
  exact ⟨π, hπ⟩

end Proj

section SumFilter

theorem sum_filter_eq_of {α R : Type} [AddCommMonoid R] {s : Finset α} {Q : α → Prop}
    {inst : DecidablePred Q} {f : α → R} (g : α → R) (h1 : ∀ k ∈ s, Q k → f k = g k)
    (h0 : ∀ k ∈ s, ¬ Q k → g k = 0) : ∑ k ∈ @Finset.filter α Q inst s, f k = ∑ k ∈ s, g k := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hQ : Q k
  · rw [if_pos hQ, h1 k hk hQ]
  · rw [if_neg hQ, h0 k hk hQ]

theorem ite_eq_ite' {α : Type} {c c' : Prop} {i : Decidable c} {i' : Decidable c'}
    (hcc : c ↔ c') {a a' b b' : α} (ha : c → a = a') (hb : ¬ c → b = b') :
    @ite α c i a b = @ite α c' i' a' b' := by
  by_cases h : c
  · rw [if_pos h, if_pos (hcc.1 h)]
    exact ha h
  · rw [if_neg h, if_neg (fun h' => h (hcc.2 h'))]
    exact hb h

end SumFilter

section Bridge

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- A sum over the filter of `idealOn` (any decidability instance), in `ite` form. -/
theorem restrict_sum {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] (L : FormList p G) (Y : Bx p G) (I : Finset (Fin d))
    (sel : Fin L.m → Prop) (ψ : Fin L.m → (∀ i, Y i) → ZMod p) (y : ∀ i, Y i)
    {inst : DecidablePred fun k : Fin L.m => sel k ∧ L.supp k ⊆ I} :
    ∑ k ∈ @Finset.filter _ (fun k : Fin L.m => sel k ∧ L.supp k ⊆ I) inst Finset.univ,
        L.form k (fun i => (y i : G i)) * ψ k y =
      ∑ k : Fin L.m, if sel k ∧ L.supp k ⊆ I then L.form k (fun i => (y i : G i)) * ψ k y
        else 0 := by
  rw [Finset.sum_filter]

/-- The slope of `Coordinates.lean` gives the slope of `GenThm14Elem.lean`. -/
theorem slope_of_hasSlope {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] (L : FormList p G) (A : Finset (Fin d)) (s : ℝ)
    (h : HasSlopeAtLeast p L A s) :
    Slope L.supp L.form Finset.univ A (fun _ => ⊤) s := by
  classical
  intro W hW hpos
  obtain ⟨c, hc, hlt⟩ := h W
    (fun c hc k hk => hW c hc k fun h' => hk h'.2) hpos
  refine ⟨c, hc, fun r hrel => lt_of_lt_of_le hlt ?_⟩
  have : relPrank p A L (fun k => L.supp k ⊂ A) (fun x => ∑ k, c k * L.form k x) ≤ r := by
    refine Nat.sInf_le ?_
    obtain ⟨β, ε, hβ, hε, he⟩ := hrel
    obtain ⟨ψ, hψ, hβx⟩ := hβ
    have htop : ∀ x : ∀ i, G i, OnS A (fun _ => (⊤ : Submodule (ZMod p) _)) x :=
      fun x i _ => Submodule.mem_top
    refine ⟨β, ⟨ψ, fun k hk hkA => hψ k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩) hkA,
      fun x => ?_⟩, prOn_ext hε fun x => ?_⟩
    · rw [hβx x (htop x)]
      symm
      refine sum_filter_eq_of (fun k => if L.supp k ⊂ A ∧ L.supp k ⊆ A then
        L.form k x * ψ k x else 0) (fun k _ hk => by rw [if_pos hk])
        (fun k _ hk => by rw [if_neg hk]) |>.trans ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : L.supp k ⊂ A <;> by_cases h2 : L.supp k ⊆ A <;> simp [h1, h2]
    · have := he x (htop x)
      beta_reduce at this ⊢
      rw [this]; ring
  exact_mod_cast this

set_option maxHeartbeats 1600000 in
/-- **The bridge.**  `M(d, h)` for all `2 ≤ h < d`, in the internal language on the slots
`Fin d`, gives `EstimateStmt p d` (the quantitative Theorem 1.4 of `Coordinates.lean`). -/
theorem estimateStmt_of_mfull {d : ℕ} {C ϑ : ℝ} (hC : 0 ≤ C)
    (hM : ∀ h, 2 ≤ h → h < d → MFull p (Fin d) h C ϑ) : Gen.EstimateStmt p d := by
  classical
  refine ⟨C + 1, fun _ => max ϑ 1, by linarith,
    fun _ => lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro G _ _ _ L hprop hUI Lsl hthr hsl j h h2 hhd hmark hex Y P E w hP hE hrel
  obtain ⟨π, hπ⟩ := exists_proj Y
  obtain ⟨ψ, hψ, hrelx⟩ := hrel
  set Hp : Fin L.m → Prop := fun k => j ∈ L.supp k ∧ (L.supp k).card = h with hHp
  set a : Fin L.m → (∀ i, G i) → ZMod p := fun k x =>
    if Hp k then extF π (P k) x else - extF π (ψ k) x with ha
  set Lsl' : Finset (Fin d) → ℝ := fun A => if 2 ≤ A.card then Lsl A else max ϑ 1 with hLsl'
  have hL' : ∀ A, ϑ ≤ Lsl' A := by
    intro A
    by_cases hA : 2 ≤ A.card
    · simp only [hLsl', hA, if_true]
      exact (le_max_left _ _).trans (hthr A hA)
    · simp only [hLsl', hA, if_false]
      exact le_max_left _ _
  have hsl' : ∀ A : Finset (Fin d), 2 ≤ A.card →
      Slope L.supp L.form Finset.univ A (fun _ => ⊤) (Lsl' A) := by
    intro A hA
    simp only [hLsl', hA, if_true]
    exact slope_of_hasSlope L A _ (hsl A hA)
  have haf : ∀ k ∈ (Finset.univ : Finset (Fin L.m)), IsFormOn p (L.supp k)ᶜ (a k) := by
    intro k _
    by_cases hk : Hp k
    · refine fo_ext (fo_extF π (hP k hk.1 hk.2)) fun x => ?_
      simp only [ha, hk, if_true]
    · refine fo_ext (fo_neg (fo_extF π (fo_congr (Finset.compl_eq_univ_sdiff _).symm
        (hψ k hk (Finset.subset_univ _))))) fun x => ?_
      simp only [ha, hk, if_false]
  have hE' : PartitionRankLE p (extF π E) w := by
    obtain ⟨w', hw', Ie, β, γ, hI, hEx⟩ := hE
    exact ⟨w', hw', Ie, fun e => extF π (β e), fun e => extF π (γ e),
      fun e => ⟨(hI e).1, (hI e).2.1, fo_extF π (hI e).2.2.1, fo_extF π (hI e).2.2.2⟩,
      fun x => hEx _⟩
  have hrel' : ∀ x, OnS Finset.univ Y x →
      ∑ k ∈ (Finset.univ : Finset (Fin L.m)), L.form k x * a k x = extF π E x := by
    intro x hx
    set y : ∀ i, Y i := fun i => ⟨x i, hx i (Finset.mem_univ i)⟩ with hy
    have hxy : (fun i => π i (x i)) = y := funext fun i => hπ i (y i)
    have hext : ∀ f : (∀ i, Y i) → ZMod p, extF π f x = f y := fun f => by
      unfold extF
      rw [hxy]
    have hform : ∀ k, (L.restrict Y).form k y = L.form k x := fun k => rfl
    have hA : ∀ k, Hp k → L.form k x * P k y = L.form k x * a k x := by
      intro k hk
      simp only [ha, hk, if_true, hext]
    have hB : ∀ k, ¬ Hp k → L.form k x * ψ k y = - (L.form k x * a k x) := by
      intro k hk
      simp only [ha, hk, if_false, hext]
      ring
    have h1 := (hrelx y).trans (restrict_sum L Y Finset.univ (fun k => ¬ Hp k) ψ y)
    have h0 : (∑ k, if Hp k then L.form k x * a k x else 0) - E y =
        ∑ k, if Hp k then 0 else - (L.form k x * a k x) := by
      refine (congrArg (fun t => t - E y) (sum_filter_eq_of (s := Finset.univ) (Q := Hp)
        (f := fun k => L.form k x * P k y) (fun k => if Hp k then L.form k x * a k x else 0)
        (fun k _ hk => by rw [if_pos hk]; exact hA k hk)
        (fun k _ hk => by rw [if_neg hk])).symm).trans (h1.trans ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : Hp k
      · exact (if_neg (fun h' : ¬ Hp k ∧ L.supp k ⊆ Finset.univ => h'.1 hk)).trans
          (if_pos hk).symm
      · exact (if_pos (⟨hk, Finset.subset_univ _⟩ : ¬ Hp k ∧ L.supp k ⊆ Finset.univ)).trans
          ((hB k hk).trans (if_neg hk).symm)
    rw [hext]
    have e : ∑ k, L.form k x * a k x = ∑ k, (if Hp k then L.form k x * a k x else 0) -
        ∑ k, (if Hp k then 0 else - (L.form k x * a k x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : Hp k
      · rw [if_pos hk, if_pos hk, sub_zero]
      · rw [if_neg hk, if_neg hk]; ring
    rw [e]
    linear_combination h0
  obtain ⟨r, hr, hN⟩ := hM h h2 hhd G (Fin L.m) L.supp L.form Finset.univ Y Lsl' j a
    (extF π E) w (fun k _ => L.isForm k) (fun k _ => ⟨L.supp_nonempty k, hprop k⟩) hL' hsl'
    (fun k _ => hmark k) haf hE' hrel'
  refine ⟨r, fun I hI => ?_, ?_⟩
  · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 hI
    have hH : Hp k₀ := (Finset.mem_filter.1 hk₀).2
    obtain ⟨r0, h0, Cc, b, γ, Q, hCc, hQ, hPx⟩ := hr _ hH.1 hH.2
    have hcoe : ∀ (B : Finset (Fin d)) (y : ∀ i, Y i), OnS B Y (fun i => (y i : G i)) :=
      fun B y i _ => (y i).2
    have hextc : ∀ (f : (∀ i, Y i) → ZMod p) (y : ∀ i, Y i),
        extF π f (fun i => (y i : G i)) = f y := fun f y => by
      unfold extF
      exact congrArg f (funext fun i => hπ i (y i))
    refine ⟨r0, h0, fun s => (L.supp k₀)ᶜ \ Cc s, fun s k => resF Y (b s k),
      fun s => resF Y (γ s), fun k => resF Y (Q k), fun s => ?_, fun k hk => ?_,
      fun k hk y => ?_⟩
    · obtain ⟨h3, h4, h5, h6⟩ := hCc s
      have e : (L.supp k₀)ᶜ \ ((L.supp k₀)ᶜ \ Cc s) = Cc s := Finset.sdiff_sdiff_eq_self h4
      exact ⟨Finset.sdiff_subset, by rw [e]; exact h3, fun k => fo_resF Y (h5 k),
        by rw [e]; exact fo_resF Y h6⟩
    · have hkI : L.supp k = L.supp k₀ := (Finset.mem_filter.1 hk).2.2.2
      obtain ⟨ψq, hψq, hQx⟩ := hQ k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkI⟩)
      refine ⟨fun k' => resF Y (ψq k'),
        fun k' _ hk'I => fo_resF Y (hψq k' (Finset.mem_univ _) hk'I), fun y => ?_⟩
      refine Eq.trans ?_ (restrict_sum L Y (L.supp k₀)ᶜ (fun _ => True)
        (fun k' => resF Y (ψq k')) y).symm
      show Q k (fun i => (y i : G i)) = _
      rw [hQx _ (hcoe _ y), Finset.sum_filter]
      refine Finset.sum_congr rfl fun k' _ => ?_
      exact ite_eq_ite' ⟨fun h' => ⟨trivial, h'⟩, fun h' => h'.2⟩ (fun _ => rfl) (fun _ => rfl)
    · obtain ⟨hk1, hk2, hkI⟩ := (Finset.mem_filter.1 hk).2
      have := hPx k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkI⟩) _ (hcoe _ y)
      simp only [ha, show Hp k from ⟨hk1, hk2⟩, if_true, hextc] at this
      rw [this]
      rfl
  · have hcd : ∀ i, cdim (⊤ : Submodule (ZMod p) (G i)) (Y i) =
        finrank (ZMod p) (G i ⧸ Y i) := by
      intro i
      have := Submodule.finrank_quotient_add_finrank (Y i)
      unfold cdim
      rw [inf_top_eq, finrank_top]
      omega
    have hsig : sig L.supp Finset.univ Lsl' =
        ∑ A ∈ Finset.univ.filter
          (fun A : Finset (Fin d) => 2 ≤ A.card ∧ ∃ k, L.supp k = A), 1 / Lsl A := by
      unfold sig
      refine Finset.sum_congr ?_ fun A hA => ?_
      · ext A
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact and_comm
      · have : 2 ≤ A.card := (Finset.mem_filter.1 hA).2.1
        simp only [hLsl', this, if_true]
    have hc : ((∑ i, cdim (⊤ : Submodule (ZMod p) (G i)) (Y i) : ℕ) : ℝ) =
        ∑ i, (finrank (ZMod p) (G i ⧸ Y i) : ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [hcd]
    rw [hsig, hc] at hN
    have hσ0 : 0 ≤ ∑ A ∈ Finset.univ.filter
        (fun A : Finset (Fin d) => 2 ≤ A.card ∧ ∃ k, L.supp k = A), 1 / Lsl A := by
      refine Finset.sum_nonneg fun A hA => div_nonneg zero_le_one ?_
      have h1 : 2 ≤ A.card := (Finset.mem_filter.1 hA).2.1
      have h3 := hthr A h1
      have h4 : (1 : ℝ) ≤ max ϑ 1 := le_max_right _ _
      linarith
    have hc0 : 0 ≤ ∑ i, (finrank (ZMod p) (G i ⧸ Y i) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    have hX := add_nonneg hw0 (mul_nonneg hc0 hσ0)
    refine le_trans ?_ (hN.trans (by nlinarith))
    exact le_of_eq rfl

end Bridge

section Final

variable {p : ℕ} [Fact p.Prime]

/-- **The remaining hard statement** ([G, §5.1 (i)]): `M_{d-2}(d, h)` for all `2 ≤ h ≤ d - 2`,
`d = |ι|`, with a common constant and threshold.  Empty for `d ≤ 3`.  For `d ≥ 5` it is
[G, Theorem 8.2] with [R, Theorem 5.1] (not formalized here). -/
def CoreStmt (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∃ C ϑ : ℝ, 0 ≤ C ∧ 1 ≤ ϑ ∧
    ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 2 → MAt p ι (Fintype.card ι - 2) h C ϑ

theorem coreStmt_of_card_le_three {ι : Type} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 3) : CoreStmt p ι :=
  ⟨0, 1, le_rfl, le_rfl, fun h h2 hh => by omega⟩

/-- **[G, Theorem 5.3] + [G, Proposition 3.6], in the `FormList` language**: for `d ≥ 3`,
`M_{d-2}(d, ·)` gives the quantitative Theorem 1.4 at arity `d`. -/
theorem estimateStmt_of_core {d : ℕ} (hd : 3 ≤ d) (hcore : CoreStmt p (Fin d)) :
    Gen.EstimateStmt p d := by
  obtain ⟨C, ϑ, hC, hϑ, hM⟩ := hcore
  obtain ⟨C', ϑ', hC', hϑ', hM'⟩ := top_degree (by simpa using hd) hC hϑ hM
  exact estimateStmt_of_mfull hC' fun h h2 hhd =>
    mfull_of_mat h2 hC' (by linarith) (hM' h h2 (by simp; omega))

/-- `EstimateStmt p d` is empty for `d ≤ 2` (no `h` with `2 ≤ h < d`). -/
theorem estimateStmt_le_two {d : ℕ} (hd : d ≤ 2) : Gen.EstimateStmt p d :=
  estimateStmt_of_mfull (C := 0) (ϑ := 1) le_rfl fun h h2 hhd => by omega

/-- **The quantitative Theorem 1.4 at arity `3`**, every prime `p` ([G, Corollary 6.1(b)]). -/
theorem estimateStmt_three : Gen.EstimateStmt p 3 :=
  estimateStmt_of_core le_rfl (coreStmt_of_card_le_three (by simp))

end Final

end RestrictedKAP.PIT.Gen14
