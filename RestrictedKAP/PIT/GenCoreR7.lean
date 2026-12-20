module

public import RestrictedKAP.PIT.GenCoreR6

/-!
# The reinsertion bound: reduction to lists on the whole spaces

Reference: [G, Remark 2.3(f)] (a list on a box `Y` is a list on the spaces `Y i`).

* `idl_res`, `idl_ext`, `relLE_ext`, `slope_res`, `unInd_res`, `trk_ext` : transport of ideals,
  relative ranks, slopes, independence of unaries and tuple ranks between a box `Y` of the spaces
  `G i` and the whole spaces `↥(Y i)` (`resF`: restriction of a form to the box; `extF`: extension
  by projections).
* `RPrimeTop p ι h L b` : the reinsertion bound `R'(d, h)` for lists on the whole spaces
  (`RPrime` with `Y = ⊤`).
* `rprime_of_top` : `RPrimeTop p ι h L b → RPrime p ι h L b`.
* `RInputTop p` : **the remaining statement** in its reduced form, and
  `rinput_of_top : RInputTop p → RInput p`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse

section Transport

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ} {A : Finset ι}
  {Y : Bx p G} {π : ∀ i, G i →ₗ[ZMod p] Y i}

/-- A form on `A` at a point of the box (in the slots `A`) is its restriction at the projected
point. -/
theorem res_proj (hπ : ∀ i (y : Y i), π i (y : G i) = y) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p A f) {x : ∀ i, G i} (hx : OnS A Y x) :
    resF Y f (fun i => π i (x i)) = f x := by
  refine hf.1 _ _ fun i hi => ?_
  have := hπ i ⟨x i, hx i hi⟩
  exact congrArg Subtype.val this

theorem idl_res {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y) :
    resF Y α ∈ Idl J (fun k => resF Y (g k)) S A (fun _ => ⊤ : Bx p (fun i => ↥(Y i))) := by
  obtain ⟨ψ, hψ, hα⟩ := h
  exact ⟨fun k => resF Y (ψ k), fun k hk hkA => fo_resF Y (hψ k hk hkA),
    fun y _ => hα _ fun i _ => (y i).2⟩

theorem idl_ext (hπ : ∀ i (y : Y i), π i (y : G i) = y) (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    {β : (∀ i, Y i) → ZMod p}
    (h : β ∈ Idl J (fun k => resF Y (g k)) S A (fun _ => ⊤ : Bx p (fun i => ↥(Y i)))) :
    extF π β ∈ Idl J g S A Y := by
  obtain ⟨ψ, hψ, hβ⟩ := h
  refine ⟨fun k => extF π (ψ k), fun k hk hkA => fo_extF π (hψ k hk hkA), fun x hx => ?_⟩
  show β (fun i => π i (x i)) = _
  rw [hβ _ fun _ _ => Submodule.mem_top]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  beta_reduce
  rw [res_proj hπ (hg k h1) (hx.mono h2 fun _ => le_rfl)]
  rfl

theorem relLE_ext (hπ : ∀ i (y : Y i), π i (y : G i) = y)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p A f)
    {r : ℕ}
    (h : RelLE J (fun k => resF Y (g k)) S A (fun _ => ⊤ : Bx p (fun i => ↥(Y i)))
      (resF Y f) r) : RelLE J g S A Y f r := by
  classical
  obtain ⟨β, ε, hβ, hε, he⟩ := h
  obtain ⟨r', hr', A', β', γ', hI, hx⟩ := hε
  refine ⟨extF π β, extF π ε,
    idl_ext hπ (fun k hk => hg k (Finset.mem_filter.1 hk).1) hβ, ?_, fun x hx' => ?_⟩
  · exact ⟨r', hr', A', fun s => extF π (β' s), fun s => extF π (γ' s),
      fun s => ⟨(hI s).1, (hI s).2.1, (hI s).2.2.1, fo_extF π (hI s).2.2.2.1,
        fo_extF π (hI s).2.2.2.2⟩, fun x => hx _⟩
  · rw [← res_proj hπ hf hx']
    exact he _ fun _ _ => Submodule.mem_top

variable [Fintype κ]

theorem slope_res (hπ : ∀ i (y : Y i), π i (y : G i) = y)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) {L : ℝ} (hsl : Slope J g S A Y L) :
    Slope J (fun k => resF Y (g k)) S A (fun _ => ⊤ : Bx p (fun i => ↥(Y i))) L := by
  intro W hW hpos
  obtain ⟨c, hc, hr⟩ := hsl W hW hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  exact relLE_ext hπ hg (f := fun x => ∑ k ∈ S, c k * g k x) (fo_label hg (hW c hc)) hrel

theorem unInd_res (hπ : ∀ i (y : Y i), π i (y : G i) = y)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hU : UnInd J g S Y) :
    UnInd J (fun k => resF Y (g k)) S (fun _ => ⊤ : Bx p (fun i => ↥(Y i))) := by
  intro i c hc h0
  refine hU i c hc fun x hx => ?_
  rw [← h0 (fun i' => π i' (x i')) fun _ _ => Submodule.mem_top]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hk' : J k = {i}
  · beta_reduce
    rw [res_proj hπ (hg k hk) (hk' ▸ hx)]
  · rw [hc k fun h => hk' h.2, zero_mul, zero_mul]

theorem trk_ext [Fintype ι] (hπ : ∀ i (y : Y i), π i (y : G i) = y) {S' T : Finset κ}
    {I : Finset ι} {P : κ → (∀ i, G i) → ZMod p} (hg : ∀ k ∈ S', IsFormOn p (J k) (g k))
    (hPf : ∀ k ∈ T, IsFormOn p Iᶜ (P k)) {r : ℕ}
    (h : TrkLE J (fun k => resF Y (g k)) S' I (fun _ => ⊤ : Bx p (fun i => ↥(Y i))) T
      (fun k => resF Y (P k)) r) : TrkLE J g S' I Y T P r := by
  obtain ⟨r0, h0, C, b, γ, Q, hC, hQ, hP⟩ := h
  refine ⟨r0, h0, C, fun s k => extF π (b s k), fun s => extF π (γ s), fun k => extF π (Q k),
    fun s => ⟨(hC s).1, (hC s).2.1, fun k => fo_extF π ((hC s).2.2.1 k), fo_extF π (hC s).2.2.2⟩,
    fun k hk => idl_ext hπ hg (hQ k hk), fun k hk x hx => ?_⟩
  rw [← res_proj hπ (hPf k hk) hx]
  exact hP k hk _ fun _ _ => Submodule.mem_top

end Transport

/-- **The reinsertion bound `R'(d, h)` for lists on the whole spaces**: `RPrime` with `Y = ⊤`. -/
def RPrimeTop (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (h : ℕ) (L b : ℝ) :
    Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (j : ι) (Os Bq : Finset κ) (P : κ → (∀ i, G i) → ZMod p)
    (θ : Type) [Fintype θ] (A : θ → Finset ι) (γ Γ : θ → (∀ i, G i) → ZMod p),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
    UnInd J g S (fun _ => ⊤) → (∀ A, 2 ≤ A.card → Slope J g S A (fun _ => ⊤) L) →
    (∀ k ∈ S, j ∈ J k → (J k).card ≤ h) →
    (∀ k ∈ Os, k ∈ S ∧ j ∉ J k) →
    (∀ k ∈ Bq, k ∈ S ∧ (k ∈ Os ∨ (j ∈ J k ∧ (J k).card < h))) →
    (∀ k ∈ S, j ∈ J k → (J k).card = h →
      IsFormOn p (J k)ᶜ (P k) ∧ P k ∈ Idl J g S (J k)ᶜ (fun _ => ⊤)) →
    (∀ a, (A a).Nonempty ∧ A a ≠ Finset.univ ∧ IsFormOn p (A a) (γ a) ∧
      γ a ∈ Idl J g (S.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) (A a) (fun _ => ⊤) ∧
      IsFormOn p (A a)ᶜ (Γ a)) →
    (fun x => ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * P k x -
        ∑ a, γ a x * Γ a x) ∈
      Idl J g Bq Finset.univ (fun _ => ⊤) →
    ∃ r : Finset ι → ℕ,
      (∀ I, j ∈ I → I.card = h →
        TrkLE J g Os I (fun _ => ⊤) (S.filter fun k => J k = I) P (r I)) ∧
      ((∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, r I : ℕ) : ℝ) ≤
        b * Fintype.card θ

section Reduce

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The reinsertion bound on a box from the reinsertion bound on the whole spaces. -/
theorem rprime_of_top {h : ℕ} {L b : ℝ} (hR : RPrimeTop p ι h L b) : RPrime p ι h L b := by
  classical
  intro G _ _ _ κ _ J g S Y j Os Bq P θ _ A γ Γ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨π, hπ⟩ := exists_proj Y
  letI : ∀ i, Fintype ↥(Y i) := fun i => Fintype.ofFinite _
  obtain ⟨r, hr1, hr2⟩ := hR (fun i => ↥(Y i)) κ J (fun k => resF Y (g k)) S j Os Bq
    (fun k => resF Y (P k)) θ A (fun a => resF Y (γ a)) (fun a => resF Y (Γ a))
    (fun k hk => fo_resF Y (h1 k hk)) h2 (unInd_res hπ h1 h3)
    (fun A hA => slope_res hπ h1 (h4 A hA)) h5 h6 h7
    (fun k hk hj hc => ⟨fo_resF Y (h8 k hk hj hc).1, idl_res (h8 k hk hj hc).2⟩)
    (fun a => ⟨(h9 a).1, (h9 a).2.1, fo_resF Y (h9 a).2.2.1, idl_res (h9 a).2.2.2.1,
      fo_resF Y (h9 a).2.2.2.2⟩)
    (idl_res h10)
  refine ⟨r, fun I hj hc => ?_, hr2⟩
  refine trk_ext hπ (fun k hk => h1 k (h6 k hk).1) (fun k hk => ?_) (hr1 I hj hc)
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
  have := (h8 k hk1 (hk2 ▸ hj) (hk2 ▸ hc)).1
  rwa [hk2] at this

/-- **The remaining statement, reduced form** ([R, Theorem 5.1] for lists on the whole spaces):
for `d = |ι| ≥ 4` and `2 ≤ h ≤ d - 2`, capture at the arities `< d`, `M` at the arities `< d`
(`LowM`) and `M(d, h')` for `2 ≤ h' < h` give `RPrimeTop p ι h L b` for some `L` and `b ≥ 0`.
Not proved here. -/
def RInputTop (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 4 ≤ Fintype.card ι →
    (∀ q, 2 ≤ q → q < Fintype.card ι → CapAdjoin.CapAdjoinStmt p q) →
    LowM p (Fintype.card ι) → ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 2 →
    (∀ h', 2 ≤ h' → h' < h → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h' C ϑ) →
    ∃ L b : ℝ, 0 ≤ b ∧ RPrimeTop p ι h L b

theorem rinput_of_top (hin : RInputTop p) : RInput p := by
  intro ι _ _ hd hcap hlow h h2 hh hM
  obtain ⟨L, b, hb, hR⟩ := hin ι hd hcap hlow h h2 hh hM
  exact ⟨L, b, hb, rprime_of_top hR⟩

/-- **Theorem 1.4 at arity `d`** from `RInputTop p` and `Combined p q`, `2 ≤ q < d`. -/
theorem thm14_of_combined_top (hin : RInputTop p) (d : ℕ)
    (hlow : ∀ q, 2 ≤ q → q < d → RanSteps.Raw.Combined p q) :
    Gen.EstimateStmt p d ∧ Gen.FreeStmt p d :=
  thm14_of_combined (rinput_of_top hin) d hlow

end Reduce

end RestrictedKAP.PIT.Gen14
