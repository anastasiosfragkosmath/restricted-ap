module

public import RestrictedKAP.PIT.GenHInit
public import RestrictedKAP.PIT.GenLemmaN

/-!
# `UOutStmt p d` for every `d` ([U, Theorem 7.1], conclusion)

Lemma N gives `𝒩`; the box `B_h ≤ Y(𝔏)` of the state is replaced by a box `B̃_h` of codimension
`≤ cap` in `X` itself: the form `D = T_h - F_h - E_h` vanishes on `B_h`, so (cutting `B_h` inside
`Y(𝔏)` with `exists_cutmap` and `decomp`) it is the sum of an element of the ideal of `𝔏` and of
products `μ_{ik} g_{ik}` with linear forms `μ_{ik}` which cut out `B̃_h`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply cutM cutM_inl cutM_inr cutM_zero)
open RestrictedKAP.PIT.RanSteps.Three (cdim exists_cutmap decomp)

section UOut

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem isFormOn_univ_of_partitionRankLE {E : (∀ i, G i) → ZMod p} {w : ℕ}
    (h : PartitionRankLE p E w) : IsFormOn p Finset.univ E := by
  classical
  obtain ⟨r', -, I, β, γ, hI, hE⟩ := h
  have : E = fun x => ∑ j, β j x * γ j x := funext hE
  rw [this]
  refine isFormOn_sum _ (fun j x => β j x * γ j x) (fun j _ => ?_)
  have := isFormOn_mul (disjoint_compl_right (a := I j)) (hI j).2.2.1 (hI j).2.2.2
  rwa [Finset.union_compl] at this

theorem isFormOn_univ_of_inIdealOf {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} (hP : ProperFactors p J φ) {F : (∀ i, G i) → ZMod p}
    (h : InIdealOf p J φ F) : IsFormOn p Finset.univ F := by
  classical
  obtain ⟨ψ, hψ, hF⟩ := h
  have : F = fun x => ∑ j, φ j x * ψ j x := funext hF
  rw [this]
  refine isFormOn_sum _ (fun j x => φ j x * ψ j x) (fun j _ => ?_)
  have := isFormOn_mul (disjoint_compl_right (a := J j)) (hP j).2.2 (hψ j)
  rwa [Finset.union_compl] at this

theorem inIdealOf_add {m : ℕ} {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p}
    {F F' : (∀ i, G i) → ZMod p} (h : InIdealOf p J φ F) (h' : InIdealOf p J φ F') :
    InIdealOf p J φ (fun x => F x + F' x) := by
  rw [inIdealOf_iff_mem_idl] at *
  have : (fun x => F x + F' x) = F + F' := rfl
  rw [this]
  exact Submodule.add_mem _ h h'

/-- A form vanishing on a box `B` is, on a box `B'` of codimension `≤ codim(B ≤ Y(𝔏))`, an element
of the ideal of `𝔏`. -/
theorem uout_box {m : ℕ} {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) (B : Box p G) (D : (∀ i, G i) → ZMod p)
    (hD : IsFormOn p Finset.univ D) (hvan : ∀ x, InBox B x → D x = 0) :
    ∃ (B' : Box p G) (F2 : (∀ i, G i) → ZMod p), bcodim B' ≤ bcodimIn B (yBox J φ) ∧
      InIdealOf p J φ F2 ∧ ∀ x, InBox B' x → D x = F2 x := by
  classical
  have : ∀ i, FiniteDimensional (ZMod p) (G i) := fun i => Module.Finite.of_finite
  choose n μ hn hμ using fun i => exists_cutmap (yBox J φ i) (B i)
  have hv : ∀ x : ∀ i, G i, (∀ i ∈ (Finset.univ : Finset (Fin d)),
      cutM J φ i (μ i) (x i) = 0) → D x = 0 := by
    intro x hx
    refine hvan x (fun i => ?_)
    obtain ⟨h2, h3⟩ := cutM_zero (hx i (Finset.mem_univ i))
    exact hμ i _ h2 h3
  obtain ⟨g, hg, hfx⟩ := decomp (κ := fun i => Fin m ⊕ Fin (n i))
    (fun i => cutM J φ i (μ i)) Finset.univ (Finset.Subset.refl _) D hD hv
  refine ⟨fun i => LinearMap.ker (μ i), fun x => ∑ j, φ j x *
    ∑ i, (if J j = {i} then g i (Sum.inl j) x else 0), ?_, ?_, ?_⟩
  · have h1 : ∀ i, finrank (ZMod p) (G i ⧸ LinearMap.ker (μ i)) ≤ n i := by
      intro i
      have e1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (μ i))
      have e2 := LinearMap.finrank_range_add_finrank_ker (μ i)
      have e3 : finrank (ZMod p) (LinearMap.range (μ i)) ≤ finrank (ZMod p) (Fin (n i) → ZMod p) :=
        Submodule.finrank_le _
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e3
      omega
    unfold bcodim bcodimIn
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [hn i]; rfl
  · refine ⟨fun j x => ∑ i, (if J j = {i} then g i (Sum.inl j) x else 0), fun j => ?_,
      fun x => rfl⟩
    refine isFormOn_sum _ (fun i x => if J j = {i} then g i (Sum.inl j) x else 0) (fun i _ => ?_)
    by_cases h : J j = {i}
    · simp only [h, ite_true]
      have := hg i (Finset.mem_univ i) (Sum.inl j)
      rw [← Finset.compl_eq_univ_sdiff] at this
      exact this
    · simp only [h, ite_false]
      exact isFormOn_zero _
  · intro x hx
    have hxk : ∀ i, μ i (x i) = 0 := fun i => LinearMap.mem_ker.1 (hx i)
    rw [hfx x]
    simp only [Fintype.sum_sum_type]
    have e2 : ∀ i, ∑ k, cutM J φ i (μ i) (x i) (Sum.inr k) * g i (Sum.inr k) x = 0 := by
      intro i
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [cutM_inr, hxk i]; simp
    simp only [e2, add_zero]
    have key : ∀ j, ∀ i, cutM J φ i (μ i) (x i) (Sum.inl j) * g i (Sum.inl j) x =
        φ j x * (if J j = {i} then g i (Sum.inl j) x else 0) := by
      intro j i
      rw [cutM_inl, unMap_apply hP]
      by_cases h : J j = {i}
      · simp [h]
      · simp [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => key j i

end UOut

/-- **The conclusion of [U, Theorem 7.1]** at every arity. -/
theorem uOutStmt (p d : ℕ) [Fact p.Prime] : UOutStmt p d := by
  classical
  intro L₁ L ω W hω hL G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs S hlive hw
  obtain ⟨𝒩, hcard, hle⟩ := lemmaNStmt p d G m₀ J₀ φ₀ S.m S.J S.φ L₁ ω W hω hL hs S.hs.1 S.hle hw
  let e : Fin 𝒩.card ≃ ↥𝒩 := (Finset.equivFin 𝒩).symm
  let Jn : Fin 𝒩.card → Finset (Fin d) := fun i => S.J (e i).1
  let φn : Fin 𝒩.card → (∀ i, G i) → ZMod p := fun i => S.φ (e i).1
  have hle2 : GenLE p (gens S.J S.φ) (gens (Fin.append J₀ Jn) (Fin.append φ₀ φn)) := by
    refine genLE_trans hle ?_
    rintro g (⟨j, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact gen_mem (S := gens (Fin.append J₀ Jn) (Fin.append φ₀ φn)) (g := (J₀ j, φ₀ j))
        ⟨Fin.castAdd _ j, by simp [Fin.append_left]⟩
    · refine gen_mem (S := gens (Fin.append J₀ Jn) (Fin.append φ₀ φn)) (g := (S.J k, S.φ k))
        ⟨Fin.natAdd m₀ (e.symm ⟨k, hk⟩), ?_⟩
      simp [Fin.append_right, Jn, φn]
  refine ⟨𝒩.card, Jn, φn, fun j => S.hs.1 _, hcard, fun h hh => ?_⟩
  obtain ⟨hBle, hBc⟩ := S.hB h hh
  have hrow := S.row h hh
  simp only [hlive, Finset.sum_empty, add_zero] at hrow
  have hFform := isFormOn_univ_of_inIdealOf S.hs.1 (S.hF h hh)
  have hEform := isFormOn_univ_of_partitionRankLE (S.hE h hh)
  have hTform : IsFormOn p Finset.univ (T h) := hT.2 h
  have hD : IsFormOn p Finset.univ (fun x => T h x - S.F h x - S.E h x) := by
    have := isFormOn_add (isFormOn_add hTform (isFormOn_smul (-1) hFform))
      (isFormOn_smul (-1) hEform)
    convert this using 1
    funext x; simp; ring
  obtain ⟨B', F2, hB'c, hF2, hB'⟩ := uout_box S.hs.1 (S.B h) _ hD (fun x hx => by
    simp only [hrow x hx]; ring)
  refine ⟨B', ?_, fun x => S.F h x + F2 x, S.E h, ?_, S.hE h hh, ?_⟩
  · have h1 : (bcodim B' : ℝ) ≤ (bcodimIn (S.B h) (yBox S.J S.φ) : ℝ) := by exact_mod_cast hB'c
    linarith
  · exact inIdealOf_of_genLE hle2 (inIdealOf_add (S.hF h hh) hF2)
  · intro x hx
    have := hB' x hx
    show T h x = S.F h x + F2 x + S.E h x
    linear_combination this

end RestrictedKAP.PIT.Gen
