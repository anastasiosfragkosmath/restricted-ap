module

public import RestrictedKAP.PIT.GenHStageCore

/-!
# The unary halving stage at general arity: the shift of one label

[H] = `halving_general.tex`, Proposition 6.3 (Steps 1–4) for one label `h`, one anchor `a` and one
pattern `P` of the new level: the new presentation `T_h = F'^P + E'^P` on the new box.
The list `(J', φ')` is the list after the ledger; it has to dominate the old list and to contain
(in its ideal on `[d] ∖ {i}`) the anchor forms `c^S_k = D^S_a(e_k, ·)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply yBox_spec)
open RestrictedKAP.PIT.RanSteps.Three (cdim exists_shift isFormOn_compSlot isFormOn_fix lin_of_form
  isFormOn_slot)

section Label

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}

theorem bcodimIn_anti {B C B' : Box p G} (h : B ≤ C) : bcodimIn C B' ≤ bcodimIn B B' := by
  unfold bcodimIn
  refine Finset.sum_le_sum fun i _ => ?_
  have : finrank (ZMod p) ↥(B i ⊓ B' i) ≤ finrank (ZMod p) ↥(C i ⊓ B' i) :=
    Submodule.finrank_mono (inf_le_inf_right _ (h i))
  omega

theorem update_mem_box {Q : Box p G} {x : ∀ i, G i} {i : Fin d} {v : G i} (hv : v ∈ Q i)
    (hx : ∀ l, l ≠ i → x l ∈ Q l) : InBox Q (Function.update x i v) := by
  intro l
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self]
    exact hv
  · rw [Function.update_of_ne hl]
    exact hx l hl

theorem update_mem_pat {Q : Box p G} {x : ∀ i, G i} {i : Fin d} {v : G i} {P : Finset (Fin d)}
    (hv : v ∈ Q i) (hx : ∀ l ∈ P, x l ∈ Q l) :
    ∀ l ∈ insert i P, Function.update x i v l ∈ Q l := by
  intro l hl
  by_cases hli : l = i
  · subst hli
    rw [Function.update_self]
    exact hv
  · rw [Function.update_of_ne hli]
    exact hx l ((Finset.mem_insert.1 hl).resolve_left hli)

/-- The free box before the shift: `N_h ∩ N_a ∩ N_{h+a} ∩ X₀'`. -/
def nbox (S : HState T J₀ φ₀ L) (X0' : Box p G) (a h : Λ) : Box p G :=
  fun l => S.N h l ⊓ S.N a l ⊓ S.N (h + a) l ⊓ X0' l

/-- The smallest box of the triangles: `N ∩ K_h ∩ K_a ∩ K_{h+a}`. -/
def xfull (S : HState T J₀ φ₀ L) (X0' : Box p G) (a h : Λ) : Box p G :=
  fun l => nbox S X0' a h l ⊓ S.K h l ⊓ S.K a l ⊓ S.K (h + a) l

/-- The new error `m'_h`. -/
def mnew (S : HState T J₀ φ₀ L) (Cpe : ℝ) (X0' : Box p G) (a h : Λ) : ℕ :=
  S.mm h + (S.mm h + S.mm a + S.mm (h + a)) +
    ⌊Cpe * (((S.mm h + S.mm a + S.mm (h + a) : ℕ) : ℝ) +
      2 ^ d * (bcodimIn (xfull S X0' a h) (yBox S.J S.φ) : ℝ) / L)⌋₊

/-- **[H, Proposition 6.3], one label and one pattern.** -/
theorem shift_label (hT : IsTensorPencil p T) (S : HState T J₀ φ₀ L) (i : Fin d)
    (hi : i.val = S.lev) {Cpe : ℝ} (hCpe : 0 ≤ Cpe) (hL : 0 < L)
    (hpeel : PeelFor p Cpe L S.J S.φ) {h a : Λ} (hh : S.has h) (ha : S.has a)
    (hb : S.has (h + a)) {X0' : Box p G} (hX0' : X0' ≤ S.X0)
    (hX0a : ∀ l, l ≠ i → X0' l ≤ S.K a l) {n₀ : ℕ}
    (e : (Fin n₀ → ZMod p) →ₗ[ZMod p] G i) (ℓ : G i →ₗ[ZMod p] (Fin n₀ → ZMod p))
    (hel : ∀ v ∈ S.N a i, v - e (ℓ v) ∈ S.K a i ⊓ S.N a i)
    {m' : ℕ} {J' : Fin m' → Finset (Fin d)} {φ' : Fin m' → (∀ i, G i) → ZMod p}
    (hle : GenLE p (gens S.J S.φ) (gens J' φ'))
    (hcf : ∀ Sp, Pat S.lev Sp → ∀ k : Fin n₀,
      (fun x : ∀ i, G i =>
        T a (Function.update x i (e (fun j => if k = j then 1 else 0))) -
          S.F a Sp (Function.update x i (e (fun j => if k = j then 1 else 0))) -
          S.E a Sp (Function.update x i (e (fun j => if k = j then 1 else 0)))) ∈
        idl p (gens J' φ') {i}ᶜ)
    (P : Finset (Fin d)) (hPat : Pat (S.lev + 1) P) :
    ∃ F' E' : (∀ i, G i) → ZMod p, InIdealOf p J' φ' F' ∧
      PartitionRankLE p E' (mnew S Cpe X0' a h) ∧
      ∀ x : ∀ i, G i, (∀ l, l ≠ i → x l ∈ nbox S X0' a h l) →
        x i ∈ (S.K h i ⊓ nbox S X0' a h i) ⊔ (S.K (h + a) i ⊓ nbox S X0' a h i) →
        (∀ l ∈ P, x l ∈ S.K h l ⊓ S.K (h + a) l ⊓ X0' l) → T h x = F' x + E' x := by
  classical
  by_cases hiP : i ∈ P
  · -- patterns containing `i`: keep the presentation
    have hPat' : Pat S.lev P := fun l hl => by
      by_cases hli : l = i
      · exact hli ▸ hiP
      · exact hPat l (by have : l.val ≠ i.val := fun e => hli (Fin.ext e); omega)
    refine ⟨S.F h P, S.E h P, inIdealOf_of_genLE hle (S.hF h hh P hPat'),
      (S.hE h hh P hPat').mono (by unfold mnew; omega), fun x hxN hxi hxK => ?_⟩
    refine S.row h hh P hPat' x (fun l => ?_) (fun l hl => (hxK l hl).1.1)
    by_cases hli : l = i
    · rw [hli]
      have hW : (S.K h i ⊓ nbox S X0' a h i) ⊔ (S.K (h + a) i ⊓ nbox S X0' a h i) ≤
          nbox S X0' a h i := sup_le inf_le_right inf_le_right
      exact (hW hxi).1.1.1
    · exact (hxN l hli).1.1.1
  · -- patterns not containing `i`
    set Sp : Finset (Fin d) := insert i P with hSpdef
    have hSp : Pat S.lev Sp := fun l hl => by
      by_cases hli : l = i
      · exact hli ▸ Finset.mem_insert_self i P
      · exact Finset.mem_insert_of_mem
          (hPat l (by have : l.val ≠ i.val := fun e => hli (Fin.ext e); omega))
    have hneP : ∀ l ∈ P, l ≠ i := fun l hl e => hiP (e ▸ hl)
    have hφ : ∀ k, IsFormOn p (S.J k) (S.φ k) := fun k => (S.hs.1 k).2.2
    -- the defects `D_c^S`
    have hDform : ∀ c, S.has c →
        IsFormOn p Finset.univ (fun y => T c y - S.F c Sp y - S.E c Sp y) := fun c hc =>
      isFormOn_sub' (isFormOn_sub' (hT.2 c) (isFormOn_univ_of_inIdealOf_GenHStage hφ (S.hF c hc Sp hSp)))
        (isFormOn_univ_of_pr (S.hE c hc Sp hSp))
    have hD0 : ∀ c, S.has c → ∀ y, InBox (S.N c) y → (∀ l ∈ Sp, y l ∈ S.K c l) →
        T c y - S.F c Sp y - S.E c Sp y = 0 := fun c hc y hy hK => by
      rw [S.row c hc Sp hSp y hy hK]
      ring
    -- the shift map
    obtain ⟨M, hM1, hM2⟩ :=
      exists_shift (S.K h i ⊓ nbox S X0' a h i) (S.K (h + a) i ⊓ nbox S X0' a h i)
    -- the triangle
    have hFΔ : InIdealOf p S.J S.φ (S.F h Sp + S.F a Sp - S.F (h + a) Sp) :=
      (inIdealOf_iff_mem_idl _ _ _).2 (Submodule.sub_mem _ (Submodule.add_mem _
        ((inIdealOf_iff_mem_idl _ _ _).1 (S.hF h hh Sp hSp))
        ((inIdealOf_iff_mem_idl _ _ _).1 (S.hF a ha Sp hSp)))
        ((inIdealOf_iff_mem_idl _ _ _).1 (S.hF (h + a) hb Sp hSp)))
    have hEΔ : PartitionRankLE p
        (fun y => (S.E h Sp y + S.E a Sp y) + -(S.E (h + a) Sp y))
        (S.mm h + S.mm a + S.mm (h + a)) :=
      partitionRankLE_add' (partitionRankLE_add' (S.hE h hh Sp hSp) (S.hE a ha Sp hSp))
        (partitionRankLE_neg (S.hE (h + a) hb Sp hSp))
    let XS : Box p G := fun l => if l ∈ Sp then xfull S X0' a h l else nbox S X0' a h l
    have hXSn : ∀ l, XS l ≤ nbox S X0' a h l := fun l => by
      show (if l ∈ Sp then xfull S X0' a h l else nbox S X0' a h l) ≤ _
      by_cases hl : l ∈ Sp
      · rw [if_pos hl]
        exact inf_le_left.trans (inf_le_left.trans inf_le_left)
      · rw [if_neg hl]
    have hXSf : xfull S X0' a h ≤ XS := fun l => by
      show _ ≤ (if l ∈ Sp then xfull S X0' a h l else nbox S X0' a h l)
      by_cases hl : l ∈ Sp
      · rw [if_pos hl]
      · rw [if_neg hl]
        exact inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hnY : ∀ l, nbox S X0' a h l ≤ yBox S.J S.φ l := fun l =>
      inf_le_right.trans ((hX0' l).trans (S.hX0 l))
    have hXSY : XS ≤ yBox S.J S.φ := fun l => (hXSn l).trans (hnY l)
    have hvan : ∀ y, InBox XS y → (S.F h Sp + S.F a Sp - S.F (h + a) Sp) y +
        ((S.E h Sp y + S.E a Sp y) + -(S.E (h + a) Sp y)) = 0 := by
      intro y hy
      have hyn : ∀ l, y l ∈ nbox S X0' a h l := fun l => hXSn l (hy l)
      have hyf : ∀ l ∈ Sp, y l ∈ xfull S X0' a h l := fun l hl => by
        have := hy l
        have e : XS l = xfull S X0' a h l := if_pos hl
        rw [e] at this
        exact this
      have h1 := hD0 h hh y (fun l => (hyn l).1.1.1) (fun l hl => (hyf l hl).1.1.2)
      have h2 := hD0 a ha y (fun l => (hyn l).1.1.2) (fun l hl => (hyf l hl).1.2)
      have h3 := hD0 (h + a) hb y (fun l => (hyn l).1.2) (fun l hl => (hyf l hl).2)
      have hadd := hT.1 h a y
      show S.F h Sp y + S.F a Sp y - S.F (h + a) Sp y +
        ((S.E h Sp y + S.E a Sp y) + -(S.E (h + a) Sp y)) = 0
      linear_combination -h1 - h2 + h3 - hadd
    have hMy : ∀ v, M v ∈ yBox S.J S.φ i := fun v => hnY i (hM1 v).2
    obtain ⟨Φ, E₁, n, hΦ, hE₁, hn, hid⟩ :=
      shift_core S.hs.1 hpeel hXSY hFΔ hEΔ hvan i M hMy
    -- the anchor forms
    let cf : Fin n₀ → (∀ i, G i) → ZMod p := fun k x =>
      T a (Function.update x i (e (fun j => if k = j then 1 else 0))) -
        S.F a Sp (Function.update x i (e (fun j => if k = j then 1 else 0))) -
        S.E a Sp (Function.update x i (e (fun j => if k = j then 1 else 0)))
    let Θ : (∀ i, G i) → ZMod p := fun x => ∑ k, cf k x * ℓ (M (x i)) k
    have hΘ : Θ ∈ idl p (gens J' φ') Finset.univ := by
      have e1 : Θ = ∑ k, fun x => cf k x * ℓ (M (x i)) k := by
        funext x
        simp only [Θ, Finset.sum_apply]
      rw [e1]
      refine Submodule.sum_mem _ fun k _ => ?_
      refine mul_mem_idl (Finset.subset_univ _) (hcf Sp hSp k) ?_
      have e2 : (Finset.univ \ {i}ᶜ : Finset (Fin d)) = {i} := by
        ext l
        simp
      rw [e2]
      exact isFormOn_slot i
        ((LinearMap.proj k : (Fin n₀ → ZMod p) →ₗ[ZMod p] ZMod p) ∘ₗ ℓ ∘ₗ M)
    have hF' : InIdealOf p J' φ' (S.F h Sp - Φ - Θ) :=
      (inIdealOf_iff_mem_idl _ _ _).2 (Submodule.sub_mem _ (Submodule.sub_mem _
        ((inIdealOf_iff_mem_idl _ _ _).1 (inIdealOf_of_genLE hle (S.hF h hh Sp hSp)))
        ((inIdealOf_iff_mem_idl _ _ _).1 (inIdealOf_of_genLE hle hΦ))) hΘ)
    have hE' : PartitionRankLE p
        (fun x => (S.E h Sp x +
          -((S.E h Sp (Function.update x i (M (x i))) + S.E a Sp (Function.update x i (M (x i)))) +
            -(S.E (h + a) Sp (Function.update x i (M (x i)))))) + -(E₁ x))
        (S.mm h + (S.mm h + S.mm a + S.mm (h + a)) + n) :=
      partitionRankLE_add' (partitionRankLE_add' (S.hE h hh Sp hSp)
        (partitionRankLE_neg (partitionRankLE_compSlot hEΔ i M))) (partitionRankLE_neg hE₁)
    have hnle : n ≤ ⌊Cpe * (((S.mm h + S.mm a + S.mm (h + a) : ℕ) : ℝ) +
        2 ^ d * (bcodimIn (xfull S X0' a h) (yBox S.J S.φ) : ℝ) / L)⌋₊ := by
      refine Nat.le_floor (hn.trans ?_)
      have h1 : (bcodimIn XS (yBox S.J S.φ) : ℝ) ≤ bcodimIn (xfull S X0' a h) (yBox S.J S.φ) := by
        exact_mod_cast bcodimIn_anti hXSf
      gcongr
    refine ⟨S.F h Sp - Φ - Θ, _, hF', hE'.mono (by unfold mnew; omega), fun x hxN hxi hxK => ?_⟩
    -- the row
    have hz := hM1 (x i)
    have hdz := hM2 (x i) hxi
    have h1 := hD0 h hh (Function.update x i (x i - M (x i)))
      (update_mem_box (Q := S.N h) hdz.2.1.1.1 (fun l hl => (hxN l hl).1.1.1))
      (update_mem_pat (Q := S.K h) hdz.1 (fun l hl => (hxK l hl).1.1))
    have h2 := hD0 (h + a) hb (Function.update x i (M (x i)))
      (update_mem_box (Q := S.N (h + a)) hz.2.1.2 (fun l hl => (hxN l hl).1.2))
      (update_mem_pat (Q := S.K (h + a)) hz.1 (fun l hl => (hxK l hl).1.2))
    have h3 := form_split (hDform h hh) i x (M (x i))
    have hadd := hT.1 h a (Function.update x i (M (x i)))
    have hzNa : M (x i) ∈ S.N a i := hz.2.1.1.2
    have h5 := anchor_expand (hDform a ha) i e ℓ (Function.update x i (M (x i)))
    simp only [Function.update_self, Function.update_idem] at h5
    have h5a := hD0 a ha (Function.update x i (M (x i) - e (ℓ (M (x i)))))
      (update_mem_box (Q := S.N a) (hel _ hzNa).2 (fun l hl => (hxN l hl).1.1.2))
      (update_mem_pat (Q := S.K a) (hel _ hzNa).1
        (fun l hl => hX0a l (hneP l hl) (hxK l hl).2))
    rw [h5a, zero_add] at h5
    have h6 := hid x (fun l hl => by
      show x l ∈ (if l ∈ Sp then xfull S X0' a h l else nbox S X0' a h l)
      by_cases hlS : l ∈ Sp
      · rw [if_pos hlS]
        have hlP : l ∈ P := (Finset.mem_insert.1 hlS).resolve_left hl
        exact ⟨⟨⟨hxN l hl, (hxK l hlP).1.1⟩, hX0a l hl (hxK l hlP).2⟩, (hxK l hlP).1.2⟩
      · rw [if_neg hlS]
        exact hxN l hl)
    have hΘ' : Θ x = ∑ k, ℓ (M (x i)) k *
        (T a (Function.update x i (e (fun j => if k = j then 1 else 0))) -
          S.F a Sp (Function.update x i (e (fun j => if k = j then 1 else 0))) -
          S.E a Sp (Function.update x i (e (fun j => if k = j then 1 else 0)))) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h6' : S.F h Sp (Function.update x i (M (x i))) +
        S.F a Sp (Function.update x i (M (x i))) -
        S.F (h + a) Sp (Function.update x i (M (x i))) = Φ x + E₁ x := h6
    show T h x = (S.F h Sp x - Φ x - Θ x) + ((S.E h Sp x +
          -((S.E h Sp (Function.update x i (M (x i))) + S.E a Sp (Function.update x i (M (x i)))) +
            -(S.E (h + a) Sp (Function.update x i (M (x i)))))) + -(E₁ x))
    linear_combination h3 + h1 - hadd + h2 - h5 - h6' + hΘ'

end Label

end RestrictedKAP.PIT.Gen
