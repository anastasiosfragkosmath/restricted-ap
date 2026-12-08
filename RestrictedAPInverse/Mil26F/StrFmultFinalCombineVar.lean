module

public import RestrictedAPInverse.Mil26F.ZeroSetsMain
public import RestrictedAPInverse.Mil26F.DisplaysPET
public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] §8: the zero sets of the combined equalities

Part of combining the equalities in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2019-L2021): "Observe that if `γ₁, γ₂`
are two MM-`t`-maps with dense zero sets, then Lemmas `mmrmapszerosetslemma` and `poscorvars` imply that `|Z(γ₁ + γ₂)|` is
dense. This observation allows us to combine equalities (eqn2), (eqn3) and (eqn4)".

* `VarIn p S ρ`: the set `S ⊆ G_{[k]}` contains a homogeneous variety of codimension at most `ρ`; closed under intersections
  (`VarIn.inter`, `VarIn.iInter`), and `VarIn.card_le` is the size bound `exp(-|ι| ρ log p) |G|` from `Mil26E.lowcodsize`.
* `zero_combine`: for a tuple `(a, y_{[16]}, z_{[16]×[n₃]}, q_{[16]×[n₃]×[4]})` satisfying the three equalities on the stated
  zero sets, the identity `Ψ'(a, w) = ∑_j (-1)^j ∑_i (-1)^i (φ⁽⁰⁾_{q_{ji0}} + φ⁽⁰⁾_{q_{ji1}} - φ⁽⁰⁾_{q_{ji2}} - φ⁽⁰⁾_{q_{ji3}})(w)`
  holds on a homogeneous variety of codimension `≤ 17 r₄ + r₄' + 16 s + 16 ρ₃ + 16 n₃ ρ₂`, the `ρ`'s being the codimension
  bounds of `mmrmapszerosetslemma` applied to each of the 16 maps of level 3 (MM-`s`-maps on the domains of `φ⁽³⁾_{y_j}`) and
  to each of the `16 n₃` maps of level 2 (global multilinear maps, domain `MixedLinearMap.empty`). The variety of (eqn4) is
  `tailSlice β a ∩ tailSlice γ a ∩ ⋂_j (tailSlice β (y_j) ∩ dom φ⁽³⁾_{y_j})`, `γ` the variety on which the global multiaffine
  `Ψ'` agrees with `Ψ` (`CombineGlobal.global_multiaffine`).

Deviation (the printed `poscorvars` is not used): the observation is applied to all `16 + 16 n₃` maps at once through
`mmrmapszerosetslemma` and the intersection of the resulting varieties (`Mil26F.obs_zero_set_sum` is the two-map case).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

namespace CombineVar

section Calculus

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- `S` contains a homogeneous multilinear variety of codimension at most `ρ`. -/
def VarIn (p : ℕ) (S : Set (∀ i, G i)) (ρ : ℝ) : Prop :=
  ∃ (R : ℕ) (γ : MixedLinearMap p G R), γ.IsHomogeneous ∧ (R : ℝ) ≤ ρ ∧ γ.zeroSet ⊆ S

variable {p : ℕ} {S S' : Set (∀ i, G i)} {ρ ρ' : ℝ}

lemma VarIn.mono (h : VarIn p S ρ) (hS : S ⊆ S') (hρ : ρ ≤ ρ') : VarIn p S' ρ' := by
  obtain ⟨R, γ, h1, h2, h3⟩ := h
  exact ⟨R, γ, h1, h2.trans hρ, h3.trans hS⟩

lemma VarIn.univ (hρ : 0 ≤ ρ) : VarIn p (Set.univ : Set (∀ i, G i)) ρ :=
  ⟨0, MixedLinearMap.empty, fun j => Fin.elim0 j, by simpa using hρ, Set.subset_univ _⟩

lemma VarIn.of_homog {R : ℕ} {β : MixedLinearMap p G R} (h : β.IsHomogeneous) : VarIn p β.zeroSet (R : ℝ) :=
  ⟨R, β, h, le_rfl, subset_rfl⟩

lemma homog_append' {R R' : ℕ} {β : MixedLinearMap p G R} {γ : MixedLinearMap p G R'} (hβ : β.IsHomogeneous)
    (hγ : γ.IsHomogeneous) : (β.append γ).IsHomogeneous := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

lemma VarIn.inter {T : Set (∀ i, G i)} {σ : ℝ} (h : VarIn p S ρ) (h' : VarIn p T σ) : VarIn p (S ∩ T) (ρ + σ) := by
  obtain ⟨R, γ, h1, h2, h3⟩ := h
  obtain ⟨R', γ', h1', h2', h3'⟩ := h'
  refine ⟨R + R', γ.append γ', homog_append' h1 h1', ?_, ?_⟩
  · push_cast
    linarith
  · rw [MixedLinearMap.zeroSet_append]
    exact Set.inter_subset_inter h3 h3'

lemma VarIn.iInter {κ : Type*} [Fintype κ] (T : κ → Set (∀ i, G i)) (σ : κ → ℝ) (h : ∀ m, VarIn p (T m) (σ m)) :
    VarIn p (⋂ m, T m) (∑ m, σ m) := by
  classical
  have key : ∀ s : Finset κ, VarIn p (⋂ m ∈ s, T m) (∑ m ∈ s, σ m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using VarIn.univ (p := p) (G := G) le_rfl
    | insert m s hm ih =>
      rw [Finset.sum_insert hm]
      have := (h m).inter ih
      refine this.mono ?_ le_rfl
      intro x hx
      simp only [Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp]
      simp only [Set.mem_inter_iff, Set.mem_iInter] at hx
      exact hx
  have := key Finset.univ
  refine this.mono ?_ le_rfl
  intro x hx
  simp only [Set.mem_iInter] at hx ⊢
  intro m
  exact hx m (Finset.mem_univ m)

end Calculus

section Size

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- A set containing a homogeneous variety of codimension `≤ ρ` has at least `exp(-|ι| ρ log p) |G|` points
(`Mil26.lowcodsize`). -/
lemma VarIn.card_le {S : Set (∀ i, G i)} {ρ : ℝ} (h : VarIn p S ρ) :
    Real.exp (-((Fintype.card ι : ℝ) * ρ * Real.log p)) * (Fintype.card (∀ i, G i) : ℝ) ≤
      ((Finset.univ.filter fun x => x ∈ S).card : ℝ) := by
  obtain ⟨R, γ, h1, h2, h3⟩ := h
  have hlow := Mil26E.lowcodsize γ h1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (le_trans hlow ?_)
  · have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hpow : ((p : ℝ) ^ (Fintype.card ι * R)) = Real.exp ((Fintype.card ι * R : ℕ) * Real.log p) := by
      rw [Real.exp_natCast_mul, Real.exp_log hpos]
    rw [hpow, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    push_cast
    have : (Fintype.card ι : ℝ) * R ≤ (Fintype.card ι : ℝ) * ρ :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right this hlogp]
  · exact_mod_cast Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h3 hx)

end Size

section Closure

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]
  {T : Set (∀ i, G i)}

lemma ml_add_on {f g : (∀ i, G i) → H} (hf : IsMultilinearOn T f) (hg : IsMultilinearOn T g) :
    IsMultilinearOn T (fun w => f w + g w) := by
  intro i x a b ha hb hab
  have h1 := hf i x a b ha hb hab
  have h2 := hg i x a b ha hb hab
  simp only
  rw [add_add_add_comm, h1, h2]

lemma ml_sub_on {f g : (∀ i, G i) → H} (hf : IsMultilinearOn T f) (hg : IsMultilinearOn T g) :
    IsMultilinearOn T (fun w => f w - g w) := by
  intro i x a b ha hb hab
  have h1 := hf i x a b ha hb hab
  have h2 := hg i x a b ha hb hab
  simp only
  rw [sub_add_sub_comm, h1, h2]

lemma ml_sum_zsmul {J : Type*} [Fintype J] (c : J → ℤ) {f : J → (∀ i, G i) → H}
    (hf : ∀ j, IsMultilinearOn T (f j)) : IsMultilinearOn T (fun w => ∑ j, c j • f j w) := by
  intro i x a b ha hb hab
  simp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, hf j i x a b ha hb hab]

end Closure

section Main

open Classical in
/-- **The zero sets of the combined equalities** ([Mil26] L2019-L2021). The identity of the conclusion holds on a homogeneous
variety. See the module docstring. -/
theorem zero_combine (k : ℕ) (hk : 1 ≤ k) (n₃ : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] (r₄ r₄' s : ℕ)
        (β : MixedLinearMap p G r₄) (γ : MixedLinearMap p G r₄') (Ψ Ψ' : (∀ i, G i) → H)
        (φ0 φ1 : G 0 → (∀ i : Fin k, G i.succ) → H) (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s)
        (c : ℝ), 0 < c → ∀ (a : G 0) (y : Fin 16 → G 0) (z : Fin 16 → Fin n₃ → G 0)
        (q : Fin 16 → Fin n₃ → Fin 4 → G 0),
        (Fin.cons a 0 : ∀ i, G i) ∈ γ.subZeroSet ({0} : Finset (Fin (k + 1))) →
        (∀ x ∈ γ.zeroSet, Ψ' x = Ψ x) → (∀ j, (φ3 (y j)).dom.IsHomogeneous) →
        (∀ j i, IsMultilinearOn Set.univ (φ1 (z j i))) → (∀ j i u, IsMultilinearOn Set.univ (φ0 (q j i u))) →
        (∀ w : ∀ i : Fin k, G i.succ, w ∈ (tailSlice β a).zeroSet →
          (∀ j, w ∈ (tailSlice β (y j)).zeroSet ∧ w ∈ (φ3 (y j)).dom.zeroSet) →
            Ψ (Fin.cons a w) = altMap (fun z w => (φ3 z).toFun w) y w) →
        (∀ j, c * (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) ≤
          ((Finset.univ.filter fun w : (∀ i : Fin k, G i.succ) => w ∈ (φ3 (y j)).dom.zeroSet ∧
            (φ3 (y j)).toFun w - altMap φ1 (z j) w = 0).card : ℝ)) →
        (∀ j i, c * (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) ≤
          ((Finset.univ.filter fun w : (∀ i : Fin k, G i.succ) =>
            φ1 (z j i) w - φ0 (q j i 0) w - φ0 (q j i 1) w + φ0 (q j i 2) w + φ0 (q j i 3) w = 0).card : ℝ)) →
        ∃ (R : ℕ) (γ' : MixedLinearMap p (fun i : Fin k => G i.succ) R), γ'.IsHomogeneous ∧
          (R : ℝ) ≤ (17 * (r₄ : ℝ) + r₄' + 16 * s) + 16 * (C * Real.log p * ((s : ℝ) + Real.log (2 / c)) ^ D) +
            16 * n₃ * (C * Real.log p * Real.log (2 / c) ^ D) ∧
          ∀ w ∈ γ'.zeroSet, Ψ' (Fin.cons a w) = ∑ j : Fin 16, ((-1 : ℤ) ^ (j : ℕ)) •
            ∑ i : Fin n₃, ((-1 : ℤ) ^ (i : ℕ)) •
              (φ0 (q j i 0) w + φ0 (q j i 1) w - φ0 (q j i 2) w - φ0 (q j i 3) w) := by
  classical
  obtain ⟨C, D, hC, hD, hmmr⟩ := mmrmapszerosetslemma k
  refine ⟨C, D, hC, hD, ?_⟩
  intro p _ G _ _ _ H _ _ r₄ r₄' s β γ Ψ Ψ' φ0 φ1 φ3 c hc a y z q hzγ hΨ' hdom hm1 hm0 E4 E3 E2
  set Nk : ℕ := Fintype.card (∀ i : Fin k, G i.succ) with hNk
  have hNk0 : (0 : ℝ) ≤ Nk := Nat.cast_nonneg _
  -- the generic use of `mmrmapszerosetslemma`
  have key : ∀ (r : ℕ) (φ : MMMap p (fun i : Fin k => G i.succ) H r), φ.dom.IsHomogeneous →
      c * (Nk : ℝ) ≤ ((Finset.univ.filter fun w : (∀ i : Fin k, G i.succ) =>
        w ∈ φ.dom.zeroSet ∧ φ.toFun w = 0).card : ℝ) →
      VarIn p {w | w ∈ φ.dom.zeroSet ∧ φ.toFun w = 0} (C * Real.log p * ((r : ℝ) + Real.log (2 / c)) ^ D) := by
    intro r φ hφ hcnt
    have hsub : ((Finset.univ.filter fun w : (∀ i : Fin k, G i.succ) => w ∈ φ.dom.zeroSet).card : ℝ) ≤ Nk := by
      exact_mod_cast Finset.card_le_univ _
    have hcond : c * ((Finset.univ.filter fun w : (∀ i : Fin k, G i.succ) => w ∈ φ.dom.zeroSet).card : ℝ) ≤
        ((Finset.univ.filter fun w : (∀ i : Fin k, G i.succ) => w ∈ φ.dom.zeroSet ∧ φ.toFun w = 0).card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hsub hc.le) hcnt
    obtain ⟨R, γ', h1, h2, h3⟩ := hmmr p (fun i : Fin k => G i.succ) H r φ hφ c hc hcond
    exact ⟨R, γ', h1, h2, h3⟩
  -- level 4
  have hz4 : ∀ j : Fin 16, VarIn p ((tailSlice β (y j)).zeroSet ∩ (φ3 (y j)).dom.zeroSet) ((r₄ : ℝ) + s) := fun j =>
    (VarIn.of_homog (tailSlice_isHomogeneous hk β (y j))).inter (VarIn.of_homog (hdom j))
  have hV4 : VarIn p ((tailSlice β a).zeroSet ∩ (tailSlice γ a).zeroSet ∩
      ⋂ j : Fin 16, ((tailSlice β (y j)).zeroSet ∩ (φ3 (y j)).dom.zeroSet))
      ((r₄ : ℝ) + r₄' + 16 * ((r₄ : ℝ) + s)) := by
    have := ((VarIn.of_homog (tailSlice_isHomogeneous hk β a)).inter
      (VarIn.of_homog (tailSlice_isHomogeneous hk γ a))).inter (VarIn.iInter _ _ hz4)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
    exact this.mono subset_rfl (le_of_eq (by ring))
  -- level 3
  let F3 : Fin 16 → (∀ i : Fin k, G i.succ) → H := fun j w => (φ3 (y j)).toFun w - altMap φ1 (z j) w
  have hF3 : ∀ j, IsMultilinearOn (φ3 (y j)).dom.zeroSet (F3 j) := by
    intro j
    refine ml_sub_on (φ3 (y j)).isMultilinearOn ?_
    exact (ml_sum_zsmul (fun i : Fin n₃ => (-1 : ℤ) ^ (i : ℕ)) (fun i => hm1 j i)).mono (Set.subset_univ _)
  let M3 : Fin 16 → MMMap p (fun i : Fin k => G i.succ) H s := fun j => ⟨(φ3 (y j)).dom, F3 j, hF3 j⟩
  have hV3 : ∀ j, VarIn p {w | w ∈ (M3 j).dom.zeroSet ∧ (M3 j).toFun w = 0}
      (C * Real.log p * ((s : ℝ) + Real.log (2 / c)) ^ D) :=
    fun j => key s (M3 j) (hdom j) (E3 j)
  -- level 2
  let F2 : Fin 16 → Fin n₃ → (∀ i : Fin k, G i.succ) → H := fun j i w =>
    φ1 (z j i) w - φ0 (q j i 0) w - φ0 (q j i 1) w + φ0 (q j i 2) w + φ0 (q j i 3) w
  have hF2 : ∀ j i, IsMultilinearOn (MixedLinearMap.empty : MixedLinearMap p (fun i : Fin k => G i.succ) 0).zeroSet
      (F2 j i) := by
    intro j i
    rw [MixedLinearMap.zeroSet_empty]
    exact ml_add_on (ml_add_on (ml_sub_on (ml_sub_on (hm1 j i) (hm0 j i 0)) (hm0 j i 1)) (hm0 j i 2)) (hm0 j i 3)
  let M2 : Fin 16 → Fin n₃ → MMMap p (fun i : Fin k => G i.succ) H 0 := fun j i => ⟨MixedLinearMap.empty, F2 j i, hF2 j i⟩
  have hV2 : ∀ (m : Fin 16 × Fin n₃), VarIn p {w | w ∈ (M2 m.1 m.2).dom.zeroSet ∧ (M2 m.1 m.2).toFun w = 0}
      (C * Real.log p * (((0 : ℕ) : ℝ) + Real.log (2 / c)) ^ D) := by
    intro m
    refine key 0 (M2 m.1 m.2) (fun j => Fin.elim0 j) ?_
    refine le_trans (E2 m.1 m.2) (le_of_eq ?_)
    rw [Nat.cast_inj]
    congr 1
    ext w
    simp [M2, F2]
  -- combination
  have hV3' := VarIn.iInter _ _ hV3
  have hV2' := VarIn.iInter _ _ hV2
  have htot := (hV4.inter hV3').inter hV2'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_zero, zero_add] at htot
  obtain ⟨R, γ', h1, h2, h3⟩ := htot
  refine ⟨R, γ', h1, h2.trans (le_of_eq (by ring)), ?_⟩
  intro w hw
  have hw := h3 hw
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hw
  obtain ⟨⟨⟨⟨hA, hG⟩, hBD⟩, hZ3⟩, hZ2⟩ := hw
  have hγw : (Fin.cons a w : ∀ i, G i) ∈ γ.zeroSet := (mem_tailSlice_zeroSet_iff γ a hzγ w).1 hG
  rw [hΨ' _ hγw, E4 w hA hBD]
  unfold altMap
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  have e3 : (φ3 (y j)).toFun w = altMap φ1 (z j) w := sub_eq_zero.1 (hZ3 j).2
  show (φ3 (y j)).toFun w = _
  rw [e3]
  unfold altMap
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have e2 : F2 j i w = 0 := (hZ2 (j, i)).2
  simp only [F2] at e2
  rw [← sub_eq_zero, ← e2]
  abel

end Main

end CombineVar

end RestrictedAPInverse.Mil26F
