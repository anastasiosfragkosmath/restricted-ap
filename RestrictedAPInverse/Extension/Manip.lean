module

public import RestrictedAPInverse.Extension.OrthoUtil

/-!
# [MultilinearExtensions] Theorem 3.1, §3.1: orthogonal points and the expansion of `φ`
`Orth ρ β E c` says that the point `E` is orthogonal to the point `c ∈ B` with `ρ c = 1`: this is the content of the
conditions (i)-(iii) of `orthoStrong` for the single point `c` (for `E = e` as printed; for `E = λν e` after rescaling,
`Orth.smul`), where `J = I_j` is included in (iii).

`Mpt E c I T` is the point with `E_j` on `I`, `c_j + E_j` on `T` and `c_j` elsewhere (`I`, `T` disjoint). Its value under
`ρ` is `[I = ∅] - [I ∪ T = [k]]` (`Mpt_rho`), all its components under `β` vanish (`Mpt_beta`), so it lies in `B⁰` exactly
when `I = ∅ ↔ I ∪ T = [k]` (`Mpt_mem_B0`). The expansion `Exp` of `φ(E_I, (c + E)_T, c_rest)` over the subsets of `T` is
valid whenever `I ≠ ∅` and `I ∪ T ≠ [k]`.

`Fval φ E y = φ(y + E) - ∑_{∅ ≠ I ⊊ [k]} φ(E_I, y_{[k] ∖ I})`, and `phi_step` is the one-step identity of the proof of
Proposition `manipProp` (L370-L418): for points `u, v` orthogonal to `E` that agree outside `d`,
`φ(v ⊖ u) = Fval φ E v - Fval φ E u`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H}

/-- `E` is orthogonal to `c`: `c ∈ B`, `ρ c = 1`, `ρ E = -1`, `ρ(E_I, c_{[k] ∖ I}) = 0` for proper non-empty `I`, and
`β_j(E_J, c_{I_j ∖ J}) = 0` for all non-empty `J ⊆ I_j` (including `J = I_j`). -/
structure Orth (ρ : (∀ i, G i) → ZMod p) {m : ℕ} (β : MixedLinearMap p G m) (E c : ∀ i, G i) : Prop where
  hc : c ∈ β.zeroSet
  hρc : ρ c = 1
  hE : ρ E = -1
  hmix : ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ρ (I.piecewise E c) = 0
  hβ : ∀ (j : Fin m) (J : Finset ι), J.Nonempty → J ⊆ β.supp j → β.comp j (J.piecewise E c) = 0

/-- The point with `E_j` on `I`, `c_j + E_j` on `T` and `c_j` elsewhere. -/
def Mpt (E c : ∀ i, G i) (I T : Finset ι) : ∀ i, G i :=
  fun k => if k ∈ I then E k else if k ∈ T then c k + E k else c k

lemma Mpt_empty_right (E c : ∀ i, G i) (I : Finset ι) : Mpt E c I ∅ = I.piecewise E c := by
  funext k; simp [Mpt, Finset.piecewise]

lemma Mpt_empty_left (E c : ∀ i, G i) (T : Finset ι) :
    Mpt E c ∅ T = fun k => if k ∈ T then c k + E k else c k := by
  funext k; simp [Mpt]

lemma Mpt_insert_T (E c : ∀ i, G i) {I T : Finset ι} {j : ι} (hI : j ∉ I) (hT : j ∉ T) :
    Mpt E c I (insert j T) = Function.update (Mpt E c I T) j (c j + E j) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [Mpt, hI]
  · simp [Mpt, Function.update_of_ne hk, hk]

lemma Mpt_insert_I (E c : ∀ i, G i) {I T : Finset ι} {j : ι} (hI : j ∉ I) (hT : j ∉ T) :
    Mpt E c (insert j I) T = Function.update (Mpt E c I T) j (E j) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [Mpt]
  · simp [Mpt, Function.update_of_ne hk, hk]

lemma Mpt_self (E c : ∀ i, G i) {I T : Finset ι} {j : ι} (hI : j ∉ I) (hT : j ∉ T) :
    Function.update (Mpt E c I T) j (c j) = Mpt E c I T := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [Mpt, hI, hT]
  · simp [Function.update_of_ne hk]

lemma Mpt_univ (E c : ∀ i, G i) : Mpt E c ∅ Finset.univ = fun j => c j + E j := by
  funext k; simp [Mpt]

lemma univ_ne_empty [Nonempty ι] : (Finset.univ : Finset ι) ≠ ∅ :=
  Finset.univ_nonempty.ne_empty

section OrthLemmas

variable [Nonempty ι]

lemma Mpt_rho (hρ : IsFormOn p Finset.univ ρ) {E c : ∀ i, G i} (ho : Orth ρ β E c) :
    ∀ (T I : Finset ι), Disjoint I T →
      ρ (Mpt E c I T) = (if I = ∅ then 1 else 0) - (if I ∪ T = Finset.univ then 1 else 0) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro I _
    rw [Mpt_empty_right, Finset.union_empty]
    by_cases h0 : I = ∅
    · subst h0
      simp [ho.hρc, univ_ne_empty.symm]
    · by_cases hu : I = Finset.univ
      · subst hu
        simp [ho.hE, h0, Finset.piecewise_univ]
      · simp [h0, hu, ho.hmix I (Finset.nonempty_iff_ne_empty.2 h0) hu]
  | insert j T hj ih =>
    intro I hdis
    have hjI : j ∉ I := fun h => Finset.disjoint_left.1 hdis h (Finset.mem_insert_self _ _)
    have hdis1 : Disjoint I T := Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hdis
    have hdis2 : Disjoint (insert j I) T := by
      rw [Finset.disjoint_left]
      intro a ha haT
      rcases Finset.mem_insert.1 ha with rfl | h
      · exact hj haT
      · exact Finset.disjoint_left.1 hdis1 h haT
    have hadd : ρ (Mpt E c I (insert j T)) = ρ (Mpt E c I T) + ρ (Mpt E c (insert j I) T) := by
      rw [Mpt_insert_T E c hjI hj, Mpt_insert_I E c hjI hj, hρ.2 j (Finset.mem_univ j) _ (c j) (E j)]
      have := Mpt_self E c hjI hj
      rw [this]
    rw [hadd, ih I hdis1, ih (insert j I) hdis2]
    have hne : I ∪ T ≠ Finset.univ := fun h => by
      have : j ∈ I ∪ T := h ▸ Finset.mem_univ j
      rcases Finset.mem_union.1 this with h | h
      · exact hjI h
      · exact hj h
    have hset : insert j I ∪ T = I ∪ insert j T := by
      ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have h1 : insert j I ≠ ∅ := Finset.insert_ne_empty _ _
    rw [if_neg h1, hset, if_neg hne]
    ring

lemma Mpt_beta {E c : ∀ i, G i} (ho : Orth ρ β E c) (j : Fin m) :
    ∀ (T I : Finset ι), Disjoint I T → β.comp j (Mpt E c I T) = 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro I _
    rw [Mpt_empty_right]
    have hloc : β.comp j (I.piecewise E c) = β.comp j ((I ∩ β.supp j).piecewise E c) := by
      refine (β.isFormOn j).1 _ _ fun i hi => ?_
      by_cases hiI : i ∈ I
      · rw [Finset.piecewise_eq_of_mem _ _ _ hiI, Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_inter.2 ⟨hiI, hi⟩)]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hiI,
          Finset.piecewise_eq_of_notMem _ _ _ (fun h => hiI (Finset.mem_inter.1 h).1)]
    rw [hloc]
    by_cases hJ : (I ∩ β.supp j).Nonempty
    · exact ho.hβ j _ hJ Finset.inter_subset_right
    · rw [Finset.not_nonempty_iff_eq_empty.1 hJ, Finset.piecewise_empty]
      exact ho.hc j
  | insert i T hi ih =>
    intro I hdis
    have hiI : i ∉ I := fun h => Finset.disjoint_left.1 hdis h (Finset.mem_insert_self _ _)
    have hdis1 : Disjoint I T := Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hdis
    have hdis2 : Disjoint (insert i I) T := by
      rw [Finset.disjoint_left]
      intro a ha haT
      rcases Finset.mem_insert.1 ha with rfl | h
      · exact hi haT
      · exact Finset.disjoint_left.1 hdis1 h haT
    rw [Mpt_insert_T E c hiI hi]
    by_cases hs : i ∈ β.supp j
    · rw [(β.isFormOn j).2 i hs _ (c i) (E i)]
      have h1 := ih I hdis1
      have h2 := ih (insert i I) hdis2
      rw [Mpt_insert_I E c hiI hi] at h2
      rw [Mpt_self E c hiI hi] at *
      rw [h1, h2, add_zero]
    · rw [isFormOn_update_notMem (β.isFormOn j) hs]
      exact ih I hdis1

lemma Mpt_mem_zeroSet {E c : ∀ i, G i} (ho : Orth ρ β E c) {I T : Finset ι} (hd : Disjoint I T) :
    Mpt E c I T ∈ β.zeroSet := fun j => Mpt_beta ho j T I hd

lemma Mpt_mem_B0 (hρ : IsFormOn p Finset.univ ρ) {E c : ∀ i, G i} (ho : Orth ρ β E c) {I T : Finset ι}
    (hd : Disjoint I T) (h : I = ∅ ↔ I ∪ T = Finset.univ) : Mpt E c I T ∈ B0 ρ β := by
  refine ⟨Mpt_mem_zeroSet ho hd, ?_⟩
  rw [Mpt_rho hρ ho T I hd]
  by_cases h0 : I = ∅
  · rw [if_pos h0, if_pos (h.1 h0)]; ring
  · rw [if_neg h0, if_neg (fun h' => h0 (h.2 h'))]; ring

/-- `Orth` is preserved when `E` is rescaled coordinatewise by `σ` with `∏ σ = 1`. -/
lemma Orth.smul (hρ : IsFormOn p Finset.univ ρ) {E c : ∀ i, G i} (ho : Orth ρ β E c) (σ : ι → ZMod p)
    (hσ : ∏ i, σ i = 1) : Orth ρ β (fun i => σ i • E i) c where
  hc := ho.hc
  hρc := ho.hρc
  hE := by rw [isFormOn_map_scale hρ σ E, hσ, one_mul, ho.hE]
  hmix := by
    intro I hI hI'
    have h := isFormOn_map_scale hρ (fun i => if i ∈ I then σ i else 1) (I.piecewise E c)
    have e : (fun i => (if i ∈ I then σ i else 1) • (I.piecewise E c) i) = I.piecewise (fun i => σ i • E i) c := by
      funext i
      by_cases hi : i ∈ I <;> simp [hi, Finset.piecewise]
    rw [e, ho.hmix I hI hI', mul_zero] at h
    exact h
  hβ := by
    intro j J hJ hJs
    have h := isFormOn_map_scale (β.isFormOn j) (fun i => if i ∈ J then σ i else 1) (J.piecewise E c)
    have e : (fun i => (if i ∈ J then σ i else 1) • (J.piecewise E c) i) = J.piecewise (fun i => σ i • E i) c := by
      funext i
      by_cases hi : i ∈ J <;> simp [hi, Finset.piecewise]
    rw [e, ho.hβ j J hJ hJs, mul_zero] at h
    exact h

end OrthLemmas

end RestrictedAPInverse.Extension
