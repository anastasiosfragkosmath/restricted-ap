module

public import RestrictedAPInverse.Extension.Manip2

/-!
# [MultilinearExtensions] Theorem 3.1, §3.1: the one-step identity of `manipProp`
`phi_step`: for points `u, v` orthogonal to `E` that agree outside `d`, `φ(v ⊖ u) = Fval φ E v - Fval φ E u`.
See `Manip2.lean` for `Fval`, `Mpt` and the expansion `phi_Mpt_expand`.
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

/-- The points `P_T` of the expansion: `v_j + E_j` on `T`, `v_j` elsewhere, and `δ` in the coordinate `d`. -/
def Pt (E v : ∀ i, G i) (d : ι) (δ : G d) (T : Finset ι) : ∀ i, G i :=
  Function.update (Mpt E v ∅ T) d δ

section Step

variable [Nonempty ι]

lemma Pt_apply_ne {E v : ∀ i, G i} {d : ι} {δ : G d} {T : Finset ι} {j : ι} (hjd : j ≠ d) (hjT : j ∉ T) :
    Pt E v d δ T j = v j := by
  simp [Pt, Mpt, Function.update_of_ne hjd, hjT]

lemma Pt_insert {E v : ∀ i, G i} {d : ι} {δ : G d} {T : Finset ι} {j : ι} (hjd : j ≠ d) (hjT : j ∉ T) :
    Function.update (Pt E v d δ T) j (v j + E j) = Pt E v d δ (insert j T) := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [Pt, Mpt, hjd]
  · by_cases hkd : k = d
    · subst hkd; simp [Pt, hkj]
    · simp [Pt, Mpt, hkj, hkd]

lemma Pt_self {E v : ∀ i, G i} {d : ι} {δ : G d} {T : Finset ι} {j : ι} (hjd : j ≠ d) (hjT : j ∉ T) :
    Function.update (Pt E v d δ T) j (v j) = Pt E v d δ T := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [Pt_apply_ne hjd hjT]
  · simp [hkj]

lemma Pt_single {E v : ∀ i, G i} {d : ι} {δ : G d} {T : Finset ι} {j : ι} (hjd : j ≠ d) (hjT : j ∉ T) :
    Function.update (Pt E v d δ T) j (E j) = Function.update (Mpt E v {j} T) d δ := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [Pt, Mpt, hjd]
  · by_cases hkd : k = d
    · subst hkd; simp [Pt, hkj]
    · simp [Pt, Mpt, hkj, hkd]

lemma Pt_empty (v : ∀ i, G i) (E : ∀ i, G i) (d : ι) (δ : G d) :
    Pt E v d δ ∅ = Function.update v d δ := by
  have : Mpt E v ∅ ∅ = v := by funext k; simp [Mpt]
  simp [Pt, this]

/-- **`MLExt.manipProp`, one step** ([MultilinearExtensions] Proposition `manipProp`, L370-L408, one value of `i`):
for points `u, v` orthogonal to `E` (`Orth`) that agree outside the coordinate `d`,
`φ(v ⊖ u) = Fval φ E v - Fval φ E u`. -/
theorem phi_step (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {E u v : ∀ i, G i} {d : ι}
    (hu : Orth ρ β E u) (hv : Orth ρ β E v) (huv : ∀ j, j ≠ d → v j = u j) :
    φ (Function.update v d (v d - u d)) = Fval φ E v - Fval φ E u := by
  set δ : G d := v d - u d with hδ
  let Δ : Finset ι → H := fun I =>
    if I.Nonempty ∧ I ≠ Finset.univ then φ (I.piecewise E v) - φ (I.piecewise E u) else 0
  -- the points `P_T` lie in `B⁰`
  have hPT : ∀ T : Finset ι, d ∉ T → Pt E v d δ T ∈ B0 ρ β := by
    intro T hdT
    have h := B0_of_diff hρ (x := Mpt E v ∅ T) (y := Mpt E u ∅ T) (d := d)
      (Mpt_mem_zeroSet hv (Finset.disjoint_empty_left _)) (Mpt_mem_zeroSet hu (Finset.disjoint_empty_left _))
      (fun k hk => by by_cases hkT : k ∈ T <;> simp [Mpt, hkT, huv k hk])
      (by rw [Mpt_rho hρ hv T ∅ (Finset.disjoint_empty_left _), Mpt_rho hρ hu T ∅ (Finset.disjoint_empty_left _)])
    have hx : Mpt E v ∅ T d = v d := by simp [Mpt, hdT]
    have hy : Mpt E u ∅ T d = u d := by simp [Mpt, hdT]
    rw [hx, hy] at h
    exact h
  -- the expansion, coordinate by coordinate
  have claim : ∀ T : Finset ι, d ∉ T →
      φ (Pt E v d δ ∅) = φ (Pt E v d δ T) - ∑ I ∈ T.powerset, Δ I := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : Δ ∅ = 0 := by simp [Δ]
      simp [this]
    | insert j T hj ih =>
      intro hd
      have hdT : d ∉ T := fun h => hd (Finset.mem_insert_of_mem h)
      have hjd : j ≠ d := fun h => hd (h ▸ Finset.mem_insert_self _ _)
      have hdj : d ∉ ({j} : Finset ι) := by simpa [eq_comm] using hjd
      have hdis : Disjoint ({j} : Finset ι) T := by simpa using hj
      have hne : ({j} : Finset ι) ∪ T ≠ Finset.univ := fun h => by
        have : d ∈ ({j} : Finset ι) ∪ T := h ▸ Finset.mem_univ d
        rcases Finset.mem_union.1 this with h' | h'
        · exact hdj h'
        · exact hdT h'
      -- the points `R^c = (E_j, (c + E)_T, c_rest)`
      have hRv : Mpt E v {j} T ∈ B0 ρ β :=
        Mpt_mem_B0 hρ hv hdis (iff_of_false (Finset.singleton_ne_empty j) hne)
      have hRu : Mpt E u {j} T ∈ B0 ρ β :=
        Mpt_mem_B0 hρ hu hdis (iff_of_false (Finset.singleton_ne_empty j) hne)
      have hvd : Mpt E v {j} T d = v d := by simp [Mpt, hdj, hdT]
      have hud : Mpt E u {j} T d = u d := by simp [Mpt, hdj, hdT]
      have hQ : Function.update (Mpt E v {j} T) d δ ∈ B0 ρ β := by
        have h := B0_update_sub hρ hRv hRu (i := d) (fun k hk => by
          by_cases hkT : k ∈ T <;> by_cases hkj : k = j <;> simp [Mpt, hkT, hkj, huv k hk])
        rw [hvd, hud] at h
        exact h
      -- additivity in the coordinate `d`: `φ(R^u) + φ(Q) = φ(R^v)`
      have e4 : Function.update (Mpt E v {j} T) d (u d) = Mpt E u {j} T := by
        funext k
        by_cases hkd : k = d
        · subst hkd; simp [hud]
        · by_cases hkj : k = j
          · subst hkj; simp [Mpt, hkd]
          · by_cases hkT : k ∈ T <;> simp [Mpt, hkd, hkT, hkj, huv k hkd]
      have e6 : Function.update (Mpt E v {j} T) d (u d + δ) = Mpt E v {j} T := by
        have : u d + δ = Mpt E v {j} T d := by rw [hvd, hδ]; abel
        rw [this]; exact Function.update_eq_self _ _
      have h2 := hφ d (Mpt E v {j} T) (u d) δ (by rw [e4]; exact hRu) hQ (by rw [e6]; exact hRv)
      rw [e4, e6] at h2
      -- additivity in the coordinate `j`: `φ(P_T) + φ(Q) = φ(P_{T ∪ j})`
      have h1 := hφ j (Pt E v d δ T) (v j) (E j) (by rw [Pt_self hjd hj]; exact hPT T hdT)
        (by rw [Pt_single hjd hj]; exact hQ) (by rw [Pt_insert hjd hj]; exact hPT _ hd)
      rw [Pt_self hjd hj, Pt_single hjd hj, Pt_insert hjd hj] at h1
      -- expansion of `R^c`
      have hexp : ∀ c : ∀ i, G i, Orth ρ β E c → φ (Mpt E c {j} T) =
          ∑ S ∈ T.powerset, φ ((insert j S).piecewise E c) := by
        intro c hc
        rw [phi_Mpt_expand hρ hφ hc T {j} hdis (Finset.singleton_ne_empty j) hne]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Mpt_empty_right, ← Finset.insert_eq]
      have hΔ : ∑ S ∈ T.powerset, Δ (insert j S) =
          ∑ S ∈ T.powerset, φ ((insert j S).piecewise E v) - ∑ S ∈ T.powerset, φ ((insert j S).piecewise E u) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hST : S ⊆ T := Finset.mem_powerset.1 hS
        have hne' : insert j S ≠ Finset.univ := fun h => by
          have : d ∈ insert j S := h ▸ Finset.mem_univ d
          rcases Finset.mem_insert.1 this with h' | h'
          · exact hjd h'.symm
          · exact hdT (hST h')
        simp [Δ, hne']
      have hstep : φ (Pt E v d δ T) = φ (Pt E v d δ (insert j T)) - ∑ S ∈ T.powerset, Δ (insert j S) := by
        rw [hΔ, ← hexp v hv, ← hexp u hu]
        have h3 : φ (Pt E v d δ T) + φ (Function.update (Mpt E v {j} T) d δ) = φ (Pt E v d δ (insert j T)) := h1
        have h4 : φ (Mpt E u {j} T) + φ (Function.update (Mpt E v {j} T) d δ) = φ (Mpt E v {j} T) := h2
        have h5 : φ (Function.update (Mpt E v {j} T) d δ) = φ (Mpt E v {j} T) - φ (Mpt E u {j} T) := by
          rw [← h4]; abel
        rw [h5] at h3
        rw [← h3]; abel
      rw [Finset.sum_powerset_insert hj]
      have := ih hdT
      rw [hstep] at this
      rw [this]
      abel
  -- the full expansion
  set R : Finset ι := Finset.univ.erase d with hR
  have hdR : d ∉ R := by simp [hR]
  have hmem : ∀ c : ∀ i, G i, Orth ρ β E c → (fun j => c j + E j) ∈ B0 ρ β := by
    intro c hc
    rw [← Mpt_univ]
    exact Mpt_mem_B0 hρ hc (Finset.disjoint_empty_left _) (iff_of_true rfl (by simp))
  have f1 : Function.update (fun j => v j + E j) d (u d + E d) = fun j => u j + E j := by
    funext k
    by_cases hk : k = d
    · subst hk; simp
    · simp [hk, huv k hk]
  have f2 : Function.update (fun j => v j + E j) d δ = Pt E v d δ R := by
    funext k
    by_cases hk : k = d
    · subst hk; simp [Pt]
    · simp [Pt, Mpt, hk, hR]
  have f3 : Function.update (fun j => v j + E j) d (u d + E d + δ) = fun j => v j + E j := by
    have : u d + E d + δ = v d + E d := by rw [hδ]; abel
    rw [this]; exact Function.update_eq_self d (fun j => v j + E j)
  have hD := hφ d (fun j => v j + E j) (u d + E d) δ (by rw [f1]; exact hmem u hu)
    (by rw [f2]; exact hPT R hdR) (by rw [f3]; exact hmem v hv)
  rw [f1, f2, f3] at hD
  have hcl := claim R hdR
  rw [Pt_empty] at hcl
  -- the sums over `R.powerset` and over the proper non-empty subsets agree
  have hsum : ∑ I ∈ R.powerset, Δ I = ∑ I ∈ properNE ι, (φ (I.piecewise E v) - φ (I.piecewise E u)) := by
    rw [properNE, Finset.sum_filter]
    refine Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => ?_)
    have hdI : d ∈ I := by
      obtain ⟨a, haI, haR⟩ := Finset.not_subset.1 (fun h => hI (Finset.mem_powerset.2 h))
      have : a = d := by simpa [hR] using haR
      exact this ▸ haI
    have e : I.piecewise E v = I.piecewise E u := by
      funext k
      by_cases hk : k ∈ I
      · simp [Finset.piecewise, hk]
      · have : k ≠ d := fun h => hk (h ▸ hdI)
        simp [Finset.piecewise, hk, huv k this]
    simp only [Δ, e, sub_self, ite_self]
  rw [Finset.sum_sub_distrib] at hsum
  unfold Fval
  rw [hcl, hsum]
  have : φ (Pt E v d δ R) = φ (fun j => v j + E j) - φ (fun j => u j + E j) := by
    rw [← hD]; abel
  rw [this]
  abel

end Step

end RestrictedAPInverse.Extension
