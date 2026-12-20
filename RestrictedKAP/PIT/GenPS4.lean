module

public import RestrictedKAP.PIT.GenPS3

/-!
# The parameter-slot lemma: Steps 3-4 (restoring the parameter, lifting)

Reference: [R] = `thm14_reinsertion.tex`, Lemma 3.5, Steps 3-4.

* `ps_restore` : from the output of the capture (`ps_cap_apply`) for a spanning family `bs` of
  the parameters `ker ν` with coordinate functionals `co`: the tuple `(P_k)_{J_k = I}` has tuple
  rank `≤ m + ∑_{i ∈ I^c} codim(K'_i ≤ K_i) + #ν` on the whole spaces.
* `ps_capture` : Steps 2-4 together.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenPS
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree RestrictedKAP.PIT.GenRIn
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_ker)

section Restore

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {S : Finset κ} {i₀ : ι} {P : κ → (∀ i, G i) → ZMod p} {I : Finset ι}

set_option maxHeartbeats 3200000 in
/-- **[R, Lemma 3.5], Steps 3-4.** -/
theorem ps_restore (hi₀I : i₀ ∉ I) (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (hi₀ : ∀ k ∈ S, i₀ ∉ J k)
    (un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hun : ∀ i k (x : ∀ i, G i), un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0)
    (hP : ∀ k ∈ S.filter (fun k => J k = I), IsFormOn p Iᶜ (P k))
    {κ' : Type} [Fintype κ'] (ν : G i₀ →ₗ[ZMod p] (κ' → ZMod p))
    {t : ℕ} (bs : Fin t → G i₀) (co : Fin t → G i₀ →ₗ[ZMod p] ZMod p)
    (hco : ∀ y, ν y = 0 → y = ∑ s, co s y • bs s)
    (K' : Bx p (G2 p G κ)) (m : ℕ) (Jm : Fin m → Finset ι)
    (gm : Fin m → (∀ i, G2 p G κ i) → ZMod p)
    (hJm : ∀ s, Jm s ⊂ Iᶜ ∧ 2 ≤ (Jm s).card ∧ IsFormOn p (Jm s) (gm s))
    (ψl : Fin t → κ → (∀ i, G2 p G κ i) → ZMod p)
    (ψm : Fin t → Fin m → (∀ i, G2 p G κ i) → ZMod p)
    (hψl : ∀ s, ∀ l ∈ (S.filter fun k => 2 ≤ (J k).card).filter (fun k => J k ⊂ Iᶜ),
      IsFormOn p (Iᶜ \ J l) (ψl s l))
    (hψm : ∀ s t', IsFormOn p (Iᶜ \ Jm t') (ψm s t'))
    (hfe : ∀ s X, OnS Iᶜ K' X →
      ∑ k ∈ S.filter (fun k => J k = I),
          (X i₀).2 k * P k (Function.update (smap (phi p G κ) X) i₀ (bs s)) =
        ∑ l ∈ (S.filter fun k => 2 ≤ (J k).card).filter (fun k => J k ⊂ Iᶜ),
            g l (smap (phi p G κ) X) * ψl s l X + ∑ t', gm t' X * ψm s t' X) :
    TrkLE J g S I (tb p G) (S.filter fun k => J k = I) P
      (m + (∑ i ∈ Iᶜ, cdim ((LinearMap.ker (un i)).comap (phi p G κ i)) (K' i)) +
        Fintype.card κ') := by
  classical
  set A : Finset ι := Iᶜ with hA
  set T := S.filter (fun k => J k = I) with hT
  set S₃ := (S.filter fun k => 2 ≤ (J k).card).filter (fun k => J k ⊂ A) with hS₃
  have hi₀A : i₀ ∈ A := Finset.mem_compl.2 hi₀I
  have hS₃S : ∀ l ∈ S₃, l ∈ S := fun l hl =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).1
  have hS₃A : ∀ l ∈ S₃, J l ⊆ A := fun l hl => (Finset.mem_filter.1 hl).2.1
  have hS₃i : ∀ l ∈ S₃, i₀ ∉ J l := fun l hl => hi₀ l (hS₃S l hl)
  have hJmA : ∀ t', Jm t' ⊆ A := fun t' => (hJm t').1.1
  set Klab : Submodule (ZMod p) (κ → ZMod p) :=
    (K' i₀).comap (LinearMap.inr (ZMod p) (G i₀) (κ → ZMod p)) with hKlab
  set Y2 : Bx p G := fun i => (K' i).comap (inlL p G κ i) with hY2
  -- (E1): the output of the capture at the points `xp c z`
  have E1 : ∀ c ∈ Klab, ∀ z : ∀ i, G i, (∀ i ∈ A.erase i₀, z i ∈ Y2 i) → ∀ s,
      ∑ k ∈ T, c k * P k (Function.update z i₀ (bs s)) =
        ∑ l ∈ S₃, g l z * ψl s l (xp i₀ c z) +
          ∑ t', gm t' (xp i₀ c z) * ψm s t' (xp i₀ c z) := by
    intro c hc z hz s
    have hOn : OnS A K' (xp i₀ c z) := by
      intro i hi
      by_cases hii : i = i₀
      · subst hii
        rw [xp_self]
        exact hc
      · rw [xp_ne i₀ c z hii]
        exact hz i (Finset.mem_erase.2 ⟨hii, hi⟩)
    have h1 := hfe s (xp i₀ c z) hOn
    have e1 : ∑ k ∈ T, c k * P k (Function.update z i₀ (bs s)) =
        ∑ k ∈ T, (xp i₀ c z i₀).2 k *
          P k (Function.update (smap (phi p G κ) (xp i₀ c z)) i₀ (bs s)) :=
      Finset.sum_congr rfl fun k _ => by rw [xp_self, xp_phi_update]
    have e2 : ∑ l ∈ S₃, g l (smap (phi p G κ) (xp i₀ c z)) * ψl s l (xp i₀ c z) =
        ∑ l ∈ S₃, g l z * ψl s l (xp i₀ c z) :=
      Finset.sum_congr rfl fun l hl => by
        rw [xp_phi_out i₀ c z (hg l (hS₃S l hl)) (hS₃i l hl)]
    rw [e1, h1, e2]
  -- the coefficients of the labels
  set tt : Fin t → Fin m → κ → (∀ i, G i) → ZMod p := fun s t' u z =>
    if i₀ ∈ Jm t' then gm t' (xp i₀ (eu p u) z) * ψm s t' (xp i₀ 0 z)
    else gm t' (xp i₀ 0 z) * ψm s t' (xp i₀ (eu p u) z) with htt
  set rhs' : Fin t → κ → (∀ i, G i) → ZMod p := fun s u z =>
    ∑ l ∈ S₃, g l z * ψl s l (xp i₀ (eu p u) z) + ∑ t', tt s t' u z with hrhs'
  have E2 : ∀ (c : κ → ZMod p) (z : ∀ i, G i) (s : Fin t),
      ∑ l ∈ S₃, g l z * ψl s l (xp i₀ c z) +
          ∑ t', gm t' (xp i₀ c z) * ψm s t' (xp i₀ c z) = ∑ u, c u * rhs' s u z := by
    intro c z s
    have a1 : ∀ l ∈ S₃, g l z * ψl s l (xp i₀ c z) =
        ∑ u, c u * (g l z * ψl s l (xp i₀ (eu p u) z)) := by
      intro l hl
      rw [xp_lin i₀ c z (hψl s l hl) (Finset.mem_sdiff.2 ⟨hi₀A, hS₃i l hl⟩), Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have a2 : ∀ t', gm t' (xp i₀ c z) * ψm s t' (xp i₀ c z) = ∑ u, c u * tt s t' u z := by
      intro t'
      by_cases hi : i₀ ∈ Jm t'
      · rw [xp_lin i₀ c z (hJm t').2.2 hi,
          xp_out i₀ c z (hψm s t') (fun h => (Finset.mem_sdiff.1 h).2 hi), Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [htt, if_pos hi]
        ring
      · rw [xp_out i₀ c z (hJm t').2.2 hi,
          xp_lin i₀ c z (hψm s t') (Finset.mem_sdiff.2 ⟨hi₀A, hi⟩), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [htt, if_neg hi]
        ring
    calc ∑ l ∈ S₃, g l z * ψl s l (xp i₀ c z) +
          ∑ t', gm t' (xp i₀ c z) * ψm s t' (xp i₀ c z)
        = ∑ l ∈ S₃, ∑ u, c u * (g l z * ψl s l (xp i₀ (eu p u) z)) +
            ∑ t', ∑ u, c u * tt s t' u z := by
          rw [Finset.sum_congr rfl a1, Finset.sum_congr rfl (fun t' _ => a2 t')]
      _ = ∑ u, ∑ l ∈ S₃, c u * (g l z * ψl s l (xp i₀ (eu p u) z)) +
            ∑ u, ∑ t', c u * tt s t' u z := by
          congr 1 <;> exact Finset.sum_comm
      _ = ∑ u, c u * rhs' s u z := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hrhs', mul_add, Finset.mul_sum]
  set Rr : κ → (∀ i, G i) → ZMod p := fun u z => ∑ s, co s (z i₀) * rhs' s u z with hRr
  have E3 : ∀ c ∈ Klab, ∀ z : ∀ i, G i, (∀ i ∈ A.erase i₀, z i ∈ Y2 i) → ν (z i₀) = 0 →
      ∑ k ∈ T, c k * P k z = ∑ u, c u * Rr u z := by
    intro c hc z hz hν
    have hPk : ∀ k ∈ T, P k z = ∑ s, co s (z i₀) * P k (Function.update z i₀ (bs s)) := by
      intro k hk
      have h1 := lin_comb (hP k hk) hi₀A z (fun s => co s (z i₀)) bs
      rw [← hco _ hν, Function.update_eq_self] at h1
      exact h1
    calc ∑ k ∈ T, c k * P k z
        = ∑ s, co s (z i₀) * ∑ k ∈ T, c k * P k (Function.update z i₀ (bs s)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hPk k hk, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, co s (z i₀) * ∑ u, c u * rhs' s u z :=
          Finset.sum_congr rfl fun s _ => by rw [E1 c hc z hz s, E2 c z s]
      _ = ∑ u, c u * Rr u z := by
          simp only [hRr, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring
  set PT : κ → (∀ i, G i) → ZMod p := fun u z => if u ∈ T then P u z else 0 with hPT
  set D : κ → (∀ i, G i) → ZMod p := fun u z => PT u z - Rr u z with hD
  have hDz : ∀ c ∈ Klab, ∀ z : ∀ i, G i, (∀ i ∈ A.erase i₀, z i ∈ Y2 i) → ν (z i₀) = 0 →
      ∑ u, c u * D u z = 0 := by
    intro c hc z hz hν
    have e1 : ∑ u, c u * PT u z = ∑ k ∈ T, c k * P k z := by
      rw [← Finset.sum_subset (Finset.subset_univ T)
        (fun u _ hu => by simp only [hPT, if_neg hu, mul_zero])]
      exact Finset.sum_congr rfl fun u hu => by simp only [hPT, if_pos hu]
    simp only [hD, mul_sub, Finset.sum_sub_distrib]
    rw [e1, E3 c hc z hz hν, sub_self]
  obtain ⟨n, a, ρ, hn, hdec⟩ := ann_decomp Klab
  set δ : Fin n → (∀ i, G i) → ZMod p := fun v z => ∑ u, a v u * D u z with hδ
  -- forms
  have hco_f : ∀ s, IsFormOn p {i₀} (fun z : ∀ i, G i => co s (z i₀)) := fun s =>
    fo_slot i₀ (co s)
  have hun1 : ∀ B : Finset ι, i₀ ∈ B → {i₀} ∪ (B \ {i₀}) = B := fun B hB =>
    Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 hB)
  have hdis : ∀ B : Finset ι, Disjoint ({i₀} : Finset ι) (B \ {i₀}) := fun B =>
    Finset.disjoint_sdiff
  have htt_f : ∀ s t' u, IsFormOn p (A \ {i₀}) (tt s t' u) := by
    intro s t' u
    have hd' : Disjoint (Jm t' \ {i₀}) ((A \ Jm t') \ {i₀}) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h2).1).2 (Finset.mem_sdiff.1 h1).1
    have hu' : (Jm t' \ {i₀}) ∪ ((A \ Jm t') \ {i₀}) = A \ {i₀} := by
      rw [← Finset.union_sdiff_distrib, Finset.union_sdiff_of_subset (hJmA t')]
    by_cases hi : i₀ ∈ Jm t'
    · have e : tt s t' u = fun z => gm t' (xp i₀ (eu p u) z) * ψm s t' (xp i₀ 0 z) := by
        funext z
        simp only [htt, if_pos hi]
      rw [e]
      exact fo_mul hd' hu' (fo_xp i₀ _ (hJm t').2.2) (fo_xp i₀ _ (hψm s t'))
    · have e : tt s t' u = fun z => gm t' (xp i₀ 0 z) * ψm s t' (xp i₀ (eu p u) z) := by
        funext z
        simp only [htt, if_neg hi]
      rw [e]
      exact fo_mul hd' hu' (fo_xp i₀ _ (hJm t').2.2) (fo_xp i₀ _ (hψm s t'))
  have hrhs_f : ∀ s u, IsFormOn p (A \ {i₀}) (rhs' s u) := by
    intro s u
    refine fo_add (f := fun z => ∑ l ∈ S₃, g l z * ψl s l (xp i₀ (eu p u) z))
      (g := fun z => ∑ t', tt s t' u z) (fo_sum _ _ fun l hl => ?_)
      (fo_sum _ _ fun t' _ => htt_f s t' u)
    refine fo_mul (A := J l) (B := (A \ J l) \ {i₀}) ?_ ?_ (hg l (hS₃S l hl))
      (fo_xp i₀ _ (hψl s l hl))
    · rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h2).1).2 h1
    · ext a
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact ⟨hS₃A l hl h, fun e => hS₃i l hl (e ▸ h)⟩
        · exact ⟨h.1.1, h.2⟩
      · rintro ⟨h1, h2⟩
        by_cases ha : a ∈ J l
        · exact Or.inl ha
        · exact Or.inr ⟨⟨h1, ha⟩, h2⟩
  have hRr_f : ∀ u, IsFormOn p A (Rr u) := by
    intro u
    refine fo_sum (I := A) Finset.univ (fun s z => co s (z i₀) * rhs' s u z) fun s _ => ?_
    exact fo_mul (hdis A) (hun1 A hi₀A) (hco_f s) (hrhs_f s u)
  have hPT_f : ∀ u, IsFormOn p A (PT u) := by
    intro u
    by_cases hu : u ∈ T
    · exact fo_ext (hP u hu) (fun z => by simp only [hPT, if_pos hu])
    · exact fo_ext (fo_zero A) (fun z => by simp only [hPT, if_neg hu])
  have hD_f : ∀ u, IsFormOn p A (D u) := fun u => fo_sub (hPT_f u) (hRr_f u)
  have hδ_f : ∀ v, IsFormOn p A (δ v) := fun v =>
    fo_sum (I := A) Finset.univ (fun u z => a v u * D u z) fun u _ => fo_smul (a v u) (hD_f u)
  -- the tuple products
  set Ct : Fin m → Finset ι := fun t' => if i₀ ∈ Jm t' then A \ (Jm t' \ {i₀}) else Jm t'
    with hCt
  set bt : Fin m → κ → (∀ i, G i) → ZMod p := fun t' u z =>
    if i₀ ∈ Jm t' then gm t' (xp i₀ (eu p u) z)
    else ∑ s, co s (z i₀) * ψm s t' (xp i₀ (eu p u) z) with hbt
  set γt : Fin m → (∀ i, G i) → ZMod p := fun t' z =>
    if i₀ ∈ Jm t' then ∑ s, co s (z i₀) * ψm s t' (xp i₀ 0 z) else gm t' (xp i₀ 0 z) with hγt
  set Qr : κ → (∀ i, G i) → ZMod p := fun u z =>
    ∑ l ∈ S₃, g l z * ∑ s, co s (z i₀) * ψl s l (xp i₀ (eu p u) z) with hQr
  have hRr_eq : ∀ u z, Rr u z = Qr u z + ∑ t', bt t' u z * γt t' z := by
    intro u z
    have c1 : ∀ t', ∑ s, co s (z i₀) * tt s t' u z = bt t' u z * γt t' z := by
      intro t'
      by_cases hi : i₀ ∈ Jm t'
      · simp only [htt, hbt, hγt, if_pos hi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      · simp only [htt, hbt, hγt, if_neg hi, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    have c2 : Rr u z = ∑ s, co s (z i₀) * ∑ l ∈ S₃, g l z * ψl s l (xp i₀ (eu p u) z) +
        ∑ s, co s (z i₀) * ∑ t', tt s t' u z := by
      simp only [hRr, hrhs', mul_add, Finset.sum_add_distrib]
    rw [c2]
    congr 1
    · simp only [hQr, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [← c1 t']
  -- the tuple rank on the small box
  set Y'' : Bx p G := Function.update Y2 i₀ (LinearMap.ker ν) with hY''
  have hOnY : ∀ z : ∀ i, G i, OnS A Y'' z → (∀ i ∈ A.erase i₀, z i ∈ Y2 i) ∧ ν (z i₀) = 0 := by
    intro z hz
    refine ⟨fun i hi => ?_, ?_⟩
    · have h1 := hz i (Finset.mem_of_mem_erase hi)
      rwa [hY'', Function.update_of_ne (Finset.ne_of_mem_erase hi)] at h1
    · have h1 := hz i₀ hi₀A
      rw [hY'', Function.update_self] at h1
      exact LinearMap.mem_ker.1 h1
  have htrk : TrkLE J g S I Y'' T P (m + n) := by
    refine trk_of_fintype (σ := Fin m ⊕ Fin n) (Sum.elim Ct fun _ => A)
      (Sum.elim bt fun v u _ => ρ v u) (Sum.elim γt δ) Qr ?_ ?_ ?_ (by simp)
    · rintro (t' | v)
      · simp only [Sum.elim_inl]
        by_cases hi : i₀ ∈ Jm t'
        · have e1 : Ct t' = A \ (Jm t' \ {i₀}) := by simp only [hCt, if_pos hi]
          have e2 : bt t' = fun u z => gm t' (xp i₀ (eu p u) z) := by
            funext u z
            simp only [hbt, if_pos hi]
          have e3 : γt t' = fun z => ∑ s, co s (z i₀) * ψm s t' (xp i₀ 0 z) := by
            funext z
            simp only [hγt, if_pos hi]
          rw [e1, e2, e3]
          refine ⟨⟨i₀, Finset.mem_sdiff.2 ⟨hi₀A, fun h =>
            (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self _)⟩⟩, Finset.sdiff_subset,
            fun u => ?_, ?_⟩
          · exact fo_congr
              (Finset.sdiff_sdiff_eq_self (Finset.sdiff_subset.trans (hJmA t'))).symm
              (fo_xp i₀ _ (hJm t').2.2)
          · refine fo_sum _ _ fun s _ => fo_mul (hdis (A \ Jm t')) ?_ (hco_f s)
              (fo_xp i₀ _ (hψm s t'))
            ext a
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
            constructor
            · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
              · exact ⟨hi₀A, fun h => h.2 rfl⟩
              · exact ⟨h1, fun h => h2 h.1⟩
            · rintro ⟨h1, h2⟩
              by_cases ha : a = i₀
              · exact Or.inl ha
              · exact Or.inr ⟨⟨h1, fun h => h2 ⟨h, ha⟩⟩, ha⟩
        · have e1 : Ct t' = Jm t' := by simp only [hCt, if_neg hi]
          have e2 : bt t' = fun u z => ∑ s, co s (z i₀) * ψm s t' (xp i₀ (eu p u) z) := by
            funext u z
            simp only [hbt, if_neg hi]
          have e3 : γt t' = fun z => gm t' (xp i₀ 0 z) := by
            funext z
            simp only [hγt, if_neg hi]
          rw [e1, e2, e3]
          refine ⟨Finset.card_pos.1 (by have := (hJm t').2.1; omega), hJmA t', fun u => ?_, ?_⟩
          · exact fo_sum _ _ fun s _ => fo_mul (hdis (A \ Jm t'))
              (hun1 _ (Finset.mem_sdiff.2 ⟨hi₀A, hi⟩)) (hco_f s) (fo_xp i₀ _ (hψm s t'))
          · exact fo_congr ((Finset.sdiff_singleton_eq_erase _ _).trans (Finset.erase_eq_of_notMem hi)) (fo_xp i₀ _ (hJm t').2.2)
      · simp only [Sum.elim_inr]
        exact ⟨⟨i₀, hi₀A⟩, Finset.Subset.refl _,
          fun u => fo_congr (Finset.sdiff_self A).symm (fo_const (ρ v u)), hδ_f v⟩
    · intro k hk
      exact idl_of_finset S₃ id (fun l z => ∑ s, co s (z i₀) * ψl s l (xp i₀ (eu p k) z))
        (fun l hl => ⟨hS₃S l hl, hS₃A l hl, fo_sum _ _ fun s _ => fo_mul (hdis (A \ J l))
          (hun1 _ (Finset.mem_sdiff.2 ⟨hi₀A, hS₃i l hl⟩)) (hco_f s)
          (fo_xp i₀ _ (hψl s l hl))⟩) (fun z _ => rfl)
    · intro k hk z hz
      obtain ⟨hz1, hz2⟩ := hOnY z hz
      have d1 := hdec (fun u => D u z) (fun c hc => hDz c hc z hz1 hz2) k
      beta_reduce at d1
      have d2 : P k z = D k z + Rr k z := by
        simp only [hD, hPT, if_pos hk]
        ring
      rw [d2, d1, hRr_eq, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, hδ]
      ring
  -- lifting
  have h1 := TrkLE.lift (Y := fun i => LinearMap.ker (un i)) hg hP htrk
  have h2 := trk_unary hg un hun hP h1
  refine h2.mono (Finset.Subset.refl _) (Finset.Subset.refl _) (fun _ => le_rfl) ?_
  have b1 : n ≤ cdim ((LinearMap.ker (un i₀)).comap (phi p G κ i₀)) (K' i₀) := by
    rw [hn]
    exact cdim_comap' (LinearMap.inr (ZMod p) (G i₀) (κ → ZMod p))
      (fun x _ => Submodule.mem_comap.2 (by
        show (0 : G i₀) ∈ _
        exact Submodule.zero_mem _)) (K' i₀)
  have b2 : ∀ i ∈ A.erase i₀, cdim (LinearMap.ker (un i)) (Y'' i) ≤
      cdim ((LinearMap.ker (un i)).comap (phi p G κ i)) (K' i) := by
    intro i hi
    rw [hY'', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact cdim_comap' (inlL p G κ i) (fun x hx => Submodule.mem_comap.2 (by exact hx)) (K' i)
  have b3 : cdim (LinearMap.ker (un i₀)) (Y'' i₀) ≤ Fintype.card κ' := by
    rw [hY'', Function.update_self, cdim_ker]
    exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
  have key : m + n + ∑ i ∈ A, cdim (LinearMap.ker (un i)) (Y'' i) ≤
      m + (∑ i ∈ A, cdim ((LinearMap.ker (un i)).comap (phi p G κ i)) (K' i)) +
        Fintype.card κ' := by
    rw [← Finset.add_sum_erase A (fun i => cdim (LinearMap.ker (un i)) (Y'' i)) hi₀A,
      ← Finset.add_sum_erase A
        (fun i => cdim ((LinearMap.ker (un i)).comap (phi p G κ i)) (K' i)) hi₀A]
    have b4 := Finset.sum_le_sum b2
    omega
  exact key

end Restore

section Capture

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {S : Finset κ} {i₀ : ι} {P : κ → (∀ i, G i) → ZMod p} {I : Finset ι}

/-- **[R, Lemma 3.5], Steps 2-4**: from the pointwise statement on `ker ν` (tuple rank `≤ R` at
every fixed parameter) and capture at the size `|I^c|`, the tuple `(P_k)_{J_k = I}` has tuple rank
`≤ C^cap R + #ν` on the whole spaces. -/
theorem ps_capture (hi₀I : i₀ ∉ I) (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (hne : ∀ k ∈ S, (J k).Nonempty) (hi₀ : ∀ k ∈ S, i₀ ∉ J k)
    {L Lc Cc : ℝ} (hLc : Lc ≤ L) (hsl : ∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L)
    (hcap : CapI p ι Iᶜ.card Lc Cc)
    (hP : ∀ k ∈ S.filter (fun k => J k = I), IsFormOn p Iᶜ (P k))
    {κ' : Type} [Fintype κ'] (ν : G i₀ →ₗ[ZMod p] (κ' → ZMod p)) (R : ℕ)
    (hpt : ∀ x, ν x = 0 →
      ∃ (r' : ℕ) (_ : r' ≤ R) (Cs : Fin r' → Finset ι)
        (b : Fin r' → κ → (∀ i, G i) → ZMod p) (γ : Fin r' → (∀ i, G i) → ZMod p)
        (Q : κ → (∀ i, G i) → ZMod p),
        (∀ s, (Cs s).Nonempty ∧ Cs s ⊆ Iᶜ.erase i₀ ∧
          (∀ k, IsFormOn p (Iᶜ.erase i₀ \ Cs s) (b s k)) ∧ IsFormOn p (Cs s) (γ s)) ∧
        (∀ k ∈ S.filter (fun k => J k = I), Q k ∈ Idl J g S (Iᶜ.erase i₀) (tb p G)) ∧
        ∀ k ∈ S.filter (fun k => J k = I), ∀ z,
          P k (Function.update z i₀ x) = Q k z + ∑ s, b s k z * γ s z) :
    ∃ N : ℕ, (N : ℝ) ≤ Cc * R + Fintype.card κ' ∧
      TrkLE J g S I (tb p G) (S.filter fun k => J k = I) P N := by
  classical
  obtain ⟨un, hun⟩ := exists_un S hg
  obtain ⟨π₀, hπ₀'⟩ := (LinearMap.ker ν).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hπ₀ : ∀ y : LinearMap.ker ν, π₀ (y : G i₀) = y := fun y => by
    have := congrArg (fun f => f y) hπ₀'
    simpa using this
  let bsis := Module.finBasis (ZMod p) (LinearMap.ker ν)
  let bs : Fin (finrank (ZMod p) (LinearMap.ker ν)) → G i₀ := fun s => (bsis s : G i₀)
  let co : Fin (finrank (ZMod p) (LinearMap.ker ν)) → G i₀ →ₗ[ZMod p] ZMod p :=
    fun s => bsis.coord s ∘ₗ π₀
  have hbs : ∀ c : Fin (finrank (ZMod p) (LinearMap.ker ν)) → ZMod p,
      ν (∑ s, c s • bs s) = 0 := by
    intro c
    rw [map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [map_smul, LinearMap.mem_ker.1 (bsis s).2, smul_zero]
  have hco : ∀ y, ν y = 0 → y = ∑ s, co s y • bs s := by
    intro y hy
    have h2 : ((π₀ y : LinearMap.ker ν) : G i₀) = y :=
      congrArg Subtype.val (hπ₀ ⟨y, LinearMap.mem_ker.2 hy⟩)
    calc y = ((π₀ y : LinearMap.ker ν) : G i₀) := h2.symm
      _ = ((∑ s, bsis.repr (π₀ y) s • bsis s : LinearMap.ker ν) : G i₀) := by
          rw [bsis.sum_repr]
      _ = ∑ s, co s y • bs s := by
          rw [Submodule.coe_sum]
          rfl
  obtain ⟨K', m, Jm, gm, hJm, hbound, hψ⟩ :=
    ps_cap_apply hi₀I hg hne un hun hLc hsl hcap hP ν R hpt bs hbs
  choose ψl ψm hψl hψm hfe using hψ
  have htrk := ps_restore hi₀I hg hi₀ un hun hP ν bs co hco K' m Jm gm hJm ψl ψm hψl hψm hfe
  refine ⟨_, ?_, htrk⟩
  push_cast at hbound ⊢
  linarith

end Capture

end RestrictedKAP.PIT.GenPS
