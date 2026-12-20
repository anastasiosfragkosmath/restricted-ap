module

public import RestrictedKAP.PIT.GenVS3

/-!
# The order induction of [R, Theorem 5.1]: one pattern (Steps 2 and 3)

Reference: [R] = `thm14_reinsertion.tex`, proof of Theorem 5.1, Steps 2 and 3.

* `pat_step` : **Steps 2 and 3** for one pattern `Q`, in coordinates: from the comparison
  `S_Q - ∑ Φ(p_{I,Q}) ∈ 𝒢_Q ⊗ (𝔅')_{R_Q}` ([R, (5.2)]) and `pr S_Q ≤ N`, tuples `p♭_{I,Q}` with
  `p - p♭` trivial ([R], Claim of Step 3), the one-sided presentation
  `S_Q - ∑ Φ(p♭) = ∑_b γ'_b Γ_b`, `γ'_b ∈ (𝔅'_Q)` ([R, (5.4)]), and `sub_Q(p♭_{I,Q})` a sum of
  at most `(C_M + C_OS (1 + C_M)) N` tuple products at `I`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section Pat

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {Q : Finset (Finset (Fin d))} {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}
  {s : Finset κ}

theorem sdiff_compl_aux {α : Type} [Fintype α] [DecidableEq α] {U D : Finset α} (h : U ⊆ D) :
    (D \ U) ∪ Dᶜ = Uᶜ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  constructor
  · rintro (⟨_, h2⟩ | h2)
    · exact h2
    · exact fun hi => h2 (h hi)
  · intro hi
    by_cases hD : i ∈ D
    · exact Or.inl ⟨hD, hi⟩
    · exact Or.inr hD

theorem compl_sdiff_compl_aux {α : Type} [Fintype α] [DecidableEq α] (U D : Finset α) :
    Uᶜ \ Dᶜ = D \ U := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_compl, not_not]
  tauto

/-- **[R, Theorem 5.1], Steps 2 and 3 for one pattern `Q`.** -/
theorem pat_step (hpat : IsPat Q) (hQne : ∀ A ∈ Q, A.Nonempty) (hQ : Q.Nonempty)
    {h : ℕ} {L CM COS : ℝ} (hCM : 0 ≤ CM) (hCOS : 0 ≤ COS) {j : Fin d} (hj : j ∈ rest Q)
    (hPS : (∃ k, (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q) →
      ParamSlot p (ES Q (rest Q)) h L CM)
    (hOS : OSU p (ES Q (rest Q)) L COS)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hU : UnInd J g Finset.univ (tb p G))
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (hdeg : ∀ k, j ∈ J k → (J k).card ≤ h)
    (e : Finset κ → (∀ i, G i) → ZMod p) (pc : κ → Finset κ → (∀ i, G i) → ZMod p)
    (he : ∀ σ ∈ selOf J s Q, IsFormOn p (rest Q) (e σ))
    (hpc : ∀ k, (j ∈ J k ∧ (J k).card = h) → J k ⊆ rest Q → ∀ σ ∈ selOf J s Q,
      IsFormOn p (rest Q \ J k) (pc k σ))
    {N : ℝ} (hEff : EffLE J s Q e N)
    (hT : ∀ σ ∈ selOf J s Q, (fun x => e σ x - ∑ k ∈ Finset.univ.filter
        (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q), g k x * pc k σ x) ∈
      Idl J g (Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) (rest Q) (tb p G)) :
    ∃ (pf : κ → Finset κ → (∀ i, G i) → ZMod p) (n : ℕ)
      (Q₁ : Fin n → Finset (Finset (Fin d))) (D₁ : Fin n → Finset (Fin d))
      (c : Fin n → κ → Finset κ → (∀ i, G i) → ZMod p)
      (Γ : Fin n → Finset κ → (∀ i, G i) → ZMod p),
      (∀ k, (j ∈ J k ∧ (J k).card = h) → J k ⊆ rest Q → ∀ σ ∈ selOf J s Q,
        (fun x => pc k σ x - pf k σ x) ∈ Idl J g Finset.univ (rest Q \ J k) (tb p G)) ∧
      (n : ℝ) ≤ COS * ((1 + CM) * N) ∧
      (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
        ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
        (∀ k τ, J k ⊆ D₁ b → IsFormOn p (D₁ b \ J k) (c b k τ)) ∧
        ∀ τ, IsFormOn p (rest Q \ D₁ b) (Γ b τ)) ∧
      (∀ σ ∈ selOf J s Q, ∀ x, e σ x - ∑ k ∈ Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q), g k x * pf k σ x =
        ∑ b, (∑ l ∈ Finset.univ.filter (fun l => ¬ (j ∈ J l ∧ (J l).card = h) ∧ J l ⊆ D₁ b),
            g l x * c b l (σ.filter fun k => J k ∈ Q₁ b) x) *
          Γ b (σ.filter fun k => J k ∉ Q₁ b) x) ∧
      ∀ I, j ∈ I → I.card = h → I ⊆ rest Q → ∃ r : ℕ, (r : ℝ) ≤ (CM + COS * (1 + CM)) * N ∧
        TrkLE J g ∅ I (tb p G) (Finset.univ.filter fun k => J k = I)
          (fun k x => ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) * pf k σ x) r := by
  classical
  obtain ⟨ne, Q₁', D₁', βe, γe, hne', hshape, hε⟩ := hEff
  obtain ⟨A₀, hA₀⟩ := hQ
  have hN0 : (0 : ℝ) ≤ N := le_trans (Nat.cast_nonneg _) hne'
  set HQ : Finset κ := Finset.univ.filter
    (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q) with hHQ
  have hHQm : ∀ k ∈ HQ, (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q :=
    fun k hk => (Finset.mem_filter.1 hk).2
  set NH : Finset κ := (Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)).filter
    fun k => J k ⊆ rest Q with hNH
  have hNHm : ∀ k ∈ NH, ¬ (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q := fun k hk =>
    ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2, (Finset.mem_filter.1 hk).2⟩
  have hSR : ∀ k ∈ SE Q J, J k ⊆ rest Q := fun k hk => (Finset.mem_filter.1 hk).2
  have hgE : ∀ k, J k ⊆ rest Q → IsFormOn p (JE Q J k) (gE p Q g k) :=
    fun k hk => fo_up (hg k) hk
  have good : ∀ k ∈ HQ, j ∈ J k ∧ (J k).card = h ∧ J k ⊆ rest Q := fun k hk =>
    ⟨(hHQm k hk).1.1, (hHQm k hk).1.2, (hHQm k hk).2⟩
  have hsplit : ∀ F : κ → ZMod p, ∑ k ∈ SE Q J, F k = ∑ k ∈ HQ, F k + ∑ k ∈ NH, F k := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not (SE Q J) (fun k => j ∈ J k ∧ (J k).card = h)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hHQ]
      tauto
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hNH]
      tauto
  -- Step 2: the quantitative theorem on the effective slots
  have hXT := idl_Xof' (Q := Q) (s := s) hg hT
  obtain ⟨r1, hr1a, hr1b⟩ := ps_app hA₀ hCM hj hPS hg hne hU hsl hdeg
    (fun k => Xof J s Q (pc k)) (Xof J s Q e) ne
    (fun k hk hkR => by
      rw [compl_upS]
      exact fo_Xof Finset.sdiff_subset (hpc k hk hkR))
    (pr_Xof Q₁' D₁' βe γe hshape hε)
    (idl_congr (GenFree.idl_smul (-1) hXT) fun x' _ => by
      rw [Xof_sub_mul]
      ring)
  have hdata : ∀ I : Finset (Fin d), ∃ (m : ℕ) (C : Fin m → Finset (ES Q (rest Q)))
      (b : Fin m → κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p)
      (γ : Fin m → (∀ i', EG p G κ Q (rest Q) i') → ZMod p)
      (Qk : κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p),
      (j ∈ I ∧ I.card = h ∧ I ⊆ rest Q →
        m ≤ r1 I ∧
        (∀ t, (C t).Nonempty ∧ C t ⊆ (upS Q (rest Q) I)ᶜ ∧
          (∀ k, IsFormOn p ((upS Q (rest Q) I)ᶜ \ C t) (b t k)) ∧ IsFormOn p (C t) (γ t)) ∧
        (∀ k, J k = I → Qk k ∈ Idl (JE Q J) (gE p Q g) (SE Q J) (upS Q (rest Q) I)ᶜ
          (tb p (EG p G κ Q (rest Q)))) ∧
        (∀ k, J k = I → ∀ x', Xof J s Q (pc k) x' = Qk k x' + ∑ t, b t k x' * γ t x')) := by
    intro I
    by_cases hI : j ∈ I ∧ I.card = h ∧ I ⊆ rest Q
    · obtain ⟨r0, h0, C, b, γ, Qk, hC, hQk, hPk⟩ := hr1a I hI.1 hI.2.1 hI.2.2
      exact ⟨r0, C, b, γ, Qk, fun _ => ⟨h0, hC,
        fun k hk => hQk k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩),
        fun k hk x' => hPk k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) x' (onS_top _ _)⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => 0, fun h => absurd h hI⟩
  choose mI CI bI γI QkI hI1 using hdata
  set Fsh : κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p :=
    fun k x' => ∑ t : Fin (mI (J k)), bI (J k) t k x' * γI (J k) t x' with hFsh
  have hFshI : ∀ I k, J k = I → ∀ x', Fsh k x' = ∑ t : Fin (mI I), bI I t k x' * γI I t x' := by
    intro I k hk x'
    subst hk
    rfl
  have hFshf : ∀ k ∈ HQ, IsFormOn p (JE Q J k)ᶜ (Fsh k) := by
    intro k hk
    obtain ⟨-, hC, -, -⟩ := hI1 (J k) (good k hk)
    refine fo_sum _ _ fun t _ => ?_
    obtain ⟨-, h2, h3, h4⟩ := hC t
    exact fo_mul Finset.sdiff_disjoint (Finset.sdiff_union_of_subset h2) (h3 k) h4
  have hXsh : ∀ k ∈ HQ, ∀ x', Xof J s Q (pc k) x' = QkI (J k) k x' + Fsh k x' :=
    fun k hk x' => (hI1 (J k) (good k hk)).2.2.2 k rfl x'
  set X' : (∀ i', EG p G κ Q (rest Q) i') → ZMod p :=
    fun x' => Xof J s Q e x' - ∑ k ∈ HQ, gE p Q g k x' * Fsh k x' with hX'
  have hX'idl : X' ∈ Idl (JE Q J) (gE p Q g) (SE Q J) Finset.univ
      (tb p (EG p G κ Q (rest Q))) := by
    have h1 : (fun x' => ∑ k ∈ HQ, gE p Q g k x' * QkI (J k) k x') ∈
        Idl (JE Q J) (gE p Q g) (SE Q J) Finset.univ (tb p (EG p G κ Q (rest Q))) := by
      refine idl_sum HQ _ fun k hk => ?_
      have h2 := (hI1 (J k) (good k hk)).2.2.1 k rfl
      have h3 := idl_mul (A' := Finset.univ) (S' := SE Q J) (Y' := tb p (EG p G κ Q (rest Q))) h2
        (hgE k (hHQm k hk).2) disjoint_compl_left
        (by rw [Finset.union_comm]; exact Finset.union_compl _) (fun k hk _ => hk)
        (fun _ => le_rfl)
      exact idl_congr h3 fun x' _ => mul_comm _ _
    have h4 := idl_add (idl_mono (S' := SE Q J) (Y' := tb p (EG p G κ Q (rest Q)))
      (fun k hk _ => Finset.mem_filter.2 ⟨Finset.mem_univ k, (Finset.mem_filter.1 hk).2⟩)
      (fun _ => le_rfl) hXT) h1
    refine idl_congr h4 fun x' _ => ?_
    rw [Xof_sub_mul]
    have e1 : ∑ k ∈ HQ, g k (Psi x') * Xof J s Q (pc k) x' =
        ∑ k ∈ HQ, gE p Q g k x' * QkI (J k) k x' + ∑ k ∈ HQ, gE p Q g k x' * Fsh k x' := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => by rw [hXsh k hk x']; ring
    rw [e1, hX']
    ring
  set w' : ℕ := ne + ∑ I ∈ HQ.image J, mI I with hw'
  have himg : ∀ I ∈ HQ.image J, j ∈ I ∧ I.card = h ∧ I ⊆ rest Q := by
    intro I hI
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hI
    exact good k hk
  have hX'pr : PartitionRankLE p X' w' := by
    have e1 : ∀ x', X' x' = Xof J s Q e x' + ∑ I ∈ HQ.image J, ∑ t : Fin (mI I),
        γI I t x' * (- ∑ k ∈ HQ.filter (fun k => J k = I), gE p Q g k x' * bI I t k x') := by
      intro x'
      rw [hX']
      simp only
      rw [sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := J) (t := HQ.image J)
        (fun k hk => Finset.mem_image_of_mem J hk), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have e2 : ∑ k ∈ HQ.filter (fun k => J k = I), gE p Q g k x' * Fsh k x' =
          ∑ k ∈ HQ.filter (fun k => J k = I), ∑ t : Fin (mI I),
            gE p Q g k x' * (bI I t k x' * γI I t x') :=
        Finset.sum_congr rfl fun k hk => by
          rw [hFshI I k (Finset.mem_filter.1 hk).2 x', Finset.mul_sum]
      rw [e2, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_neg, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    refine vpr_ext (vpr_add (pr_Xof Q₁' D₁' βe γe hshape hε)
      (vpr_sum (HQ.image J) (fun I x' => ∑ t : Fin (mI I),
        γI I t x' * (- ∑ k ∈ HQ.filter (fun k => J k = I), gE p Q g k x' * bI I t k x'))
        mI fun I hI => ?_)) e1
    obtain ⟨-, hC, -, -⟩ := hI1 I (himg I hI)
    refine ⟨mI I, le_rfl, fun t => CI I t, fun t => γI I t,
      fun t x' => - ∑ k ∈ HQ.filter (fun k => J k = I), gE p Q g k x' * bI I t k x',
      fun t => ⟨(hC t).1, ?_, (hC t).2.2.2, ?_⟩, fun x' => rfl⟩
    · refine ⟨Sum.inr ⟨j, hj⟩, Finset.mem_compl.2 fun hin => ?_⟩
      exact Finset.mem_compl.1 ((hC t).2.1 hin) (mem_upS_inr.2 (himg I hI).1)
    · refine fo_neg (fo_sum _ _ fun k hk => ?_)
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      have h5 := hgE k (hHQm k hk1).2
      have h6 : JE Q J k = upS Q (rest Q) I := by rw [← hk2]
      rw [h6] at h5
      exact fo_mul (Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_compl_right)
        (union_aux (hC t).2.1) h5 ((hC t).2.2.1 k)
  have hmsum : ((∑ I ∈ HQ.image J, mI I : ℕ) : ℝ) ≤ CM * N := by
    have h1 : ∑ I ∈ HQ.image J, mI I ≤ ∑ I ∈ HQ.image J, r1 I :=
      Finset.sum_le_sum fun I hI => (hI1 I (himg I hI)).1
    calc ((∑ I ∈ HQ.image J, mI I : ℕ) : ℝ) ≤ ((∑ I ∈ HQ.image J, r1 I : ℕ) : ℝ) :=
          Nat.cast_le.2 h1
      _ ≤ CM * ne := hr1b
      _ ≤ CM * N := mul_le_mul_of_nonneg_left hne' hCM
  have hw'N : (w' : ℝ) ≤ (1 + CM) * N := by
    rw [hw']
    push_cast
    have := hmsum
    push_cast at this
    linarith
  -- Step 3: the one-sided presentation
  obtain ⟨B, hBfin, D, γo, Γo, hBcard, hDprop, hXsum⟩ := hOS (EG p G κ Q (rest Q)) κ (JE Q J)
    (gE p Q g) (SE Q J) (Sum.inl ⟨A₀, hA₀⟩) X' w' (fun k hk => hgE k (hSR k hk))
    (fun k hk => ⟨by
        obtain ⟨i, hi⟩ := hne k
        exact ⟨Sum.inr ⟨i, hSR k hk hi⟩, mem_upS_inr.2 hi⟩,
      fun hu => not_mem_upS_inl ⟨A₀, hA₀⟩ (hu ▸ Finset.mem_univ _)⟩)
    (unInd_eff hg hU) (fun A' hA' => slope_eff' hg hsl A' hA')
    (fun k _ => not_mem_upS_inl _) hX'idl hX'pr
  letI : Fintype B := hBfin
  have hψex : ∀ b, ∃ ψ : κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p,
      (∀ k ∈ SE Q J, JE Q J k ⊆ D b → IsFormOn p (D b \ JE Q J k) (ψ k)) ∧
      ∀ x', γo b x' = ∑ k ∈ (SE Q J).filter (fun k => JE Q J k ⊆ D b),
        gE p Q g k x' * ψ k x' := by
    intro b
    obtain ⟨ψ, h1, h2⟩ := (hDprop b).2.2.1
    exact ⟨ψ, h1, fun x' => h2 x' (onS_top _ _)⟩
  choose ψ hψf hψx using hψex
  set Ffl : κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p :=
    fun k x' => Fsh k x' + ∑ b ∈ Finset.univ.filter (fun b => JE Q J k ⊆ D b),
      ψ b k x' * Γo b x' with hFfl
  have hflat : ∀ x', Xof J s Q e x' - ∑ k ∈ HQ, gE p Q g k x' * Ffl k x' =
      ∑ b, (∑ l ∈ NH.filter (fun l => JE Q J l ⊆ D b), gE p Q g l x' * ψ b l x') *
        Γo b x' := by
    intro x'
    have hA : ∀ b, γo b x' = ∑ k ∈ HQ.filter (fun k => JE Q J k ⊆ D b),
          gE p Q g k x' * ψ b k x' +
        ∑ k ∈ NH.filter (fun k => JE Q J k ⊆ D b), gE p Q g k x' * ψ b k x' := by
      intro b
      rw [hψx, Finset.sum_filter, hsplit, ← Finset.sum_filter, ← Finset.sum_filter]
    have hB : ∑ k ∈ HQ, gE p Q g k x' * ∑ b ∈ Finset.univ.filter (fun b => JE Q J k ⊆ D b),
          ψ b k x' * Γo b x' =
        ∑ b, (∑ k ∈ HQ.filter (fun k => JE Q J k ⊆ D b), gE p Q g k x' * ψ b k x') *
          Γo b x' := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by
        split_ifs <;> ring
    have h0 : X' x' = ∑ b, (∑ k ∈ HQ.filter (fun k => JE Q J k ⊆ D b),
          gE p Q g k x' * ψ b k x') * Γo b x' +
        ∑ b, (∑ l ∈ NH.filter (fun l => JE Q J l ⊆ D b), gE p Q g l x' * ψ b l x') *
          Γo b x' := by
      rw [hXsum x', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hA b]; ring
    rw [hX'] at h0
    simp only at h0
    have h1 : ∑ k ∈ HQ, gE p Q g k x' * Ffl k x' = ∑ k ∈ HQ, gE p Q g k x' * Fsh k x' +
        ∑ k ∈ HQ, gE p Q g k x' * ∑ b ∈ Finset.univ.filter (fun b => JE Q J k ⊆ D b),
          ψ b k x' * Γo b x' := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hFfl]; ring
    rw [h1, hB]
    linear_combination h0
  have hFflf : ∀ k ∈ HQ, IsFormOn p (JE Q J k)ᶜ (Ffl k) := by
    intro k hk
    refine fo_add (hFshf k hk) (fo_sum _ _ fun b hb => ?_)
    have hsub : JE Q J k ⊆ D b := (Finset.mem_filter.1 hb).2
    have hkS : k ∈ SE Q J := Finset.mem_filter.2 ⟨Finset.mem_univ k, (hHQm k hk).2⟩
    exact fo_mul (Finset.disjoint_of_subset_left Finset.sdiff_subset disjoint_compl_right)
      (sdiff_compl_aux hsub) (hψf b k hkS hsub) (hDprop b).2.2.2
  have hNHpart : ∀ b, (fun x' => ∑ l ∈ NH.filter (fun l => JE Q J l ⊆ D b),
      gE p Q g l x' * ψ b l x') ∈ Idl (JE Q J) (gE p Q g) NH (D b)
        (tb p (EG p G κ Q (rest Q))) := by
    intro b
    refine idl_of_finset (NH.filter (fun l => JE Q J l ⊆ D b)) id (fun k => ψ b k)
      (fun k hk => ?_) (fun x' _ => rfl)
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    exact ⟨hk1, hk2, hψf b k (Finset.mem_filter.2 ⟨Finset.mem_univ k, (hNHm k hk1).2⟩) hk2⟩
  -- the Claim: `p - p♭` is trivial
  obtain ⟨r2, hr2a, hr2b⟩ := ps_app hA₀ hCM hj hPS hg hne hU hsl hdeg
    (fun k x' => Xof J s Q (pc k) x' - Ffl k x') (fun _ => 0) 0
    (fun k hk hkR => by
      have hkH : k ∈ HQ := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk, hkR⟩
      refine fo_sub ?_ (hFflf k hkH)
      rw [compl_upS]
      exact fo_Xof Finset.sdiff_subset (hpc k hk hkR))
    vpr_zero
    (by
      have h1 : (fun x' => ∑ b, (∑ l ∈ NH.filter (fun l => JE Q J l ⊆ D b),
          gE p Q g l x' * ψ b l x') * Γo b x') ∈ Idl (JE Q J) (gE p Q g) NH Finset.univ
            (tb p (EG p G κ Q (rest Q))) := by
        refine idl_sum Finset.univ _ fun b _ => ?_
        exact idl_mul (hNHpart b) (hDprop b).2.2.2 disjoint_compl_right (Finset.union_compl _)
          (fun k hk _ => hk) (fun _ => le_rfl)
      refine idl_congr (idl_add (GenFree.idl_smul (-1) hXT) h1) fun x' _ => ?_
      rw [Xof_sub_mul, ← hflat x']
      simp only [mul_sub, Finset.sum_sub_distrib, sub_zero]
      ring)
  have hr2z : ∀ I ∈ HQ.image J, r2 I = 0 := by
    have h1 : ((∑ I ∈ HQ.image J, r2 I : ℕ) : ℝ) ≤ 0 := by
      have := hr2b
      simpa using this
    have h2 : ∑ I ∈ HQ.image J, r2 I = 0 := by
      have : ((∑ I ∈ HQ.image J, r2 I : ℕ) : ℝ) = 0 := le_antisymm h1 (Nat.cast_nonneg _)
      exact_mod_cast this
    exact fun I hI => (Finset.sum_eq_zero_iff.1 h2) I hI
  have hclaim : ∀ k ∈ HQ, ∃ Qz : (∀ i', EG p G κ Q (rest Q) i') → ZMod p,
      Qz ∈ Idl (JE Q J) (gE p Q g) (SE Q J) (upS Q (rest Q) (J k))ᶜ
        (tb p (EG p G κ Q (rest Q))) ∧
      ∀ x', Xof J s Q (pc k) x' - Ffl k x' = Qz x' := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := good k hk
    have h4 := hr2a (J k) h1 h2 h3
    rw [hr2z (J k) (Finset.mem_image_of_mem J hk)] at h4
    obtain ⟨r0, h0, C, b, γ, Qz, hC, hQz, hPz⟩ := h4
    obtain rfl : r0 = 0 := by omega
    have hkT : k ∈ Finset.univ.filter (fun k' => J k' = J k) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩
    refine ⟨Qz k, hQz k hkT, fun x' => ?_⟩
    have := hPz k hkT x' (onS_top _ _)
    simpa using this
  choose! Qz hQz1 hQz2 using hclaim
  have hgPhi : ∀ k, J k ⊆ rest Q → ∀ σ x, gE p Q g k (Phi p Q (rest Q) J σ x) = g k x :=
    fun k hk σ x => form_Psi_Phi (hg k) hk σ x
  set eqv := Fintype.equivFin B with heqv
  refine ⟨fun k σ x => Ffl k (Phi p Q (rest Q) J σ x), Fintype.card B,
    fun b => dnQ (D (eqv.symm b)), fun b => dnS (D (eqv.symm b)),
    fun b l τ x => ψ (eqv.symm b) l (Phi p Q (rest Q) J τ x),
    fun b τ x => Γo (eqv.symm b) (Phi p Q (rest Q) J τ x), ?_, ?_,
    fun b => ⟨dnQ_sub _, dnS_sub _, ?_, ?_, ?_, ?_⟩, fun σ hσ x => ?_,
    fun I hjI hcI hIR => ?_⟩
  · -- (i)
    intro k hk hkR σ hσ
    have hkH : k ∈ HQ := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk, hkR⟩
    have h5 := idl_dn hg hSR (hQz1 k hkH) σ
    rw [dnS_compl_upS hkR] at h5
    refine idl_congr (idl_mono (fun k _ _ => Finset.mem_univ k) (fun _ => le_rfl) h5)
      fun x _ => ?_
    beta_reduce
    rw [← hQz2 k hkH, Xof_Phi' hσ Finset.sdiff_subset (hpc k hk hkR σ hσ) x]
  · calc (Fintype.card B : ℝ) ≤ COS * w' := hBcard
      _ ≤ COS * ((1 + CM) * N) := mul_le_mul_of_nonneg_left hw'N hCOS
  · obtain ⟨i', hi'⟩ := (hDprop (eqv.symm b)).1
    cases i' with
    | inl A => exact Or.inl ⟨A.1, mem_dnQ.2 ⟨A.2, hi'⟩⟩
    | inr i => exact Or.inr ⟨i.1, mem_dnS.2 ⟨i.2, hi'⟩⟩
  · have hne2 : (D (eqv.symm b))ᶜ.Nonempty :=
      Finset.nonempty_of_ne_empty fun hc =>
        (hDprop (eqv.symm b)).2.1 ((Finset.compl_eq_empty_iff _).1 hc)
    obtain ⟨i', hi'⟩ := hne2
    rw [Finset.mem_compl] at hi'
    cases i' with
    | inl A =>
      refine Or.inl ⟨A.1, Finset.mem_sdiff.2 ⟨A.2, fun h => ?_⟩⟩
      obtain ⟨_, h3⟩ := mem_dnQ.1 h
      exact hi' h3
    | inr i =>
      refine Or.inr ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, fun h => ?_⟩⟩
      obtain ⟨_, h3⟩ := mem_dnS.1 h
      exact hi' h3
  · intro k τ hk
    have hkR : J k ⊆ rest Q := hk.trans (dnS_sub _)
    have hkS : k ∈ SE Q J := Finset.mem_filter.2 ⟨Finset.mem_univ k, hkR⟩
    have h4 := fo_down (J := J) (hψf (eqv.symm b) k hkS ((upS_sub_iff hkR _).2 hk)) τ
    rw [dnS_sdiff, dnS_upS hkR] at h4
    exact h4
  · intro τ
    have h4 := fo_down (J := J) (hDprop (eqv.symm b)).2.2.2 τ
    rw [dnS_compl] at h4
    exact h4
  · -- (ii)
    have hfl := hflat (Phi p Q (rest Q) J σ x)
    rw [Xof_Phi' hσ (Finset.Subset.refl _) (he σ hσ) x] at hfl
    have e1 : ∑ k ∈ HQ, gE p Q g k (Phi p Q (rest Q) J σ x) * Ffl k (Phi p Q (rest Q) J σ x) =
        ∑ k ∈ HQ, g k x * Ffl k (Phi p Q (rest Q) J σ x) :=
      Finset.sum_congr rfl fun k hk => by rw [hgPhi k (hHQm k hk).2]
    rw [e1] at hfl
    rw [hfl, ← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfilt : NH.filter (fun l => JE Q J l ⊆ D (eqv.symm b)) =
        Finset.univ.filter
          (fun l => ¬ (j ∈ J l ∧ (J l).card = h) ∧ J l ⊆ dnS (D (eqv.symm b))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hNH]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, (upS_sub_iff h2 _).1 h3⟩
      · rintro ⟨h1, h3⟩
        have h2 : J k ⊆ rest Q := h3.trans (dnS_sub _)
        exact ⟨⟨h1, h2⟩, (upS_sub_iff h2 _).2 h3⟩
    rw [hfilt]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : J k ⊆ dnS (D (eqv.symm b)) := (Finset.mem_filter.1 hk).2.2
      have hkR : J k ⊆ rest Q := hk'.trans (dnS_sub _)
      have hkS : k ∈ SE Q J := Finset.mem_filter.2 ⟨Finset.mem_univ k, hkR⟩
      rw [hgPhi k hkR]
      congr 1
      refine Phi_agree (hψf (eqv.symm b) k hkS ((upS_sub_iff hkR _).2 hk'))
        (fun A hA hAD k' => ?_) x
      have hAq : A ∈ dnQ (D (eqv.symm b)) := mem_dnQ.2 ⟨hA, (Finset.mem_sdiff.1 hAD).1⟩
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hAq⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
    · refine Phi_agree (hDprop (eqv.symm b)).2.2.2 (fun A hA hAD k' => ?_) x
      have hAq : A ∉ dnQ (D (eqv.symm b)) := by
        intro h
        obtain ⟨_, h3⟩ := mem_dnQ.1 h
        exact Finset.mem_compl.1 hAD h3
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hAq⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
  · -- (iii)
    have hCC : (0 : ℝ) ≤ (CM + COS * (1 + CM)) * N :=
      mul_nonneg (add_nonneg hCM (mul_nonneg hCOS (by linarith))) hN0
    by_cases hIm : I ∈ HQ.image J
    swap
    · have hemp : ∀ k ∈ Finset.univ.filter (fun k => J k = I), False := by
        intro k hk
        have hkI := (Finset.mem_filter.1 hk).2
        refine hIm (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩, hkI⟩)
        exact ⟨⟨hkI ▸ hjI, hkI ▸ hcI⟩, hkI ▸ hIR⟩
      exact ⟨0, by simpa using hCC, 0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => 0,
        fun s => s.elim0, fun k hk => (hemp k hk).elim, fun k hk => (hemp k hk).elim⟩
    obtain ⟨hm, hC, hQk, hXk⟩ := hI1 I ⟨hjI, hcI, hIR⟩
    have tdata : ∀ t : Fin (mI I), ∃ (C₀ : Finset (Fin d)) (β₀ : κ → (∀ i, G i) → ZMod p)
        (γ₀ : (∀ i, G i) → ZMod p), C₀.Nonempty ∧ C₀ ⊆ Iᶜ ∧
        (∀ k, IsFormOn p (Iᶜ \ C₀) (β₀ k)) ∧ IsFormOn p C₀ γ₀ ∧
        ∀ k x, ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) *
          (bI I t k (Phi p Q (rest Q) J σ x) * γI I t (Phi p Q (rest Q) J σ x)) =
            β₀ k x * γ₀ x := fun t =>
      sub_tp (s := s) hg hpat hQne hIR (hC t).2.1 (hC t).1 (hC t).2.2.1 (hC t).2.2.2
    choose C1 β1 γ1 h1a h1b h1c h1d h1e using tdata
    have bdata : ∀ b : {b : B // upS Q (rest Q) I ⊆ D b}, ∃ (C₀ : Finset (Fin d))
        (β₀ : κ → (∀ i, G i) → ZMod p) (γ₀ : (∀ i, G i) → ZMod p), C₀.Nonempty ∧ C₀ ⊆ Iᶜ ∧
        (∀ k, IsFormOn p (Iᶜ \ C₀) (β₀ k)) ∧ IsFormOn p C₀ γ₀ ∧
        ∀ k x, ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) *
          ((if J k = I then ψ b.1 k else fun _ => 0) (Phi p Q (rest Q) J σ x) *
            Γo b.1 (Phi p Q (rest Q) J σ x)) = β₀ k x * γ₀ x := by
      intro b
      refine sub_tp (s := s) hg hpat hQne hIR (C := (D b.1)ᶜ)
        (Finset.compl_subset_compl.2 b.2) ?_ (fun k => ?_) (hDprop b.1).2.2.2
      · exact Finset.nonempty_of_ne_empty fun hc =>
          (hDprop b.1).2.1 ((Finset.compl_eq_empty_iff _).1 hc)
      · rw [compl_sdiff_compl_aux]
        by_cases hk : J k = I
        · rw [if_pos hk]
          have hkS : k ∈ SE Q J := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk ▸ hIR⟩
          have h6 : JE Q J k = upS Q (rest Q) I := by rw [← hk]
          have := hψf b.1 k hkS (by rw [h6]; exact b.2)
          rwa [h6] at this
        · rw [if_neg hk]
          exact fo_zero _
    choose C2 β2 γ2 h2a h2b h2c h2d h2e using bdata
    refine ⟨mI I + Fintype.card {b : B // upS Q (rest Q) I ⊆ D b}, ?_,
      trk_of_fintype (σ := Fin (mI I) ⊕ {b : B // upS Q (rest Q) I ⊆ D b}) (Sum.elim C1 C2)
        (Sum.elim β1 β2) (Sum.elim γ1 γ2) (fun _ _ => 0) ?_ (fun k hk => idl_zero)
        (fun k hk x _ => ?_) (by simp)⟩
    · push_cast
      have h1 : (mI I : ℝ) ≤ CM * N := by
        have h2 : mI I ≤ ∑ I ∈ HQ.image J, mI I :=
          Finset.single_le_sum (f := mI) (fun _ _ => Nat.zero_le _) hIm
        exact le_trans (Nat.cast_le.2 h2) hmsum
      have h3 : (Fintype.card {b : B // upS Q (rest Q) I ⊆ D b} : ℝ) ≤ COS * ((1 + CM) * N) :=
        calc (Fintype.card {b : B // upS Q (rest Q) I ⊆ D b} : ℝ) ≤ Fintype.card B :=
              Nat.cast_le.2 (Fintype.card_subtype_le _)
          _ ≤ COS * w' := hBcard
          _ ≤ COS * ((1 + CM) * N) := mul_le_mul_of_nonneg_left hw'N hCOS
      linarith
    · rintro (t | b)
      · exact ⟨h1a t, h1b t, h1c t, h1d t⟩
      · exact ⟨h2a b, h2b b, h2c b, h2d b⟩
    · have hkI : J k = I := (Finset.mem_filter.1 hk).2
      rw [zero_add, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_congr rfl (fun t _ => h1e t k x),
        ← Finset.sum_congr rfl (fun b _ => h2e b k x)]
      have e1 : ∀ σ, Ffl k (Phi p Q (rest Q) J σ x) =
          ∑ t : Fin (mI I), bI I t k (Phi p Q (rest Q) J σ x) *
            γI I t (Phi p Q (rest Q) J σ x) +
          ∑ b : {b : B // upS Q (rest Q) I ⊆ D b},
            (if J k = I then ψ b.1 k else fun _ => 0) (Phi p Q (rest Q) J σ x) *
              Γo b.1 (Phi p Q (rest Q) J σ x) := by
        intro σ
        rw [hFfl]
        simp only
        rw [hFshI I k hkI]
        congr 1
        have h6 : JE Q J k = upS Q (rest Q) I := by rw [← hkI]
        rw [h6]
        rw [← Finset.sum_subtype (Finset.univ.filter fun b => upS Q (rest Q) I ⊆ D b)
          (fun b => by simp)
          (fun b => (if J k = I then ψ b k else fun _ => 0) (Phi p Q (rest Q) J σ x) *
            Γo b (Phi p Q (rest Q) J σ x))]
        exact Finset.sum_congr rfl fun b _ => by rw [if_pos hkI]
      simp only [e1, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_comm

end Pat

end RestrictedKAP.PIT.Gen.SyzBox
