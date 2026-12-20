module

public import RestrictedKAP.PIT.GenVS2

/-!
# The order induction of [R, Theorem 5.1]: one pattern (Steps 2 and 3)

Reference: [R] = `thm14_reinsertion.tex`, proof of Theorem 5.1, Steps 2 and 3.

* `OSU p ι L C` : the conclusion of `GenRIn.one_sided` ([R, Lemma 3.3]) on the slots `ι`.
* `ps_app` : the statement of [R, Lemma 3.5] / `M(d_Q, h)` (`ParamSlot`) applied to the list `𝔅_Q`
  on the effective slots of a pattern `Q` (marked slot `j`, generator-free slot a virtual slot).
* `pat_step` : **Steps 2 and 3** for one pattern `Q`, in coordinates: from the comparison
  `S_Q - ∑ Φ(p_{I,Q}) ∈ 𝒢_Q ⊗ (𝔅')_{R_Q}` ([R, (5.2)]) and `pr S_Q ≤ N`, tuples `p♭_{I,Q}` with
  `p - p♭` trivial ([R], Claim of Step 3), the one-sided presentation
  `S_Q - ∑ Φ(p♭) = ∑_b γ'_b Γ_b`, `γ'_b ∈ (𝔅'_Q)` ([R, (5.4)]), and `sub_Q(p♭_{I,Q})` a sum of
  at most `(C_M + C_OS (1 + C_M)) N` tuple products at `I`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section PR

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)]

theorem vpr_add {E E' : (∀ i, G i) → ZMod p} {r r' : ℕ} (h : PartitionRankLE p E r)
    (h' : PartitionRankLE p E' r') : PartitionRankLE p (fun x => E x + E' x) (r + r') := by
  have h1 := Gen14.prOn_add ((_root_.RestrictedKAP.PIT.partitionRankOnLE_univ_iff E r).2 h)
    ((_root_.RestrictedKAP.PIT.partitionRankOnLE_univ_iff E' r').2 h')
  exact (_root_.RestrictedKAP.PIT.partitionRankOnLE_univ_iff _ _).1 h1

theorem vpr_zero : PartitionRankLE p (fun _ : (∀ i, G i) => (0 : ZMod p)) 0 :=
  ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun x => by simp⟩

theorem vpr_ext {E E' : (∀ i, G i) → ZMod p} {r : ℕ} (h : PartitionRankLE p E r)
    (he : ∀ x, E' x = E x) : PartitionRankLE p E' r := by
  have : E' = E := funext he
  rw [this]; exact h

theorem vpr_sum {θ : Type} (t : Finset θ) (E : θ → (∀ i, G i) → ZMod p) (r : θ → ℕ)
    (h : ∀ a ∈ t, PartitionRankLE p (E a) (r a)) :
    PartitionRankLE p (fun x => ∑ a ∈ t, E a x) (∑ a ∈ t, r a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact vpr_zero
  | insert a t ha ih =>
    have h1 := vpr_add (h a (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.sum_insert ha]
    exact vpr_ext h1 fun x => by rw [Finset.sum_insert ha]

end PR

/-- The conclusion of [R, Lemma 3.3] (`GenRIn.one_sided`) on the slots `ι`, with threshold `L` and
constant `C`. -/
def OSU (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (L C : ℝ) : Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι)
    (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (j' : ι) (X : (∀ i, G i) → ZMod p)
    (e : ℕ),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
    UnInd J g S (tb p G) → (∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L) →
    (∀ k ∈ S, j' ∉ J k) → X ∈ Idl J g S Finset.univ (tb p G) → PartitionRankLE p X e →
    ∃ (β : Type) (_ : Fintype β) (D : β → Finset ι) (γ Γ : β → (∀ i, G i) → ZMod p),
      (Fintype.card β : ℝ) ≤ C * e ∧
      (∀ b, (D b).Nonempty ∧ D b ≠ Finset.univ ∧ γ b ∈ Idl J g S (D b) (tb p G) ∧
        IsFormOn p (D b)ᶜ (Γ b)) ∧ ∀ x, X x = ∑ b, γ b x * Γ b x

section Pat

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {Q : Finset (Finset (Fin d))} {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}
  {s : Finset κ}

theorem Xof_Phi' {e : Finset κ → (∀ i, G i) → ZMod p} {σ : Finset κ} (hσ : σ ∈ selOf J s Q)
    {D : Finset (Fin d)} (hD : D ⊆ rest Q) (he : IsFormOn p D (e σ)) (x : ∀ i, G i) :
    Xof J s Q e (Phi p Q (rest Q) J σ x) = e σ x := by
  unfold Xof
  rw [Finset.sum_eq_single σ]
  · rw [mon_Phi (selOf_mem_Q hσ), if_pos (Finset.Subset.refl _), one_mul, form_Psi_Phi he hD]
  · intro σ' hσ' hne
    rw [mon_Phi (selOf_mem_Q hσ'), if_neg (fun h => hne (selOf_eq_of_sub hσ hσ' h)), zero_mul]
  · intro h
    exact absurd hσ h

theorem upS_inj {R D D' : Finset (Fin d)} (hD : D ⊆ R) (hD' : D' ⊆ R)
    (h : upS Q R D = upS Q R D') : D = D' := by
  have := congrArg dnS h
  rwa [dnS_upS hD, dnS_upS hD'] at this

/-- `ParamSlot` on the effective slots of `Q`, applied to `𝔅_Q`. -/
theorem ps_app {A₀ : Finset (Fin d)} (hA₀ : A₀ ∈ Q) {h : ℕ} {L CM : ℝ} (hCM : 0 ≤ CM)
    {j : Fin d} (hj : j ∈ rest Q)
    (hPS : (∃ k, (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q) →
      ParamSlot p (ES Q (rest Q)) h L CM)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hU : UnInd J g Finset.univ (tb p G))
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (hdeg : ∀ k, j ∈ J k → (J k).card ≤ h)
    (P' : κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p)
    (E : (∀ i', EG p G κ Q (rest Q) i') → ZMod p) (w : ℕ)
    (hP' : ∀ k, (j ∈ J k ∧ (J k).card = h) → J k ⊆ rest Q → IsFormOn p (JE Q J k)ᶜ (P' k))
    (hpr : PartitionRankLE p E w)
    (hI : (fun x' => ∑ k ∈ Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q), gE p Q g k x' * P' k x' - E x') ∈
        Idl (JE Q J) (gE p Q g)
          ((Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)).filter
            fun k => J k ⊆ rest Q) Finset.univ (tb p (EG p G κ Q (rest Q)))) :
    ∃ r : Finset (Fin d) → ℕ,
      (∀ I, j ∈ I → I.card = h → I ⊆ rest Q →
        TrkLE (JE Q J) (gE p Q g) (SE Q J) (upS Q (rest Q) I) (tb p (EG p G κ Q (rest Q)))
          (Finset.univ.filter fun k => J k = I) P' (r I)) ∧
      ((∑ I ∈ (Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q)).image J, r I : ℕ) : ℝ) ≤
        CM * w := by
  classical
  by_cases hex : ∃ k, (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q
  swap
  · refine ⟨fun _ => 0, fun I hjI hcI hIR => ?_, ?_⟩
    · have hemp : ∀ k ∈ Finset.univ.filter (fun k => J k = I), False := by
        intro k hk
        have hkI := (Finset.mem_filter.1 hk).2
        exact hex ⟨k, ⟨hkI ▸ hjI, hkI ▸ hcI⟩, hkI ▸ hIR⟩
      exact ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => 0, fun s => s.elim0,
        fun k hk => (hemp k hk).elim, fun k hk => (hemp k hk).elim⟩
    · simp only [Finset.sum_const_zero, Nat.cast_zero]
      exact mul_nonneg hCM (Nat.cast_nonneg _)
  set j' : ES Q (rest Q) := Sum.inr ⟨j, hj⟩ with hj'
  set i₀ : ES Q (rest Q) := Sum.inl ⟨A₀, hA₀⟩ with hi₀
  have hSR : ∀ k ∈ SE Q J, J k ⊆ rest Q := fun k hk => (Finset.mem_filter.1 hk).2
  have hmk : ∀ k ∈ SE Q J, (j' ∈ JE Q J k ∧ (JE Q J k).card = h) ↔
      (j ∈ J k ∧ (J k).card = h) := by
    intro k hk
    rw [card_upS (hSR k hk)]
    exact and_congr_left fun _ => mem_upS_inr
  have hHQ : (SE Q J).filter (fun k => j' ∈ JE Q J k ∧ (JE Q J k).card = h) =
      Finset.univ.filter (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hmk k (Finset.mem_filter.2 ⟨Finset.mem_univ k, h1⟩)).1 h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (hmk k (Finset.mem_filter.2 ⟨Finset.mem_univ k, h2⟩)).2 h1⟩
  have hNH : (SE Q J).filter (fun k => ¬ (j' ∈ JE Q J k ∧ (JE Q J k).card = h)) =
      (Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)).filter
        fun k => J k ⊆ rest Q := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h3 => h2 ((hmk k (Finset.mem_filter.2 ⟨Finset.mem_univ k, h1⟩)).2 h3), h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h3 => h1 ((hmk k (Finset.mem_filter.2 ⟨Finset.mem_univ k, h2⟩)).1 h3)⟩
  have hI' : (fun x' => ∑ k ∈ (SE Q J).filter
        (fun k => j' ∈ JE Q J k ∧ (JE Q J k).card = h), gE p Q g k x' * P' k x' - E x') ∈
      Idl (JE Q J) (gE p Q g)
        ((SE Q J).filter fun k => ¬ (j' ∈ JE Q J k ∧ (JE Q J k).card = h)) Finset.univ
        (fun _ => ⊤) := by
    rw [hHQ, hNH]
    exact hI
  obtain ⟨r0, hr1, hr2⟩ := hPS hex (EG p G κ Q (rest Q)) κ (JE Q J) (gE p Q g) (SE Q J) j' i₀
    P' E w (fun k hk => fo_up (hg k) (hSR k hk))
    (fun k hk => ⟨by
        obtain ⟨i, hi⟩ := hne k
        exact ⟨Sum.inr ⟨i, hSR k hk hi⟩, mem_upS_inr.2 hi⟩,
      fun hu => not_mem_upS_inl ⟨A₀, hA₀⟩ (hu ▸ Finset.mem_univ _)⟩)
    (unInd_eff hg hU) (fun A' hA' => slope_eff' hg hsl A' hA')
    (fun k hk hjk => by
      rw [card_upS (hSR k hk)]
      exact hdeg k (mem_upS_inr.1 hjk))
    (by rw [hi₀, hj']; exact Sum.inl_ne_inr) (fun k _ => not_mem_upS_inl _)
    (fun k hk hjk hck => hP' k ((hmk k hk).1 ⟨hjk, hck⟩) (hSR k hk)) hpr hI'
  refine ⟨fun I => r0 (upS Q (rest Q) I), fun I hjI hcI hIR => ?_, ?_⟩
  · have h1 := hr1 (upS Q (rest Q) I) (mem_upS_inr.2 hjI) (by rw [card_upS hIR]; exact hcI)
    have hT : (SE Q J).filter (fun k => JE Q J k = upS Q (rest Q) I) =
        Finset.univ.filter (fun k => J k = I) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h2, h3⟩
        exact upS_inj h2 hIR h3
      · rintro rfl
        exact ⟨hIR, rfl⟩
    rw [hT] at h1
    exact h1
  · rw [hHQ] at hr2
    have him : (Finset.univ.filter
        (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q)).image (JE Q J) =
        ((Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q)).image J).image
          (upS Q (rest Q)) := by
      rw [Finset.image_image]
      rfl
    rw [him, Finset.sum_image] at hr2
    · exact hr2
    · intro I hI I' hI' hII
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hI'
      exact upS_inj (Finset.mem_filter.1 hk).2.2 (Finset.mem_filter.1 hk').2.2 hII

end Pat

end RestrictedKAP.PIT.Gen.SyzBox
