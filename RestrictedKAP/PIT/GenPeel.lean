module

public import RestrictedKAP.PIT.GenThm14Bridge

/-!
# `Gen.PeelStmt p d` from Theorem 1.4 at arity `d` ([H, Proposition 4.1])

* `slope_full` : `CommonFactors.HasSlope` gives the slope `Gen14.Slope` on the whole space.
* `slope_ker` : the slope on the box `Y(𝔏)` (kernel of the unaries) for the unary-free sublist.
* `peelStmt_of_core` : `Gen14.CoreStmt p (Fin d) → PeelStmt p d` for `d ≥ 3`.
* `peelStmt_three` : `PeelStmt p 3` (and `peelStmt_le_two`: `d ≤ 2`, vacuous for `d ≤ 2`
  only when the statement is trivially true; see the statement).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply)
open RestrictedKAP.PIT.RanSteps.Three (cdim)

section Slopes

variable {p : ℕ} [Fact p.Prime] {d m : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem pr_coord_cf {ι : Type} [DecidableEq ι] {G' : ι → Type} [∀ i, AddCommGroup (G' i)]
    {I : Finset ι} {E : (∀ i, G' i) → ZMod p} {r : ℕ}
    (h : RestrictedKAP.PIT.PartitionRankOnLE p I E r) :
    RestrictedKAP.PIT.CommonFactors.PartitionRankOnLE p I E r := by
  obtain ⟨r', hr, A, β, γ, hA, hE⟩ := h
  refine ⟨r', hr, A, β, γ, fun s => ?_, hE⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA s
  refine ⟨h2, ?_, h4, h5⟩
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨h1, fun he => ?_⟩
  obtain ⟨i, hi⟩ := h3
  rw [Finset.mem_sdiff] at hi
  exact hi.2 (he ▸ hi.1)

open Classical in
theorem slope_full {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p}
    {A : Finset (Fin d)} {L : ℝ} (h : HasSlope p J φ A L) :
    Gen14.Slope J φ Finset.univ A (fun _ => ⊤) L := by
  intro W hW hpos
  obtain ⟨c, hc, hlt⟩ := h W (fun c hc j hj => by
    by_contra hJ
    exact hj (hW c hc j (fun h' => hJ h'.2))) hpos
  refine ⟨c, hc, fun r hrel => ?_⟩
  by_contra hle
  have hle' : (r : ℝ) ≤ L * (finrank (ZMod p) W : ℝ) := not_lt.1 hle
  refine hlt r hle' ?_
  obtain ⟨β, ε, hβ, hε, he⟩ := hrel
  obtain ⟨ψ, hψ, hβx⟩ := hβ
  have hset : ((Finset.univ : Finset (Fin m)).filter (fun k => J k ⊂ A)).filter
      (fun k => J k ⊆ A) = Finset.univ.filter (fun j => J j ⊂ A) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  refine ⟨ε, pr_coord_cf hε, ψ, fun j hj => hψ j ?_ ?_, fun x => ?_⟩
  · simpa using hj
  · exact (Finset.mem_filter.1 hj).2.1
  · have hx : Gen14.OnS A (fun _ => (⊤ : Submodule (ZMod p) _)) x := fun i _ => Submodule.mem_top
    have h1 := he x hx
    have h2 := hβx x hx
    rw [hset] at h2
    beta_reduce
    rw [← h2]
    linear_combination h1

theorem slope_ker {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) {A : Finset (Fin d)} (hA : 2 ≤ A.card) {L : ℝ}
    (hs : Gen14.Slope J φ Finset.univ A (fun _ => ⊤) L) :
    Gen14.Slope J φ (Finset.univ.filter fun k => 2 ≤ (J k).card) A (yBox J φ) L := by
  classical
  set Sn : Finset (Fin m) := Finset.univ.filter fun k => 2 ≤ (J k).card with hSn
  have hSnS : Sn ⊆ Finset.univ := Finset.subset_univ _
  have hg : ∀ k ∈ (Finset.univ : Finset (Fin m)), IsFormOn p (J k) (φ k) := fun k _ => (hP k).2.2
  have hun : ∀ i k (x : ∀ i, G i), unMap J φ i (x i) k =
      if k ∈ (Finset.univ : Finset (Fin m)) ∧ J k = {i} then φ k x else 0 := by
    intro i k x
    rw [unMap_apply hP]
    simp
  intro W hW hpos
  obtain ⟨c, hc, hr⟩ := hs W
    (fun c hc k hk => hW c hc k fun hk' => hk ⟨Finset.mem_univ _, hk'.2⟩) hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  have hlab : IsFormOn p A (fun x => ∑ k ∈ Sn, c k * φ k x) :=
    Gen14.fo_label (fun k hk => (hP k).2.2) (hW c hc)
  refine (Gen14.relLE_unary hSnS hg (fun i => unMap J φ i) hun hA hlab hrel).congr fun x _ => ?_
  refine (Finset.sum_subset hSnS fun k _ hk' => ?_).symm
  rw [hW c hc k fun h => hk' h.1, zero_mul]

end Slopes


section Main

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- `PeelStmt p d` from the internal peeling `PeelAt` at `m = d - 1`. -/
theorem peelStmt_of_peelAt {d : ℕ} {K ϑ : ℝ} (hK : 0 ≤ K) (hϑ : 0 ≤ ϑ)
    (hpeel : Gen14.PeelAt p (Fin d) (Fintype.card (Fin d) - 1) K ϑ) : PeelStmt p d := by
  refine ⟨max K 1, max ϑ 1, le_max_right _ _, le_max_right _ _, ?_⟩
  intro G _ _ _ m J φ L hL hstrong B hB a E w ha hE hrel
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLϑ : ϑ ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  obtain ⟨hP, hUI, hsl⟩ := hstrong
  set Sn : Finset (Fin m) := Finset.univ.filter fun k => 2 ≤ (J k).card with hSn
  have hslU : ∀ A : Finset (Fin d), 2 ≤ A.card → Gen14.Slope J φ Sn A (yBox J φ) L := by
    intro A hA
    by_cases hAu : A = Finset.univ
    · intro W hW hpos
      exfalso
      obtain ⟨⟨c, hc⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
      have hc0 : c = 0 := funext fun k => hW c hc k (fun h => ?_)
      · exact hne (Subtype.ext hc0)
      · obtain ⟨i, hi⟩ := (hP k).2.1
        rw [h.2, hAu] at hi
        simp at hi
    · exact slope_ker hP hA (slope_full (hsl A hA
        (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hAu⟩)))
  have hsz : ∀ k ∈ Sn, 2 ≤ (J k).card ∧ (J k).card ≤ Fintype.card (Fin d) - 1 := by
    intro k hk
    refine ⟨(Finset.mem_filter.1 hk).2, ?_⟩
    obtain ⟨i, hi⟩ := (hP k).2.1
    have hss : J k ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h => by
      rw [h] at hi; simp at hi
    have := Finset.card_lt_card hss
    rw [Finset.card_univ] at this
    omega
  have hrel0 : ∀ x, Gen14.OnS Finset.univ B x → ∑ k ∈ Sn, φ k x * a k x = E x :=
    fun x hx => hrel x (fun i => hx i (Finset.mem_univ i))
  obtain ⟨r, hr, hN⟩ := hpeel G (Fin m) J φ Sn (yBox J φ) B (fun _ => L) a E w
    (fun k _ => (hP k).2.2) hsz (fun _ => hLϑ) hslU (fun i => hB i) (fun k _ => ha k) hE hrel0
  choose r' hr'le Cc b γ Q hCc hQ hPQ using hr
  have hψ : ∀ (I : Finset (Fin d)) (k : Fin m), ∃ ψ : Fin m → (∀ i, G i) → ZMod p,
      k ∈ Sn.filter (fun k => J k = I) →
      ((∀ l ∈ Sn, J l ⊆ Iᶜ → IsFormOn p (Iᶜ \ J l) (ψ l)) ∧
        ∀ x, Gen14.OnS Iᶜ B x →
          Q I k x = ∑ l ∈ Sn.filter (fun l => J l ⊆ Iᶜ), φ l x * ψ l x) := by
    intro I k
    by_cases hk : k ∈ Sn.filter (fun k => J k = I)
    · obtain ⟨ψ, h1, h2⟩ := hQ I k hk
      exact ⟨ψ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hk⟩
  choose ψ hψ using hψ
  -- the index type of the tuple products
  let σ : Type := Σ I : ↥(Sn.image J), Fin (r' I.1)
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  refine ⟨Fintype.card σ, fun s => (e.symm s).1.1, fun s => Cc (e.symm s).1.1 (e.symm s).2,
    fun s => γ (e.symm s).1.1 (e.symm s).2, fun s k => b (e.symm s).1.1 (e.symm s).2 k,
    fun k l => if k ∈ Sn ∧ l ∈ Sn ∧ J l ⊆ (J k)ᶜ then ψ (J k) k l else fun _ => 0,
    ?_, fun s => ?_, fun k l => ?_, fun k hk x hx => ?_⟩
  · -- the count
    have hcard : Fintype.card σ = ∑ I ∈ Sn.image J, r' I := Gen14.card_sigma_coe _ _
    have h1 : ((Fintype.card σ : ℕ) : ℝ) ≤ ((∑ I ∈ Sn.image J, r I : ℕ) : ℝ) := by
      rw [hcard]
      exact_mod_cast Finset.sum_le_sum fun I _ => hr'le I
    have hcd : (∑ i, cdim (yBox J φ i) (B i) : ℕ) = bcodimIn B (yBox J φ) := rfl
    rw [hcd] at hN
    have hsig : Gen14.sig J Sn (fun _ => L) ≤ 2 ^ d / L := by
      unfold Gen14.sig
      rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (((Sn.image J).filter fun A => 2 ≤ A.card).card : ℝ) ≤ 2 ^ d := by
        have := Finset.card_le_univ ((Sn.image J).filter fun A => 2 ≤ A.card)
        rw [Fintype.card_finset, Fintype.card_fin] at this
        exact_mod_cast this
      calc _ ≤ (2 ^ d : ℝ) * (1 / L) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 2 ^ d / L := by ring
    have hsig0 : 0 ≤ Gen14.sig J Sn (fun _ => L) := Gen14.sig_nonneg _ _ (fun _ => hL0.le)
    have hc0 : (0 : ℝ) ≤ (bcodimIn B (yBox J φ) : ℝ) := Nat.cast_nonneg _
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    have hX : (w : ℝ) + (bcodimIn B (yBox J φ) : ℝ) * Gen14.sig J Sn (fun _ => L) ≤
        w + 2 ^ d * (bcodimIn B (yBox J φ) : ℝ) / L := by
      have := mul_le_mul_of_nonneg_left hsig hc0
      have e2 : (bcodimIn B (yBox J φ) : ℝ) * (2 ^ d / L) =
          2 ^ d * (bcodimIn B (yBox J φ) : ℝ) / L := by ring
      linarith
    have hX0 : 0 ≤ (w : ℝ) + (bcodimIn B (yBox J φ) : ℝ) * Gen14.sig J Sn (fun _ => L) := by
      positivity
    calc ((Fintype.card σ : ℕ) : ℝ) ≤ _ := h1
      _ ≤ _ := hN
      _ ≤ K * (w + 2 ^ d * (bcodimIn B (yBox J φ) : ℝ) / L) :=
          mul_le_mul_of_nonneg_left hX hK
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hX0.trans hX)
  · obtain ⟨h1, h2, h3, h4⟩ := hCc (e.symm s).1.1 (e.symm s).2
    exact ⟨h1, h2, h4, h3⟩
  · by_cases hc : k ∈ Sn ∧ l ∈ Sn ∧ J l ⊆ (J k)ᶜ
    · simp only [hc, and_self, if_true]
      exact (hψ (J k) k (Finset.mem_filter.2 ⟨hc.1, rfl⟩)).1 l hc.2.1 hc.2.2
    · simp only [hc, if_false]
      exact Gen14.fo_zero _
  · have hkS : k ∈ Sn := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    have hmem : J k ∈ Sn.image J := Finset.mem_image_of_mem J hkS
    have hkT : k ∈ Sn.filter (fun k' => J k' = J k) := Finset.mem_filter.2 ⟨hkS, rfl⟩
    have hOn : Gen14.OnS (J k)ᶜ B x := fun i _ => hx i
    have h1 := hPQ (J k) k hkT x hOn
    have h2 := (hψ (J k) k hkT).2 x hOn
    rw [h1, h2]
    congr 1
    · refine Finset.sum_congr ?_ fun l hl => ?_
      · ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSn]
      · have hl' := Finset.mem_filter.1 hl
        have hlS : l ∈ Sn := Finset.mem_filter.2 ⟨Finset.mem_univ _, hl'.2.1⟩
        simp only [hkS, hlS, hl'.2.2, and_self, if_true]
    · symm
      set f : σ → ZMod p := fun q => b q.1.1 q.2 k x * γ q.1.1 q.2 x with hf
      have e1 : ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card σ) => (e.symm s).1.1 = J k),
          b (e.symm s).1.1 (e.symm s).2 k x * γ (e.symm s).1.1 (e.symm s).2 x =
          ∑ q : σ, if q.1.1 = J k then f q else 0 := by
        rw [Finset.sum_filter]
        exact Equiv.sum_comp e.symm (fun q : σ => if q.1.1 = J k then f q else 0)
      rw [e1, Fintype.sum_sigma]
      rw [Fintype.sum_eq_single (⟨J k, hmem⟩ : ↥(Sn.image J))]
      · simp [hf]
      · intro i hi
        have : i.1 ≠ J k := fun h => hi (Subtype.ext h)
        simp [this]


/-- **[H, Proposition 4.1]** from the core statement at arity `d ≥ 3`
([G, Theorem 5.3, Proposition 5.2]). -/
theorem peelStmt_of_core {d : ℕ} (hd : 3 ≤ d) (hcore : Gen14.CoreStmt p (Fin d)) :
    PeelStmt p d := by
  obtain ⟨C, ϑ, hC, hϑ, hM⟩ := hcore
  obtain ⟨C', ϑ', hC', hϑ', hM'⟩ := Gen14.top_degree (by simpa using hd) hC hϑ hM
  obtain ⟨C'', hC'', hpe⟩ := Gen14.peel (m := Fintype.card (Fin d) - 1) hC' (by linarith)
    (fun h h2 hh => hM' h h2 hh)
  exact peelStmt_of_peelAt hC'' (by linarith) hpe

/-- `PeelStmt p 3` for every prime `p`. -/
theorem peelStmt_three : PeelStmt p 3 :=
  peelStmt_of_core le_rfl (Gen14.coreStmt_of_card_le_three (by simp))

end Main

end RestrictedKAP.PIT.Gen
