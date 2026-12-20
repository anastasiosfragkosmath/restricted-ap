module

public import RestrictedKAP.PIT.GenVS9
public import RestrictedKAP.PIT.GenSyzBoxFinal

/-!
# [R, Theorem 5.1] on the slots `Fin d`: general active sets

* `RPU p ι h L b` : the reinsertion bound `R'(d, h)` on the whole spaces with a uniform bound per
  support, for lists whose sublist `𝔅 ∖ H` has the regular-sequence property.
* `unInd_sub`, `trk_of_sub` : restriction of a list to its active set.
* `rpu_fin` : `RPU p (Fin d) h L b` from the statements of [R, Lemma 3.5] (`ParamSlot`) and
  [R, Lemma 3.3] (`OSU`) on the effective slots of the patterns.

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

/-- **`R'(d, h)` on the whole spaces, uniform form**, for lists whose sublist `𝔅 ∖ H` has the
regular-sequence property. -/
def RPU (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (h : ℕ) (L b : ℝ) :
    Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p)
    (S : Finset κ) (j : ι) (Os Bq : Finset κ) (P : κ → (∀ i, G i) → ZMod p)
    (θ : Type) [Fintype θ] (A : θ → Finset ι) (γ Γ : θ → (∀ i, G i) → ZMod p),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
    UnInd J g S (tb p G) → (∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L) →
    (∀ k ∈ S, j ∈ J k → (J k).card ≤ h) →
    (∀ k ∈ Os, k ∈ S ∧ j ∉ J k) →
    (∀ k ∈ Bq, k ∈ S ∧ (k ∈ Os ∨ (j ∈ J k ∧ (J k).card < h))) →
    (∀ k ∈ S, j ∈ J k → (J k).card = h →
      IsFormOn p (J k)ᶜ (P k) ∧ P k ∈ Idl J g S (J k)ᶜ (tb p G)) →
    (∀ a, (A a).Nonempty ∧ A a ≠ Finset.univ ∧ IsFormOn p (A a) (γ a) ∧
      γ a ∈ Idl J g (S.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) (A a) (tb p G) ∧
      IsFormOn p (A a)ᶜ (Γ a)) →
    (fun x => ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * P k x -
        ∑ a, γ a x * Γ a x) ∈
      Idl J g Bq Finset.univ (tb p G) →
    (∀ T, T ⊆ S.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) → T.Nonempty →
      ∃ k ∈ T, Reg J g T k) →
    ∀ I, j ∈ I → I.card = h → ∃ r : ℕ, (r : ℝ) ≤ b * Fintype.card θ ∧
      TrkLE J g Os I (tb p G) (S.filter fun k => J k = I) P r

section Sub

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {S : Finset κ}

theorem sum_sub_filter (S : Finset κ) (R : κ → Prop) [DecidablePred R] (F : κ → ZMod p) :
    ∑ k ∈ (Finset.univ : Finset {k // k ∈ S}).filter (fun k => R k.1), F k.1 =
      ∑ k ∈ S.filter R, F k := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort S]

theorem unInd_sub {Y : Bx p G} (hU : UnInd J g S Y) :
    UnInd (Js J S) (gs g S) Finset.univ Y := by
  classical
  intro i c' hc' h0 k'
  set c : κ → ZMod p := fun k => if hk : k ∈ S then c' ⟨k, hk⟩ else 0 with hc
  have hval : ∀ k' : {k // k ∈ S}, c k'.1 = c' k' := fun k' => by
    rw [hc]; simp only; rw [dif_pos k'.2]
  have := hU i c (fun k hk => by
    by_cases hkS : k ∈ S
    · rw [hc]; simp only; rw [dif_pos hkS]
      exact hc' ⟨k, hkS⟩ fun h' => hk ⟨hkS, h'.2⟩
    · rw [hc]; simp only; rw [dif_neg hkS]) (fun x hx => by
    rw [← h0 x hx, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun k _ => by rw [hval]) k'.1
  rwa [hval] at this

theorem trk_of_sub {Y : Bx p G} {Os : Finset κ} (hOs : Os ⊆ S) {I : Finset ι}
    {T' : Finset {k // k ∈ S}} {T : Finset κ} (hT : ∀ k ∈ T, ∃ hS : k ∈ S, (⟨k, hS⟩ : {k // k ∈ S}) ∈ T')
    {P : κ → (∀ i, G i) → ZMod p} {r : ℕ}
    (h : TrkLE (Js J S) (gs g S) (Os.subtype (· ∈ S)) I Y T' (fun k => P k.1) r) :
    TrkLE J g Os I Y T P r := by
  classical
  obtain ⟨r0, h0, C, b, γ, Q, hC, hQ, hP⟩ := h
  refine ⟨r0, h0, C, fun s k => if hk : k ∈ S then b s ⟨k, hk⟩ else fun _ => 0, γ,
    fun k => if hk : k ∈ S then Q ⟨k, hk⟩ else fun _ => 0, fun s => ?_, fun k hk => ?_,
    fun k hk x hx => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hC s
    refine ⟨h1, h2, fun k => ?_, h4⟩
    by_cases hk : k ∈ S
    · simp only [dif_pos hk]; exact h3 _
    · simp only [dif_neg hk]; exact fo_zero _
  · obtain ⟨hS, hk'⟩ := hT k hk
    simp only [dif_pos hS]
    exact (idl_subtype_iff hOs).1 (hQ _ hk')
  · obtain ⟨hS, hk'⟩ := hT k hk
    have := hP _ hk' x hx
    simp only [dif_pos hS]
    exact this

end Sub

section Fin

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- **`R'(d, h)` on the slots `Fin d`** (uniform form) from the statements of [R, Lemma 3.5] and
[R, Lemma 3.3] on the effective slots of the patterns. -/
theorem rpu_fin {h : ℕ} {L CM COS : ℝ} (hCM : 0 ≤ CM) (hCOS : 0 ≤ COS)
    (hPS : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) →
      (∃ I : Finset (Fin d), I.card = h ∧ I ⊆ rest Q) → ParamSlot p (ES Q (rest Q)) h L CM)
    (hOS : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) →
      OSU p (ES Q (rest Q)) L COS) :
    RPU p (Fin d) h L
      (d * ((Fintype.card (Finset (Finset (Fin d))) : ℝ) * (CM + COS * (1 + CM))) *
        (d * (COS * (1 + CM)) + 1) ^ d) := by
  classical
  intro G _ _ _ κ _ _ J g S j Os Bq P θ _ A γ Γ hg hprop hU hsl hdeg hOs hBq hP hγ hrel hreg
    I hjI hcI
  have hOsS : Os ⊆ S := fun k hk => (hOs k hk).1
  have hBqS : Bq ⊆ S := fun k hk => (hBq k hk).1
  have key := rprime_univ (p := p) (J := Js J S) (g := gs g S) (j := j) (h := h)
    (Os := Os.subtype (· ∈ S)) (P := fun k => P k.1) (A := A) (γ := γ) (Γ := Γ) (L := L)
    hCM hCOS (fun k => hg k.1 k.2) (fun k => (hprop k.1 k.2).1) (unInd_sub hU)
    (fun A hA => slope_sub (hsl A hA)) (fun k hk => hdeg k.1 k.2 hk)
    (fun k hk => (hOs k.1 (Finset.mem_subtype.1 hk)).2)
    (fun T' hT' hne => by
      obtain ⟨k, hk, hR⟩ := hreg (T'.map (Function.Embedding.subtype _))
        (fun k hk => by
          obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hk
          exact Finset.mem_filter.2 ⟨k'.2, (Finset.mem_filter.1 (hT' hk')).2⟩) (hne.map)
      obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hk
      refine ⟨k', hk', fun I hkI b hb hmem => ?_⟩
      have h1 := idl_sub_iff.1 hmem
      rw [Finset.map_erase] at h1
      have h2 := hR I hkI b hb h1
      rw [← Finset.map_erase] at h2
      exact idl_sub_iff.2 h2)
    (fun Q h1 h2 h3 _ h5 => hPS Q h1 h2 h3 (by
      obtain ⟨k, hk, hsub⟩ := h5
      exact ⟨_, hk.2, hsub⟩))
    hOS
    (fun k hk => idl_mono (fun k _ _ => Finset.mem_univ k) (fun _ => le_rfl)
      ((idl_subtype_iff (Finset.Subset.refl S)).2 (hP k.1 k.2 hk.1 hk.2).2))
    (fun a => ⟨(hγ a).2.1, idl_mono (fun k hk _ => by
        have := Finset.mem_subtype.1 hk
        exact Finset.mem_filter.2 ⟨Finset.mem_univ k, (Finset.mem_filter.1 this).2⟩)
      (fun _ => le_rfl) ((idl_subtype_iff (Finset.filter_subset _ S)).2 (hγ a).2.2.2.1),
      (hγ a).2.2.2.2⟩)
    (by
      refine idl_congr (idl_mono (fun k hk _ => ?_) (fun _ => le_rfl)
        ((idl_subtype_iff hBqS).2 hrel)) fun x _ => ?_
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ k, by
          rcases (hBq k.1 (Finset.mem_subtype.1 hk)).2 with h1 | h1
          · exact Or.inl (Finset.mem_subtype.2 h1)
          · exact Or.inr h1⟩
      · beta_reduce
        rw [sum_sub_filter S (fun k => j ∈ J k ∧ (J k).card = h) (fun k => g k x * P k x)])
    I hjI hcI
  obtain ⟨r, hr, ht⟩ := key
  refine ⟨r, ?_, trk_of_sub hOsS (fun k hk => ?_) ht⟩
  · refine hr.trans (le_of_eq ?_)
    ring
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact ⟨h1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩

end Fin

end RestrictedKAP.PIT.Gen.SyzBox
