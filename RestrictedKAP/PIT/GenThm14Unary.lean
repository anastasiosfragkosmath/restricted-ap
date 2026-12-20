module

public import RestrictedKAP.PIT.GenThm14TopMain

/-!
# Theorem 1.4 at general arity: reduction to unary-free lists ([G, Proposition 3.6])

Reference: [G] = `thm14_general.tex`, Lemma 3.2(b), Lemma 3.4(c), Proposition 3.6.

* `MFull p ι h C ϑ` : the statement `M(d, h)` of [G, Theorem 2.2] on the slots `ι`: proper lists
  (unaries allowed), slopes on the whole spaces, a box `Y`.
* `relLE_unary` : [G, Lemma 3.2(b)], the direction used: relative rank on the kernel of the
  unaries bounds the relative rank on the whole space.
* `mfull_of_mat` : **[G, Proposition 3.6]**: `M_{d-1}(d, h)` implies `M(d, h)`, same constants.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_inf_self cdim_mono_left)

/-- **`M(d, h)`** on the slots `ι` ([G, Theorem 2.2]): proper active list (unaries allowed), slopes
`≥ Lsl A ≥ ϑ` on the whole spaces, a box `Y`, a relation `∑_{k ∈ S} g_k a_k = E` on `Y`. -/
def MFull (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (h : ℕ) (C ϑ : ℝ) :
    Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (Y : Bx p G) (Lsl : Finset ι → ℝ) (j : ι) (a : κ → (∀ i, G i) → ZMod p)
    (E : (∀ i, G i) → ZMod p) (w : ℕ),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
    (∀ A, ϑ ≤ Lsl A) → (∀ A, 2 ≤ A.card → Slope J g S A (fun _ => ⊤) (Lsl A)) →
    (∀ k ∈ S, j ∈ J k → (J k).card ≤ h) → (∀ k ∈ S, IsFormOn p (J k)ᶜ (a k)) →
    PartitionRankLE p E w → (∀ x, OnS Finset.univ Y x → ∑ k ∈ S, g k x * a k x = E x) →
    ∃ r : Finset ι → ℕ,
      (∀ I, j ∈ I → I.card = h → TrkLE J g S I Y (S.filter fun k => J k = I) a (r I)) ∧
      ((∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, r I : ℕ) : ℝ) ≤
        C * (w + (∑ i, cdim (⊤ : Submodule (ZMod p) (G i)) (Y i) : ℕ) * sig J S Lsl)

section Unary

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S S' : Finset κ} {A : Finset ι}

/-- A combination of the unary generators with forms on the other slots lies in the ideal. -/
theorem idl_unary {Z : Bx p G} (un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hun : ∀ i k (x : ∀ i, G i), un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0)
    (hS' : ∀ i ∈ A, ∀ k, k ∈ S → J k = {i} → k ∈ S')
    (γ : ∀ i, κ → (∀ i, G i) → ZMod p) (hγ : ∀ i ∈ A, ∀ k, IsFormOn p (A \ {i}) (γ i k)) :
    (fun x => ∑ i ∈ A, ∑ k, un i (x i) k * γ i k x) ∈ Idl J g S' A Z := by
  classical
  refine idl_of_finset
    ((A ×ˢ (Finset.univ : Finset κ)).filter (fun q => q.2 ∈ S ∧ J q.2 = {q.1})) Prod.snd
    (fun q => γ q.1 q.2) (fun q hq => ?_) (fun x _ => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
    have hi : q.1 ∈ A := (Finset.mem_product.1 h1).1
    refine ⟨hS' q.1 hi q.2 h2 h3, ?_, ?_⟩
    · rw [h3]
      exact Finset.singleton_subset_iff.2 hi
    · rw [h3]
      exact hγ q.1 hi q.2
  · rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hun]
    split_ifs <;> simp

variable [∀ i, Fintype (G i)]

/-- **[G, Lemma 3.2(b)]** (the direction "`≤`"): relative rank `≤ r` of a form on `A`, `|A| ≥ 2`,
for the sublist `Sn` on the kernel of the unaries of `S`, gives relative rank `≤ r` for `S` on
the whole space. -/
theorem relLE_unary (hSn : S' ⊆ S) (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hun : ∀ i k (x : ∀ i, G i), un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0)
    (hA : 2 ≤ A.card) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p A α) {r : ℕ}
    (h : RelLE J g S' A (fun i => LinearMap.ker (un i)) α r) :
    RelLE J g S A (fun _ => ⊤) α r := by
  classical
  obtain ⟨β, ε, hβ, hε, he⟩ := h
  have hg' : ∀ k ∈ S'.filter (fun k => J k ⊂ A), IsFormOn p (J k) (g k) := fun k hk =>
    hg k (hSn (Finset.mem_filter.1 hk).1)
  obtain ⟨β', hβ'f, hβ'i, hβ'e⟩ := idl_form hg' hβ
  have hf : IsFormOn p A (fun x => α x - β' x - ε x) := fo_sub (fo_sub hα hβ'f) (prOn_form hε)
  obtain ⟨γ, hγ, hfx⟩ := decomp_box un (fun _ => ⊤) hf (fun x hx => by
    have hK : OnS A (fun i => LinearMap.ker (un i)) x := fun i hi => (hx i hi).2
    beta_reduce
    rw [he x hK, hβ'e x hK]; ring)
  have hlow : ∀ i ∈ A, ∀ k, k ∈ S → J k = {i} → k ∈ S.filter (fun k => J k ⊂ A) := by
    intro i hi k hk hJ
    refine Finset.mem_filter.2 ⟨hk, ?_⟩
    rw [hJ]
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hi, fun h => ?_⟩
    rw [← h] at hA
    simp at hA
  refine ⟨fun x => β' x + ∑ i ∈ A, ∑ k, un i (x i) k * γ i k x, ε,
    idl_add (idl_mono (fun k hk _ => ?_) (fun _ => le_rfl) (hβ'i (fun _ => ⊤)))
      (idl_unary un hun hlow γ hγ), hε, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨hSn h1, h2⟩
  · have := hfx x (fun i _ => Submodule.mem_top)
    beta_reduce at this ⊢
    rw [← this]; ring

end Unary

section Prop36

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **[G, Proposition 3.6].**  `M_{d-1}(d, h)` implies `M(d, h)`, with the same constant and
threshold (`h ≥ 2`). -/
theorem mfull_of_mat {h : ℕ} (h2 : 2 ≤ h) {C ϑ : ℝ} (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ)
    (hM : MAt p ι (Fintype.card ι - 1) h C ϑ) : MFull p ι h C ϑ := by
  classical
  intro G _ _ _ κ _ J g S Y Lsl j a E w hg hprop hL hsl hmark ha hE hrel
  have hL0 : ∀ A, 0 ≤ Lsl A := fun A => hϑ.trans (hL A)
  have hunf : ∀ i k, k ∈ S ∧ J k = {i} → IsFormOn p {i} (g k) := fun i k hk =>
    hk.2 ▸ hg k hk.1
  set un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p) := fun i =>
    LinearMap.pi fun k => if hk : k ∈ S ∧ J k = {i} then slotL (hunf i k hk) else 0 with hund
  have hun : ∀ i k (x : ∀ i, G i),
      un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0 := by
    intro i k x
    simp only [hund, LinearMap.pi_apply]
    by_cases hk : k ∈ S ∧ J k = {i}
    · rw [dif_pos hk, if_pos hk]
      exact slotL_eq _ x
    · rw [dif_neg hk, if_neg hk]
      rfl
  set U : Bx p G := fun i => LinearMap.ker (un i) with hU
  set Sn := S.filter (fun k => 2 ≤ (J k).card) with hSn
  have hSnS : Sn ⊆ S := Finset.filter_subset _ _
  set Y0 : Bx p G := fun i => Y i ⊓ U i with hY0
  have hY0Y : ∀ i, Y0 i ≤ Y i := fun i => inf_le_left
  have hY0U : ∀ i, Y0 i ≤ U i := fun i => inf_le_right
  have hsz : ∀ k ∈ Sn, 2 ≤ (J k).card ∧ (J k).card ≤ Fintype.card ι - 1 := by
    intro k hk
    obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hk
    refine ⟨h3, ?_⟩
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hprop k h1).2)
    rw [Finset.card_univ] at this
    omega
  have hgU : ∀ k ∈ S, k ∉ Sn → ∀ x, OnS Finset.univ U x → g k x = 0 := by
    intro k hk hkn x hx
    have h1 : (J k).card = 1 := by
      have h3 : ¬ 2 ≤ (J k).card := fun h3 => hkn (Finset.mem_filter.2 ⟨hk, h3⟩)
      have := Finset.card_pos.2 (hprop k hk).1
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    have h3 := hun i k x
    rw [if_pos ⟨hk, hi⟩] at h3
    rw [← h3]
    have : un i (x i) = 0 := hx i (Finset.mem_univ _)
    rw [this]
    rfl
  have hslU : ∀ A, 2 ≤ A.card → Slope J g Sn A U (Lsl A) := by
    intro A hA W hW hpos
    obtain ⟨c, hc, hr⟩ := hsl A hA W
      (fun c hc k hk => hW c hc k fun hk' => hk ⟨hSnS hk'.1, hk'.2⟩) hpos
    refine ⟨c, hc, fun r hrel => hr r ?_⟩
    have hlab : IsFormOn p A (fun x => ∑ k ∈ Sn, c k * g k x) :=
      fo_label (fun k hk => hg k (hSnS hk)) (hW c hc)
    refine (relLE_unary hSnS hg un hun hA hlab hrel).congr fun x _ => ?_
    refine (Finset.sum_subset hSnS fun k _ hk' => ?_).symm
    rw [hW c hc k fun h => hk' h.1, zero_mul]
  have hrel0 : ∀ x, OnS Finset.univ Y0 x → ∑ k ∈ Sn, g k x * a k x = E x := by
    intro x hx
    rw [← hrel x (hx.mono (Finset.Subset.refl _) hY0Y)]
    refine Finset.sum_subset hSnS fun k hk hkn => ?_
    rw [hgU k hk hkn x (hx.mono (Finset.Subset.refl _) hY0U), zero_mul]
  obtain ⟨r, hr, hN⟩ := hM G κ J g Sn U Y0 Lsl j a E w (fun k hk => hg k (hSnS hk)) hsz hL hslU
    hY0U (fun k hk => hmark k (hSnS hk)) (fun k hk => ha k (hSnS hk)) hE hrel0
  refine ⟨r, fun I hjI hIc => ?_, ?_⟩
  · -- [G, Lemma 3.4(c),(d)]
    have hTT : S.filter (fun k => J k = I) ⊆ Sn.filter (fun k => J k = I) := by
      intro k hk
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, by rw [h3, hIc]; exact h2⟩, h3⟩
    have h1 := (hr I hjI hIc).mono hSnS hTT (fun i => le_rfl) le_rfl
    obtain ⟨r0, h0, Cc, b, γ, Q, f, hCc, hQ, hf, hP⟩ :=
      trk_lift_aux (Y := Y) hg (fun k hk => by
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
        exact h4 ▸ ha k h3) un (fun i y hy h0 => Submodule.mem_inf.2 ⟨hy, LinearMap.mem_ker.2 h0⟩) h1
    refine ⟨r0, h0, Cc, b, γ,
      fun k x => Q k x + ∑ i ∈ Iᶜ, ∑ t, un i (x i) t * f k i t x, hCc, fun k hk => ?_,
      fun k hk x hx => ?_⟩
    · exact idl_add (hQ k hk) (idl_unary un hun (fun _ _ k hk _ => hk) (f k) (hf k))
    · rw [hP k hk x hx]; ring
  · have hset : Sn.filter (fun k => j ∈ J k ∧ (J k).card = h) =
        S.filter (fun k => j ∈ J k ∧ (J k).card = h) := by
      ext k
      simp only [Finset.mem_filter, hSn]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, by rw [h3.2]; exact h2⟩, h3⟩
    rw [hset] at hN
    refine hN.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have h1 : ((∑ i, cdim (U i) (Y0 i) : ℕ) : ℝ) ≤
        ((∑ i, cdim (⊤ : Submodule (ZMod p) (G i)) (Y i) : ℕ) : ℝ) := by
      have : ∑ i, cdim (U i) (Y0 i) ≤ ∑ i, cdim (⊤ : Submodule (ZMod p) (G i)) (Y i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have e : cdim (U i) (Y0 i) = cdim (U i) (Y i) := cdim_inf_self _ _
        rw [e]
        exact cdim_mono_left le_top _
      exact_mod_cast this
    have h3 := sig_mono J hSnS hL0
    have h4 := sig_nonneg J Sn hL0
    have h5 : (0 : ℝ) ≤ ((∑ i, cdim (⊤ : Submodule (ZMod p) (G i)) (Y i) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have := mul_le_mul h1 h3 h4 h5
    linarith

end Prop36

end RestrictedKAP.PIT.Gen14
