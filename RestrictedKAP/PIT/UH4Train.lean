module

public import RestrictedKAP.PIT.RanThree2Core

/-!
# Training modulo moving ideals ([H, Lemma 9.2])

[H] = `halving_general.tex`.  This is the training lemma used by [U, Corollary 6.2]
(`halving_UH.tex`) for the shift in the native space of a block; no `sorry`.

`Q` is a finite-dimensional space, `𝔐` a family of subspaces ("moving ideals") with a cost
function `b`, containing `⊥` with cost `0` and closed under sums with `b` subadditive;
`U i ≤ Q` (`i ∈ ι`) are subspaces of dimension `≤ R`.  The dimension of the image of `U` in
`Q / W` is `cdim U W`, and `aMin 𝔐 b u U Z` is the least `cdim U (Z ⊔ 𝔪)` over `𝔪 ∈ 𝔐`,
`b 𝔪 ≤ u` (the quantity `a_u(U; Z)` of [H]).

`train_ideals`: for `β > 0` and `D` there are a set `s` of at most `⌈1/β⌉` labels and minimizers
`𝔪_i ∈ 𝔐`, `b 𝔪_i ≤ |s| D`, such that for every choice of `𝔪_{ij} ∈ 𝔐` with `b 𝔪_{ij} ≤ D`:

`∑_{i, j} dim (Ū_i ∩ Ū_j) ≤ β R |ι|²`, the bars denoting the images in `Q / W_{ij}`,
`W_{ij} = Z ⊔ 𝔪_i ⊔ 𝔪_{ij}`, `Z = ∑_{k ∈ s} U_k`.

Here `dim (Ū_i ∩ Ū_j) = dim ((U_i + W) ∩ (U_j + W)) - dim W`; this is the quantity
`𝔤(h, b)` of [U, Proposition 6.1], in the form in which `native_shift` (`UH4Shift.lean`)
consumes it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.RanSteps.Three

section Train

variable {F : Type} [Field F] {Q : Type} [AddCommGroup Q] [Module F Q] [FiniteDimensional F Q]

theorem cdim_add_finrank (X W : Submodule F Q) :
    cdim X W + finrank F W = finrank F ↥(X ⊔ W) := by
  have h1 := cdim_add X W
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X W
  rw [inf_comm] at h1
  omega

/-- `dim (Ū_i ∩ Ū_j)` in `Q / W` through the ranks of `U_i` modulo `W` and modulo `W + U_j`. -/
theorem finrank_inter_add (Ui Uj W : Submodule F Q) :
    finrank F ↥((Ui ⊔ W) ⊓ (Uj ⊔ W)) + cdim Ui (W ⊔ Uj) = cdim Ui W + finrank F W := by
  have e : (Ui ⊔ W) ⊔ (Uj ⊔ W) = Ui ⊔ (W ⊔ Uj) := by
    apply le_antisymm
    · exact sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_right) (le_sup_left.trans le_sup_right))
    · exact sup_le (le_sup_left.trans le_sup_left)
        (sup_le (le_sup_right.trans le_sup_left) (le_sup_left.trans le_sup_right))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Ui ⊔ W) (Uj ⊔ W)
  rw [e] at h1
  have c1 := cdim_add_finrank Ui (W ⊔ Uj)
  have c2 := cdim_add_finrank Ui W
  have c3 : finrank F ↥(Uj ⊔ W) = finrank F ↥(W ⊔ Uj) := by rw [sup_comm]
  omega

/-- The set of the values `cdim U (Z ⊔ 𝔪)`, `𝔪 ∈ 𝔐`, `b 𝔪 ≤ u`. -/
def aSet (𝔐 : Set (Submodule F Q)) (b : Submodule F Q → ℕ) (u : ℕ) (U Z : Submodule F Q) :
    Set ℕ := {n | ∃ m ∈ 𝔐, b m ≤ u ∧ cdim U (Z ⊔ m) = n}

/-- `a_u(U; Z)` of [H, Lemma 9.2]. -/
def aMin (𝔐 : Set (Submodule F Q)) (b : Submodule F Q → ℕ) (u : ℕ) (U Z : Submodule F Q) : ℕ :=
  sInf (aSet 𝔐 b u U Z)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Training modulo moving ideals** ([H, Lemma 9.2]). -/
theorem train_ideals (𝔐 : Set (Submodule F Q)) (b : Submodule F Q → ℕ) (hbot : ⊥ ∈ 𝔐)
    (hb0 : b ⊥ = 0)
    (hsup : ∀ m ∈ 𝔐, ∀ m' ∈ 𝔐, m ⊔ m' ∈ 𝔐 ∧ b (m ⊔ m') ≤ b m + b m')
    (U : ι → Submodule F Q) (R : ℕ) (hR : ∀ i, finrank F (U i) ≤ R) (β : ℝ) (hβ : 0 < β)
    (D : ℕ) :
    ∃ (s : Finset ι) (mh : ι → Submodule F Q), s.card ≤ ⌈1 / β⌉₊ ∧
      (∀ i, mh i ∈ 𝔐 ∧ b (mh i) ≤ s.card * D ∧
        cdim (U i) ((⨆ k ∈ s, U k) ⊔ mh i) = aMin 𝔐 b (s.card * D) (U i) (⨆ k ∈ s, U k)) ∧
      ∀ mm : ι → ι → Submodule F Q, (∀ i j, mm i j ∈ 𝔐 ∧ b (mm i j) ≤ D) →
        ∑ i, ∑ j, (((finrank F ↥((U i ⊔ ((⨆ k ∈ s, U k) ⊔ mh i ⊔ mm i j)) ⊓
            (U j ⊔ ((⨆ k ∈ s, U k) ⊔ mh i ⊔ mm i j))) -
          finrank F ↥((⨆ k ∈ s, U k) ⊔ mh i ⊔ mm i j) : ℕ)) : ℝ) ≤
          β * R * (Fintype.card ι : ℝ) ^ 2 := by
  classical
  set Zs : Finset ι → Submodule F Q := fun s => ⨆ k ∈ s, U k with hZs
  have hne : ∀ (u : ℕ) (X Z : Submodule F Q), (aSet 𝔐 b u X Z).Nonempty := fun u X Z =>
    ⟨_, ⊥, hbot, by rw [hb0]; exact Nat.zero_le _, rfl⟩
  set Φ : Finset ι → ι → ℕ := fun s i => aMin 𝔐 b (s.card * D) (U i) (Zs s) with hΦ
  obtain ⟨s, -, hcard, hsum⟩ := training_gen Φ R ∅ (fun i => by
    have h1 : cdim (U i) (Zs ∅ ⊔ ⊥) ∈ aSet 𝔐 b ((∅ : Finset ι).card * D) (U i) (Zs ∅) :=
      ⟨⊥, hbot, by rw [hb0]; exact Nat.zero_le _, rfl⟩
    exact (Nat.sInf_le h1).trans ((cdim_le_finrank _ _).trans (hR i))) β hβ
  rw [Finset.card_empty, zero_add] at hcard
  have hmin : ∀ i, ∃ m ∈ 𝔐, b m ≤ s.card * D ∧ cdim (U i) (Zs s ⊔ m) = Φ s i := fun i =>
    Nat.sInf_mem (hne (s.card * D) (U i) (Zs s))
  choose mh h1 h2 h3 using hmin
  refine ⟨s, mh, hcard, fun i => ⟨h1 i, h2 i, h3 i⟩, fun mm hmm => ?_⟩
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) hsum
  set W : Submodule F Q := Zs s ⊔ mh i ⊔ mm i j with hW
  have key := finrank_inter_add (U i) (U j) W
  have hWle : finrank F W ≤ finrank F ↥((U i ⊔ W) ⊓ (U j ⊔ W)) :=
    Submodule.finrank_mono (le_inf le_sup_right le_sup_right)
  have ha : cdim (U i) W ≤ Φ s i := by
    rw [← h3 i]
    exact cdim_anti _ le_sup_left
  by_cases hj : j ∈ s
  · have hUj : U j ≤ W :=
      (le_iSup₂ (f := fun k (_ : k ∈ s) => U k) j hj).trans (le_sup_left.trans le_sup_left)
    have e1 : W ⊔ U j = W := sup_eq_left.2 hUj
    rw [e1] at key
    have e2 : insert j s = s := Finset.insert_eq_of_mem hj
    rw [e2, sub_self]
    have : finrank F ↥((U i ⊔ W) ⊓ (U j ⊔ W)) - finrank F W = 0 := by omega
    rw [this]
    simp
  · have hb : Φ (insert j s) i ≤ cdim (U i) (W ⊔ U j) := by
      have hZ : Zs (insert j s) = U j ⊔ Zs s := by
        simp only [hZs]
        exact Finset.iSup_insert j s U
      have hmem : cdim (U i) (Zs (insert j s) ⊔ (mh i ⊔ mm i j)) ∈
          aSet 𝔐 b ((insert j s).card * D) (U i) (Zs (insert j s)) := by
        refine ⟨mh i ⊔ mm i j, (hsup _ (h1 i) _ (hmm i j).1).1, ?_, rfl⟩
        have h4 := (hsup _ (h1 i) _ (hmm i j).1).2
        have h5 := (hmm i j).2
        have h6 := h2 i
        rw [Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
        omega
      have e3 : Zs (insert j s) ⊔ (mh i ⊔ mm i j) = W ⊔ U j := by
        rw [hZ, hW]
        apply le_antisymm
        · exact sup_le (sup_le le_sup_right
            (le_sup_left.trans (le_sup_left.trans le_sup_left)))
            (sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left)
              (le_sup_right.trans le_sup_left))
        · exact sup_le (sup_le (sup_le (le_sup_right.trans le_sup_left)
            (le_sup_left.trans le_sup_right)) (le_sup_right.trans le_sup_right))
            (le_sup_left.trans le_sup_left)
      rw [e3] at hmem
      exact Nat.sInf_le hmem
    have hnat : finrank F ↥((U i ⊔ W) ⊓ (U j ⊔ W)) - finrank F W + Φ (insert j s) i ≤
        Φ s i := by omega
    have hreal : ((finrank F ↥((U i ⊔ W) ⊓ (U j ⊔ W)) - finrank F W : ℕ) : ℝ) +
        (Φ (insert j s) i : ℝ) ≤ (Φ s i : ℝ) := by exact_mod_cast hnat
    linarith

end Train

end RestrictedKAP.PIT.Thm14
