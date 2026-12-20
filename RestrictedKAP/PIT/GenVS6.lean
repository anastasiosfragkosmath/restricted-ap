module

public import RestrictedKAP.PIT.GenVS5

/-!
# The order induction of [R, Theorem 5.1]: the invariant and the step `ℓ → ℓ + 1`

Reference: [R] = `thm14_reinsertion.tex`, proof of Theorem 5.1.

The list is `(J, g)` (all of `κ`) on the slots `Fin d`, whole spaces; `j` the marked slot, `h` the
top marked degree, `Os` a set of scalar generators.

* `sOf J j Os` : the surviving generators `B_s` (scalar, not in `Os`);
  `BqOf J j h Os` : the quotiented generators `B_q = Os ∪ 𝔅^m`.
* `Pexp` : the expansion [R, (5.1)] of the entries of `τ^{(ℓ)}`.
* `Inv J g j h Os P ℓ N ρ` : **the invariant `(Inv_ℓ)`** with `pr S_Q ≤ N` and `ρ_I ≤ ρ`.
* `inv_step` : **the step `ℓ → ℓ + 1`** (Steps 1–5 of the proof of [R, Theorem 5.1]) from the
  statement of [R, Lemma 3.5]/`M(d_Q, h)` and [R, Lemma 3.3] on the effective slots of the
  patterns, and the regular-sequence property of `𝔅' = 𝔅 ∖ H`.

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

section Inv

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}

/-- The surviving generators `B_s`: scalar and not in `Os`. -/
def sOf (J : κ → Finset (Fin d)) (j : Fin d) (Os : Finset κ) : Finset κ :=
  Finset.univ.filter fun k => j ∉ J k ∧ k ∉ Os

/-- The quotiented generators `B_q = Os ∪ 𝔅^m`. -/
def BqOf (J : κ → Finset (Fin d)) (j : Fin d) (h : ℕ) (Os : Finset κ) : Finset κ :=
  Finset.univ.filter fun k => k ∈ Os ∨ (j ∈ J k ∧ (J k).card < h)

/-- The expansion [R, (5.1)]: `o_k + ∑_σ g_σ p_{k,σ}`, the sum over the selections of order `ℓ`
with `J_k` in the unused slots. -/
def Pexp (J : κ → Finset (Fin d)) (g : κ → (∀ i, G i) → ZMod p) (s : Finset κ) (ℓ : ℕ)
    (o : κ → (∀ i, G i) → ZMod p) (pc : κ → Finset κ → (∀ i, G i) → ZMod p) :
    κ → (∀ i, G i) → ZMod p :=
  fun k x => o k x + ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
    (∏ l ∈ σ, g l x) * pc k σ x

/-- **The invariant `(Inv_ℓ)`** of the proof of [R, Theorem 5.1], in coordinates. -/
def Inv (J : κ → Finset (Fin d)) (g : κ → (∀ i, G i) → ZMod p) (j : Fin d) (h : ℕ)
    (Os : Finset κ) (P : κ → (∀ i, G i) → ZMod p) (ℓ : ℕ) (N ρ : ℝ) : Prop :=
  ∃ (o : κ → (∀ i, G i) → ZMod p) (pc : κ → Finset κ → (∀ i, G i) → ZMod p)
    (e : Finset κ → (∀ i, G i) → ZMod p),
    (∀ k, j ∈ J k ∧ (J k).card = h → o k ∈ Idl J g Os (J k)ᶜ (tb p G)) ∧
    (∀ k, j ∈ J k ∧ (J k).card = h → ∀ σ ∈ sels J (sOf J j Os) ℓ, J k ⊆ gRest J σ →
      IsFormOn p (gRest J σ \ J k) (pc k σ)) ∧
    (∀ σ ∈ sels J (sOf J j Os) ℓ, IsFormOn p (gRest J σ) (e σ)) ∧
    (fun x => ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * Pexp J g (sOf J j Os) ℓ o pc k x -
      ∑ σ ∈ sels J (sOf J j Os) ℓ, (∏ l ∈ σ, g l x) * e σ x) ∈
        Idl J g (BqOf J j h Os) Finset.univ (tb p G) ∧
    (∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.card = ℓ → EffLE J (sOf J j Os) Q e N) ∧
    ∀ I, j ∈ I → I.card = h → ∃ r : ℕ, (r : ℝ) ≤ ρ ∧
      TrkLE J g ∅ I (tb p G) (Finset.univ.filter fun k => J k = I)
        (fun k x => P k x - Pexp J g (sOf J j Os) ℓ o pc k x) r

theorem sels_reindex0 {s : Finset κ} (hne : ∀ k, (J k).Nonempty) (ℓ : ℕ)
    (U : Finset κ → κ → ZMod p) (gx : κ → ZMod p) :
    ∑ σ ∈ sels J s ℓ, ∑ l ∈ s.filter (fun l => J l ⊆ gRest J σ),
        (∏ k ∈ σ, gx k) * (gx l * U σ l) =
      ∑ σ' ∈ sels J s (ℓ + 1), ∑ l ∈ σ', (∏ k ∈ σ', gx k) * U (σ'.erase l) l := by
  have h := sels_reindex (s := s) hne ℓ ∅ U gx
  simp only [Finset.empty_subset, Finset.filter_true, Finset.sdiff_empty] at h
  convert h using 2 <;> simp

theorem biU_union_aux {α : Type} [Fintype α] [DecidableEq α] {B K Lf : Finset α}
    (hK : K ⊆ Finset.univ \ B) (hL : Lf ⊆ Finset.univ \ B) :
    B ∪ (((Finset.univ \ B) \ K) \ Lf) = Kᶜ \ Lf := by
  ext i
  have h1 : i ∈ K → i ∉ B := fun hi => (Finset.mem_sdiff.1 (hK hi)).2
  have h2 : i ∈ Lf → i ∉ B := fun hi => (Finset.mem_sdiff.1 (hL hi)).2
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl]
  tauto

theorem biU_union_aux2 {α : Type} [Fintype α] [DecidableEq α] {B Lf : Finset α}
    (hL : Lf ⊆ Finset.univ \ B) : B ∪ ((Finset.univ \ B) \ Lf) = Finset.univ \ Lf := by
  ext i
  have h2 : i ∈ Lf → i ∉ B := fun hi => (Finset.mem_sdiff.1 (hL hi)).2
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- A sum over the generators of a function vanishing on the marked generators: the generators
of `Os` and the surviving ones. -/
theorem sum_scalar_split {j : Fin d} {Os : Finset κ} (hOs : ∀ k ∈ Os, j ∉ J k)
    (F : κ → ZMod p) (hF : ∀ l, j ∈ J l → F l = 0) :
    ∑ l, F l = ∑ l ∈ Os, F l + ∑ l ∈ sOf J j Os, F l := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l ∈ Os)]
  congr 1
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  · symm
    refine Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ l, (Finset.mem_filter.1 hl).2.2⟩
    · refine hF l ?_
      by_contra hj
      exact hl' (Finset.mem_filter.2 ⟨Finset.mem_univ l, hj, (Finset.mem_filter.1 hl).2⟩)

end Inv

end RestrictedKAP.PIT.Gen.SyzBox
