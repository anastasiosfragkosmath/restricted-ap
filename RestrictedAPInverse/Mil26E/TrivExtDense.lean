module

public import RestrictedAPInverse.Mil26E.TrivExtDenseMain

/-!
# [Mil26] §3: `trivialextensionsverydense`

The lemma `trivialextensionsverydense` and its steps `induction-extension-construction`, `well-definedness`,
`multilinearity-lower-directions`, proved in a corrected form:

* `TED.uniq_sparse` / `TED.uniq_sparse_full` (`TrivExtDenseU.lean`, `TrivExtDenseMain.lean`): Lemma U (strong uniqueness);
* `TED.chain` (`TrivExtDenseBasic.lean`): Lemma Ch; `TED.SH.rel` (`TrivExtDenseRel.lean`): Lemma Rel;
* `TED.SH.exists_phi` (`TrivExtDenseRel.lean`): the definition of `Φ` and its multilinearity;
* `TED.te_exists` (`TrivExtDenseMain.lean`): the induction and the constants;
* `trivialextensionsverydense` (this file): the statement for the full product with the unique extension.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Classical in
/-- **`trivialextensionsverydense`** ([Mil26] L761-L765, proof L806-L826), in a corrected form.

Let `V = {β = 0} ⊆ G_{[k]}` be a multilinear variety of codimension at most `r` (`β` a homogeneous mixed-linear map
with `r` components, `k = |ι|`), `A ⊆ V` with `|V ∖ A| ≤ ε|G_{[k]}|` and `ε ≤ p^{-C(r+1)}`. There is `A' ⊆ A`, depending
on `A` only (`β`, `ε`), with `|V ∖ A'| ≤ ε^a|G_{[k]}|`, such that every multilinear `φ : A → H` has a multilinear
extension `Φ : V → H` with `Φ = φ` on `A'`; `Φ` is unique in the following sense: every multilinear `Ψ` on `V`
that agrees with `φ` on `A'` equals `Φ` on `V` (for the strong form, for arbitrary `Ψ` that agree with `Φ` off at most
`2^{-k-1}p^{-kr}|G_{[k]}|` points of `V`, see `TED.uniq_sparse_full`).

Readings (deviations from the printed statement):`ε^{Ω(1)}` is `ε^a` with `a ∈ (0, 1/2]`; the
constants `C, a` depend on `k` (that is, on `ι`) only and precede `p`, the spaces and the map; "multilinear variety" is the
variety of a homogeneous mixed-linear map; the set `A'` bounded in the conclusion is `A'` (the printed `|V ∖ A|` is a misprint);
the carriers are `Type` (`ι`, `G i`, `H`) and `H` is a group (no `F_p`-structure is needed: the route does not use
`triviallinearextension`, the base case of the induction being `k = 0`); `φ` is a map on the whole product of which only
the values on `A` matter. -/
theorem trivialextensionsverydense (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous →
        ∀ ε : ℝ, 0 < ε → ε ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ →
        ∀ A : Finset (∀ i, G i), (∀ x ∈ A, x ∈ β.zeroSet) →
        ((univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ A).card : ℝ) ≤ ε * Fintype.card (∀ i, G i) →
        ∃ A' : Finset (∀ i, G i), A' ⊆ A ∧
          ((univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ A').card : ℝ) ≤ ε ^ a * Fintype.card (∀ i, G i) ∧
          ∀ φ : (∀ i, G i) → H, IsMultilinearOn (A : Set (∀ i, G i)) φ →
            ∃ Φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Φ ∧ (∀ x ∈ A', Φ x = φ x) ∧
              ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Ψ → (∀ x ∈ A', Ψ x = φ x) →
                ∀ x ∈ β.zeroSet, Ψ x = Φ x := by
  obtain ⟨C₀, a, ha0, ha1, hTE⟩ := TED.te_exists.{0, 0, 0} ι (Fintype.card ι)
  refine ⟨C₀ + ⌈((2 * Fintype.card ι + 1 : ℕ) : ℝ) / a⌉₊, a, ha0, ha1, ?_⟩
  intro p _ G _ _ _ H _ r β hβ ε hε0 hεC A hAV hcard
  set k := Fintype.card ι with hk
  set C : ℕ := C₀ + ⌈((2 * k + 1 : ℕ) : ℝ) / a⌉₊ with hC
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hεC₀ : ε ≤ ((p : ℝ) ^ (C₀ * (r + 1)))⁻¹ := by
    refine hεC.trans ?_
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ (by omega))
  have hCa : ((2 * k + 1 : ℕ) : ℝ) ≤ C * a := by
    have h1 : ((2 * k + 1 : ℕ) : ℝ) / a ≤ ⌈((2 * k + 1 : ℕ) : ℝ) / a⌉₊ := Nat.le_ceil _
    have h2 : ((⌈((2 * k + 1 : ℕ) : ℝ) / a⌉₊ : ℕ) : ℝ) ≤ C := by
      rw [hC]; push_cast; linarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ C₀)]
    have := h1.trans h2
    rwa [div_le_iff₀ ha0] at this
  have hεδ : ε ^ a ≤ TED.deltaU p k r := TED.eps_pow_le_deltaU k C ha0 hε0 r hCa hεC
  have hcyl : ∀ S : Set (∀ i, G i), TED.CylOn Finset.univ S := by
    intro S x y h
    have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  have hcntdiff : ∀ B : Finset (∀ i, G i), TED.cnt (β.zeroSet \ (B : Set (∀ i, G i))) =
      (univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ B).card := by
    intro B
    rw [TED.cnt_eq_card]
    congr 1
    ext x
    simp
  obtain ⟨Ap, hApA, _, hsize, hφ⟩ := hTE Finset.univ Finset.card_univ p G H r β (fun j => Finset.subset_univ _)
    (TED.HomOrZero.of_homogeneous hβ) ε hε0 hεC₀ (A : Set (∀ i, G i)) (fun x hx => hAV x (Finset.mem_coe.1 hx))
    (hcyl _) (by rw [hcntdiff]; exact hcard)
  refine ⟨univ.filter fun x => x ∈ Ap, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_coe.1 (hApA hx)
  · have h1 : TED.cnt (β.zeroSet \ Ap) = (univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ (univ.filter fun x => x ∈ Ap)).card := by
      rw [TED.cnt_eq_card]
      congr 1
      ext x
      simp
    rw [h1] at hsize
    exact hsize
  · intro φ hφm
    have hφd : TED.DepOn Finset.univ φ := fun x y h => by
      have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    obtain ⟨Φ, hΦd, hΦm, hΦe⟩ := hφ φ hφd (by rw [Finset.coe_univ]; exact isMultilinearOnCoords_univ_iff.2 hφm)
    have hΦm' : IsMultilinearOn β.zeroSet Φ := by
      rw [Finset.coe_univ] at hΦm; exact isMultilinearOnCoords_univ_iff.1 hΦm
    refine ⟨Φ, hΦm', fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hΦe x hx
    · intro Ψ hΨ hΨe x hx
      have hD : IsMultilinearOn β.zeroSet (fun y => Ψ y - Φ y) :=
        isMultilinearOnCoords_univ_iff.1 (TED.isMultilinearOnCoords_sub (isMultilinearOnCoords_univ_iff.2 hΨ)
          (isMultilinearOnCoords_univ_iff.2 hΦm'))
      have hsp : ((univ.filter fun y => y ∈ β.zeroSet ∧ (Ψ y - Φ y) ≠ 0).card : ℝ) ≤
          ((2 : ℝ) ^ (Fintype.card ι + 1) * (p : ℝ) ^ (Fintype.card ι * r))⁻¹ * Fintype.card (∀ i, G i) := by
        have hsub : (univ.filter fun y => y ∈ β.zeroSet ∧ (Ψ y - Φ y) ≠ 0) ⊆
            univ.filter fun y => y ∈ β.zeroSet ∧ y ∉ Ap := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, fun hyA => hy.2 ?_⟩
          rw [hΨe y (by simpa using hyA), hΦe y hyA, sub_self]
        have hNn : (0 : ℝ) ≤ Fintype.card (∀ i, G i) := Nat.cast_nonneg _
        calc ((univ.filter fun y => y ∈ β.zeroSet ∧ (Ψ y - Φ y) ≠ 0).card : ℝ) ≤
            ((univ.filter fun y => y ∈ β.zeroSet ∧ y ∉ Ap).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hsub)
          _ = (TED.cnt (β.zeroSet \ Ap) : ℝ) := by
              rw [TED.cnt_eq_card]; congr 2; ext y; simp
          _ ≤ ε ^ a * Fintype.card (∀ i, G i) := hsize
          _ ≤ TED.deltaU p k r * Fintype.card (∀ i, G i) := mul_le_mul_of_nonneg_right hεδ hNn
          _ = _ := by rw [hk]; rfl
      have := TED.uniq_sparse_full β hβ _ hD hsp x hx
      exact sub_eq_zero.1 this

end RestrictedAPInverse.Mil26E
