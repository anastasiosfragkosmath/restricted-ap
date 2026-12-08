module

public import RestrictedAPInverse.Mil26F.Phase3LinDefs
public import RestrictedAPInverse.Mil26E.DichotomyBiased

/-!
# [Mil26] `inductivemlbogstep`, linearization of the varieties: the varieties `V''_x`

The first half of the linearization (arXiv:2609.33733v2/multihom2.tex L1619-L1621): for every `x` and `i ≤ s_x` the form
`(α^str_x)_i - (θ'_j)_x - γ'_j` on `G_I` is biased (conclusion (i) of `mlbogregularization`), so by
`Mil26E.biased_form_vanishing` (the coordinate-free form of `arankprank`) it vanishes
on a multilinear variety whose components are forms on proper nonempty subsets of `I`.

* `exists_Vpp`: given the bias `≥ η₀` of these forms, a variety `V''_x` (one mixed-linear map with `r * Rpp` components, padded
  with zero components, `Rpp ≤ C (1 + log (2/η₀))^A` with `C, A` depending on `k` only), all of whose coordinate sets lie in
  `𝒟 ∖ {I}` (they are proper subsets of `I`; a down-set), each nonempty or the component is `0`, such that on `V''_x` the
  identity `(α^str_x)_i = (θ'_j)_x + γ'_j` holds for `j = j(x,i)`.

The forms `θ'_j, γ'_j` of the regularization live on `G_I` (`∀ i : I, G i`); `Mil26F.extI` extends a form of `G_I` to `G_{[k]}`
by restriction (`isFormOn_extI`).

**Deviation.** `exists_Vpp` assumes `s_x ≤ r` (true for independent `λ_{x,i} ∈ F_p^r`) and does not give a bound in terms of
`η` directly; the bound is in terms of the bias threshold `η₀` (for the regularization, `η₀ = exp(-C₁ (r + log(2/η))^{e₁})`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Pad

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- A mixed-linear map `ζ` with `r₀` components, padded to `n` components by `0` components with empty coordinate set. -/
def padTo {r₀ : ℕ} (ζ : MixedLinearMap p G r₀) (n : ℕ) : MixedLinearMap p G n where
  supp j := if h : (j : ℕ) < r₀ then ζ.supp ⟨j, h⟩ else ∅
  comp j := if h : (j : ℕ) < r₀ then ζ.comp ⟨j, h⟩ else fun _ => 0
  isFormOn j := by
    by_cases h : (j : ℕ) < r₀
    · simpa only [h, ↓reduceDIte] using ζ.isFormOn ⟨j, h⟩
    · simpa only [h, ↓reduceDIte] using Rank.isFormOn_zero (p := p) (G := G) ∅

lemma mem_zeroSet_padTo {r₀ : ℕ} (ζ : MixedLinearMap p G r₀) {n : ℕ} (hn : r₀ ≤ n) (w : ∀ i, G i) :
    w ∈ (padTo ζ n).zeroSet ↔ w ∈ ζ.zeroSet := by
  constructor
  · intro h l
    have := h ⟨l, by omega⟩
    simpa [padTo] using this
  · intro h j
    by_cases hj : (j : ℕ) < r₀
    · simpa [padTo, hj] using h ⟨j, hj⟩
    · simp [padTo, hj]

end Pad

section Ext

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- A form on the sub-product `G_I` (all coordinates), composed with the restriction, is a form on `I`. -/
lemma isFormOn_extI (I : Finset ι) {h : (∀ i : I, G i.1) → ZMod p}
    (hh : IsFormOn p (Finset.univ : Finset I) h) : IsFormOn p I (fun w => h (I.restrict w)) := by
  refine ⟨fun x y hxy => ?_, fun i hi x a b => ?_⟩
  · exact hh.1 _ _ fun j _ => hxy j j.2
  · simp only [restrict_update_of_mem I x hi]
    exact hh.2 ⟨i, hi⟩ (Finset.mem_univ _) _ a b

end Ext

section Vpp

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **The linearization of the varieties in `inductivemlbogstep`, the varieties `V''_x`** ([Mil26] L1619-L1621): see the module
docstring. -/
theorem exists_Vpp (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] (G₀ : Type) [AddCommGroup G₀] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (m r : ℕ) (d : MLBogData p k m r G₀ G), d.I.Nonempty →
        ∀ {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)), (∀ x, s x ≤ r) →
        ∀ {m' : ℕ} (θ' : Fin m' → G₀ → (∀ i : d.I, G i.1) → ZMod p) (γ' : Fin m' → (∀ i : d.I, G i.1) → ZMod p),
        (∀ j x, IsFormOn p (Finset.univ : Finset d.I) (θ' j x)) → (∀ j, IsFormOn p (Finset.univ : Finset d.I) (γ' j)) →
        ∀ η₀ : ℝ, 0 < η₀ → η₀ ≤ 1 →
        (∀ x i, ∃ j, η₀ ≤ (bias p fun u : ∀ i : d.I, G i.1 =>
          comb (d.α x) (lam x i) (sliceI d.I 0 u) - θ' j x u - γ' j u).re) →
        ∃ (Rpp : ℕ) (V'' : G₀ → MixedLinearMap p G (r * Rpp)) (jf : ∀ x, Fin (s x) → Fin m'),
          (Rpp : ℝ) ≤ C * (1 + Real.log (2 / η₀)) ^ A ∧
          (∀ x t, (V'' x).supp t ∈ d.𝒟.erase d.I) ∧
          (∀ x t, ((V'' x).supp t).Nonempty ∨ ∀ w, (V'' x).comp t w = 0) ∧
          ∀ x i, ∀ w ∈ (V'' x).zeroSet, comb (d.α x) (lam x i) w =
            θ' (jf x i) x (d.I.restrict w) + γ' (jf x i) (d.I.restrict w) := by
  obtain ⟨C, A, hC, hA, h⟩ := biased_form_vanishing k
  refine ⟨C, A, hC, hA, ?_⟩
  intro p _ G₀ _ G _ _ _ m r d hI s lam hs m' θ' γ' hθ' hγ' η₀ hη₀ hη₁ hb
  obtain ⟨j₀, hj₀⟩ := hI
  have hL : 0 ≤ Real.log (2 / η₀) := Real.log_nonneg (by rw [le_div_iff₀ hη₀]; linarith)
  have hbase : 0 ≤ C * (1 + Real.log (2 / η₀)) ^ A :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  have key : ∀ x (i : Fin (s x)), ∃ (j : Fin m') (r₀ : ℕ) (ζ : MixedLinearMap p G r₀),
      (r₀ : ℝ) ≤ C * (1 + Real.log (2 / η₀)) ^ A ∧ ζ.IsHomogeneous ∧ (∀ t, ζ.supp t ⊆ d.I.erase j₀) ∧
      ∀ w ∈ ζ.zeroSet, comb (d.α x) (lam x i) w = θ' j x (d.I.restrict w) + γ' j (d.I.restrict w) := by
    intro x i
    obtain ⟨j, hj⟩ := hb x i
    obtain ⟨f, hf⟩ : ∃ f : (∀ i, G i) → ZMod p, f = fun w => comb (d.α x) (lam x i) w -
      θ' j x (d.I.restrict w) - γ' j (d.I.restrict w) := ⟨_, rfl⟩
    obtain ⟨hh, hhd⟩ : ∃ hh : (∀ i : d.I, G i.1) → ZMod p, hh = fun u => comb (d.α x) (lam x i) (sliceI d.I 0 u) -
      θ' j x u - γ' j u := ⟨_, rfl⟩
    have hfI : IsFormOn p d.I f := by
      rw [hf]
      exact Rank.isFormOn_sub (Rank.isFormOn_sub (MLBogData.isFormOn_comb (d := d) x (lam x i))
        (isFormOn_extI d.I (hθ' j x))) (isFormOn_extI d.I (hγ' j))
    have hfe : f = fun w => hh (d.I.restrict w) := by
      rw [hf, hhd]
      funext w
      have : comb (d.α x) (lam x i) w = comb (d.α x) (lam x i) (sliceI d.I 0 (d.I.restrict w)) := by
        refine (MLBogData.isFormOn_comb (d := d) x (lam x i)).1 _ _ fun i' hi' => ?_
        simp [sliceI, hi']
      simp only [this]
    have hbias : η₀ ≤ ‖𝔼 w, ep p (f w)‖ := by
      have h1 : bias p f = bias p hh := by
        rw [hfe]
        exact bias_restrict d.I hh
      have h2 : η₀ ≤ (bias p f).re := by rw [h1, hhd]; exact hj
      exact h2.trans (Complex.re_le_norm (bias p f))
    obtain ⟨r₀, ζ, hr, hhom, hsupp, hzero⟩ := h p G d.I j₀ hj₀ (by
      have := Finset.card_le_univ d.I
      simp at this
      omega) hfI η₀ hη₀ hbias
    refine ⟨j, r₀, ζ, hr, hhom, hsupp, fun w hw => ?_⟩
    have := hzero w hw
    rw [hf] at this
    simp only at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  choose jf r₀ ζ hr hhom hsupp hzero using key
  set Rpp : ℕ := ⌊C * (1 + Real.log (2 / η₀)) ^ A⌋₊ with hRpp
  have hle : ∀ x i, r₀ x i ≤ Rpp := fun x i => Nat.le_floor (hr x i)
  let Z : ∀ x, Fin r → MixedLinearMap p G Rpp := fun x i =>
    if h : (i : ℕ) < s x then padTo (ζ x ⟨i, h⟩) Rpp else padTo MixedLinearMap.empty Rpp
  have hmem : ∀ x (i : Fin r) (w : ∀ i, G i) (h : (i : ℕ) < s x),
      (w ∈ (Z x i).zeroSet ↔ w ∈ (ζ x ⟨i, h⟩).zeroSet) := by
    intro x i w h
    simp only [Z, h, ↓reduceDIte]
    exact mem_zeroSet_padTo _ (hle x _) w
  have hdown : ∀ J ⊆ d.I, J ∈ d.𝒟 := fun J hJ => d.down d.I d.I_mem J hJ
  have hempty : (∅ : Finset (Fin k)) ∈ d.𝒟.erase d.I := by
    refine Finset.mem_erase.2 ⟨?_, hdown _ (Finset.empty_subset _)⟩
    intro h
    exact (Finset.notMem_empty j₀) (h ▸ hj₀)
  have hZ : ∀ x (i : Fin r) (l : Fin Rpp), ((Z x i).supp l ∈ d.𝒟.erase d.I) ∧
      (((Z x i).supp l).Nonempty ∨ ∀ w, (Z x i).comp l w = 0) := by
    intro x i l
    by_cases h : (i : ℕ) < s x
    · by_cases hl : (l : ℕ) < r₀ x ⟨i, h⟩
      · have e : (Z x i).supp l = (ζ x ⟨i, h⟩).supp ⟨l, hl⟩ := by simp [Z, padTo, h, hl]
        rw [e]
        refine ⟨?_, Or.inl (hhom _ _ _)⟩
        have hsub := hsupp x ⟨i, h⟩ ⟨l, hl⟩
        refine Finset.mem_erase.2 ⟨?_, hdown _ (hsub.trans (Finset.erase_subset _ _))⟩
        intro hEq
        have : j₀ ∈ d.I.erase j₀ := hsub (by rw [hEq]; exact hj₀)
        exact Finset.notMem_erase _ _ this
      · have e : (Z x i).supp l = ∅ := by simp [Z, padTo, h, hl]
        exact ⟨e ▸ hempty, Or.inr fun w => by simp [Z, padTo, h, hl]⟩
    · have e : (Z x i).supp l = ∅ := by simp [Z, padTo, h]
      exact ⟨e ▸ hempty, Or.inr fun w => by simp [Z, padTo, h]⟩
  refine ⟨Rpp, fun x => piVar (fun i : Fin r => Z x i), jf, Nat.floor_le hbase, ?_, ?_, ?_⟩
  · intro x t
    exact (hZ x _ _).1
  · intro x t
    exact (hZ x _ _).2
  · intro x i w hw
    have hw' := (zeroSet_piVar (fun i : Fin r => Z x i) w).1 hw ⟨i, lt_of_lt_of_le i.2 (hs x)⟩
    exact hzero x i w ((hmem x ⟨i, lt_of_lt_of_le i.2 (hs x)⟩ w i.2).1 hw')

end Vpp

end RestrictedAPInverse.Mil26F
