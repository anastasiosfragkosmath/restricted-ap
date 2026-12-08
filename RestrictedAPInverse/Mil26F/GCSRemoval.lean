module

public import RestrictedAPInverse.Mil26E.GCS
public import RestrictedAPInverse.Mil26E.PassStepIdent
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.GM.PassClaim
public import RestrictedAPInverse.GM.BoxExpansion
public import RestrictedAPInverse.Fourier.Basic

/-!
# [Mil26] §7, the biased structure claim: the Gowers-Cauchy-Schwarz removal step

Generic lemma used in the proof of the failure of (ii) of `mlbogregularization`
(arXiv:2609.33733v2/multihom2.tex L1547-L1559): if `|𝔼 ω(M + A + R)| ≥ η`, where `M + A` is additive in every coordinate of
`I` and `R` is a sum of forms each ignoring some coordinate of `I`, then `‖bias (M + A)‖ ≥ η^{2^{|I|}}`.

* `gcs_removal_pure`: on a product `G_ι`, `‖bias f‖^{2^{|ι|}} ≤ ‖bias N‖` when `f = N + ∑ R_l`, `N` additive in each
  coordinate, each `R_l` independent of some coordinate. Proof: `Mil26E.gowers_cauchy_schwarz` with `f_ι = ω ∘ f` and
  all other `f_J = 1` gives `‖𝔼 ω(f)‖ ≤ ‖𝔼_{x,y} ω(mixedDiff f x y)‖^{2^{-|ι|}}`; `mixedDiff` kills each `R_l`
  (`mixedDiff_eq_zero_of_indep`) and equals `N (x - y)` on `N` (`mixedDiff_of_additive`).
* `gcs_removal_slice`: the same on `G_I` with the coordinates outside `I` frozen at `t` (`sliceI`).
* `gcs_removal_avg`: the Jensen step `𝔼_t ‖bias f_t‖ ≥ η ⟹ 𝔼_t ‖bias N_t‖ ≥ η^{2^{|I|}}`.

Only norms of biases are used (no nonnegativity of the bias of `N` is needed).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E

section Pure

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The removal step on a product: `‖bias f‖^{2^{|ι|}} ≤ ‖bias N‖` for `f = N + ∑_l R_l` with `N` additive in every
coordinate and each `R_l` independent of the coordinate `j_l`. -/
lemma gcs_removal_pure {κ : Type*} [DecidableEq κ] (N : (∀ i, G i) → ZMod p)
    (hN : ∀ (i : ι) (x : ∀ i, G i) (a b : G i),
      N (Function.update x i (a + b)) = N (Function.update x i a) + N (Function.update x i b))
    (s : Finset κ) (R : κ → (∀ i, G i) → ZMod p) (j : κ → ι)
    (hR : ∀ l, ∀ x x' : ∀ i, G i, (∀ i, i ≠ j l → x i = x' i) → R l x = R l x')
    (f : (∀ i, G i) → ZMod p) (hf : ∀ x, f x = N x + ∑ l ∈ s, R l x) :
    ‖𝔼 x, ep p (f x)‖ ^ 2 ^ Fintype.card ι ≤ ‖𝔼 x, ep p (N x)‖ := by
  have hfun : f = fun x => N x + ∑ l ∈ s, R l x := funext hf
  have hmd : ∀ y z, mixedDiff f y z = N (y - z) := by
    intro y z
    rw [hfun]
    refine (mixedDiff_add N (fun x => ∑ l ∈ s, R l x) y z).trans ?_
    rw [mixedDiff_sum, Finset.sum_eq_zero (fun l _ => mixedDiff_eq_zero_of_indep (hR l) y z), add_zero]
    exact mixedDiff_of_additive hN y z
  have h := gowers_cauchy_schwarz (X := G) (fun J x => if J = Finset.univ then ep p (f x) else 1)
    (fun J x y hxy => by
      by_cases hJ : J = Finset.univ
      · subst hJ
        have : x = y := funext fun i => hxy i (Finset.mem_univ i)
        simp [this]
      · simp [hJ])
    (fun J x => by
      by_cases hJ : J = Finset.univ
      · simp [hJ, norm_ep]
      · simp [hJ])
  have hL : ∀ x, ∏ I : Finset ι, (if I = Finset.univ then ep p (f x) else 1) = ep p (f x) := by
    intro x
    rw [Finset.prod_ite_eq' Finset.univ Finset.univ]
    simp
  have hRr : ∀ x y : ∀ i, G i, ∏ I : Finset ι, (starRingEnd ℂ)^[Fintype.card ι - I.card]
      (ep p (f (I.piecewise x y))) =
      ep p (N (x - y)) := by
    intro x y
    simp only [GM.conj_iterate_ep]
    rw [GM.prod_ep, ← hmd x y]
    rfl
  simp only [ite_true, hL, hRr] at h
  have hexp : ∀ x : ∀ i, G i, 𝔼 y : ∀ i, G i, ep p (N (x - y)) = 𝔼 u : ∀ i, G i, ep p (N u) := by
    intro x
    exact Fintype.expect_equiv (Equiv.subLeft x) (fun y => ep p (N (x - y))) (fun u => ep p (N u))
      (fun y => rfl)
  simp only [hexp] at h
  rw [Finset.expect_const Finset.univ_nonempty] at h
  have hN2 : ((1 : ℝ) / 2 ^ Fintype.card ι) = (((2 ^ Fintype.card ι : ℕ) : ℝ))⁻¹ := by simp
  rw [hN2] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h (2 ^ Fintype.card ι)
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity)] at h2

end Pure

section Slice

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The point of `G_ι` with the coordinates in `I` given by `u` and the others frozen at `t`
(the coordinates outside `I` are frozen in the proof of the biased structure claim, [Mil26] L1554-L1559). -/
def sliceI (I : Finset ι) (t : ∀ i, G i) (u : ∀ i : I, G i) : ∀ i, G i :=
  fun i => if h : i ∈ I then u ⟨i, h⟩ else t i

lemma sliceI_update (I : Finset ι) (t : ∀ i, G i) (u : ∀ i : I, G i) (i : I) (a : G i) :
    sliceI I t (Function.update u i a) = Function.update (sliceI I t u) i a := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [sliceI]
  · by_cases hkI : k ∈ I
    · have : (⟨k, hkI⟩ : I) ≠ i := fun h => hk (by rw [← h])
      simp [sliceI, hkI, Function.update_of_ne hk, Function.update_of_ne this]
    · simp [sliceI, hkI, Function.update_of_ne hk]

/-- **The Gowers-Cauchy-Schwarz removal step** of the biased structure claim
(arXiv:2609.33733v2/multihom2.tex L1552-L1556), for a frozen point `t` outside `I`.
`f = N + ∑_l R_l`, where `N` is additive in each coordinate of `I` (the parts of the form depending on all variables
of `I`: `M` and `θ̃', γ̃'`) and each `R_l` ignores some coordinate `j_l ∈ I` (the parts not depending on all of `I`).
Then `‖bias f_t‖^{2^{|I|}} ≤ ‖bias N_t‖`, where `f_t, N_t` are the forms on `G_I` with the outside coordinates frozen. -/
theorem gcs_removal_slice {κ : Type*} [DecidableEq κ] (I : Finset ι) (t : ∀ i, G i)
    (N : (∀ i, G i) → ZMod p)
    (hN : ∀ i ∈ I, ∀ (x : ∀ i, G i) (a b : G i),
      N (Function.update x i (a + b)) = N (Function.update x i a) + N (Function.update x i b))
    (s : Finset κ) (R : κ → (∀ i, G i) → ZMod p) (j : κ → ι) (hj : ∀ l, j l ∈ I)
    (hR : ∀ l, ∀ x x' : ∀ i, G i, (∀ i, i ≠ j l → x i = x' i) → R l x = R l x')
    (f : (∀ i, G i) → ZMod p) (hf : ∀ x, f x = N x + ∑ l ∈ s, R l x) :
    ‖bias p (fun u : ∀ i : I, G i => f (sliceI I t u))‖ ^ 2 ^ I.card ≤
      ‖bias p (fun u : ∀ i : I, G i => N (sliceI I t u))‖ := by
  have h := gcs_removal_pure (p := p) (ι := I) (G := fun i : I => G i)
    (fun u => N (sliceI I t u))
    (fun i u a b => by
      simp only [sliceI_update]
      exact hN i i.2 _ a b)
    s (fun l u => R l (sliceI I t u)) (fun l => ⟨j l, hj l⟩)
    (fun l u u' huu => hR l _ _ (fun i hi => by
      by_cases hiI : i ∈ I
      · simp only [sliceI, hiI, dite_true]
        exact huu ⟨i, hiI⟩ (fun h => hi (by simpa using congrArg Subtype.val h))
      · simp [sliceI, hiI]))
    (fun u => f (sliceI I t u)) (fun u => hf _)
  rw [Fintype.card_coe] at h
  exact h

/-- The averaged form: if `𝔼_t ‖bias f_t‖ ≥ η` then `𝔼_t ‖bias N_t‖ ≥ η^{2^{|I|}}` (Jensen). -/
theorem gcs_removal_avg {κ : Type*} [DecidableEq κ] (I : Finset ι)
    (N : (∀ i, G i) → ZMod p)
    (hN : ∀ i ∈ I, ∀ (x : ∀ i, G i) (a b : G i),
      N (Function.update x i (a + b)) = N (Function.update x i a) + N (Function.update x i b))
    (s : Finset κ) (R : κ → (∀ i, G i) → ZMod p) (j : κ → ι) (hj : ∀ l, j l ∈ I)
    (hR : ∀ l, ∀ x x' : ∀ i, G i, (∀ i, i ≠ j l → x i = x' i) → R l x = R l x')
    (f : (∀ i, G i) → ZMod p) (hf : ∀ x, f x = N x + ∑ l ∈ s, R l x) (η : ℝ) (hη : 0 ≤ η)
    (h : η ≤ 𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : I, G i => f (sliceI I t u))‖) :
    η ^ 2 ^ I.card ≤ 𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : I, G i => N (sliceI I t u))‖ := by
  calc η ^ 2 ^ I.card ≤ (𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : I, G i => f (sliceI I t u))‖) ^ 2 ^ I.card :=
        pow_le_pow_left₀ hη h _
    _ ≤ 𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : I, G i => f (sliceI I t u))‖ ^ 2 ^ I.card :=
        GM.pow_expect_le_expect_pow _ (fun _ => norm_nonneg _) _
    _ ≤ _ := Finset.expect_le_expect fun t _ => gcs_removal_slice I t N hN s R j hj hR f hf

end Slice

end RestrictedAPInverse.Mil26F
