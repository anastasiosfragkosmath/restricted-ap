module

public import RestrictedAPInverse.Extension.OrthoStrong1

/-!
# [MultilinearExtensions] Proposition `orthoStrong`, part 2: the density of `GoodPt`
`goodPt_density`: if `ρ` satisfies the quasirandomness condition and `pts` is a family of at most `2𝐬 + 2` points, then at
least `p^{-k(N0+1)} |G_{[k]}|` points `e` satisfy (i)-(iii) (`GoodPt`), where `N0 = (2𝐬+3)(m+1)2^k`. The proof is the
printed one: `nonzeroPtLemma` for `-ρ` (the `λ`-forms are the full-support `β_j`) gives one point, and `varSize` for the
multiaffine map `(forms, ρ + 1)` gives the density.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}

/-- The crude bound `N0 = (2𝐬 + 3)(m+1) 2^k` on the number of forms (`𝐬 = (2k+1)(2^k-1)+1`). -/
def N0 (ι : Type*) [Fintype ι] (m : ℕ) : ℕ :=
  (2 * ((2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1) + 1) + 3) * (m + 1) * 2 ^ Fintype.card ι

open Classical in
/-- The valid descriptors. -/
def validDescs (β : MixedLinearMap p G m) (κp : Type*) [Fintype κp] : Finset (Desc ι κp m) :=
  Finset.univ.filter (descValid β)

lemma card_validDescs_le (β : MixedLinearMap p G m) {κp : Type*} [Fintype κp] :
    (validDescs β κp).card ≤ Fintype.card κp * 2 ^ Fintype.card ι * (m + 1) := by
  classical
  calc (validDescs β κp).card ≤ (Finset.univ : Finset (Desc ι κp m)).card := Finset.card_filter_le _ _
    _ = Fintype.card κp * (2 ^ Fintype.card ι * (m + 1)) := by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_option]
    _ = _ := by ring

lemma forms_count_le (β : MixedLinearMap p G m) {κp : Type*} [Fintype κp]
    (hn : Fintype.card κp ≤ 2 * pathBound ι + 2) : m + (validDescs β κp).card ≤ N0 ι m := by
  have h1 := card_validDescs_le (ι := ι) β (κp := κp)
  have hP : 1 ≤ 2  ^ Fintype.card ι := Nat.one_le_two_pow
  have h2 : Fintype.card κp * 2 ^ Fintype.card ι * (m + 1) ≤ (2 * pathBound ι + 2) * 2 ^ Fintype.card ι * (m + 1) := by
    gcongr
  have h3 : m ≤ (m + 1) * 2 ^ Fintype.card ι := by nlinarith
  unfold N0
  unfold pathBound at h2
  nlinarith

open Classical in
/-- **`MLExt.orthoStrong`, density of points with (i)-(iii)** ([MultilinearExtensions] Proposition `orthoStrong`,
L435-L449; the count of the set `E0`): the points `e` with `GoodPt ρ β pts e` have density at
least `p^{-k(N0+1)}` when `ρ` satisfies the quasirandomness condition and `pts` has at most `2𝐬 + 2` points. -/
theorem goodPt_density [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) {κp : Type*}
    [Fintype κp] (pts : κp → ∀ i, G i) (hn : Fintype.card κp ≤ 2 * pathBound ι + 2) :
    ((p : ℝ) ^ (Fintype.card ι * (N0 ι m + 1)))⁻¹ * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun e => GoodPt ρ β pts e).card : ℝ) := by
  classical
  set Γ := validDescs β κp with hΓ
  have hmemΓ : ∀ d : Desc ι κp m, d ∈ Γ ↔ descValid β d := fun d => by simp [hΓ, validDescs]
  let β' : Fin m → (∀ i, G i) → ZMod p := fun j x => if β.supp j = Finset.univ then β.comp j x else 0
  have hβ' : ∀ j, IsFormOn p Finset.univ (β' j) := by
    intro j
    by_cases h : β.supp j = Finset.univ
    · have := β.isFormOn j
      rw [h] at this
      simpa [β', h] using this
    · simpa [β', h] using isFormOn_zero (p := p) (G := G) Finset.univ
  have hk1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hT := exponent_ineq (Fintype.card ι) m hk1
  have hcnt := forms_count_le (ι := ι) β (κp := κp) hn
  rw [← hΓ] at hcnt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  -- one point, by `nonzeroPtLemma` applied to `-ρ`
  obtain ⟨x, hx1, hx2, hx3⟩ := nonzeroPt_idx (p := p) (G := G) (fun x => -ρ x) (isFormOn_neg hρ)
    (κ₁ := Fin m) (κ₂ := ↥Γ) β' hβ' (fun d => d.1.2.1)
    (fun d => descForm ρ β pts d.1)
    (fun d => ⟨((hmemΓ _).1 d.2).1, ((hmemΓ _).1 d.2).2.1⟩)
    (fun d => isFormOn_descForm hρ pts ((hmemΓ _).1 d.2)) (by
      intro lam
      refine lt_of_lt_of_le (bias_neg_lt hρ hqr lam) ?_
      have hc : 1 / (2 * (Fintype.card ι : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk1
        nlinarith
      have hE : Fintype.card ι * (Fintype.card (Fin m) + Fintype.card ↥Γ) ≤
          (2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3) := by
        rw [Fintype.card_fin, Fintype.card_coe]
        unfold N0 at hcnt
        have h1 := Nat.mul_le_mul_left (Fintype.card ι) hcnt
        have h3 : Fintype.card ι * ((2 * ((2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1) + 1) + 3) *
            (m + 1) * 2 ^ Fintype.card ι) ≤ Fintype.card ι * ((2 * ((2 * Fintype.card ι + 1) *
            (2 ^ Fintype.card ι - 1) + 1) + 3) * (m + 1) * 2 ^ Fintype.card ι + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
        omega
      calc 1 / (2 * (Fintype.card ι : ℝ) ^ 2) *
            ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3)))⁻¹
          ≤ 1 * ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) *
              2 ^ (2 * Fintype.card ι + 3)))⁻¹ := by gcongr
        _ ≤ _ := by
          rw [one_mul, inv_le_inv₀ (by positivity) (by positivity)]
          exact pow_le_pow_right₀ (by linarith) hE)
  -- the density, by `varSize`
  let F : (∀ i, G i) → Option (Fin m ⊕ ↥Γ) → ZMod p := fun y o => match o with
    | none => ρ y + 1
    | some (Sum.inl j) => β' j y
    | some (Sum.inr d) => descForm ρ β pts d.1 y
  have hF : IsMultiaffine F := by
    intro d y a b c
    funext o
    rcases o with _ | (j | dd)
    · have := isMultiaffine_of_isFormOn hρ d y a b c
      simp only [F, Pi.add_apply, Pi.sub_apply]
      rw [this]; ring
    · have := isMultiaffine_of_isFormOn (hβ' j) d y a b c
      simpa only [F, Pi.add_apply, Pi.sub_apply] using this
    · have := isMultiaffine_of_isFormOn (isFormOn_descForm hρ pts ((hmemΓ _).1 dd.2)) d y a b c
      simpa only [F, Pi.add_apply, Pi.sub_apply] using this
  have hzero : ∀ y, F y = 0 ↔ GoodPt ρ β pts y := by
    intro y
    constructor
    · intro h
      refine ⟨?_, fun j hj => ?_, fun d hd => ?_⟩
      · have := congrFun h none
        simp only [F, Pi.zero_apply] at this
        linear_combination this
      · have := congrFun h (some (Sum.inl j))
        simpa [F, β', hj] using this
      · have := congrFun h (some (Sum.inr ⟨d, (hmemΓ d).2 hd⟩))
        simpa [F] using this
    · rintro ⟨h1, h2, h3⟩
      funext o
      rcases o with _ | (j | dd)
      · simp only [F, Pi.zero_apply, h1]; ring
      · simp only [F, Pi.zero_apply, β']
        split_ifs with hj
        · exact h2 j hj
        · rfl
      · exact h3 dd.1 ((hmemΓ _).1 dd.2)
  have hne : ∃ y, F y = 0 := by
    refine ⟨x, (hzero x).2 ⟨?_, fun j hj => ?_, fun d hd => ?_⟩⟩
    · have : -ρ x = 1 := hx1
      linear_combination -this
    · have := hx2 j
      simpa [β', hj] using this
    · exact hx3 ⟨d, (hmemΓ d).2 hd⟩
  have hH : Module.finrank (ZMod p) (Option (Fin m ⊕ ↥Γ) → ZMod p) ≤ N0 ι m + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_coe]
    omega
  have hdens := varSize (p := p) (G := G) (H := Option (Fin m ⊕ ↥Γ) → ZMod p) (d := N0 ι m + 1) F hF hH hne
  refine hdens.trans_eq ?_
  norm_cast
  congr 1
  ext y
  simp [hzero]

end RestrictedAPInverse.Extension
