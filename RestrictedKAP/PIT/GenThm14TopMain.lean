module

public import RestrictedKAP.PIT.GenThm14Top

/-!
# Theorem 1.4 at general arity: [G, Theorem 5.3], the assembly

`top_degree` : `M_{d-2}(d, h')` for all `2 ≤ h' ≤ d - 2` implies `M_{d-1}(d, h)` for all
`2 ≤ h ≤ d - 1` (`d = |ι| ≥ 3`; for `d = 3` the hypothesis is empty).  The constants are
`C' = C + (C + 2^d)(2 C_peel + 5)`, `ϑ' = max ϑ (2^{d+1} (C_peel + 1))`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_ker cdim_sub cdim_anti cdim_inf_self
  cdim_inf_self' cdim_chain)

section TopTuple

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}

/-- **[G, Theorem 5.3], Step 3, `h = d - 1`** ([G, Lemma 3.4(a)], last claim): the tuple at a top
support `[d] ∖ {i}` is a map `Y_i → 𝒢`, and its tuple rank is at most the rank of this map. -/
theorem trk_top (i : ι) (θi : G i →ₗ[ZMod p] (κ → ZMod p)) (Y : Bx p G) (T : Finset κ)
    {a : κ → (∀ i, G i) → ZMod p} (hθ1 : ∀ k ∈ T, ∀ x : ∀ i, G i, θi (x i) k = a k x) :
    TrkLE J g S {i}ᶜ Y T a (finrank (ZMod p) ↥((Y i).map θi)) := by
  classical
  set V := (Y i).map θi with hV
  set bV := Module.finBasis (ZMod p) V with hbV
  obtain ⟨π, hπ⟩ := (Y i).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  set ρ : ↥(Y i) →ₗ[ZMod p] V := (θi.domRestrict (Y i)).codRestrict V
    (fun y => Submodule.mem_map_of_mem y.2) with hρ
  set ξ : G i →ₗ[ZMod p] (Fin (finrank (ZMod p) V) → ZMod p) :=
    (bV.equivFun : V →ₗ[ZMod p] _) ∘ₗ ρ ∘ₗ π with hξ
  have hπy : ∀ y (hy : y ∈ Y i), π y = ⟨y, hy⟩ := fun y hy => by
    have := congrArg (fun f => f ⟨y, hy⟩) hπ
    simpa using this
  have key : ∀ y ∈ Y i, ∀ k, θi y k = ∑ t, (bV t : κ → ZMod p) k * ξ y t := by
    intro y hy k
    have h1 := bV.sum_equivFun (ρ ⟨y, hy⟩)
    have h2 : (ρ ⟨y, hy⟩ : κ → ZMod p) = θi y := rfl
    have h3 := congrArg (fun v : V => (v : κ → ZMod p) k) h1
    simp only [h2] at h3
    rw [← h3]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hξ, LinearMap.comp_apply, hπy y hy]
    exact Finset.sum_congr rfl fun t _ => by
      rw [mul_comm]
      rfl
  refine trk_of_fintype (σ := Fin (finrank (ZMod p) V)) (fun _ => {i})
    (fun t k _ => (bV t : κ → ZMod p) k) (fun t x => ξ (x i) t) (fun _ _ => 0) (fun t => ?_)
    (fun k _ => idl_zero) (fun k hk x hx => ?_) (by simp)
  · refine ⟨Finset.singleton_nonempty _, by simp, fun k => ?_,
      fo_slot i ((LinearMap.proj t : (Fin (finrank (ZMod p) V) → ZMod p) →ₗ[ZMod p] ZMod p) ∘ₗ
        ξ)⟩
    exact fo_congr (by simp) (fo_const _)
  · rw [← hθ1 k hk x, key (x i) (hx i (by simp)) k, zero_add]

end TopTuple

section Main

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1600000 in
/-- **[G, Theorem 5.3].**  For `d = |ι| ≥ 3`: `M_{d-2}(d, h')` for all `2 ≤ h' ≤ d - 2` (common
constant `C` and threshold `ϑ ≥ 1`) implies `M_{d-1}(d, h)` for all `2 ≤ h ≤ d - 1`. -/
theorem top_degree (hd : 3 ≤ Fintype.card ι) {C ϑ : ℝ} (hC : 0 ≤ C) (hϑ : 1 ≤ ϑ)
    (hM : ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 2 → MAt p ι (Fintype.card ι - 2) h C ϑ) :
    ∃ C' ϑ' : ℝ, 0 ≤ C' ∧ 1 ≤ ϑ' ∧
      ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 1 → MAt p ι (Fintype.card ι - 1) h C' ϑ' := by
  classical
  obtain ⟨Cp, hCp, hpeel⟩ := peel hC (by linarith) hM
  set d := Fintype.card ι with hdd
  refine ⟨C + (C + 2 ^ d) * (2 * Cp + 5), max ϑ (2 ^ (d + 1) * (Cp + 1)), by positivity,
    le_max_of_le_left hϑ, ?_⟩
  intro h h2 hh G _ _ _ κ _ J g S U Y Lsl j a E w hg hsz hL hsl hYU hmark ha hE hrel
  have hLϑ : ∀ A, ϑ ≤ Lsl A := fun A => (le_max_left _ _).trans (hL A)
  have hLB : ∀ A, 2 ^ (d + 1) * (Cp + 1) ≤ Lsl A := fun A => (le_max_right _ _).trans (hL A)
  have hL0 : ∀ A, 0 < Lsl A := fun A => lt_of_lt_of_le (by linarith) (hLϑ A)
  -- the coefficient maps of the top supports
  have haf : ∀ i k, k ∈ S ∧ J k = {i}ᶜ → IsFormOn p {i} (a k) := fun i k hk =>
    fo_congr (by rw [hk.2, compl_compl]) (ha k hk.1)
  set θ : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p) := fun i =>
    LinearMap.pi fun k => if hk : k ∈ S ∧ J k = {i}ᶜ then slotL (haf i k hk) else 0 with hθ
  have hθ1 : ∀ i k, k ∈ S → J k = {i}ᶜ → ∀ x : ∀ i, G i, θ i (x i) k = a k x := by
    intro i k hk hJ x
    simp only [hθ, LinearMap.pi_apply]
    rw [dif_pos ⟨hk, hJ⟩]
    exact slotL_eq _ x
  have hθ0 : ∀ i k (y : G i), ¬ (k ∈ S ∧ J k = {i}ᶜ) → θ i y k = 0 := by
    intro i k y hk
    simp only [hθ, LinearMap.pi_apply]
    rw [dif_neg hk]
    rfl
  set M : Bx p G := fun i => LinearMap.ker (θ i) ⊓ Y i with hMdef
  have hMY : ∀ i, M i ≤ Y i := fun i => inf_le_right
  have hMθ : ∀ i, ∀ y ∈ M i, θ i y = 0 := fun i y hy => hy.1
  set lam : ι → ℕ := fun i => cdim (Y i) (M i) with hlamdef
  have hlam : ∀ i, lam i = finrank (ZMod p) ↥((Y i).map (θ i)) := fun i => by
    rw [← cdim_ker]
    exact cdim_inf_self _ _
  have hUM : ∀ i, cdim (U i) (M i) ≤ cdim (U i) (Y i) + lam i := fun i => by
    have h1 := cdim_chain (U i) (Y i) (LinearMap.ker (θ i))
    have h2 : lam i = cdim (Y i) (LinearMap.ker (θ i)) := cdim_inf_self _ _
    rw [h2]
    exact h1
  set Sl := S.filter (fun k => (J k).card ≤ d - 2) with hSl
  have hSlS : Sl ⊆ S := Finset.filter_subset _ _
  -- Step 1: the relation of the lower generators on `M`
  have hrelM : ∀ x, OnS Finset.univ M x → ∑ k ∈ Sl, g k x * a k x = E x := by
    intro x hx
    rw [← hrel x (hx.mono (Finset.Subset.refl _) hMY),
      ← Finset.sum_filter_add_sum_filter_not S (fun k => (J k).card ≤ d - 2)]
    have : ∑ k ∈ S.filter (fun k => ¬ (J k).card ≤ d - 2), g k x * a k x = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      obtain ⟨hkS, hkc⟩ := Finset.mem_filter.1 hk
      obtain ⟨i', hi'⟩ := exists_compl_singleton (B := J k) (by
        have := (hsz k hkS).2
        have := (hsz k hkS).1
        omega)
      rw [← hθ1 i' k hkS hi' x, hMθ i' _ (hx i' (Finset.mem_univ _))]
      simp
    rw [this, add_zero]
  obtain ⟨r, hr, hn⟩ := hpeel G κ J g Sl U M Lsl a E w (fun k hk => hg k (hSlS hk))
    (fun k hk => ⟨(hsz k (hSlS hk)).1, (Finset.mem_filter.1 hk).2⟩) hLϑ
    (fun A hA => (hsl A hA).mono hSlS) (fun i => (hMY i).trans (hYU i))
    (fun k hk => ha k (hSlS hk)) hE hrelM
  set n := ∑ I ∈ Sl.image J, r I with hndef
  -- Step 2
  obtain ⟨κ', _, ν, hνcard, hν⟩ := pr_fix hd hE
  set T : ι → Submodule (ZMod p) (κ → ZMod p) := fun i =>
    (Y i ⊓ LinearMap.ker (ν i)).map (θ i) with hT
  have hTsupp : ∀ i, ∀ c ∈ T i, ∀ k, ¬ (k ∈ S ∧ J k = {i}ᶜ) → c k = 0 := by
    intro i c hc k hk
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.1 hc
    exact hθ0 i k y hk
  have hcA : ∀ i : ι, 2 ≤ ({i}ᶜ : Finset ι).card := fun i => by
    have := card_compl_singleton i
    omega
  set cM : ℝ := ∑ i, (cdim (U i) (M i) : ℝ) with hcM
  have hstep : ∀ i, Lsl {i}ᶜ * (finrank (ZMod p) (T i) : ℝ) ≤ ((w + n : ℕ) : ℝ) + cM := by
    intro i
    have h1 := lost hg (hcA i) (hL0 _).le (hsl _ (hcA i)) M (T i) (hTsupp i) (w + n)
      (fun c hc => by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hc
        exact step2 hg hsz ha hMY hrel θ hθ1 hθ0 hMθ r hr i y hy.1 (hν i y hy.2))
    refine h1.trans (add_le_add le_rfl ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => Nat.cast_nonneg _
  have hdim : ∀ i, lam i ≤ finrank (ZMod p) (T i) + Fintype.card (κ' i) := fun i => by
    rw [hlam]
    exact finrank_map_cut (Y i) (θ i) (ν i)
  -- the reals
  set σ := sig J S Lsl with hσ
  have hσ0 : 0 ≤ σ := sig_nonneg J S fun A => (hL0 A).le
  set c : ℝ := ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) with hc
  set Λ : ℝ := ((∑ i, lam i : ℕ) : ℝ) with hΛ
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hΛ0 : 0 ≤ Λ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) < 2 ^ (d + 1) * (Cp + 1) := by positivity
  have hσB : σ * (2 ^ (d + 1) * (Cp + 1)) ≤ 2 ^ d := by
    have h1 : σ ≤ ∑ A ∈ (S.image J).filter (fun A => 2 ≤ A.card),
        1 / (2 ^ (d + 1) * (Cp + 1)) :=
      Finset.sum_le_sum fun A _ => one_div_le_one_div_of_le hB0 (hLB A)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (((S.image J).filter (fun A => 2 ≤ A.card)).card : ℝ) ≤ 2 ^ d := by
      have := Finset.card_le_univ ((S.image J).filter (fun A => 2 ≤ A.card))
      rw [Fintype.card_finset] at this
      exact_mod_cast this
    calc σ * (2 ^ (d + 1) * (Cp + 1))
        ≤ (((S.image J).filter (fun A => 2 ≤ A.card)).card : ℝ) *
            (1 / (2 ^ (d + 1) * (Cp + 1))) * (2 ^ (d + 1) * (Cp + 1)) :=
          mul_le_mul_of_nonneg_right h1 hB0.le
      _ = (((S.image J).filter (fun A => 2 ≤ A.card)).card : ℝ) := by
          field_simp
      _ ≤ 2 ^ d := h2
  have hpow : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by ring
  have hpd : (0 : ℝ) < 2 ^ d := by positivity
  have hε : (Cp + 1) * σ ≤ 1 / 2 := by
    rw [hpow] at hσB
    have : 2 ^ d * (2 * ((Cp + 1) * σ)) ≤ 2 ^ d * 1 := by linarith
    have := le_of_mul_le_mul_left this hpd
    linarith
  have hσ1 : σ ≤ 1 := by nlinarith [mul_nonneg hCp hσ0]
  have hcMle : cM ≤ c + Λ := by
    rw [hcM, hc, hΛ]
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by exact_mod_cast hUM i
  have hcM0 : 0 ≤ cM := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hnle : (n : ℝ) ≤ Cp * ((w : ℝ) + (c + Λ) * σ) := by
    have h1 : ((n : ℕ) : ℝ) ≤ Cp * ((w : ℝ) + cM * sig J Sl Lsl) := by
      have := hn
      push_cast at this ⊢
      exact this
    have h2 := sig_mono J hSlS fun A => (hL0 A).le
    have h3 := sig_nonneg J Sl fun A => (hL0 A).le
    have h4 : cM * sig J Sl Lsl ≤ (c + Λ) * σ := mul_le_mul hcMle h2 h3 (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCp)
  -- `τ_i`: the reciprocal slope of the top support of `i`, if it carries generators
  set τ : ι → ℝ := fun i => if {i}ᶜ ∈ S.image J then 1 / Lsl {i}ᶜ else 0 with hτ
  have hτσ : ∑ i, τ i ≤ σ := by
    have e1 : ∑ i, τ i = ∑ i ∈ Finset.univ.filter (fun i : ι => {i}ᶜ ∈ S.image J),
        1 / Lsl {i}ᶜ := by
      rw [Finset.sum_filter]
    have e2 : ∑ i ∈ Finset.univ.filter (fun i : ι => {i}ᶜ ∈ S.image J), 1 / Lsl {i}ᶜ =
        ∑ A ∈ (Finset.univ.filter (fun i : ι => {i}ᶜ ∈ S.image J)).image (fun i => {i}ᶜ),
          1 / Lsl A := by
      rw [Finset.sum_image]
      intro i _ i' _ h
      exact Finset.singleton_injective (compl_injective h)
    rw [e1, e2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ =>
      div_nonneg zero_le_one (hL0 A).le
    intro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).2, hcA i⟩
  have hfr : ∀ i, (finrank (ZMod p) (T i) : ℝ) ≤ (((w + n : ℕ) : ℝ) + cM) * τ i := by
    intro i
    by_cases hi : {i}ᶜ ∈ S.image J
    · simp only [hτ, hi, if_true]
      rw [mul_one_div, le_div_iff₀ (hL0 _)]
      rw [mul_comm]
      exact hstep i
    · have hbot : T i = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro c hc
        funext k
        exact hTsupp i c hc k fun hk => hi (hk.2 ▸ Finset.mem_image_of_mem J hk.1)
      have h0 : finrank (ZMod p) (T i) = 0 := by
        rw [hbot]
        exact finrank_bot _ _
      simp only [hτ, hi, if_false, mul_zero, h0, Nat.cast_zero, le_refl]
  have hΛle : Λ ≤ (w : ℝ) + ((w : ℝ) + n + cM) * σ := by
    have h1 : Λ ≤ ∑ i, ((finrank (ZMod p) (T i) : ℝ) + (Fintype.card (κ' i) : ℝ)) := by
      rw [hΛ]
      push_cast
      exact Finset.sum_le_sum fun i _ => by exact_mod_cast hdim i
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ i, (finrank (ZMod p) (T i) : ℝ) ≤ (((w + n : ℕ) : ℝ) + cM) * σ := by
      calc ∑ i, (finrank (ZMod p) (T i) : ℝ) ≤ ∑ i, (((w + n : ℕ) : ℝ) + cM) * τ i :=
            Finset.sum_le_sum fun i _ => hfr i
        _ = (((w + n : ℕ) : ℝ) + cM) * ∑ i, τ i := by rw [Finset.mul_sum]
        _ ≤ (((w + n : ℕ) : ℝ) + cM) * σ :=
            mul_le_mul_of_nonneg_left hτσ (by positivity)
    have h3 : ∑ i, (Fintype.card (κ' i) : ℝ) ≤ w := by exact_mod_cast hνcard
    push_cast at h2
    linarith
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- absorption: `Λ ≤ 3 w + 2 (C_p + 1) σ c`
  have hΛfin : Λ ≤ 3 * w + 2 * ((Cp + 1) * σ) * c := by
    set ε := (Cp + 1) * σ with hεdef
    have hε0 : 0 ≤ ε := by positivity
    have h1 : (n : ℝ) ≤ Cp * ((w : ℝ) + c + Λ) := by
      refine hnle.trans (mul_le_mul_of_nonneg_left ?_ hCp)
      have : (c + Λ) * σ ≤ (c + Λ) * 1 := mul_le_mul_of_nonneg_left hσ1 (by linarith)
      linarith
    have h2 : ((w : ℝ) + n + cM) * σ ≤ ε * ((w : ℝ) + c + Λ) := by
      have : (w : ℝ) + n + cM ≤ (Cp + 1) * ((w : ℝ) + c + Λ) := by linarith
      calc ((w : ℝ) + n + cM) * σ ≤ (Cp + 1) * ((w : ℝ) + c + Λ) * σ :=
            mul_le_mul_of_nonneg_right this hσ0
        _ = ε * ((w : ℝ) + c + Λ) := by rw [hεdef]; ring
    have h3 : ε * Λ ≤ 1 / 2 * Λ := mul_le_mul_of_nonneg_right hε hΛ0
    have h4 : ε * w ≤ 1 / 2 * w := mul_le_mul_of_nonneg_right hε hw0
    linarith
  -- the final count
  have hfin : ∀ R : ℝ, R ≤ C * ((w : ℝ) + cM * sig J Sl Lsl) →
      R + 2 ^ d * Λ ≤ (C + (C + 2 ^ d) * (2 * Cp + 5)) * ((w : ℝ) + c * σ) := by
    intro R hR
    have h2 := sig_mono J hSlS fun A => (hL0 A).le
    have h3 := sig_nonneg J Sl fun A => (hL0 A).le
    have h4 : cM * sig J Sl Lsl ≤ (c + Λ) * σ := mul_le_mul hcMle h2 h3 (by linarith)
    have h5 : R ≤ C * ((w : ℝ) + c * σ + Λ) := by
      refine hR.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have := mul_le_mul_of_nonneg_left hσ1 hΛ0
      linarith
    have h6 : Λ ≤ (2 * Cp + 5) * ((w : ℝ) + c * σ) := by
      have : 2 * ((Cp + 1) * σ) * c = (2 * Cp + 2) * (c * σ) := by ring
      rw [this] at hΛfin
      have hcσ : 0 ≤ c * σ := by positivity
      linarith [mul_nonneg hCp hw0, mul_nonneg hCp hcσ]
    have h7 : (0 : ℝ) ≤ C + 2 ^ d := by positivity
    linarith [mul_le_mul_of_nonneg_left h6 h7]
  have hcount : ∀ (𝓘 : Finset (Finset ι)) (r₀ : Finset ι → ℕ),
      ((∑ I ∈ 𝓘, (r₀ I + ∑ i ∈ Iᶜ, lam i) : ℕ) : ℝ) ≤ ((∑ I ∈ 𝓘, r₀ I : ℕ) : ℝ) + 2 ^ d * Λ := by
    intro 𝓘 r₀
    have h1 : ∑ I ∈ 𝓘, (r₀ I + ∑ i ∈ Iᶜ, lam i) ≤ ∑ I ∈ 𝓘, r₀ I + 2 ^ d * ∑ i, lam i := by
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      calc ∑ I ∈ 𝓘, ∑ i ∈ Iᶜ, lam i ≤ ∑ I ∈ 𝓘, ∑ i, lam i :=
            Finset.sum_le_sum fun I _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = 𝓘.card * ∑ i, lam i := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ d * ∑ i, lam i := by
            refine Nat.mul_le_mul_right _ ?_
            have := Finset.card_le_univ 𝓘
            rwa [Fintype.card_finset] at this
    rw [hΛ]
    exact_mod_cast h1
  -- Step 3
  by_cases hh2 : h ≤ d - 2
  · obtain ⟨r₀, hr₀, hN₀⟩ := hM h h2 hh2 G κ J g Sl U M Lsl j a E w (fun k hk => hg k (hSlS hk))
      (fun k hk => ⟨(hsz k (hSlS hk)).1, (Finset.mem_filter.1 hk).2⟩) hLϑ
      (fun A hA => (hsl A hA).mono hSlS) (fun i => (hMY i).trans (hYU i))
      (fun k hk => hmark k (hSlS hk)) (fun k hk => ha k (hSlS hk)) hE hrelM
    refine ⟨fun I => r₀ I + ∑ i ∈ Iᶜ, lam i, fun I hjI hIc => ?_, ?_⟩
    · have hTT : S.filter (fun k => J k = I) ⊆ Sl.filter (fun k => J k = I) := by
        intro k hk
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, by rw [h3, hIc]; exact hh2⟩, h3⟩
      have h1 := (hr₀ I hjI hIc).mono hSlS hTT (fun i => le_rfl) le_rfl
      exact TrkLE.lift (Y := Y) hg (fun k hk => by
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
        exact h4 ▸ ha k h3) h1
    · have hset : Sl.filter (fun k => j ∈ J k ∧ (J k).card = h) =
          S.filter (fun k => j ∈ J k ∧ (J k).card = h) := by
        ext k
        simp only [Finset.mem_filter, hSl]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, by rw [h3.2]; exact hh2⟩, h3⟩
      rw [hset] at hN₀
      refine (hcount _ r₀).trans (hfin _ ?_)
      have := hN₀
      push_cast at this ⊢
      exact this
  · have hhd : h = d - 1 := by omega
    refine ⟨fun I => 0 + ∑ i ∈ Iᶜ, lam i, fun I hjI hIc => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := exists_compl_singleton (B := I) (by omega)
      have h1 : TrkLE J g S {i}ᶜ Y (S.filter (fun k => J k = {i}ᶜ)) a (lam i) := by
        rw [hlam]
        exact trk_top i (θ i) Y _ fun k hk x =>
          hθ1 i k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2 x
      refine h1.mono (Finset.Subset.refl _) (Finset.Subset.refl _) (fun _ => le_rfl) ?_
      simp
    · refine (hcount _ (fun _ => 0)).trans (hfin _ ?_)
      simp only [Finset.sum_const_zero, Nat.cast_zero]
      have h3 := sig_nonneg J Sl fun A => (hL0 A).le
      positivity

end Main

end RestrictedKAP.PIT.Gen14
