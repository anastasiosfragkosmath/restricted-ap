module

public import RestrictedKAP.PIT.GenCoreR4
public import RestrictedKAP.PIT.GenFreeMain

/-!
# `CoreStmt` from the reinsertion bound: [G, Theorem 8.2] and the induction on `h`

References: [G] = `thm14_general.tex`, [R] = `thm14_reinsertion.tex`.

* `mat_of_rprime` : **[G, Theorem 8.2] with `R'` ([R, Theorem 7.1])**: capture `CapI` at the
  arities `2 ≤ q ≤ d - 1` and the reinsertion bound `RPrime p ι h L b` (`L ≥ L^cap`) give
  `M_{d-1}(d, h)` with `C = 3 (b+1) (a+1)` and threshold `2^d · 8 (b+1) (a+1)`,
  `a = (1 + C^cap L)^(d-1)`.  (The degenerate case of [R, Theorem 7.1] needs no separate
  treatment: `RPrime` does not assume that a marked generator of degree `h` exists.)
* `RPrime.mono` : monotonicity of `R'` in the threshold and the constant.
* `RStep p ι h` : **the remaining statement** ([R, Theorem 5.1], *not proved here*): the
  reinsertion bound at `(d, h)` from `M(d, h')`, `h' < h`.  (The other inputs of [R, Theorem 5.1]
  — the statements at arities `< d` and the capture — are hypotheses on `p` and `d` only; they
  are to be assumed by whoever proves `RStep`.)
* `coreStmt_of_rstep` : capture at the arities `≤ d - 1` and `RStep p ι h` for `2 ≤ h ≤ d - 2`
  give `CoreStmt p ι` (the induction on `h` of [R, Theorem 7.2], with [G, Proposition 3.6]).
* `thm14_of_rstep` : hence `Gen.EstimateStmt p d ∧ Gen.FreeStmt p d` for `d ≥ 3`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le)

section Main

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem RPrime.mono {h : ℕ} {L L' b b' : ℝ} (hR : RPrime p ι h L b) (hL : L ≤ L')
    (hb : b ≤ b') : RPrime p ι h L' b' := by
  intro G _ _ _ κ _ J g S Y j Os Bq P θ _ A γ Γ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨r, hr1, hr2⟩ := hR G κ J g S Y j Os Bq P θ A γ Γ h1 h2 h3
    (fun A hA => (h4 A hA).anti hL) h5 h6 h7 h8 h9 h10
  exact ⟨r, hr1, hr2.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))⟩

theorem union_aux {A B : Finset ι} (h : B ⊆ Aᶜ) : A ∪ (Aᶜ \ B) = Bᶜ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · intro h3
      exact Finset.mem_compl.1 (h h3) h1
    · exact h2
  · intro h1
    by_cases h2 : i ∈ A
    · exact Or.inl h2
    · exact Or.inr ⟨h2, h1⟩

set_option maxHeartbeats 3200000 in
/-- **[G, Theorem 8.2] with `R'`** ([R, Theorem 7.1]). -/
theorem mat_of_rprime (hd : 2 ≤ Fintype.card ι) {h : ℕ} (h2 : 2 ≤ h) {Lc Cc L b : ℝ}
    (hcap : ∀ q, 2 ≤ q → q ≤ Fintype.card ι - 1 → CapI p ι q Lc Cc) (hLc : Lc ≤ L)
    (hL0 : 0 ≤ L) (hCc : 0 ≤ Cc) (hb : 0 ≤ b) (hR : RPrime p ι h L b) :
    MAt p ι (Fintype.card ι - 1) h
      (3 * (b + 1) * ((1 + Cc * L) ^ (Fintype.card ι - 1) + 1))
      (2 ^ Fintype.card ι * (8 * (b + 1) * ((1 + Cc * L) ^ (Fintype.card ι - 1) + 1))) := by
  classical
  intro G _ _ _ κ _ J g S U Y Lsl j a E w hg hsz hL hsl hYU hmark ha hE hrel
  set d := Fintype.card ι with hdd
  set aa : ℝ := (1 + Cc * L) ^ (d - 1) with haa
  have hb1 : (1 : ℝ) ≤ 1 + Cc * L := by nlinarith [mul_nonneg hCc hL0]
  have haa1 : (1 : ℝ) ≤ aa := one_le_pow₀ hb1
  have hϑpos : (0 : ℝ) < 2 ^ d * (8 * (b + 1) * (aa + 1)) := by positivity
  have hLpos : ∀ A, 0 < Lsl A := fun A => lt_of_lt_of_le hϑpos (hL A)
  set Hp : κ → Prop := fun k => j ∈ J k ∧ (J k).card = h with hHp
  -- tuple ranks
  have hex : ∀ I, ∃ r, TrkLE J g S I Y (S.filter fun k => J k = I) a r := by
    intro I
    by_cases hI : (Iᶜ : Finset ι).Nonempty
    · exact ⟨_, trk_exists hI fun k hk => by
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hk
        rw [← h3]
        exact ha k h1⟩
    · refine ⟨0, trk_zero fun k hk => ?_⟩
      exfalso
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hk
      have h4 : I = Finset.univ :=
        (Finset.compl_eq_empty_iff I).1 (Finset.not_nonempty_iff_eq_empty.1 hI)
      have h5 := (hsz k h1).2
      rw [h3, h4, Finset.card_univ] at h5
      omega
  set v : Finset ι → ℕ := fun I => Nat.find (hex I) with hv
  have hspec : ∀ I, TrkLE J g S I Y (S.filter fun k => J k = I) a (v I) :=
    fun I => Nat.find_spec (hex I)
  have hmin : ∀ I r, TrkLE J g S I Y (S.filter fun k => J k = I) a r → v I ≤ r :=
    fun I r hr => Nat.find_min' (hex I) hr
  clear_value v
  have hspec' := hspec
  unfold TrkLE at hspec'
  choose rr hrr C b0 γ0 Q hC hQ hP using hspec'
  set 𝓘 : Finset (Finset ι) := (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J with h𝓘
  have h𝓘mem : ∀ k ∈ S, Hp k → J k ∈ 𝓘 := fun k hk hH =>
    Finset.mem_image_of_mem J (Finset.mem_filter.2 ⟨hk, hH⟩)
  have h𝓘j : ∀ I ∈ 𝓘, j ∈ I ∧ I.card = h := by
    intro I hI
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hI
    exact (Finset.mem_filter.1 hk).2
  -- the appended tuple factors
  set CΘ : (Σ I : ↥𝓘, Fin (rr I.1)) → Finset ι := fun θ => C θ.1.1 θ.2 with hCΘ
  set γΘ : (Σ I : ↥𝓘, Fin (rr I.1)) → (∀ i, G i) → ZMod p := fun θ => γ0 θ.1.1 θ.2 with hγΘ
  set bb : (Σ I : ↥𝓘, Fin (rr I.1)) → κ → (∀ i, G i) → ZMod p := fun θ k =>
    if J k = θ.1.1 then b0 θ.1.1 θ.2 k else fun _ => 0 with hbbdef
  set P : κ → (∀ i, G i) → ZMod p := fun k x => ∑ θ, bb θ k x * γΘ θ x with hPdef
  have hPeq : ∀ k ∈ S, Hp k → ∀ x,
      P k x = ∑ s : Fin (rr (J k)), b0 (J k) s k x * γ0 (J k) s x := by
    intro k hk hH x
    show ∑ θ : (Σ I : ↥𝓘, Fin (rr I.1)), bb θ k x * γΘ θ x = _
    rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨J k, h𝓘mem k hk hH⟩ : ↥𝓘)]
    · refine Finset.sum_congr rfl fun s _ => ?_
      show (if J k = J k then b0 (J k) s k else fun _ => 0) x * γ0 (J k) s x = _
      rw [if_pos rfl]
    · intro I _ hne
      refine Finset.sum_eq_zero fun s _ => ?_
      show (if J k = I.1 then b0 I.1 s k else fun _ => 0) x * γ0 I.1 s x = 0
      rw [if_neg fun e => hne (Subtype.ext e.symm), zero_mul]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  -- the trivial parts
  have hQ' : ∀ k, ∃ ψ : κ → (∀ i, G i) → ZMod p, k ∈ S → Hp k →
      ((∀ l ∈ S, J l ⊆ (J k)ᶜ → IsFormOn p ((J k)ᶜ \ J l) (ψ l)) ∧
        ∀ x, OnS (J k)ᶜ Y x →
          Q (J k) k x = ∑ l ∈ S.filter (fun l => J l ⊆ (J k)ᶜ), g l x * ψ l x) := by
    intro k
    by_cases hk : k ∈ S ∧ Hp k
    · obtain ⟨ψ, h1, h3⟩ := hQ (J k) k (Finset.mem_filter.2 ⟨hk.1, rfl⟩)
      exact ⟨ψ, fun _ _ => ⟨h1, h3⟩⟩
    · exact ⟨fun _ _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hk⟩
  choose ψ hψ using hQ'
  set a' : κ → (∀ i, G i) → ZMod p := fun k => if Hp k then P k else fun x =>
    a k x + ∑ k' ∈ (S.filter Hp).filter (fun k' => J k ⊆ (J k')ᶜ), g k' x * ψ k' k x with ha'def
  have hPf : ∀ k ∈ S, IsFormOn p (J k)ᶜ (P k) := by
    intro k hk
    refine fo_sum _ _ fun θ _ => ?_
    by_cases hθ : J k = θ.1.1
    · obtain ⟨h1, h3, h4, h5⟩ := hC θ.1.1 θ.2
      rw [hθ]
      refine fo_ext (fo_mul Finset.sdiff_disjoint (Finset.sdiff_union_of_subset h3) (h4 k) h5)
        fun x => ?_
      show (if J k = θ.1.1 then b0 θ.1.1 θ.2 k else fun _ => 0) x * _ = _
      rw [if_pos hθ]
    · refine fo_ext (fo_zero _) fun x => ?_
      show (if J k = θ.1.1 then b0 θ.1.1 θ.2 k else fun _ => 0) x * _ = _
      rw [if_neg hθ, zero_mul]
  have ha' : ∀ k ∈ S, IsFormOn p (J k)ᶜ (a' k) := by
    intro k hk
    by_cases hH : Hp k
    · simp only [ha'def, if_pos hH]
      exact hPf k hk
    · simp only [ha'def, if_neg hH]
      refine fo_add (ha k hk) (fo_sum _ _ fun k' hk' => ?_)
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hk'
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h1
      refine fo_mul ?_ (union_aux h3) (hg k' h4) ((hψ k' h4 h5).1 k hk h3)
      exact Finset.disjoint_left.2 fun i hi hi' =>
        Finset.mem_compl.1 (Finset.mem_sdiff.1 hi').1 hi
  have hrel' : ∀ x, OnS Finset.univ Y x → ∑ k ∈ S, g k x * a' k x = E x := by
    intro x hx
    rw [← hrel x hx]
    have h1 := norm_identity S Hp (fun k l => J l ⊆ (J k)ᶜ)
      (fun k l hk hl hH' => Finset.mem_compl.1 (hl hH'.1) hk.1)
      (fun k => g k x) (fun k => a k x) (fun k => P k x) (fun k l => ψ k l x)
      (fun k hk hH => by
        have hxI : OnS (J k)ᶜ Y x := fun i _ => hx i (Finset.mem_univ i)
        rw [hP (J k) k (Finset.mem_filter.2 ⟨hk, rfl⟩) x hxI, (hψ k hk hH).2 x hxI,
          hPeq k hk hH x])
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hH : Hp k
    · simp only [ha'def, if_pos hH]
    · simp only [ha'def, if_neg hH]
  -- the error term
  obtain ⟨w', hw', Ie, β, γe, hIe, hEx⟩ := hE
  set De : Fin w' → Finset ι := fun e => if j ∈ Ie e then (Ie e)ᶜ else Ie e with hDe
  set α' : Fin w' → (∀ i, G i) → ZMod p := fun e => if j ∈ Ie e then γe e else β e with hα'
  set α : Fin w' → (∀ i, G i) → ZMod p := fun e => if j ∈ Ie e then β e else γe e with hα
  have hε : ∀ e, (De e).Nonempty ∧ j ∉ De e ∧ IsFormOn p (De e) (α' e) ∧
      IsFormOn p (De e)ᶜ (α e) := by
    intro e
    obtain ⟨h1, h3, h4, h5⟩ := hIe e
    by_cases hj : j ∈ Ie e
    · simp only [hDe, hα', hα, if_pos hj]
      exact ⟨h3, fun hh => Finset.mem_compl.1 hh hj, h5, by rw [compl_compl]; exact h4⟩
    · simp only [hDe, hα', hα, if_neg hj]
      exact ⟨h1, hj, h4, h5⟩
  have hrel'' : ∀ x, OnS Finset.univ Y x →
      ∑ k ∈ S, g k x * a' k x = ∑ e, α e x * α' e x := by
    intro x hx
    rw [hrel' x hx, hEx x]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hj : j ∈ Ie e
    · simp only [hα', hα, if_pos hj]
    · simp only [hα', hα, if_neg hj]
      exact mul_comm _ _
  -- constants
  set σ : ℝ := sig J S Lsl with hσdef
  have hσ0 : 0 ≤ σ := sig_nonneg J S fun A => (hLpos A).le
  have hσle : 8 * (b + 1) * (aa + 1) * σ ≤ 1 := by
    have h1 := sig_le J S hϑpos hL
    have h3 : (0 : ℝ) < 8 * (b + 1) * (aa + 1) := by positivity
    have h4 : (2 : ℝ) ^ d / (2 ^ d * (8 * (b + 1) * (aa + 1))) = 1 / (8 * (b + 1) * (aa + 1)) := by
      field_simp
    rw [h4] at h1
    calc 8 * (b + 1) * (aa + 1) * σ ≤ 8 * (b + 1) * (aa + 1) * (1 / (8 * (b + 1) * (aa + 1))) :=
          mul_le_mul_of_nonneg_left h1 h3.le
      _ = 1 := by field_simp
  have hσ2 : aa * σ ≤ 1 / 2 := by
    have h1 : aa * σ ≤ 8 * (b + 1) * (aa + 1) * σ := by
      refine mul_le_mul_of_nonneg_right ?_ hσ0
      nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤ aa + 1)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ b + 1)
      (by linarith : (0 : ℝ) ≤ aa + 1)) hσ0]
  obtain ⟨z, r, hr1, hr2, hz⟩ := core_step hd h2 hcap hLc hL0 hCc hR J g S U Y Lsl j a' hg hsz
    hLpos hsl hYU hmark ha' hσ2 (Σ I : ↥𝓘, Fin (rr I.1)) CΘ γΘ bb
    (fun θ => by
      obtain ⟨h1, h3, h4, h5⟩ := hC θ.1.1 θ.2
      exact ⟨h1, fun hh => Finset.mem_compl.1 (h3 hh) (h𝓘j _ θ.1.2).1, h5⟩)
    (fun θ k hk hj hc => by
      by_cases hθ : J k = θ.1.1
      · right
        obtain ⟨h1, h3, h4, h5⟩ := hC θ.1.1 θ.2
        simp only [hbbdef, if_pos hθ]
        rw [hθ]
        exact ⟨h3, h4 k⟩
      · left
        intro x
        simp only [hbbdef, if_neg hθ])
    (fun k hk hj hc x => by
      have hH : Hp k := ⟨hj, hc⟩
      simp only [ha'def, if_pos hH]
      rfl)
    (Fin w') De α α' hε hrel''
  refine ⟨v, fun I _ _ => hspec I, ?_⟩
  -- `v I ≤ r I`
  have hvr : ∀ I ∈ 𝓘, v I ≤ r I := by
    intro I hI
    obtain ⟨hjI, hcI⟩ := h𝓘j I hI
    refine hmin I (r I) ((hr1 I hjI hcI).congr fun k hk => ?_)
    obtain ⟨hkS, rfl⟩ := Finset.mem_filter.1 hk
    have hH : Hp k := ⟨hjI, hcI⟩
    refine ⟨Q (J k) k, hQ (J k) k hk, fun x hx => ?_⟩
    rw [hP (J k) k hk x hx]
    simp only [ha'def, if_pos hH]
    rw [hPeq k hkS hH x]
    ring
  have hΘc : Fintype.card (Σ I : ↥𝓘, Fin (rr I.1)) ≤ ∑ I ∈ 𝓘, v I := by
    rw [card_sigma_coe 𝓘 rr]
    exact Finset.sum_le_sum fun I _ => hrr I
  have hVr : ∑ I ∈ 𝓘, v I ≤ ∑ I ∈ 𝓘, r I := Finset.sum_le_sum hvr
  -- arithmetic
  set V : ℝ := ((∑ I ∈ 𝓘, v I : ℕ) : ℝ) with hVdef
  set W : ℝ := (w : ℝ) with hWdef
  set c : ℝ := ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) with hcdef
  set Θc : ℝ := (Fintype.card (Σ I : ↥𝓘, Fin (rr I.1)) : ℝ) with hΘcdef
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hw'W : (w' : ℝ) ≤ W := Nat.cast_le.2 hw'
  have hw'0 : (0 : ℝ) ≤ w' := Nat.cast_nonneg _
  have hΘV : Θc ≤ V := Nat.cast_le.2 hΘc
  have hΘ0 : 0 ≤ Θc := Nat.cast_nonneg _
  have hV1 : V ≤ b * (w' + z) + z := by
    have h1 := hr2
    rw [Fintype.card_fin] at h1
    exact le_trans (Nat.cast_le.2 hVr) h1
  have hV1' : V ≤ (b + 1) * W + (b + 1) * z := by
    nlinarith [mul_le_mul_of_nonneg_left hw'W hb]
  have hz' : (z : ℝ) ≤ 2 * (aa + 1) * σ * (V + W + c) := by
    have h1 : aa * (Θc + w') + c + (Θc + w') ≤ (aa + 1) * (V + W + c) := by
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hΘV hw'W) (by linarith : (0 : ℝ) ≤ aa + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ aa) hc0]
    have h3 : (z : ℝ) ≤ 2 * σ * (aa * (Θc + w') + c + (Θc + w')) := by
      have h5 := hz
      rw [Fintype.card_fin] at h5
      exact h5
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * σ)
    calc (z : ℝ) ≤ 2 * σ * (aa * (Θc + w') + c + (Θc + w')) := h3
      _ ≤ 2 * σ * ((aa + 1) * (V + W + c)) := h4
      _ = 2 * (aa + 1) * σ * (V + W + c) := by ring
  set X : ℝ := (b + 1) * (aa + 1) * σ with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hX8 : X ≤ 1 / 8 := by rw [hXdef]; linarith
  have hV2 : V ≤ (b + 1) * W + 2 * X * (V + W) + 2 * (X * c) := by
    have h1 := mul_le_mul_of_nonneg_left hz' (by linarith : (0 : ℝ) ≤ b + 1)
    have h3 : (b + 1) * (2 * (aa + 1) * σ * (V + W + c)) =
        2 * X * (V + W) + 2 * (X * c) := by rw [hXdef]; ring
    linarith
  have hA : 2 * X * (V + W) ≤ (V + W) / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 8 - X) (add_nonneg hV0 hW0)]
  have hgoal : 3 * (b + 1) * (aa + 1) * (W + c * σ) =
      3 * (b + 1) * (aa + 1) * W + 3 * (X * c) := by rw [hXdef]; ring
  have h6 : 6 * (b * W) + 6 * W ≤ 3 * (b + 1) * (aa + 1) * W := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ b + 1) hW0)
      (by linarith : (0 : ℝ) ≤ aa - 1)]
  have hbW : 0 ≤ b * W := mul_nonneg hb hW0
  have hXc : 0 ≤ X * c := mul_nonneg hX0 hc0
  rw [hgoal]
  have hV3 : V ≤ b * W + W + 2 * X * (V + W) + 2 * (X * c) := by linarith
  linarith

/-- **The remaining statement** ([R, Theorem 5.1]): the reinsertion bound `R'(d, h)` on the slots
`ι`, from `M(d, h')` for `2 ≤ h' < h`.  Not proved here. -/
def RStep (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (h : ℕ) : Prop :=
  (∀ h', 2 ≤ h' → h' < h → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h' C ϑ) →
    ∃ L b : ℝ, 0 ≤ b ∧ RPrime p ι h L b

/-- For every `h ≥ 2`: `M_{d-1}(d, h)` from capture and `RStep` at the degrees `≤ h`. -/
theorem mat_of_rstep (hd : 2 ≤ Fintype.card ι) {Lc Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcap : ∀ q, 2 ≤ q → q ≤ Fintype.card ι - 1 → CapI p ι q Lc Cc) (n : ℕ)
    (hstep : ∀ h, 2 ≤ h → h ≤ n → RStep p ι h) :
    ∀ h, 2 ≤ h → h ≤ n → ∃ C ϑ : ℝ, 0 ≤ C ∧ 1 ≤ ϑ ∧ MAt p ι (Fintype.card ι - 1) h C ϑ := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h2 hn
    obtain ⟨L, b, hb, hR⟩ := hstep h h2 hn fun h' h2' hlt => by
      obtain ⟨C, ϑ, hC, hϑ, hM⟩ := ih h' hlt h2' (by omega)
      exact ⟨C, ϑ, hC, by linarith, mfull_of_mat h2' hC (by linarith) hM⟩
    have hR' : RPrime p ι h (max L (max Lc 0)) b := hR.mono (le_max_left _ _) le_rfl
    have hLc : Lc ≤ max L (max Lc 0) := (le_max_left _ _).trans (le_max_right _ _)
    have hL0 : (0 : ℝ) ≤ max L (max Lc 0) := (le_max_right _ _).trans (le_max_right _ _)
    have hb1 : (1 : ℝ) ≤ 1 + Cc * max L (max Lc 0) := by nlinarith [mul_nonneg hCc hL0]
    have haa1 : (1 : ℝ) ≤ (1 + Cc * max L (max Lc 0)) ^ (Fintype.card ι - 1) :=
      one_le_pow₀ hb1
    refine ⟨_, _, ?_, ?_, mat_of_rprime hd h2 hcap hLc hL0 hCc hb hR'⟩
    · positivity
    · have h1 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ 8 * (b + 1) * ((1 + Cc * max L (max Lc 0)) ^ (Fintype.card ι - 1) + 1) := by
        nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤
          (1 + Cc * max L (max Lc 0)) ^ (Fintype.card ι - 1))]
      nlinarith

/-- Common constants. -/
theorem mat_common {m : ℕ} (n : ℕ)
    (hM : ∀ h, 2 ≤ h → h ≤ n → ∃ C ϑ : ℝ, 0 ≤ C ∧ 1 ≤ ϑ ∧ MAt p ι m h C ϑ) :
    ∃ C ϑ : ℝ, 0 ≤ C ∧ 1 ≤ ϑ ∧ ∀ h, 2 ≤ h → h ≤ n → MAt p ι m h C ϑ := by
  induction n with
  | zero => exact ⟨0, 1, le_rfl, le_rfl, fun h h2 hn => by omega⟩
  | succ n ih =>
    obtain ⟨C, ϑ, hC, hϑ, hc⟩ := ih fun h h2 hn => hM h h2 (by omega)
    by_cases hn2 : 2 ≤ n + 1
    · obtain ⟨C', ϑ', hC', hϑ', h'⟩ := hM (n + 1) hn2 le_rfl
      refine ⟨max C C', max ϑ ϑ', hC.trans (le_max_left _ _), hϑ.trans (le_max_left _ _),
        fun h h2 hn => ?_⟩
      rcases Nat.lt_or_ge h (n + 1) with hlt | hge
      · exact (hc h h2 (by omega)).mono (le_max_left _ _) (by linarith) (le_max_left _ _)
      · have hh : h = n + 1 := by omega
        subst hh
        exact h'.mono (le_max_right _ _) (by linarith) (le_max_right _ _)
    · exact ⟨C, ϑ, hC, hϑ, fun h h2 hn => by omega⟩

/-- **`CoreStmt` from capture and the reinsertion bound** ([R, Theorem 7.2], the induction on
`h`): `Cap_q` for `2 ≤ q ≤ d - 1` and `RStep p ι h` for `2 ≤ h ≤ d - 2` give `M_{d-2}(d, h)`,
`2 ≤ h ≤ d - 2`, with common constants. -/
theorem coreStmt_of_rstep
    (hcap : ∀ q, 2 ≤ q → q ≤ Fintype.card ι - 1 → CapAdjoin.CapAdjoinStmt p q)
    (hstep : ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 2 → RStep p ι h) : CoreStmt p ι := by
  rcases Nat.lt_or_ge (Fintype.card ι) 4 with hd | hd
  · exact coreStmt_of_card_le_three (by omega)
  obtain ⟨Lc, Cc, hLc, hCc, hc⟩ := capI_common p (Fintype.card ι - 1) hcap
  have h1 := mat_of_rstep (ι := ι) (by omega) (by linarith : (0 : ℝ) ≤ Cc)
    (fun q h2 hq => hc ι q h2 hq) (Fintype.card ι - 2) hstep
  obtain ⟨C, ϑ, hC, hϑ, hM⟩ := mat_common (Fintype.card ι - 2) h1
  exact ⟨C, ϑ, hC, hϑ, fun h h2 hh => (hM h h2 hh).mono_m (by omega)⟩

/-- **Theorem 1.4 at arity `d`** (quantitative statement and freeness) from capture at the
arities `≤ d - 1` and the reinsertion step `RStep p (Fin d) h`, `2 ≤ h ≤ d - 2`. -/
theorem thm14_of_rstep {d : ℕ} (hd : 3 ≤ d)
    (hcap : ∀ q, 2 ≤ q → q < d → CapAdjoin.CapAdjoinStmt p q)
    (hstep : ∀ h, 2 ≤ h → h ≤ d - 2 → RStep p (Fin d) h) :
    Gen.EstimateStmt p d ∧ Gen.FreeStmt p d := by
  have hcore : CoreStmt p (Fin d) := coreStmt_of_rstep
    (fun q h2 hq => hcap q h2 (by simp at hq; omega))
    (fun h h2 hh => hstep h h2 (by simpa using hh))
  exact ⟨estimateStmt_of_core hd hcore, GenFree.freeStmt_of_core hd hcore⟩

end Main

end RestrictedKAP.PIT.Gen14
