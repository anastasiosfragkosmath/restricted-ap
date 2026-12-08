module

public import RestrictedAPInverse.Mil26F.MultBogRounds
public import RestrictedAPInverse.Mil26F.MultBogIndexLogM

/-!
# [Mil26] `multbogstep`: the iteration, with the data of the final stage
`multbog_rounds_ext` is `MultBogR.multbog_rounds` ([Mil26] L1432-L1436, L1642-L1648; `MultBogRounds.lean`) with two more
conclusions that the proof of `multbogstep` uses at its end (L1645) and that `multbog_rounds` does not export:

* `(o'.𝒟.filter Nonempty).card = 0`: in the final output every component of `V'_x` has the empty coordinate set (the down-set
  `𝒟` has no nonempty member left), hence is zero (`V'_adm`): the final domains are `C_x ∩ L_x` only;
* `log (Mf + 1) ≤ K' (1 + r + log (M + 1))^{E'}`: the number `Mf` of forms of the final output is `exp(r^{O(1)})`
  (`logM_step`), which is what makes the pigeonhole on the index sets quasipolynomial.

The proof is that of `multbog_rounds` with these two clauses added to the induction (the constants `K, E` of the first part are
those of `multbog_rounds`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.MultBogR

open Finset RestrictedAPInverse Mil26E Module

/-- The size `32 D₀ r + RV₁` of the next stage is polynomial in `r`. -/
lemma round_size_bound (D₀ r Rpp RV₁ : ℕ) {Kp Ap : ℝ} (hAp : 0 ≤ Ap) (hRV₁ : RV₁ = 8 * D₀ * (r + r * Rpp))
    (hRpp' : (Rpp : ℝ) ≤ Kp * (1 + (r : ℝ)) ^ Ap) :
    (((32 * D₀ * r) + RV₁ : ℕ) : ℝ) ≤ (8 * D₀ * (5 + Kp)) * (1 + (r : ℝ)) ^ (Ap + 1) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hu : 1 ≤ (1 + (r : ℝ)) ^ Ap := one_le_rpow_one_add hr0 hAp
  have hr'cast : (((32 * D₀ * r) + RV₁ : ℕ) : ℝ) = 32 * D₀ * r + 8 * D₀ * (r + r * Rpp) := by
    rw [hRV₁]; push_cast; ring
  rw [hr'cast, Real.rpow_add_one (by linarith)]
  have hRp0 : (0 : ℝ) ≤ Rpp := Nat.cast_nonneg _
  have h1 : (r : ℝ) ≤ 1 + r := by linarith
  have h3 : (0 : ℝ) ≤ (1 + (r : ℝ)) ^ Ap := by linarith
  have h4 : (0 : ℝ) ≤ 8 * D₀ := by positivity
  have h5 : (r : ℝ) * (5 + Rpp) ≤ (1 + r) * (5 * (1 + (r : ℝ)) ^ Ap + Kp * (1 + (r : ℝ)) ^ Ap) := by
    have : (5 + (Rpp : ℝ)) ≤ 5 * (1 + (r : ℝ)) ^ Ap + Kp * (1 + (r : ℝ)) ^ Ap := by nlinarith
    exact mul_le_mul h1 this (by positivity) (by positivity)
  calc 32 * (D₀ : ℝ) * r + 8 * D₀ * (r + r * Rpp) = 8 * D₀ * ((r : ℝ) * (5 + Rpp)) := by ring
    _ ≤ 8 * D₀ * ((1 + r) * (5 * (1 + (r : ℝ)) ^ Ap + Kp * (1 + (r : ℝ)) ^ Ap)) :=
      mul_le_mul_of_nonneg_left h5 h4
    _ = 8 * D₀ * (5 + Kp) * ((1 + (r : ℝ)) ^ Ap * (1 + r)) := by ring

/-- The bound for `Rb`. -/
lemma rb_step (D₀ r RV₁ Rb₀ : ℕ) {K₁ Ap K₀ A₀ : ℝ} (hK₁0 : 0 ≤ K₁) (hAp : 0 ≤ Ap) (hK₀ : 0 ≤ K₀) (hA₀ : 0 ≤ A₀)
    (hr'le : (((32 * D₀ * r) + RV₁ : ℕ) : ℝ) ≤ K₁ * (1 + (r : ℝ)) ^ (Ap + 1))
    (hRb₀ : (Rb₀ : ℝ) ≤ K₀ * (1 + (((32 * D₀ * r + RV₁ : ℕ)) : ℝ)) ^ A₀) :
    ((13 * ((32 * D₀ * r) + RV₁) + Rb₀ : ℕ) : ℝ) ≤
      (13 * K₁ + K₀ * (1 + K₁) ^ A₀) * (1 + (r : ℝ)) ^ (max (Ap + 1) ((Ap + 1) * A₀)) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcomp := pb_comp (x := (r : ℝ)) (y := ((32 * D₀ * r + RV₁ : ℕ) : ℝ)) hK₁0 (by linarith) hK₀ hA₀ hr0
    (Nat.cast_nonneg _) hr'le hRb₀
  have hsum := pb_add (K := 13 * K₁) (A := Ap + 1) (K' := K₀ * (1 + K₁) ^ A₀) (A' := (Ap + 1) * A₀)
    (x := (r : ℝ)) (by positivity) (by positivity) hr0
    (y := 13 * (((32 * D₀ * r) + RV₁ : ℕ) : ℝ)) (z := (Rb₀ : ℝ))
    (by nlinarith [hr'le]) (by simpa [mul_assoc] using hcomp)
  push_cast at hsum ⊢
  exact hsum

/-- The bound for `log (Mf + 1)`. -/
lemma m_step {K₁ Ap Km Am K₀' A₀' x y₁ y₂ z : ℝ} (hK₁0 : 0 ≤ K₁) (hAp : 0 ≤ Ap) (hKm : 0 ≤ Km)
    (hK₀' : 0 ≤ K₀') (hA₀' : 0 ≤ A₀') (hx0 : 0 ≤ x) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (h₁ : y₁ ≤ K₁ * (1 + x) ^ (Ap + 1)) (h₂ : y₂ ≤ Km * (1 + x) ^ Am)
    (hz : z ≤ K₀' * (1 + (y₁ + y₂)) ^ A₀') :
    z ≤ K₀' * (1 + (K₁ + Km)) ^ A₀' * (1 + x) ^ (max (Ap + 1) Am * A₀') := by
  have hysum := pb_add (K := K₁) (A := Ap + 1) (K' := Km) (A' := Am) (x := x) hK₁0 hKm hx0 h₁ h₂
  exact pb_comp (x := x) (y := y₁ + y₂) (by positivity) (le_trans (by linarith) (le_max_left (Ap + 1) Am))
    hK₀' hA₀' hx0 (by linarith) hysum hz

open Classical in
/-- **`Mil26.multbogstep`: the iteration, with the end data of the final stage** (see the module docstring). -/
theorem multbog_rounds_ext (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0 < k)
    (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ε * Lam n ≤ 1 / 8 →
    ∃ K E K' E' : ℝ, 0 ≤ K ∧ 0 ≤ E ∧ 0 ≤ K' ∧ 0 ≤ E' ∧
    ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
      (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
      (H : Type) [AddCommGroup H] [Module (ZMod p) H] (M R RV : ℕ) (o : MLBogOut p k M R RV G₀ G)
      (_hdown : Rank.IsDownSet o.𝒟) (_hn : (o.𝒟.filter fun J => J.Nonempty).card = n)
      (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀),
      (∀ x ∈ X, IsMultilinearOn (o.Svar x).zeroSet (φ x)) → StageResp o φ X ε (2 ^ n) →
      ∃ (Φ : ℕ → G₀ → (∀ i, G i) → H) (A : ℕ → Finset G₀) (Dm : ℕ → G₀ → Set (∀ i, G i)) (ρ : ℕ → ℕ) (Rb : ℕ)
        (Mf Rf RVf : ℕ) (o' : MLBogOut p k Mf Rf RVf G₀ G),
        Φ 0 = φ ∧ A 0 = X ∧ (∀ a, Dm 0 a = (o.Svar a).zeroSet) ∧ (∀ a, Dm n a = (o'.Svar a).zeroSet) ∧
        (∀ t < n, ρ t ≤ Rb) ∧
        (∀ t < n, ∀ a ∈ A (t + 1),
          2 * (Finset.univ.filter fun x => ¬ MultBog.GoodP (MultBog.MLVar p G) (ρ t) (A t) (Φ t) (Φ (t + 1))
            (Dm (t + 1)) a x).card < Fintype.card G₀) ∧
        (∀ a ∈ A n, IsMultilinearOn (o'.Svar a).zeroSet (Φ n a)) ∧
        Rf + RVf ≤ Rb ∧ (Rb : ℝ) ≤ K * (1 + ((R + RV : ℕ) : ℝ)) ^ E ∧
        StageResp o' (Φ n) (A n) (ε * Lam n) 1 ∧
        (o'.𝒟.filter fun J => J.Nonempty).card = 0 ∧
        Real.log ((Mf : ℝ) + 1) ≤ K' * (1 + (((R + RV : ℕ) : ℝ) + Real.log ((M : ℝ) + 1))) ^ E' := by
  induction n with
  | zero =>
    intro ε hε hεL
    refine ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro G₀ _ _ _ G _ _ _ H _ _ M R RV o hdown hn φ X hmult hresp
    refine ⟨fun _ => φ, fun _ => X, fun _ a => (o.Svar a).zeroSet, fun _ => 0, R + RV, M, R, RV, o,
      rfl, rfl, fun a => rfl, fun a => rfl, fun t ht => absurd ht (Nat.not_lt_zero t),
      fun t ht => absurd ht (Nat.not_lt_zero t), hmult, le_rfl, ?_, ?_, hn, ?_⟩
    · rw [Real.rpow_one, one_mul]
      linarith
    · have : ε * Lam 0 = ε := by simp [Lam]
      rw [this]
      simpa using hresp
    · have hr0 : (0 : ℝ) ≤ ((R + RV : ℕ) : ℝ) := Nat.cast_nonneg _
      have hl0 : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith)
      rw [Real.rpow_one, one_mul]
      linarith
  | succ n ih =>
    intro ε hε hεL
    have hLam1 := one_le_Lam (n + 1)
    have hε8 : ε ≤ 1 / 8 := by nlinarith
    obtain ⟨C, CV, AV, hCV, hAV, hprop⟩ := inductivemlbogstep_prop k hk
    obtain ⟨C₁, e₁, C₂, e₂, hC₁, he₁, hC₂, he₂, hP⟩ := hprop p (2 ^ (n + 1)) hIH
    set D₀ : ℕ := 2 ^ (n + 1) with hD₀
    have hD1 : 1 ≤ D₀ := Nat.one_le_two_pow
    have hε' : 0 < 70 * 8 ^ (n + 1) * ε := by positivity
    have hLam : 70 * 8 ^ (n + 1) * ε * Lam n = ε * Lam (n + 1) := by simp only [Lam]; ring
    obtain ⟨K₀, A₀, K₀', A₀', hK₀, hA₀, hK₀', hA₀', hsub⟩ :=
      ih (70 * 8 ^ (n + 1) * ε) hε' (by rw [hLam]; exact hεL)
    obtain ⟨Kp, Ap, hKp, hAp, hRpp⟩ := rpp_bound p C hCV hAV hC₁ he₁ hε hε8 D₀
    obtain ⟨Km, Am, hKm, hAm, hMstep⟩ := logM_step p C hC₂ he₂ hε hε8 D₀
    have hDR : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD1
    -- the polynomial bound for one round
    set K₁ : ℝ := 8 * D₀ * (5 + Kp) with hK₁
    have hK₁0 : 0 ≤ K₁ := by positivity
    refine ⟨13 * K₁ + K₀ * (1 + K₁) ^ A₀, max (Ap + 1) ((Ap + 1) * A₀),
      K₀' * (1 + (K₁ + Km)) ^ A₀', max (Ap + 1) Am * A₀', by positivity, ?_, by positivity,
      mul_nonneg (le_trans (by linarith) (le_max_left _ _)) hA₀', ?_⟩
    · exact le_trans (by linarith) (le_max_left _ _)
    intro G₀ _ _ _ G _ _ _ H _ _ M R RV o hdown hn φ X hmult hresp
    set r : ℕ := R + RV with hr
    have hne : ∃ J ∈ o.𝒟, J.Nonempty := by
      have : 0 < (o.𝒟.filter fun J => J.Nonempty).card := by omega
      obtain ⟨J, hJ⟩ := Finset.card_pos.1 this
      exact ⟨J, (Finset.mem_filter.1 hJ).1, (Finset.mem_filter.1 hJ).2⟩
    obtain ⟨d, hdI, hd𝒟, hdadm, hSv, hResp⟩ := o.exists_nextData (H := H) (Nat.le_add_right R RV)
      (Nat.le_add_left RV R) hdown hne
    have hmultd : ∀ x ∈ X, IsMultilinearOn (d.Svar x).zeroSet (φ x) := by
      intro x hx
      rw [hSv x]
      exact hmult x hx
    have hrespd : d.RespHyp φ X ε D₀ := by
      unfold MLBogData.RespHyp
      intro d' h2 h3
      have := hresp d' h2 (by rw [hD₀]; omega)
      simpa only [hResp] using this
    obtain ⟨m', Rpp, M₁, RV₁, o₁, A₁, ψ, x₁, hM₁, hRV₁, hm'pos, hm'b, hRppb, hD𝒟, hcard, hmultψ, hP2, hresp'⟩ :=
      hP G₀ G H M r d hdI hdadm φ X hmultd hD1 hε hε8 hrespd
    -- the down-set and the count of nonempty members of the next stage
    have hdown₁ : Rank.IsDownSet o₁.𝒟 := by
      rw [hD𝒟]
      exact isDownSet_erase_of_max d.down d.I_max
    have hn₁ : (o₁.𝒟.filter fun J => J.Nonempty).card = n := by
      rw [hD𝒟, Finset.filter_erase, Finset.card_erase_of_mem
        (Finset.mem_filter.2 ⟨d.I_mem, hdI⟩), hd𝒟, hn]
      rfl
    -- the respectedness for the next stage
    have hη := propEta_le_eps p C hε D₀ r
    have hresp₁ : StageResp o₁ ψ A₁ (70 * 8 ^ (n + 1) * ε) (2 ^ n) := by
      intro d' h2 h3
      have h := resp_next (G₀ := G₀) (fun _ q => o₁.Resp ψ q) hD1 hε hη A₁ hcard
        (fun dd h2 h3 => hresp' dd h2 h3) d' h2 (by rw [hD₀]; omega)
      have e : 70 * (D₀ : ℝ) ^ 3 * ε = 70 * 8 ^ (n + 1) * ε := by
        have h8 : ((2 : ℝ) ^ (n + 1)) ^ 3 = 8 ^ (n + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hD₀]; push_cast; rw [h8]
      rw [e] at h
      exact h
    obtain ⟨Φ', A', Dm', ρ', Rb₀, Mf, Rf, RVf, o', hΦ0, hA0, hDm0, hDmn, hρ', hr', hmult', hRf, hRb₀, hresp'',
      hD0, hMb⟩ :=
      hsub G₀ G H M₁ (32 * D₀ * r) RV₁ o₁ hdown₁ hn₁ ψ A₁ hmultψ hresp₁
    -- the bounds
    have hRpp' := hRpp r (Rpp : ℝ) hRppb
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hr'le : (((32 * D₀ * r) + RV₁ : ℕ) : ℝ) ≤ K₁ * (1 + (r : ℝ)) ^ (Ap + 1) :=
      round_size_bound D₀ r Rpp RV₁ hAp hRV₁ hRpp'
    have hR₁le : r ≤ 32 * D₀ * r := by nlinarith
    have hρ₀ : 2 * (32 * D₀ * r) + RV₁ + 10 * r ≤ 13 * ((32 * D₀ * r) + RV₁) := by omega
    have hsum := rb_step D₀ r RV₁ Rb₀ hK₁0 (by linarith) hK₀ hA₀ hr'le hRb₀
    -- the bound for the number of forms
    have hlogM₁ : Real.log ((M₁ : ℝ) + 1) ≤ Km * (1 + ((r : ℝ) + Real.log ((M : ℝ) + 1))) ^ Am := by
      rw [hM₁]
      exact hMstep M r m' hm'pos hm'b
    have hlm : 0 ≤ Real.log ((M : ℝ) + 1) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith)
    set x : ℝ := (r : ℝ) + Real.log ((M : ℝ) + 1) with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    have hrx : (r : ℝ) ≤ x := by rw [hx]; linarith
    have hr'x : (((32 * D₀ * r) + RV₁ : ℕ) : ℝ) ≤ K₁ * (1 + x) ^ (Ap + 1) :=
      hr'le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hK₁0)
    have hlM₁0 : 0 ≤ Real.log ((M₁ : ℝ) + 1) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _; linarith)
    have hcomp2 := m_step hK₁0 (by linarith) hKm hK₀' hA₀' hx0 (Nat.cast_nonneg _) hlM₁0 hr'x hlogM₁ hMb
    refine ⟨fun t => match t with | 0 => φ | t + 1 => Φ' t, fun t => match t with | 0 => X | t + 1 => A' t,
      fun t => match t with | 0 => (fun a => (o.Svar a).zeroSet) | t + 1 => Dm' t,
      fun t => match t with | 0 => 2 * (32 * D₀ * r) + RV₁ + 10 * r | t + 1 => ρ' t,
      13 * ((32 * D₀ * r) + RV₁) + Rb₀, Mf, Rf, RVf, o', rfl, rfl, fun a => rfl, hDmn, ?_, ?_, hmult', ?_, ?_, ?_,
      hD0, ?_⟩
    · intro t ht
      cases t with
      | zero => exact Nat.le_add_right_of_le hρ₀
      | succ t => exact Nat.le_add_left_of_le (hρ' t (by omega))
    · intro t ht a ha
      cases t with
      | zero =>
        have hDm1 : Dm' 0 = fun a => (o₁.Svar a).zeroSet := funext hDm0
        have hA1 : A' 0 = A₁ := hA0
        have hΦ1 : Φ' 0 = ψ := hΦ0
        show 2 * (Finset.univ.filter fun x => ¬ MultBog.GoodP (MultBog.MLVar p G)
          (2 * (32 * D₀ * r) + RV₁ + 10 * r) X φ (Φ' 0) (Dm' 0) a x).card < Fintype.card G₀
        have ha' : a ∈ A' 0 := ha
        rw [hA1] at ha'
        obtain ⟨h1, h2⟩ := hP2 a ha'
        rw [hDm1, hΦ1]
        refine MultBog.card_not_goodP_lt (Var := MultBog.MLVar p G) (fun x => d.RespTriple φ X (a, x, x₁))
          (by exact_mod_cast h1) (fun x hx => ⟨hx.1, hx.2.1, (h2 x hx).1⟩)
      | succ t => exact hr' t (by omega) a ha
    · exact Nat.le_add_left_of_le hRf
    · have := hsum
      push_cast at this ⊢
      exact this
    · show StageResp o' (Φ' n) (A' n) (ε * Lam (n + 1)) 1
      rw [← hLam]
      exact hresp''
    · refine hcomp2.trans (le_of_eq ?_)
      rw [hx]

end RestrictedAPInverse.Mil26F.MultBogR
