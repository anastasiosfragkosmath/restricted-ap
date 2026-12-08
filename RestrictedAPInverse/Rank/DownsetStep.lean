module

public import RestrictedAPInverse.Rank.Downset

/-!
# The step of the down-set proposition

The step of the down-set proposition ([LukaRank] L536-L564): from the claim for the down-set `F` (maximal
non-empty `I_0 ∈ F`) to the claim for `F ∖ {I_0}`. The constants are the explicit ones of `numeric_step`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

lemma logb_nu_le {p : ℕ} [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (n s : ℕ) :
    Real.logb p (p / (ε / (2 ^ n * (p : ℝ) ^ s))) ≤ s + n + Real.logb p (p / ε) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hν : 0 < ε / (2 ^ n * (p : ℝ) ^ s) := by positivity
  rw [Real.logb_le_iff_le_rpow (by linarith) (div_pos hp0 hν)]
  rw [Real.rpow_add hp0, Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_logb hp0 (by linarith) (div_pos hp0 hε)]
  have h2n : (2 : ℝ) ^ n ≤ (p : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hp2 n
  have hid : (p : ℝ) ^ s * p ^ n * (p / ε) - p / (ε / (2 ^ n * (p : ℝ) ^ s)) =
      ((p : ℝ) ^ n - 2 ^ n) * p ^ s * p / ε := by
    field_simp
  have h0 : 0 ≤ ((p : ℝ) ^ n - 2 ^ n) * (p : ℝ) ^ s * p / ε := by
    apply div_nonneg _ hε.le
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hp0.le
  linarith

lemma logb_nu_nonneg {p : ℕ} [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n s : ℕ) :
    0 ≤ Real.logb p (p / (ε / (2 ^ n * (p : ℝ) ^ s))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hν : 0 < ε / (2 ^ n * (p : ℝ) ^ s) := by positivity
  apply Real.logb_nonneg (by linarith)
  rw [le_div_iff₀ hν]
  have h1 : ε / (2 ^ n * (p : ℝ) ^ s) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ n * (p : ℝ) ^ s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith))
    linarith
  nlinarith

lemma lincomb_linear {p : ℕ} {τ κ : Type} [Fintype τ] [Fintype κ] {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    (b : τ → A) (a : κ → ZMod p) (lam : κ → τ → ZMod p) :
    ∑ t, (∑ k, a k • lam k) t • b t = ∑ k, a k • ∑ t, lam k t • b t := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

section Step

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- **Step of the down-set proposition** ([LukaRank] L536-L564). If Strong holds with constants `Cs, Ds` for every number
of variables `≤ |ι|`, `F` is a down-set, `I_0 ∈ F` is a maximal non-empty element and `F` satisfies the claim with constants
`C, D`, then `F ∖ {I_0}` satisfies it with `C (1 + Cs (C + |ι| + 1)^Ds)` and `D (1 + Ds)`. -/
theorem downClaim_step {Cs : ℝ} {Ds : ℕ} (hCs : 0 < Cs)
    (hS : ∀ j ≤ Fintype.card ι, StrongWith j Cs (Ds : ℝ)) {F : Finset (Finset ι)} (hF : IsDownSet F)
    {I0 : Finset ι} (hI0 : I0 ∈ F) (hne : I0.Nonempty) (hmax : ∀ I ∈ F, I0 ⊆ I → I = I0)
    {C : ℝ} {D : ℕ} (hC : 0 < C) (hD : 1 ≤ D) (h : DownClaimWith F C D) :
    DownClaimWith (F.erase I0) (C * (1 + Cs * (C + Fintype.card ι + 1) ^ Ds)) (D * (1 + Ds)) := by
  intro p _ G _ _ _ d ε hε hε1 r B hB
  obtain ⟨σ, τ, _, _, hσ, hτ, β, Γ, hβ, hΓ, hlam⟩ := h p G d ε hε hε1 r B hB
  have hL := one_le_logb_div (p := p) hε hε1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  choose b hbF hbsum using hΓ
  let Ψ : (τ → ZMod p) → (∀ i, G i) → Fin d → ZMod p := fun μ x => ∑ t, μ t • b t I0 x
  have hΨ : ∀ μ c, IsFormOn p I0 (fun x => Ψ μ x c) := fun μ =>
    isHFormOn_lincomb μ (fun t => b t I0) (fun t => hbF t I0 hI0)
  set s : ℕ := Fintype.card σ with hs
  set n : ℕ := Fintype.card ι with hn
  set ν : ℝ := ε / (2 ^ n * (p : ℝ) ^ s) with hνdef
  have hν : 0 < ν := by positivity
  obtain ⟨κ, _, lamB, hκcard, hlamS, hspan⟩ :=
    exists_span_basis (K := ZMod p) {μ : τ → ZMod p | ν ≤ topBias p (Ψ μ)}
  choose aa haa using hspan
  have hκτ : Fintype.card κ ≤ Fintype.card τ := by
    simpa [Module.finrank_fintype_fun_eq_card] using hκcard
  have hk : ∀ k : κ, ∃ rk : ℕ, (rk : ℝ) ≤ Cs * Real.logb p (p / ν) ^ (Ds : ℝ) ∧
      ∃ (J : Fin rk → Finset ι) (bb : Fin rk → (∀ i, G i) → ZMod p)
        (Λ : Fin rk → (∀ i, G i) → Fin d → ZMod p),
        (∀ t, (J t).Nonempty ∧ J t ⊆ I0 ∧ IsFormOn p (J t) (bb t) ∧
          ∀ c, IsFormOn p (I0 \ J t) (fun x => Λ t x c)) ∧
        ∀ x c, Ψ (lamB k) x c = ∑ t, bb t x * Λ t x c := fun k =>
    strong_apply_columns I0 (hS I0.card (Finset.card_le_univ I0)) rfl (Ψ (lamB k)) (hΨ _) hν (hlamS k)
  choose rk hrk J bb Λ hJ hdec using hk
  -- sizes
  have hLν := logb_nu_le (p := p) hε n s
  have hLν0 := logb_nu_nonneg (p := p) hε hε1 n s
  have hρ : (∑ k : κ, (rk k : ℝ)) ≤ (Fintype.card κ : ℝ) * (Cs * Real.logb p (p / ν) ^ Ds) := by
    calc (∑ k : κ, (rk k : ℝ)) ≤ ∑ _k : κ, Cs * Real.logb p (p / ν) ^ Ds := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := hrk k
          rwa [Real.rpow_natCast] at this
      _ = (Fintype.card κ : ℝ) * (Cs * Real.logb p (p / ν) ^ Ds) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnum := numeric_step hC hCs hD n r hL (Nat.cast_nonneg s) hσ (Nat.cast_nonneg (Fintype.card τ)) hτ
    (Nat.cast_nonneg (Fintype.card κ)) (by exact_mod_cast hκτ) hLν hLν0
    (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _) hρ
  -- the new data
  let β' : (∀ i, G i) → (σ ⊕ (Σ k : κ, Fin (rk k))) → ZMod p := fun x =>
    Sum.elim (β x) (fun q => bb q.1 q.2 x)
  let Γ' : (τ ⊕ (Σ k : κ, Fin (rk k))) → (∀ i, G i) → Fin d → ZMod p := fun t' x =>
    Sum.elim (fun t => ∑ I ∈ F.erase I0, b t I x) (fun q => Λ q.1 q.2 x) t'
  have hβ' : IsMultiaffine β' := by
    refine isMultiaffine_of_components fun i => ?_
    cases i with
    | inl a => exact isMultiaffine_component hβ a
    | inr q => exact isMultiaffine_of_formOn (hJ q.1 q.2).2.2.1
  have hΓ' : ∀ t', FSupp p (F.erase I0) (Γ' t') := by
    intro t'
    cases t' with
    | inl t => exact ⟨b t, fun I hI => hbF t I (Finset.mem_of_mem_erase hI), fun x => rfl⟩
    | inr q =>
      have hJq := hJ q.1 q.2
      have hmem : I0 \ J q.1 q.2 ∈ F.erase I0 := by
        refine Finset.mem_erase.2 ⟨?_, hF I0 hI0 _ Finset.sdiff_subset⟩
        obtain ⟨j, hj⟩ := hJq.1
        intro heq
        have : j ∈ I0 \ J q.1 q.2 := by rw [heq]; exact hJq.2.1 hj
        exact (Finset.mem_sdiff.1 this).2 hj
      refine ⟨fun I x => if I = I0 \ J q.1 q.2 then Λ q.1 q.2 x else 0, fun I _ c => ?_, fun x => ?_⟩
      · by_cases hI : I = I0 \ J q.1 q.2
        · subst hI
          simpa using hJq.2.2.2 c
        · simpa [hI] using isFormOn_zero (p := p) (G := G) I
      · simp [Γ', Finset.sum_ite_eq', hmem]
  refine ⟨σ ⊕ (Σ k : κ, Fin (rk k)), τ ⊕ (Σ k : κ, Fin (rk k)), inferInstance, inferInstance, ?_, ?_, β', Γ', hβ',
    hΓ', fun lam => ?_⟩
  · have : (Fintype.card (σ ⊕ (Σ k : κ, Fin (rk k))) : ℝ) = s + ∑ k : κ, (rk k : ℝ) := by
      simp [Fintype.card_sum, Fintype.card_sigma, hs]
    rw [this]; exact hnum.1
  · have : (Fintype.card (τ ⊕ (Σ k : κ, Fin (rk k))) : ℝ) = Fintype.card τ + ∑ k : κ, (rk k : ℝ) := by
      simp [Fintype.card_sum, Fintype.card_sigma]
    rw [this]; exact hnum.2
  obtain ⟨T, μ, hTμ, hcard⟩ := hlam lam
  let T' : Finset ((σ ⊕ (Σ k : κ, Fin (rk k))) → ZMod p) := Finset.univ.filter fun v' =>
    (fun a => v' (Sum.inl a)) ∈ T ∧ ν ≤ topBias p (Ψ (μ fun a => v' (Sum.inl a)))
  let μ' : ((σ ⊕ (Σ k : κ, Fin (rk k))) → ZMod p) → (τ ⊕ (Σ k : κ, Fin (rk k))) → ZMod p := fun v' t' =>
    Sum.elim (μ fun a => v' (Sum.inl a))
      (fun q => aa (μ fun a => v' (Sum.inl a)) q.1 * v' (Sum.inr q)) t'
  -- the key identity
  have key : ∀ (v' : (σ ⊕ (Σ k : κ, Fin (rk k))) → ZMod p) (x : ∀ i, G i), β' x = v' →
      ν ≤ topBias p (Ψ (μ fun a => v' (Sum.inl a))) →
      ∑ t, μ (fun a => v' (Sum.inl a)) t • Γ t x = ∑ t', μ' v' t' • Γ' t' x := by
    intro v' x hx hν'
    set v : σ → ZMod p := fun a => v' (Sum.inl a) with hv
    have hΓx : ∀ t, Γ t x = b t I0 x + ∑ I ∈ F.erase I0, b t I x := fun t => by
      rw [hbsum t x, ← Finset.add_sum_erase F _ hI0]
    have hΨx : Ψ (μ v) x = ∑ k : κ, aa (μ v) k • Ψ (lamB k) x := by
      have h1 := haa (μ v) hν'
      calc Ψ (μ v) x = ∑ t, μ v t • b t I0 x := rfl
        _ = ∑ t, (∑ k, aa (μ v) k • lamB k) t • b t I0 x := by rw [← h1]
        _ = ∑ k, aa (μ v) k • ∑ t, lamB k t • b t I0 x := lincomb_linear _ _ _
        _ = ∑ k : κ, aa (μ v) k • Ψ (lamB k) x := rfl
    have hvinr : ∀ q : (Σ k : κ, Fin (rk k)), v' (Sum.inr q) = bb q.1 q.2 x := fun q =>
      (congrFun hx (Sum.inr q)).symm
    have hΛ : ∀ k, Ψ (lamB k) x = ∑ t', bb k t' x • Λ k t' x := fun k => by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hdec k x c
    have hdecomp : Ψ (μ v) x =
        ∑ q : (Σ k : κ, Fin (rk k)), (aa (μ v) q.1 * v' (Sum.inr q)) • Λ q.1 q.2 x := by
      rw [hΨx, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΛ k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [hvinr ⟨k, t'⟩, mul_smul]
    have hLs : ∑ t, μ v t • Γ t x = ∑ t, μ v t • (∑ I ∈ F.erase I0, b t I x) + Ψ (μ v) x := by
      simp only [hΓx, smul_add, Finset.sum_add_distrib]
      rw [add_comm]
    rw [hLs, hdecomp]
    simp only [μ', Γ', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [add_comm]
  refine ⟨T', μ', ?_, ?_⟩
  · intro v' hv' x hx
    obtain ⟨hvT, hvb⟩ := (Finset.mem_filter.1 hv').2
    have h1 : β x = fun a => v' (Sum.inl a) := funext fun a => congrFun hx (Sum.inl a)
    rw [hTμ _ hvT x h1, key v' x hx hvb]
  · set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
    have hNnn : 0 ≤ N := Nat.cast_nonneg _
    have hsub : (Finset.univ.filter fun x : (∀ i, G i) => (∑ j, lam j • B j x = 0) ∧ β' x ∉ T') ⊆
        (Finset.univ.filter fun x : (∀ i, G i) => (∑ j, lam j • B j x = 0) ∧ β x ∉ T) ∪
          (T.filter fun v => topBias p (Ψ (μ v)) < ν).biUnion
            (fun v => Finset.univ.filter fun x : (∀ i, G i) => ∑ t, μ v t • Γ t x = 0) := by
      intro x hx
      obtain ⟨hZ, hxT'⟩ := (Finset.mem_filter.1 hx).2
      by_cases hvT : β x ∈ T
      · refine Finset.mem_union.2 (Or.inr ?_)
        refine Finset.mem_biUnion.2 ⟨β x, Finset.mem_filter.2 ⟨hvT, ?_⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        · by_contra hge
          exact hxT' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvT, not_lt.1 hge⟩)
        · exact (hTμ _ hvT x rfl).1 hZ
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ, hvT⟩))
    have hA : ∀ v ∈ T.filter (fun v => topBias p (Ψ (μ v)) < ν),
        ((Finset.univ.filter fun x : (∀ i, G i) => ∑ t, μ v t • Γ t x = 0).card : ℝ) ≤ ν * N := by
      intro v hv
      obtain ⟨hvT, hlt⟩ := Finset.mem_filter.1 hv
      have hLov := card_zero_le_topBias hI0 hne hmax (fun I x => ∑ t, μ v t • b t I x)
        (fun I hI => isHFormOn_lincomb (μ v) (fun t => b t I) (fun t => hbF t I hI))
      have hset : (Finset.univ.filter fun x : (∀ i, G i) => ∑ t, μ v t • Γ t x = 0) =
          Finset.univ.filter fun x : (∀ i, G i) => ∑ I ∈ F, (∑ t, μ v t • b t I x) = 0 := by
        refine Finset.filter_congr fun x _ => ?_
        have : ∑ I ∈ F, (∑ t, μ v t • b t I x) = ∑ t, μ v t • Γ t x := by
          simp only [hbsum, Finset.smul_sum]
          exact Finset.sum_comm
        rw [this]
      rw [hset]
      exact hLov.trans (mul_le_mul_of_nonneg_right hlt.le hNnn)
    have hbad : (((T.filter fun v => topBias p (Ψ (μ v)) < ν).biUnion
        (fun v => Finset.univ.filter fun x : (∀ i, G i) => ∑ t, μ v t • Γ t x = 0)).card : ℝ) ≤
        (p : ℝ) ^ s * (ν * N) := by
      calc _ ≤ ∑ v ∈ T.filter (fun v => topBias p (Ψ (μ v)) < ν),
            ((Finset.univ.filter fun x : (∀ i, G i) => ∑ t, μ v t • Γ t x = 0).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ T.filter (fun v => topBias p (Ψ (μ v)) < ν), ν * N := Finset.sum_le_sum hA
        _ = (T.filter fun v => topBias p (Ψ (μ v)) < ν).card * (ν * N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p : ℝ) ^ s * (ν * N) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (T.filter fun v => topBias p (Ψ (μ v)) < ν).card ≤ Fintype.card (σ → ZMod p) :=
              Finset.card_le_univ _
            rw [Fintype.card_fun, ZMod.card] at this
            exact_mod_cast this
    have hFcard : ((F.erase I0).card : ℝ) = F.card - 1 := by
      rw [Finset.card_erase_of_mem hI0]
      have : 1 ≤ F.card := Finset.card_pos.2 ⟨I0, hI0⟩
      rw [Nat.cast_sub this, Nat.cast_one]
    have hpν : (p : ℝ) ^ s * ν = ε / 2 ^ n := by
      rw [hνdef]; field_simp
    have hν2 : (p : ℝ) ^ s * (ν * N) = ε / 2 ^ n * N := by rw [← mul_assoc, hpν]
    calc _ ≤ (((Finset.univ.filter fun x : (∀ i, G i) => (∑ j, lam j • B j x = 0) ∧ β x ∉ T) ∪
          (T.filter fun v => topBias p (Ψ (μ v)) < ν).biUnion
            (fun v => Finset.univ.filter fun x : (∀ i, G i) => ∑ t, μ v t • Γ t x = 0)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((Finset.univ.filter fun x : (∀ i, G i) => (∑ j, lam j • B j x = 0) ∧ β x ∉ T).card : ℝ) +
          (((T.filter fun v => topBias p (Ψ (μ v)) < ν).biUnion
            (fun v => Finset.univ.filter fun x : (∀ i, G i) => ∑ t, μ v t • Γ t x = 0)).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ ((2 : ℝ) ^ n - F.card) / 2 ^ n * ε * N + ε / 2 ^ n * N := by
          rw [← hν2]; exact add_le_add hcard hbad
      _ = ((2 : ℝ) ^ n - (F.erase I0).card) / 2 ^ n * ε * N := by
          rw [hFcard]; ring

end Step

end RestrictedAPInverse.Rank
