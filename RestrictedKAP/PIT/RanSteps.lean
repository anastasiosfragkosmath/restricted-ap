module

public import RestrictedKAP.PIT.CommonFactorsProofs

/-!
# Reduction of [PIT26, Theorem 1.3], part `Ran_d`, to step lemmas

Source: `docs/pit26.txt` §4.4 "Iteration and random subspaces" (L1031-L1067); the one-halving
estimate is §4.1-§4.3 (L689-L1030), the two-slot halving is §2 (L205-L222).

**Paper's proof of `Ran_d` (L1040-L1067).**  Put `r_j = r 2^{-j}`, `m_j = ⌈2^{j/2}⌉`.  Starting from
the empty list, at scale `j` one has a fixed list `B_j` and a posterior law (the original law
conditioned on the previous events) on which every `a ∈ K` has *relative* partition rank `≤ r_j`
modulo `B_j`.  Draw `m_j` independent copies of `K`; their sum space has relative cap `m_j r_j`,
and `⌈log₂(2 m_j)⌉` halvings (each: cost `C·cap` new factors, one fixed transcript of probability
`≥ p^{-C(1+b)}` on the current law) bring the cap of the sum space to `≤ r_j/2`.  If the final
list is `D`, success of the transcript for the sum space implies the single-copy event
`E_D(K) = {max_{a ∈ K} relrank_D T_a ≤ r_j/2}` for each of the `m_j` independent copies, so
`Pr(E_D(K))^{m_j} ≥ Pr(transcript)` (m_j-th root).  Condition on this event and go to scale `j+1`.
Since `∑_j (1+j) 2^{-j/2} < ∞` the total log-loss is `O(1+b)` and the total cost
`∑_j m_j r_j = O(r)`.

**What is formalized here.**  The probabilistic/bookkeeping iteration is *proved* (conditioning,
chains of halvings, relative-rank subadditivity, numerics of the scales, strong induction on `d`).
The only sorried declarations are

* `halving_step` (the one-halving estimate with the transcript-counting probability bound, the real
  mathematical content: §4.1-§4.3, §2 for `d = 2`);
* `independent_copies_sum` (finite probability: sum of `n` independent copies, `n`-th power
  inequality).

The main result `common_physical_factors_ran_proof` is proved by strong induction on `d` (the
lower-arity hypotheses `Ran_q`, `q < d`, enter only through `halving_step`).
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedAPInverse

/-! ### Vocabulary -/

section Vocab

variable {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- A list of proper physical factors that is *strong* at threshold `L`: independent unaries and
slope `≥ L` on every support `I` with `2 ≤ |I| < d` ([PIT26, L137-L141], "sufficiently strong"
as in `common_physical_factors_relative`). -/
def StrongList (p : ℕ) (L : ℝ) {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) : Prop :=
  ProperFactors p J φ ∧ UnaryIndependent p J φ ∧
    ∀ I : Finset (Fin d), 2 ≤ I.card → I ⊂ Finset.univ → HasSlope p J φ I L

variable {p : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]

/-- The event "every label of `K` has relative partition rank `≤ k` modulo the list `(J, φ)`". -/
def CapEvent (T : Λ → (∀ i, G i) → ZMod p) {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) (k : ℕ) : Set (Submodule (ZMod p) Λ) :=
  {K | ∀ a ∈ K, RelRankLE p J φ (T a) k}

end Vocab

/-! ### Rank bookkeeping (proved) -/

section Rank

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem partitionRankOnLE_mono {α : (∀ i, G i) → ZMod p} {r r' : ℕ} (h : r ≤ r')
    (hα : PartitionRankOnLE p Finset.univ α r) : PartitionRankOnLE p Finset.univ α r' := by
  obtain ⟨s, hs, S, β, γ, h1, h2⟩ := hα
  exact ⟨s, hs.trans h, S, β, γ, h1, h2⟩

theorem relRankLE_mono {m : ℕ} {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p}
    {α : (∀ i, G i) → ZMod p} {k k' : ℕ} (h : k ≤ k') (hα : RelRankLE p J φ α k) :
    RelRankLE p J φ α k' := by
  obtain ⟨E, hE, hI⟩ := hα
  exact ⟨E, partitionRankOnLE_mono h hE, hI⟩

/-- Relative rank modulo the empty list is partition rank. -/
theorem relRankLE_of_partitionRankLE {J : Fin 0 → Finset (Fin d)} {φ : Fin 0 → (∀ i, G i) → ZMod p}
    {α : (∀ i, G i) → ZMod p} {k : ℕ} (h : PartitionRankLE p α k) : RelRankLE p J φ α k := by
  refine ⟨α, (partitionRankOnLE_univ_iff p α k).2 h, ?_⟩
  refine ⟨fun _ => fun _ => 0, fun j => j.elim0, fun x => by simp⟩

/-- Relative rank `0` is membership in the ideal. -/
theorem inIdealOf_of_relRankLE_zero {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {α : (∀ i, G i) → ZMod p}
    (h : RelRankLE p J φ α 0) : InIdealOf p J φ α := by
  obtain ⟨E, ⟨r', hr', S, β, γ, _, hE⟩, hI⟩ := h
  have hr0 : r' = 0 := by omega
  subst hr0
  have hE0 : ∀ x, E x = 0 := fun x => by simp [hE x]
  have := (inIdealOn_univ_iff p J φ (fun x => α x - E x)).1 hI
  obtain ⟨ψ, hψ, he⟩ := this
  exact ⟨ψ, hψ, fun x => by have := he x; simpa [hE0 x] using this⟩

theorem isFormOn_add' {I : Finset (Fin d)} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x + g x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h, hg.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi, hg.2 i hi]; ring⟩

theorem isFormOn_zero' (I : Finset (Fin d)) : IsFormOn p I (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

theorem relRankLE_add {m : ℕ} {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p}
    {α β : (∀ i, G i) → ZMod p} {k₁ k₂ : ℕ} (hα : RelRankLE p J φ α k₁)
    (hβ : RelRankLE p J φ β k₂) : RelRankLE p J φ (fun x => α x + β x) (k₁ + k₂) := by
  obtain ⟨E₁, hE₁, ψ₁, hψ₁, he₁⟩ := hα
  obtain ⟨E₂, hE₂, ψ₂, hψ₂, he₂⟩ := hβ
  refine ⟨fun x => E₁ x + E₂ x, ?_, fun j x => ψ₁ j x + ψ₂ j x, ?_, ?_⟩
  · rw [partitionRankOnLE_univ_iff] at hE₁ hE₂ ⊢
    exact PRLE_add hE₁ hE₂
  · intro j hj
    have h1 : IsFormOn p (Finset.univ \ J j) (ψ₁ j) := hψ₁ j (Finset.mem_univ _)
    have h2 : IsFormOn p (Finset.univ \ J j) (ψ₂ j) := hψ₂ j (Finset.mem_univ _)
    exact isFormOn_add' h1 h2
  · intro x
    have h1 := he₁ x
    have h2 := he₂ x
    simp only [mul_add, Finset.sum_add_distrib, ← h1, ← h2]
    ring

theorem relRankLE_zero {m : ℕ} (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p) :
    RelRankLE p J φ (fun _ => 0) 0 := by
  refine ⟨fun _ => 0, ⟨0, le_rfl, Fin.elim0, fun _ _ => 0, fun _ _ => 0, fun j => j.elim0,
    fun x => by simp⟩, fun _ x => 0, fun j hj => ?_, fun x => by simp⟩
  exact isFormOn_zero' _

/-- Subadditivity of relative partition rank along a sum of labels. -/
theorem relRankLE_sum {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]
    {T : Λ → (∀ i, G i) → ZMod p} (hT : IsTensorPencil p T)
    {m : ℕ} (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p) :
    ∀ (n : ℕ) (x : Fin n → Λ) (k : Fin n → ℕ), (∀ i, RelRankLE p J φ (T (x i)) (k i)) →
      RelRankLE p J φ (T (∑ i, x i)) (∑ i, k i) := by
  have hT0 : T 0 = fun _ => 0 := by
    funext y
    have := hT.1 0 0 y
    simpa using this
  intro n
  induction n with
  | zero => intro x k _; simpa [hT0] using relRankLE_zero J φ
  | succ n ih =>
    intro x k h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1 := relRankLE_add (h 0) (ih (fun i => x i.succ) (fun i => k i.succ) (fun i => h i.succ))
    have : T (x 0 + ∑ i : Fin n, x i.succ) = fun y => T (x 0) y + T (∑ i : Fin n, x i.succ) y := by
      funext y; exact hT.1 _ _ y
    rw [this]
    exact h1

end Rank

/-! ### Finite probability: helpers -/

section Prob

variable {p : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]

theorem prob_nonneg (μ : RandomSubspace p Λ) (S : Set (Submodule (ZMod p) Λ)) : 0 ≤ μ.prob S :=
  Finset.sum_nonneg fun K _ => μ.nonneg K

theorem prob_mono (μ : RandomSubspace p Λ) {S S' : Set (Submodule (ZMod p) Λ)} (h : S ⊆ S') :
    μ.prob S ≤ μ.prob S' := by
  classical
  unfold RandomSubspace.prob
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun K _ _ => μ.nonneg K
  intro K hK
  simp only [Finset.mem_filter] at hK ⊢
  exact ⟨hK.1, h hK.2⟩

theorem prob_eq_one_of_supp_subset (μ : RandomSubspace p Λ) {S : Set (Submodule (ZMod p) Λ)}
    (h : μ.supp ⊆ S) : μ.prob S = 1 := by
  classical
  unfold RandomSubspace.prob
  rw [Finset.filter_true_of_mem]
  · have := μ.sum_eq_one
    simpa [Finsupp.sum] using this
  · intro K hK
    exact h (by simpa [RandomSubspace.supp] using hK)

open Classical in
theorem prob_eq_sum (μ : RandomSubspace p Λ) (t : Finset (Submodule (ZMod p) Λ))
    (ht : μ.weight.support ⊆ t) (F : Set (Submodule (ZMod p) Λ)) :
    μ.prob F = ∑ K ∈ t, if K ∈ F then μ.weight K else 0 := by
  unfold RandomSubspace.prob
  rw [Finset.sum_filter]
  apply Finset.sum_subset ht
  intro K _ hK
  have : μ.weight K = 0 := by simpa using hK
  simp [this]

open Classical in
/-- Conditioning a random subspace on an event of positive probability. -/
theorem condition_exists (μ : RandomSubspace p Λ) (S : Set (Submodule (ZMod p) Λ))
    (h : 0 < μ.prob S) :
    ∃ ν : RandomSubspace p Λ, (∀ K ∈ ν.supp, K ∈ μ.supp ∧ K ∈ S) ∧
      ∀ F, ν.prob F * μ.prob S = μ.prob (F ∩ S) := by
  set c : ℝ := (μ.prob S)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 h
  have hcS : c * μ.prob S = 1 := inv_mul_cancel₀ h.ne'
  let w : Submodule (ZMod p) Λ →₀ ℝ := c • Finsupp.filter (· ∈ S) μ.weight
  have hw : ∀ K, w K = if K ∈ S then c * μ.weight K else 0 := by
    intro K
    simp [w, Finsupp.filter_apply]
  have hwsupp : w.support ⊆ μ.weight.support := by
    intro K hK
    rw [Finsupp.mem_support_iff] at hK ⊢
    rw [hw] at hK
    by_contra h0
    apply hK
    simp [h0]
  have hsum : ∀ F : Set (Submodule (ZMod p) Λ),
      (∑ K ∈ μ.weight.support, if K ∈ F then w K else 0) * μ.prob S = μ.prob (F ∩ S) := by
    intro F
    rw [prob_eq_sum μ μ.weight.support le_rfl (F ∩ S), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro K _
    by_cases hF : K ∈ F <;> by_cases hS : K ∈ S <;> simp [hF, hS, hw]
    calc c * μ.weight K * μ.prob S = (c * μ.prob S) * μ.weight K := by ring
      _ = _ := by rw [hcS, one_mul]
  have hone : (∑ K ∈ μ.weight.support, w K) = 1 := by
    have := hsum Set.univ
    simp only [Set.mem_univ, ite_true, Set.univ_inter] at this
    exact mul_right_cancel₀ h.ne' (this.trans (one_mul _).symm)
  let ν : RandomSubspace p Λ :=
    ⟨w, fun K => by rw [hw]; split_ifs
                    · exact mul_nonneg hc0.le (μ.nonneg K)
                    · exact le_rfl,
     by
      simp only [Finsupp.sum]
      rw [← hone]
      exact Finset.sum_subset hwsupp (fun K _ hK => by simpa using hK)⟩
  refine ⟨ν, ?_, ?_⟩
  · intro K hK
    have hK' : w K ≠ 0 := hK
    rw [hw] at hK'
    by_cases hS : K ∈ S
    · refine ⟨?_, hS⟩
      simp only [hS, ite_true] at hK'
      intro h0
      apply hK'
      show c * μ.weight K = 0
      simp [show μ.weight K = 0 from h0]
    · simp [hS] at hK'
  · intro F
    rw [prob_eq_sum ν μ.weight.support hwsupp F]
    exact hsum F

end Prob

/-! ### Step lemmas (sorried) -/

section Steps

-- `independent_copies_sum` moved to `RestrictedKAP.PIT.RanStepsProved`.

/-- The statement of one **random halving** at arity `d`, for thresholds `L`, `C`
(see `halving_step`). -/
def HalvingStatement (p d : ℕ) [Fact p.Prime] (L C : ℝ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L J₀ φ₀ →
      ∀ (μ : RandomSubspace p Λ) (ρ : ℝ), 0 ≤ ρ →
        (∀ K ∈ μ.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
        ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
          StrongList p L J₁ φ₁ ∧ (m₁ : ℝ) ≤ m₀ + C * ρ ∧
          (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)))) ≤
            μ.prob (CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊)

-- `halving_step` (old-route statement, never proved and unused) was deleted on 2026-12-19.

end Steps

/-! ### Assembly: halving chain, one scale, all scales (proved) -/

section Assembly

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {L C : ℝ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {T : Λ → (∀ i, G i) → ZMod p}

/-- `t` successive halvings on conditioned laws. -/
theorem halving_chain (hC : 0 < C) (hH : HalvingStatement p d L C) (hT : IsTensorPencil p T) :
    ∀ (t : ℕ) (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L J₀ φ₀ → ∀ (ν : RandomSubspace p Λ) (ρ : ℝ), 0 ≤ ρ →
      (∀ K ∈ ν.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p)
        (F : Set (Submodule (ZMod p) Λ)),
        StrongList p L J₁ φ₁ ∧ (m₁ : ℝ) ≤ m₀ + 2 * C * ρ ∧
        ((p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ))))) ^ t ≤ ν.prob F ∧
        F ⊆ CapEvent T J₁ φ₁ ⌊ρ / 2 ^ t⌋₊ := by
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set q : ℝ := (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)))) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp1 _
  intro t
  induction t with
  | zero =>
    intro m₀ J₀ φ₀ hs ν ρ hρ hcap
    refine ⟨m₀, J₀, φ₀, {K | K ∈ ν.supp}, hs, by nlinarith, ?_, ?_⟩
    · rw [prob_eq_one_of_supp_subset ν (S := {K | K ∈ ν.supp}) fun K hK => hK]; simp
    · intro K hK a ha
      simpa using hcap K hK a ha
  | succ t ih =>
    intro m₀ J₀ φ₀ hs ν ρ hρ hcap
    obtain ⟨m', J', φ', hs', hm', hprob⟩ := hH G Λ T hT m₀ J₀ φ₀ hs ν ρ hρ hcap
    set E₁ := CapEvent T J' φ' ⌊ρ / 2⌋₊ with hE₁
    have hpos : 0 < ν.prob E₁ := lt_of_lt_of_le hq0 hprob
    obtain ⟨ν₁, hsupp, hcond⟩ := condition_exists ν E₁ hpos
    obtain ⟨m₁, J₁, φ₁, F', hs₁, hm₁, hp₁, hF'⟩ := ih m' J' φ' hs' ν₁ (ρ / 2) (by positivity)
      (fun K hK a ha => (hsupp K hK).2 a ha)
    refine ⟨m₁, J₁, φ₁, F' ∩ E₁, hs₁, ?_, ?_, ?_⟩
    · have : (m₁ : ℝ) ≤ m' + 2 * C * (ρ / 2) := hm₁
      linarith
    · have h1 := hcond F'
      rw [pow_succ]
      calc q ^ t * q ≤ ν₁.prob F' * ν.prob E₁ := mul_le_mul hp₁ hprob hq0.le (prob_nonneg _ _)
        _ = ν.prob (F' ∩ E₁) := h1
    · intro K hK
      have h2 := hF' hK.1
      have e : ρ / 2 / 2 ^ t = ρ / 2 ^ (t + 1) := by rw [pow_succ]; ring
      rw [e] at h2
      exact h2

-- `one_scale` moved to `RestrictedKAP.PIT.RanStepsProved`.

/-! ### Numerics of the scales -/

section Numerics

/-- `a_J = 2^{J/2}`. -/
def sc (J : ℕ) : ℝ := (2 : ℝ) ^ ((J : ℝ) / 2)

theorem sc_ge_one (J : ℕ) : 1 ≤ sc J :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem sc_mul_self (J : ℕ) : sc J * sc J = 2 ^ J := by
  unfold sc
  rw [← Real.rpow_add (by norm_num)]
  have : (J : ℝ) / 2 + (J : ℝ) / 2 = (J : ℝ) := by ring
  rw [this, Real.rpow_natCast]

theorem sc_inv (J : ℕ) : (sc J)⁻¹ = (2 : ℝ) ^ (-(J : ℝ) / 2) := by
  unfold sc
  rw [← Real.rpow_neg (by norm_num)]
  congr 1
  ring

/-- `n_J = ⌈2^{J/2}⌉`. -/
def nsc (J : ℕ) : ℕ := ⌈sc J⌉₊

theorem nsc_ge_one (J : ℕ) : 1 ≤ nsc J := by
  unfold nsc
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith [sc_ge_one J])).ne'

theorem sc_le_nsc (J : ℕ) : sc J ≤ nsc J := Nat.le_ceil _

theorem nsc_le_two_sc (J : ℕ) : (nsc J : ℝ) ≤ 2 * sc J := by
  have h1 : (nsc J : ℝ) < sc J + 1 := Nat.ceil_lt_add_one (by linarith [sc_ge_one J])
  linarith [sc_ge_one J]

theorem nsc_le_pow (J : ℕ) : nsc J ≤ 2 ^ J := by
  unfold nsc
  apply Nat.ceil_le.2
  have : sc J ≤ (2 : ℝ) ^ (J : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)])
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

theorem clog_nsc_le (J : ℕ) : Nat.clog 2 (2 * nsc J) ≤ J + 1 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), pow_succ]
  have := nsc_le_pow J
  omega

/-- the per-scale cost `(1+J) 2^{-J/2}` -/
def eJ (J : ℕ) : ℝ := (1 + (J : ℝ)) * (2 : ℝ) ^ (-(J : ℝ) / 2)

theorem eJ_pos (J : ℕ) : 0 < eJ J := by unfold eJ; positivity

theorem clog_div_le (J : ℕ) : (Nat.clog 2 (2 * nsc J) : ℝ) / (nsc J : ℝ) ≤ eJ J := by
  have ha := sc_ge_one J
  have hn : (0 : ℝ) < nsc J := by exact_mod_cast nsc_ge_one J
  rw [div_le_iff₀ hn]
  have h1 : (Nat.clog 2 (2 * nsc J) : ℝ) ≤ J + 1 := by exact_mod_cast clog_nsc_le J
  unfold eJ
  rw [← sc_inv]
  have h2 : (J + 1 : ℝ) ≤ (1 + J) * (sc J)⁻¹ * nsc J := by
    have : 1 ≤ (sc J)⁻¹ * nsc J := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]
      linarith [sc_le_nsc J]
    nlinarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  linarith

theorem nsc_mul_le (J : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (nsc J : ℝ) * (r / 2 ^ J) ≤ 2 * r * eJ J := by
  have ha := sc_ge_one J
  have h1 := nsc_le_two_sc J
  have hJ : (1:ℝ) ≤ 1 + J := by linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  have e : (nsc J : ℝ) * (r / 2 ^ J) ≤ 2 * r * (sc J)⁻¹ := by
    rw [← sc_mul_self]
    have h3 : (nsc J : ℝ) * (r / (sc J * sc J)) ≤ 2 * sc J * (r / (sc J * sc J)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    refine h3.trans (le_of_eq ?_)
    field_simp
  refine e.trans ?_
  unfold eJ
  rw [← sc_inv]
  have : 0 ≤ 2 * r * (sc J)⁻¹ := by positivity
  nlinarith [inv_pos.2 (by linarith : 0 < sc J)]

end Numerics

theorem strongList_empty (p : ℕ) [Fact p.Prime] {d : ℕ} {G : Fin d → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (L : ℝ) (J : Fin 0 → Finset (Fin d))
    (φ : Fin 0 → (∀ i, G i) → ZMod p) : StrongList p L J φ := by
  refine ⟨fun j => j.elim0, fun i c _ _ j => j.elim0, ?_⟩
  intro I _ _ W _ hpos
  exfalso
  have : Subsingleton W := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have := Module.finrank_zero_of_subsingleton (R := ZMod p) (M := W)
  omega

-- `all_scales` moved to `RestrictedKAP.PIT.RanStepsProved`.

end Assembly

/-! ### The main theorem -/

-- `ran_induction` moved to `RestrictedKAP.PIT.RanStepsProved`.

end RestrictedKAP.PIT.RanSteps

namespace RestrictedKAP.PIT.CommonFactors

-- `common_physical_factors_ran_proof` moved to `RestrictedKAP.PIT.RanStepsProved`.


end RestrictedKAP.PIT.CommonFactors
