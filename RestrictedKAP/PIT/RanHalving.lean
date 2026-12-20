module

public import RestrictedKAP.PIT.RanSteps

/-!
# The random halving step of `Ran_d` ([PIT26, §2, §4.1-§4.4])

Target: `RestrictedKAP.PIT.RanSteps.halving_step`.

What is proved here (no `sorry`):

* `exists_transcript_prob` : the transcript-counting principle of [PIT26, L1040-L1053]: if every
  subspace in the support has a transcript in a finite alphabet `A`, one fixed transcript covers
  probability `≥ 1/|A|`.
* `TranscriptHalving p d L C N` : the *deterministic* one-halving statement with a decodable
  transcript (`N` ambient labels and one choice in an alphabet of size `N`), and
  `halvingStatement_of_transcript` : it implies `HalvingStatement p d L C` (for `N ≤ C`).
* `transcript_two` : `TranscriptHalving p 2 L 2 1` for every `L` and every `p ≥ 3`, i.e. the matrix
  halving of [PIT26, L205-L222] relative to an arbitrary list of proper (unary) factors, with the
  transcript "one label of maximal restricted rank"; hence `halvingStatement_two` and
  `halving_step_two` (the case `d = 2` of `halving_step`, for every starting list).
* `halving_step_of_high` : `halving_step` follows from `HalvingHighStmt p`, the deterministic
  transcript statement at arities `d ≥ 3` (not proved here: it is §4.1-§4.3 of the paper).
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Halving
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedAPInverse Module

/-! ### Transcript counting -/

section Counting

variable {p : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]

open Classical in
/-- **Transcript counting** ([PIT26, L1040-L1053]).  If every subspace in the support of `μ` lies in
one of the events `S a`, `a` in a finite alphabet `A`, then some `S a` has probability
`≥ 1 / |A|`. -/
theorem exists_transcript_prob (μ : RandomSubspace p Λ) {A : Type} [Fintype A]
    (S : A → Set (Submodule (ZMod p) Λ)) (h : ∀ K ∈ μ.supp, ∃ a, K ∈ S a) :
    ∃ a, 1 ≤ (Fintype.card A : ℝ) * μ.prob (S a) := by
  have h1 : (1 : ℝ) ≤ ∑ a, μ.prob (S a) := by
    have e : ∀ a, μ.prob (S a) = ∑ K ∈ μ.weight.support, if K ∈ S a then μ.weight K else 0 :=
      fun a => prob_eq_sum μ _ le_rfl _
    simp only [e]
    rw [Finset.sum_comm]
    have hone : ∑ K ∈ μ.weight.support, μ.weight K = 1 := by
      have := μ.sum_eq_one
      simpa [Finsupp.sum] using this
    rw [← hone]
    refine Finset.sum_le_sum fun K hK => ?_
    obtain ⟨a, ha⟩ := h K (by simpa [RandomSubspace.supp] using hK)
    have h2 : (if K ∈ S a then μ.weight K else 0) ≤ ∑ a, if K ∈ S a then μ.weight K else 0 :=
      Finset.single_le_sum (f := fun a => if K ∈ S a then μ.weight K else 0)
        (fun a _ => by
          split_ifs
          · exact μ.nonneg K
          · exact le_rfl) (Finset.mem_univ a)
    simpa [ha] using h2
  by_contra hcon
  push_neg at hcon
  rcases isEmpty_or_nonempty A with hA | hA
  · simp at h1
    linarith
  · have h2 : ∑ a, (Fintype.card A : ℝ) * μ.prob (S a) < ∑ _a : A, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hcon a)
    rw [← Finset.mul_sum] at h2
    have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
    nlinarith

theorem exists_mem_of_prob_pos (μ : RandomSubspace p Λ) (S : Set (Submodule (ZMod p) Λ))
    (h : 0 < μ.prob S) : ∃ K ∈ μ.supp, K ∈ S := by
  classical
  by_contra hcon
  push_neg at hcon
  have : μ.prob S = 0 := by
    unfold RandomSubspace.prob
    apply Finset.sum_eq_zero
    intro K hK
    simp only [Finset.mem_filter] at hK
    exact absurd hK.2 (hcon K (by simpa [RandomSubspace.supp] using hK.1))
  linarith

end Counting

/-! ### The deterministic halving with a transcript -/

/-- **Deterministic one-halving with a decodable transcript** (the content of [PIT26, §4.1-§4.3]
together with the encoding claim of L1040-L1053).  For a pencil `T`, a strong list `(J₀, φ₀)` and
`ρ ≥ 0` there is a *decoder* from transcripts (`N` ambient labels and one choice in an alphabet of
size `N`) to lists, depending only on `(T, J₀, φ₀, ρ)`, such that every subspace `K` all of whose
labels have relative rank `≤ ⌊ρ⌋` modulo the old list has a transcript whose decoded list is
strong, has length `≤ m₀ + C ρ`, and gives all labels of `K` relative rank `≤ ⌊ρ/2⌋`. -/
def TranscriptHalving (p d : ℕ) [Fact p.Prime] (L C : ℝ) (N : ℕ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ (m₁ : (Fin N → Λ) × Fin N → ℕ) (J₁ : ∀ t, Fin (m₁ t) → Finset (Fin d))
        (φ₁ : ∀ t, Fin (m₁ t) → (∀ i, G i) → ZMod p),
        ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
          ∃ t, StrongList p L (J₁ t) (φ₁ t) ∧ (m₁ t : ℝ) ≤ m₀ + C * ρ ∧
            ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊

/-- Transcript counting turns the deterministic halving with transcripts into the random
halving. -/
theorem halvingStatement_of_transcript {p d : ℕ} [Fact p.Prime] {L C : ℝ} {N : ℕ}
    (hN : (N : ℝ) ≤ C) (h : TranscriptHalving p d L C N) : HalvingStatement p d L C := by
  classical
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs μ ρ hρ hcap
  obtain ⟨m₁, J₁, φ₁, hdec⟩ := h G Λ T hT m₀ J₀ φ₀ hs ρ hρ
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1.le
  set S : (Fin N → Λ) × Fin N → Set (Submodule (ZMod p) Λ) := fun t =>
    {K | StrongList p L (J₁ t) (φ₁ t) ∧ (m₁ t : ℝ) ≤ m₀ + C * ρ ∧
      ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊} with hS
  obtain ⟨t, ht⟩ := exists_transcript_prob μ S (fun K hK => hdec K (hcap K hK))
  set b := Module.finrank (ZMod p) Λ with hb
  -- the number of transcripts
  have hcardN : Fintype.card ((Fin N → Λ) × Fin N) ≤ p ^ (N * (1 + b)) := by
    have hΛ : Fintype.card Λ = p ^ b := by
      have := Module.card_eq_pow_finrank (K := ZMod p) (V := Λ)
      rwa [ZMod.card] at this
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hΛ]
    calc (p ^ b) ^ N * N ≤ (p ^ b) ^ N * p ^ N :=
          Nat.mul_le_mul_left _ (Nat.lt_pow_self hp1).le
      _ = p ^ (N * (1 + b)) := by ring
  have hcard : (Fintype.card ((Fin N → Λ) × Fin N) : ℝ) ≤ (p : ℝ) ^ (C * (1 + (b : ℝ))) := by
    have h1 : (Fintype.card ((Fin N → Λ) × Fin N) : ℝ) ≤ ((p ^ (N * (1 + b)) : ℕ) : ℝ) := by
      exact_mod_cast hcardN
    refine h1.trans ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp1'
    push_cast
    have : (0 : ℝ) ≤ 1 + (b : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right hN this
  have hpos : 0 < μ.prob (S t) := by
    by_contra hneg
    have h0 : μ.prob (S t) = 0 := le_antisymm (not_lt.1 hneg) (prob_nonneg _ _)
    rw [h0] at ht
    linarith
  obtain ⟨K₀, _, hK₀⟩ := exists_mem_of_prob_pos μ (S t) hpos
  refine ⟨m₁ t, J₁ t, φ₁ t, hK₀.1, hK₀.2.1, ?_⟩
  have hmono : μ.prob (S t) ≤ μ.prob (CapEvent T (J₁ t) (φ₁ t) ⌊ρ / 2⌋₊) :=
    prob_mono μ (fun K hK => hK.2.2)
  refine le_trans ?_ hmono
  set x : ℝ := C * (1 + (b : ℝ)) with hx
  have hxpos : 0 < (p : ℝ) ^ x := Real.rpow_pos_of_pos hp0 _
  rw [Real.rpow_neg hp0.le, inv_le_iff_one_le_mul₀' hxpos]
  calc (1 : ℝ) ≤ (Fintype.card ((Fin N → Λ) × Fin N) : ℝ) * μ.prob (S t) := ht
    _ ≤ (p : ℝ) ^ x * μ.prob (S t) := mul_le_mul_of_nonneg_right hcard (prob_nonneg _ _)

/-! ### Two slots -/

section Abstract

variable {F : Type*} [Field F] {L R : Type*} [AddCommGroup L] [Module F L] [AddCommGroup R]
  [Module F R] [FiniteDimensional F R]

/-- A bilinear form whose restriction to `A × B` has rank `r` is a sum of `r` products of linear
forms on `A × B`. -/
theorem exists_decomp (β : L →ₗ[F] R →ₗ[F] F) (A : Submodule F L) (B : Submodule F R) :
    ∃ (c : Fin (finrank F (LinearMap.range (β.domRestrict₁₂ A B))) → L →ₗ[F] F)
      (g : Fin (finrank F (LinearMap.range (β.domRestrict₁₂ A B))) → R →ₗ[F] F),
      ∀ u ∈ A, ∀ w ∈ B, β u w = ∑ i, c i u * g i w := by
  classical
  set ν := β.domRestrict₁₂ A B with hν
  set W := LinearMap.range ν with hW
  haveI : Module.Free F W := Module.Free.of_divisionRing F W
  set b := Module.finBasis F W with hb
  have hνe : ∀ u' : A, ν u' = ∑ i, (b.coord i (ν.rangeRestrict u')) • (b i : B →ₗ[F] F) := by
    intro u'
    have h1 := congrArg (Submodule.subtype W) (b.sum_repr (ν.rangeRestrict u'))
    rw [map_sum] at h1
    simp only [map_smul, Submodule.subtype_apply] at h1
    exact h1.symm
  choose c hc using fun i => LinearMap.exists_extend (p := A) ((b.coord i) ∘ₗ ν.rangeRestrict)
  choose g hg using fun i => LinearMap.exists_extend (p := B) (b i : B →ₗ[F] F)
  refine ⟨c, g, fun u hu w hw => ?_⟩
  have e1 : β u w = ν ⟨u, hu⟩ ⟨w, hw⟩ := rfl
  rw [e1, hνe]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := LinearMap.congr_fun (hc i) ⟨u, hu⟩
  have h2 := LinearMap.congr_fun (hg i) ⟨w, hw⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 h2
  rw [h1, h2]

end Abstract

section Two

variable {p : ℕ} [Fact p.Prime] {G : Fin 2 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)]

theorem isFormOn_bilin (β : G 0 →ₗ[ZMod p] G 1 →ₗ[ZMod p] ZMod p) :
    IsFormOn p Finset.univ (fun x : ∀ i, G i => β (x 0) (x 1)) := by
  refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
  · beta_reduce
    rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)]
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    · simp [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

variable [∀ i, Fintype (G i)]

theorem prod_split {S : Finset (Fin 2)} (h1 : S.Nonempty) (h2 : Sᶜ.Nonempty)
    {β γ : (∀ i, G i) → ZMod p} (hβ : IsFormOn p S β) (hγ : IsFormOn p Sᶜ γ) :
    ∃ (c : G 0 → ZMod p) (g : G 1 →ₗ[ZMod p] ZMod p), ∀ u w,
      β (pt u w) * γ (pt u w) = c u * g w := by
  rcases fin2_cases _ h1 h2 with rfl | rfl
  · rw [compl_zero] at hγ
    refine ⟨fun u => β (pt u 0), formLin hγ (i := 1) (by simp) 0, fun u w => ?_⟩
    rw [formLin_apply]
    have e1 : β (pt u w) = β (pt u 0) :=
      hβ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_zero])
    have e2 : γ (pt u w) = γ (Function.update 0 1 w) :=
      hγ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_one])
    rw [e1, e2]
  · rw [compl_one] at hγ
    refine ⟨fun u => γ (pt u 0), formLin hβ (i := 1) (by simp) 0, fun u w => ?_⟩
    rw [formLin_apply]
    have e1 : γ (pt u w) = γ (pt u 0) :=
      hγ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_zero])
    have e2 : β (pt u w) = β (Function.update 0 1 w) :=
      hβ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_one])
    rw [e1, e2, mul_comm]

open Classical in
/-- The evaluation map of the unary factors of the list on slot `i`. -/
def slotMap {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) (i : Fin 2) : G i →ₗ[ZMod p] (Fin m → ZMod p) :=
  LinearMap.pi fun j =>
    if h : J j = {i} then formLin (hP j).2.2 (i := i) (by rw [h]; simp) 0 else 0

/-- The common kernel of the unary factors of the list on slot `i`. -/
def slotKer {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) (i : Fin 2) : Submodule (ZMod p) (G i) :=
  LinearMap.ker (slotMap hP i)

theorem factor_vanish {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) {u : G 0} {w : G 1} (hu : u ∈ slotKer hP 0)
    (hw : w ∈ slotKer hP 1) (j : Fin m) : φ j (pt u w) = 0 := by
  classical
  rcases fin2_cases _ (hP j).1 (hP j).2.1 with h | h
  · have h1 : slotMap hP 0 u j = 0 := by
      have : slotMap hP 0 u = 0 := hu
      rw [this]; rfl
    simp only [slotMap, LinearMap.pi_apply, h, dite_true, formLin_apply] at h1
    rw [← h1]
    exact (hP j).2.2.1 _ _ (fun i hi => by rw [h] at hi; simp at hi; subst hi; simp [pt_zero])
  · have h1 : slotMap hP 1 w j = 0 := by
      have : slotMap hP 1 w = 0 := hw
      rw [this]; rfl
    simp only [slotMap, LinearMap.pi_apply, h, dite_true, formLin_apply] at h1
    rw [← h1]
    exact (hP j).2.2.1 _ _ (fun i hi => by rw [h] at hi; simp at hi; subst hi; simp [pt_one])

theorem slotKer_codim {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) :
    finrank (ZMod p) (G 0 ⧸ slotKer hP 0) + finrank (ZMod p) (G 1 ⧸ slotKer hP 1) ≤ m := by
  classical
  have e : ∀ i, finrank (ZMod p) (G i ⧸ slotKer hP i) =
      finrank (ZMod p) (LinearMap.range (slotMap hP i)) := fun i =>
    (slotMap hP i).quotKerEquivRange.finrank_eq
  rw [e 0, e 1]
  have hsupp : ∀ i, ∀ c ∈ LinearMap.range (slotMap hP i), ∀ j, J j ≠ {i} → c j = 0 := by
    rintro i _ ⟨u, rfl⟩ j hj
    simp [slotMap, hj]
  have hinf : LinearMap.range (slotMap hP 0) ⊓ LinearMap.range (slotMap hP 1) = ⊥ := by
    rw [eq_bot_iff]
    rintro c ⟨h0, h1⟩
    rw [Submodule.mem_bot]
    funext j
    by_cases hj : J j = {0}
    · exact hsupp 1 c h1 j (by rw [hj]; decide)
    · exact hsupp 0 c h0 j hj
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (slotMap hP 0))
    (LinearMap.range (slotMap hP 1))
  rw [hinf, finrank_bot, add_zero] at h1
  rw [← h1]
  have := Submodule.finrank_le
    (LinearMap.range (slotMap hP 0) ⊔ LinearMap.range (slotMap hP 1))
  simpa using this

/-- Relative rank `≤ k` modulo a list of unary factors bounds the rank of the restriction to the
kernels of the list. -/
theorem restr_rank_of_relRank {m : ℕ} {J : Fin m → Finset (Fin 2)}
    {φ : Fin m → (∀ i, G i) → ZMod p} (hP : ProperFactors p J φ) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p Finset.univ f) {k : ℕ} (h : RelRankLE p J φ f k) :
    finrank (ZMod p)
      (LinearMap.range ((bl hf).domRestrict₁₂ (slotKer hP 0) (slotKer hP 1))) ≤ k := by
  classical
  obtain ⟨E, hE, ψ, _, he⟩ := h
  rw [partitionRankOnLE_univ_iff] at hE
  obtain ⟨r', hr', S, β, γ, hS, eE⟩ := hE
  choose c g hcg using fun j => prod_split (hS j).1 (hS j).2.1 (hS j).2.2.1 (hS j).2.2.2
  have hrange : LinearMap.range ((bl hf).domRestrict₁₂ (slotKer hP 0) (slotKer hP 1)) ≤
      Submodule.span (ZMod p) (Set.range fun j => (g j) ∘ₗ (slotKer hP 1).subtype) := by
    rintro _ ⟨u, rfl⟩
    have : (bl hf).domRestrict₁₂ (slotKer hP 0) (slotKer hP 1) u =
        ∑ j, c j u • ((g j) ∘ₗ (slotKer hP 1).subtype) := by
      ext w
      have h1 := he (pt (u : G 0) (w : G 1))
      have h2 : ∑ j, φ j (pt (u : G 0) (w : G 1)) * ψ j (pt (u : G 0) (w : G 1)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [factor_vanish hP u.2 w.2 j, zero_mul]
      rw [h2, sub_eq_zero, eE] at h1
      rw [LinearMap.domRestrict₁₂_apply, bl_apply, h1]
      simp [hcg]
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  calc _ ≤ finrank (ZMod p)
        (Submodule.span (ZMod p) (Set.range fun j => (g j) ∘ₗ (slotKer hP 1).subtype)) :=
        Submodule.finrank_mono hrange
    _ ≤ Fintype.card (Fin r') := finrank_range_le_card _
    _ ≤ k := by simpa using hr'

/-- The canonical list of unary factors cutting out `A × B`: it is proper, independent, and its
ideal contains every bilinear form vanishing on `A × B` (`unary_ideal` with independence). -/
theorem unary_list (A : Submodule (ZMod p) (G 0)) (B : Submodule (ZMod p) (G 1)) :
    ∃ (J : Fin (finrank (ZMod p) (G 0 ⧸ A) + finrank (ZMod p) (G 1 ⧸ B)) → Finset (Fin 2))
      (φ : Fin (finrank (ZMod p) (G 0 ⧸ A) + finrank (ZMod p) (G 1 ⧸ B)) →
        (∀ i, G i) → ZMod p),
      ProperFactors p J φ ∧ UnaryIndependent p J φ ∧
      ∀ f : (∀ i, G i) → ZMod p, ∀ hf : IsFormOn p Finset.univ f,
        (∀ u ∈ A, ∀ w ∈ B, bl hf u w = 0) → InIdealOf p J φ f := by
  classical
  haveI : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective A.mkQ (by simp)
  obtain ⟨σ', hσ'⟩ := LinearMap.exists_rightInverse_of_surjective B.mkQ (by simp)
  have hσ1 : ∀ q, A.mkQ (σ q) = q := fun q => by simpa using congrArg (fun g => g q) hσ
  have hσ1' : ∀ q, B.mkQ (σ' q) = q := fun q => by simpa using congrArg (fun g => g q) hσ'
  set e := Module.finBasis (ZMod p) (G 0 ⧸ A) with he
  set e' := Module.finBasis (ZMod p) (G 1 ⧸ B) with he'
  let ℓ : Fin (finrank (ZMod p) (G 0 ⧸ A)) → G 0 →ₗ[ZMod p] ZMod p :=
    fun i => (e.coord i) ∘ₗ A.mkQ
  let ℓ' : Fin (finrank (ZMod p) (G 1 ⧸ B)) → G 1 →ₗ[ZMod p] ZMod p :=
    fun i => (e'.coord i) ∘ₗ B.mkQ
  let Pr : G 0 →ₗ[ZMod p] G 0 := LinearMap.id - σ ∘ₗ A.mkQ
  let Pr' : G 1 →ₗ[ZMod p] G 1 := LinearMap.id - σ' ∘ₗ B.mkQ
  have hPr : ∀ u, Pr u ∈ A := fun u => by
    rw [← Submodule.ker_mkQ A, LinearMap.mem_ker]
    show A.mkQ (u - σ (A.mkQ u)) = 0
    rw [map_sub, hσ1, sub_self]
  have hPr' : ∀ w, Pr' w ∈ B := fun w => by
    rw [← Submodule.ker_mkQ B, LinearMap.mem_ker]
    show B.mkQ (w - σ' (B.mkQ w)) = 0
    rw [map_sub, hσ1', sub_self]
  have hdec : ∀ u, u = Pr u + ∑ i, ℓ i u • σ (e i) := fun u => by
    have h1 : σ (A.mkQ u) = ∑ i, ℓ i u • σ (e i) := by
      conv_lhs => rw [← e.sum_repr (A.mkQ u)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    rw [← h1]; simp [Pr]
  have hdec' : ∀ w, w = Pr' w + ∑ i, ℓ' i w • σ' (e' i) := fun w => by
    have h1 : σ' (B.mkQ w) = ∑ i, ℓ' i w • σ' (e' i) := by
      conv_lhs => rw [← e'.sum_repr (B.mkQ w)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    rw [← h1]; simp [Pr']
  have hℓ : ∀ i i', ℓ i (σ (e i')) = if i' = i then 1 else 0 := fun i i' => by
    show e.coord i (A.mkQ (σ (e i'))) = _
    rw [hσ1]
    simp [Finsupp.single_apply]
  have hℓ' : ∀ i i', ℓ' i (σ' (e' i')) = if i' = i then 1 else 0 := fun i i' => by
    show e'.coord i (B.mkQ (σ' (e' i'))) = _
    rw [hσ1']
    simp [Finsupp.single_apply]
  refine ⟨Fin.append (fun _ => {0}) (fun _ => {1}),
    Fin.append (fun i x => ℓ i (x 0)) (fun k x => ℓ' k (x 1)), ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      refine ⟨Finset.singleton_nonempty _, ?_, isFormOn_slot 0 (ℓ i)⟩
      rw [compl_zero]; exact Finset.singleton_nonempty _
    · simp only [Fin.append_left, Fin.append_right]
      refine ⟨Finset.singleton_nonempty _, ?_, isFormOn_slot 1 (ℓ' k)⟩
      rw [compl_one]; exact Finset.singleton_nonempty _
  · intro _ c _ hsum j
    have hsum' : ∀ x : ∀ i, G i,
        ∑ i, c (Fin.castAdd _ i) * ℓ i (x 0) + ∑ k, c (Fin.natAdd _ k) * ℓ' k (x 1) = 0 := by
      intro x
      have := hsum x
      rw [Fin.sum_univ_add] at this
      simpa only [Fin.append_left, Fin.append_right] using this
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · have := hsum' (pt (σ (e i)) 0)
      simpa [pt_zero, pt_one, hℓ] using this
    · have := hsum' (pt 0 (σ' (e' k)))
      simpa [pt_zero, pt_one, hℓ'] using this
  · intro f hf hv
    refine ⟨Fin.append (fun i x => bl hf (σ (e i)) (x 1))
      (fun k x => bl hf (Pr (x 0)) (σ' (e' k))), ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun k => ?_) j
      · simp only [Fin.append_left]
        rw [compl_zero]; exact isFormOn_slot 1 (bl hf (σ (e i)))
      · simp only [Fin.append_left, Fin.append_right]
        rw [compl_one]
        exact isFormOn_slot 0 ((bl hf).flip (σ' (e' k)) ∘ₗ Pr)
    · intro x
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [form_eq_bl hf x]
      have h1 : bl hf (Pr (x 0)) (Pr' (x 1)) = 0 := hv _ (hPr _) _ (hPr' _)
      generalize x 0 = u at h1 ⊢
      generalize x 1 = w at h1 ⊢
      have key : bl hf u w = bl hf (Pr u + ∑ i, ℓ i u • σ (e i)) w := by rw [← hdec u]
      have key2 : bl hf (Pr u) w = bl hf (Pr u) (Pr' w + ∑ i, ℓ' i w • σ' (e' i)) := by
        rw [← hdec' w]
      rw [key]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, h1, zero_add] at key2
      rw [key2]
      ring

/-- If `f` is a sum of `r ≤ k` products of linear forms on `A × B` and the ideal of the list
contains the bilinear forms vanishing on `A × B`, then `f` has relative rank `≤ k`. -/
theorem relRank_of_decomp {A : Submodule (ZMod p) (G 0)} {B : Submodule (ZMod p) (G 1)} {m : ℕ}
    {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hI : ∀ f : (∀ i, G i) → ZMod p, ∀ hf : IsFormOn p Finset.univ f,
      (∀ u ∈ A, ∀ w ∈ B, bl hf u w = 0) → InIdealOf p J φ f)
    {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) {r k : ℕ} (hr : r ≤ k)
    (c : Fin r → G 0 →ₗ[ZMod p] ZMod p) (g : Fin r → G 1 →ₗ[ZMod p] ZMod p)
    (h : ∀ u ∈ A, ∀ w ∈ B, bl hf u w = ∑ i, c i u * g i w) : RelRankLE p J φ f k := by
  classical
  set E : (∀ i, G i) → ZMod p := fun x => ∑ i, c i (x 0) * g i (x 1) with hE
  refine ⟨E, (partitionRankOnLE_univ_iff p E k).2 ⟨r, hr, fun _ => {0}, fun i x => c i (x 0),
    fun i x => g i (x 1), fun i => ⟨Finset.singleton_nonempty _, ?_, isFormOn_slot 0 (c i), ?_⟩,
    fun x => rfl⟩, (inIdealOn_univ_iff p J φ _).2 ?_⟩
  · rw [compl_zero]; exact Finset.singleton_nonempty _
  · rw [compl_zero]; exact isFormOn_slot 1 (g i)
  · set γ : G 0 →ₗ[ZMod p] G 1 →ₗ[ZMod p] ZMod p := bl hf - ∑ i, (c i).smulRight (g i) with hγ
    have hγa : ∀ u w, γ u w = bl hf u w - ∑ i, c i u * g i w := by
      intro u w
      simp [hγ, LinearMap.sum_apply]
    have hform : IsFormOn p Finset.univ (fun x => f x - E x) := by
      have h1 := isFormOn_bilin γ
      have h2 : (fun x : ∀ i, G i => γ (x 0) (x 1)) = fun x => f x - E x := by
        funext x
        rw [hγa, ← form_eq_bl hf x]
      rwa [h2] at h1
    refine hI _ hform (fun u hu w hw => ?_)
    rw [bl_apply]
    show f (pt u w) - ∑ i, c i (pt u w 0) * g i (pt u w 1) = 0
    rw [pt_zero, pt_one, ← bl_apply hf, h u hu w hw, sub_self]

/-- **The matrix halving relative to a list, with its one-label transcript** ([PIT26, L205-L222]):
`TranscriptHalving` at `d = 2` with `C = 2`, `N = 1`, for every threshold `L` (there is no slope
condition at `d = 2`) and every starting list of proper factors. -/
theorem transcript_two (hp : 3 ≤ p) (L : ℝ) : TranscriptHalving p 2 L 2 1 := by
  classical
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  haveI : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  have hP := hs.1
  set U0 := slotKer hP 0 with hU0
  set U1 := slotKer hP 1 with hU1
  set ν : Λ → U0 →ₗ[ZMod p] U1 →ₗ[ZMod p] ZMod p := fun a =>
    (bl (hT.2 a)).domRestrict₁₂ U0 U1 with hν
  set Aa : Λ → Submodule (ZMod p) (G 0) := fun a => (LinearMap.ker (ν a)).map U0.subtype
    with hAa
  set Ba : Λ → Submodule (ZMod p) (G 1) := fun a => (LinearMap.ker (ν a).flip).map U1.subtype
    with hBa
  choose J φ hPF hUI hId using fun a => unary_list (Aa a) (Ba a)
  refine ⟨fun t => finrank (ZMod p) (G 0 ⧸ Aa (t.1 0)) + finrank (ZMod p) (G 1 ⧸ Ba (t.1 0)),
    fun t => J (t.1 0), fun t => φ (t.1 0), ?_⟩
  intro K hK
  haveI : Nonempty K := ⟨0⟩
  obtain ⟨⟨a, haK⟩, hmax⟩ :=
    Finite.exists_max (fun x : K => finrank (ZMod p) (LinearMap.range (ν x)))
  set v0 := finrank (ZMod p) (LinearMap.range (ν a)) with hv0
  have hv0ρ : v0 ≤ ⌊ρ⌋₊ := restr_rank_of_relRank hP (hT.2 a) (hK a haK)
  have hfl : ((⌊ρ⌋₊ : ℕ) : ℝ) ≤ ρ := Nat.floor_le hρ
  refine ⟨(fun _ => a, 0), ⟨hPF a, hUI a, ?_⟩, ?_, ?_⟩
  · intro I hI2 hIss
    exfalso
    have := Finset.card_lt_card hIss
    simp at this
    omega
  · show ((finrank (ZMod p) (G 0 ⧸ Aa a) + finrank (ZMod p) (G 1 ⧸ Ba a) : ℕ) : ℝ) ≤ _
    have h1 := Submodule.finrank_quotient_add_finrank (Aa a)
    have h2 := Submodule.finrank_quotient_add_finrank (Ba a)
    have h3 : finrank (ZMod p) (Aa a) = finrank (ZMod p) (LinearMap.ker (ν a)) :=
      Submodule.finrank_map_subtype_eq _ _
    have h4 : finrank (ZMod p) (Ba a) = finrank (ZMod p) (LinearMap.ker (ν a).flip) :=
      Submodule.finrank_map_subtype_eq _ _
    have h5 : v0 + finrank (ZMod p) (LinearMap.ker (ν a)) = finrank (ZMod p) U0 :=
      LinearMap.finrank_range_add_finrank_ker _
    have h6 : v0 + finrank (ZMod p) (LinearMap.ker (ν a).flip) = finrank (ZMod p) U1 :=
      pk_finrank_range_add_ker_flip _
    have h7 := Submodule.finrank_quotient_add_finrank U0
    have h8 := Submodule.finrank_quotient_add_finrank U1
    have h9 : finrank (ZMod p) (G 0 ⧸ U0) + finrank (ZMod p) (G 1 ⧸ U1) ≤ m₀ :=
      slotKer_codim hP
    have h10 : finrank (ZMod p) (G 0 ⧸ Aa a) + finrank (ZMod p) (G 1 ⧸ Ba a) ≤ m₀ + 2 * v0 := by
      omega
    have h11 : ((finrank (ZMod p) (G 0 ⧸ Aa a) + finrank (ZMod p) (G 1 ⧸ Ba a) : ℕ) : ℝ) ≤
        ((m₀ + 2 * v0 : ℕ) : ℝ) := by exact_mod_cast h10
    have h12 : (v0 : ℝ) ≤ ⌊ρ⌋₊ := by exact_mod_cast hv0ρ
    refine h11.trans ?_
    push_cast
    linarith
  · intro x hx
    show RelRankLE p (J a) (φ a) (T x) ⌊ρ / 2⌋₊
    have hkey := pk_key (ν a) (ν x) (by
      intro c
      have e : c • ν a + ν x = ν (c • a + x) := by
        ext u w
        simp only [hν, LinearMap.domRestrict₁₂_apply, bl_apply, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul]
        rw [hT.1, pencil_smul T hT.1]
      rw [e]
      exact hmax ⟨c • a + x, K.add_mem (K.smul_mem c haK) hx⟩)
    rw [ZMod.card] at hkey
    obtain ⟨c', g', hdec⟩ := exists_decomp (ν x) (LinearMap.ker (ν a)) (LinearMap.ker (ν a).flip)
    choose c hc using fun i => LinearMap.exists_extend (p := U0) (c' i)
    choose g hg using fun i => LinearMap.exists_extend (p := U1) (g' i)
    have hrk : finrank (ZMod p) (LinearMap.range
        ((ν x).domRestrict₁₂ (LinearMap.ker (ν a)) (LinearMap.ker (ν a).flip))) ≤ ⌊ρ / 2⌋₊ := by
      apply Nat.le_floor
      have h1 := le_trans (Nat.mul_le_mul_right _ hp) hkey
      have h2 := Nat.cast_le (α := ℝ) |>.2 (h1.trans hv0ρ)
      have h3 : (0 : ℝ) ≤ (finrank (ZMod p) (LinearMap.range
        ((ν x).domRestrict₁₂ (LinearMap.ker (ν a)) (LinearMap.ker (ν a).flip))) : ℕ) :=
        Nat.cast_nonneg _
      push_cast at h2
      linarith
    refine relRank_of_decomp (hId a) (hT.2 x) hrk c g ?_
    rintro _ ⟨u0, hu0, rfl⟩ _ ⟨w0, hw0, rfl⟩
    have h1 := hdec u0 hu0 w0 hw0
    have e1 : ∀ i, c i (U0.subtype u0) = c' i u0 := fun i => LinearMap.congr_fun (hc i) u0
    have e2 : ∀ i, g i (U1.subtype w0) = g' i w0 := fun i => LinearMap.congr_fun (hg i) w0
    simp only [e1, e2]
    exact h1

/-- **One random halving at arity two**, for every threshold `L`, with `C = 2`. -/
theorem halvingStatement_two (hp : 3 ≤ p) (L : ℝ) : HalvingStatement p 2 L 2 :=
  halvingStatement_of_transcript (by norm_num) (transcript_two hp L)

end Two

/-! ### The step lemma -/

/-- The case `d = 2` of `RestrictedKAP.PIT.RanSteps.halving_step` (unconditional). -/
theorem halving_step_two (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ L C : ℝ, 0 < C ∧ HalvingStatement p 2 L C :=
  ⟨0, 2, by norm_num, halvingStatement_two (by omega) 0⟩

/-- **What remains of `halving_step`**: for `3 ≤ d < p`, given `Ran_q` for `2 ≤ q < d`, the
deterministic one-halving with a decodable transcript of `N = N(p,d)` ambient labels
([PIT26, §4.1-§4.3, L1040-L1053]).  Not proved here. -/
def HalvingHighStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → CommonFactorsRan p q) →
    ∃ (L C : ℝ) (N : ℕ), 0 < C ∧ (N : ℝ) ≤ C ∧ TranscriptHalving p d L C N

/-- `halving_step` (statement verbatim), conditional on `HalvingHighStmt p`. -/
theorem halving_step_of_high (p : ℕ) [Fact p.Prime] (hhigh : HalvingHighStmt p) (hp : 5 ≤ p)
    (d : ℕ) (hd : 2 ≤ d) (hdp : d < p)
    (hlow : ∀ q, 2 ≤ q → q < d → CommonFactorsRan p q) :
    ∃ L C : ℝ, 0 < C ∧ HalvingStatement p d L C := by
  rcases Nat.eq_or_lt_of_le hd with rfl | h3
  · exact halving_step_two p hp
  · obtain ⟨L, C, N, hC, hN, hT⟩ := hhigh d h3 hdp hlow
    exact ⟨L, C, hC, halvingStatement_of_transcript hN hT⟩

end RestrictedKAP.PIT.RanSteps.Halving
