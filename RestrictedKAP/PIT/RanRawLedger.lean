module

public import RestrictedKAP.PIT.RanLedger

/-!
# The ledger with *ledger-form* relative capture on proper supports

`RanLedger.lean` regularizes a list with the help of `RelCapOn` (relative capture on a proper
support by adjoining `≤ C r` generators to the old list).  The induction on the arity does not
produce `RelCapOn`: at a lower arity it produces only the *ledger form* of the relative capture
(`relative_capture_ledger`): a new strong list whose ideal contains the old generators and whose
weighted length has grown by `O(r)`.  This file redoes the regularization ledger with that weaker
input (`SupCap`), so that the induction closes.

* `LCap p q L ω K` : ledger-form relative capture at arity `q`.
* `SupCap p d L ω K` : ledger-form relative capture on every proper support `I ⊊ [d]`, `|I| ≥ 2`,
  with constant `K |I|`.
* `regularize'` : the regularization ledger `RegOK p d L ω` from `SupCap p d`.
* `LedgerHalving p d L ω C N` : the ledger halving with transcripts (decoded list strong, its
  ideal contains the old generators, weighted length grown by `≤ C ρ`);
  `ledgerHalving_of_raw` : it follows from `RawHalving p d` and `RegOK`.
* `transcriptHalvingW_of_ledger`, `lCap_of_ledger` : the ledger halving gives `TranscriptHalvingW`
  and the ledger-form relative capture `LCap` at arity `d`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Raw
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.High
  RestrictedKAP.PIT.RanSteps.Ledger RestrictedAPInverse Module

/-- **Ledger-form relative capture at arity `q`** (the relative form of [PIT26, Theorem 1.3],
deterministic, with the accounting of [PIT26, L1006-L1031]): a pencil of maximum relative rank
`≤ r` modulo a list that is strong at `L` is captured by a list that is strong at `L`, whose ideal
contains the old generators, and whose weighted length has grown by at most `K r`. -/
def LCap (p q : ℕ) [Fact p.Prime] (L ω K : ℝ) : Prop :=
  ∀ (G : Fin q → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin q)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L J₀ φ₀ → ∀ r : ℕ, (∀ a, RelRankLE p J₀ φ₀ (T a) r) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin q)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
        StrongList p L J₁ φ₁ ∧ GenLE p (gens J₀ φ₀) (gens J₁ φ₁) ∧
        wlen ω J₁ ≤ wlen ω J₀ + K * r ∧ ∀ a, InIdealOf p J₁ φ₁ (T a)

/-- **Ledger-form relative capture on proper supports** (`LCap` at the arity `|I| < d`, stated
inside the `d` slots): if the generators on strict subgrades of `I` have slopes `≥ L`, a pencil of
forms on `I` of maximum relative rank `≤ r` on `I` modulo them lies in the ideal on `I` of a new
list of forms on nonempty strict subsets of `I`; the ideal of the new list contains the old
generators on strict subgrades of `I`, and its weighted length exceeds theirs by `≤ K |I| r`. -/
def SupCap (p d : ℕ) [Fact p.Prime] (L ω : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p), ProperFactors p J₀ φ₀ → UnaryIndependent p J₀ φ₀ →
    ∀ I : Finset (Fin d), 2 ≤ I.card → I ⊂ Finset.univ →
    (∀ I' : Finset (Fin d), 2 ≤ I'.card → I' ⊂ I → HasSlope p J₀ φ₀ I' L) →
    ∀ (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), (∀ a b x, T (a + b) x = T a x + T b x) →
      (∀ a, IsFormOn p I (T a)) →
      ∀ r : ℕ, (∀ a, RelRankOnLE p I (Finset.univ.filter fun j => J₀ j ⊂ I) J₀ φ₀ (T a) r) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
        (∀ k, (J₁ k).Nonempty ∧ J₁ k ⊂ I ∧ IsFormOn p (J₁ k) (φ₁ k)) ∧
        (∀ j, J₀ j ⊂ I → φ₀ j ∈ idl p (gens J₁ φ₁) (J₀ j)) ∧
        wlen ω J₁ ≤ (∑ j ∈ Finset.univ.filter (fun j => J₀ j ⊂ I), ω ^ ((J₀ j).card - 1)) +
          K I.card * r ∧
        ∀ a, T a ∈ idl p (gens J₁ φ₁) I

/-- At arity `2` there is no proper support of size `≥ 2`. -/
theorem supCap_two (p : ℕ) [Fact p.Prime] (L ω : ℝ) (K : ℕ → ℝ) : SupCap p 2 L ω K := by
  intro G _ _ _ m₀ J₀ φ₀ _ _ I h2 hI
  exfalso
  have := Finset.card_lt_card hI
  simp at this
  omega

section Reg

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- A failed plane of a grade `I` of minimal size is captured (ledger form) by a new list of lower
generators replacing the old generators on strict subgrades of `I`, and as many pivot generators
as its dimension are dropped. -/
theorem slope_step' {L ω : ℝ} {K : ℕ → ℝ} (hcap : SupCap p d L ω K)
    (hK : ∀ q, 2 ≤ q → q < d → 0 ≤ K q)
    (hω : ∀ q, 2 ≤ q → q < d → K q * L + 1 ≤ ω ^ (q - 1)) {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) (hP : ProperFactors p J φ)
    (hU : UnaryIndependent p J φ)
    (hfail : ∃ I : Finset (Fin d), 2 ≤ I.card ∧ I ⊂ Finset.univ ∧ ¬ HasSlope p J φ I L) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
      ProperFactors p J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧ wlen ω J' + 1 ≤ wlen ω J := by
  classical
  let F : Finset (Finset (Fin d)) := Finset.univ.filter
    (fun I => 2 ≤ I.card ∧ I ⊂ Finset.univ ∧ ¬ HasSlope p J φ I L)
  have hF : F.Nonempty := by
    obtain ⟨I, h⟩ := hfail
    exact ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨I, hIF, hmin⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨-, hI2, hIu, hns⟩ := Finset.mem_filter.1 hIF
  have hId : I.card < d := by
    have := Finset.card_lt_card hIu
    simpa using this
  have hlow : ∀ I' : Finset (Fin d), 2 ≤ I'.card → I' ⊂ I → HasSlope p J φ I' L := by
    intro I' h2 hI'
    by_contra hn
    have := hmin I' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, hI'.trans hIu, hn⟩)
    exact absurd (Finset.card_lt_card hI') (not_lt.2 this)
  unfold HasSlope at hns
  push Not at hns
  obtain ⟨W, hsupp, ht, hW⟩ := hns
  have : Fintype W := Fintype.ofFinite _
  have hLt : 0 ≤ L * (finrank (ZMod p) W : ℝ) := by
    obtain ⟨k, hk, -⟩ := hW 0 W.zero_mem
    exact le_trans (Nat.cast_nonneg k) hk
  obtain ⟨m₁, J₁, φ₁, hP₁, hold, hwl, hin⟩ := hcap G m J φ hP hU I hI2 hIu hlow W
    (fun c x => ∑ j, c.1 j * φ j x)
    (fun a b x => by simp [Finset.sum_add_distrib, add_mul])
    (fun c => isFormOn_sum Finset.univ (fun j x => c.1 j * φ j x) (fun j _ => by
      by_cases h : c.1 j = 0
      · simpa [h] using isFormOn_zero (p := p) (G := G) I
      · have := hsupp c.1 c.2 j h
        rw [← this]
        exact isFormOn_smul _ (hP j).2.2))
    ⌊L * (finrank (ZMod p) W : ℝ)⌋₊
    (fun c => by
      obtain ⟨k, hk, hrel⟩ := hW c.1 c.2
      obtain ⟨E, ⟨r', hr', rest⟩, hI⟩ := hrel
      exact ⟨E, ⟨r', hr'.trans (Nat.le_floor hk), rest⟩, hI⟩)
  obtain ⟨R, hRcard, hpiv⟩ := exists_pivots (finrank (ZMod p) W) W le_rfl
  have hRI : ∀ j ∈ R, J j = I := fun j hj => by
    obtain ⟨c, hc, h1, -⟩ := hpiv j hj
    exact hsupp c hc j (by rw [h1]; exact one_ne_zero)
  have hP₁' : ProperFactors p J₁ φ₁ := fun k => by
    obtain ⟨a, -, hak⟩ := Finset.exists_of_ssubset ((hP₁ k).2.1.trans hIu)
    exact ⟨(hP₁ k).1, ⟨a, Finset.mem_compl.2 hak⟩, (hP₁ k).2.2⟩
  set s : Finset (Fin m) := Finset.univ.filter (fun j => J j ⊂ I) with hs
  have hdis : Disjoint R s := by
    rw [Finset.disjoint_left]
    intro j hjR hjs
    have h1 := (Finset.mem_filter.1 hjs).2
    rw [hRI j hjR] at h1
    exact ssubset_irrefl _ h1
  have hsubgens : gens J₁ φ₁ ⊆ newGens (R ∪ s) J φ J₁ φ₁ := by
    rintro g ⟨k, rfl⟩
    exact Or.inr ⟨k, rfl⟩
  obtain ⟨m', J', φ', hP', hG, hw⟩ := remove_step J φ hP (R ∪ s) J₁ φ₁ hP₁' (by
    intro j hj
    rcases Finset.mem_union.1 hj with hjR | hjs
    · obtain ⟨c, hc, h1, h0⟩ := hpiv j hjR
      rw [hRI j hjR]
      refine mem_of_combo c j (by rw [h1]; exact one_ne_zero)
        (F := fun x => ∑ j, c j * φ j x) ?_ (fun x => rfl) ?_
      · exact idl_mono hsubgens _ (hin ⟨c, hc⟩)
      · intro j' hne hcj'
        have hj'R : j' ∉ R := fun hj'R => hcj' (h0 j' hj'R hne)
        have h2 : J j' = I := hsupp c hc j' hcj'
        have hj's : j' ∉ s := fun hj's => by
          have h3 := (Finset.mem_filter.1 hj's).2
          rw [h2] at h3
          exact ssubset_irrefl _ h3
        rw [← h2]
        exact gen_mem (g := (J j', φ j')) (Or.inl ⟨j', by
          simp only [Finset.mem_union, not_or]; exact ⟨hj'R, hj's⟩, rfl⟩)
    · exact idl_mono hsubgens _ (hold j (Finset.mem_filter.1 hjs).2)) ω
  refine ⟨m', J', φ', hP', hG, ?_⟩
  -- the ledger
  set t : ℝ := (finrank (ZMod p) W : ℝ) with htdef
  have ht1 : (1 : ℝ) ≤ t := by
    rw [htdef]; exact_mod_cast ht
  have hKq := hK I.card hI2 hId
  have hωq := hω I.card hI2 hId
  have hsumR : ∑ j ∈ R, ω ^ ((J j).card - 1) = t * ω ^ (I.card - 1) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hRI j hj])]
    rw [Finset.sum_const, hRcard, nsmul_eq_mul]
  rw [Finset.sum_union hdis, hsumR] at hw
  have h5 : K I.card * (⌊L * t⌋₊ : ℝ) ≤ K I.card * (L * t) :=
    mul_le_mul_of_nonneg_left (Nat.floor_le hLt) hKq
  have h7 : t * (K I.card * L + 1) ≤ t * ω ^ (I.card - 1) :=
    mul_le_mul_of_nonneg_left hωq (by linarith)
  nlinarith

/-- The conclusion of the regularization ledger, as a property of `(d, L, ω)`. -/
def RegOK (p d : ℕ) [Fact p.Prime] (L ω : ℝ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
    ProperFactors p J φ →
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
      StrongList p L J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧ wlen ω J' ≤ wlen ω J

end Reg

/-- **The regularization ledger** ([PIT26, L1006-L1031]) from ledger-form captures on proper
supports. -/
theorem regularize' {p d : ℕ} [Fact p.Prime] {L ω : ℝ} {K : ℕ → ℝ} (hcap : SupCap p d L ω K)
    (hK : ∀ q, 2 ≤ q → q < d → 0 ≤ K q) (hω1 : 1 ≤ ω)
    (hω : ∀ q, 2 ≤ q → q < d → K q * L + 1 ≤ ω ^ (q - 1)) : RegOK p d L ω := by
  intro G _ _ _
  have hω0 : 0 ≤ ω := by linarith
  have step : ∀ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
      ProperFactors p J φ → ¬ StrongList p L J φ →
      ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
        ProperFactors p J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧
          wlen ω J' + 1 ≤ wlen ω J := by
    intro m J φ hP hns
    by_cases hU : UnaryIndependent p J φ
    · apply slope_step' hcap hK hω J φ hP hU
      by_contra hno
      push Not at hno
      exact hns ⟨hP, hU, fun I h2 hI => hno I h2 hI⟩
    · exact unary_step J φ hP hU ω
  have main : ∀ (n : ℕ) (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
      ProperFactors p J φ → wlen ω J ≤ n →
      ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
        StrongList p L J' φ' ∧ GenLE p (gens J φ) (gens J' φ') ∧ wlen ω J' ≤ wlen ω J := by
    intro n
    induction n with
    | zero =>
      intro m J φ hP hw
      by_cases hs : StrongList p L J φ
      · exact ⟨m, J, φ, hs, genLE_refl _, le_rfl⟩
      · obtain ⟨m', J', φ', hP', hG, hw'⟩ := step m J φ hP hs
        have := wlen_nonneg hω0 J'
        push_cast at hw
        linarith
    | succ n ih =>
      intro m J φ hP hw
      by_cases hs : StrongList p L J φ
      · exact ⟨m, J, φ, hs, genLE_refl _, le_rfl⟩
      · obtain ⟨m', J', φ', hP', hG, hw'⟩ := step m J φ hP hs
        obtain ⟨m'', J'', φ'', hs'', hG'', hw''⟩ := ih m' J' φ' hP' (by
          push_cast at hw
          linarith)
        exact ⟨m'', J'', φ'', hs'', genLE_trans hG hG'', by linarith⟩
  intro m J φ hP
  exact main ⌈wlen ω J⌉₊ m J φ hP (Nat.le_ceil _)

/-- The ledger halving (with `GenLE`) from the raw halving and the regularization ledger. -/
theorem halving_core' {p d : ℕ} [Fact p.Prime] {L C₀ ω : ℝ} {N : ℕ}
    (hraw : RawHalving p d L C₀ N) (hreg : RegOK p d L ω) (hω1 : 1 ≤ ω) (hC₀ : 0 ≤ C₀)
    (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p) (hT : IsTensorPencil p T)
    (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (hs : StrongList p L J₀ φ₀) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ (m₁ : (Fin N → Λ) × Fin N → ℕ) (J₁ : ∀ t, Fin (m₁ t) → Finset (Fin d))
      (φ₁ : ∀ t, Fin (m₁ t) → (∀ i, G i) → ZMod p),
      ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
        ∃ t, StrongList p L (J₁ t) (φ₁ t) ∧ GenLE p (gens J₀ φ₀) (gens (J₁ t) (φ₁ t)) ∧
          wlen ω (J₁ t) ≤ wlen ω J₀ + C₀ * ω ^ (d - 2) * ρ ∧
          ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊ := by
  obtain ⟨n, Jn, φn, hdec⟩ := hraw G Λ T hT m₀ J₀ φ₀ hs ρ hρ
  have Q : ∀ t, ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin d))
      (φ' : Fin m' → (∀ i, G i) → ZMod p), ProperFactors p (Jn t) (φn t) →
        (StrongList p L J' φ' ∧
          GenLE p (gens (Fin.append J₀ (Jn t)) (Fin.append φ₀ (φn t))) (gens J' φ') ∧
          wlen ω J' ≤ wlen ω (Fin.append J₀ (Jn t))) := by
    intro t
    by_cases hP : ProperFactors p (Jn t) (φn t)
    · have hPa : ProperFactors p (Fin.append J₀ (Jn t)) (Fin.append φ₀ (φn t)) := by
        intro k
        induction k using Fin.addCases with
        | left j => simpa using hs.1 j
        | right j => simpa using hP j
      obtain ⟨m', J', φ', h⟩ := hreg G _ _ _ hPa
      exact ⟨m', J', φ', fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h => absurd h hP⟩
  choose m₁ J₁ φ₁ hQ using Q
  refine ⟨m₁, J₁, φ₁, fun K hK => ?_⟩
  obtain ⟨t, hnt, hPt, hrel⟩ := hdec K hK
  obtain ⟨h1, h2, h3⟩ := hQ t hPt
  refine ⟨t, h1, ?_, ?_, fun a ha => relRankLE_of_genLE h2 (hrel a ha)⟩
  · refine genLE_trans (fun g hg => ?_) h2
    obtain ⟨j, rfl⟩ := hg
    exact gen_mem (g := (J₀ j, φ₀ j)) ⟨Fin.castAdd _ j, by simp⟩
  rw [wlen_append] at h3
  have h4 : wlen ω (Jn t) ≤ (n t : ℝ) * ω ^ (d - 2) := by
    apply wlen_le_of_card hω1
    intro k
    have e := Finset.card_add_card_compl (Jn t k)
    have e' := (hPt k).2.1.card_pos
    simp only [Fintype.card_fin] at e
    omega
  have h5 : (n t : ℝ) * ω ^ (d - 2) ≤ C₀ * ρ * ω ^ (d - 2) :=
    mul_le_mul_of_nonneg_right hnt (by positivity)
  linarith

/-- **The ledger halving with a decodable transcript**: `TranscriptHalvingW` together with the
information that the ideal of the decoded strong list contains the old generators (`GenLE`).
This is what [PIT26, §4.1-§4.4] produces when the normalizations of the fixed ideal are
interleaved with the stages of a halving. -/
def LedgerHalving (p d : ℕ) [Fact p.Prime] (L ω C : ℝ) (N : ℕ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ (m₁ : (Fin N → Λ) × Fin N → ℕ) (J₁ : ∀ t, Fin (m₁ t) → Finset (Fin d))
        (φ₁ : ∀ t, Fin (m₁ t) → (∀ i, G i) → ZMod p),
        ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
          ∃ t, StrongList p L (J₁ t) (φ₁ t) ∧ GenLE p (gens J₀ φ₀) (gens (J₁ t) (φ₁ t)) ∧
            wlen ω (J₁ t) ≤ wlen ω J₀ + C * ρ ∧
            ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊

/-- The ledger halving from the raw halving and the regularization ledger. -/
theorem ledgerHalving_of_raw {p d : ℕ} [Fact p.Prime] {L C₀ ω : ℝ} {N : ℕ}
    (hraw : RawHalving p d L C₀ N) (hreg : RegOK p d L ω) (hω1 : 1 ≤ ω) (hC₀ : 0 ≤ C₀) :
    LedgerHalving p d L ω (C₀ * ω ^ (d - 2)) N :=
  fun G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ =>
    halving_core' hraw hreg hω1 hC₀ G Λ T hT m₀ J₀ φ₀ hs ρ hρ

/-- The ledger halving gives `TranscriptHalvingW`. -/
theorem transcriptHalvingW_of_ledger {p d : ℕ} [Fact p.Prime] {L C ω : ℝ} {N : ℕ}
    (h : LedgerHalving p d L ω C N) : TranscriptHalvingW p d L ω C N := by
  rw [transcriptHalvingW_iff]
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  obtain ⟨m₁, J₁, φ₁, h⟩ := h G Λ T hT m₀ J₀ φ₀ hs ρ hρ
  refine ⟨m₁, J₁, φ₁, fun K hK => ?_⟩
  obtain ⟨t, h1, -, h3, h4⟩ := h K hK
  exact ⟨t, h1, h3, h4⟩

/-- **Ledger-form relative capture at arity `d`** from the ledger halving at arity `d`
(iterating the halving on the whole label space). -/
theorem lCap_of_ledger {p d : ℕ} [Fact p.Prime] {L C ω : ℝ} {N : ℕ}
    (hled : LedgerHalving p d L ω C N) (hC : 0 ≤ C) : LCap p d L ω (2 * C) := by
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs r hr
  have key : ∀ (k : ℕ) (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d))
      (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p), StrongList p L J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ρ < 2 ^ k → (∀ a, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
        StrongList p L J₁ φ₁ ∧ GenLE p (gens J₀ φ₀) (gens J₁ φ₁) ∧
        wlen ω J₁ ≤ wlen ω J₀ + 2 * C * ρ ∧
        ∀ a, RelRankLE p J₁ φ₁ (T a) 0 := by
    intro k
    induction k with
    | zero =>
      intro m₀ J₀ φ₀ hs ρ hρ hρ1 hr
      have h0 : ⌊ρ⌋₊ = 0 := Nat.floor_eq_zero.2 (by simpa using hρ1)
      refine ⟨m₀, J₀, φ₀, hs, genLE_refl _, ?_, fun a => by simpa [h0] using hr a⟩
      nlinarith
    | succ k ih =>
      intro m₀ J₀ φ₀ hs ρ hρ hρ1 hr
      obtain ⟨m₁, J₁, φ₁, h⟩ := hled G Λ T hT m₀ J₀ φ₀ hs ρ hρ
      obtain ⟨t, h1, h2, h3, h4⟩ := h ⊤ (fun a _ => hr a)
      obtain ⟨m₂, J₂, φ₂, g1, g2, g3, g4⟩ := ih (m₁ t) (J₁ t) (φ₁ t) h1 (ρ / 2) (by positivity)
        (by rw [pow_succ] at hρ1; linarith) (fun a => h4 a Submodule.mem_top)
      exact ⟨m₂, J₂, φ₂, g1, genLE_trans h2 g2, by linarith, g4⟩
  obtain ⟨m₁, J₁, φ₁, h1, h2, h3, h4⟩ := key r m₀ J₀ φ₀ hs r (Nat.cast_nonneg r)
    (by exact_mod_cast Nat.lt_two_pow_self) (fun a => by simpa using hr a)
  exact ⟨m₁, J₁, φ₁, h1, h2, h3, fun a => inIdealOf_of_relRankLE_zero (h4 a)⟩

end RestrictedKAP.PIT.RanSteps.Raw
