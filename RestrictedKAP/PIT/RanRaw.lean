module

public import RestrictedKAP.PIT.RanRawTransport
public import RestrictedKAP.PIT.RanRawTwo

/-!
# `Ran_d` from the halving alone: the induction on the arity closes

Target: [PIT26, Theorem 1.3] part `Ran_d` (`CommonFactorsRan p d`, `2 ≤ d < p`).

`RanLedger.lean` reduced `Ran_d` to the raw halving `RawHalving p d` and to `RelCapOn p d` (the
relative capture on proper supports by `O(r)` *adjoined* generators).  The induction on the arity
does not give `RelCapOn`: what is available at a lower arity `q` is the relative capture in
*ledger form* (`LCap p q L ω K`: new strong list, ideal containing the old generators, weighted
length grown by `≤ K r`).  Here the induction is restructured so that it closes (no `sorry`):

* `LCapStmt p q`  : the ledger-form relative capture at arity `q`, uniformly in the threshold
  `L ≥ L₀` and in the ledger weight `ω ≥ A L + 1`, with constant `C ω^(q-2)`.
* `Combined p q`  : `CommonFactorsRan p q ∧ LCapStmt p q` (the induction statement).
* `LedgerStmt p d` : the ledger halving with transcripts `LedgerHalving p d L ω (C₀ ω^(d-2)) N`
  for all `L ≥ L₀`, `ω ≥ A L + 1`.
  `combined_of_ledgerStmt : LedgerStmt p d → Combined p d` (no lower-arity input).
* `RawStmt p d`   : `∃ L₀ C₀ N, 0 < C₀ ∧ N ≤ C₀ ∧ RawHalving p d L₀ C₀ N`.
  `ledgerStmt_of_raw` : `RawStmt p d` and `LCapStmt p q` for all `2 ≤ q < d` give `LedgerStmt p d`
  (the lower captures are transported to the proper supports by `supCap_of_lCap`,
  `RanRawTransport.lean`; the ledger is `regularize'`, `RanRawLedger.lean`).
* `rawHalving_two` (`RanRawTwo.lean`): the raw halving at arity `2`; `combined_two`.
* `RawHalvingMean`, `rawHalving_of_mean` : the subadditivity step of [PIT26, L1003-L1004]: it
  suffices to bring the *mean* relative rank over the subspace below `ρ / 4`.
* `LedgerHalvingStmt p` (weakest), `RawHalvingStmt p`, `RawHalvingMeanStmt p` : the remaining
  statement of [PIT26, §4.1-§4.3] at the arities `3 ≤ d < p`, with `Combined p q`, `2 ≤ q < d`,
  as induction hypothesis; `ledgerHalvingStmt_of_raw`, `rawHalvingStmt_of_mean`.
* `combined_of_ledger`, `commonFactorsRan_of_ledgerStmt`, `commonFactorsRan_of_rawStmt`,
  `commonFactorsRan_of_rawMeanStmt` : each of the three statements gives `Combined p d`, in
  particular `CommonFactorsRan p d`, for all `2 ≤ d < p`.

None of `LedgerHalvingStmt p`, `RawHalvingStmt p`, `RawHalvingMeanStmt p` is proved here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Raw
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.High
  RestrictedKAP.PIT.RanSteps.Ledger RestrictedAPInverse Module

/-- **The ledger-form relative form of [PIT26, Theorem 1.3] at arity `q`**, uniform in the
threshold and the ledger weight: there are `L₀, A, C ≥ 0` (depending on `p, q` only) such that for
every threshold `L ≥ L₀` and every weight `ω ≥ A L + 1`, a pencil of maximum relative rank `≤ r`
modulo a list strong at `L` is captured by a list strong at `L` whose ideal contains the old
generators and whose weighted length has grown by at most `C ω^(q-2) r`. -/
def LCapStmt (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ L₀ A C : ℝ, 0 ≤ L₀ ∧ 0 ≤ A ∧ 0 ≤ C ∧
    ∀ L ω : ℝ, L₀ ≤ L → A * L + 1 ≤ ω → LCap p q L ω (C * ω ^ (q - 2))

/-- The induction statement at arity `q`: `Ran_q` together with the ledger-form relative
capture. -/
def Combined (p q : ℕ) [Fact p.Prime] : Prop :=
  CommonFactorsRan p q ∧ LCapStmt p q

/-- The ledger halving at arity `d`, uniformly in the threshold `L ≥ L₀` and the ledger weight
`ω ≥ A L + 1`, with cost `C₀ ω^(d-2) ρ` and transcripts of `N ≤ C₀` labels. -/
def LedgerStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ (L₀ A C₀ : ℝ) (N : ℕ), 0 ≤ L₀ ∧ 0 ≤ A ∧ 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧
    ∀ L ω : ℝ, L₀ ≤ L → A * L + 1 ≤ ω → LedgerHalving p d L ω (C₀ * ω ^ (d - 2)) N

/-- The raw halving at arity `d`, with its constants. -/
def RawStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalving p d L₀ C₀ N

/-- **The remaining statement of [PIT26, §4.1-§4.4], weakest form**: at every arity `3 ≤ d < p`,
the ledger halving with a decodable transcript, given `Ran_q` and the ledger-form relative capture
at all arities `2 ≤ q < d`.  Not proved. -/
def LedgerHalvingStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → LedgerStmt p d

/-- **The remaining statement of [PIT26, §4.1-§4.3], raw form**: at every arity `3 ≤ d < p`, the
raw halving with a decodable transcript, given `Ran_q` and the ledger-form relative capture at all
arities `2 ≤ q < d`.  Not proved. -/
def RawHalvingStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → RawStmt p d

/-- **`Ran_d` and the ledger-form relative capture at arity `d` from the ledger halving at
arity `d`.** -/
theorem combined_of_ledgerStmt {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (h : LedgerStmt p d) :
    Combined p d := by
  obtain ⟨L₀, A, C₀, N, hL₀, hA, hC₀, hN, h⟩ := h
  refine ⟨?_, L₀, A, 2 * C₀, hL₀, hA, by positivity, fun L ω hL hω => ?_⟩
  · have hω1 : (1 : ℝ) ≤ A * L₀ + 1 := by nlinarith [mul_nonneg hA hL₀]
    have h1 : (1 : ℝ) ≤ (A * L₀ + 1) ^ (d - 2) := one_le_pow₀ hω1
    refine ran_of_transcriptW hd hω1 (by positivity) ?_
      (transcriptHalvingW_of_ledger (h L₀ (A * L₀ + 1) le_rfl le_rfl))
    nlinarith
  · have hω1 : (1 : ℝ) ≤ ω := by nlinarith [mul_nonneg hA (hL₀.trans hL)]
    have := lCap_of_ledger (h L ω hL hω) (by positivity)
    rwa [← mul_assoc] at this

/-- **One step of the induction on the arity**: the raw halving at arity `d` and the ledger-form
relative captures at the arities `2 ≤ q < d` give the ledger halving at arity `d`. -/
theorem ledgerStmt_of_raw {p d : ℕ} [Fact p.Prime] (hraw : RawStmt p d)
    (hlow : ∀ q, 2 ≤ q → q < d → LCapStmt p q) : LedgerStmt p d := by
  obtain ⟨L₀, C₀, N, hC₀, hN, hraw⟩ := hraw
  have hlow' : ∀ q, ∃ Lq Aq Cq : ℝ, 2 ≤ q → q < d → (0 ≤ Lq ∧ 0 ≤ Aq ∧ 0 ≤ Cq ∧
      ∀ L ω : ℝ, Lq ≤ L → Aq * L + 1 ≤ ω → LCap p q L ω (Cq * ω ^ (q - 2))) := by
    intro q
    by_cases h : 2 ≤ q ∧ q < d
    · obtain ⟨Lq, Aq, Cq, h'⟩ := hlow q h.1 h.2
      exact ⟨Lq, Aq, Cq, fun _ _ => h'⟩
    · exact ⟨0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Lq Aq Cq hq using hlow'
  set Ls : ℝ := max L₀ 0 + ∑ q ∈ Finset.range d, |Lq q| with hLs
  set As : ℝ := ∑ q ∈ Finset.range d, (|Aq q| + |Cq q|) with hAs
  have hLs0 : 0 ≤ Ls :=
    add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hL₀s : L₀ ≤ Ls := by
    have h1 : (0 : ℝ) ≤ ∑ q ∈ Finset.range d, |Lq q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 := le_max_left L₀ 0
    linarith
  have hAs0 : 0 ≤ As := Finset.sum_nonneg fun _ _ => by positivity
  have hLq : ∀ q, q < d → Lq q ≤ Ls := fun q hqd => by
    have h1 : |Lq q| ≤ ∑ q ∈ Finset.range d, |Lq q| :=
      Finset.single_le_sum (f := fun q => |Lq q|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hqd)
    have h2 := le_abs_self (Lq q)
    have h3 := le_max_right L₀ 0
    linarith
  have hAq : ∀ q, q < d → |Aq q| + |Cq q| ≤ As := fun q hqd =>
    Finset.single_le_sum (f := fun q => |Aq q| + |Cq q|) (fun _ _ => by positivity)
      (Finset.mem_range.2 hqd)
  refine ⟨Ls, As, C₀, N, hLs0, hAs0, hC₀, hN, fun L ω hL hω => ?_⟩
  have hL0 : 0 ≤ L := hLs0.trans hL
  have hω1 : 1 ≤ ω := by nlinarith [mul_nonneg hAs0 hL0]
  refine ledgerHalving_of_raw (rawHalving_mono (hL₀s.trans hL) hraw)
    (regularize' (K := fun q => Cq q * ω ^ (q - 2))
      (supCap_of_lCap fun q h2 hqd => ?_) (fun q h2 hqd => ?_) hω1 (fun q h2 hqd => ?_))
    hω1 hC₀.le
  · refine (hq q h2 hqd).2.2.2 L ω ((hLq q hqd).trans hL) ?_
    have h1 := hAq q hqd
    have h3 := le_abs_self (Aq q)
    have h4 := abs_nonneg (Cq q)
    nlinarith [mul_le_mul_of_nonneg_right (show Aq q ≤ As by linarith) hL0]
  · exact mul_nonneg (hq q h2 hqd).2.2.1 (pow_nonneg (by linarith) _)
  · have hC := (hq q h2 hqd).2.2.1
    have h1 : Cq q * L + 1 ≤ ω := by
      have h1 := hAq q hqd
      have h3 := le_abs_self (Cq q)
      have h4 := abs_nonneg (Aq q)
      nlinarith [mul_le_mul_of_nonneg_right (show Cq q ≤ As by linarith) hL0]
    have h2' : (1 : ℝ) ≤ ω ^ (q - 2) := one_le_pow₀ hω1
    have e : ω ^ (q - 1) = ω * ω ^ (q - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    show Cq q * ω ^ (q - 2) * L + 1 ≤ ω ^ (q - 1)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ω ^ (q - 2) by linarith),
      mul_nonneg hC hL0]

/-- The raw form of the remaining statement implies the ledger form. -/
theorem ledgerHalvingStmt_of_raw (p : ℕ) [Fact p.Prime] (h : RawHalvingStmt p) :
    LedgerHalvingStmt p :=
  fun d hd hdp hlow => ledgerStmt_of_raw (h d hd hdp hlow) (fun q hq hqd => (hlow q hq hqd).2)

/-- The induction statement at arity two (no hypothesis). -/
theorem combined_two (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : Combined p 2 :=
  combined_of_ledgerStmt le_rfl
    (ledgerStmt_of_raw ⟨0, 2, 1, by norm_num, by norm_num, rawHalving_two hp 0⟩
      (fun q h2 hq => by omega))

/-- **The induction on the arity closes**: the ledger halving at the arities `3 ≤ d < p` (each
allowed to use `Ran_q` and the ledger-form relative capture at the arities `2 ≤ q < d`) gives
`Ran_d` and the ledger-form relative capture at every arity `2 ≤ d < p`. -/
theorem combined_of_ledger (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : LedgerHalvingStmt p) :
    ∀ d : ℕ, 2 ≤ d → d < p → Combined p d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd hdp
  rcases Nat.eq_or_lt_of_le hd with rfl | h3
  · exact combined_two p hp
  · exact combined_of_ledgerStmt hd (h d h3 hdp fun q hq hqd => ih q hqd hq (by omega))

/-- **[PIT26, Theorem 1.3] part `Ran_d` for all `2 ≤ d < p` from the ledger halving statement.** -/
theorem commonFactorsRan_of_ledgerStmt (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (h : LedgerHalvingStmt p) : ∀ d : ℕ, 2 ≤ d → d < p → CommonFactorsRan p d :=
  fun d hd hdp => (combined_of_ledger p hp h d hd hdp).1

/-- **[PIT26, Theorem 1.3] part `Ran_d` for all `2 ≤ d < p` from the raw halving statement.** -/
theorem commonFactorsRan_of_rawStmt (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : RawHalvingStmt p) :
    ∀ d : ℕ, 2 ≤ d → d < p → CommonFactorsRan p d :=
  commonFactorsRan_of_ledgerStmt p hp (ledgerHalvingStmt_of_raw p h)

/-- The ledger-form relative form of [PIT26, Theorem 1.3] at every arity `2 ≤ d < p` from the
ledger halving statement. -/
theorem lCapStmt_of_ledgerStmt (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : LedgerHalvingStmt p) :
    ∀ d : ℕ, 2 ≤ d → d < p → LCapStmt p d :=
  fun d hd hdp => (combined_of_ledger p hp h d hd hdp).2

/-! ### The subadditivity step: mean relative rank `≤ ρ / 4` suffices -/

open Classical in
/-- **The raw halving, mean form** ([PIT26, L1003-L1004]): as `RawHalving`, but the adjoined
factors are only asked to bring the *mean* over `a ∈ K` of the relative rank of `T a` below
`ρ / 4`: there are bounds `k a` for the relative ranks with `∑_{a ∈ K} k a ≤ |K| ρ / 4`. -/
def RawHalvingMean (p d : ℕ) [Fact p.Prime] (L C : ℝ) (N : ℕ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ (n : (Fin N → Λ) × Fin N → ℕ) (Jn : ∀ t, Fin (n t) → Finset (Fin d))
        (φn : ∀ t, Fin (n t) → (∀ i, G i) → ZMod p),
        ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
          ∃ t, (n t : ℝ) ≤ C * ρ ∧ ProperFactors p (Jn t) (φn t) ∧
            ∃ k : Λ → ℕ,
              (∀ a ∈ K, RelRankLE p (Fin.append J₀ (Jn t)) (Fin.append φ₀ (φn t)) (T a) (k a)) ∧
              ∑ a : K, (k a : ℝ) ≤ (Fintype.card K : ℝ) * (ρ / 4)

/-- **Subadditivity** ([PIT26, L1003-L1004], "`pr_rel T_h ≤ E_a (pr_rel T_a + pr_rel T_{h-a}) ≤
v/2`"): the mean form of the raw halving implies the raw halving. -/
theorem rawHalving_of_mean {p d : ℕ} [Fact p.Prime] {L C : ℝ} {N : ℕ}
    (h : RawHalvingMean p d L C N) : RawHalving p d L C N := by
  classical
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  obtain ⟨n, Jn, φn, hdec⟩ := h G Λ T hT m₀ J₀ φ₀ hs ρ hρ
  refine ⟨n, Jn, φn, fun K hK => ?_⟩
  obtain ⟨t, hn, hP, k, hk, hsum⟩ := hdec K hK
  refine ⟨t, hn, hP, fun h hh => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : K, ((k a : ℝ) + k (h - a)) ≤ ρ / 2 := by
    by_contra hno
    push Not at hno
    have h1 : ∑ a : K, (k (h - a) : ℝ) = ∑ a : K, (k a : ℝ) :=
      Equiv.sum_comp (Equiv.subLeft (⟨h, hh⟩ : K)) (fun a : K => (k a : ℝ))
    have h2 : ∑ _a : K, (ρ / 2) < ∑ a : K, ((k a : ℝ) + k (h - a)) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ (fun a _ => hno a)
    rw [Finset.sum_add_distrib, h1] at h2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have h1 := relRankLE_add (hk a a.2) (hk (h - a) (K.sub_mem hh a.2))
  have e : (fun x => T a x + T (h - a) x) = T h := by
    funext x
    rw [← hT.1]
    congr 1
    abel
  rw [e] at h1
  exact relRankLE_mono (Nat.le_floor (by push_cast; exact ha)) h1

/-- The mean form of the remaining statement. Not proved. -/
def RawHalvingMeanStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) →
    ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalvingMean p d L₀ C₀ N

theorem rawHalvingStmt_of_mean (p : ℕ) [Fact p.Prime] (h : RawHalvingMeanStmt p) :
    RawHalvingStmt p := by
  intro d hd hdp hlow
  obtain ⟨L₀, C₀, N, hC₀, hN, hm⟩ := h d hd hdp hlow
  exact ⟨L₀, C₀, N, hC₀, hN, rawHalving_of_mean hm⟩

/-- **[PIT26, Theorem 1.3] part `Ran_d` for all `2 ≤ d < p` from the mean raw halving.** -/
theorem commonFactorsRan_of_rawMeanStmt (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (h : RawHalvingMeanStmt p) : ∀ d : ℕ, 2 ≤ d → d < p → CommonFactorsRan p d :=
  commonFactorsRan_of_rawStmt p hp (rawHalvingStmt_of_mean p h)

/-! ### Arity three -/

/-- At arity three the lower-arity input is proved (`combined_two`): the raw halving at arity `3`
alone gives the ledger halving at arity `3`. -/
theorem ledgerStmt_three_of_raw (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : RawStmt p 3) :
    LedgerStmt p 3 :=
  ledgerStmt_of_raw h (fun q h2 hq => by
    obtain rfl : q = 2 := by omega
    exact (combined_two p hp).2)

/-- **`Ran_3` (and the ledger-form relative capture at arity `3`) from the raw halving at arity
`3`**, which is the only missing statement at this arity. -/
theorem combined_three_of_raw (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : RawStmt p 3) :
    Combined p 3 :=
  combined_of_ledgerStmt (by norm_num) (ledgerStmt_three_of_raw p hp h)

end RestrictedKAP.PIT.RanSteps.Raw
