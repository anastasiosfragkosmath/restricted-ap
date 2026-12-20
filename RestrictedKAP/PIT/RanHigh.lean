module

public import RestrictedKAP.PIT.RanHalving
public import RestrictedKAP.PIT.RanCopies

/-!
# The halving at arity `d ≥ 3`: reductions and a corrected (ledger) formulation

Target: `RestrictedKAP.PIT.RanSteps.Halving.HalvingHighStmt` ([PIT26, §4.1-§4.4]).

`HalvingHighStmt p` is **not proved** here.  This file contains (no `sorry`):

* `hasSlope_of_neg`, `strongList_iff_of_neg` : for `L < 0` the slope condition is vacuous, so
  `StrongList p L` is "proper factors with independent unaries".
* `WeakHalvingHighStmt p` (the instance `L < 0` of `HalvingHighStmt p`, written without slopes:
  a relative halving modulo an *arbitrary* list with independent unaries) and
  `halvingHigh_of_weak : WeakHalvingHighStmt p → HalvingHighStmt p`.
* The iteration of [PIT26, §4.4] for an **arbitrary invariant and cost**:
  `TranscriptHalvingInv p d Inv Φ C N` / `HalvingStatementInv p d Inv Φ C` are
  `TranscriptHalving` / `HalvingStatement` with `StrongList p L` replaced by a predicate `Inv` on
  lists and the length `m` replaced by a real cost `Φ`; the bound of a halving is
  `Φ(new) ≤ Φ(old) + C ρ`.  `ran_of_halvingInv` proves `CommonFactorsRan p d` from such a halving
  when the empty list satisfies `Inv`, has cost `≤ 0`, and `Inv` lists are proper of length `≤ Φ`.
* The **ledger formulation**: `wlen ω J = ∑_j ω ^ (|J j| - 1)` (a generator on `k` slots costs
  `ω^{k-1}`), `TranscriptHalvingW p d L ω C N`, `HalvingHighWStmt p`, and
  `ran_of_highW : HalvingHighWStmt p → ∀ d, 2 ≤ d → d < p → CommonFactorsRan p d`.

## Why the ledger formulation

`TranscriptHalving p d L C N` (and `HalvingStatement p d L C`) ask for a new list that is strong
*at the same threshold `L`* and whose **length** is `≤ m₀ + C ρ`.  The paper does not prove this
and, for large `L`, it fails (pen-and-paper argument, not formalized, `d = 3`, any `L ≥ 4`, any
`C`):  let `n = ⌊L t⌋ + 1`, `G₁ = G₂ = 𝔽_pⁿ`, `G₃` huge, `M_1, …, M_t` a basis of a `t`-dimensional
space of invertible `n × n` matrices in which every nonzero element is invertible (a subspace of
`𝔽_{pⁿ}`), `u` a nonzero linear form on `G₁`.  The list `(M_j)` on the grade `{1,2}` is strong at
`L` (every nonzero combination has rank `n > L t`).  The pencil
`(w, N) ↦ ∑_j M_j ⊗ w_j + u ⊗ N` has relative rank `≤ 1`.  A list capturing it (`⌊1/2⌋ = 0`) of
length `≤ t + C` must contain `u` in the span of its unaries on slot `1`, has at most `C`
generators outside the grade `{1,2}`, and the span of its grade-`{1,2}` generators restricted to
the unary kernel contains all `M_c` restricted; these restrictions have rank `≤ n - 1 = ⌊L t⌋
≤ L t`, so the `t`-dimensional plane of their labels violates the slope `L`.  (Capturing even one
direction of the plane by lower factors costs `≈ L t` unaries, which is not `O(ρ)`.)
The paper's accounting ([PIT26, L1006-L1031]) is a *ledger*: a failed `t`-plane of a grade is
captured as a whole by `O(L t)` strictly lower generators and its `t` directions are dropped,
"each charged direction is permanently lost at most once; its replacements are strictly smaller in
degree".  This is exactly a bound on the weighted length `wlen ω` for `ω = ω(p,d)` large, not on
the length; and it is all that the iteration of §4.4 needs, since the iteration starts from the
empty list (`ran_of_highW`).

For `L < 0` the statement `HalvingHighStmt` is a relative halving modulo arbitrary (weak) lists
with `O(ρ)` additions, which is stronger than what the paper claims (for weak lists the paper has
the debits `z_I`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedAPInverse Module

/-! ### Negative thresholds -/

section Neg

variable {p : ℕ} {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- For `L < 0` the slope condition `HasSlope` is vacuous (no natural number is `≤ L t`). -/
theorem hasSlope_of_neg {L : ℝ} (hL : L < 0) {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) (I : Finset (Fin d)) : HasSlope p J φ I L := by
  intro W _ hpos
  refine ⟨0, W.zero_mem, fun k hk => ?_⟩
  exfalso
  have h1 : (0 : ℝ) < Module.finrank (ZMod p) W := by exact_mod_cast hpos
  have h2 : L * Module.finrank (ZMod p) W < 0 := mul_neg_of_neg_of_pos hL h1
  have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- For `L < 0`, a strong list is a list of proper factors with independent unaries. -/
theorem strongList_iff_of_neg {L : ℝ} (hL : L < 0) {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) :
    StrongList p L J φ ↔ ProperFactors p J φ ∧ UnaryIndependent p J φ :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun I _ _ => hasSlope_of_neg hL J φ I⟩⟩

end Neg

/-- `TranscriptHalving` without slopes: a relative halving modulo an arbitrary list of proper
factors with independent unaries (this is `TranscriptHalving p d L C N` for any `L < 0`). -/
def WeakTranscriptHalving (p d : ℕ) [Fact p.Prime] (C : ℝ) (N : ℕ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      ProperFactors p J₀ φ₀ → UnaryIndependent p J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ (m₁ : (Fin N → Λ) × Fin N → ℕ) (J₁ : ∀ t, Fin (m₁ t) → Finset (Fin d))
        (φ₁ : ∀ t, Fin (m₁ t) → (∀ i, G i) → ZMod p),
        ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
          ∃ t, (ProperFactors p (J₁ t) (φ₁ t) ∧ UnaryIndependent p (J₁ t) (φ₁ t)) ∧
            (m₁ t : ℝ) ≤ m₀ + C * ρ ∧
            ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊

theorem transcriptHalving_of_weak {p d : ℕ} [Fact p.Prime] {L C : ℝ} {N : ℕ} (hL : L < 0)
    (h : WeakTranscriptHalving p d C N) : TranscriptHalving p d L C N := by
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  obtain ⟨m₁, J₁, φ₁, hdec⟩ := h G Λ T hT m₀ J₀ φ₀ hs.1 hs.2.1 ρ hρ
  refine ⟨m₁, J₁, φ₁, fun K hK => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := hdec K hK
  exact ⟨t, (strongList_iff_of_neg hL _ _).2 h1, h2, h3⟩

theorem weak_of_transcriptHalving {p d : ℕ} [Fact p.Prime] {L C : ℝ} {N : ℕ} (hL : L < 0)
    (h : TranscriptHalving p d L C N) : WeakTranscriptHalving p d C N := by
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hP hU ρ hρ
  obtain ⟨m₁, J₁, φ₁, hdec⟩ :=
    h G Λ T hT m₀ J₀ φ₀ ((strongList_iff_of_neg hL _ _).2 ⟨hP, hU⟩) ρ hρ
  refine ⟨m₁, J₁, φ₁, fun K hK => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := hdec K hK
  exact ⟨t, (strongList_iff_of_neg hL _ _).1 h1, h2, h3⟩

/-- The instance `L < 0` of `HalvingHighStmt p`: a slope-free relative halving with a decodable
transcript at every arity `3 ≤ d < p`.  (Stronger than the claims of [PIT26]: no strength of the
starting list is assumed.) -/
def WeakHalvingHighStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → CommonFactorsRan p q) →
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ (N : ℝ) ≤ C ∧ WeakTranscriptHalving p d C N

theorem halvingHigh_of_weak (p : ℕ) [Fact p.Prime] (h : WeakHalvingHighStmt p) :
    HalvingHighStmt p := by
  intro d hd hdp hlow
  obtain ⟨C, N, hC, hN, hW⟩ := h d hd hdp hlow
  exact ⟨-1, C, N, hC, hN, transcriptHalving_of_weak (by norm_num) hW⟩

/-! ### Halving with an arbitrary invariant and cost -/

/-- A predicate on lists of factors, uniform in the physical spaces. -/
abbrev ListPred (p d : ℕ) : Type 1 :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (m : ℕ), (Fin m → Finset (Fin d)) → (Fin m → (∀ i, G i) → ZMod p) → Prop

/-- A real cost of lists of factors, uniform in the physical spaces. -/
abbrev ListCost (p d : ℕ) : Type 1 :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (m : ℕ), (Fin m → Finset (Fin d)) → (Fin m → (∀ i, G i) → ZMod p) → ℝ

/-- The invariant `StrongList p L`. -/
def strongPred (p d : ℕ) (L : ℝ) : ListPred p d :=
  fun G [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] _ J φ =>
    StrongList p L J φ

/-- The length of a list as a cost. -/
def lenCost (p d : ℕ) : ListCost p d :=
  fun G [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] m _ _ =>
    (m : ℝ)

/-- The weighted length of a list: a generator on `k ≥ 1` slots costs `ω ^ (k - 1)`
(the ledger of [PIT26, L1006-L1031]: a lost direction of a grade pays for `O(1)` generators of
strictly smaller grades). -/
def wlen {d m : ℕ} (ω : ℝ) (J : Fin m → Finset (Fin d)) : ℝ :=
  ∑ j, ω ^ ((J j).card - 1)

/-- The weighted length as a cost. -/
def wlenCost (p d : ℕ) (ω : ℝ) : ListCost p d :=
  fun G [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] _ J _ =>
    wlen ω J

/-- `TranscriptHalving` with the invariant `Inv` in place of `StrongList p L` and the cost `Φ` in
place of the length. -/
def TranscriptHalvingInv (p d : ℕ) [Fact p.Prime] (Inv : ListPred p d) (Φ : ListCost p d)
    (C : ℝ) (N : ℕ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      Inv G m₀ J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ (m₁ : (Fin N → Λ) × Fin N → ℕ) (J₁ : ∀ t, Fin (m₁ t) → Finset (Fin d))
        (φ₁ : ∀ t, Fin (m₁ t) → (∀ i, G i) → ZMod p),
        ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
          ∃ t, Inv G (m₁ t) (J₁ t) (φ₁ t) ∧
            Φ G (m₁ t) (J₁ t) (φ₁ t) ≤ Φ G m₀ J₀ φ₀ + C * ρ ∧
            ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊

/-- `HalvingStatement` with the invariant `Inv` and the cost `Φ`. -/
def HalvingStatementInv (p d : ℕ) [Fact p.Prime] (Inv : ListPred p d) (Φ : ListCost p d)
    (C : ℝ) : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      Inv G m₀ J₀ φ₀ →
      ∀ (μ : RandomSubspace p Λ) (ρ : ℝ), 0 ≤ ρ →
        (∀ K ∈ μ.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
        ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
          Inv G m₁ J₁ φ₁ ∧ Φ G m₁ J₁ φ₁ ≤ Φ G m₀ J₀ φ₀ + C * ρ ∧
          (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)))) ≤
            μ.prob (CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊)

/-- The original statements are the instance `Inv = StrongList p L`, `Φ = length`. -/
theorem transcriptHalving_iff_inv (p d : ℕ) [Fact p.Prime] (L C : ℝ) (N : ℕ) :
    TranscriptHalving p d L C N ↔
      TranscriptHalvingInv p d (strongPred p d L) (lenCost p d) C N :=
  Iff.rfl

theorem halvingStatement_iff_inv (p d : ℕ) [Fact p.Prime] (L C : ℝ) :
    HalvingStatement p d L C ↔
      HalvingStatementInv p d (strongPred p d L) (lenCost p d) C :=
  Iff.rfl

section Chain

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {Inv : ListPred p d} {Φ : ListCost p d} {C : ℝ}

/-- Transcript counting ([PIT26, L1040-L1053]) for an arbitrary invariant and cost. -/
theorem halvingStatementInv_of_transcript {N : ℕ} (hN : (N : ℝ) ≤ C)
    (h : TranscriptHalvingInv p d Inv Φ C N) : HalvingStatementInv p d Inv Φ C := by
  classical
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs μ ρ hρ hcap
  obtain ⟨m₁, J₁, φ₁, hdec⟩ := h G Λ T hT m₀ J₀ φ₀ hs ρ hρ
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1.le
  set S : (Fin N → Λ) × Fin N → Set (Submodule (ZMod p) Λ) := fun t =>
    {K | Inv G (m₁ t) (J₁ t) (φ₁ t) ∧ Φ G (m₁ t) (J₁ t) (φ₁ t) ≤ Φ G m₀ J₀ φ₀ + C * ρ ∧
      ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊} with hS
  obtain ⟨t, ht⟩ := exists_transcript_prob μ S (fun K hK => hdec K (hcap K hK))
  set b := Module.finrank (ZMod p) Λ with hb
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

variable {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {T : Λ → (∀ i, G i) → ZMod p}

/-- `t` successive halvings on conditioned laws (cf. `RanSteps.halving_chain`). -/
theorem halving_chain_inv (hC : 0 < C) (hH : HalvingStatementInv p d Inv Φ C)
    (hT : IsTensorPencil p T) :
    ∀ (t : ℕ) (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      Inv G m₀ J₀ φ₀ → ∀ (ν : RandomSubspace p Λ) (ρ : ℝ), 0 ≤ ρ →
      (∀ K ∈ ν.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p)
        (F : Set (Submodule (ZMod p) Λ)),
        Inv G m₁ J₁ φ₁ ∧ Φ G m₁ J₁ φ₁ ≤ Φ G m₀ J₀ φ₀ + 2 * C * ρ ∧
        ((p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ))))) ^ t ≤ ν.prob F ∧
        F ⊆ CapEvent T J₁ φ₁ ⌊ρ / 2 ^ t⌋₊ := by
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set q : ℝ := (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)))) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp1 _
  intro t
  induction t with
  | zero =>
    intro m₀ J₀ φ₀ hs ν ρ hρ hcap
    refine ⟨m₀, J₀, φ₀, {K | K ∈ ν.supp}, hs, by nlinarith [mul_nonneg hC.le hρ], ?_, ?_⟩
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
    · have : Φ G m₁ J₁ φ₁ ≤ Φ G m' J' φ' + 2 * C * (ρ / 2) := hm₁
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

/-- One scale of the iteration of §4.4 (cf. `RanSteps.one_scale`; uses the proved
`Copies.independent_copies_sum_proof`). -/
theorem one_scale_inv (hC : 0 < C) (hH : HalvingStatementInv p d Inv Φ C)
    (hT : IsTensorPencil p T)
    (n : ℕ) (hn : 1 ≤ n) (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (hs : Inv G m₀ J₀ φ₀)
    (ν : RandomSubspace p Λ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcap : ∀ K ∈ ν.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) :
    ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
      Inv G m₁ J₁ φ₁ ∧ Φ G m₁ J₁ φ₁ ≤ Φ G m₀ J₀ φ₀ + 2 * C * (n * ρ) ∧
      (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) * (Nat.clog 2 (2 * n) : ℝ) / n)) ≤
        ν.prob (CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊) := by
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨νs, hsupp, hpow⟩ := Copies.independent_copies_sum_proof ν n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcap' : ∀ K ∈ νs.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊(n : ℝ) * ρ⌋₊ := by
    intro K hK a ha
    obtain ⟨f, hf, rfl, hdec⟩ := hsupp K hK
    obtain ⟨x, hx, rfl⟩ := hdec a ha
    have h := relRankLE_sum hT J₀ φ₀ n x (fun _ => ⌊ρ⌋₊)
      (fun i => hcap (f i) (hf i) (x i) (hx i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    refine relRankLE_mono ?_ h
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hρ) hn0.le
  obtain ⟨m₁, J₁, φ₁, F, hs₁, hm₁, hprob, hFsub⟩ :=
    halving_chain_inv hC hH hT (Nat.clog 2 (2 * n)) m₀ J₀ φ₀ hs νs (n * ρ) (by positivity) hcap'
  refine ⟨m₁, J₁, φ₁, hs₁, hm₁, ?_⟩
  set E := CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊ with hE
  have hFE : ∀ f : Fin n → Submodule (ZMod p) Λ, (∀ i, f i ∈ ν.supp) → (⨆ i, f i) ∈ F →
      ∀ i, f i ∈ E := by
    intro f _ hmem i a ha
    have h1 := hFsub hmem a ((le_iSup f i) ha)
    refine relRankLE_mono (Nat.floor_le_floor ?_) h1
    exact cap_after_halvings n hn ρ hρ
  have h2 := hpow E F hFE
  set c : ℝ := C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) with hc
  set t := Nat.clog 2 (2 * n) with ht
  have hx0 : 0 ≤ ν.prob E := prob_nonneg _ _
  have e1 : ((p : ℝ) ^ (-c)) ^ t = (p : ℝ) ^ (-c * t) := (Real.rpow_mul_natCast hp1.le _ _).symm
  have e2 : ((p : ℝ) ^ (-(c * t / n))) ^ n = (p : ℝ) ^ (-c * t) := by
    rw [← Real.rpow_mul_natCast hp1.le]
    congr 1
    field_simp
  have h3 : ((p : ℝ) ^ (-(c * t / n))) ^ n ≤ (ν.prob E) ^ n := by
    rw [e2, ← e1]
    exact hprob.trans h2
  have := (pow_le_pow_iff_left₀ (Real.rpow_nonneg hp1.le _) hx0 (by omega)).1 h3
  exact this

/-- All scales (cf. `RanSteps.all_scales`), starting from the empty list. -/
theorem all_scales_inv (hC : 0 < C) (hH : HalvingStatementInv p d Inv Φ C) (hd : 2 ≤ d)
    (hempty : ∀ (J : Fin 0 → Finset (Fin d)) (φ : Fin 0 → (∀ i, G i) → ZMod p),
      Inv G 0 J φ ∧ Φ G 0 J φ ≤ 0)
    (hT : IsTensorPencil p T) (μ : RandomSubspace p Λ) (r : ℕ)
    (hcap0 : ∀ K ∈ μ.supp, ∀ a ∈ K, prank p (T a) ≤ r) :
    ∀ J : ℕ, ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p)
      (F : Set (Submodule (ZMod p) Λ)),
      Inv G m₁ J₁ φ₁ ∧ Φ G m₁ J₁ φ₁ ≤ 4 * C * r * ∑ j ∈ Finset.range J, eJ j ∧
      (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) * ∑ j ∈ Finset.range J, eJ j)) ≤
        μ.prob F ∧ F ⊆ CapEvent T J₁ φ₁ ⌊(r : ℝ) / 2 ^ J⌋₊ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set c : ℝ := C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) with hc
  have hc0 : 0 < c := by positivity
  intro J
  induction J with
  | zero =>
    refine ⟨0, fun j => j.elim0, fun j => j.elim0, {K | K ∈ μ.supp}, (hempty _ _).1,
      by simpa using (hempty _ _).2, ?_, ?_⟩
    · rw [prob_eq_one_of_supp_subset μ (S := {K | K ∈ μ.supp}) fun K hK => hK]; simp
    · intro K hK a ha
      have hform := hT.2 a
      have h1 := prank_spec hd (T a) hform
      have h2 : PartitionRankLE p (T a) r := by
        obtain ⟨r', hr', rest⟩ := h1
        exact ⟨r', hr'.trans (hcap0 K hK a ha), rest⟩
      simpa using relRankLE_of_partitionRankLE (J := fun j : Fin 0 => j.elim0)
        (φ := fun j : Fin 0 => j.elim0) h2
  | succ J ih =>
    obtain ⟨m₁, J₁, φ₁, F, hs, hm, hprob, hF⟩ := ih
    have hq0 : 0 < (p : ℝ) ^ (-(c * ∑ j ∈ Finset.range J, eJ j)) := Real.rpow_pos_of_pos hp0 _
    have hpos : 0 < μ.prob F := lt_of_lt_of_le hq0 hprob
    obtain ⟨ν, hsupp, hcond⟩ := condition_exists μ F hpos
    have hρ : (0 : ℝ) ≤ (r : ℝ) / 2 ^ J := by positivity
    obtain ⟨m₂, J₂, φ₂, hs₂, hm₂, hprob₂⟩ := one_scale_inv hC hH hT (nsc J) (nsc_ge_one J)
      m₁ J₁ φ₁ hs ν ((r : ℝ) / 2 ^ J) hρ (fun K hK a ha => hF (hsupp K hK).2 a ha)
    refine ⟨m₂, J₂, φ₂, CapEvent T J₂ φ₂ ⌊((r : ℝ) / 2 ^ J) / 2⌋₊ ∩ F, hs₂, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]
      have h1 := nsc_mul_le J (r : ℝ) (Nat.cast_nonneg r)
      have h2 : 0 ≤ eJ J := (eJ_pos J).le
      have h3 : 0 ≤ ∑ j ∈ Finset.range J, eJ j := Finset.sum_nonneg fun j _ => (eJ_pos j).le
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * C)]
    · rw [← hcond (CapEvent T J₂ φ₂ ⌊((r : ℝ) / 2 ^ J) / 2⌋₊)]
      rw [Finset.sum_range_succ, mul_add, neg_add, Real.rpow_add hp0]
      have h1 : (p : ℝ) ^ (-(c * eJ J)) ≤
          (p : ℝ) ^ (-(c * (Nat.clog 2 (2 * nsc J) : ℝ) / (nsc J : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le hp1
        have := clog_div_le J
        have h3 : c * (Nat.clog 2 (2 * nsc J) : ℝ) / (nsc J : ℝ) ≤ c * eJ J := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left this hc0.le
        linarith
      have key := mul_le_mul (h1.trans hprob₂) hprob hq0.le (prob_nonneg _ _)
      rw [mul_comm]
      exact key
    · intro K hK
      have e : (r : ℝ) / 2 ^ J / 2 = (r : ℝ) / 2 ^ (J + 1) := by rw [pow_succ]; ring
      rw [← e]
      exact hK.1

end Chain

/-- **`Ran_d` from a halving with invariant and cost** (the iteration of [PIT26, §4.4],
cf. `RanSteps.ran_induction`).  It suffices that the empty list satisfies the invariant with
cost `≤ 0`, and that a list satisfying the invariant is proper of length at most its cost. -/
theorem ran_of_halvingInv {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) {Inv : ListPred p d}
    {Φ : ListCost p d} {C : ℝ} (hC : 0 < C) (hH : HalvingStatementInv p d Inv Φ C)
    (hempty : ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (J : Fin 0 → Finset (Fin d)) (φ : Fin 0 → (∀ i, G i) → ZMod p),
      Inv G 0 J φ ∧ Φ G 0 J φ ≤ 0)
    (hlen : ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (m : ℕ) (J : Fin m → Finset (Fin d))
      (φ : Fin m → (∀ i, G i) → ZMod p),
      Inv G m J φ → ProperFactors p J φ ∧ (m : ℝ) ≤ Φ G m J φ) :
    CommonFactorsRan p d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hsum := summable_log_loss
  set S : ℝ := ∑' j : ℕ, ((1 : ℝ) + j) * (2 : ℝ) ^ (-(j : ℝ) / 2) with hS
  have hS1 : ∀ J : ℕ, ∑ j ∈ Finset.range J, eJ j ≤ S := fun J =>
    hsum.sum_le_tsum (Finset.range J) (fun j _ => (eJ_pos j).le)
  have hS0 : 0 < S := by
    have := hS1 1
    simp [eJ] at this
    linarith
  refine ⟨4 * C * S + 1, by positivity, ?_⟩
  intro G _ _ _ Λ _ _ _ T hT μ r hr
  obtain ⟨m₁, J₁, φ₁, F, hs, hm, hprob, hF⟩ :=
    all_scales_inv hC hH hd (hempty G) hT μ r hr r
  have hsm0 : 0 ≤ ∑ j ∈ Finset.range r, eJ j := Finset.sum_nonneg fun j _ => (eJ_pos j).le
  have hsm1 := hS1 r
  have hb : (0 : ℝ) ≤ (Module.finrank (ZMod p) Λ : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨m₁, J₁, φ₁, ?_, (hlen G m₁ J₁ φ₁ hs).1, ?_⟩
  · refine ((hlen G m₁ J₁ φ₁ hs).2.trans hm).trans ?_
    have : 4 * C * r * ∑ j ∈ Finset.range r, eJ j ≤ 4 * C * r * S :=
      mul_le_mul_of_nonneg_left hsm1 (by positivity)
    nlinarith [mul_nonneg hC.le hr0]
  · refine le_trans ?_ (hprob.trans (prob_mono μ ?_))
    · apply Real.rpow_le_rpow_of_exponent_le hp1
      have h1 : C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) * ∑ j ∈ Finset.range r, eJ j ≤
          C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) * S :=
        mul_le_mul_of_nonneg_left hsm1 (by positivity)
      nlinarith [mul_nonneg hC.le hb, mul_nonneg (mul_nonneg hC.le hb) hS0.le]
    · intro K hK a ha
      have h0 : ⌊(r : ℝ) / 2 ^ r⌋₊ = 0 := by
        apply Nat.floor_eq_zero.2
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_two_pow_self
      have := hF hK a ha
      rw [h0] at this
      exact inIdealOf_of_relRankLE_zero this

/-! ### The ledger formulation -/

theorem wlen_empty {d : ℕ} (ω : ℝ) (J : Fin 0 → Finset (Fin d)) : wlen ω J = 0 := by
  simp [wlen]

theorem le_wlen {d m : ℕ} {ω : ℝ} (hω : 1 ≤ ω) (J : Fin m → Finset (Fin d)) :
    (m : ℝ) ≤ wlen ω J := by
  have h : ∑ _j : Fin m, (1 : ℝ) ≤ wlen ω J :=
    Finset.sum_le_sum fun j _ => one_le_pow₀ hω
  simpa using h

/-- For `ω = 1` the weighted length is the length. -/
theorem wlen_one {d m : ℕ} (J : Fin m → Finset (Fin d)) : wlen 1 J = m := by
  simp [wlen]

/-- **The deterministic one-halving with a decodable transcript, ledger form**: as
`TranscriptHalving`, but the new strong list satisfies `wlen ω J₁ ≤ wlen ω J₀ + C ρ` instead of
`m₁ ≤ m₀ + C ρ`. -/
def TranscriptHalvingW (p d : ℕ) [Fact p.Prime] (L ω C : ℝ) (N : ℕ) : Prop :=
  TranscriptHalvingInv p d (strongPred p d L) (wlenCost p d ω) C N

/-- `TranscriptHalvingW`, unfolded. -/
theorem transcriptHalvingW_iff (p d : ℕ) [Fact p.Prime] (L ω C : ℝ) (N : ℕ) :
    TranscriptHalvingW p d L ω C N ↔
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
        StrongList p L J₀ φ₀ → ∀ ρ : ℝ, 0 ≤ ρ →
        ∃ (m₁ : (Fin N → Λ) × Fin N → ℕ) (J₁ : ∀ t, Fin (m₁ t) → Finset (Fin d))
          (φ₁ : ∀ t, Fin (m₁ t) → (∀ i, G i) → ZMod p),
          ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
            ∃ t, StrongList p L (J₁ t) (φ₁ t) ∧ wlen ω (J₁ t) ≤ wlen ω J₀ + C * ρ ∧
              ∀ a ∈ K, RelRankLE p (J₁ t) (φ₁ t) (T a) ⌊ρ / 2⌋₊ :=
  Iff.rfl

/-- The length form is the ledger form with `ω = 1`. -/
theorem transcriptHalvingW_one_iff (p d : ℕ) [Fact p.Prime] (L C : ℝ) (N : ℕ) :
    TranscriptHalvingW p d L 1 C N ↔ TranscriptHalving p d L C N := by
  rw [transcriptHalvingW_iff]
  unfold TranscriptHalving
  simp only [wlen_one]

/-- `Ran_d` from one ledger halving at arity `d`. -/
theorem ran_of_transcriptW {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) {L ω C : ℝ} {N : ℕ}
    (hω : 1 ≤ ω) (hC : 0 < C) (hN : (N : ℝ) ≤ C) (h : TranscriptHalvingW p d L ω C N) :
    CommonFactorsRan p d :=
  ran_of_halvingInv hd hC (halvingStatementInv_of_transcript hN h)
    (fun G _ _ _ J φ => ⟨strongList_empty p L J φ, (wlen_empty ω J).le⟩)
    (fun G _ _ _ m J φ hs => ⟨hs.1, le_wlen hω J⟩)

/-- **Corrected form of `HalvingHighStmt`** (what [PIT26, §4.1-§4.4] claims): at every arity
`3 ≤ d < p`, given `Ran_q` for `2 ≤ q < d`, there are thresholds `L`, a ledger weight `ω ≥ 1`,
and `C, N` with the deterministic one-halving with transcripts in ledger form.  Not proved. -/
def HalvingHighWStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → CommonFactorsRan p q) →
    ∃ (L ω C : ℝ) (N : ℕ), 1 ≤ ω ∧ 0 < C ∧ (N : ℝ) ≤ C ∧ TranscriptHalvingW p d L ω C N

/-- The original statement implies the corrected one (`ω = 1`). -/
theorem halvingHighW_of_high (p : ℕ) [Fact p.Prime] (h : HalvingHighStmt p) :
    HalvingHighWStmt p := by
  intro d hd hdp hlow
  obtain ⟨L, C, N, hC, hN, hT⟩ := h d hd hdp hlow
  exact ⟨L, 1, C, N, le_rfl, hC, hN, (transcriptHalvingW_one_iff p d L C N).2 hT⟩

/-- **`Ran_d` for all `2 ≤ d < p` from the corrected halving statement** (strong induction on `d`;
`d = 2` is `transcript_two`).  This replaces the route through `halving_step`. -/
theorem ran_of_highW (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (h : HalvingHighWStmt p) :
    ∀ d : ℕ, 2 ≤ d → d < p → CommonFactorsRan p d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd hdp
  rcases Nat.eq_or_lt_of_le hd with rfl | h3
  · exact ran_of_transcriptW le_rfl le_rfl (by norm_num) (by norm_num)
      ((transcriptHalvingW_one_iff p 2 0 2 1).2 (transcript_two (by omega) 0))
  · obtain ⟨L, ω, C, N, hω, hC, hN, hT⟩ :=
      h d h3 hdp (fun q hq hqd => ih q hqd hq (by omega))
    exact ran_of_transcriptW hd hω hC hN hT

end RestrictedKAP.PIT.RanSteps.High
