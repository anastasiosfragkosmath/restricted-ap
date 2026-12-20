module

public import RestrictedKAP.PIT.RanThree2
public import RestrictedKAP.PIT.RanHigh4Kernel

/-!
# The halving at the arities `d ≥ 4`: reductions, one new tool, and what is still open

Target: `Raw.LedgerHalvingStmt p` (the only `sorry` under Theorem 1.3 `Ran_d`, `RanFinal.lean`).

## Status (read this first)

**The halving at the arities `d ≥ 4` is NOT proved here**, neither on paper nor in Lean, and no
counterexample was found.  This file contains no `sorry`; everything stated as a theorem is proved.

Proved in Lean:

* `ledgerHalvingStmt_of_high4`, `ledgerHalvingStmt_of_highRaw`, `ledgerHalvingStmt_of_highMean`:
  `LedgerHalvingStmt p` follows from its part at the arities `4 ≤ d < p` (`HighLedgerStmt p`,
  `HighRawStmt p`, `HighMeanStmt p`, in decreasing generality), arity three being
  `Three.rawStmt_three`.  No hypothesis on the prime is needed (`3 ≤ d < p` forces `p ≥ 5`).
  For `p = 5` the single arity `d = 4` remains (`ledgerHalvingStmt_five_of_four`).
* `detMax_of_lCapStmt`, `detMax_of_combined`, `detMax_of_ledgerHalvingStmt`: the deterministic
  max-rank capture `CFProofs.DetMax p q` at every arity covered by the induction hypothesis
  `Combined p q`; hence `Det_d` of Theorem 1.3 (`common_physical_factors_det_of_detMax`) is also a
  consequence of `LedgerHalvingStmt p`.
* `kernel_capture`, `kernel_capture_sub` (`RanHigh4Kernel.lean`, **Lemma K**, new, unconditional,
  every arity `d ≥ 2` and every prime): a pencil of maximum partition rank `≤ r` lies, on a
  subspace of the label space of codimension `≤ C_d r`, in the ideal of `≤ C_d r` proper factors.
  Proof: the pencil is a `(d+1)`-linear form of analytic rank `≤ r`, Chen–Ye (`chen_ye`, proved)
  bounds its partition rank by `C r`, and in each product the side without the label slot is a
  fixed form.  Equivalently: *modulo `O(r)` fixed proper factors the pencil is linear in the
  label and factors through an `O(r)`-dimensional quotient of the label space.*

Exact remaining statement (any one of the three suffices, by the theorems above):
`HighMeanStmt p ⟹ HighRawStmt p ⟹ HighLedgerStmt p ⟹ LedgerHalvingStmt p`.

## Why the arity-three proof does not extend as it stands

The proof of `RanThree.lean` runs on *types* `S ⊆ [3]` (slots carrying a moving unary support),
and everything moving is unary, so it is killed by restricting to a product of subspaces
("vanishing on boxes").  At `d ≥ 4` two new phenomena appear, and each needs an input that is
not available without `sorry` in this project.

**(A) Competing cuts.**  A product `β(x_I) γ(x_J)` with `|I|, |J| ≥ 2` has no unary side.  The
types become packings (sets of disjoint blocks with moving supports `U^I_h ≤ W_I`,
[PIT26, §4]); the shift removal on a block `I` applies a linear map of `W_I`, which preserves
only the partition products whose cut does not split `I`.  So one must know that the triangle
defect of the component of a cut `I|J` (flattening rank `O(R)` on `I|J`, and a sum of `O(R)`
products on other cuts) lies in the ideal of `O(R)` forms on *strict* subsets of `I` or of `J`.
This is the crossing lemma (`CommonFactors.crossing_lemma`, `sorry`; [PIT26, L653-L683]).

*What can be proved from the induction hypothesis (pen and paper, not formalized).*  Let
`α = ∑_{k ≤ u} A_k ⊗ B_k` (`A_k ∈ W_I`, `B_k ∈ W_J`) be a sum of `w` products on other cuts.
Suppose first that no product has a side strictly inside `J` (each of them splits `I` or has a
side strictly inside `I`).  Let `𝒜 = span A_k` (`dim ≤ u`), `𝓑 = span B_k`, in duality through
`α`.  For every point `y` of the `J`-slots, `α(·, y) ∈ 𝒜` has partition rank `≤ w` on `I`.  Fix
a slot `j ∈ J`; for the other `J`-arguments `y'` uniform, `V(y') = {α(·, y_j, y') : y_j}` is a
random subspace of the `u`-dimensional space `𝒜` of maximum rank `≤ w`.  `Ran_{|I|}`
(`Combined p |I|`) gives `O(1 + w)` proper `I`-factors `D_I` with
`Pr[V(y') ⊆ 𝒜₁] ≥ p^{-O(1+u)}`, `𝒜₁ = 𝒜 ∩ (D_I)`.  Every `B ∈ 𝒜₁^⊥ ≤ 𝓑` vanishes identically in
`y_j` on that event, so `bias B ≥ p^{-O(1+u)}`, so `pr B = O(1 + u)` (Chen–Ye at arity `|J|`),
and `DetMax p |J|` (`detMax_of_combined`) captures the space `𝒜₁^⊥` by `O(1 + u)` proper
`J`-factors `D_J`.  In a basis of `𝒜` adapted to `𝒜₁`, `α ∈ (D_I) ⊗ W_J + W_I ⊗ (D_J)`.
At `d = 4` (`|I| = |J| = 2`) the excluded products have a unary factor in a slot of `J`; on the
box cut out by these `≤ w` unaries the hypothesis of the argument holds (the flattening rank does
not increase under restriction), `D_I`, `D_J` are unary, and a form vanishing on a box of
codimension `c` lies in the ideal of `c` unaries.  So the crossing lemma at `d = 4` follows from
`Combined p 2` and Chen–Ye at arity two.  For `|J| ≥ 3` a product `β(y_S) γ(x_I, y_{J∖S})`, `2 ≤ |S| < |J|`,
is not removed by a box and makes `V(y')` unbounded in rank; the paper uses a jet chart
(Proposition 5.1) there.  That case is open here.

**(B) Syzygies of a strong list.**  Lemma Z of `RanThree.lean` bounds the syzygies of the old
*binary* generators by restricting to a box.  At `d ≥ 4` the old list has generators of degree
`≥ 3` whose slope is a *relative partition rank* (modulo the generators of lower degree), and
there are Koszul syzygies `Q(x_1,x_2) Q'(x_3,x_4) - Q'(x_3,x_4) Q(x_1,x_2)`.  The statement
needed is the quantitative free-coordinates theorem [PIT26, Theorem 1.4]
(`Coordinates.lean`, `sorry`): a relation `∑ Q_i P_i ∈ (lower) + (rank w)` forces the tuple
`(P_i)` to have rank `O(w + c₀/L)` modulo the ideal.  No direct box argument was found:
relative partition rank modulo non-unary generators is not a rank on a subspace.

With (A) and (B) the scheme of [PIT26, §4.3] (stages over packings ordered by
`Φ(P) = ∑_{I ∈ P} (d+1)^{d-|I|}`, training, anchor, shift removal on one block, promotion to a
strict subblock or to an extra block) is the direct analogue of the stages of `RanThree.lean`;
the training lemma `Three.training` and the shift removal `Three.exists_shift_kill` are already
stated for arbitrary vector spaces and apply to a block `W_I` verbatim.  It was not carried out.

## Remarks on Lemma K

* Lemma K does *not* give the halving: its list is not decoded from boundedly many labels, and
  it leaves an `O(r)`-dimensional pencil uncaptured (capturing that one trivially costs
  `O(r²)` factors).  It reduces the deterministic max-rank capture to pencils of dimension
  `O(r)`, and it supplies a table that is linear in the label, which the stage arguments of §4
  otherwise have to manufacture by triangles.
* The only consumer of `Ran_q` on the route to the main theorem is `RAssertion p q`
  (`Interpolation.lean`), which allows `O(1 + b + r)` factors and probability
  `p^{-O(1 + b + r)}` (`b` the dimension of the label space).  Lemma K does not give it either:
  one list has to serve a set of subspaces of probability `p^{-O(1 + b + r)}`, and neither the
  list of Lemma K nor the residual `O(r)`-dimensional pencil is determined by boundedly many
  labels.  A sum of `n` independent copies of the random subspace has rank cap `n r`, so
  `DetMax` would afford `n ≈ 1 + b/r` copies; this was not enough to force containment of a
  further copy with the required probability.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.High4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedAPInverse RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.RanSteps.Ledger

/-! ### The remaining statements at the arities `d ≥ 4` -/

/-- **Remaining statement, ledger form** (weakest): the ledger halving at every arity
`4 ≤ d < p`, given `Ran_q` and the ledger-form relative capture at the arities `2 ≤ q < d`. -/
def HighLedgerStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 4 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → LedgerStmt p d

/-- **Remaining statement, raw form**: the raw halving at every arity `4 ≤ d < p`. -/
def HighRawStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 4 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → RawStmt p d

/-- **Remaining statement, mean form**: the mean form of the raw halving at every arity
`4 ≤ d < p`. -/
def HighMeanStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ d : ℕ, 4 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) →
    ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalvingMean p d L₀ C₀ N

theorem highRawStmt_of_mean (p : ℕ) [Fact p.Prime] (h : HighMeanStmt p) : HighRawStmt p := by
  intro d hd hdp hlow
  obtain ⟨L₀, C₀, N, hC₀, hN, hm⟩ := h d hd hdp hlow
  exact ⟨L₀, C₀, N, hC₀, hN, rawHalving_of_mean hm⟩

theorem highLedgerStmt_of_raw (p : ℕ) [Fact p.Prime] (h : HighRawStmt p) : HighLedgerStmt p :=
  fun d hd hdp hlow => ledgerStmt_of_raw (h d hd hdp hlow) (fun q hq hqd => (hlow q hq hqd).2)

/-- **The ledger halving statement from its part at the arities `d ≥ 4`** (arity three is
`Three.rawStmt_three`).  No hypothesis on the prime: `3 ≤ d < p` forces `p ≥ 5`. -/
theorem ledgerHalvingStmt_of_high4 (p : ℕ) [Fact p.Prime] (h : HighLedgerStmt p) :
    LedgerHalvingStmt p := by
  intro d hd hdp hlow
  rcases Nat.eq_or_lt_of_le hd with rfl | h4
  · exact ledgerStmt_three_of_raw p (by omega) (Three.rawStmt_three p (by omega))
  · exact h d h4 hdp hlow

/-- The raw halving statement from its part at the arities `d ≥ 4`. -/
theorem rawHalvingStmt_of_high4 (p : ℕ) [Fact p.Prime] (h : HighRawStmt p) :
    RawHalvingStmt p := by
  intro d hd hdp hlow
  rcases Nat.eq_or_lt_of_le hd with rfl | h4
  · exact Three.rawStmt_three p (by omega)
  · exact h d h4 hdp hlow

/-- The mean raw halving statement from its part at the arities `d ≥ 4`. -/
theorem rawHalvingMeanStmt_of_high4 (p : ℕ) [Fact p.Prime] (h : HighMeanStmt p) :
    RawHalvingMeanStmt p := by
  intro d hd hdp hlow
  rcases Nat.eq_or_lt_of_le hd with rfl | h4
  · exact Three.meanStmt p (by omega)
  · exact h d h4 hdp hlow

theorem ledgerHalvingStmt_of_highRaw (p : ℕ) [Fact p.Prime] (h : HighRawStmt p) :
    LedgerHalvingStmt p :=
  ledgerHalvingStmt_of_high4 p (highLedgerStmt_of_raw p h)

theorem ledgerHalvingStmt_of_highMean (p : ℕ) [Fact p.Prime] (h : HighMeanStmt p) :
    LedgerHalvingStmt p :=
  ledgerHalvingStmt_of_highRaw p (highRawStmt_of_mean p h)

local instance fact_prime_five' : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- For `p = 5` the only remaining arity is `d = 4`: the mean raw halving at arity four gives
the whole ledger halving statement (hence Theorem 1.3 `Ran_d` for `p = 5`). -/
theorem ledgerHalvingStmt_five_of_four
    (h : ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalvingMean 5 4 L₀ C₀ N) :
    LedgerHalvingStmt 5 :=
  ledgerHalvingStmt_of_highMean 5 (fun d hd hdp _ => by
    obtain rfl : d = 4 := by omega
    exact h)

/-! ### The deterministic max-rank capture at the arities covered by the induction -/

/-- `DetMax p q` (a pencil of maximum partition rank `≤ R` has `O(R)` common proper factors)
from the ledger-form relative capture at arity `q` (empty old list). -/
theorem detMax_of_lCapStmt {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (h : LCapStmt p q) :
    DetMax p q := by
  obtain ⟨L₀, A, C, hL₀, hA, hC, h⟩ := h
  set ω : ℝ := A * L₀ + 1 with hω
  have hω1 : (1 : ℝ) ≤ ω := by nlinarith [mul_nonneg hA hL₀]
  have hK : 0 ≤ C * ω ^ (q - 2) := by positivity
  refine ⟨C * ω ^ (q - 2) + 1, by linarith, fun G _ _ _ Λ _ _ _ T hadd hform R hR => ?_⟩
  obtain ⟨m₁, J₁, φ₁, hs, -, hw, hin⟩ := h L₀ ω le_rfl le_rfl G Λ T ⟨hadd, hform⟩ 0
    (fun j => j.elim0) (fun j => j.elim0) (strongList_empty p L₀ _ _) R
    (fun a => relRankLE_of_partitionRankLE
      (by
        obtain ⟨r', hr', hrest⟩ := prank_spec hq (T a) (hform a)
        exact ⟨r', hr'.trans (hR a), hrest⟩))
  refine ⟨m₁, J₁, φ₁, ?_, hs.1, hin⟩
  have h1 := le_wlen hω1 J₁
  rw [wlen_empty] at hw
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  nlinarith

/-- `DetMax p q` from the induction statement. -/
theorem detMax_of_combined {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (h : Combined p q) :
    DetMax p q :=
  detMax_of_lCapStmt hq h.2

/-- `DetMax p d` at every arity `2 ≤ d < p` from the ledger halving statement; so
`Det_d` ([PIT26, Theorem 1.3], `common_physical_factors_det_of_detMax`) also follows from it. -/
theorem detMax_of_ledgerHalvingStmt (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : LedgerHalvingStmt p)
    (d : ℕ) (hd : 2 ≤ d) (hdp : d < p) : DetMax p d :=
  detMax_of_combined hd (combined_of_ledger p hp h d hd hdp)

end RestrictedKAP.PIT.RanSteps.High4
