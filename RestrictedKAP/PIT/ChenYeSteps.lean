module

public import RestrictedKAP.PIT.Defs
public import RestrictedKAP.PIT.External
public import RestrictedKAP.PIT.ChenYeBasic
public import RestrictedKAP.PIT.ChenYeHalf

/-!
# `chen_ye` reduced to the step lemmas of Chen–Ye (arXiv 2611.30721)

`chen_ye_proof` has the statement of `RestrictedKAP.PIT.chen_ye` and is proved from the step
lemmas below (the only `sorry`s of this file), following the derivation of Theorem 1.1 from
Theorem 1.3 (`thm:partial`) in `docs/chenye.tex`, lines 220-260.

Normalisation: both the paper and the base library take `ar = -log_q bias` with `q = |F|`;
over `F_p` this is `-logb p bias`, so no mismatch. The paper works over arbitrary `F_q`; we only
need prime fields.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe

open RestrictedAPInverse

/-- Partition-rank decompositions are subadditive (chenye.tex L235, Lemma bias (i), partition
rank part: "follows immediately from the definition"). -/
theorem partitionRankLE_add {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    {α β : (∀ i, G i) → ZMod p} {r s : ℕ}
    (hα : PartitionRankLE p α r) (hβ : PartitionRankLE p β s) :
    PartitionRankLE p (fun x => α x + β x) (r + s) := by
  obtain ⟨r1, hr1, I1, b1, g1, h1, e1⟩ := hα
  obtain ⟨r2, hr2, I2, b2, g2, h2, e2⟩ := hβ
  refine ⟨r1 + r2, by omega, Fin.append I1 I2, Fin.append b1 b2, Fin.append g1 g2, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using h1 i
    · simpa using h2 i
  · intro x
    rw [Fin.sum_univ_add]
    simp [e1 x, e2 x]

/-! ## Step lemmas -/

/-- **Step 1** (chenye.tex L240-241, Lemma `lem:bias` (ii), citing Lovett, Thm 1.7(i)):
`ar ≤ pr` for forms in `a ≥ 2` variables. -/
theorem arank_le_prank (a : ℕ) (ha : 2 ≤ a) (p : ℕ) [Fact p.Prime] (G : Fin a → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T) :
    arank p T ≤ prank p T := by
  exact Basic.arank_le_prank_proof a ha p G T hT

/-- **Step 2** (chenye.tex L248, Lemma `lem:bias` (iv)): if `T ≠ 0` and `q ≥ (d-1)^2` then
`ar T ≥ 1/2`. (Proof there: restrict to a line spanned by a nonvanishing point, Lovett
Thm 1.7(ii).) -/
theorem arank_ge_half (a : ℕ) (ha : 2 ≤ a) (p : ℕ) [Fact p.Prime] (hp : (a - 1) ^ 2 ≤ p)
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T)
    (hne : ∃ x, T x ≠ 0) : (1 : ℝ) / 2 ≤ arank p T := by
  exact Half.arank_ge_half_proof a ha p hp G T hT hne

-- `partial_approx` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

-- `small_field` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

/-- **Step 5** (chenye.tex L257, "when `d = 2`, Theorem 1.1 is obvious since both ranks equal
the matrix rank"): for `a = 2`, `pr ≤ ar`. -/
theorem matrix_case (p : ℕ) [Fact p.Prime] (G : Fin 2 → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p)
    (hT : IsFormOn p Finset.univ T) :
    ∃ r : ℕ, (r : ℝ) ≤ arank p T ∧ PartitionRankLE p T r := by
  exact Basic.matrix_case_proof p G T hT

/-! ## The iteration (chenye.tex L250-260) -/

/-- Core of the iteration, for `d ≥ 3`, `q ≥ max Q (d-1)^2`: every form with `ar T < 2^k / 2`
has `pr ≤ 2 C ar`. Induction on `k` replacing the sequence `T_i`; base case `k = 0` is the
termination (`ar < 1/2` forces `T = 0`). -/
theorem iterate (a : ℕ) (ha : 3 ≤ a) (C : ℝ) (hC : 0 < C) (Q : ℕ)
    (hQ : ∀ (p : ℕ) [Fact p.Prime], Q ≤ p → ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T →
          ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
            arank p T' ≤ arank p T / 2 ∧
            ∃ r : ℕ, (r : ℝ) ≤ C * arank p T ∧ PartitionRankLE p (fun x => T x - T' x) r)
    (p : ℕ) [Fact p.Prime] (hp : (a - 1) ^ 2 ≤ p) (hpQ : Q ≤ p)
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] :
    ∀ (k : ℕ) (T : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ T →
      arank p T < (2 : ℝ) ^ k / 2 →
        ∃ r : ℕ, (r : ℝ) ≤ 2 * C * arank p T ∧ PartitionRankLE p T r := by
  intro k
  induction k with
  | zero =>
    intro T hT h
    have h0 : ∀ x, T x = 0 := by
      by_contra hc
      push Not at hc
      have := arank_ge_half a (by omega) p hp G T hT hc
      norm_num at h
      linarith
    refine ⟨0, ?_, (partitionRankLE_zero_iff T).2 h0⟩
    have : arank p T = -Real.logb p (bias p T).re := rfl
    have hb : bias p T = 1 := by
      simp [bias, h0, ep_zero]
    simp [this, hb]
  | succ k ih =>
    intro T hT h
    obtain ⟨T', hT', har, r0, hr0, hpr0⟩ := hQ p hpQ G T hT
    have h' : arank p T' < (2 : ℝ) ^ k / 2 := by
      rw [pow_succ] at h; linarith
    obtain ⟨r1, hr1, hpr1⟩ := ih T' hT' h'
    refine ⟨r0 + r1, ?_, ?_⟩
    · push_cast
      nlinarith
    · have := partitionRankLE_add hpr0 hpr1
      have e : (fun x => (T x - T' x) + T' x) = T := by funext x; ring
      rwa [e] at this

end RestrictedKAP.PIT.ChenYe

namespace RestrictedKAP.PIT.ChenYe

open RestrictedAPInverse

-- `chen_ye_proof` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

end RestrictedKAP.PIT.ChenYe
