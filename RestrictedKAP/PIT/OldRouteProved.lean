module

public import RestrictedKAP.PIT.RanFinalProved

/-!
# Old-route statements of [PIT26], proved from the general-arity results

`CommonFactors.common_physical_factors_relative` (relative form of Theorem 1.3),
`square_free_coordinates_free` and `square_free_coordinates_estimate` (Theorem 1.4, qualitative and
quantitative) used to be sorried statements in `CommonFactors.lean` and `Coordinates.lean`. They are
moved here unchanged (same names and statements) and proved from `ledger_halving` (now proved),
`CapAdjoin.capAdjoinStmt_of_lcapStmt`, `Gen.rinputTop`, `GenFree.freeStmt_of_core` and
`Gen14.estimateStmt_of_core`. No `sorry`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.CommonFactors
open RestrictedKAP.PIT
open RestrictedAPInverse

/-- **Relative form of [PIT26, Theorem 1.3]** (`pit26.txt` L114-L120, with the accounting of L1006-L1031
and L1042-L1049): *Starting with an ideal generated on nonempty proper supports, a pencil of
maximum relative rank `r` can be captured by adjoining `O_{p,d}(r)` ordinary generators; for a
sufficiently strong original list on its unary kernel the total new cost relative to that list is
`O_{p,d}(r)`.*

*Interpretation.* "Sufficiently strong" is: slope `≥ L` (`HasSlope`) on every support `I` of size
`2 ≤ |I| < d`, with the threshold `L = L(p,d)`, and independent unary generators. The "ordinary
generators" adjoined include all unary restrictions made during regularization (a unary restriction
is the unary generator that cuts it out), so the single count `m₁ ≤ C r` is the "total new cost".
"Maximum relative rank `r`" is `RelRankLE p J₀ φ₀ (T a) r` for every `a`. The conclusion is
membership in the ideal of the old list followed by the new one. Regularization only enlarges the
effective ideal, so it does not appear.

*Not stated:* the version for an arbitrary (weak) starting list, where the cost is
`O(r + ∑ z_I)` with the debits `z_I` for lost old directions (L1031-L1049), and the random
version of the relative form. -/
theorem common_physical_factors_relative (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hdp : d < p) :
    ∃ L C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
        ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
          ProperFactors p J₀ φ₀ → UnaryIndependent p J₀ φ₀ →
          (∀ I : Finset (Fin d), 2 ≤ I.card → I ⊂ Finset.univ → HasSlope p J₀ φ₀ I L) →
          ∀ r : ℕ, (∀ a, RelRankLE p J₀ φ₀ (T a) r) →
          ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
            (m₁ : ℝ) ≤ C * r ∧ ProperFactors p J₁ φ₁ ∧
            ∀ a, InIdealOf p (Fin.append J₀ J₁) (Fin.append φ₀ φ₁) (T a) := by
  obtain ⟨L, C, hC, h⟩ := CapAdjoin.capAdjoinStmt_of_lcapStmt
    (RanSteps.Raw.combined_of_ledger p (by omega) (RanSteps.Raw.ledger_halving p) d hd hdp).2
  exact ⟨L, C, hC, h⟩

end RestrictedKAP.PIT.CommonFactors

namespace RestrictedKAP.PIT
open RestrictedKAP.PIT.Gen

/-- **[PIT26, Theorem 1.4], qualitative form (L133-134).**  Fix `d < p`, `p ≥ 5`.  There are
thresholds `thr I` (for `I ⊆ [d]`, depending only on `p, d`) such that every list on proper
supports of `[d]` (any finite `𝔽_p`-spaces `G i`, any number of generators) that is strong with
respect to `thr` has free coordinates through every square-free degree on `[d]`. -/
theorem square_free_coordinates_free (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hdp : d < p) :
    ∃ thr : Finset (Fin d) → ℝ,
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (L : FormList p G),
        (∀ k, L.supp k ≠ Finset.univ) → L.IsStrong thr →
        L.HasFreeCoordinatesThrough Set.univ := by
  rcases Nat.lt_or_ge d 3 with hd | hd
  · exact GenFree.freeStmt_of_mfull fun h h2 hh => absurd hh (by omega)
  · exact GenFree.freeStmt_of_core hd (coreStmt_of_top (Gen.rinputTop p) d
      (fun q h2 hq => RanSteps.Raw.combined_of_ledger p (by omega) (RanSteps.Raw.ledger_halving p) q h2 (by omega)))

open Classical in
/-- **[PIT26, Theorem 1.4], quantitative form (L134-152, with (M) of L264-266).**

Setting (all constants `C`, `thr` depend only on `p, d`): `L` is a list on proper supports of
`[d]`, with independent unaries, and has slope at least `Lsl A ≥ thr A > 0` on every support `A`
with `|A| ≥ 2`.  Fix a slot `j`; generators missing `j` are *scalar*, the others *marked*;
`h` with `2 ≤ h < d` is the maximal degree (support size) of a marked generator.  `H` is the set
of marked generators of degree `h`; `S ∪ V` are all remaining generators (scalar ones and marked
ones of smaller degree).  Let `Y` be an initial product restriction of total codimension
`c0 = ∑ᵢ codim Yᵢ`; `Pₖ` (`k ∈ H`) be forms on the complementary slots `([d] \ supp k)` of the
restricted product; `E` a form of partition rank `≤ w` on the restricted product; and suppose
`∑_{k∈H} Hₖ Pₖ ∈ (S, V) + E` on the restricted product (the ideal being the one of the restricted
list in the top degree `[d]`).

Conclusion: grouping the tuples `(Pₖ)` by native support `I = supp k` (`k ∈ H`), the tuple
for `I` has rank `r I` (`TupleRelRankLE`: partition rank on the coefficient index and the
complementary slots, modulo the restricted scalar ideal on the complementary slots), and
`∑_I r I ≤ C (w + c0 ∑_A 1/Lsl A)` where `A` ranges over the nonlinear support grades of `L`
(supports `A` with `|A| ≥ 2` carrying a generator).

Interpretive choices: "indexed in a basis of its support grade" is not a constraint on the
list (we only need the `Hₖ` to be the generators); `pr E = w` is relaxed to `pr E ≤ w`
(equivalent statement); the sum `∑_A` ranges over grades that carry generators. -/
theorem square_free_coordinates_estimate (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ)
    (hdp : d < p) :
    ∃ (C : ℝ) (thr : Finset (Fin d) → ℝ), 0 < C ∧ (∀ A, 0 < thr A) ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (L : FormList p G),
        (∀ k, L.supp k ≠ Finset.univ) → L.UnaryIndependent →
        ∀ Lsl : Finset (Fin d) → ℝ, (∀ A, 2 ≤ A.card → thr A ≤ Lsl A) →
        (∀ A, 2 ≤ A.card → HasSlopeAtLeast p L A (Lsl A)) →
        ∀ (j : Fin d) (h : ℕ), 2 ≤ h → h < d →
        (∀ k, j ∈ L.supp k → (L.supp k).card ≤ h) →
        (∃ k, j ∈ L.supp k ∧ (L.supp k).card = h) →
        ∀ (Y : ∀ i, Submodule (ZMod p) (G i))
          (P : Fin L.m → (∀ i, Y i) → ZMod p) (E : (∀ i, Y i) → ZMod p) (w : ℕ),
        (∀ k, j ∈ L.supp k → (L.supp k).card = h →
          RestrictedAPInverse.IsFormOn p (L.supp k)ᶜ (P k)) →
        RestrictedAPInverse.PartitionRankLE p E w →
        (fun y => (∑ k ∈ Finset.univ.filter (fun k => j ∈ L.supp k ∧ (L.supp k).card = h),
            (L.restrict Y).form k y * P k y) - E y) ∈
          idealOn p Finset.univ (L.restrict Y)
            (fun k => ¬ (j ∈ L.supp k ∧ (L.supp k).card = h)) →
        ∃ r : Finset (Fin d) → ℕ,
          (∀ I ∈ (Finset.univ.filter (fun k => j ∈ L.supp k ∧ (L.supp k).card = h)).image L.supp,
            TupleRelRankLE p (L.restrict Y) Iᶜ
              (Finset.univ.filter (fun k => j ∈ L.supp k ∧ (L.supp k).card = h ∧ L.supp k = I))
              P (r I)) ∧
          ((∑ I ∈ (Finset.univ.filter
                (fun k => j ∈ L.supp k ∧ (L.supp k).card = h)).image L.supp, r I : ℕ) : ℝ) ≤
            C * ((w : ℝ) + (∑ i, (Module.finrank (ZMod p) (G i ⧸ Y i) : ℝ)) *
              ∑ A ∈ Finset.univ.filter
                (fun A : Finset (Fin d) => 2 ≤ A.card ∧ ∃ k, L.supp k = A), 1 / Lsl A) := by
  rcases Nat.lt_or_ge d 3 with hd | hd
  · exact Gen14.estimateStmt_of_mfull (C := 0) (ϑ := 0) le_rfl fun h h2 hh => absurd hh (by omega)
  · exact Gen14.estimateStmt_of_core hd (coreStmt_of_top (Gen.rinputTop p) d
      (fun q h2 hq => RanSteps.Raw.combined_of_ledger p (by omega) (RanSteps.Raw.ledger_halving p) q h2 (by omega)))

end RestrictedKAP.PIT
