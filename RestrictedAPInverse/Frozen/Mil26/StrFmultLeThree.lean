module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Proof.Mil26.StrFmultLeThree

/-!
# Frozen: `RestrictedAPInverse.Mil26.strFmult_le_three`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: Milićević, arXiv 2609.33733v2, `arXiv:2609.33733v2/multihom2.tex` L275-277 (Theorem `strFmult`), restricted to at
most three variables, with the convention of L443 (`p` and `k` fixed, so the constants depend on `p` and `k` only).
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26

open Classical in
/-- **[Mil26] Theorem 4 for `k ≤ 3`** (`strFmult`, `arXiv:2609.33733v2/multihom2.tex` L275-L277, restricted to at most
three variables): quasipolynomial structure theorem for Freiman multihomomorphisms. Constants depend only
on `p` and `k` (L443); "density `c`" is read as `|A| ≥ c |G_{[k]}|` (the bound is monotone in `c`); agreement points
are counted in `A`. -/
theorem strFmult_le_three (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k ≤ 3) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) :=
  by exact RestrictedAPInverse.Proof.Mil26.strFmult_le_three

end RestrictedAPInverse.Mil26
