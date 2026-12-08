module

public import RestrictedAPInverse.GM.FreBSG
public import RestrictedAPInverse.Frozen.Mil26.Invhomm

/-!
# [GM] Theorem `FreBSG`, unconditionally

The conditional `GM.freBSG_of_invhomm` applied to the proved frozen theorem `RestrictedAPInverse.Mil26.invhomm`. The
verbatim copy `GM.InvhommStmt p` is accepted for `Mil26.invhomm p` by `Iff.rfl`-style unfolding (same decidability
instances, both statements being elaborated under `open Classical`).
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse
namespace GM

/-- The verbatim copy `GM.InvhommStmt p` is the frozen statement of `Mil26.invhomm p`. -/
theorem invhommStmt (p : ℕ) [Fact p.Prime] : InvhommStmt p := RestrictedAPInverse.Mil26.invhomm p

open Classical in
/-- **`GM.FreBSG`** ([GM] L785-L787, `arXiv:2002.11667v4/quantitative-Uk.tex`), unconditional: there are constants `C > 0`, `A ≥ 1`
(depending only on `p`) such that for finite `𝔽_p`-vector spaces `G, H`, `A' ⊆ G`, `ψ : G → H` respecting at least `c|G|³`
additive quadruples in `A'⁴` and `c > 0`, there is an affine `α : G → H` with `#{x ∈ A' : α x = ψ x} ≥ exp(-C (log(2/c))^A) |G|`.
The proof is `freBSG_of_invhomm` applied to the frozen `Mil26.invhomm`. -/
theorem freBSG (p : ℕ) [Fact p.Prime] :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
      ∀ (G H : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [AddCommGroup H] [Module (ZMod p) H]
        [Fintype H] (A' : Finset G) (ψ : G → H) (c : ℝ), 0 < c →
        c * (Fintype.card G : ℝ) ^ 3 ≤
          ((Finset.univ.filter fun q : G × G × G × G =>
            q.1 ∈ A' ∧ q.2.1 ∈ A' ∧ q.2.2.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ψ q.1 + ψ q.2.1 = ψ q.2.2.1 + ψ q.2.2.2).card : ℝ) →
        ∃ α : G → H, IsAffineMap α ∧
          Real.exp (-(C * Real.log (2 / c) ^ A)) * (Fintype.card G : ℝ) ≤
            ((A'.filter fun x => α x = ψ x).card : ℝ) :=
  freBSG_of_invhomm p (invhommStmt p)

end GM
end RestrictedAPInverse
