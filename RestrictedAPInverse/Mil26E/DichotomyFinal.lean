module

public import RestrictedAPInverse.Mil26E.DichotomyExtToUMain

/-!
# [Mil26] §3: Proposition `nonvanishing-or-variety-dichotomy`, unconditionally

Proposition `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1126-L1132, proof L1144-L1210).

`dichotomy_unconditional k`: `dichotomy_of_extToU` instantiated with `extToU k`, together with the polynomial bound
`Rcod p c C_z A_z r' ≤ K (r'+1)^B` (`Rcod_le_poly`) for each `p`. The constants `c, C_z, A_z` depend on `k` only; `K, B`
depend on `p` and `k` (the source's `r^{O(1)}`, constants depending on `p, k`). `Rf r' = r' + Rcod p c C_z A_z r'` and
`Lf ℓ = (k+2)^2 ℓ 2^k` are explicit.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Final

open Classical in
/-- **`nonvanishing-or-variety-dichotomy`** ([Mil26] L1126-L1132), unconditionally. For every `k` there are constants
`c, C_z, A_z` (depending on `k` only) such that for every `p`: the codimension bound `Rf r' = r' + Rcod p c C_z A_z r'`
satisfies `Rcod p c C_z A_z r' ≤ K (r'+1)^B` for some `K, B`; and for every homogeneous `W` of codimension `r` there is a
homogeneous `C ⊆ W` of codimension at most `Rf^[2^k] r` such that for every family of maps multilinear on `W`, (A) or (B)
holds with `ℓ = Lf^[2^k] 1`, `Lf ℓ = (k+2)^2 ℓ 2^k`. -/
theorem dichotomy_unconditional (k : ℕ) :
    ∃ (c : ℕ) (Cz Az : ℝ), 0 < Cz ∧ 0 < Az ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ K B : ℕ, ∀ r' : ℕ, Rcod p c Cz Az r' ≤ K * (r' + 1) ^ B) ∧
      ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
        ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
          (H : Type) [AddCommGroup H] [Module (ZMod p) H] {r : ℕ} (W : MixedLinearMap p G r), W.IsHomogeneous →
          ∃ (s : ℕ) (C : MixedLinearMap p G s),
            s ≤ (fun r' => r' + Rcod p c Cz Az r')^[2 ^ Fintype.card ι] r ∧ C.IsHomogeneous ∧
              C.zeroSet ⊆ W.zeroSet ∧
              ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ i, IsMultilinearOn W.zeroSet (ψ i)) →
                (∃ x ∈ W.zeroSet, (m : ℝ) / (2 ^ (Fintype.card ι + 1) *
                    ((fun ℓ => (k + 2) ^ 2 * ℓ * 2 ^ k)^[2 ^ Fintype.card ι] 1 : ℕ)) ≤
                  ((Finset.univ.filter fun i => ψ i x ≠ 0).card : ℝ)) ∨
                ((m : ℝ) / 2 ≤ ((Finset.univ.filter fun i => ∀ x ∈ C.zeroSet, ψ i x = 0).card : ℝ)) := by
  obtain ⟨c, Cz, Az, hCz, hAz, hmain⟩ := dichotomy_of_extToU (extToU k)
  exact ⟨c, Cz, Az, hCz, hAz, fun p _ => Rcod_le_poly p c Cz Az hCz hAz, hmain⟩

end Final

end RestrictedAPInverse.Mil26E
