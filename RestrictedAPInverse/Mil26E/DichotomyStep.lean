module

public import RestrictedAPInverse.Mil26E.DichotomyWire

/-!
# [Mil26] §3: the induction step `ExtStep` and the dichotomy, conditional on `ExtToU`

The extension invariant and the dichotomy `nonvanishing-or-variety-dichotomy`
(arXiv:2609.33733v2/multihom2.tex L1126-L1210).

* `ext_step_of_extToU`: `ExtStep W H Rf Lf` with `Rf r' = r' + Rcod p c C_z A_z r'` and `Lf ℓ = (k+2)^2 ℓ 2^k`, from `ExtToU k`
  (the step `extension-to-U`). The constants `c, C_z, A_z` depend on `k` only; `Rf` depends on `p` and `k`.
* `dichotomy_of_extToU`: the proposition with these constants (conditional on `ExtToU k`, distinct name).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Step

/-- `ExtStep` from `ExtToU`: the constants `c, C_z, A_z` precede `p` and the spaces; the codimension bound is
`Rf r' = r' + Rcod p c C_z A_z r'` and the formula length `Lf ℓ = (k+2)^2 ℓ 2^k`. -/
theorem ext_step_of_extToU {k : ℕ} (hU : ExtToU k) :
    ∃ (c : ℕ) (Cz Az : ℝ), 0 < Cz ∧ 0 < Az ∧
      ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
        ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
          (H : Type) [AddCommGroup H] [Module (ZMod p) H] {r : ℕ} (W : MixedLinearMap p G r),
          ExtStep W H (fun r' => r' + Rcod p c Cz Az r') (fun ℓ => (k + 2) ^ 2 * ℓ * 2 ^ k) := by
  obtain ⟨c, Cz, Az, hCz, hAz, hdom⟩ := ext_step_domain hU
  refine ⟨c, Cz, Az, hCz, hAz, ?_⟩
  intro p _ ι _ _ hk G _ _ _ H _ _ r W P I hP hIP hmax r' ℓ hinv
  have h := ext_invariant_of_extOp (L := (k + 2) ^ 2 * 2 ^ k) (R := Rcod p c Cz Az r') W P I H hinv
    (fun s D hs hDh hDd => hdom p ι hk G H P hP I hIP hmax r' s D hs hDh hDd)
  have e : (k + 2) ^ 2 * 2 ^ k * ℓ = (k + 2) ^ 2 * ℓ * 2 ^ k := by ring
  rwa [e] at h

open Classical in
/-- **`nonvanishing-or-variety-dichotomy`** ([Mil26] L1126-L1132) conditional on `ExtToU k` (the step
`extension-to-U`): the constants `c, C_z, A_z` depend on `k` only. For every `p` and homogeneous `W` of codimension `r` there
is a homogeneous `C ⊆ W` of codimension at most `Rf^[2^k] r` (`Rf r' = r' + Rcod p c C_z A_z r'`) such that for every family
of multilinear maps on `W`, (A) or (B) holds with `ℓ = Lf^[2^k] 1`, `Lf ℓ = (k+2)^2 ℓ 2^k`. -/
theorem dichotomy_of_extToU {k : ℕ} (hU : ExtToU k) :
    ∃ (c : ℕ) (Cz Az : ℝ), 0 < Cz ∧ 0 < Az ∧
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
  obtain ⟨c, Cz, Az, hCz, hAz, hst⟩ := ext_step_of_extToU hU
  refine ⟨c, Cz, Az, hCz, hAz, ?_⟩
  intro p _ ι _ _ hk G _ _ _ H _ _ r W hW
  exact dichotomy_of_step W hW H _ _ (hst p ι hk G H W)

end Step

end RestrictedAPInverse.Mil26E
