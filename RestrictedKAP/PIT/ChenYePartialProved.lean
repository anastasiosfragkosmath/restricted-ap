module

public import RestrictedKAP.PIT.ChenYeFinal

/-!
# Proved replacements for the sorried lemmas of `ChenYePartial` and `ChenYeSteps`

The lemmas `arank_add_le`, ..., `lem_refine` of `ChenYePartial.lean` and `partial_approx`,
`small_field` of `ChenYeSteps.lean` are `sorry` there, but their statements are proved in later
files (which import those two, so the proofs cannot be placed in-line without an import cycle).
Each `*_proved` theorem below has exactly the statement of the original (`type_of%`), and is proved
by the existing development.  The originals have been moved here (same names, statements) and
proved from these twins, so that they are sorry-free.  None of the sorried originals lies on the path to `chen_ye_final`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.Partial

open RestrictedAPInverse
open RestrictedKAP.PIT.ChenYe

/-- Lemma `lem:bias` (i), analytic-rank part (chenye.tex L289-L291, L297; Lovett, Thm 1.5):
`ar(S + T) ≤ ar(S) + ar(T)`. (The partition-rank part is `partitionRankLE_add`.) -/
theorem arank_add_le (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (S T : (∀ i, G i) → ZMod p)
    (hS : IsFormOn p Finset.univ S) (hT : IsFormOn p Finset.univ T) :
    arank p (fun x => S x + T x) ≤ arank p S + arank p T := by
  apply @Lovett.arank_add_le_proof
  all_goals assumption

/-- Lemma `lem:bias` (iii) (chenye.tex L292, L297; Bhowmick–Dvir–Raz, Lemma 1.4.7): analytic
rank does not increase under restriction along linear maps `φ_i : W_i → V_i`. -/
theorem arank_comp_le (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {G W : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module (ZMod p) (W i)] [∀ i, Fintype (W i)] (T : (∀ i, G i) → ZMod p)
    (hT : IsFormOn p Finset.univ T) (φ : ∀ i, W i →ₗ[ZMod p] G i) :
    arank p (fun w : ∀ i, W i => T fun i => φ i (w i)) ≤ arank p T := by
  apply @Lovett.arank_comp_le_proof
  all_goals assumption

/-- Proposition `prop:fibers` (chenye.tex L322-L339), over `F_p`: there is a system `Γ` of
multilinear equations on `X` (homogeneous, i.e. every equation depends on a nonempty set of
coordinates, as produced by Milićević's theorem `thm:weak` = `LowCodim.weakinverse`) with
`|Γ| + max_{x ∈ Z(Γ)} rk M_T(x) ≤ C_d (ar(T) + 1)`; `β` is the maximum (or any upper bound
of the ranks, which is all that is used). -/
theorem prop_fibers (a : ℕ) (ha : 3 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T →
          ∃ (s : ℕ) (Γ : MixedLinearMap p G s) (β : ℕ), Γ.IsHomogeneous ∧
            (∀ j, Γ.supp j ⊆ baseSet a) ∧
            (∀ x ∈ Γ.zeroSet, fiberRank p (by omega) T x ≤ β) ∧
            (s : ℝ) + β ≤ C * (arank p T + 1) := by
  apply @Fibers.prop_fibers_proof
  all_goals assumption

/-- Proposition `prop:relativeschur` (chenye.tex L444-L452), `k = d - 2 = a - 2`, `q = p > k`.
`β` is any upper bound for the ranks `rk M_T(x)`, `x ∈ Z(Γ)` (the paper takes the maximum; the
conclusions are monotone in `β`).  `Γ'` is again homogeneous (the proof of `lem:refine`
only produces equations on nonempty subsets of supports). -/
theorem prop_relativeschur (a : ℕ) (ha : 3 ≤ a) (p : ℕ) [Fact p.Prime] (hp : a - 2 < p)
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T)
    {s : ℕ} (Γ : MixedLinearMap p G s) (hΓh : Γ.IsHomogeneous)
    (hΓ : ∀ j, Γ.supp j ⊆ baseSet a) (β : ℕ)
    (hβ : ∀ x ∈ Γ.zeroSet, fiberRank p (by omega) T x ≤ β) :
    ∃ (s' : ℕ) (Γ' : MixedLinearMap p G s') (S : (∀ i, G i) → ZMod p),
      IsFormOn p Finset.univ S ∧ Γ'.IsHomogeneous ∧ (∀ j, Γ'.supp j ⊆ baseSet a) ∧
      Γ'.zeroSet ⊆ Γ.zeroSet ∧ s' ≤ (2 ^ (a - 2) - 1) * s ∧
      PartitionRankLE p (fun x => T x - S x) (2 ^ (a - 2) * β) ∧
      ∀ x ∈ Γ'.zeroSet, (fiberRank p (by omega) S x : ℝ) ≤
        ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β / ((p : ℝ) - ((a - 2 : ℕ) : ℝ)) := by
  apply @Schur2.prop_relativeschur_proof
  all_goals assumption

/-- Proposition `prop:all`, `d = 3` (chenye.tex L670-L677, item (i)). -/
theorem prop_all_three (p : ℕ) [Fact p.Prime] (G : Fin 3 → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p)
    (hT : IsFormOn p Finset.univ T) {s : ℕ} (Γ : MixedLinearMap p G s) (hΓh : Γ.IsHomogeneous)
    (hΓ : ∀ j, Γ.supp j ⊆ baseSet 3) (t : ℝ)
    (ht : ∀ x ∈ Γ.zeroSet, (fiberRank p (by omega) T x : ℝ) ≤ t) :
    ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
      PartitionRankLE p (fun x => T x - T' x) s ∧ arank p T' ≤ t := by
  apply @AllThree.prop_all_three_proof
  all_goals assumption

/-- Proposition `prop:all`, `d ≥ 4` (chenye.tex L670-L677, item (ii)): `T'` does not depend on
`m`, and the bound holds for every integer `m` with `2(d-3) ≤ m ≤ q^{2^{4-d}}`; the implied
constant depends only on `d`. -/
theorem prop_all_ge_four (a : ℕ) (ha : 4 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T → ∀ {s : ℕ} (Γ : MixedLinearMap p G s), Γ.IsHomogeneous →
          (∀ j, Γ.supp j ⊆ baseSet a) → ∀ t : ℝ,
          (∀ x ∈ Γ.zeroSet, (fiberRank p (by omega) T x : ℝ) ≤ t) →
          ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C * s ∧ PartitionRankLE p (fun x => T x - T' x) r) ∧
            ∀ m : ℕ, 2 * (a - 3) ≤ m → (m : ℝ) ≤ (p : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4)) →
              arank p T' ≤ C * ((s : ℝ) / m + (m : ℝ) ^ (2 ^ (a - 3) - 1) * t) := by
  apply @AllFour3.prop_all_ge_four_proof
  all_goals assumption

section Rational

variable {F : Type*} [Field F] {k m n : ℕ}

/-- Lemma `lem:line` (chenye.tex L341-L350): rank drop estimate for special fibers.
`L(t)` is a polynomial matrix in one variable; `Δ ⊆ F` with `δ = |Δ|`. -/
theorem lem_line (L : Matrix (Fin m) (Fin n) (Polynomial F)) (Δ : Finset F) (α β : ℕ)
    (hα : α < Δ.card) (hdeg : ∀ i j, (L i j).natDegree ≤ α)
    (hrk : ∀ a ∈ Δ, (L.map (Polynomial.eval a)).rank ≤ β) :
    ((L.map (algebraMap (Polynomial F) (RatFunc F))).rank : ℝ) - β ≤
      α * β / ((Δ.card : ℝ) - α) := by
  apply @Schur.lem_line_proof
  all_goals assumption

/-- Lemma `lem:boolean` (chenye.tex L366-L372): `rk_F [R]_0(𝟙) ≤ ∑_{I ⊆ [k]} rk_{F(t)} R(t 𝟙_I)`. -/
theorem lem_boolean (R : RatMat F k m n) :
    ((R.coeffMat Finset.univ).rank : ℝ) ≤ ∑ I : Finset (Fin k), ((R.onLine I).rank : ℝ) := by
  apply @Schur.lem_boolean_proof
  all_goals assumption

/-- Lemma `lem:schur-coefficient` (chenye.tex L401-L408): rank estimate for the differential
Schur complement.  `L = [[A,B],[C,D]]` has degree `≤ 1` in each variable, `A(0)` is invertible,
`ℓ = rk L(0)`, and `rk L(a 𝟙_I) ≤ ℓ` for `a ∈ Δ`, `∅ ≠ I ⊆ [k]`. -/
theorem lem_schur_coefficient {ℓ m' n' : ℕ} (hk : 1 ≤ k) (Δ : Finset F) (h0 : (0 : F) ∈ Δ)
    (hΔ : k < Δ.card)
    (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F))
    (C : Matrix (Fin m') (Fin ℓ) (MvPolynomial (Fin k) F))
    (D : Matrix (Fin m') (Fin n') (MvPolynomial (Fin k) F))
    (hdeg : ∀ i j v, ((Matrix.fromBlocks A B C D) i j).degreeOf v ≤ 1)
    (hA : MvPolynomial.constantCoeff A.det ≠ 0)
    (hℓ : ((Matrix.fromBlocks A B C D).map MvPolynomial.constantCoeff).rank = ℓ)
    (hrk : ∀ a ∈ Δ, ∀ I : Finset (Fin k), I.Nonempty →
      ((Matrix.fromBlocks A B C D).map
        (MvPolynomial.aeval fun i => if i ∈ I then a else (0 : F))).rank ≤ ℓ) :
    (((schurRat A B C D hA).coeffMat Finset.univ).rank : ℝ) ≤
      k * 2 ^ (k - 1) * ℓ / ((Δ.card : ℝ) - k) := by
  apply @Schur.lem_schur_coefficient_proof
  all_goals assumption

/-- Lemma `lem:coefficient rule` (chenye.tex L485-L489), written in the coordinates `u` of
`R(a + u ⊙ x)` for fixed `x` (so that `R_I(x_I)` is the coefficient of `∏_{i∈I} u_i`; chenye.tex
L478-L480): the Leibniz rule `(RQ)_I = ∑_{J ⊆ I} R_J Q_{I∖J}`.  Stated for matrices of formal power
series, which contain the regular rational matrix functions. -/
theorem lem_coefficient_rule {l : ℕ} (R : Matrix (Fin m) (Fin n) (MvPowerSeries (Fin k) F))
    (Q : Matrix (Fin n) (Fin l) (MvPowerSeries (Fin k) F)) (I : Finset (Fin k)) :
    (R * Q).map (sqfreeCoeff I) =
      ∑ J ∈ I.powerset, R.map (sqfreeCoeff J) * Q.map (sqfreeCoeff (I \ J)) := by
  apply @AllFour.lem_coefficient_rule_proof
  all_goals assumption

/-- Lemma `lem:kernel-interpolation` (chenye.tex L520-L528), in the normalisation
`L(0) = diag(I_ℓ, 0)` of its proof (L495-L499): the set `G` of vectors `y` with
`P_{I^c}(𝟙_{I^c}) y = ∑_{ξ ∈ Ω_Δ} ξ^I v_ξ` (`I ⊆ [k]`) for some `v_ξ ∈ ker L(ξ)` is a linear
subspace of codimension `≤ k 2^{k-1} ℓ / (δ - k)`. -/
theorem lem_kernel_interpolation {ℓ m' n' : ℕ} (Δ : Finset F) (h0 : (0 : F) ∈ Δ)
    (hΔ : k < Δ.card) (hk : 1 ≤ k)
    (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F))
    (C : Matrix (Fin m') (Fin ℓ) (MvPolynomial (Fin k) F))
    (D : Matrix (Fin m') (Fin n') (MvPolynomial (Fin k) F))
    (hdeg : ∀ i j v, ((Matrix.fromBlocks A B C D) i j).degreeOf v ≤ 1)
    (hL0 : (Matrix.fromBlocks A B C D).map MvPolynomial.constantCoeff =
      Matrix.fromBlocks 1 0 0 0)
    (hrk : ∀ ξ ∈ omegaSet Δ k,
      ((Matrix.fromBlocks A B C D).map (MvPolynomial.aeval ξ)).rank ≤ ℓ) :
    ∃ W : Submodule F (Fin ℓ ⊕ Fin n' → F),
      (W : Set (Fin ℓ ⊕ Fin n' → F)) = {y | ∃ v : (Fin k → F) → (Fin ℓ ⊕ Fin n' → F),
        (∀ ξ ∈ omegaSet Δ k,
          ((Matrix.fromBlocks A B C D).map (MvPolynomial.aeval ξ)).mulVec (v ξ) = 0) ∧
        ∀ I : Finset (Fin k),
          ((kernelProjector A B).map (sqfreeCoeff Iᶜ)).mulVec y =
            ∑ ξ ∈ omegaSet Δ k, (∏ i ∈ I, ξ i) • v ξ} ∧
      (Module.finrank F ((Fin ℓ ⊕ Fin n' → F) ⧸ W) : ℝ) ≤
        k * 2 ^ (k - 1) * ℓ / ((Δ.card : ℝ) - k) := by
  apply @KernelInterp.lem_kernel_interpolation_proof
  all_goals assumption

end Rational

section Spaces

/-- Lemma `lem:analytic quotient` (chenye.tex L576-L581): substitution method for analytic rank.
`ψ_i : G'_i → G_i` are bijective for `i ≠ k+1` (the identities of the paper) and `ψ_{k+1} = φ`
is injective: `ar(T ∘ ψ) ≥ ar(T) - dim V_{k+1} + dim W`. -/
theorem lem_analytic_quotient (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k)
    {G G' : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module (ZMod p) (G' i)]
    [∀ i, Fintype (G' i)] (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T)
    (ψ : ∀ i, G' i →ₗ[ZMod p] G i) (hψ : ∀ i, i ≠ Fin.last k → Function.Bijective (ψ i))
    (hlast : Function.Injective (ψ (Fin.last k))) :
    arank p T - Module.finrank (ZMod p) (G (Fin.last k)) +
        Module.finrank (ZMod p) (G' (Fin.last k)) ≤
      arank p (fun w : ∀ i, G' i => T fun i => ψ i (w i)) := by
  apply @Lovett.lem_analytic_quotient_proof
  all_goals assumption

end Spaces

section Kernel

variable {p : ℕ} {k l : ℕ} {G : Fin (k + 1 + l) → Type}

/-- Lemma `lem:kernel` (chenye.tex L588-L603): elimination of multilinear equations.
`L` is the matrix polynomial `L(x)y = (L_c(x,y))_c` of degree `≤ 1` in each `x_i` and linear
in `y`; `ℓ` bounds `rk L(x)` on `Z(Γ)` (the paper takes the max; the conclusions are monotone
in `ℓ`).  Here `q = p`. -/
theorem lem_kernel [Fact p.Prime] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (hk : 1 ≤ k) (hl : 2 ≤ l) {s : ℕ} (Γ : MixedLinearMap p G s)
    (hΓh : Γ.IsHomogeneous) (hΓ : ∀ j, Γ.supp j ⊆ kX k l) {m : ℕ}
    (Lc : Fin m → (∀ i, G i) → ZMod p)
    (hLaff : ∀ c, IsAffineOn (insert (kY k l) (kX k l)) (Lc c))
    (hLlin : ∀ c (x : ∀ i, G i) (a b : G (kY k l)),
      Lc c (Function.update x (kY k l) (a + b)) =
        Lc c (Function.update x (kY k l) a) + Lc c (Function.update x (kY k l) b))
    (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T) (β : ℝ) (ℓ : ℕ)
    (hℓ : ∀ x ∈ Γ.zeroSet, matRank (k := k) (l := l) Lc x ≤ ℓ)
    (hβ : ∀ x ∈ Γ.zeroSet, ∀ y : G (kY k l),
      (∀ c, Lc c (Function.update x (kY k l) y) = 0) →
        subARank p (kW k l) T (Function.update x (kY k l) y) ≤ β) :
    ∃ (s' : ℕ) (Γ' : MixedLinearMap p G s') (T' : (∀ i, G i) → ZMod p),
      s' ≤ (2 ^ k - 1) * s ∧ Γ'.IsHomogeneous ∧ (∀ j, Γ'.supp j ⊆ kX k l) ∧
      Γ'.zeroSet ⊆ Γ.zeroSet ∧ IsFormOn p Finset.univ T' ∧
      PartitionRankLE p (fun x => T x - T' x) (2 ^ k * ℓ) ∧
      ∀ s₀ : ℕ, k < s₀ → s₀ ≤ p → ∀ x ∈ Γ'.zeroSet,
        subARank p (insert (kY k l) (kW k l)) T' x ≤
          k * 2 ^ (k - 1) * ℓ / ((s₀ : ℝ) - k) + (1 + (2 ^ k - 1) * ((s₀ : ℝ) - 1)) * β := by
  apply @AllFour2.lem_kernel_proof
  all_goals assumption

end Kernel

/-- Lemma `lem:refine` (chenye.tex L423-L430): refinement of multilinear systems on
`X = ∏_{i ∈ J} V_i`; `Γ_a` has `≤ (2^{|J|} - 1)|Γ|` equations, `Z(Γ_a) ⊆ Z(Γ)`, and every point
of `∏_i span{a_i, b_i}` (`b ∈ Z(Γ_a)`) lies in `Z(Γ)`. -/
theorem lem_refine (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {s : ℕ}
    (Γ : MixedLinearMap p G s) (J : Finset ι) (hJ : ∀ j, Γ.supp j ⊆ J) (a : ∀ i, G i)
    (ha : a ∈ Γ.zeroSet) :
    ∃ (s' : ℕ) (Γa : MixedLinearMap p G s'), s' ≤ (2 ^ J.card - 1) * s ∧
      (∀ j, Γa.supp j ⊆ J) ∧ (Γ.IsHomogeneous → Γa.IsHomogeneous) ∧
      Γa.zeroSet ⊆ Γ.zeroSet ∧
      ∀ b ∈ Γa.zeroSet, ∀ c : ∀ i, G i,
        (∀ i ∈ J, c i ∈ Submodule.span (ZMod p) {a i, b i}) → c ∈ Γ.zeroSet := by
  apply @AllFour.lem_refine_proof
  all_goals assumption

/-- First two moves of the proof of `thm:partial`: `prop:fibers` followed by
`prop:relativeschur` (chenye.tex L739-L744, (thm:partial:eq1), (thm:partial:eq2)). -/
theorem step (a : ℕ) (ha : 3 ≤ a) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (p : ℕ) [Fact p.Prime], 2 * (a - 2) ≤ p →
        ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ T →
          ∃ (s' : ℕ) (Γ' : MixedLinearMap p G s') (S : (∀ i, G i) → ZMod p) (β s0 : ℕ),
            IsFormOn p Finset.univ S ∧ Γ'.IsHomogeneous ∧ (∀ j, Γ'.supp j ⊆ baseSet a) ∧
            (s' : ℝ) ≤ 2 ^ (a - 2) * s0 ∧ (s0 : ℝ) + β ≤ C1 * (arank p T + 1) ∧
            PartitionRankLE p (fun x => T x - S x) (2 ^ (a - 2) * β) ∧
            ∀ x ∈ Γ'.zeroSet, (fiberRank p (by omega) S x : ℝ) ≤
              ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 2) * β / p := by
  obtain ⟨C1, hC1, hF⟩ := prop_fibers a ha
  refine ⟨C1, hC1, ?_⟩
  intro p _ hp G _ _ _ T hT
  obtain ⟨s0, Γ, β, hh, hs, hβ, hsum⟩ := hF p G T hT
  obtain ⟨s', Γ', S, hS, hh', hs', -, hs'le, hpr, hrank⟩ :=
    prop_relativeschur a ha p (by omega) G T hT Γ hh hs β hβ
  refine ⟨s', Γ', S, β, s0, hS, hh', hs', ?_, hsum, hpr, ?_⟩
  · have : s' ≤ 2 ^ (a - 2) * s0 :=
      hs'le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact_mod_cast this
  · intro x hx
    refine (hrank x hx).trans ?_
    have hk : ((a - 2 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
    have hp2 : (2 * ((a - 2 : ℕ) : ℝ)) ≤ p := by exact_mod_cast hp
    have hp' : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hp'] at hp2
    have hpk : (p : ℝ) / 2 ≤ (p : ℝ) - ((a - 2 : ℕ) : ℝ) := by
      rw [hp']; linarith
    have hppos : (0 : ℝ) < p / 2 := by
      have : (3 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have e : a - 2 = (a - 3) + 1 := by omega
    have hnum : (0 : ℝ) ≤ ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β := by positivity
    calc ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β / ((p : ℝ) - ((a - 2 : ℕ) : ℝ))
        ≤ ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β / ((p : ℝ) / 2) :=
          div_le_div_of_nonneg_left hnum hppos hpk
      _ = ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 2) * β / p := by
          rw [e, pow_succ]; field_simp

/-- `d = 3` (`k = 1`) case of the construction of `T'` (chenye.tex L755-L757). -/
theorem core_three :
    ∃ C2 B : ℝ, 0 < C2 ∧ 0 < B ∧
      ∀ (p : ℕ) [Fact p.Prime], 2 * (3 - 2) ≤ p →
        ∀ (G : Fin 3 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ T →
          ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C2 * (arank p T + 1) ∧
              PartitionRankLE p (fun x => T x - T' x) r) ∧
            arank p T' ≤ B * (arank p T + 1) / (p : ℝ) := by
  obtain ⟨C1, hC1, hstep⟩ := step 3 le_rfl
  refine ⟨2 * C1, 2 * C1, by positivity, by positivity, ?_⟩
  intro p _ hp G _ _ _ T hT
  obtain ⟨s', Γ', S, β, s0, hS, hh, hs, hs', hsum, hpr, hrk⟩ := hstep p hp G T hT
  have hpos : (0 : ℝ) < p := by
    have : 0 < p := (Fact.out : p.Prime).pos
    exact_mod_cast this
  obtain ⟨T', hT', hpr2, har⟩ := prop_all_three p G S hS Γ' hh hs
    (((3 - 2 : ℕ) : ℝ) * 2 ^ (3 - 2) * β / p) hrk
  refine ⟨T', hT', ⟨2 ^ (3 - 2) * β + s', ?_, ?_⟩, ?_⟩
  · push_cast
    norm_num at hs' ⊢
    nlinarith
  · have := partitionRankLE_add hpr hpr2
    have e : (fun x => (T x - S x) + (S x - T' x)) = fun x => T x - T' x := by
      funext x; ring
    rwa [e] at this
  · refine har.trans ?_
    norm_num
    rw [div_le_div_iff_of_pos_right hpos]
    linarith

/-- The construction of `T'` for `d ≥ 4` (chenye.tex L758-L766). -/
theorem core_ge_four (a : ℕ) (ha : 4 ≤ a) :
    ∃ C2 B : ℝ, 0 < C2 ∧ 0 < B ∧
      ∀ (p : ℕ) [Fact p.Prime], (2 * (a - 2)) ^ (2 ^ (a - 3)) ≤ p →
        ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ T →
          ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C2 * (arank p T + 1) ∧
              PartitionRankLE p (fun x => T x - T' x) r) ∧
            arank p T' ≤ B * (arank p T + 1) / (p : ℝ) ^ ((1 : ℝ) / ((2 ^ (a - 3) : ℕ) : ℝ)) := by
  obtain ⟨C1, hC1, hstep⟩ := step a (by omega)
  obtain ⟨C3, hC3, hall⟩ := prop_all_ge_four a ha
  set k : ℝ := ((a - 2 : ℕ) : ℝ) with hk
  set K2 : ℝ := (2 : ℝ) ^ (a - 2) with hK2
  have hk1 : 1 ≤ k := by
    have : 1 ≤ a - 2 := by omega
    rw [hk]; exact_mod_cast this
  have hK2pos : 0 < K2 := by positivity
  refine ⟨K2 * (1 + C3) * C1, C3 * 2 * K2 * k * C1, by positivity, by positivity, ?_⟩
  intro p _ hp G _ _ _ T hT
  have hp2 : 2 * (a - 2) ≤ p := by
    refine le_trans ?_ hp
    calc 2 * (a - 2) = (2 * (a - 2)) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (a - 2)) ^ (2 ^ (a - 3)) :=
        Nat.pow_le_pow_right (by omega) (Nat.one_le_two_pow)
  obtain ⟨s', Γ', S, β, s0, hS, hh, hs, hs', hsum, hpr, hrk⟩ := hstep p hp2 G T hT
  have hppos : (0 : ℝ) < p := by
    have : 0 < p := (Fact.out : p.Prime).pos
    exact_mod_cast this
  set D : ℕ := 2 ^ (a - 3) with hD
  have hD2 : 2 ≤ D := by
    rw [hD]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  set y : ℝ := (p : ℝ) ^ ((1 : ℝ) / (D : ℝ)) with hy
  have hypos : 0 < y := Real.rpow_pos_of_pos hppos _
  have hypow : y ^ D = p := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hppos.le, one_div_mul_cancel hDpos.ne',
      Real.rpow_one]
  have hy2k : 2 * k ≤ y := by
    by_contra h
    push Not at h
    have h1 : y ^ D < (2 * k) ^ D := pow_lt_pow_left₀ h hypos.le (by omega)
    have h2 : ((2 * (a - 2) : ℕ) : ℝ) ^ D ≤ p := by exact_mod_cast hp
    have h3 : ((2 * (a - 2) : ℕ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
    rw [h3] at h2
    linarith
  set m : ℕ := ⌊y⌋₊ with hm
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le hypos.le
  have hm_lt : y < m + 1 := Nat.lt_floor_add_one y
  have hm_ge : 2 * (a - 2) ≤ m := by
    have h1 : ((2 * (a - 2) : ℕ) : ℝ) < m + 1 := by
      have : ((2 * (a - 2) : ℕ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
      rw [this]; linarith
    have h2 : 2 * (a - 2) < m + 1 := by exact_mod_cast h1
    omega
  have hm1 : (2 : ℝ) ≤ m := by
    have : 2 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by linarith
  have hm_half : y / 2 ≤ m := by linarith
  have hm_p : (m : ℝ) ≤ (p : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4)) := by
    refine hm_le.trans ?_
    rw [hy]
    refine Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le) ?_
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hD]
    push_cast
    exact pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (by omega)
  set t : ℝ := k * K2 * β / p with ht
  obtain ⟨T', hT', ⟨r2, hr2, hpr2⟩, harank⟩ :=
    hall p G S hS Γ' hh hs t (by
      intro x hx
      exact hrk x hx)
  have hharank := harank m (by omega) hm_p
  have hs'0 : (0 : ℝ) ≤ s' := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s0 := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have hDm : D - 1 + 1 = D := by omega
  -- the key estimate  s'/m + m^(D-1) t ≤ (2 K2 k (s0 + β)) / y
  have h1 : (s' : ℝ) / m ≤ 2 * s' / y := by
    calc (s' : ℝ) / m ≤ s' / (y / 2) :=
          div_le_div_of_nonneg_left hs'0 (by positivity) hm_half
      _ = 2 * s' / y := by field_simp
  have h2 : (m : ℝ) ^ (D - 1) * t ≤ k * K2 * β / y := by
    have ht0 : 0 ≤ t := by positivity
    calc (m : ℝ) ^ (D - 1) * t ≤ y ^ (D - 1) * t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmpos.le hm_le _) ht0
      _ = k * K2 * β / y := by
          rw [ht, ← hypow, ← hDm, pow_succ]
          simp only [Nat.add_sub_cancel]
          have : y ^ (D - 1) ≠ 0 := by positivity
          field_simp
  have h3 : (s' : ℝ) / m + (m : ℝ) ^ (D - 1) * t ≤ 2 * K2 * k * (C1 * (arank p T + 1)) / y := by
    have : (s' : ℝ) / m + (m : ℝ) ^ (D - 1) * t ≤ (2 * s' + k * K2 * β) / y := by
      rw [add_div]; linarith
    refine this.trans ?_
    refine div_le_div_of_nonneg_right ?_ hypos.le
    have : 2 * (s' : ℝ) + k * K2 * β ≤ 2 * K2 * k * ((s0 : ℝ) + β) := by
      nlinarith [mul_nonneg hK2pos.le (sub_nonneg.2 hk1), mul_nonneg
        (mul_nonneg hK2pos.le (sub_nonneg.2 hk1)) hs0,
        mul_nonneg (mul_nonneg hK2pos.le (sub_nonneg.2 hk1)) hb0]
    refine this.trans ?_
    have : 0 ≤ 2 * K2 * k := by positivity
    nlinarith
  refine ⟨T', hT', ⟨2 ^ (a - 2) * β + r2, ?_, ?_⟩, ?_⟩
  · push_cast
    have : (r2 : ℝ) ≤ C3 * K2 * s0 := by
      calc (r2 : ℝ) ≤ C3 * s' := hr2
        _ ≤ C3 * (K2 * s0) := mul_le_mul_of_nonneg_left hs' hC3.le
        _ = C3 * K2 * s0 := by ring
    have h4 : (K2 * (1 + C3)) * ((s0 : ℝ) + β) ≤ K2 * (1 + C3) * (C1 * (arank p T + 1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    nlinarith [mul_nonneg hK2pos.le hb0, mul_nonneg (mul_nonneg hC3.le hK2pos.le) hs0]
  · have := partitionRankLE_add hpr hpr2
    have e : (fun x => (T x - S x) + (S x - T' x)) = fun x => T x - T' x := by
      funext x; ring
    rwa [e] at this
  · have hfin : arank p T' ≤ C3 * (2 * K2 * k * (C1 * (arank p T + 1)) / y) :=
      hharank.trans (mul_le_mul_of_nonneg_left h3 hC3.le)
    refine hfin.trans (le_of_eq ?_)
    ring

/-- Unified form of `core_three`/`core_ge_four`: for `a ≥ 3`, `p ≥ (2(a-2))^D`, `D = 2^(a-3)`. -/
theorem core (a : ℕ) (ha : 3 ≤ a) :
    ∃ C2 B : ℝ, 0 < C2 ∧ 0 < B ∧
      ∀ (p : ℕ) [Fact p.Prime], (2 * (a - 2)) ^ (2 ^ (a - 3)) ≤ p →
        ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ T →
          ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C2 * (arank p T + 1) ∧
              PartitionRankLE p (fun x => T x - T' x) r) ∧
            arank p T' ≤ B * (arank p T + 1) / (p : ℝ) ^ ((1 : ℝ) / ((2 ^ (a - 3) : ℕ) : ℝ)) := by
  rcases Nat.lt_or_ge a 4 with h | h
  · obtain rfl : a = 3 := by omega
    obtain ⟨C2, B, hC2, hB, H⟩ := core_three
    refine ⟨C2, B, hC2, hB, ?_⟩
    intro p _ hp G _ _ _ T hT
    have := H p (by simpa using hp) G T hT
    simpa using this
  · exact core_ge_four a h

/-- **Theorem `thm:partial`** (chenye.tex L220-L228), proved from `prop:fibers`,
`prop:relativeschur`, `prop:all` and `lem:bias` (i), (iv); statement verbatim that of
`RestrictedKAP.PIT.ChenYe.partial_approx`. -/
theorem partial_approx_proof (a : ℕ) (ha : 3 ≤ a) :
    ∃ (C : ℝ) (Q : ℕ), 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], Q ≤ p → ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T →
          ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
            arank p T' ≤ arank p T / 2 ∧
            ∃ r : ℕ, (r : ℝ) ≤ C * arank p T ∧ PartitionRankLE p (fun x => T x - T' x) r := by
  obtain ⟨C2, B, hC2, hB, H⟩ := core a ha
  set D : ℕ := 2 ^ (a - 3) with hD
  have hD1 : 1 ≤ D := Nat.one_le_two_pow
  refine ⟨3 * C2, max (max ((2 * (a - 2)) ^ D) ((a - 1) ^ 2)) ⌈(6 * B) ^ D⌉₊,
    by positivity, ?_⟩
  intro p _ hpQ G _ _ _ T hT
  have hp1 : (2 * (a - 2)) ^ D ≤ p :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpQ
  have hp2 : (a - 1) ^ 2 ≤ p :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpQ
  have hp3 : (6 * B) ^ D ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hpQ)
  by_cases h0 : ∃ x, T x ≠ 0
  · obtain ⟨T', hT', ⟨r, hr, hpr⟩, har⟩ := H p hp1 G T hT
    have hhalf := arank_ge_half a (by omega) p hp2 G T hT h0
    set y : ℝ := (p : ℝ) ^ ((1 : ℝ) / (D : ℝ)) with hy
    have hppos : (0 : ℝ) < p := by
      have : 0 < p := (Fact.out : p.Prime).pos
      exact_mod_cast this
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
    have hypos : 0 < y := Real.rpow_pos_of_pos hppos _
    have hypow : y ^ D = p := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hppos.le, one_div_mul_cancel hDpos.ne',
        Real.rpow_one]
    have hy6 : 6 * B ≤ y := by
      by_contra h
      push Not at h
      have h1 : y ^ D < (6 * B) ^ D := pow_lt_pow_left₀ h hypos.le (by omega)
      linarith
    refine ⟨T', hT', ?_, ⟨r, ?_, hpr⟩⟩
    · refine har.trans ?_
      have h1 : B * (arank p T + 1) / y ≤ (arank p T + 1) / 6 := by
        rw [div_le_div_iff₀ hypos (by norm_num)]
        nlinarith
      linarith
    · refine hr.trans ?_
      nlinarith
  · push Not at h0
    refine ⟨T, hT, ?_, ⟨0, ?_, (partitionRankLE_zero_iff _).2 (by intro x; simp)⟩⟩
    · have : arank p T = 0 := by
        have hb : bias p T = 1 := by simp [bias, h0, ep_zero]
        have : arank p T = -Real.logb p (bias p T).re := rfl
        simp [this, hb]
      rw [this]; norm_num
    · have : arank p T = 0 := by
        have hb : bias p T = 1 := by simp [bias, h0, ep_zero]
        have : arank p T = -Real.logb p (bias p T).re := rfl
        simp [this, hb]
      simp [this]

end RestrictedKAP.PIT.ChenYe.Partial

namespace RestrictedKAP.PIT.ChenYe

open RestrictedAPInverse

/-- **Step 3** (chenye.tex L209-217, Theorem `thm:partial`, proved in Sections 3-6 from
Milićević's dense-variety theorem, the relative differential Schur complement and approximate
elimination of equations): for `d ≥ 3` there are `C, Q` such that for every prime `p ≥ Q`
and every `d`-linear form `T` there is a `d`-linear `T'` with `ar T' ≤ ar T / 2` and
`pr (T - T') ≤ C · ar T`. -/
theorem partial_approx (a : ℕ) (ha : 3 ≤ a) :
    ∃ (C : ℝ) (Q : ℕ), 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], Q ≤ p → ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T →
          ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
            arank p T' ≤ arank p T / 2 ∧
            ∃ r : ℕ, (r : ℝ) ≤ C * arank p T ∧ PartitionRankLE p (fun x => T x - T' x) r := by
  apply @Final.partial_approx_proof
  all_goals assumption

/-- **Step 4** (chenye.tex L261, small fields, "scalar extension argument of
Moshkovitz-Zhu [MZLocal, Lemmas 8.1, 8.2]"): for any bound `Q` on the field size, `pr ≤ C ar`
with `C` depending only on `a` and `Q`. (Not derivable from the base's polynomial bound
`arankprank`, which is only polynomial in `ar`; the paper uses field extensions
`F_{p^k}`, which are not available for `ZMod p`.) -/
theorem small_field (a : ℕ) (ha : 3 ≤ a) (Q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p < Q → ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T →
          ∃ r : ℕ, (r : ℝ) ≤ C * arank p T ∧ PartitionRankLE p T r :=
  Small.small_field_of a ha Q (Final.largeField_final a ha)

/-- `chen_ye`, proved from the step lemmas (statement verbatim). -/
theorem chen_ye_proof (a : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        RestrictedAPInverse.IsFormOn p Finset.univ T →
          RestrictedAPInverse.arank p T ≤ prank p T ∧
            (prank p T : ℝ) ≤ C * RestrictedAPInverse.arank p T := by
  -- from a decomposition of rank `r` get `prank ≤ r`
  have key : ∀ (p : ℕ) [Fact p.Prime] (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
      (T : (∀ i, G i) → ZMod p) (r : ℕ), PartitionRankLE p T r → prank p T ≤ r := by
    intro p _ G _ T r h
    have hex : ∃ r, PartitionRankLE p T r := ⟨r, h⟩
    classical
    unfold prank
    simp only [hex, dite_true]
    convert Nat.find_min' hex h
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · have ha2 : a = 2 := by omega
    subst ha2
    refine ⟨1, one_pos, ?_⟩
    intro p _ G _ _ _ T hT
    refine ⟨arank_le_prank 2 le_rfl p G T hT, ?_⟩
    obtain ⟨r, hr, hpr⟩ := matrix_case p G T hT
    have := key p G T r hpr
    calc (prank p T : ℝ) ≤ r := by exact_mod_cast this
      _ ≤ arank p T := hr
      _ = 1 * arank p T := (one_mul _).symm
  · obtain ⟨C1, Q, hC1, hQ⟩ := partial_approx a h3
    obtain ⟨C2, hC2, hsmall⟩ := small_field a h3 (max Q ((a - 1) ^ 2))
    refine ⟨max (2 * C1) C2, lt_max_of_lt_left (by positivity), ?_⟩
    intro p _ G _ _ _ T hT
    refine ⟨arank_le_prank a ha p G T hT, ?_⟩
    by_cases hlarge : max Q ((a - 1) ^ 2) ≤ p
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * arank p T + 1) (by norm_num : (1 : ℝ) < 2)
      have hlt : arank p T < (2 : ℝ) ^ k / 2 := by linarith
      obtain ⟨r, hr, hpr⟩ :=
        iterate a h3 C1 hC1 Q (fun p _ hp => hQ p hp) p (le_trans (le_max_right _ _) hlarge)
          (le_trans (le_max_left _ _) hlarge) G k T hT hlt
      have := key p G T r hpr
      have har : 0 ≤ arank p T := by
        have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      calc (prank p T : ℝ) ≤ r := by exact_mod_cast this
        _ ≤ 2 * C1 * arank p T := hr
        _ ≤ max (2 * C1) C2 * arank p T :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) har
    · have hlt : p < max Q ((a - 1) ^ 2) := not_le.1 hlarge
      obtain ⟨r, hr, hpr⟩ := hsmall p hlt G T hT
      have := key p G T r hpr
      have har : 0 ≤ arank p T := by
        have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      calc (prank p T : ℝ) ≤ r := by exact_mod_cast this
        _ ≤ C2 * arank p T := hr
        _ ≤ max (2 * C1) C2 * arank p T :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) har

end RestrictedKAP.PIT.ChenYe

namespace RestrictedKAP.PIT.ChenYe.Proved

open RestrictedAPInverse RestrictedKAP.PIT.ChenYe RestrictedKAP.PIT.ChenYe.Partial

theorem arank_add_le_proved : type_of% @Partial.arank_add_le := @Partial.arank_add_le
theorem arank_comp_le_proved : type_of% @Partial.arank_comp_le := @Partial.arank_comp_le
theorem prop_fibers_proved : type_of% @Partial.prop_fibers := @Partial.prop_fibers
theorem prop_relativeschur_proved : type_of% @Partial.prop_relativeschur := @Partial.prop_relativeschur
theorem prop_all_three_proved : type_of% @Partial.prop_all_three := @Partial.prop_all_three
theorem prop_all_ge_four_proved : type_of% @Partial.prop_all_ge_four := @Partial.prop_all_ge_four
theorem lem_line_proved : type_of% @Partial.lem_line := @Partial.lem_line
theorem lem_boolean_proved : type_of% @Partial.lem_boolean := @Partial.lem_boolean
theorem lem_schur_coefficient_proved : type_of% @Partial.lem_schur_coefficient := @Partial.lem_schur_coefficient
theorem lem_coefficient_rule_proved : type_of% @Partial.lem_coefficient_rule := @Partial.lem_coefficient_rule
theorem lem_kernel_interpolation_proved : type_of% @Partial.lem_kernel_interpolation := @Partial.lem_kernel_interpolation
theorem lem_analytic_quotient_proved : type_of% @Partial.lem_analytic_quotient := @Partial.lem_analytic_quotient
theorem lem_kernel_proved : type_of% @Partial.lem_kernel := @Partial.lem_kernel
theorem lem_refine_proved : type_of% @Partial.lem_refine := @Partial.lem_refine

theorem partial_approx_proved : type_of% @ChenYe.partial_approx := @ChenYe.partial_approx
theorem small_field_proved : type_of% @ChenYe.small_field := @ChenYe.small_field

end RestrictedKAP.PIT.ChenYe.Proved
