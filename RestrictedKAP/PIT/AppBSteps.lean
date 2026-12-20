module

public import RestrictedKAP.PIT.AppBDefs
public import RestrictedKAP.PIT.AppBHeight
public import RestrictedKAP.PIT.AppBBlocks
public import RestrictedKAP.PIT.AppBFive
public import RestrictedKAP.PIT.AppBSpaceHeight
public import RestrictedKAP.PIT.AppBLift2
public import RestrictedKAP.PIT.AppASteps

/-!
# Corollary B.6 from step lemmas

`appB_6_proof` (statement verbatim from `RestrictedKAP.PIT.appB_6`) is proved from the step lemmas
below, one per paragraph / claim of [PIT26, Appendix B] (pit26.txt lines 1572-1820), and the
proved results `appB_2`, `appB_4`, `appA_3_proof`, `appA_1_proof` (via `AppASteps`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppBSteps

open RestrictedKAP.PIT RestrictedKAP.PIT.AppASteps

/-! ## Height calculus (pit26.txt lines 1618-1634 and 1597-1599) -/

section Calculus

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- **Height is subadditive** (pit26.txt lines 1627-1631: `H(M + N) ≤ H(M) + H(N)`).  True by the
paper's argument: graphs of sums are fixed linear images of constant sections of the direct sum of
graphs, and `H(A ⊕ B) ≤ H(A) + H(B)` (exterior multiplication), constant linear images and
constant sections do not raise height. -/
theorem height_add_le {r c : ℕ} (M N : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (M + N) ≤ height M + height N := by
  exact Height.height_add_le_proof M N

/-- **Height of the transpose** (`H(Mᵀ) = H(M)`, pit26.txt line 1631).  The list of minors of `Mᵀ`
is the list of minors of `M` with rows and columns exchanged. -/
theorem height_transpose {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height M.transpose = height M := by
  exact Height.height_transpose_proof M

/-- **Constant scalars do not change height.**  Multiplying `M` by `c ∈ F_p^×` multiplies the
`k × k` minors by `c^k`, a unit of the polynomial ring. -/
theorem height_smul_const {r c : ℕ} (a : ZMod p) (ha : a ≠ 0) (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (algebraMap (ZMod p) (RatFn σ p) a • M) ≤ height M := by
  exact Height.height_smul_const_proof a ha M

/-- **Height of a block-multilinear polynomial matrix** (pit26.txt line 1797: "the graph height of
a polynomial matrix of total degree at most `d` is at most `d` times its rational rank").  The
list of minors of a polynomial matrix is already a primitive polynomial vector (the empty minor is
`1`), and the nonzero minors have size `≤ r(M)` and degree `≤ d ·` size. -/
theorem height_poly_le {d : ℕ} {nn : Fin d → ℕ} {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)) (hM : ∀ i j, IsBlockMultilinear (M i j)) :
    height (ratMat M) ≤ d * ratRank M := by
  exact Height.height_poly_le_proof M hM

end Calculus

/-! ## Lemma B.3 with heights: the construction of Lemma A.3, re-run tracking heights

Throughout, `P h` are odd symmetric `n × n` polynomial matrices, block-multilinear in `d` blocks
(for `d = 1` these are the linear pencils of [PIT26, Lemma B.3]), regarded over the field
`k = F_p(X)` through `rP P = ratMat ∘ P`.  The four statements below are the four steps of
`AppASteps` (`step12_fields`, `step3_lift`, `step4a_space`, `step4b_recover`) with the extra
height conclusions asserted in pit26.txt lines 1649-1672.  The height calculus used inside the
proofs is pit26.txt lines 1618-1648 (orthogonal complements permute Plücker coordinates;
intersections with constant hyperplanes, `H(A ⊕ B) ≤ H(A) + H(B)`, duality for `A ∩ B`; constant
linear images; quotient by `B` through a coordinate complement `C_B`; sections of triangular lifts;
the product estimate `H(P N), H(N P) ≤ 2 H(N) + d b`). -/

section B3Steps

/-- **Steps (1)-(2) with heights** (pit26.txt lines 1450-1480 and 1649-1655: "Thus the spaces
`U_h` have mean height `O(λ⁻¹ r₀)`").  As `step12_fields` for `k = F_p(X)`, with the additional
bound `E_h H(U_h) ≪ λ⁻¹ r`.  The triangle defects `K = tri P` are polynomial block-multilinear
matrices of mean rank `r`, hence of mean height `≤ d r` (`height_poly_le`); the sampled spaces of
Lemma A.2 are chosen by minimizing the sum of rank, dimension and height divided by their bounds
(pit26.txt lines 1651-1658), and sums of sampled spaces have height at most the sum of heights. -/
theorem step12_h (d : ℕ) :
    ∃ C₁ C₂ Ch : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < Ch ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (∀ h, U (-h) = U h) ∧
              (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
                C₁ * lam⁻¹ * meanTri (rP P) ∧
              CutEst (rP P) U (C₂ * lam * meanTri (rP P)) ∧
              (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) := by
  exact SpaceHeight.step12_h_proof d

/-- **Step (3) with heights** (pit26.txt lines 1481-1492 and 1661-1668: "the lift `J(a,b)` ... has
height `O(H(K) + H(A) + H(B) + H(C))`").  Given spaces `U_h` with the cut estimates and mean height
`≪ λ⁻¹ r`, the lift `J(a,b) ∈ U_a ⊗ U_a` of `step3_lift` has mean height `≪ λ⁻¹ r`:  the quotient
by `B` is taken through a coordinate complement `C_B`, the triangular lift is the section
`I_B → A ∩ J` with graph `{(b,a) ∈ C_B ⊕ (A ∩ J) : a - b ∈ B}`, of height `O(H(A) + H(B))`, and
`H(K) ≤ d · rank K` by `height_poly_le`. -/
theorem step3_h (d : ℕ) :
    ∀ C₂ Ch : ℝ, 0 < C₂ → 0 < Ch → ∃ C₃ C₃h : ℝ, 0 < C₃ ∧ 0 < C₃h ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∀ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
            CutEst (rP P) U (C₂ * lam * meanTri (rP P)) →
            (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) →
            ∃ J : G → G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ a b, InTensor (U a) (J a b)) ∧
              LiftEst (rP P) U J (C₃ * lam * meanTri (rP P)) ∧
              (𝔼 a : G, 𝔼 b : G, (height (J a b) : ℝ)) ≤ C₃h * lam⁻¹ * meanTri (rP P) := by
  exact Lift2.step3_h_proof d

/-- **Step (4a) with heights** (pit26.txt lines 1493-1512 and 1655-1660: "The fixed space `D`,
obtained from sums of at most `O(λ⁻²)` sampled spaces, has height `O(λ⁻³ r₀)`").  As
`step4a_space`, given in addition `E_h H(U_h) ≪ λ⁻¹ r`; the space `D` also satisfies
`H(D) ≪ λ⁻³ r` (the three quantities `dim D`, `H(D)` and the two intersection/rank estimates are
secured simultaneously by minimizing their normalized sum in the finite-sum argument of
`appA_2`). -/
theorem step4a_h (d : ℕ) :
    ∀ C₁ C₂ C₃ Ch : ℝ, 0 < C₁ → 0 < C₂ → 0 < C₃ → 0 < Ch → ∃ C₄ C₄h : ℝ, 0 < C₄ ∧ 0 < C₄h ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∀ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
            (∀ h, U (-h) = U h) →
            (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
              C₁ * lam⁻¹ * meanTri (rP P) →
            CutEst (rP P) U (C₂ * lam * meanTri (rP P)) →
            (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) →
            ∀ J : G → G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ a b, InTensor (U a) (J a b)) →
              LiftEst (rP P) U J (C₃ * lam * meanTri (rP P)) →
            ∃ D : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) ≤
                C₄ * (lam ^ 3)⁻¹ * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G,
                (Module.finrank (RatFn (BlockVars nn) p) (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                  Submodule (RatFn (BlockVars nn) p) ((Fin n → RatFn (BlockVars nn) p) ⧸ D))) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) ∧
              (spaceHeight D : ℝ) ≤ C₄h * (lam ^ 3)⁻¹ * meanTri (rP P) := by
  exact SpaceHeight.step4a_h_proof d

/-- **Step (4b) with heights** (pit26.txt lines 1513-1520 and 1668-1685: the final correction
`P_h - E P_h Eᵀ`, `E = 1 - Π`, whose summands contain `P_h Πᵀ` or `Π P_h` of height
`O(H(D) + dim D)` by the product estimate `H(P N), H(N P) ≤ 2 H(N) + d b`; the other pieces are
the triangular lifts, of mean height `O(λ⁻³ r)`).  As `step4b_recover`, given the height bounds
`E H(U_h) ≪ λ⁻¹ r`, `E H(J) ≪ λ⁻¹ r`, `H(D) ≪ λ⁻³ r`; the family `F` also satisfies
`E_h H(P_h - F_h) ≪ λ⁻³ r`. -/
theorem step4b_h (d : ℕ) :
    ∀ C₁ C₃ C₄ Ch C₃h C₄h : ℝ, 0 < C₁ → 0 < C₃ → 0 < C₄ → 0 < Ch → 0 < C₃h → 0 < C₄h →
      ∃ C₅ C₆ C₅h : ℝ, 0 < C₅ ∧ 0 < C₆ ∧ 0 < C₅h ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∀ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
            (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
              C₁ * lam⁻¹ * meanTri (rP P) →
            (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) →
            ∀ J : G → G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ a b, InTensor (U a) (J a b)) →
              LiftEst (rP P) U J (C₃ * lam * meanTri (rP P)) →
              (𝔼 a : G, 𝔼 b : G, (height (J a b) : ℝ)) ≤ C₃h * lam⁻¹ * meanTri (rP P) →
            ∀ D : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) ≤
                C₄ * (lam ^ 3)⁻¹ * meanTri (rP P) →
              (𝔼 a : G, 𝔼 b : G,
                (Module.finrank (RatFn (BlockVars nn) p) (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                  Submodule (RatFn (BlockVars nn) p) ((Fin n → RatFn (BlockVars nn) p) ⧸ D))) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) →
              (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) →
              (spaceHeight D : ℝ) ≤ C₄h * (lam ^ 3)⁻¹ * meanTri (rP P) →
            ∃ F : G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (𝔼 h : G, ((rP P h - F h).rank : ℝ)) ≤ C₅ * (lam ^ 3)⁻¹ * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) ≤ C₆ * lam * meanTri (rP P) ∧
              (𝔼 h : G, (height (rP P h - F h) : ℝ)) ≤ C₅h * (lam ^ 3)⁻¹ * meanTri (rP P) := by
  exact Lift2.step4b_h_proof d

/-- Steps (1)-(4) with heights combined (as `appA3_core`): a family `F` over `F_p(X)` with
`E rank (P - F)`, `E height (P - F)` both `≪ λ⁻³ r` and triangle sums of mean rank `≪ λ r`. -/
theorem appB3_core (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ F : G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (𝔼 h : G, ((rP P h - F h).rank : ℝ)) ≤ C * (lam ^ 3)⁻¹ * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) ≤ C' * lam * meanTri (rP P) ∧
              (𝔼 h : G, (height (rP P h - F h) : ℝ)) ≤ C * (lam ^ 3)⁻¹ * meanTri (rP P) := by
  obtain ⟨C₁, C₂, Ch, hC₁, hC₂, hCh, h12⟩ := step12_h d
  obtain ⟨C₃, C₃h, hC₃, hC₃h, h3⟩ := step3_h d C₂ Ch hC₂ hCh
  obtain ⟨C₄, C₄h, hC₄, hC₄h, h4a⟩ := step4a_h d C₁ C₂ C₃ Ch hC₁ hC₂ hC₃ hCh
  obtain ⟨C₅, C₆, C₅h, hC₅, hC₆, hC₅h, h4b⟩ :=
    step4b_h d C₁ C₃ C₄ Ch C₃h C₄h hC₁ hC₃ hC₄ hCh hC₃h hC₄h
  refine ⟨max C₅ C₅h, C₆, by positivity, hC₆, ?_⟩
  intro p _ hp nn G _ _ n P hB hs ho lam hl0 hl1
  obtain ⟨U, hU, hdim, hcut, hUh⟩ := h12 p hp nn G n P hB hs ho lam hl0 hl1
  obtain ⟨J, hJ, hlift, hJh⟩ := h3 p hp nn G n P hB hs ho lam hl0 hl1 U hcut hUh
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ :=
    h4a p hp nn G n P hB hs ho lam hl0 hl1 U hU hdim hcut hUh J hJ hlift
  obtain ⟨F, hF1, hF2, hF3⟩ :=
    h4b p hp nn G n P hB hs ho lam hl0 hl1 U hdim hUh J hJ hlift hJh D hD1 hD2 hD3 hD4
  have hr : 0 ≤ meanTri (rP P) := Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ =>
    Nat.cast_nonneg _
  have hl3 : 0 ≤ (lam ^ 3)⁻¹ := by positivity
  refine ⟨F, ?_, hF2, ?_⟩
  · refine hF1.trans ?_
    have := mul_le_mul_of_nonneg_right (le_max_left C₅ C₅h) hl3
    exact mul_le_mul_of_nonneg_right this hr
  · refine hF3.trans ?_
    have := mul_le_mul_of_nonneg_right (le_max_right C₅ C₅h) hl3
    exact mul_le_mul_of_nonneg_right this hr

end B3Steps

/-! ## Symmetrization and odd part, for an abstract weight `w` (rank, height, or their sum) -/

section Step5Gen

variable {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

/-- The symmetrized family `(F + Fᵀ)/2`. -/
def symF (F : G → Matrix (Fin n) (Fin n) k) : G → Matrix (Fin n) (Fin n) k :=
  fun h => (2 : k)⁻¹ • (F h + (F h).transpose)

theorem symF_symm (F : G → Matrix (Fin n) (Fin n) k) (h : G) : (symF F h).transpose = symF F h := by
  simp [symF, add_comm]

/-- **Step 5 for an abstract weight** (pit26.txt lines 1517-1520 and 1688-1690: "The final
symmetrization adds the transpose of a correction, and taking the odd part uses the corrections at
`h, -h`.  Finally `δQ` is the sum of `δP` and three signed corrections"): the proof of
`step5_oddsym` for any weight `w` that is subadditive, invariant under negation, transposition
and halving.  Applied to `w = rank`, `w = height`. -/
theorem step5_gen (w : Matrix (Fin n) (Fin n) k → ℝ)
    (hadd : ∀ X Y, w (X + Y) ≤ w X + w Y) (hneg : ∀ X, w (-X) ≤ w X)
    (hT : ∀ X, w X.transpose ≤ w X) (hs : ∀ X, w ((2 : k)⁻¹ • X) ≤ w X)
    (h2 : (2 : k) ≠ 0) (P F : G → Matrix (Fin n) (Fin n) k)
    (hP : ∀ h, (P h).transpose = P h) (hPo : ∀ h, P (-h) = - P h) :
    (𝔼 h : G, w (P h - oddp (symF F) h)) ≤ 4 * 𝔼 h : G, w (P h - F h) ∧
    (𝔼 a : G, 𝔼 b : G, w (addDefect (oddp (symF F)) a b)) ≤
      4 * 𝔼 a : G, 𝔼 b : G, w (tri F a b) := by
  have hsub : ∀ X Y, w (X - Y) ≤ w X + w Y := fun X Y => by
    rw [sub_eq_add_neg]; linarith [hadd X (-Y), hneg Y]
  have hFsT : ∀ h, (symF F h).transpose = symF F h := symF_symm F
  refine ⟨?_, ?_⟩
  · have hpt : ∀ h, w (P h - oddp (symF F) h) ≤
        w (P h - symF F h) + w (P (-h) - symF F (-h)) := by
      intro h
      have e : P h - oddp (symF F) h = (2 : k)⁻¹ • ((P h - symF F h) - (P (-h) - symF F (-h))) := by
        simp only [oddp, hPo h]
        match_scalars <;> field_simp <;> ring
      rw [e]
      exact (hs _).trans (hsub _ _)
    have hs' : ∀ h, w (P h - symF F h) ≤ 2 * w (P h - F h) := by
      intro h
      have e : P h - symF F h = (2 : k)⁻¹ • ((P h - F h) + (P h - F h).transpose) := by
        simp only [symF, Matrix.transpose_sub, hP h]
        match_scalars <;> field_simp <;> ring
      rw [e]
      have := hadd (P h - F h) (P h - F h).transpose
      have := hT (P h - F h)
      have := hs ((P h - F h) + (P h - F h).transpose)
      linarith
    calc (𝔼 h : G, w (P h - oddp (symF F) h))
        ≤ 𝔼 h : G, (w (P h - symF F h) + w (P (-h) - symF F (-h))) := expect_le' hpt
      _ = (𝔼 h : G, w (P h - symF F h)) + 𝔼 h : G, w (P (-h) - symF F (-h)) :=
          expect_add' _ _
      _ = 2 * 𝔼 h : G, w (P h - symF F h) := by
          rw [expect_neg' (fun h => w (P h - symF F h))]; ring
      _ ≤ 2 * (2 * 𝔼 h : G, w (P h - F h)) := by
          have : (𝔼 h : G, w (P h - symF F h)) ≤ 𝔼 h : G, (2 * w (P h - F h)) :=
            expect_le' hs'
          rw [← Finset.mul_expect] at this
          linarith
      _ = 4 * 𝔼 h : G, w (P h - F h) := by ring
  · have hpt : ∀ a b, w (addDefect (oddp (symF F)) a b) ≤
        w (tri (symF F) a b) + w (tri (symF F) (-a) (-b)) := by
      intro a b
      rw [oddp_defect_tri]
      exact (hs _).trans (hsub _ _)
    have hs' : ∀ a b, w (tri (symF F) a b) ≤ 2 * w (tri F a b) := by
      intro a b
      have e : tri (symF F) a b = (2 : k)⁻¹ • (tri F a b + (tri F a b).transpose) := by
        simp only [symF, tri, Matrix.transpose_add]
        module
      rw [e]
      have := hadd (tri F a b) (tri F a b).transpose
      have := hT (tri F a b)
      have := hs ((tri F a b) + (tri F a b).transpose)
      linarith
    have hneg' : (𝔼 a : G, 𝔼 b : G, w (tri (symF F) (-a) (-b))) =
        𝔼 a : G, 𝔼 b : G, w (tri (symF F) a b) :=
      expect2_neg (fun a b => w (tri (symF F) a b))
    calc (𝔼 a : G, 𝔼 b : G, w (addDefect (oddp (symF F)) a b))
        ≤ 𝔼 a : G, 𝔼 b : G, (w (tri (symF F) a b) + w (tri (symF F) (-a) (-b))) :=
          Finset.expect_le_expect (fun a _ => expect_le' (hpt a))
      _ = (𝔼 a : G, 𝔼 b : G, w (tri (symF F) a b)) +
            𝔼 a : G, 𝔼 b : G, w (tri (symF F) (-a) (-b)) := by
          rw [← expect_add']
          exact Finset.expect_congr rfl (fun a _ => expect_add' _ _)
      _ = 2 * 𝔼 a : G, 𝔼 b : G, w (tri (symF F) a b) := by rw [hneg']; ring
      _ ≤ 2 * (2 * 𝔼 a : G, 𝔼 b : G, w (tri F a b)) := by
          have : (𝔼 a : G, 𝔼 b : G, w (tri (symF F) a b)) ≤
              𝔼 a : G, 𝔼 b : G, (2 * w (tri F a b)) :=
            Finset.expect_le_expect (fun a _ => expect_le' (hs' a))
          simp_rw [← Finset.mul_expect] at this
          linarith
      _ = 4 * 𝔼 a : G, 𝔼 b : G, w (tri F a b) := by ring

end Step5Gen


/-! ## Lemma B.3 (rational contraction with heights) from the core -/

section B3Final

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {nn : Fin d → ℕ}

theorem two_ne_zero_zmod (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 :=
  two_ne_zero_of_algebra p hp (ZMod p)

theorem inv_two_eq {σ : Type} :
    (2 : RatFn σ p)⁻¹ = algebraMap (ZMod p) (RatFn σ p) (2 : ZMod p)⁻¹ := by
  rw [map_inv₀, map_ofNat]

theorem height_neg_le {σ : Type} {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (-M) ≤ height M := by
  have : -M = algebraMap (ZMod p) (RatFn σ p) (-1) • M := by simp
  rw [this]
  exact height_smul_const (-1) (by simp) M

theorem height_half_le {σ : Type} (hp : 5 ≤ p) {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height ((2 : RatFn σ p)⁻¹ • M) ≤ height M := by
  rw [inv_two_eq]
  exact height_smul_const _ (inv_ne_zero (two_ne_zero_zmod hp)) M

theorem expect_sub_left {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (a : G) :
    (𝔼 b : G, f (-a - b)) = 𝔼 c : G, f c :=
  Fintype.expect_equiv (Equiv.subLeft (-a)) _ _ (fun _ => rfl)

theorem expect_tri_const {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, f (-a - b)) = 𝔼 c : G, f c := by
  have : ∀ a : G, (𝔼 b : G, f (-a - b)) = 𝔼 c : G, f c := fun a =>
    Fintype.expect_equiv (Equiv.subLeft (-a)) _ _ (fun _ => rfl)
  simp_rw [this]
  simp

/-- **Lemma B.3** (contraction with heights; pit26.txt lines 1611-1690), for polynomial matrices
block-multilinear in `d` blocks (pit26.txt lines 1793-1799, Corollary B.6): the statement of
`appB_3` with `d` blocks in place of one block of linear pencils.  Proved from `appB3_core` by the
symmetrization / odd-part step (`step5_gen`) for the weights rank and rank + height, and the
height calculus. -/
theorem appB_3_d (d : ℕ) :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G]
          (n : ℕ) (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ Q : G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ h, (Q h).transpose = Q h) ∧ (∀ h, Q (-h) = - Q h) ∧
              (𝔼 a : G, 𝔼 b : G, (((addDefect Q a b).rank : ℕ) : ℝ)) ≤
                C₀ * lam * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) ∧
              ((𝔼 h : G, (((ratMat (P h) - Q h).rank : ℕ) : ℝ)) +
                  (𝔼 h : G, ((height (ratMat (P h) - Q h) : ℕ) : ℝ)) +
                  (𝔼 a : G, 𝔼 b : G, ((height (addDefect Q a b) : ℕ) : ℝ))) ≤
                C * (lam ^ 3)⁻¹ * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) := by
  obtain ⟨C, C', hC, hC', hcore⟩ := appB3_core d
  refine ⟨20 * C + 4 * C' + 4 * d + 1, 4 * C', by positivity, by positivity, ?_⟩
  intro p _ hp nn G _ _ n P hB hs ho lam hl0 hl1
  obtain ⟨F, h1, h2, h3⟩ := hcore p hp nn G n P hB hs ho lam hl0 hl1
  set r0 : ℝ := meanTri (rP P) with hr0def
  have hr0 : 0 ≤ r0 := Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ =>
    Nat.cast_nonneg _
  have hodd' : ∀ a b : G, P (-a - b) = - P (a + b) := fun a b => by
    rw [show -a - b = -(a + b) by abel, ho]
  have htri : ∀ a b : G, tri (rP P) a b = ratMat (addDefect P a b) := by
    intro a b
    simp only [tri, rP, addDefect, hodd', ratMat_sub, ratMat_add, ratMat_neg]
    abel
  have hr0eq : (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ)) = r0 := by
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
    simp only [ratRank, ← htri]
  rw [hr0eq]
  have h2' : (2 : RatFn (BlockVars nn) p) ≠ 0 := two_ne_zero_of_algebra p hp _
  -- weights
  let wr : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p) → ℝ := fun X => (X.rank : ℝ)
  let wh : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p) → ℝ := fun X => (height X : ℝ)
  have wr_add : ∀ X Y, wr (X + Y) ≤ wr X + wr Y := fun X Y => rk_add_le X Y
  have wr_neg : ∀ X, wr (-X) ≤ wr X := fun X => (rk_neg X).le
  have wr_T : ∀ X, wr X.transpose ≤ wr X := fun X => (rk_transpose X).le
  have wr_s : ∀ X, wr ((2 : RatFn (BlockVars nn) p)⁻¹ • X) ≤ wr X := fun X => by
    show (((2 : RatFn (BlockVars nn) p)⁻¹ • X).rank : ℝ) ≤ X.rank
    rw [rank_smul_of_ne (inv_ne_zero h2')]
  have wh_add : ∀ X Y, wh (X + Y) ≤ wh X + wh Y := fun X Y => by
    show (height (X + Y) : ℝ) ≤ height X + height Y
    exact_mod_cast height_add_le X Y
  have wh_neg : ∀ X, wh (-X) ≤ wh X := fun X => by
    show (height (-X) : ℝ) ≤ height X
    exact_mod_cast height_neg_le X
  have wh_T : ∀ X, wh X.transpose ≤ wh X := fun X => by
    show (height X.transpose : ℝ) ≤ height X
    rw [height_transpose]
  have wh_s : ∀ X, wh ((2 : RatFn (BlockVars nn) p)⁻¹ • X) ≤ wh X := fun X => by
    show (height ((2 : RatFn (BlockVars nn) p)⁻¹ • X) : ℝ) ≤ height X
    exact_mod_cast height_half_le hp X
  have hP' : ∀ h, (rP P h).transpose = rP P h := fun h => by
    simp only [rP, ← ratMat_transpose, hs h]
  have hPo' : ∀ h, rP P (-h) = - rP P h := fun h => by
    simp only [rP, ho h, ratMat_neg]
  obtain ⟨hr1, hr2⟩ := step5_gen wr wr_add wr_neg wr_T wr_s h2' (rP P) F hP' hPo'
  obtain ⟨hw1, hw2⟩ := step5_gen (fun X => wr X + wh X)
    (fun X Y => by linarith [wr_add X Y, wh_add X Y]) (fun X => by linarith [wr_neg X, wh_neg X])
    (fun X => by linarith [wr_T X, wh_T X]) (fun X => by linarith [wr_s X, wh_s X]) h2' (rP P) F
    hP' hPo'
  refine ⟨oddp (symF F), oddp_symm _ (symF_symm F), oddp_neg _, ?_, ?_⟩
  · calc (𝔼 a : G, 𝔼 b : G, (((addDefect (oddp (symF F)) a b).rank : ℕ) : ℝ))
        ≤ 4 * 𝔼 a : G, 𝔼 b : G, wr (tri F a b) := hr2
      _ ≤ 4 * (C' * lam * r0) := by linarith
      _ = 4 * C' * lam * r0 := by ring
  · set L : ℝ := (lam ^ 3)⁻¹ with hL
    have hL1 : 1 ≤ L := by
      rw [hL, one_le_inv₀ (by positivity)]
      exact pow_le_one₀ hl0.le hl1.le
    have hlamL : lam ≤ L := by linarith
    -- the difference family
    set D : G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p) := fun h => rP P h - F h with hD
    have hDr : (𝔼 h : G, wr (D h)) ≤ C * L * r0 := h1
    have hDh : (𝔼 h : G, wh (D h)) ≤ C * L * r0 := h3
    -- heights of the triangle sums of `F`
    have hwhsub : ∀ X Y, wh (X - Y) ≤ wh X + wh Y := fun X Y => by
      rw [sub_eq_add_neg]; linarith [wh_add X (-Y), wh_neg Y]
    have hpt : ∀ a b : G, wh (tri F a b) ≤
        wh (ratMat (addDefect P a b)) + wh (D a) + wh (D b) + wh (D (-a - b)) := by
      intro a b
      have e : tri F a b = tri (rP P) a b - ((D a + D b) + D (-a - b)) := by
        simp only [tri, hD]; abel
      rw [e, htri]
      have := hwhsub (ratMat (addDefect P a b)) ((D a + D b) + D (-a - b))
      have h4 := wh_add (D a + D b) (D (-a - b))
      have h5 := wh_add (D a) (D b)
      linarith
    have hpoly : ∀ a b : G, wh (ratMat (addDefect P a b)) ≤ d * (ratRank (addDefect P a b) : ℝ) := by
      intro a b
      have hbm : IsBM (addDefect P a b) := (hB a).add (hB b) |>.sub (hB (a + b))
      have := height_poly_le (addDefect P a b) hbm
      show (height (ratMat (addDefect P a b)) : ℝ) ≤ d * (ratRank (addDefect P a b) : ℝ)
      exact_mod_cast this
    have hE1 : (𝔼 a : G, 𝔼 b : G, wh (ratMat (addDefect P a b))) ≤ d * r0 := by
      calc _ ≤ 𝔼 a : G, 𝔼 b : G, (d * (ratRank (addDefect P a b) : ℝ)) :=
            Finset.expect_le_expect fun a _ => expect_le' (hpoly a)
        _ = d * r0 := by
            simp_rw [← Finset.mul_expect]
            rw [← hr0eq]
    have hE2 : (𝔼 a : G, 𝔼 b : G, wh (tri F a b)) ≤ d * r0 + 3 * (C * L * r0) := by
      calc (𝔼 a : G, 𝔼 b : G, wh (tri F a b))
          ≤ 𝔼 a : G, 𝔼 b : G, (wh (ratMat (addDefect P a b)) + wh (D a) + wh (D b) +
              wh (D (-a - b))) := Finset.expect_le_expect fun a _ => expect_le' (hpt a)
        _ = (𝔼 a : G, 𝔼 b : G, wh (ratMat (addDefect P a b))) + (𝔼 a : G, wh (D a)) +
              (𝔼 b : G, wh (D b)) + 𝔼 c : G, wh (D c) := by
            have inner : ∀ a : G, (𝔼 b : G, (wh (ratMat (addDefect P a b)) + wh (D a) + wh (D b) +
                wh (D (-a - b)))) = (𝔼 b : G, wh (ratMat (addDefect P a b))) + wh (D a) +
                (𝔼 b : G, wh (D b)) + 𝔼 c : G, wh (D c) := by
              intro a
              have e := expect_sub_left (fun c => wh (D c)) a
              simp only [Finset.expect_add_distrib, Fintype.expect_const]
              rw [e]
            simp_rw [inner]
            simp only [Finset.expect_add_distrib, Fintype.expect_const]
        _ ≤ d * r0 + 3 * (C * L * r0) := by linarith
    -- assemble
    have hA : (𝔼 h : G, (wr (rP P h - oddp (symF F) h) + wh (rP P h - oddp (symF F) h))) ≤
        4 * (2 * (C * L * r0)) := by
      calc _ ≤ 4 * 𝔼 h : G, (wr (rP P h - F h) + wh (rP P h - F h)) := hw1
        _ = 4 * ((𝔼 h : G, wr (D h)) + 𝔼 h : G, wh (D h)) := by
            rw [expect_add']
        _ ≤ 4 * (2 * (C * L * r0)) := by linarith
    have hB' : (𝔼 a : G, 𝔼 b : G, wh (addDefect (oddp (symF F)) a b)) ≤
        4 * (C' * lam * r0 + (d * r0 + 3 * (C * L * r0))) := by
      have hrk : (𝔼 a : G, 𝔼 b : G, wr (addDefect (oddp (symF F)) a b)) ≥ 0 :=
        Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ => Nat.cast_nonneg _
      calc (𝔼 a : G, 𝔼 b : G, wh (addDefect (oddp (symF F)) a b))
          ≤ 𝔼 a : G, 𝔼 b : G, (wr (addDefect (oddp (symF F)) a b) +
              wh (addDefect (oddp (symF F)) a b)) :=
            Finset.expect_le_expect fun a _ => Finset.expect_le_expect fun b _ => by
              have : (0 : ℝ) ≤ wr (addDefect (oddp (symF F)) a b) := Nat.cast_nonneg _
              linarith
        _ ≤ 4 * 𝔼 a : G, 𝔼 b : G, (wr (tri F a b) + wh (tri F a b)) := hw2
        _ = 4 * ((𝔼 a : G, 𝔼 b : G, wr (tri F a b)) + 𝔼 a : G, 𝔼 b : G, wh (tri F a b)) := by
            congr 1
            rw [← expect_add']
            exact Finset.expect_congr rfl fun a _ => (expect_add' _ _)
        _ ≤ _ := by linarith
    have hsplit : (𝔼 h : G, (wr (rP P h - oddp (symF F) h) + wh (rP P h - oddp (symF F) h))) =
        (𝔼 h : G, (((ratMat (P h) - oddp (symF F) h).rank : ℕ) : ℝ)) +
          𝔼 h : G, ((height (ratMat (P h) - oddp (symF F) h) : ℕ) : ℝ) := expect_add' _ _
    have hLr : 0 ≤ L * r0 := by positivity
    have : (𝔼 h : G, (((ratMat (P h) - oddp (symF F) h).rank : ℕ) : ℝ)) +
        (𝔼 h : G, ((height (ratMat (P h) - oddp (symF F) h) : ℕ) : ℝ)) +
        (𝔼 a : G, 𝔼 b : G, ((height (addDefect (oddp (symF F)) a b) : ℕ) : ℝ)) ≤
        8 * (C * L * r0) + 4 * (C' * lam * r0 + (d * r0 + 3 * (C * L * r0))) := by
      rw [← hsplit]; linarith
    refine this.trans ?_
    have h5 : C' * lam * r0 ≤ C' * (L * r0) := by
      have := mul_le_mul_of_nonneg_right hlamL hr0
      nlinarith
    have h6 : (d : ℝ) * r0 ≤ d * (L * r0) := by
      have : r0 ≤ L * r0 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hC.le hLr]

end B3Final


/-! ## Choice of the parameters `m` and `λ` (pit26.txt lines 1783-1789) -/

section Params

theorem exists_params (d : ℕ) (C C₀ : ℝ) (hC : 0 < C) (hC₀ : 0 < C₀) :
    ∃ j : ℕ, 1 ≤ j ∧
      (2 : ℝ) ^ d * (4 * j : ℝ) * (C₀ * (1 / 5 : ℝ) ^ j) ≤ 1 / 16 ∧
      ∀ q : ℝ, 5 ≤ q →
        (2 : ℝ) ^ d * (4 * j : ℝ) * (2 * C * (((1 / 5 : ℝ) ^ j) ^ 3)⁻¹ / (q ^ (4 * j) - 1)) ≤ 1 / 16 := by
  set ε : ℝ := 1 / (256 * 2 ^ d * (C + C₀ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have ht := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨j0, hj0⟩ := (ht.eventually (gt_mem_nhds hε0)).exists_forall_of_atTop
  set j := j0 + 1 with hj
  have hj1 : 1 ≤ j := by omega
  have hjε : (j : ℝ) * (1 / 5 : ℝ) ^ j < ε := hj0 j (by omega)
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hkey : (2 : ℝ) ^ d * (256 * (C + C₀ + 1)) * ε = 1 := by
    rw [hε]; field_simp
  refine ⟨j, hj1, ?_, ?_⟩
  · have : (j : ℝ) * (1 / 5 : ℝ) ^ j * (2 ^ d * (4 * C₀)) ≤ ε * (2 ^ d * (4 * C₀)) :=
      mul_le_mul_of_nonneg_right hjε.le (by positivity)
    nlinarith [mul_pos h2d hC₀, mul_pos h2d hC, hkey]
  · intro q hq
    have h5 : (5 : ℝ) ^ (4 * j) ≤ q ^ (4 * j) := pow_le_pow_left₀ (by norm_num) hq _
    have h625 : (2 : ℝ) ≤ 5 ^ (4 * j) := by
      calc (2 : ℝ) ≤ 5 := by norm_num
        _ = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ (4 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq1 : (5 : ℝ) ^ (4 * j) / 2 ≤ q ^ (4 * j) - 1 := by linarith
    have hpos : (0 : ℝ) < (5 : ℝ) ^ (4 * j) / 2 := by positivity
    have hL : (((1 / 5 : ℝ) ^ j) ^ 3)⁻¹ = 5 ^ (3 * j) := by
      rw [← pow_mul, one_div, inv_pow, inv_inv]; ring_nf
    have hdiv : 2 * C * (((1 / 5 : ℝ) ^ j) ^ 3)⁻¹ / (q ^ (4 * j) - 1) ≤
        4 * C * (1 / 5 : ℝ) ^ j := by
      rw [hL, div_le_iff₀ (lt_of_lt_of_le hpos hq1)]
      have e : (4 * C * (1 / 5 : ℝ) ^ j) * ((5 : ℝ) ^ (4 * j) / 2) = 2 * C * 5 ^ (3 * j) := by
        have : (5 : ℝ) ^ (4 * j) = 5 ^ j * 5 ^ (3 * j) := by rw [← pow_add]; ring_nf
        rw [this, one_div, inv_pow]
        have h5j : (5 : ℝ) ^ j ≠ 0 := by positivity
        field_simp
        norm_num
      calc 2 * C * (5 : ℝ) ^ (3 * j) = (4 * C * (1 / 5 : ℝ) ^ j) * ((5 : ℝ) ^ (4 * j) / 2) := e.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hq1 (by positivity)
    have : (2 : ℝ) ^ d * (4 * j : ℝ) * (2 * C * (((1 / 5 : ℝ) ^ j) ^ 3)⁻¹ / (q ^ (4 * j) - 1)) ≤
        2 ^ d * (4 * j : ℝ) * (4 * C * (1 / 5 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    have h2 : (j : ℝ) * (1 / 5 : ℝ) ^ j * (2 ^ d * (16 * C)) ≤ ε * (2 ^ d * (16 * C)) :=
      mul_le_mul_of_nonneg_right hjε.le (by positivity)
    nlinarith [mul_pos h2d hC₀, mul_pos h2d hC, hkey]

end Params


/-! ## Lemma B.5 with `d` blocks -/

section B5

/-- **Lemma B.5, `d`-block version** (pit26.txt lines 1713-1769 and 1800-1810).  Fix `q = p^m` and
a finite collection `ℳ` of `n × n` rational matrices over `F_p(X)`, `X` the variables of `d`
blocks.  On their `F_p`-span there is a random linear operation `Φ_ω` (`ω` in a finite probability
space) with values in block-multilinear polynomial matrices over `F_p`, which fixes block-multilinear
polynomial matrices, commutes with transposition when both `M` and `Mᵀ` occur, and satisfies for
every `M ∈ ℳ`: `E_ω r(Φ_ω M) ≤ 2^d m (r(M) + 2 H(M) / (q - 1))`.

Proof (paper): differentiate once in each block `X_i` along a new formal direction `Y_i`; each
directional derivative at most doubles rational rank and graph height (difference quotient over
`F_p(u)`, specialisation `u = 0`), so `r(S) ≤ 2^d r(M)`, `H(S) ≤ 2^d H(M)` and `S` is multilinear
in the `Y_i`; apply the random polynomial arc construction `A(t) = ∑_{j<N} a_j t^j` to all `X_i`
together (the order bound `(**)` `E min{N, ord_t g(A(t))} ≤ deg g / (q-1)`, union bound,
Lemma B.4 over `K = F_q(Y)`), then the `F_p`-linear projection `L : F_q → F_p`, which costs a
factor `m` in rank.  The operation fixes every input multilinear matrix since its mixed derivative
is the original matrix evaluated at `(Y₁,…,Y_d)`.  (The paper writes `2d m`; the doubling per block
gives `2^d m`, which we state.) -/
theorem appB5_d (d : ℕ) (p : ℕ) [Fact p.Prime] (nn : Fin d → ℕ) (n m : ℕ) (hm : 1 ≤ m)
    (ℳ : Finset (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ)
      (Φ : Ω → Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
      (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      (∀ ω M, IsBM (Φ ω M)) ∧
      (∀ ω (P : Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)), IsBM P →
        ∀ hmem : ratMat P ∈ Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))),
          Φ ω ⟨ratMat P, hmem⟩ = P) ∧
      (∀ ω (M M' : Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)))),
        (M' : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) =
          (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)).transpose →
          Φ ω M' = (Φ ω M).transpose) ∧
      (∀ (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) (hM : M ∈ ℳ),
        (∑ ω, w ω * ((ratRank (Φ ω ⟨M, Submodule.subset_span hM⟩) : ℕ) : ℝ)) ≤
          2 ^ d * m * ((M.rank : ℝ) + 2 * (height M : ℝ) / ((p : ℝ) ^ m - 1))) := by
  exact Five.appB5_d_proof d p nn n m hm ℳ

end B5


/-! ## One contraction step (pit26.txt lines 1777-1790) -/

section OneStep

theorem exists_le_wsum {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (f : Ω → ℝ) : ∃ ω, f ω ≤ ∑ ω, w ω * f ω := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  set S := ∑ ω, w ω * f ω with hS
  obtain ⟨ω0, -, hω0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
    (by rw [hw1]; exact one_ne_zero)
  have hω0' : 0 < w ω0 := lt_of_le_of_ne (hw0 _) (Ne.symm hω0)
  have : ∑ ω, w ω * S < ∑ ω, w ω * f ω := by
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω0, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hcon ω).le (hw0 ω)
    · exact mul_lt_mul_of_pos_left (hcon ω0) hω0'
  rw [← Finset.sum_mul, hw1, one_mul] at this
  exact lt_irrefl _ this

/-- Interchange of a weighted sum over `Ω` with a double average. -/
theorem wsum_expect2 {Ω G : Type} [Fintype Ω] [Fintype G] [Nonempty G] (w : Ω → ℝ)
    (f : Ω → G → G → ℝ) :
    ∑ ω, w ω * (𝔼 a : G, 𝔼 b : G, f ω a b) = 𝔼 a : G, 𝔼 b : G, ∑ ω, w ω * f ω a b := by
  simp only [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [← Finset.expect_sum_comm]



theorem wsum_expect1 {Ω G : Type} [Fintype Ω] [Fintype G] [Nonempty G] (w : Ω → ℝ)
    (f : Ω → G → ℝ) :
    ∑ ω, w ω * (𝔼 a : G, f ω a) = 𝔼 a : G, ∑ ω, w ω * f ω a := by
  simp only [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]

/-- **One contraction step** (pit26.txt lines 1777-1790: "Apply Lemma B.3 with parameter `λ`, then
Lemma B.5 to the finite list of `P_h`, `Q_h`, their differences and the additive defects of `Q`
...  choose `m = O(1 + log(1/λ))` with `2F(λ)/(p^m - 1) ≤ λ`, uniformly for `p ≥ 5`.  Taking `λ`
sufficiently small now makes the displayed coefficient less than `1/8`.  One common choice of `Φ`
then gives defect at most `r₀/2` and distance `O(r₀)`, by averaging the two bounds.  It preserves
oddness, symmetry and linearity in the side variables").  An odd symmetric block-multilinear
family `P` is moved by mean rank `≤ K r₀` to an odd symmetric block-multilinear family with mean
defect rank `≤ r₀ / 2`, `r₀ = E_{a,b} r(δP)`. -/
theorem oneStep (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∃ Pst : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p),
            (∀ h, IsBM (Pst h)) ∧ (∀ h, (Pst h).transpose = Pst h) ∧ (∀ h, Pst (-h) = - Pst h) ∧
            (𝔼 h : G, ((ratRank (P h - Pst h) : ℕ) : ℝ)) ≤
              K * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) ∧
            (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect Pst a b) : ℕ) : ℝ)) ≤
              (1 / 2) * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) := by
  classical
  obtain ⟨C, C₀, hC, hC₀, hB3⟩ := appB_3_d d
  obtain ⟨j, hj1, hI, hII⟩ := exists_params d C C₀ hC hC₀
  set lam : ℝ := (1 / 5 : ℝ) ^ j with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  set L : ℝ := (lam ^ 3)⁻¹ with hL
  have hL0 : 0 < L := by positivity
  set m : ℕ := 4 * j with hm
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  set K2 : ℝ := 2 ^ d * (m : ℝ) * (C * L) with hK2
  have hK2pos : 0 < K2 := by positivity
  refine ⟨2 * K2, by positivity, ?_⟩
  intro p _ hp nn G _ _ n P hB hs ho
  haveI : Nonempty G := ⟨0⟩
  set r0 : ℝ := 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) with hr0
  have hr0nn : 0 ≤ r0 := Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ =>
    Nat.cast_nonneg _
  obtain ⟨Q, hQs, hQo, hQ1, hQ2⟩ := hB3 p hp nn G n P hB hs ho lam hl0 hl1
  rw [← hr0] at hQ1 hQ2
  -- the finite collection
  let ℳ : Finset (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) :=
    (((Finset.univ.image fun h => ratMat (P h)) ∪ (Finset.univ.image Q)) ∪
      (Finset.univ.image fun h => ratMat (P h) - Q h)) ∪
      (Finset.univ.image fun x : G × G => addDefect Q x.1 x.2)
  have hmP : ∀ h, ratMat (P h) ∈ ℳ := fun h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ h))))
  have hmQ : ∀ h, Q h ∈ ℳ := fun h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ h))))
  have hmD : ∀ h, ratMat (P h) - Q h ∈ ℳ := fun h =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun h => ratMat (P h) - Q h) (Finset.mem_univ h)))
  have hmδ : ∀ a b, addDefect Q a b ∈ ℳ := fun a b =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x : G × G => addDefect Q x.1 x.2)
      (Finset.mem_univ (a, b)))
  obtain ⟨Ω, hΩ, w, Φ, hw0, hw1, hbm, hfix, hT, hbound⟩ := appB5_d d p nn n m (by omega) ℳ
  let Pst : Ω → G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p) := fun ω h =>
    Φ ω ⟨Q h, Submodule.subset_span (hmQ h)⟩
  have hPbm : ∀ ω h, IsBM (Pst ω h) := fun ω h => hbm ω _
  have hPs : ∀ ω h, (Pst ω h).transpose = Pst ω h := fun ω h =>
    (hT ω ⟨Q h, Submodule.subset_span (hmQ h)⟩ ⟨Q h, Submodule.subset_span (hmQ h)⟩
      (hQs h).symm).symm
  have hPo : ∀ ω h, Pst ω (-h) = - Pst ω h := fun ω h => by
    have : (⟨Q (-h), Submodule.subset_span (hmQ (-h))⟩ :
        Submodule.span (ZMod p) (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)))) =
        - ⟨Q h, Submodule.subset_span (hmQ h)⟩ := Subtype.ext (hQo h)
    show Φ ω ⟨Q (-h), _⟩ = - Φ ω ⟨Q h, _⟩
    rw [this, map_neg]
  have hδ : ∀ ω a b, addDefect (Pst ω) a b =
      Φ ω ⟨addDefect Q a b, Submodule.subset_span (hmδ a b)⟩ := fun ω a b => by
    have : (⟨addDefect Q a b, Submodule.subset_span (hmδ a b)⟩ :
        Submodule.span (ZMod p) (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)))) =
        ⟨Q a, Submodule.subset_span (hmQ a)⟩ + ⟨Q b, Submodule.subset_span (hmQ b)⟩ -
          ⟨Q (a + b), Submodule.subset_span (hmQ (a + b))⟩ := Subtype.ext rfl
    rw [this, map_sub, map_add]
    rfl
  have hdist : ∀ ω h, P h - Pst ω h =
      Φ ω ⟨ratMat (P h) - Q h, Submodule.subset_span (hmD h)⟩ := fun ω h => by
    have : (⟨ratMat (P h) - Q h, Submodule.subset_span (hmD h)⟩ :
        Submodule.span (ZMod p) (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)))) =
        ⟨ratMat (P h), Submodule.subset_span (hmP h)⟩ -
          ⟨Q h, Submodule.subset_span (hmQ h)⟩ := Subtype.ext rfl
    rw [this, map_sub, hfix ω (P h) (hB h) (Submodule.subset_span (hmP h))]
  -- the expected defect over `ω`
  set Y : Ω → ℝ := fun ω => 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect (Pst ω) a b) : ℕ) : ℝ) with hY
  set Z : Ω → ℝ := fun ω => 𝔼 h : G, ((ratRank (P h - Pst ω h) : ℕ) : ℝ) with hZ
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => Finset.expect_nonneg fun a _ =>
    Finset.expect_nonneg fun b _ => Nat.cast_nonneg _
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Finset.expect_nonneg fun a _ => Nat.cast_nonneg _
  have hpm : (5 : ℝ) ≤ (p : ℝ) ^ m := by
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
    calc (5 : ℝ) ≤ p := hp5
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
  have hpm1 : (0 : ℝ) < (p : ℝ) ^ m - 1 := by linarith
  have hmR : (m : ℝ) = 4 * j := by simp [hm]
  have hI' : 2 ^ d * (m : ℝ) * (C₀ * lam) ≤ 1 / 16 := by rw [hmR]; exact hI
  have hII' := hII (p : ℝ) (by exact_mod_cast hp)
  rw [← hmR] at hII'
  have hYbd : ∑ ω, w ω * Y ω ≤ r0 / 8 := by
    set c : ℝ := 2 ^ d * (m : ℝ) * 2 / ((p : ℝ) ^ m - 1) with hc
    have hc0 : 0 ≤ c := by positivity
    have e : ∑ ω, w ω * Y ω = 𝔼 a : G, 𝔼 b : G, ∑ ω, w ω *
        ((ratRank (Φ ω ⟨addDefect Q a b, Submodule.subset_span (hmδ a b)⟩) : ℕ) : ℝ) := by
      rw [← wsum_expect2]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [hY, hδ]
    have hpt : ∀ a b : G, (∑ ω, w ω *
        ((ratRank (Φ ω ⟨addDefect Q a b, Submodule.subset_span (hmδ a b)⟩) : ℕ) : ℝ)) ≤
        2 ^ d * (m : ℝ) * (((addDefect Q a b).rank : ℕ) : ℝ) +
          c * ((height (addDefect Q a b) : ℕ) : ℝ) := fun a b => by
      refine (hbound _ (hmδ a b)).trans (le_of_eq ?_)
      rw [hc]; ring
    rw [e]
    calc (𝔼 a : G, 𝔼 b : G, ∑ ω, w ω *
          ((ratRank (Φ ω ⟨addDefect Q a b, Submodule.subset_span (hmδ a b)⟩) : ℕ) : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, (2 ^ d * (m : ℝ) * (((addDefect Q a b).rank : ℕ) : ℝ) +
          c * ((height (addDefect Q a b) : ℕ) : ℝ)) :=
          Finset.expect_le_expect fun a _ => Finset.expect_le_expect fun b _ => hpt a b
      _ = 2 ^ d * (m : ℝ) * (𝔼 a : G, 𝔼 b : G, (((addDefect Q a b).rank : ℕ) : ℝ)) +
          c * (𝔼 a : G, 𝔼 b : G, ((height (addDefect Q a b) : ℕ) : ℝ)) := by
          simp only [Finset.expect_add_distrib, ← Finset.mul_expect]
      _ ≤ 2 ^ d * (m : ℝ) * (C₀ * lam * r0) + c * (C * L * r0) := by
          have hH : (𝔼 a : G, 𝔼 b : G, ((height (addDefect Q a b) : ℕ) : ℝ)) ≤ C * L * r0 := by
            have h1 : 0 ≤ 𝔼 h : G, (((ratMat (P h) - Q h).rank : ℕ) : ℝ) :=
              Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
            have h2 : 0 ≤ 𝔼 h : G, ((height (ratMat (P h) - Q h) : ℕ) : ℝ) :=
              Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
            have := hQ2
            linarith
          exact add_le_add (mul_le_mul_of_nonneg_left hQ1 (by positivity))
            (mul_le_mul_of_nonneg_left hH hc0)
      _ ≤ r0 / 8 := by
          have h1 : 2 ^ d * (m : ℝ) * (C₀ * lam * r0) ≤ 1 / 16 * r0 := by
            have := mul_le_mul_of_nonneg_right hI' hr0nn
            nlinarith
          have h2 : c * (C * L * r0) ≤ 1 / 16 * r0 := by
            have e2 : c * (C * L * r0) = (2 ^ d * (m : ℝ) * (2 * C * L / ((p : ℝ) ^ m - 1))) * r0 := by
              rw [hc]; field_simp
            rw [e2]
            exact mul_le_mul_of_nonneg_right hII' hr0nn
          linarith
  have hZbd : ∑ ω, w ω * Z ω ≤ K2 * r0 := by
    have e : ∑ ω, w ω * Z ω = 𝔼 h : G, ∑ ω, w ω *
        ((ratRank (Φ ω ⟨ratMat (P h) - Q h, Submodule.subset_span (hmD h)⟩) : ℕ) : ℝ) := by
      rw [← wsum_expect1]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [hZ, hdist]
    have hpt : ∀ h : G, (∑ ω, w ω *
        ((ratRank (Φ ω ⟨ratMat (P h) - Q h, Submodule.subset_span (hmD h)⟩) : ℕ) : ℝ)) ≤
        2 ^ d * (m : ℝ) * ((((ratMat (P h) - Q h).rank : ℕ) : ℝ) +
          ((height (ratMat (P h) - Q h) : ℕ) : ℝ)) := fun h => by
      refine (hbound _ (hmD h)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hH : (0 : ℝ) ≤ ((height (ratMat (P h) - Q h) : ℕ) : ℝ) := Nat.cast_nonneg _
      have : 2 * ((height (ratMat (P h) - Q h) : ℕ) : ℝ) / ((p : ℝ) ^ m - 1) ≤
          ((height (ratMat (P h) - Q h) : ℕ) : ℝ) := by
        rw [div_le_iff₀ hpm1]
        nlinarith
      linarith
    rw [e]
    calc (𝔼 h : G, ∑ ω, w ω *
          ((ratRank (Φ ω ⟨ratMat (P h) - Q h, Submodule.subset_span (hmD h)⟩) : ℕ) : ℝ))
        ≤ 𝔼 h : G, (2 ^ d * (m : ℝ) * ((((ratMat (P h) - Q h).rank : ℕ) : ℝ) +
          ((height (ratMat (P h) - Q h) : ℕ) : ℝ))) :=
          Finset.expect_le_expect fun h _ => hpt h
      _ = 2 ^ d * (m : ℝ) * ((𝔼 h : G, (((ratMat (P h) - Q h).rank : ℕ) : ℝ)) +
          𝔼 h : G, ((height (ratMat (P h) - Q h) : ℕ) : ℝ)) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib]
      _ ≤ 2 ^ d * (m : ℝ) * (C * L * r0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 : 0 ≤ 𝔼 a : G, 𝔼 b : G, ((height (addDefect Q a b) : ℕ) : ℝ) :=
            Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
      _ = K2 * r0 := by rw [hK2]; ring
  -- choose `ω`
  obtain ⟨ω, hω⟩ := exists_le_wsum w hw0 hw1 (fun ω => Y ω + Z ω / (8 * K2))
  have hsum : ∑ ω, w ω * (Y ω + Z ω / (8 * K2)) ≤ r0 / 4 := by
    have : ∑ ω, w ω * (Y ω + Z ω / (8 * K2)) =
        (∑ ω, w ω * Y ω) + (∑ ω, w ω * Z ω) / (8 * K2) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring
    rw [this]
    have h2 : (∑ ω, w ω * Z ω) / (8 * K2) ≤ r0 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hYω := hY0 ω
  have hZω := hZ0 ω
  have hfω : Y ω + Z ω / (8 * K2) ≤ r0 / 4 := hω.trans hsum
  have hZdiv : 0 ≤ Z ω / (8 * K2) := by positivity
  refine ⟨Pst ω, hPbm ω, hPs ω, hPo ω, ?_, ?_⟩
  · have : Z ω / (8 * K2) ≤ r0 / 4 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    show Z ω ≤ 2 * K2 * r0
    nlinarith
  · show Y ω ≤ 1 / 2 * r0
    linarith



end OneStep

/-! ## Rational rank on polynomial matrices -/

section RatRankHelpers

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem rr_add {r c : ℕ} (M N : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    (ratRank (M + N) : ℝ) ≤ ratRank M + ratRank N := by
  unfold ratRank
  rw [ratMat_add]
  exact rk_add_le _ _

theorem ratRank_zero' {r c : ℕ} : ratRank (0 : Matrix (Fin r) (Fin c) (PolyRing σ p)) = 0 := by
  simp [ratRank, ratMat]

theorem rr_neg {r c : ℕ} (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    (ratRank (-M) : ℝ) = ratRank M := by
  unfold ratRank
  rw [ratMat_neg]
  exact rk_neg _

theorem rr_sub {r c : ℕ} (M N : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    (ratRank (M - N) : ℝ) ≤ ratRank M + ratRank N := by
  unfold ratRank
  rw [ratMat_sub]
  exact rk_sub_le _ _

theorem rr_smul {r c : ℕ} (a : ZMod p) (ha : a ≠ 0) (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratRank (a • M) = ratRank M := by
  unfold ratRank
  rw [ratMat_smul]
  refine rank_smul_of_ne ?_ _
  intro h
  exact ha ((map_eq_zero_iff _ (algebraMap (ZMod p) (RatFn σ p)).injective).1 h)

theorem rr_transpose {r c : ℕ} (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratRank M.transpose = ratRank M := by
  unfold ratRank
  rw [ratMat_transpose, Matrix.rank_transpose]

end RatRankHelpers

/-! ## Iteration: odd symmetric block-multilinear families are close to additive ones -/

section Iterate

theorem oddSymLinear (d : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (n : ℕ) (Q : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (Q h)) → (∀ h, (Q h).transpose = Q h) → (∀ h, Q (-h) = - Q h) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p),
            (∀ h, IsBM (T h)) ∧
            (𝔼 h : G, ((ratRank (Q h - T h) : ℕ) : ℝ)) ≤
              C' * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect Q a b) : ℕ) : ℝ) := by
  obtain ⟨K, hK, hstep⟩ := oneStep d
  refine ⟨2 * K, by positivity, ?_⟩
  intro p _ hp nn G _ _ _ n Q hB hs ho
  set r0 : ℝ := 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect Q a b) : ℕ) : ℝ) with hr0
  have hr0nn : 0 ≤ r0 := Finset.expect_nonneg (fun a _ => Finset.expect_nonneg
    (fun b _ => Nat.cast_nonneg _))
  have claim : ∀ m : ℕ, ∃ R : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p),
      (∀ h, IsBM (R h)) ∧ (∀ h, (R h).transpose = R h) ∧ (∀ h, R (-h) = - R h) ∧
      (𝔼 h : G, ((ratRank (Q h - R h) : ℕ) : ℝ)) ≤ 2 * K * r0 * (1 - (1 / 2 : ℝ) ^ m) ∧
      (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect R a b) : ℕ) : ℝ)) ≤ r0 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨Q, hB, hs, ho, ?_, ?_⟩
      · simp [ratRank_zero']
      · simp [hr0]
    | succ m ih =>
      obtain ⟨R, hRb, hRs, hRo, hR1, hR2⟩ := ih
      obtain ⟨Pst, hPb, hPs, hPo, e1, e2⟩ := hstep p hp nn G n R hRb hRs hRo
      set rR : ℝ := 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect R a b) : ℕ) : ℝ) with hrRdef
      have hrRnn : 0 ≤ rR := Finset.expect_nonneg (fun a _ => Finset.expect_nonneg
        (fun b _ => Nat.cast_nonneg _))
      refine ⟨Pst, hPb, hPs, hPo, ?_, ?_⟩
      · have hpt : ∀ h, ((ratRank (Q h - Pst h) : ℕ) : ℝ) ≤
            ((ratRank (Q h - R h) : ℕ) : ℝ) + ((ratRank (R h - Pst h) : ℕ) : ℝ) := by
          intro h
          have : Q h - Pst h = (Q h - R h) + (R h - Pst h) := by abel
          rw [this]; exact rr_add _ _
        calc (𝔼 h : G, ((ratRank (Q h - Pst h) : ℕ) : ℝ))
            ≤ 𝔼 h : G, (((ratRank (Q h - R h) : ℕ) : ℝ) + ((ratRank (R h - Pst h) : ℕ) : ℝ)) :=
              expect_le' hpt
          _ = (𝔼 h : G, ((ratRank (Q h - R h) : ℕ) : ℝ)) +
                𝔼 h : G, ((ratRank (R h - Pst h) : ℕ) : ℝ) := expect_add' _ _
          _ ≤ 2 * K * r0 * (1 - (1 / 2 : ℝ) ^ m) + K * rR := add_le_add hR1 e1
          _ ≤ 2 * K * r0 * (1 - (1 / 2 : ℝ) ^ m) + K * (r0 * (1 / 2 : ℝ) ^ m) := by
              have := mul_le_mul_of_nonneg_left hR2 hK.le
              linarith
          _ = 2 * K * r0 * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by ring
      · calc (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect Pst a b) : ℕ) : ℝ)) ≤ 1 / 2 * rR := e2
          _ ≤ (1 / 2) * (r0 * (1 / 2 : ℝ) ^ m) := by linarith
          _ = r0 * (1 / 2 : ℝ) ^ (m + 1) := by ring
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := ((Fintype.card G : ℝ) ^ 2)⁻¹ / (r0 + 1))
    (y := (1 / 2 : ℝ)) (by positivity) (by norm_num)
  obtain ⟨R, hRb, hRs, hRo, hR1, hR2⟩ := claim m
  have hsmall : (𝔼 a : G, 𝔼 b : G, (((ratMat (addDefect R a b)).rank : ℕ) : ℝ)) <
      ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
    refine lt_of_le_of_lt hR2 ?_
    have h1 : (1 / 2 : ℝ) ^ m * (r0 + 1) < ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
      rw [lt_div_iff₀ (by positivity)] at hm
      exact hm
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  have hzero : ∀ a b, addDefect R a b = 0 := by
    intro a b
    have h0 := defect_zero_of_small (G := G) (k := RatFn (BlockVars nn) p) (fun h => ratMat (R h))
      (by
        have e : ∀ a b, addDefect (fun h => ratMat (R h)) a b = ratMat (addDefect R a b) := by
          intro a b; simp only [addDefect, ratMat_sub, ratMat_add]
        simp only [e]
        exact hsmall) a b
    have e : addDefect (fun h => ratMat (R h)) a b = ratMat (addDefect R a b) := by
      simp only [addDefect, ratMat_sub, ratMat_add]
    rw [e] at h0
    exact ratMat_injective (h0.trans (by ext i j; simp [ratMat]))
  let Radd : G →+ Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p) :=
    AddMonoidHom.mk' R (fun a b => by
      have := hzero a b
      simp only [addDefect] at this
      exact (sub_eq_zero.1 this).symm)
  refine ⟨Radd.toZModLinearMap p, hRb, ?_⟩
  have hcoe : ∀ h, (Radd.toZModLinearMap p) h = R h := fun h => rfl
  simp_rw [hcoe]
  refine hR1.trans ?_
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  nlinarith [mul_nonneg hK.le hr0nn]

end Iterate


/-! ## Reduction to odd symmetric families (pit26.txt lines 1523, 1790-1791) -/

section SymReduction

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {nn : Fin d → ℕ}

/-- The odd part `(Q h - Q (-h)) / 2`, on polynomial matrices. -/
def oddP {G : Type} [AddCommGroup G] {n : ℕ} (Q : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p))
    (h : G) : Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p) :=
  (2 : ZMod p)⁻¹ • (Q h - Q (-h))

theorem oddP_neg {G : Type} [AddCommGroup G] {n : ℕ}
    (Q : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)) (h : G) :
    oddP Q (-h) = - oddP Q h := by
  simp only [oddP, neg_neg]
  rw [← smul_neg, neg_sub]

theorem oddP_symm {G : Type} [AddCommGroup G] {n : ℕ}
    (Q : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p))
    (hs : ∀ h, (Q h).transpose = Q h) (h : G) : (oddP Q h).transpose = oddP Q h := by
  simp [oddP, hs]

theorem oddP_bm {G : Type} [AddCommGroup G] {n : ℕ}
    (Q : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p))
    (hB : ∀ h, IsBM (Q h)) (h : G) : IsBM (oddP Q h) :=
  ((hB h).sub (hB (-h))).smul _

theorem oddP_defect {G : Type} [AddCommGroup G] {n : ℕ}
    (Q : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)) (a b : G) :
    addDefect (oddP Q) a b = (2 : ZMod p)⁻¹ • (addDefect Q a b - addDefect Q (-a) (-b)) := by
  simp only [addDefect, oddP, neg_add]
  module

/-- Symmetric (not necessarily odd) block-multilinear families: the odd part costs mean rank
`2 r₀` (`Q(h) + Q(-h) = δQ(h,z) + δQ(-h,h+z)`, pit26.txt line 1523). -/
theorem symLinear (d : ℕ) :
    ∃ C'' : ℝ, 0 < C'' ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (n : ℕ) (Q : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (Q h)) → (∀ h, (Q h).transpose = Q h) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p),
            (∀ h, IsBM (T h)) ∧
            (𝔼 h : G, ((ratRank (Q h - T h) : ℕ) : ℝ)) ≤
              C'' * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect Q a b) : ℕ) : ℝ) := by
  obtain ⟨C', hC', hodd⟩ := oddSymLinear d
  refine ⟨2 + 2 * C', by positivity, ?_⟩
  intro p _ hp nn G _ _ _ n Q hB hs
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hi2 : ((2 : ZMod p)⁻¹) ≠ 0 := inv_ne_zero h2
  set r0 : ℝ := 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect Q a b) : ℕ) : ℝ) with hr0
  have hr0nn : 0 ≤ r0 := Finset.expect_nonneg (fun a _ => Finset.expect_nonneg
    (fun b _ => Nat.cast_nonneg _))
  obtain ⟨T, hTb, hT⟩ := hodd p hp nn G n (oddP Q) (oddP_bm Q hB) (oddP_symm Q hs) (oddP_neg Q)
  have hd1 : (𝔼 h : G, ((ratRank (Q h - oddP Q h) : ℕ) : ℝ)) ≤ 2 * r0 := by
    have hpt : ∀ h, ((ratRank (Q h - oddP Q h) : ℕ) : ℝ) ≤
        𝔼 z : G, (((ratRank (addDefect Q h z) : ℕ) : ℝ) +
          ((ratRank (addDefect Q (-h) (h + z)) : ℕ) : ℝ)) := by
      intro h
      have e1 : Q h - oddP Q h = (2 : ZMod p)⁻¹ • (Q h + Q (-h)) := by
        simp only [oddP]
        match_scalars <;> field_simp <;> ring
      have e2 : ∀ z, Q h + Q (-h) = addDefect Q h z + addDefect Q (-h) (h + z) := by
        intro z
        simp only [addDefect, neg_add_cancel_left]
        abel
      rw [e1, rr_smul _ hi2]
      calc ((ratRank (Q h + Q (-h)) : ℕ) : ℝ)
          = 𝔼 _z : G, ((ratRank (Q h + Q (-h)) : ℕ) : ℝ) := (Fintype.expect_const _).symm
        _ ≤ _ := expect_le' (fun z => by rw [e2 z]; exact rr_add _ _)
    calc (𝔼 h : G, ((ratRank (Q h - oddP Q h) : ℕ) : ℝ))
        ≤ 𝔼 h : G, 𝔼 z : G, (((ratRank (addDefect Q h z) : ℕ) : ℝ) +
            ((ratRank (addDefect Q (-h) (h + z)) : ℕ) : ℝ)) := expect_le' hpt
      _ = (𝔼 h : G, 𝔼 z : G, ((ratRank (addDefect Q h z) : ℕ) : ℝ)) +
            𝔼 h : G, 𝔼 z : G, ((ratRank (addDefect Q (-h) (h + z)) : ℕ) : ℝ) := by
          rw [← expect_add']
          exact Finset.expect_congr rfl (fun h _ => expect_add' _ _)
      _ = r0 + r0 := by
          have hA : (𝔼 h : G, 𝔼 z : G, ((ratRank (addDefect Q h z) : ℕ) : ℝ)) = r0 := rfl
          have this : ∀ h : G, (𝔼 z : G, ((ratRank (addDefect Q (-h) (h + z)) : ℕ) : ℝ)) =
              𝔼 z : G, ((ratRank (addDefect Q (-h) z) : ℕ) : ℝ) :=
            fun h => expect_add_left' h (fun z => ((ratRank (addDefect Q (-h) z) : ℕ) : ℝ))
          have hB2 : (𝔼 h : G, 𝔼 z : G, ((ratRank (addDefect Q (-h) (h + z)) : ℕ) : ℝ)) = r0 := by
            rw [Finset.expect_congr rfl (fun h _ => this h)]
            exact expect_neg' (fun h => 𝔼 z : G, ((ratRank (addDefect Q h z) : ℕ) : ℝ))
          rw [hA, hB2]
      _ = 2 * r0 := by ring
  have hd2 : (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect (oddP Q) a b) : ℕ) : ℝ)) ≤ 2 * r0 := by
    have hpt : ∀ a b, ((ratRank (addDefect (oddP Q) a b) : ℕ) : ℝ) ≤
        ((ratRank (addDefect Q a b) : ℕ) : ℝ) + ((ratRank (addDefect Q (-a) (-b)) : ℕ) : ℝ) := by
      intro a b
      rw [oddP_defect, rr_smul _ hi2]
      exact rr_sub _ _
    calc (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect (oddP Q) a b) : ℕ) : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, (((ratRank (addDefect Q a b) : ℕ) : ℝ) +
            ((ratRank (addDefect Q (-a) (-b)) : ℕ) : ℝ)) :=
          Finset.expect_le_expect (fun a _ => expect_le' (hpt a))
      _ = r0 + 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect Q (-a) (-b)) : ℕ) : ℝ) := by
          rw [← expect_add']
          exact Finset.expect_congr rfl (fun a _ => expect_add' _ _)
      _ = 2 * r0 := by
          rw [expect2_neg (fun a b => ((ratRank (addDefect Q a b) : ℕ) : ℝ))]; ring
  refine ⟨T, hTb, ?_⟩
  have hpt : ∀ h, ((ratRank (Q h - T h) : ℕ) : ℝ) ≤
      ((ratRank (Q h - oddP Q h) : ℕ) : ℝ) + ((ratRank (oddP Q h - T h) : ℕ) : ℝ) := by
    intro h
    have : Q h - T h = (Q h - oddP Q h) + (oddP Q h - T h) := by abel
    rw [this]; exact rr_add _ _
  calc (𝔼 h : G, ((ratRank (Q h - T h) : ℕ) : ℝ))
      ≤ 𝔼 h : G, (((ratRank (Q h - oddP Q h) : ℕ) : ℝ) + ((ratRank (oddP Q h - T h) : ℕ) : ℝ)) :=
        expect_le' hpt
    _ = (𝔼 h : G, ((ratRank (Q h - oddP Q h) : ℕ) : ℝ)) +
          𝔼 h : G, ((ratRank (oddP Q h - T h) : ℕ) : ℝ) := expect_add' _ _
    _ ≤ 2 * r0 + C' * (2 * r0) := by
        refine add_le_add hd1 (hT.trans ?_)
        exact mul_le_mul_of_nonneg_left hd2 hC'.le
    _ = (2 + 2 * C') * r0 := by ring

end SymReduction


/-! ## The block embedding `B ↦ [[0, B], [Bᵀ, 0]]` on polynomial matrices -/

section PhiP

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {nn : Fin d → ℕ}

/-- `B ↦ [[0, B], [Bᵀ, 0]]` over an arbitrary ring. -/
def PhiP {R : Type} [Zero R] {r c : ℕ} (B : Matrix (Fin r) (Fin c) R) :
    Matrix (Fin (r + c)) (Fin (r + c)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 B B.transpose 0)

theorem PhiP_add {R : Type} [AddCommMonoid R] {r c : ℕ} (B B' : Matrix (Fin r) (Fin c) R) :
    PhiP (B + B') = PhiP B + PhiP B' := by
  ext i j
  simp only [PhiP, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with x | x <;> rcases y with y | y <;> simp

theorem PhiP_symm {R : Type} [Zero R] {r c : ℕ} (B : Matrix (Fin r) (Fin c) R) :
    (PhiP B).transpose = PhiP B := by
  simp [PhiP, Matrix.fromBlocks_transpose]

theorem PhiP_submatrix {R : Type} [Zero R] {r c : ℕ} (B : Matrix (Fin r) (Fin c) R) :
    (PhiP B).submatrix (Fin.castAdd c) (Fin.natAdd r) = B := by
  ext i j
  simp [PhiP, Matrix.reindex_apply]

theorem ratMat_PhiP {σ : Type} {r c : ℕ} (B : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratMat (PhiP B) = Phi (ratMat B) := by
  ext i j
  simp only [ratMat, PhiP, Phi, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with x | x <;> rcases y with y | y <;> simp

theorem PhiP_bm {r c : ℕ} {B : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)}
    (hB : IsBM B) : IsBM (PhiP B) := by
  intro i j
  simp only [PhiP, Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with x | x <;> rcases y with y | y
  · simpa using IBM_zero
  · simpa using hB x y
  · simpa using hB y x
  · simpa using IBM_zero

theorem ratRank_PhiP {σ : Type} {r c : ℕ} (B : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    (ratRank (PhiP B) : ℝ) ≤ 2 * ratRank B := by
  unfold ratRank
  rw [ratMat_PhiP]
  exact Phi_rank _

theorem ratRank_submatrix_le {σ : Type} {r c r' c' : ℕ} (M : Matrix (Fin r) (Fin c) (PolyRing σ p))
    (f : Fin r' → Fin r) (g : Fin c' → Fin c) :
    ratRank (M.submatrix f g) ≤ ratRank M := by
  unfold ratRank
  have : ratMat (M.submatrix f g) = (ratMat M).submatrix f g := by
    ext i j; simp [ratMat]
  rw [this]
  exact Matrix.rank_submatrix_le (ratMat M) f g

/-- The rational-rank clause of Corollary B.6 (`AppB.B6RatStmt d`), from the odd-symmetric case:
the block embedding `Φ(B) = [[0,B],[Bᵀ,0]]` of pit26.txt's reduction in Lemma A.1, followed by the
odd part, preserves block-multilinearity. -/
theorem rat6 (d : ℕ) : AppB.B6RatStmt d := by
  obtain ⟨C'', hC'', hsym⟩ := symLinear d
  refine ⟨2 * C'', by positivity, ?_⟩
  intro p _ hp nn G _ _ _ r c P hP
  obtain ⟨T, hTb, hT⟩ := hsym p hp nn G (r + c) (fun h => PhiP (P h))
    (fun h => PhiP_bm (hP h)) (fun h => PhiP_symm (P h))
  let Ψ : Matrix (Fin (r + c)) (Fin (r + c)) (PolyRing (BlockVars nn) p) →ₗ[ZMod p]
      Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p) :=
    { toFun := fun M => M.submatrix (Fin.castAdd c) (Fin.natAdd r)
      map_add' := fun M N => by ext i j; simp
      map_smul' := fun a M => by ext i j; simp }
  refine ⟨Ψ.comp T, fun h i j => hTb h _ _, ?_⟩
  have hpt : ∀ h, ((ratRank (P h - (Ψ.comp T) h) : ℕ) : ℝ) ≤
      ((ratRank (PhiP (P h) - T h) : ℕ) : ℝ) := by
    intro h
    have : P h - (Ψ.comp T) h = (PhiP (P h) - T h).submatrix (Fin.castAdd c) (Fin.natAdd r) := by
      ext i j
      have e := congrFun (congrFun (PhiP_submatrix (P h)) i) j
      simp only [Matrix.submatrix_apply] at e
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, LinearMap.comp_apply, e.symm]
      rfl
    rw [this]
    have h5 := ratRank_submatrix_le (PhiP (P h) - T h) (Fin.castAdd c) (Fin.natAdd r)
    exact_mod_cast h5
  have hdef : ∀ a b, addDefect (fun h => PhiP (P h)) a b = PhiP (addDefect P a b) := by
    intro a b
    let Φh : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p) →+
        Matrix (Fin (r + c)) (Fin (r + c)) (PolyRing (BlockVars nn) p) :=
      AddMonoidHom.mk' PhiP PhiP_add
    show addDefect (fun h => Φh (P h)) a b = Φh (addDefect P a b)
    simp [addDefect, map_add, map_sub]
  calc (𝔼 h : G, ((ratRank (P h - (Ψ.comp T) h) : ℕ) : ℝ))
      ≤ 𝔼 h : G, ((ratRank (PhiP (P h) - T h) : ℕ) : ℝ) := expect_le' hpt
    _ ≤ C'' * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect (fun h => PhiP (P h)) a b) : ℕ) : ℝ) := hT
    _ ≤ C'' * (2 * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC''.le
        have : (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect (fun h => PhiP (P h)) a b) : ℕ) : ℝ)) ≤
            𝔼 a : G, 𝔼 b : G, (2 * ((ratRank (addDefect P a b) : ℕ) : ℝ)) :=
          Finset.expect_le_expect (fun a _ => expect_le' (fun b => by
            rw [hdef]; exact ratRank_PhiP _))
        simp_rw [← Finset.mul_expect] at this
        exact this
    _ = _ := by ring

end PhiP


/-! ## The numerical clause (pit26.txt lines 1811-1819) -/

section Numeric

/-- **Numerical vs rational rank for `d` blocks** (pit26.txt lines 1811-1819: "For the numerical
comparison specialize one block at a time.  Keeping the other blocks as indeterminates, the chosen
block is a linear pencil over a field containing `F_p`.  The multiplicity proof in Lemma B.2 shows
that each specialization to a uniform point has conditional expected rank at least `1 - 1/p` times
the preceding rank.  The mean rank after all specializations is thus at least `(1 - 1/p)^d` times
the rational rank").  Lemma `appB_2` is the case `d = 1`; the induction over the blocks needs
Lemma B.2 over the fields `F_p(X_{i+1}, …, X_d)` (the minor `g` of order `s = r(M)` has degree
`≤ s` in the current block and multiplicity `≥ s - rank` at the point; `appA`-free, via
`MSAux.sz_mult` over a field extension), then `(rank over F_p(X_{i+1},…))` at the next step. -/
theorem appB2_blocks (d : ℕ) (p : ℕ) [Fact p.Prime] (nn : Fin d → ℕ) (r c : ℕ)
    (M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p))
    (hM : ∀ i j, IsBlockMultilinear (M i j)) :
    (1 - 1 / (p : ℝ)) ^ d * (ratRank M : ℝ) ≤
      𝔼 x : BlockVars nn → ZMod p, ((evalMat x M).rank : ℝ) := by
  exact Blocks.appB2_blocks_proof d p nn r c M hM

end Numeric

/-! ## Corollary B.6 -/

section Final

/-- **Corollary B.6** ([PIT26, pit26.txt lines 1793-1819]), proved: the rational clause is `rat6`
(block embedding, odd part, `oddSymLinear` = iteration of `oneStep`, itself `appB_3_d` + `appB5_d`);
the numerical clause follows from it and `appB2_blocks`.  Statement verbatim from
`RestrictedKAP.PIT.appB_6`. -/
theorem appB_6_proof (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)),
          (∀ h i j, IsBlockMultilinear (P h i j)) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p),
            (∀ h i j, IsBlockMultilinear (T h i j)) ∧
            (𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) ∧
            (𝔼 h : G, 𝔼 x : BlockVars nn → ZMod p, ((evalMat x (P h - T h)).rank : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, 𝔼 x : BlockVars nn → ZMod p,
                ((evalMat x (addDefect P a b)).rank : ℝ) := by
  obtain ⟨C, hC, h⟩ := rat6 d
  have hq : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  refine ⟨C * (5 / 4 : ℝ) ^ d, by positivity, ?_⟩
  intro p _ hp nn G _ _ _ r c P hP
  obtain ⟨T, hT, h1⟩ := h p hp nn G r c P hP
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hge : (4 / 5 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp'
    linarith
  have hpow : ((4 / 5 : ℝ)) ^ d ≤ (1 - 1 / (p : ℝ)) ^ d := pow_le_pow_left₀ (by norm_num) hge d
  have hE0 : 0 ≤ 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) :=
    Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ => Nat.cast_nonneg _
  refine ⟨T, hT, ?_, ?_⟩
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ hE0)
    nlinarith
  · -- upper bound by rational rank
    have step1 : (𝔼 h : G, 𝔼 x : BlockVars nn → ZMod p, ((evalMat x (P h - T h)).rank : ℝ)) ≤
        𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ) :=
      Finset.expect_le_expect fun h _ => by
        calc (𝔼 x : BlockVars nn → ZMod p, ((evalMat x (P h - T h)).rank : ℝ))
            ≤ 𝔼 x : BlockVars nn → ZMod p, ((ratRank (P h - T h) : ℕ) : ℝ) :=
              Finset.expect_le_expect fun x _ => by exact_mod_cast evalMat_rank_le _ x
          _ = _ := by simp
    -- lower bound for the defect
    have hδ : ∀ a b, IsBM (addDefect P a b) := fun a b =>
      IsBM.sub (IsBM.add (hP a : IsBM (P a)) (hP b : IsBM (P b))) (hP (a + b) : IsBM (P (a + b)))
    have step2 : (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ)) ≤
        (5 / 4 : ℝ) ^ d * 𝔼 a : G, 𝔼 b : G, 𝔼 x : BlockVars nn → ZMod p,
          ((evalMat x (addDefect P a b)).rank : ℝ) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun a _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun b _ => ?_
      have h2 := appB2_blocks d p nn r c (addDefect P a b) (hδ a b)
      have h4 : (4 / 5 : ℝ) ^ d * ((5 / 4 : ℝ) ^ d) = 1 := by
        rw [← mul_pow]; norm_num
      have h5 : ((4 / 5 : ℝ)) ^ d * (ratRank (addDefect P a b) : ℝ) ≤
          (1 - 1 / (p : ℝ)) ^ d * (ratRank (addDefect P a b) : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      have h6 := h5.trans h2
      have h7 : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ d := by positivity
      calc ((ratRank (addDefect P a b) : ℕ) : ℝ)
          = (5 / 4 : ℝ) ^ d * ((4 / 5 : ℝ) ^ d * (ratRank (addDefect P a b) : ℝ)) := by
            rw [← mul_assoc, mul_comm ((5 / 4 : ℝ) ^ d), h4, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 h7
    calc (𝔼 h : G, 𝔼 x : BlockVars nn → ZMod p, ((evalMat x (P h - T h)).rank : ℝ))
        ≤ 𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ) := step1
      _ ≤ C * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) := h1
      _ ≤ C * ((5 / 4 : ℝ) ^ d * 𝔼 a : G, 𝔼 b : G, 𝔼 x : BlockVars nn → ZMod p,
          ((evalMat x (addDefect P a b)).rank : ℝ)) := mul_le_mul_of_nonneg_left step2 hC.le
      _ = C * (5 / 4 : ℝ) ^ d * 𝔼 a : G, 𝔼 b : G, 𝔼 x : BlockVars nn → ZMod p,
          ((evalMat x (addDefect P a b)).rank : ℝ) := by ring


end Final

end RestrictedKAP.PIT.AppBSteps
