module

public import RestrictedKAP.PIT.AppAHard

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppASteps

open RestrictedKAP.PIT Matrix

section OddPart

/-- **Steps (1)-(2): the row/column spaces `U_h`** (pit26.txt lines 1450-1480).
Choose `u, a₀` by normalized averaging (the annihilator argument and the conditional Lemma A.2 on
the images of `K(a,b)` and `K(a+u,b-u)`), let `U_h` be the sum of the three resulting fields at
`h` and `-h`.  Then `U_{-h} = U_h`, `E dim U_h ≪ λ⁻¹ r` and all six cut estimates of the triangle sum
`K = ∑ P_{h_i}` hold with `≪ λ r`.  (Absolute `C₁, C₂`.)  True by the paper's argument; not
formalized here. -/
theorem step12_fields :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k),
        (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
        ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∃ U : G → Submodule k (Fin n → k),
            (∀ h, U (-h) = U h) ∧
            (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ C₁ * lam⁻¹ * meanTri P ∧
            CutEst P U (C₂ * lam * meanTri P) := by
  exact Hard.step12_fields_proof

/-- **Step (3): the lift `J(a,b) ∈ U_a ⊗ U_a`** (pit26.txt lines 1481-1492).  From the two cuts
`{1,2}|{3}` and `{2}|{1,3}` of `K(a,b)`: with `B = U b`, `C = U (-a-b)`, the tensor
`M = (π_B ⊗ π_C) K` has first factor within `≪ λ r` rank of `π_B A` and second factor within
`≪ λ r` of `π_C A`; choose linear retractions onto `π_B A`, `π_C A` (telescoping gives
`2 C₂ λ r`) and lift `π_B A ⊗ π_C A` to `A ⊗ A` by a section of `A → π_B A`. -/
theorem step3_lift :
    ∀ C₂ : ℝ, 0 < C₂ → ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k) (lam : ℝ) (U : G → Submodule k (Fin n → k)),
        CutEst P U (C₂ * lam * meanTri P) →
          ∃ J : G → G → Matrix (Fin n) (Fin n) k,
            (∀ a b, InTensor (U a) (J a b)) ∧ LiftEst P U J (C₃ * lam * meanTri P) := by
  exact Easy.step3_lift_proof

/-- **Step (4a): cocycle identity and the second use of Lemma A.2** (pit26.txt lines 1493-1512).
`K(a,b) - K(a,t) = K(b,t-b) - K(a+b,t-b)` (this needs `P` odd), `L = U_b+U_t+U_{t-b}`,
`R' = U_{a+b}+U_{a+t}+U_{t-b}`; the lift estimates and the cuts `{b,t}|{t-b}`, `{t-b}|{a+b,a+t}`
give `E rank (π_L ⊗ π_{R'})(J(a,b) - J(a,t)) ≪ λ r`.  `(A, L)` and `(A, R')` have the same product
law and mean dimensions `≪ λ⁻¹ r`; Lemma A.2 (`appA_2`) at accuracy `λ²` gives one `D` with
`dim D ≪ λ⁻³ r`, `E dim (Ā ∩ L̄) = E dim(Ā ∩ R̄') ≪ λ r` and so `E dim(Ū_a ∩ Ū_b) ≪ λ r`
(`U_b ⊆ L`), and for `M₀ ∈ A ⊗ A` the rank mod `D` is at most
`rank (π_L ⊗ π_{R'}) M₀ + dim(Ā∩L̄) + dim(Ā∩R̄')`, hence
`E_{a,b,t} rank_{V/D ⊗ V/D} (J(a,b) - J(a,t)) ≪ λ r`.  Constants depend only on `C₁,C₂,C₃`. -/
theorem step4a_space :
    ∀ C₁ C₂ C₃ : ℝ, 0 < C₁ → 0 < C₂ → 0 < C₃ → ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k),
        (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
        ∀ lam : ℝ, 0 < lam → lam < 1 →
        ∀ U : G → Submodule k (Fin n → k), (∀ h, U (-h) = U h) →
          (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ C₁ * lam⁻¹ * meanTri P →
          CutEst P U (C₂ * lam * meanTri P) →
          ∀ J : G → G → Matrix (Fin n) (Fin n) k,
            (∀ a b, InTensor (U a) (J a b)) → LiftEst P U J (C₃ * lam * meanTri P) →
          ∃ D : Submodule k (Fin n → k),
            (Module.finrank k D : ℝ) ≤ C₄ * (lam ^ 3)⁻¹ * meanTri P ∧
            (𝔼 a : G, 𝔼 b : G,
              (Module.finrank k (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                Submodule k ((Fin n → k) ⧸ D))) : ℝ)) ≤ C₄ * lam * meanTri P ∧
            (𝔼 a : G, 𝔼 b : G, 𝔼 t : G,
              (projRank D D (J a b - J a t) : ℝ)) ≤ C₄ * lam * meanTri P := by
  exact Hard.step4a_space_proof

/-- **Step (4b): recovering the triangle defect** (pit26.txt lines 1513-1520).  With `B_t(h) =
J(h,t) ∈ U_h ⊗ U_h`, the lift estimate and the bound on `J(a,b) - J(a,t)` give
`E rank (π_{Ū_j} ⊗ π_{Ū_k})(K̄ - B_t(h_i)) ≪ λ r` for every ordering `(i,j,k)` of the triangle (the
law of `(a,b,-a-b)` is permutation invariant, `t` independent), so `E = K̄ - ∑ B_t(h_i)` has all
mixed cuts small; the inequality `rank T ≤ rank π_B T + rank π_C T + dim (B ∩ C)` (applied twice)
and `E dim(Ū_i ∩ Ū_j) ≪ λ r` give `E rank E ≪ λ r`.  Fix one `t` by averaging and a section
`σ : V/D → V`; `F_h = (σ ⊗ σ)(P̄_h - B_t(h))` has `rank (P_h - F_h) ≤ 2 dim D + dim U_h`
and triangle sum of rank `≤ rank E`. -/
theorem step4b_recover :
    ∀ C₁ C₃ C₄ : ℝ, 0 < C₁ → 0 < C₃ → 0 < C₄ → ∃ C₅ C₆ : ℝ, 0 < C₅ ∧ 0 < C₆ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k) (lam : ℝ), 0 < lam → lam < 1 →
        ∀ U : G → Submodule k (Fin n → k),
          (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ C₁ * lam⁻¹ * meanTri P →
          ∀ J : G → G → Matrix (Fin n) (Fin n) k,
            (∀ a b, InTensor (U a) (J a b)) → LiftEst P U J (C₃ * lam * meanTri P) →
          ∀ D : Submodule k (Fin n → k),
            (Module.finrank k D : ℝ) ≤ C₄ * (lam ^ 3)⁻¹ * meanTri P →
            (𝔼 a : G, 𝔼 b : G,
              (Module.finrank k (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                Submodule k ((Fin n → k) ⧸ D))) : ℝ)) ≤ C₄ * lam * meanTri P →
            (𝔼 a : G, 𝔼 b : G, 𝔼 t : G,
              (projRank D D (J a b - J a t) : ℝ)) ≤ C₄ * lam * meanTri P →
          ∃ F : G → Matrix (Fin n) (Fin n) k,
            (𝔼 h : G, ((P h - F h).rank : ℝ)) ≤ C₅ * (lam ^ 3)⁻¹ * meanTri P ∧
            (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) ≤ C₆ * lam * meanTri P := by
  exact Easy.step4b_recover_proof

/-- Steps (1)-(4) combined: a (not necessarily symmetric or odd) family `F` with
`E rank (P - F) ≪ λ⁻³ r` and triangle sums of mean rank `≪ λ r`. -/
theorem appA3_core :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k),
        (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
        ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∃ F : G → Matrix (Fin n) (Fin n) k,
            (𝔼 h : G, ((P h - F h).rank : ℝ)) ≤ C * (lam ^ 3)⁻¹ * meanTri P ∧
            (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) ≤ C' * lam * meanTri P := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h12⟩ := step12_fields
  obtain ⟨C₃, hC₃, h3⟩ := step3_lift C₂ hC₂
  obtain ⟨C₄, hC₄, h4a⟩ := step4a_space C₁ C₂ C₃ hC₁ hC₂ hC₃
  obtain ⟨C₅, C₆, hC₅, hC₆, h4b⟩ := step4b_recover C₁ C₃ C₄ hC₁ hC₃ hC₄
  refine ⟨C₅, C₆, hC₅, hC₆, ?_⟩
  intro k _ G _ _ n P hs ho lam hl0 hl1
  obtain ⟨U, hU, hdim, hcut⟩ := h12 k G n P hs ho lam hl0 hl1
  obtain ⟨J, hJ, hlift⟩ := h3 k G n P lam U hcut
  obtain ⟨D, hD1, hD2, hD3⟩ := h4a k G n P hs ho lam hl0 hl1 U hU hdim hcut J hJ hlift
  exact h4b k G n P lam hl0 hl1 U hdim J hJ hlift D hD1 hD2 hD3

end OddPart

section A3Proof

theorem two_ne_zero_of_algebra (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (k : Type) [Field k]
    [Algebra (ZMod p) k] : (2 : k) ≠ 0 := by
  have h : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 h'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  intro h0
  apply h
  apply (algebraMap (ZMod p) k).injective
  rw [map_ofNat, map_zero]
  exact h0

/-- **Lemma A.3**, proved from the step lemmas `step12_fields`, `step3_lift`, `step4a_space`,
`step4b_recover` (through `appA3_core`) and the proved `step5_oddsym`.  Statement verbatim from
`RestrictedKAP.PIT.appA_3`. -/
theorem appA_3_proof :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (k : Type) [Field k] [Algebra (ZMod p) k]
          (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (n : ℕ) (P : G → Matrix (Fin n) (Fin n) k),
          (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ Pst : G → Matrix (Fin n) (Fin n) k,
              (∀ h, (Pst h).transpose = Pst h) ∧ (∀ h, Pst (-h) = - Pst h) ∧
              (𝔼 h : G, ((P h - Pst h).rank : ℝ)) ≤
                C * (lam ^ 3)⁻¹ *
                  𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ) ∧
              (𝔼 a : G, 𝔼 b : G, ((addDefect Pst a b).rank : ℝ)) ≤
                C₀ * lam * 𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ) := by
  obtain ⟨C, C', hC, hC', hcore⟩ := appA3_core
  refine ⟨4 * C, 4 * C', by positivity, by positivity, ?_⟩
  intro p _ hp k _ _ G _ _ _ n P hs ho lam hl0 hl1
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_algebra p hp k
  obtain ⟨F, hF1, hF2⟩ := hcore k G n P hs ho lam hl0 hl1
  obtain ⟨Pst, hPs, hPo, h1, h2'⟩ := step5_oddsym h2 P F hs ho
  have hm : meanTri P = 𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ) := rfl
  rw [hm] at hF1 hF2
  refine ⟨Pst, hPs, hPo, ?_, ?_⟩
  · calc _ ≤ _ := h1
      _ ≤ 4 * (C * (lam ^ 3)⁻¹ * 𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ)) := by
          linarith
      _ = _ := by ring
  · calc _ ≤ _ := h2'
      _ ≤ 4 * (C' * lam * 𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ)) := by
          have : (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) ≤
              C' * lam * 𝔼 a : G, 𝔼 b : G, ((P a + P b + P (-a - b)).rank : ℝ) := hF2
          linarith
      _ = _ := by ring


end A3Proof

/-! ## Lemma A.1 from Lemma A.3 -/

section A1Proof

variable {k : Type} [Field k]

theorem rank_blk1 {r c : ℕ} (B : Matrix (Fin r) (Fin c) k) :
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) B 0 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) k).rank ≤ B.rank := by
  have : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) B 0 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) k) =
      (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) k) (0 : Matrix (Fin c) (Fin r) k)) * B *
      (Matrix.fromCols (0 : Matrix (Fin c) (Fin r) k) (1 : Matrix (Fin c) (Fin c) k)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply]
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_blk2 {r c : ℕ} (B : Matrix (Fin c) (Fin r) k) :
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) 0 B 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) k).rank ≤ B.rank := by
  have : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) 0 B 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) k) =
      (Matrix.fromRows (0 : Matrix (Fin r) (Fin c) k) (1 : Matrix (Fin c) (Fin c) k)) * B *
      (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) k) (0 : Matrix (Fin r) (Fin c) k)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply]
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Embedding of an `r × c` matrix `B` as the symmetric block matrix `[[0, B], [Bᵀ, 0]]`. -/
def Phi {r c : ℕ} (B : Matrix (Fin r) (Fin c) k) : Matrix (Fin (r + c)) (Fin (r + c)) k :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 B B.transpose 0)

theorem Phi_add {r c : ℕ} (B B' : Matrix (Fin r) (Fin c) k) : Phi (B + B') = Phi B + Phi B' := by
  ext i j
  simp only [Phi, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with x | x <;> rcases y with y | y <;> simp

theorem Phi_symm {r c : ℕ} (B : Matrix (Fin r) (Fin c) k) : (Phi B).transpose = Phi B := by
  simp [Phi, Matrix.fromBlocks_transpose]

theorem Phi_submatrix {r c : ℕ} (B : Matrix (Fin r) (Fin c) k) :
    (Phi B).submatrix (Fin.castAdd c) (Fin.natAdd r) = B := by
  ext i j
  simp [Phi, Matrix.reindex_apply]

theorem Phi_rank {r c : ℕ} (B : Matrix (Fin r) (Fin c) k) : ((Phi B).rank : ℝ) ≤ 2 * B.rank := by
  have e : Phi B = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) B 0 0) +
      Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) 0 B.transpose 0) := by
    ext i j
    simp only [Phi, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
    generalize finSumFinEquiv.symm i = x
    generalize finSumFinEquiv.symm j = y
    rcases x with x | x <;> rcases y with y | y <;> simp
  rw [e]
  refine (rk_add_le _ _).trans ?_
  rw [Matrix.rank_reindex, Matrix.rank_reindex]
  have h1 : ((Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) B 0 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) k).rank : ℝ) ≤ B.rank := by exact_mod_cast rank_blk1 B
  have h2 : ((Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) k) 0 B.transpose 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) k).rank : ℝ) ≤ B.rank := by
    have := rank_blk2 B.transpose
    rw [Matrix.rank_transpose] at this
    exact_mod_cast this
  linarith

end A1Proof

section A1Iter

theorem rank_pos_of_ne {k : Type} [Field k] {m n : ℕ} (A : Matrix (Fin m) (Fin n) k) (h : A ≠ 0) :
    0 < A.rank := by
  rw [← Matrix.finrank_range_mulVecLin]
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Submodule.finrank_eq_zero] at h0
  apply h
  ext i j
  have hm : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨_, rfl⟩
  rw [h0] at hm
  have hm' : A.mulVec (Pi.single j 1) = 0 := by simpa using hm
  have := congrFun hm' i
  simpa using this

theorem exp2_ge_single {G : Type} [AddCommGroup G] [Fintype G] (f : G → G → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) (a0 b0 : G) :
    f a0 b0 / (Fintype.card G : ℝ) ^ 2 ≤ 𝔼 a : G, 𝔼 b : G, f a b := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.expect_eq_sum_div_card]
  have h1 : f a0 b0 ≤ ∑ b : G, f a0 b :=
    Finset.single_le_sum (fun b _ => hf a0 b) (Finset.mem_univ b0)
  have h2 : ∑ b : G, f a0 b ≤ ∑ a : G, ∑ b : G, f a b :=
    Finset.single_le_sum (f := fun a => ∑ b : G, f a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => hf a b)) (Finset.mem_univ a0)
  rw [← Finset.sum_div, div_div, ← sq]
  exact div_le_div_of_nonneg_right (h1.trans h2) (by positivity)

theorem defect_zero_of_small {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G]
    {m n : ℕ} (R : G → Matrix (Fin m) (Fin n) k)
    (h : (𝔼 a : G, 𝔼 b : G, ((addDefect R a b).rank : ℝ)) < ((Fintype.card G : ℝ) ^ 2)⁻¹) :
    ∀ a b, addDefect R a b = 0 := by
  intro a b
  by_contra hne
  have h1 : (1 : ℝ) ≤ ((addDefect R a b).rank : ℝ) := by
    exact_mod_cast rank_pos_of_ne _ hne
  have := exp2_ge_single (fun a b => ((addDefect R a b).rank : ℝ)) (fun _ _ => Nat.cast_nonneg _) a b
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    positivity
  have h2 : ((Fintype.card G : ℝ) ^ 2)⁻¹ ≤ ((addDefect R a b).rank : ℝ) / (Fintype.card G : ℝ) ^ 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right h1 hN.le
  linarith

end A1Iter

section A1Main

/-- Iterating the contraction `appA_3_proof`: odd symmetric families are close to additive ones. -/
theorem odd_to_linear :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (k : Type) [Field k] [Algebra (ZMod p) k]
          (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (n : ℕ) (Q : G → Matrix (Fin n) (Fin n) k),
          (∀ h, (Q h).transpose = Q h) → (∀ h, Q (-h) = - Q h) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin n) (Fin n) k,
            (𝔼 h : G, ((Q h - T h).rank : ℝ)) ≤
              C' * 𝔼 a : G, 𝔼 b : G, ((addDefect Q a b).rank : ℝ) := by
  obtain ⟨C, C₀, hC, hC₀, h3⟩ := appA_3_proof
  set lam : ℝ := min (1 / 2) (1 / (2 * C₀)) with hlam
  have hl0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hl1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCl : C₀ * lam ≤ 1 / 2 := by
    calc C₀ * lam ≤ C₀ * (1 / (2 * C₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le
      _ = 1 / 2 := by field_simp
  set K1 : ℝ := C * (lam ^ 3)⁻¹ with hK1
  have hK1pos : 0 < K1 := by positivity
  refine ⟨2 * K1, by positivity, ?_⟩
  intro p _ hp k _ _ G _ _ _ n Q hs ho
  set r0 : ℝ := 𝔼 a : G, 𝔼 b : G, ((addDefect Q a b).rank : ℝ) with hr0
  have hr0nn : 0 ≤ r0 := Finset.expect_nonneg (fun a _ => Finset.expect_nonneg
    (fun b _ => Nat.cast_nonneg _))
  have claim : ∀ m : ℕ, ∃ R : G → Matrix (Fin n) (Fin n) k,
      (∀ h, (R h).transpose = R h) ∧ (∀ h, R (-h) = - R h) ∧
      (𝔼 h : G, ((Q h - R h).rank : ℝ)) ≤ 2 * K1 * r0 * (1 - (1 / 2 : ℝ) ^ m) ∧
      (𝔼 a : G, 𝔼 b : G, ((addDefect R a b).rank : ℝ)) ≤ r0 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨Q, hs, ho, ?_, ?_⟩
      · simp
      · simp [hr0]
    | succ m ih =>
      obtain ⟨R, hRs, hRo, hR1, hR2⟩ := ih
      obtain ⟨Pst, hPs, hPo, e1, e2⟩ := h3 p hp k G n R hRs hRo lam hl0 hl1
      have hrR : (𝔼 a : G, 𝔼 b : G, ((R a + R b + R (-a - b)).rank : ℝ)) =
          𝔼 a : G, 𝔼 b : G, ((addDefect R a b).rank : ℝ) := by
        refine Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => ?_))
        have : -a - b = -(a + b) := by abel
        rw [this, hRo]
        simp [addDefect, sub_eq_add_neg]
      rw [hrR] at e1 e2
      set rR : ℝ := 𝔼 a : G, 𝔼 b : G, ((addDefect R a b).rank : ℝ) with hrRdef
      have hrRnn : 0 ≤ rR := Finset.expect_nonneg (fun a _ => Finset.expect_nonneg
        (fun b _ => Nat.cast_nonneg _))
      refine ⟨Pst, hPs, hPo, ?_, ?_⟩
      · have hpt : ∀ h, ((Q h - Pst h).rank : ℝ) ≤
            ((Q h - R h).rank : ℝ) + ((R h - Pst h).rank : ℝ) := by
          intro h
          have : Q h - Pst h = (Q h - R h) + (R h - Pst h) := by abel
          rw [this]; exact rk_add_le _ _
        calc (𝔼 h : G, ((Q h - Pst h).rank : ℝ))
            ≤ 𝔼 h : G, (((Q h - R h).rank : ℝ) + ((R h - Pst h).rank : ℝ)) := expect_le' hpt
          _ = (𝔼 h : G, ((Q h - R h).rank : ℝ)) + 𝔼 h : G, ((R h - Pst h).rank : ℝ) :=
              expect_add' _ _
          _ ≤ 2 * K1 * r0 * (1 - (1 / 2 : ℝ) ^ m) + K1 * rR := add_le_add hR1 e1
          _ ≤ 2 * K1 * r0 * (1 - (1 / 2 : ℝ) ^ m) + K1 * (r0 * (1 / 2 : ℝ) ^ m) := by
              have := mul_le_mul_of_nonneg_left hR2 hK1pos.le
              linarith
          _ = 2 * K1 * r0 * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by ring
      · calc (𝔼 a : G, 𝔼 b : G, ((addDefect Pst a b).rank : ℝ)) ≤ C₀ * lam * rR := e2
          _ ≤ (1 / 2) * rR := mul_le_mul_of_nonneg_right hCl hrRnn
          _ ≤ (1 / 2) * (r0 * (1 / 2 : ℝ) ^ m) := by linarith
          _ = r0 * (1 / 2 : ℝ) ^ (m + 1) := by ring
  -- choose `m` so that the defect is `< |G|⁻²`
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := ((Fintype.card G : ℝ) ^ 2)⁻¹ / (r0 + 1))
    (y := (1 / 2 : ℝ)) (by positivity) (by norm_num)
  obtain ⟨R, hRs, hRo, hR1, hR2⟩ := claim m
  have hsmall : (𝔼 a : G, 𝔼 b : G, ((addDefect R a b).rank : ℝ)) <
      ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
    refine lt_of_le_of_lt hR2 ?_
    have h1 : (1 / 2 : ℝ) ^ m * (r0 + 1) < ((Fintype.card G : ℝ) ^ 2)⁻¹ := by
      rw [lt_div_iff₀ (by positivity)] at hm
      exact hm
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  have hadd := defect_zero_of_small R hsmall
  let Radd : G →+ Matrix (Fin n) (Fin n) k :=
    AddMonoidHom.mk' R (fun a b => by
      have := hadd a b
      simp only [addDefect] at this
      exact (sub_eq_zero.1 this).symm)
  refine ⟨Radd.toZModLinearMap p, ?_⟩
  have hcoe : ∀ h, (Radd.toZModLinearMap p) h = R h := fun h => rfl
  simp_rw [hcoe]
  refine hR1.trans ?_
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  nlinarith [mul_nonneg hK1pos.le hr0nn]

end A1Main

section A1Final

/-- Symmetric (not necessarily odd) families: the odd part costs mean rank `2 r₀`
(`Q(h) + Q(-h) = δQ(h,z) + δQ(-h,h+z)`, pit26.txt line 1523). -/
theorem sym_to_linear :
    ∃ C'' : ℝ, 0 < C'' ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (k : Type) [Field k] [Algebra (ZMod p) k]
          (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (n : ℕ) (Q : G → Matrix (Fin n) (Fin n) k),
          (∀ h, (Q h).transpose = Q h) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin n) (Fin n) k,
            (𝔼 h : G, ((Q h - T h).rank : ℝ)) ≤
              C'' * 𝔼 a : G, 𝔼 b : G, ((addDefect Q a b).rank : ℝ) := by
  obtain ⟨C', hC', hodd⟩ := odd_to_linear
  refine ⟨2 + 2 * C', by positivity, ?_⟩
  intro p _ hp k _ _ G _ _ _ n Q hs
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_algebra p hp k
  set r0 : ℝ := 𝔼 a : G, 𝔼 b : G, ((addDefect Q a b).rank : ℝ) with hr0
  have hr0nn : 0 ≤ r0 := Finset.expect_nonneg (fun a _ => Finset.expect_nonneg
    (fun b _ => Nat.cast_nonneg _))
  obtain ⟨T, hT⟩ := hodd p hp k G n (oddp Q) (oddp_symm Q hs) (oddp_neg Q)
  -- distance between `Q` and its odd part
  have hd1 : (𝔼 h : G, ((Q h - oddp Q h).rank : ℝ)) ≤ 2 * r0 := by
    have hpt : ∀ h, ((Q h - oddp Q h).rank : ℝ) ≤
        𝔼 z : G, (((addDefect Q h z).rank : ℝ) + ((addDefect Q (-h) (h + z)).rank : ℝ)) := by
      intro h
      have e1 : Q h - oddp Q h = (2 : k)⁻¹ • (Q h + Q (-h)) := by
        simp only [oddp]
        match_scalars <;> field_simp <;> ring
      have e2 : ∀ z, Q h + Q (-h) = addDefect Q h z + addDefect Q (-h) (h + z) := by
        intro z
        simp only [addDefect, neg_add_cancel_left]
        abel
      rw [e1, rank_smul_of_ne (inv_ne_zero h2)]
      calc ((Q h + Q (-h)).rank : ℝ)
          = 𝔼 _z : G, ((Q h + Q (-h)).rank : ℝ) := (Fintype.expect_const _).symm
        _ ≤ _ := expect_le' (fun z => by rw [e2 z]; exact rk_add_le _ _)
    calc (𝔼 h : G, ((Q h - oddp Q h).rank : ℝ))
        ≤ 𝔼 h : G, 𝔼 z : G, (((addDefect Q h z).rank : ℝ) +
            ((addDefect Q (-h) (h + z)).rank : ℝ)) := expect_le' hpt
      _ = (𝔼 h : G, 𝔼 z : G, ((addDefect Q h z).rank : ℝ)) +
            𝔼 h : G, 𝔼 z : G, ((addDefect Q (-h) (h + z)).rank : ℝ) := by
          rw [← expect_add']
          exact Finset.expect_congr rfl (fun h _ => expect_add' _ _)
      _ = r0 + r0 := by
          congr 1
          have : ∀ h : G, (𝔼 z : G, ((addDefect Q (-h) (h + z)).rank : ℝ)) =
              𝔼 z : G, ((addDefect Q (-h) z).rank : ℝ) :=
            fun h => expect_add_left' h (fun z => ((addDefect Q (-h) z).rank : ℝ))
          simp_rw [this]
          exact expect_neg' (fun h => 𝔼 z : G, ((addDefect Q h z).rank : ℝ))
      _ = 2 * r0 := by ring
  have hd2 : (𝔼 a : G, 𝔼 b : G, ((addDefect (oddp Q) a b).rank : ℝ)) ≤ 2 * r0 := by
    have hpt : ∀ a b, ((addDefect (oddp Q) a b).rank : ℝ) ≤
        ((addDefect Q a b).rank : ℝ) + ((addDefect Q (-a) (-b)).rank : ℝ) := by
      intro a b
      rw [oddp_defect_delta, rank_smul_of_ne (inv_ne_zero h2)]
      exact rk_sub_le _ _
    calc (𝔼 a : G, 𝔼 b : G, ((addDefect (oddp Q) a b).rank : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, (((addDefect Q a b).rank : ℝ) + ((addDefect Q (-a) (-b)).rank : ℝ)) :=
          Finset.expect_le_expect (fun a _ => expect_le' (hpt a))
      _ = r0 + 𝔼 a : G, 𝔼 b : G, ((addDefect Q (-a) (-b)).rank : ℝ) := by
          rw [← expect_add']
          exact Finset.expect_congr rfl (fun a _ => expect_add' _ _)
      _ = 2 * r0 := by
          rw [expect2_neg (fun a b => ((addDefect Q a b).rank : ℝ))]; ring
  refine ⟨T, ?_⟩
  have hpt : ∀ h, ((Q h - T h).rank : ℝ) ≤
      ((Q h - oddp Q h).rank : ℝ) + ((oddp Q h - T h).rank : ℝ) := by
    intro h
    have : Q h - T h = (Q h - oddp Q h) + (oddp Q h - T h) := by abel
    rw [this]; exact rk_add_le _ _
  calc (𝔼 h : G, ((Q h - T h).rank : ℝ))
      ≤ 𝔼 h : G, (((Q h - oddp Q h).rank : ℝ) + ((oddp Q h - T h).rank : ℝ)) := expect_le' hpt
    _ = (𝔼 h : G, ((Q h - oddp Q h).rank : ℝ)) + 𝔼 h : G, ((oddp Q h - T h).rank : ℝ) :=
        expect_add' _ _
    _ ≤ 2 * r0 + C' * (2 * r0) := by
        refine add_le_add hd1 (hT.trans ?_)
        exact mul_le_mul_of_nonneg_left hd2 hC'.le
    _ = (2 + 2 * C') * r0 := by ring

/-- **Lemma A.1**, proved from `appA_3_proof` (iterated contraction, symmetrization, block
embedding).  Statement verbatim from `RestrictedKAP.PIT.appA_1`. -/
theorem appA_1_proof :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (k : Type) [Field k] [Algebra (ZMod p) k]
          (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) k),
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) k,
            (𝔼 h : G, ((P h - T h).rank : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((addDefect P a b).rank : ℝ) := by
  obtain ⟨C'', hC'', hsym⟩ := sym_to_linear
  refine ⟨2 * C'', by positivity, ?_⟩
  intro p _ hp k _ _ G _ _ _ r c P
  obtain ⟨T, hT⟩ := hsym p hp k G (r + c) (fun h => Phi (P h)) (fun h => Phi_symm (P h))
  -- restriction to the off-diagonal block
  let Ψ : Matrix (Fin (r + c)) (Fin (r + c)) k →ₗ[ZMod p] Matrix (Fin r) (Fin c) k :=
    { toFun := fun M => M.submatrix (Fin.castAdd c) (Fin.natAdd r)
      map_add' := fun M N => by ext i j; simp
      map_smul' := fun a M => by ext i j; simp }
  refine ⟨Ψ.comp T, ?_⟩
  have hpt : ∀ h, ((P h - (Ψ.comp T) h).rank : ℝ) ≤ ((Phi (P h) - T h).rank : ℝ) := by
    intro h
    have : P h - (Ψ.comp T) h = (Phi (P h) - T h).submatrix (Fin.castAdd c) (Fin.natAdd r) := by
      ext i j
      have e := congrFun (congrFun (Phi_submatrix (P h)) i) j
      simp only [Matrix.submatrix_apply] at e
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, LinearMap.comp_apply, e.symm]
      rfl
    rw [this]
    have := Matrix.rank_submatrix_le (Phi (P h) - T h) (Fin.castAdd c) (Fin.natAdd r)
    exact_mod_cast this
  have hdef : ∀ a b, addDefect (fun h => Phi (P h)) a b = Phi (addDefect P a b) := by
    intro a b
    let Φh : Matrix (Fin r) (Fin c) k →+ Matrix (Fin (r + c)) (Fin (r + c)) k :=
      AddMonoidHom.mk' Phi Phi_add
    show addDefect (fun h => Φh (P h)) a b = Φh (addDefect P a b)
    simp [addDefect, map_add, map_sub]
  calc (𝔼 h : G, ((P h - (Ψ.comp T) h).rank : ℝ))
      ≤ 𝔼 h : G, ((Phi (P h) - T h).rank : ℝ) := expect_le' hpt
    _ ≤ C'' * 𝔼 a : G, 𝔼 b : G, ((addDefect (fun h => Phi (P h)) a b).rank : ℝ) := hT
    _ ≤ C'' * (2 * 𝔼 a : G, 𝔼 b : G, ((addDefect P a b).rank : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC''.le
        have : (𝔼 a : G, 𝔼 b : G, ((addDefect (fun h => Phi (P h)) a b).rank : ℝ)) ≤
            𝔼 a : G, 𝔼 b : G, (2 * ((addDefect P a b).rank : ℝ)) :=
          Finset.expect_le_expect (fun a _ => expect_le' (fun b => by
            rw [hdef]; exact Phi_rank _))
        simp_rw [← Finset.mul_expect] at this
        exact this
    _ = _ := by ring


end A1Final

end RestrictedKAP.PIT.AppASteps
