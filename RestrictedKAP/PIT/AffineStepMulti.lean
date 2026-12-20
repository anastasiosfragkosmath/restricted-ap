module

public import RestrictedKAP.PIT.MatrixStabilityFinal
public import RestrictedKAP.PIT.AffineFitSteps

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace RestrictedKAP.PIT.AffineSteps.Multi

open RestrictedKAP.PIT RestrictedKAP.PIT.AffineSteps
open Classical

set_option linter.unusedSectionVars false

section Core

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {U : Fin d → Type} [∀ i, AddCommGroup (U i)]
  [∀ i, Module (ZMod p) (U i)] [∀ i, Fintype (U i)]

abbrev Mat (p r c : ℕ) := Matrix (Fin r) (Fin c) (ZMod p)

def LinIn {r c : ℕ} (j : Fin d) (N : (∀ i, U i) → Mat p r c) : Prop :=
  (∀ u x y, N (Function.update u j (x + y)) = N (Function.update u j x) + N (Function.update u j y)) ∧
  ∀ u (a : ZMod p) x, N (Function.update u j (a • x)) = a • N (Function.update u j x)

def defect {r c : ℕ} (k : Fin d) (N : (∀ i, U i) → Mat p r c) : ℝ :=
  𝔼 u : (∀ i, U i), 𝔼 x : U k,
    (Matrix.rank (N u + N (Function.update u k x) - N (Function.update u k (u k + x))) : ℝ)

abbrev SideTy (U : Fin d → Type) (k : Fin d) : Type :=
  ∀ j : Fin k.val, U (Fin.castLE k.isLt.le j)

def side (k : Fin d) (u : ∀ i, U i) : SideTy U k := fun j => u (Fin.castLE k.isLt.le j)

def comb (k : Fin d) (a : U k) (s : SideTy U k) (w : ∀ i, U i) : ∀ i, U i :=
  Function.update (fun i => if h : i.val < k.val then s ⟨i.val, h⟩ else w i) k a

def nrm (k : Fin d) (u : ∀ i, U i) : ∀ i, U i := fun i => if k.val < i.val then u i else 0

theorem comb_k (k : Fin d) (a : U k) (s : SideTy U k) (w : ∀ i, U i) : comb k a s w k = a := by
  simp [comb]

theorem comb_side (k : Fin d) (a : U k) (s : SideTy U k) (w : ∀ i, U i) :
    side k (comb k a s w) = s := by
  funext j
  have h1 : Fin.castLE k.isLt.le j ≠ k := by
    intro h; have h2 := congrArg Fin.val h; have := j.isLt; simp at h2; omega
  have hj : Fin.castLE k.isLt.le j < k := j.isLt
  simp [side, comb, Function.update_of_ne h1, hj]

theorem comb_comb (k : Fin d) (a a' : U k) (s s' : SideTy U k) (w : ∀ i, U i) :
    comb k a' s' (comb k a s w) = comb k a' s' w := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [comb]
  · by_cases h : i < k
    · simp [comb, Function.update_of_ne hi, h]
    · simp [comb, Function.update_of_ne hi, h]

theorem comb_self (k : Fin d) (w : ∀ i, U i) : comb k (w k) (side k w) w = w := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [comb]
  · by_cases h : i < k
    · simp [comb, Function.update_of_ne hi, h, side]
    · simp [comb, Function.update_of_ne hi, h]

theorem update_comb (k : Fin d) (a x : U k) (s : SideTy U k) (w : ∀ i, U i) :
    Function.update (comb k a s w) k x = comb k x s w := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [comb]
  · simp [comb, Function.update_of_ne hi]

theorem comb_update (k : Fin d) (a : U k) (j : Fin k.val) (x : U (Fin.castLE k.isLt.le j))
    (s : SideTy U k) (w : ∀ i, U i) :
    comb k a (Function.update s j x) w = Function.update (comb k a s w) (Fin.castLE k.isLt.le j) x := by
  funext i
  by_cases hi : i = k
  · subst hi
    have h1 : Fin.castLE i.isLt.le j ≠ i := by
      intro h; have h2 := congrArg Fin.val h; have := j.isLt; simp at h2; omega
    simp [comb, Function.update_of_ne h1, Function.update_of_ne h1.symm]
  · by_cases h : i < k
    · by_cases hij : i = Fin.castLE k.isLt.le j
      · subst hij
        simp [comb, Function.update_of_ne hi, h]
      · have : (⟨i.val, h⟩ : Fin k.val) ≠ j := by
          intro h'; apply hij; ext; simpa using congrArg Fin.val h'
        simp [comb, Function.update_of_ne hi, h, Function.update_of_ne hij, Function.update_of_ne this]
    · have hij : i ≠ Fin.castLE k.isLt.le j := by
        intro h'; apply h; subst h'; exact j.isLt
      simp [comb, Function.update_of_ne hi, h, Function.update_of_ne hij]

theorem expect_comb (k : Fin d) (F : (∀ i, U i) → ℝ) :
    𝔼 w : (∀ i, U i), 𝔼 a : U k, 𝔼 s : SideTy U k, F (comb k a s w) = 𝔼 u : (∀ i, U i), F u := by
  let θ : ((∀ i, U i) × (U k × SideTy U k)) ≃ ((∀ i, U i) × (U k × SideTy U k)) :=
    { toFun := fun x => (comb k x.2.1 x.2.2 x.1, (x.1 k, side k x.1))
      invFun := fun x => (comb k x.2.1 x.2.2 x.1, (x.1 k, side k x.1))
      left_inv := fun x => by
        simp [comb_comb, comb_self, comb_k, comb_side]
      right_inv := fun x => by
        simp [comb_comb, comb_self, comb_k, comb_side] }
  have h1 : 𝔼 x : (∀ i, U i) × (U k × SideTy U k), F (comb k x.2.1 x.2.2 x.1)
      = 𝔼 w : (∀ i, U i), 𝔼 a : U k, 𝔼 s : SideTy U k, F (comb k a s w) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun w _ => ?_
    rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [← h1, Fintype.expect_equiv θ (fun x => F (comb k x.2.1 x.2.2 x.1)) (fun x => F x.1)
    (fun x => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp

theorem rk_add {r c : ℕ} (A B : Mat p r c) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin A,
    ← Matrix.finrank_range_mulVecLin B]
  have h : (A + B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rk_sub {r c : ℕ} (A B : Mat p r c) : (A - B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin A,
    ← Matrix.finrank_range_mulVecLin B]
  have h : (A - B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rintro _ ⟨x, rfl⟩
    have : (A - B).mulVecLin x = A.mulVecLin x - B.mulVecLin x := by
      simp [Matrix.sub_mulVec]
    rw [this]
    exact Submodule.sub_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem expect_upd (k : Fin d) (f : (∀ i, U i) → ℝ) :
    𝔼 u : (∀ i, U i), 𝔼 x : U k, f (Function.update u k x) = 𝔼 u : (∀ i, U i), f u := by
  let e : ((∀ i, U i) × U k) ≃ ((∀ i, U i) × U k) :=
    { toFun := fun z => (Function.update z.1 k z.2, z.1 k)
      invFun := fun z => (Function.update z.1 k z.2, z.1 k)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have h1 : 𝔼 z : (∀ i, U i) × U k, f (Function.update z.1 k z.2)
      = 𝔼 u : (∀ i, U i), 𝔼 x : U k, f (Function.update u k x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [← h1, Fintype.expect_equiv e (fun z => f (Function.update z.1 k z.2)) (fun z => f z.1)
    (fun x => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp

theorem expect_upd_add (k : Fin d) (f : (∀ i, U i) → ℝ) :
    𝔼 u : (∀ i, U i), 𝔼 x : U k, f (Function.update u k (u k + x)) = 𝔼 u : (∀ i, U i), f u := by
  rw [← expect_upd k f]
  refine Finset.expect_congr rfl fun u _ => ?_
  exact Fintype.expect_equiv (Equiv.addLeft (u k)) _ (fun x => f (Function.update u k x))
    (fun x => rfl)

theorem defect_le {r c : ℕ} (k : Fin d) (C N : (∀ i, U i) → Mat p r c) :
    defect k N ≤ defect k C + 3 * 𝔼 u : (∀ i, U i), (Matrix.rank (C u - N u) : ℝ) := by
  have hpt : ∀ u (x : U k),
      (Matrix.rank (N u + N (Function.update u k x) - N (Function.update u k (u k + x))) : ℝ) ≤
      (Matrix.rank (C u + C (Function.update u k x) - C (Function.update u k (u k + x))) : ℝ) +
        (Matrix.rank (C u - N u) : ℝ) + (Matrix.rank (C (Function.update u k x) - N (Function.update u k x)) : ℝ)
        + (Matrix.rank (C (Function.update u k (u k + x)) - N (Function.update u k (u k + x))) : ℝ) := by
    intro u x
    have e : N u + N (Function.update u k x) - N (Function.update u k (u k + x)) =
        (C u + C (Function.update u k x) - C (Function.update u k (u k + x)) - (C u - N u)
          - (C (Function.update u k x) - N (Function.update u k x)))
        + (C (Function.update u k (u k + x)) - N (Function.update u k (u k + x))) := by abel
    rw [e]
    have h1 := rk_add (C u + C (Function.update u k x) - C (Function.update u k (u k + x)) - (C u - N u)
          - (C (Function.update u k x) - N (Function.update u k x)))
        (C (Function.update u k (u k + x)) - N (Function.update u k (u k + x)))
    have h2 := rk_sub (C u + C (Function.update u k x) - C (Function.update u k (u k + x)) - (C u - N u))
          (C (Function.update u k x) - N (Function.update u k x))
    have h3 := rk_sub (C u + C (Function.update u k x) - C (Function.update u k (u k + x)))
          (C u - N u)
    exact_mod_cast (h1.trans (Nat.add_le_add_right (h2.trans (Nat.add_le_add_right h3 _)) _))
  calc defect k N ≤ 𝔼 u : (∀ i, U i), 𝔼 x : U k,
        ((Matrix.rank (C u + C (Function.update u k x) - C (Function.update u k (u k + x))) : ℝ) +
        (Matrix.rank (C u - N u) : ℝ) + (Matrix.rank (C (Function.update u k x) - N (Function.update u k x)) : ℝ)
        + (Matrix.rank (C (Function.update u k (u k + x)) - N (Function.update u k (u k + x))) : ℝ)) :=
        Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun x _ => hpt u x
    _ = _ := by
      simp only [Finset.expect_add_distrib]
      rw [expect_upd k (fun u => (Matrix.rank (C u - N u) : ℝ)),
        expect_upd_add k (fun u => (Matrix.rank (C u - N u) : ℝ))]
      simp only [Finset.expect_const Finset.univ_nonempty]
      unfold defect
      ring

theorem nrm_comb (k : Fin d) (a : U k) (s : SideTy U k) (w : ∀ i, U i) :
    nrm k (comb k a s w) = nrm k w := by
  funext i
  by_cases h : k.val < i.val
  · have hi : i ≠ k := fun h' => by subst h'; omega
    have h2 : ¬ i < k := fun h' => by have : i.val < k.val := h'; omega
    have h' : k < i := h
    simp [nrm, comb, Function.update_of_ne hi, h', h2]
  · simp [nrm, h]

theorem comb_nrm (k : Fin d) (a : U k) (s : SideTy U k) (w : ∀ i, U i) :
    comb k a s (nrm k w) = comb k a s w := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [comb]
  · by_cases h : i < k
    · simp [comb, Function.update_of_ne hi, h]
    · have h2 : ¬ i.val < k.val := fun h' => h h'
      by_cases h3 : k.val < i.val
      · have h3' : k < i := h3
        simp [comb, Function.update_of_ne hi, h, nrm, h3']
      · exfalso; apply hi; ext; omega

theorem nrm_update_le (k j : Fin d) (hj : j.val ≤ k.val) (u : ∀ i, U i) (z : U j) :
    nrm k (Function.update u j z) = nrm k u := by
  funext i
  by_cases hi : i = j
  · subst hi
    have : ¬ k.val < i.val := by omega
    simp [nrm, this]
  · simp [nrm, Function.update_of_ne hi]

theorem side_update_k (k : Fin d) (u : ∀ i, U i) (z : U k) :
    side k (Function.update u k z) = side k u := by
  funext j
  have h1 : Fin.castLE k.isLt.le j ≠ k := by
    intro h; have h2 := congrArg Fin.val h; have := j.isLt; simp at h2; omega
  simp [side, Function.update_of_ne h1]

theorem side_update_lt (k j : Fin d) (hj : j.val < k.val) (u : ∀ i, U i) (z : U j) :
    side k (Function.update u j z) = Function.update (side k u) ⟨j.val, hj⟩ z := by
  funext i
  by_cases hi : i = ⟨j.val, hj⟩
  · subst hi
    simp [side]
  · have : Fin.castLE k.isLt.le i ≠ j := by
      intro h; apply hi; ext; simpa using congrArg Fin.val h
    simp [side, Function.update_of_ne hi, Function.update_of_ne this]

theorem step (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (k : Fin d) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ (U : Fin d → Type) [∀ i, AddCommGroup (U i)]
      [∀ i, Module (ZMod p) (U i)] [∀ i, Fintype (U i)] (r c : ℕ) (N : (∀ i, U i) → Mat p r c),
      (∀ j : Fin d, j < k → LinIn j N) →
      ∃ N' : (∀ i, U i) → Mat p r c, (∀ j : Fin d, j ≤ k → LinIn j N') ∧
        (𝔼 u : (∀ i, U i), (Matrix.rank (N u - N' u) : ℝ)) ≤ Ck * defect k N := by
  obtain ⟨Ck, hCk, hstab⟩ := matrix_stability p hp k.val
  refine ⟨Ck, hCk, ?_⟩
  intro U _ _ _ r c N hN
  let Mw : (∀ i, U i) → U k →
      MultilinearMap (RingHom.id (ZMod p)) (fun j : Fin k.val => U (Fin.castLE k.isLt.le j))
        (Mat p r c) := fun w a =>
    { toFun := fun s => N (comb k a s w)
      map_update_add' := by
        intro inst s j x y
        obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
        simp only [comb_update]
        exact (hN _ (show Fin.castLE k.isLt.le j < k from j.isLt)).1 _ x y
      map_update_smul' := by
        intro inst s j a' x
        obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
        simp only [comb_update]
        exact (hN _ (show Fin.castLE k.isLt.le j < k from j.isLt)).2 _ a' x }
  have hL := fun w => hstab (U k) (fun j : Fin k.val => U (Fin.castLE k.isLt.le j)) r c (Mw w)
  choose Lf hLf using hL
  refine ⟨fun u => Lf (nrm k u) (u k) (side k u), ?_, ?_⟩
  · intro j hj
    rcases hj.lt_or_eq with hjk | rfl
    · have hj' : j.val < k.val := hjk
      refine ⟨fun u x y => ?_, fun u a x => ?_⟩
      · simp only [nrm_update_le k j hj'.le, Function.update_of_ne hjk.ne', side_update_lt k j hj']
        exact (Lf _ (u k)).map_update_add (side k u) ⟨j.val, hj'⟩ x y
      · simp only [nrm_update_le k j hj'.le, Function.update_of_ne hjk.ne', side_update_lt k j hj']
        exact (Lf _ (u k)).map_update_smul (side k u) ⟨j.val, hj'⟩ a x
    · refine ⟨fun u x y => ?_, fun u a x => ?_⟩
      · simp only [nrm_update_le j j le_rfl, Function.update_self, side_update_k, map_add,
          add_apply]
      · simp only [nrm_update_le j j le_rfl, Function.update_self, side_update_k, map_smul,
          smul_apply]
  · have hb1 : 𝔼 u : (∀ i, U i), (Matrix.rank (N u - Lf (nrm k u) (u k) (side k u)) : ℝ) =
        𝔼 w : (∀ i, U i), 𝔼 a : U k, 𝔼 s : SideTy U k,
          (Matrix.rank (Mw (nrm k w) a s - Lf (nrm k w) a s) : ℝ) := by
      rw [← expect_comb k (fun u => (Matrix.rank (N u - Lf (nrm k u) (u k) (side k u)) : ℝ))]
      refine Finset.expect_congr rfl fun w _ => Finset.expect_congr rfl fun a _ =>
        Finset.expect_congr rfl fun s _ => ?_
      simp only [comb_k, comb_side, nrm_comb]
      show (Matrix.rank (N (comb k a s w) - _) : ℝ) = (Matrix.rank (N (comb k a s (nrm k w)) - _) : ℝ)
      rw [comb_nrm]
    have hb2 : defect k N = 𝔼 w : (∀ i, U i), 𝔼 a : U k, 𝔼 b : U k, 𝔼 s : SideTy U k,
        (Matrix.rank (Mw (nrm k w) a s + Mw (nrm k w) b s - Mw (nrm k w) (a + b) s) : ℝ) := by
      unfold defect
      rw [← expect_comb k (fun u => 𝔼 x : U k,
        (Matrix.rank (N u + N (Function.update u k x) - N (Function.update u k (u k + x))) : ℝ))]
      refine Finset.expect_congr rfl fun w _ => Finset.expect_congr rfl fun a _ => ?_
      simp only [comb_k, update_comb]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun b _ => Finset.expect_congr rfl fun s _ => ?_
      show _ = (Matrix.rank (N (comb k a s (nrm k w)) + N (comb k b s (nrm k w)) -
        N (comb k (a + b) s (nrm k w))) : ℝ)
      simp only [comb_nrm]
    calc _ = 𝔼 w : (∀ i, U i), 𝔼 a : U k, 𝔼 s : SideTy U k,
          (Matrix.rank (Mw (nrm k w) a s - Lf (nrm k w) a s) : ℝ) := hb1
      _ ≤ 𝔼 w : (∀ i, U i), Ck * 𝔼 a : U k, 𝔼 b : U k, 𝔼 s : SideTy U k,
          (Matrix.rank (Mw (nrm k w) a s + Mw (nrm k w) b s - Mw (nrm k w) (a + b) s) : ℝ) :=
        Finset.expect_le_expect fun w _ => hLf (nrm k w)
      _ = Ck * defect k N := by rw [← Finset.mul_expect, hb2]

theorem defect_nonneg {r c : ℕ} (k : Fin d) (N : (∀ i, U i) → Mat p r c) : 0 ≤ defect k N :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

theorem core_aux (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) :
    ∀ m : ℕ, m ≤ d → ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Fin d → Type) [∀ i, AddCommGroup (U i)]
      [∀ i, Module (ZMod p) (U i)] [∀ i, Fintype (U i)] (r c : ℕ) (C : (∀ i, U i) → Mat p r c),
      ∃ N : (∀ i, U i) → Mat p r c, (∀ j : Fin d, j.val < m → LinIn j N) ∧
        (𝔼 u : (∀ i, U i), (Matrix.rank (C u - N u) : ℝ)) ≤ K * ∑ i : Fin d, defect i C := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨0, le_rfl, fun U _ _ _ r c C => ⟨C, fun j hj => absurd hj (by omega), ?_⟩⟩
    simp
  | succ m ih =>
    intro hm
    obtain ⟨K, hK0, hK⟩ := ih (by omega)
    obtain ⟨Ck, hCk, hstep⟩ := step p hp d ⟨m, by omega⟩
    refine ⟨(1 + 3 * Ck) * K + Ck, by positivity, fun U _ _ _ r c C => ?_⟩
    obtain ⟨N, hNlin, hNb⟩ := hK U r c C
    obtain ⟨N', hN'lin, hN'b⟩ := hstep U r c N (fun j hj => hNlin j hj)
    refine ⟨N', fun j hj => hN'lin j (by show j.val ≤ m; omega), ?_⟩
    set S := ∑ i : Fin d, defect i C with hS
    have hk : defect ⟨m, by omega⟩ C ≤ S :=
      Finset.single_le_sum (f := fun i => defect i C) (fun i _ => defect_nonneg i C)
        (Finset.mem_univ _)
    have hdef := defect_le (⟨m, by omega⟩ : Fin d) C N
    have h1 : (𝔼 u : (∀ i, U i), (Matrix.rank (C u - N' u) : ℝ)) ≤
        (𝔼 u : (∀ i, U i), (Matrix.rank (C u - N u) : ℝ)) +
          𝔼 u : (∀ i, U i), (Matrix.rank (N u - N' u) : ℝ) := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_le_expect fun u _ => ?_
      have e : C u - N' u = (C u - N u) + (N u - N' u) := by abel
      rw [e]
      exact_mod_cast rk_add _ _
    have := mul_le_mul_of_nonneg_left hNb (by positivity : (0:ℝ) ≤ 1 + 3 * Ck)
    have := mul_le_mul_of_nonneg_left hk hCk.le
    have := mul_le_mul_of_nonneg_left hdef hCk.le
    nlinarith

theorem core (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Fin d → Type) [∀ i, AddCommGroup (U i)]
      [∀ i, Module (ZMod p) (U i)] [∀ i, Fintype (U i)] (r c : ℕ) (C : (∀ i, U i) → Mat p r c),
      ∃ A : MultilinearMap (RingHom.id (ZMod p)) U (Mat p r c),
        (𝔼 u : (∀ i, U i), (Matrix.rank (C u - A u) : ℝ)) ≤ K * ∑ i : Fin d, defect i C := by
  obtain ⟨K, hK0, hK⟩ := core_aux p hp d d le_rfl
  refine ⟨K, hK0, fun U _ _ _ r c C => ?_⟩
  obtain ⟨N, hN, hb⟩ := hK U r c C
  refine ⟨{ toFun := N
            map_update_add' := ?_
            map_update_smul' := ?_ }, hb⟩
  · intro inst u j x y
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    exact (hN j j.isLt).1 u x y
  · intro inst u j a x
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    exact (hN j j.isLt).2 u a x

theorem multilinearize_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ (U : Fin d → Type) [∀ i, AddCommGroup (U i)]
      [∀ i, Module (ZMod p) (U i)] [∀ i, Fintype (U i)]
      (X Y : Type) [AddCommGroup X] [Module (ZMod p) X] [Finite X]
      [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y]
      (C : (∀ i, U i) → (X →ₗ[ZMod p] Y)),
      ∃ A : MultilinearMap (RingHom.id (ZMod p)) U (X →ₗ[ZMod p] Y),
        (𝔼 u : (∀ i, U i), (lrank (C u - A u) : ℝ)) ≤
          K1 * ∑ i : Fin d, 𝔼 u : (∀ i, U i), 𝔼 x : U i,
            (lrank (C u + C (Function.update u i x) - C (Function.update u i (u i + x))) : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := core p hp d
  refine ⟨K + 1, by linarith, fun U _ _ _ X Y _ _ _ _ _ _ C => ?_⟩
  have : Module.Finite (ZMod p) X := Module.Finite.of_finite
  have : Module.Finite (ZMod p) Y := Module.Finite.of_finite
  let bX := Module.finBasis (ZMod p) X
  let bY := Module.finBasis (ZMod p) Y
  let e := LinearMap.toMatrix bX bY
  have hr : ∀ f : X →ₗ[ZMod p] Y, Matrix.rank (e f) = lrank f := by
    intro f
    rw [Matrix.rank_eq_finrank_range_toLin (e f) bY bX]
    show Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin bX bY (LinearMap.toMatrix bX bY f))) = _
    rw [Matrix.toLin_toMatrix]
  obtain ⟨A', hA'⟩ := hK U _ _ (fun u => e (C u))
  refine ⟨(e.symm : _ →ₗ[ZMod p] _).compMultilinearMap A', ?_⟩
  have h1 : ∀ u, lrank (C u - (e.symm : _ →ₗ[ZMod p] _).compMultilinearMap A' u) =
      Matrix.rank (e (C u) - A' u) := by
    intro u
    rw [← hr]
    simp
  have h2 : ∀ i : Fin d, defect i (fun u => e (C u)) =
      𝔼 u : (∀ i, U i), 𝔼 x : U i,
        (lrank (C u + C (Function.update u i x) - C (Function.update u i (u i + x))) : ℝ) := by
    intro i
    unfold defect
    refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun x _ => ?_
    rw [← hr]
    simp
  simp only [h1, ← h2]
  have hnn : 0 ≤ ∑ i : Fin d, defect i (fun u => e (C u)) :=
    Finset.sum_nonneg fun i _ => defect_nonneg i _
  nlinarith

end Core



end RestrictedKAP.PIT.AffineSteps.Multi
