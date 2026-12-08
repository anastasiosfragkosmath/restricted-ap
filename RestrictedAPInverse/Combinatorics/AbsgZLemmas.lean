module

public import RestrictedAPInverse.Combinatorics.AbsgB
public import RestrictedAPInverse.Quadruples.AbsgZ

/-!
# Lemmas on the collections `𝒵_ℓ` (`RestrictedAPInverse.absgZ`)

[QPU4genab]'s recursive definition of `𝒵_ℓ^{(a_{[ℓ]})}` (arXiv:2601.01682/genu4.tex L1356-L1368) is the
definition `absgZ`, index by index (Lean indices are `0`-based, `absgZ A Q ℓ a` is `𝒵_{ℓ+1}`);
no local variant is needed.

* `absgZ_mono`: `𝒵_ℓ` is monotone in the ambient set `A`.
* `absgZ_sum`: every `y ∈ 𝒵_ℓ^{(a)}` satisfies the alternating sum identity (for `ℓ = 1` it follows from additivity).
* `card_fibre_absgZ_last`, `card_fibre_absgZ_zero_first`: fibre bounds over the last (resp. first) entry.
* `Phi`, `Phi_mem`: the tuple `(y_1, …, y_{3ℓ-1}, y_{3ℓ} + t, z_1 + t, z_2, z_3)` of [QPU4genab] L1389-L1397 lies in
  `𝒵_{ℓ+1}^{(a_{[ℓ+1]})}`, for `y ∈ 𝒵_ℓ^{(a_{[ℓ]})}`, `z ∈ 𝒵_1^{(a_{ℓ+1})}` and a quadruple
  `(y_{3ℓ} + t, y_{3ℓ}, z_1 + t, z_1)` of `𝒬₃₆` (the membership claim in the induction on `ℓ`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace RestrictedAPInverse.Combinatorics

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma sum_signed_split2 (m : ℕ) (y : Fin (m + 2) → G) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i.val + 1) • y i =
      ∑ i : Fin m, (-1 : ℤ) ^ (i.val + 1) • y (Fin.castSucc (Fin.castSucc i)) +
        (-1 : ℤ) ^ (m + 1) • y (Fin.castSucc (Fin.last m)) + (-1 : ℤ) ^ (m + 2) • y (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp

lemma sum_signed_split4 (m : ℕ) (y : Fin (m + 4) → G) :
    ∑ i : Fin (m + 4), (-1 : ℤ) ^ (i.val + 1) • y i =
      ∑ i : Fin m, (-1 : ℤ) ^ (i.val + 1) • y (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) +
        (-1 : ℤ) ^ (m + 1) • y (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last m)))) +
        (-1 : ℤ) ^ (m + 2) • y (Fin.castSucc (Fin.castSucc (Fin.last (m + 1)))) +
        (-1 : ℤ) ^ (m + 3) • y (Fin.castSucc (Fin.last (m + 2))) +
        (-1 : ℤ) ^ (m + 4) • y (Fin.last (m + 3)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp

lemma neg_one_zsmul_inj (k : ℕ) {x x' : G} (h : (-1 : ℤ) ^ k • x = (-1 : ℤ) ^ k • x') : x = x' := by
  have := congrArg (fun v => (-1 : ℤ) ^ k • v) h
  simpa [smul_smul, ← pow_add, ← two_mul, pow_mul] using this

/-- A tuple of length `m + 2` with prescribed alternating sum and last entry is determined by its
first `m` entries. -/
lemma card_fibre_signed_sum (m : ℕ) (F : Finset (Fin (m + 2) → G)) (S : G)
    (hF : ∀ y ∈ F, ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i.val + 1) • y i = S) (w : G) :
    #(F.filter fun y => y (Fin.last (m + 1)) = w) ≤ Fintype.card G ^ m := by
  calc #(F.filter fun y => y (Fin.last (m + 1)) = w)
      ≤ #(univ : Finset (Fin m → G)) := by
        refine card_le_card_of_injOn (fun y j => y (Fin.castSucc (Fin.castSucc j))) (fun _ _ => mem_univ _) ?_
        intro y hy y' hy' hyy
        simp only [coe_filter, Set.mem_setOf_eq] at hy hy'
        have h1 := hF y hy.1
        have h2 := hF y' hy'.1
        rw [sum_signed_split2] at h1 h2
        have hpre : ∑ i : Fin m, (-1 : ℤ) ^ (i.val + 1) • y (Fin.castSucc (Fin.castSucc i)) =
            ∑ i : Fin m, (-1 : ℤ) ^ (i.val + 1) • y' (Fin.castSucc (Fin.castSucc i)) := by
          refine sum_congr rfl fun i _ => ?_
          have := congrFun hyy i
          simp only at this
          rw [this]
        have hlast : y (Fin.last (m + 1)) = y' (Fin.last (m + 1)) := hy.2.trans hy'.2.symm
        have hmid : y (Fin.castSucc (Fin.last m)) = y' (Fin.castSucc (Fin.last m)) := by
          refine neg_one_zsmul_inj (m + 1) ?_
          have e : (-1 : ℤ) ^ (m + 1) • y (Fin.castSucc (Fin.last m)) +
              (-1 : ℤ) ^ (m + 2) • y (Fin.last (m + 1)) =
              (-1 : ℤ) ^ (m + 1) • y' (Fin.castSucc (Fin.last m)) +
              (-1 : ℤ) ^ (m + 2) • y' (Fin.last (m + 1)) := by
            have := h1.trans h2.symm
            rw [hpre] at this
            simpa [add_assoc] using this
          rw [hlast] at e
          exact add_right_cancel e
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact hlast
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · exact hmid
          · exact congrFun hyy j
    _ = Fintype.card G ^ m := by simp

lemma absgZ_mono {A A' : Set G} (hA : A ⊆ A') (Q : Set (G × G × G × G)) :
    ∀ (ℓ : ℕ) (a : Fin (ℓ + 1) → G), absgZ A Q ℓ a ⊆ absgZ A' Q ℓ a := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro a y hy
    rw [absgZ] at hy ⊢
    exact ⟨fun j => hA (hy.1 j), hy.2⟩
  | succ ℓ ih =>
    intro a y hy
    rw [absgZ] at hy ⊢
    exact ⟨fun j => hA (hy.1 j), hy.2.1, hy.2.2.1, hy.2.2.2.1, ih _ hy.2.2.2.2⟩

lemma absgZ_mem_all {A : Set G} {Q : Set (G × G × G × G)} :
    ∀ (ℓ : ℕ) (a : Fin (ℓ + 1) → G) (y : Fin (3 * (ℓ + 1)) → G), y ∈ absgZ A Q ℓ a → ∀ j, y j ∈ A
  | 0, a, y, hy => by rw [absgZ] at hy; exact hy.1
  | ℓ + 1, a, y, hy => by rw [absgZ] at hy; exact hy.1

lemma absgZ_sum {A : Set G} {Q : Set (G × G × G × G)}
    (hadd : ∀ q ∈ Q, q.1 + q.2.2.2 = q.2.1 + q.2.2.1) :
    ∀ (ℓ : ℕ) (a : Fin (ℓ + 1) → G) (y : Fin (3 * (ℓ + 1)) → G), y ∈ absgZ A Q ℓ a →
      ∑ i : Fin (ℓ + 1), (-1 : ℤ) ^ (i.val + 1) • a i =
        ∑ i : Fin (3 * (ℓ + 1)), (-1 : ℤ) ^ (i.val + 1) • y i
  | 0, a, y, hy => by
    rw [absgZ] at hy
    have h := hadd _ hy.2
    simp only at h
    have h2 : a 0 = y 0 + y 2 - y 1 := eq_sub_of_add_eq h
    simp [Fin.sum_univ_succ, h2]
    abel
  | ℓ + 1, a, y, hy => by
    rw [absgZ] at hy
    exact hy.2.1

lemma card_fibre_absgZ_last {A : Set G} {Q : Set (G × G × G × G)}
    (hadd : ∀ q ∈ Q, q.1 + q.2.2.2 = q.2.1 + q.2.2.1) (ℓ : ℕ) (a : Fin (ℓ + 1) → G)
    (F : Finset (Fin (3 * (ℓ + 1)) → G)) (hF : ∀ y ∈ F, y ∈ absgZ A Q ℓ a) (w : G) :
    #(F.filter fun y => y ⟨3 * ℓ + 2, by omega⟩ = w) ≤ Fintype.card G ^ (3 * ℓ + 1) :=
  card_fibre_signed_sum (m := 3 * ℓ + 1) F (∑ i : Fin (ℓ + 1), (-1 : ℤ) ^ (i.val + 1) • a i)
    (fun y hy => (absgZ_sum hadd ℓ a y (hF y hy)).symm) w

lemma card_fibre_absgZ_zero_first {A : Set G} {Q : Set (G × G × G × G)}
    (hadd : ∀ q ∈ Q, q.1 + q.2.2.2 = q.2.1 + q.2.2.1) (a₀ : G) (F : Finset (Fin 3 → G))
    (hF : ∀ z ∈ F, z ∈ absgZ A Q 0 (fun _ => a₀)) (w : G) :
    #(F.filter fun z => z 0 = w) ≤ Fintype.card G := by
  calc #(F.filter fun z => z 0 = w) ≤ #(univ : Finset G) := by
        refine card_le_card_of_injOn (fun z => z 2) (fun _ _ => mem_univ _) ?_
        intro z hz z' hz' hzz
        simp only [coe_filter, Set.mem_setOf_eq] at hz hz'
        have h1 := hadd _ (hF z hz.1).2
        have h2 := hadd _ (hF z' hz'.1).2
        simp only at h1 h2 hzz
        have e1 : z 1 = z 0 + z 2 - a₀ := by
          rw [eq_sub_iff_add_eq, add_comm]; exact h1
        have e2 : z' 1 = z' 0 + z' 2 - a₀ := by
          rw [eq_sub_iff_add_eq, add_comm]; exact h2
        funext j
        fin_cases j
        · exact hz.2.trans hz'.2.symm
        · simp only [Fin.mk_one, Fin.isValue]
          rw [e1, e2, hz.2, hz'.2, hzz]
        · exact hzz
    _ = Fintype.card G := by simp

/-- The tuple `(y_1, …, y_{3ℓ+2}, y_{3ℓ+3} + t, z_1 + t, z_2, z_3)` built from `y ∈ 𝒵_{ℓ+1}`, `z ∈ 𝒵_1`
and a shift `t` ([QPU4genab] L1389-L1397). -/
def Phi (ℓ : ℕ) (y : Fin (3 * (ℓ + 1)) → G) (z : Fin 3 → G) (t : G) : Fin (3 * (ℓ + 2)) → G :=
  fun j => if h : j.val < 3 * ℓ + 2 then y ⟨j.val, by omega⟩ else
    if j.val = 3 * ℓ + 2 then y ⟨3 * ℓ + 2, by omega⟩ + t else
    if j.val = 3 * ℓ + 3 then z 0 + t else if j.val = 3 * ℓ + 4 then z 1 else z 2

lemma Phi_lt (ℓ : ℕ) (y : Fin (3 * (ℓ + 1)) → G) (z : Fin 3 → G) (t : G) (j : ℕ) (hj : j < 3 * ℓ + 2) :
    Phi ℓ y z t ⟨j, by omega⟩ = y ⟨j, by omega⟩ := by
  simp [Phi, hj]

lemma Phi_a (ℓ : ℕ) (y : Fin (3 * (ℓ + 1)) → G) (z : Fin 3 → G) (t : G) :
    Phi ℓ y z t ⟨3 * ℓ + 2, by omega⟩ = y ⟨3 * ℓ + 2, by omega⟩ + t := by
  simp [Phi]

lemma Phi_b (ℓ : ℕ) (y : Fin (3 * (ℓ + 1)) → G) (z : Fin 3 → G) (t : G) :
    Phi ℓ y z t ⟨3 * ℓ + 3, by omega⟩ = z 0 + t := by
  simp [Phi]

lemma Phi_c (ℓ : ℕ) (y : Fin (3 * (ℓ + 1)) → G) (z : Fin 3 → G) (t : G) :
    Phi ℓ y z t ⟨3 * ℓ + 4, by omega⟩ = z 1 := by
  simp [Phi]

lemma Phi_d (ℓ : ℕ) (y : Fin (3 * (ℓ + 1)) → G) (z : Fin 3 → G) (t : G) :
    Phi ℓ y z t ⟨3 * ℓ + 5, by omega⟩ = z 2 := by
  simp [Phi]

/-- **Membership in `𝒵`** ([QPU4genab] L1389-L1397): the tuple
`Phi ℓ y z t = (y_1, …, y_{3ℓ-1}, y_{3ℓ} + t, z_1 + t, z_2, z_3)` lies in `𝒵_{ℓ+1}^{(a_{[ℓ+1]})}`. -/
lemma Phi_mem {A : Set G} {Q : Set (G × G × G × G)}
    (hadd : ∀ q ∈ Q, q.1 + q.2.2.2 = q.2.1 + q.2.2.1) (ℓ : ℕ) (a : Fin (ℓ + 2) → G)
    (y : Fin (3 * (ℓ + 1)) → G) (z : Fin 3 → G) (t : G)
    (hy : y ∈ absgZ A Q ℓ (Fin.init a)) (hz : z ∈ absgZ A Q 0 (fun _ => a (Fin.last _)))
    (hq : (y ⟨3 * ℓ + 2, by omega⟩ + t, y ⟨3 * ℓ + 2, by omega⟩, z 0 + t, z 0) ∈ Q)
    (hA1 : y ⟨3 * ℓ + 2, by omega⟩ + t ∈ A) (hA2 : z 0 + t ∈ A) :
    Phi ℓ y z t ∈ absgZ A Q (ℓ + 1) a := by
  have hysum := absgZ_sum hadd ℓ (Fin.init a) y hy
  have hyA : ∀ j, y j ∈ A := absgZ_mem_all ℓ _ y hy
  have hzA : ∀ j, z j ∈ A := by rw [absgZ] at hz; exact hz.1
  have hz2 := hz
  rw [absgZ] at hz2
  have hzadd := hadd _ hz2.2
  simp only at hzadd
  have hz0 : z 0 = a (Fin.last _) + z 1 - z 2 := by
    rw [eq_sub_iff_add_eq]; exact hzadd.symm
  have hzQ : (a (Fin.last _), z 0, z 2, z 1) ∈ Q := hz2.2
  rw [absgZ]
  have eA : Phi ℓ y z t ⟨3 * ℓ + 2, by omega⟩ = y ⟨3 * ℓ + 2, by omega⟩ + t := Phi_a ℓ y z t
  have eB : Phi ℓ y z t ⟨3 * ℓ + 3, by omega⟩ = z 0 + t := Phi_b ℓ y z t
  have eC : Phi ℓ y z t ⟨3 * ℓ + 4, by omega⟩ = z 1 := Phi_c ℓ y z t
  have eD : Phi ℓ y z t ⟨3 * ℓ + 5, by omega⟩ = z 2 := Phi_d ℓ y z t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- all entries lie in `A`
    intro j
    obtain ⟨j, hj⟩ := j
    by_cases h1 : j < 3 * ℓ + 2
    · have := Phi_lt ℓ y z t j h1
      rw [this]; exact hyA _
    · have h2 : j = 3 * ℓ + 2 ∨ j = 3 * ℓ + 3 ∨ j = 3 * ℓ + 4 ∨ j = 3 * ℓ + 5 := by omega
      rcases h2 with rfl | rfl | rfl | rfl
      · rw [eA]; exact hA1
      · rw [eB]; exact hA2
      · rw [eC]; exact hzA 1
      · rw [eD]; exact hzA 2
  · -- the alternating sum
    have hsplitY : ∑ i : Fin (3 * (ℓ + 1)), (-1 : ℤ) ^ (i.val + 1) • y i =
        ∑ i : Fin (3 * ℓ + 2), (-1 : ℤ) ^ (i.val + 1) • y ⟨i.val, by omega⟩ +
          (-1 : ℤ) ^ (3 * ℓ + 2 + 1) • y ⟨3 * ℓ + 2, by omega⟩ := by
      have := Fin.sum_univ_castSucc (n := 3 * ℓ + 2) (fun i : Fin (3 * ℓ + 2 + 1) =>
        (-1 : ℤ) ^ (i.val + 1) • y ⟨i.val, by omega⟩)
      have e : (∑ i : Fin (3 * (ℓ + 1)), (-1 : ℤ) ^ (i.val + 1) • y i) =
          ∑ i : Fin (3 * ℓ + 2 + 1), (-1 : ℤ) ^ (i.val + 1) • y ⟨i.val, by omega⟩ := rfl
      rw [e, this]
      simp
    have hsplitΦ : ∑ i : Fin (3 * (ℓ + 2)), (-1 : ℤ) ^ (i.val + 1) • Phi ℓ y z t i =
        ∑ i : Fin (3 * ℓ + 2), (-1 : ℤ) ^ (i.val + 1) •
          Phi ℓ y z t (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) +
        (-1 : ℤ) ^ (3 * ℓ + 2 + 1) • Phi ℓ y z t ⟨3 * ℓ + 2, by omega⟩ +
        (-1 : ℤ) ^ (3 * ℓ + 2 + 2) • Phi ℓ y z t ⟨3 * ℓ + 3, by omega⟩ +
        (-1 : ℤ) ^ (3 * ℓ + 2 + 3) • Phi ℓ y z t ⟨3 * ℓ + 4, by omega⟩ +
        (-1 : ℤ) ^ (3 * ℓ + 2 + 4) • Phi ℓ y z t ⟨3 * ℓ + 5, by omega⟩ :=
      sum_signed_split4 (3 * ℓ + 2) (Phi ℓ y z t)
    have hpre : ∑ i : Fin (3 * ℓ + 2), (-1 : ℤ) ^ (i.val + 1) •
          Phi ℓ y z t (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) =
        ∑ i : Fin (3 * ℓ + 2), (-1 : ℤ) ^ (i.val + 1) • y ⟨i.val, by omega⟩ := by
      refine sum_congr rfl fun i _ => ?_
      have := Phi_lt ℓ y z t i.val i.2
      exact congrArg (fun v => (-1 : ℤ) ^ (i.val + 1) • v) this
    rw [hsplitΦ, hpre, eA, eB, eC, eD, Fin.sum_univ_castSucc]
    have hs := hysum
    rw [hsplitY] at hs
    have hs' : ∑ i : Fin (ℓ + 1), (-1 : ℤ) ^ ((Fin.castSucc i).val + 1) • a (Fin.castSucc i) =
        ∑ i : Fin (3 * ℓ + 2), (-1 : ℤ) ^ (i.val + 1) • y ⟨i.val, by omega⟩ +
          (-1 : ℤ) ^ (3 * ℓ + 2 + 1) • y ⟨3 * ℓ + 2, by omega⟩ := hs
    rw [hs']
    have p2 : (-1 : ℤ) ^ (3 * ℓ + 2 + 2) = -(-1 : ℤ) ^ (3 * ℓ + 2 + 1) := by
      rw [pow_succ _ (3 * ℓ + 2 + 1)]; ring
    have p3 : (-1 : ℤ) ^ (3 * ℓ + 2 + 3) = (-1 : ℤ) ^ (3 * ℓ + 2 + 1) := by
      rw [show 3 * ℓ + 2 + 3 = (3 * ℓ + 2 + 1) + 2 by ring, pow_add]; simp
    have p4 : (-1 : ℤ) ^ (3 * ℓ + 2 + 4) = -(-1 : ℤ) ^ (3 * ℓ + 2 + 1) := by
      rw [show 3 * ℓ + 2 + 4 = (3 * ℓ + 2 + 1) + 3 by ring, pow_add]; simp
    have pa : (-1 : ℤ) ^ ((Fin.last (ℓ + 1)).val + 1) = -(-1 : ℤ) ^ (3 * ℓ + 2 + 1) := by
      have : (-1 : ℤ) ^ (3 * ℓ + 2 + 1) = (-1) ^ (ℓ + 1) := by
        rw [show 3 * ℓ + 2 + 1 = (ℓ + 1) + 2 * (ℓ + 1) by ring, pow_add, pow_mul]; simp
      rw [this, Fin.val_last, pow_succ]; ring
    rw [p2, p3, p4, pa, hz0]
    simp only [neg_smul, smul_add, smul_sub]
    abel
  · -- first quadruple
    rw [eC, eD]
    have : a (Fin.last _) + z 1 - z 2 = z 0 := hz0.symm
    rw [this]
    exact hzQ
  · -- second quadruple
    rw [eA, eB, eC, eD]
    have e1 : y ⟨3 * ℓ + 2, by omega⟩ + t - (z 0 + t) + z 1 - z 2 + a (Fin.last _) =
        y ⟨3 * ℓ + 2, by omega⟩ := by rw [hz0]; abel
    have e2 : z 1 - z 2 + a (Fin.last _) = z 0 := by rw [hz0]; abel
    rw [e1, e2]
    exact hq
  · -- the truncation
    convert hy using 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last, eA, eB, eC, eD, hz0]
      show _ = y ⟨3 * ℓ + 2, by omega⟩
      abel
    · rw [Fin.snoc_castSucc]
      exact Phi_lt ℓ y z t i.val i.2

end RestrictedAPInverse.Combinatorics
