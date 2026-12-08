module

public import RestrictedAPInverse.Mil26F.MultBogTree
public import RestrictedAPInverse.Mil26F.Basic

/-!
# [Mil26] `multbogstep`: from the tree signs to the alternating signs

The signed leaf tuples of `multbog_tree` are indexed by binary strings with the tree sign `sgn`.  For `T ≥ 1` the tree signs
are a permutation of the alternating pattern `(-1)^i` on `Fin (2^T)` (`exists_signEquiv`: equally many `+` and `-` leaves),
and `multbog_tree_alt` transports the count to tuples `z : Fin (2^T) → Γ` with `altSum z = a` and
`φ T a = ∑_i (-1)^i φ 0 (z i)` (the shape of `PetEqn3`).  This is the "signs are those of the tree (a permutation of the
alternating pattern)".
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace RestrictedAPInverse.Mil26F.MultBog

lemma sgn_cases : ∀ {t : ℕ} (b : Fin t → Bool), sgn b = 1 ∨ sgn b = -1
  | 0, b => Or.inl (sgn_zero b)
  | t + 1, b => by
    have hb : b = Fin.cons (b 0) (Fin.tail b) := (Fin.cons_self_tail b).symm
    rcases sgn_cases (Fin.tail b) with h | h
    · cases h0 : b 0
      · left; rw [hb, h0, sgn_cons_false, h]
      · right; rw [hb, h0, sgn_cons_true, h]
    · cases h0 : b 0
      · right; rw [hb, h0, sgn_cons_false, h]
      · left; rw [hb, h0, sgn_cons_true, h]; simp

/-- The number of leaves of depth `t` with sign `s`. -/
def cnt (t : ℕ) (s : ℤ) : ℕ := (Finset.univ.filter fun b : Fin t → Bool => sgn b = s).card

lemma cnt_succ_one (t : ℕ) : cnt (t + 1) 1 = cnt t 1 + cnt t (-1) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [sum_leaves_succ]
  simp only [sgn_cons_false, sgn_cons_true, neg_eq_iff_eq_neg]

lemma cnt_succ_neg (t : ℕ) : cnt (t + 1) (-1) = cnt t (-1) + cnt t 1 := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [sum_leaves_succ]
  simp only [sgn_cons_false, sgn_cons_true, neg_inj]

lemma cnt_total (t : ℕ) : cnt t 1 + cnt t (-1) = 2 ^ t := by
  induction t with
  | zero =>
    simp [cnt, sgn_zero]
  | succ t ih =>
    rw [cnt_succ_one, cnt_succ_neg, pow_succ]
    omega

lemma card_fiber_mod (n N : ℕ) (h : N = 2 * n) (c : Bool) :
    Fintype.card {i : Fin N // decide (i.val % 2 = 0) = c} = n := by
  subst h
  cases c
  · refine (Fintype.card_congr (Equiv.mk (fun i => (⟨i.1.1 / 2, by have := i.1.2; omega⟩ : Fin n))
      (fun j => ⟨⟨2 * j.1 + 1, by have := j.2; omega⟩, by simp⟩) ?_ ?_)).trans (Fintype.card_fin n)
    · intro i
      apply Subtype.ext
      apply Fin.ext
      have h2 := i.2
      simp only [decide_eq_false_iff_not] at h2
      show 2 * (i.1.1 / 2) + 1 = i.1.1
      omega
    · intro j
      apply Fin.ext
      show (2 * j.1 + 1) / 2 = j.1
      omega
  · refine (Fintype.card_congr (Equiv.mk (fun i => (⟨i.1.1 / 2, by have := i.1.2; omega⟩ : Fin n))
      (fun j => ⟨⟨2 * j.1, by have := j.2; omega⟩, by simp⟩) ?_ ?_)).trans (Fintype.card_fin n)
    · intro i
      apply Subtype.ext
      apply Fin.ext
      have h2 := i.2
      simp only [decide_eq_true_eq] at h2
      show 2 * (i.1.1 / 2) = i.1.1
      omega
    · intro j
      apply Fin.ext
      show (2 * j.1) / 2 = j.1
      omega

lemma card_fiber_sgn (m : ℕ) (c : Bool) :
    Fintype.card {b : Fin (m + 1) → Bool // decide (sgn b = 1) = c} = 2 ^ m := by
  have h1 := cnt_succ_one m
  have h2 := cnt_succ_neg m
  have h3 := cnt_total m
  rw [Fintype.card_subtype]
  cases c
  · have : (Finset.univ.filter fun b : Fin (m + 1) → Bool => decide (sgn b = 1) = false) =
        Finset.univ.filter fun b : Fin (m + 1) → Bool => sgn b = -1 := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
      rcases sgn_cases b with h | h <;> simp [h]
    rw [this]
    change cnt (m + 1) (-1) = _
    omega
  · simp only [decide_eq_true_eq]
    change cnt (m + 1) 1 = _
    omega

/-- For `T = m + 1` there is a bijection `Fin (2^T) ≃ {0,1}^T` carrying the alternating signs to the tree signs. -/
lemma exists_signEquiv (m : ℕ) :
    ∃ e : Fin (2 ^ (m + 1)) ≃ (Fin (m + 1) → Bool), ∀ i : Fin (2 ^ (m + 1)), ((-1 : ℤ) ^ (i : ℕ)) = sgn (e i) := by
  let f : Fin (2 ^ (m + 1)) → Bool := fun i => decide (i.val % 2 = 0)
  let g : (Fin (m + 1) → Bool) → Bool := fun b => decide (sgn b = 1)
  have hfib : ∀ c : Bool, Nonempty ({i // f i = c} ≃ {b // g b = c}) := fun c =>
    ⟨Fintype.equivOfCardEq (by
      rw [card_fiber_sgn m c]
      exact card_fiber_mod (2 ^ m) _ (by rw [pow_succ]; ring) c)⟩
  refine ⟨Equiv.ofFiberEquiv (fun c => (hfib c).some), fun i => ?_⟩
  have hm := Equiv.ofFiberEquiv_map (fun c => (hfib c).some) i
  simp only [f, g] at hm
  by_cases hi : (i : ℕ) % 2 = 0
  · have h1 : decide (sgn (Equiv.ofFiberEquiv (fun c => (hfib c).some) i) = 1) = true := by
      rw [hm]; simpa using hi
    rw [decide_eq_true_eq] at h1
    rw [h1, Even.neg_one_pow (Nat.even_iff.2 hi)]
  · have h1 : decide (sgn (Equiv.ofFiberEquiv (fun c => (hfib c).some) i) = 1) = false := by
      rw [hm]; simpa using hi
    rw [decide_eq_false_iff_not] at h1
    rcases sgn_cases (Equiv.ofFiberEquiv (fun c => (hfib c).some) i) with h | h
    · exact absurd h h1
    · rw [h]
      exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

open Classical in
/-- **The tree composition with the alternating pattern** (`multbogstep`, `T = m + 1 ≥ 1` rounds): for `a ∈ A T`
at least `4^{-(2^T-1)} |Γ|^{2^T-1}` tuples `z : Fin (2^T) → Γ` with entries in `A 0`, `altSum z = a`, such that
`φ T a = ∑_i (-1)^i φ 0 (z i)` on a variety `S ⊆ Dm T a` of codimension `≤ (2^T - 1) R`. -/
theorem multbog_tree_alt {Γ W H : Type} [AddCommGroup Γ] [Fintype Γ] [AddCommGroup H] {m : ℕ}
    (D : TreeSetting (m + 1) Γ W H) {R : ℕ} (hρ : ∀ t < m + 1, D.ρ t ≤ R)
    (hr : ∀ t < m + 1, ∀ a ∈ D.A (t + 1), 2 * (Finset.univ.filter fun x => ¬ D.Good t a x).card < Fintype.card Γ)
    (a : Γ) (ha : a ∈ D.A (m + 1)) :
    ((1 : ℝ) / 4) ^ (2 ^ (m + 1) - 1) * (Fintype.card Γ : ℝ) ^ (2 ^ (m + 1) - 1) ≤
      ((Finset.univ.filter fun z : Fin (2 ^ (m + 1)) → Γ => (∀ i, z i ∈ D.A 0) ∧ altSum z = a ∧
        ∃ S, D.Var ((2 ^ (m + 1) - 1) * R) S ∧ S ⊆ D.Dm (m + 1) a ∧
          ∀ w ∈ S, D.φ (m + 1) a w = ∑ i : Fin (2 ^ (m + 1)), ((-1 : ℤ) ^ (i : ℕ)) • D.φ 0 (z i) w).card : ℝ) := by
  obtain ⟨e, he⟩ := exists_signEquiv m
  refine (D.multbog_tree hρ hr a ha).trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun y i => y (e i)) ?_ ?_))
  · intro y hy
    obtain ⟨h1, h2, S, hS, hSD, hSe⟩ := (Finset.mem_filter.1 hy).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => h1 _, ?_, S, hS, hSD, fun w hw => ?_⟩
    · have : altSum (fun i => y (e i)) = ssum y := by
        unfold altSum ssum
        rw [← e.sum_comp (fun b => sgn b • y b)]
        exact Finset.sum_congr rfl fun i _ => by rw [he i]
      rw [this, h2]
    · rw [hSe w hw, ← e.sum_comp (fun b => sgn b • D.φ 0 (y b) w)]
      exact Finset.sum_congr rfl fun i _ => by rw [he i]
  · intro y _ y' _ h
    funext b
    simpa using congrFun h (e.symm b)

end RestrictedAPInverse.Mil26F.MultBog
