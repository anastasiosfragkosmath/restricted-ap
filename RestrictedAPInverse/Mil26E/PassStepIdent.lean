module

public import RestrictedAPInverse.Multilinear.Decomposition

/-!
# [Mil26] §2.3: the identity for the multilinear part of a multiaffine map

Part of the step `multilinear-parts-zero-set` of `mlmaps-pass-step-proposition` (arXiv:2609.33733v2/multihom2.tex L725-L726):
the identity `φ_x(y_1 - z_1, …, y_k - z_k) = ∑_I (-1)^{k-|I|} φ^aff_x(y_I, z_{[k]∖I})`, where `φ_x` is the multilinear part of the
multiaffine map `φ^aff_x`.

Deviation from the printed identity (L726): the sign is `(-1)^{k-|I|}`, not `(-1)^{|I|}` (check
`k = 1`: `φ_x(y - z) = φ^aff(y) - φ^aff(z)`).

`mixedDiff f y z = ∑_I (-1)^{k-|I|} f(y_I, z_{I^c})` is the mixed difference. The proof decomposes a multiaffine `α = ∑_J α_J`
(`sum_multilinPart`); `mixedDiff` kills the parts `α_J` independent of a coordinate (`mixedDiff_eq_zero_of_indep`, by the
involution toggling the coordinate) and equals `α_{[k]}(y - z)` on the top part (`mixedDiff_of_additive`, by induction on
the coordinate set, `additive_expand`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Ident

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*}
  [AddCommGroup H]

/-- The mixed `k`-th difference `∑_{I ⊆ ι} (-1)^{k-|I|} f(y_I, z_{I^c})`. -/
def mixedDiff (f : (∀ i, G i) → H) (y z : ∀ i, G i) : H :=
  ∑ I : Finset ι, ((-1 : ℤ) ^ (Fintype.card ι - I.card)) • f (I.piecewise y z)

lemma mixedDiff_add (f g : (∀ i, G i) → H) (y z : ∀ i, G i) :
    mixedDiff (fun x => f x + g x) y z = mixedDiff f y z + mixedDiff g y z := by
  simp [mixedDiff, smul_add, Finset.sum_add_distrib]

lemma mixedDiff_sum {J : Type*} [DecidableEq J] (s : Finset J) (f : J → (∀ i, G i) → H) (y z : ∀ i, G i) :
    mixedDiff (fun x => ∑ j ∈ s, f j x) y z = ∑ j ∈ s, mixedDiff (f j) y z := by
  induction s using Finset.induction_on with
  | empty => simp [mixedDiff]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [mixedDiff_add, ih]

/-- A map independent of a coordinate has vanishing mixed difference. -/
lemma mixedDiff_eq_zero_of_indep {f : (∀ i, G i) → H} {j : ι}
    (hj : ∀ x x' : ∀ i, G i, (∀ i, i ≠ j → x i = x' i) → f x = f x') (y z : ∀ i, G i) :
    mixedDiff f y z = 0 := by
  unfold mixedDiff
  refine Finset.sum_involution (fun J _ => if j ∈ J then J.erase j else insert j J) ?_ ?_ ?_ ?_
  · intro J _
    by_cases hJ : j ∈ J
    · have hc : (J.erase j).card + 1 = J.card := Finset.card_erase_add_one hJ
      have hle : J.card ≤ Fintype.card ι := Finset.card_le_univ J
      have hfe : f ((J.erase j).piecewise y z) = f (J.piecewise y z) := by
        apply hj
        intro i hi
        simp [Finset.piecewise, hi]
      have e : (if j ∈ J then J.erase j else insert j J) = J.erase j := if_pos hJ
      generalize (if j ∈ J then J.erase j else insert j J) = J' at e ⊢
      subst e
      rw [hfe]
      have : Fintype.card ι - (J.erase j).card = (Fintype.card ι - J.card) + 1 := by omega
      rw [this, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
    · have hc : (insert j J).card = J.card + 1 := Finset.card_insert_of_notMem hJ
      have hlt : J.card < Fintype.card ι := by
        apply Finset.card_lt_univ_of_notMem hJ
      have hfe : f ((insert j J).piecewise y z) = f (J.piecewise y z) := by
        apply hj
        intro i hi
        simp [Finset.piecewise, hi]
      have e : (if j ∈ J then J.erase j else insert j J) = insert j J := if_neg hJ
      generalize (if j ∈ J then J.erase j else insert j J) = J' at e ⊢
      subst e
      rw [hfe, hc]
      have : Fintype.card ι - J.card = (Fintype.card ι - (J.card + 1)) + 1 := by omega
      rw [this, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  · intro J _ _
    by_cases hJ : j ∈ J <;> simp [hJ]
  · intro J _
    exact Finset.mem_univ _
  · intro J _
    by_cases hJ : j ∈ J
    · simp [hJ]
    · simp [hJ]

lemma pw_update_notMem' {K : Finset ι} {a : ι} (ha : a ∉ K) (w b : ∀ i, G i) (v : G a) :
    K.piecewise w (Function.update b a v) = Function.update (K.piecewise w b) a v := by
  funext i
  by_cases hi : i = a
  · subst hi
    simp [Finset.piecewise_eq_of_notMem _ _ _ ha]
  · by_cases hiK : i ∈ K
    · simp [Finset.piecewise_eq_of_mem _ _ _ hiK, Function.update_of_ne hi]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hiK, Function.update_of_ne hi]

lemma additive_expand {f : (∀ i, G i) → H}
    (hadd : ∀ (i : ι) (x : ∀ i, G i) (a b : G i),
      f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)) :
    ∀ (K : Finset ι) (b y z : ∀ i, G i), f (K.piecewise (y - z) b) =
      ∑ I ∈ K.powerset, ((-1 : ℤ) ^ (K.card - I.card)) • f (I.piecewise y (K.piecewise z b)) := by
  intro K
  induction K using Finset.induction_on with
  | empty => intro b y z; simp
  | insert a K ha ih =>
    intro b y z
    have hsub : ∀ (x : ∀ i, G i) (u v : G a),
        f (Function.update x a (u - v)) = f (Function.update x a u) - f (Function.update x a v) := by
      intro x u v
      have := hadd a x (u - v) v
      rw [sub_add_cancel] at this
      rw [this]; abel
    have hL : f ((insert a K).piecewise (y - z) b) =
        f (K.piecewise (y - z) (Function.update b a (y a))) -
          f (K.piecewise (y - z) (Function.update b a (z a))) := by
      rw [Finset.piecewise_insert, pw_update_notMem' ha, pw_update_notMem' ha]
      simp only [Pi.sub_apply]
      exact hsub _ _ _
    rw [hL, ih, ih, Finset.sum_powerset_insert ha]
    have hcard : (insert a K).card = K.card + 1 := Finset.card_insert_of_notMem ha
    have h1 : ∑ I ∈ K.powerset, ((-1 : ℤ) ^ ((insert a K).card - I.card)) •
        f (I.piecewise y ((insert a K).piecewise z b)) =
        ∑ I ∈ K.powerset, -(((-1 : ℤ) ^ (K.card - I.card)) •
          f (I.piecewise y (K.piecewise z (Function.update b a (z a))))) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIK : I ⊆ K := Finset.mem_powerset.1 hI
      have hc : K.card + 1 - I.card = (K.card - I.card) + 1 := by
        have := Finset.card_le_card hIK; omega
      rw [hcard, hc, pow_succ, mul_neg_one, neg_smul, Finset.piecewise_insert, pw_update_notMem' ha]
    have h2 : ∑ I ∈ K.powerset, ((-1 : ℤ) ^ ((insert a K).card - (insert a I).card)) •
        f ((insert a I).piecewise y ((insert a K).piecewise z b)) =
        ∑ I ∈ K.powerset, ((-1 : ℤ) ^ (K.card - I.card)) •
          f (I.piecewise y (K.piecewise z (Function.update b a (y a)))) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIK : I ⊆ K := Finset.mem_powerset.1 hI
      have haI : a ∉ I := fun h => ha (hIK h)
      have hc : (insert a K).card - (insert a I).card = K.card - I.card := by
        rw [Finset.card_insert_of_notMem haI, hcard]; omega
      rw [hc]
      congr 2
      funext i
      by_cases hia : i = a
      · subst hia
        simp [Finset.piecewise, haI, ha]
      · by_cases hiI : i ∈ I
        · simp [Finset.piecewise, hia, hiI, Function.update_of_ne hia]
        · by_cases hiK : i ∈ K
          · simp [Finset.piecewise, hia, hiI, hiK, Function.update_of_ne hia]
          · simp [Finset.piecewise, hia, hiI, hiK, Function.update_of_ne hia]
    rw [h1, h2, Finset.sum_neg_distrib]
    abel

/-- For a map additive in every coordinate, the mixed difference is the value at `y - z`. -/
lemma mixedDiff_of_additive {f : (∀ i, G i) → H}
    (hadd : ∀ (i : ι) (x : ∀ i, G i) (a b : G i),
      f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b))
    (y z : ∀ i, G i) : mixedDiff f y z = f (y - z) := by
  have h := additive_expand hadd Finset.univ 0 y z
  rw [Finset.piecewise_univ] at h
  unfold mixedDiff
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [Finset.piecewise_univ]

/-- **The identity of [Mil26] L726** (with the sign corrected to `(-1)^{k-|I|}`): for a multiaffine `α`, the multilinear
part `α_{[k]}` evaluated at `y - z` is `∑_{I ⊆ [k]} (-1)^{k-|I|} α(y_I, z_{[k]∖I})`. -/
theorem multilinPart_univ_sub_eq_mixedDiff {α : (∀ i, G i) → H} (hα : IsMultiaffine α) (y z : ∀ i, G i) :
    multilinPart α Finset.univ (y - z) = mixedDiff α y z := by
  have hdec : α = fun x => ∑ J : Finset ι, multilinPart α J x := by
    funext x; exact (sum_multilinPart α x).symm
  have h1 : mixedDiff α y z = ∑ J : Finset ι, mixedDiff (multilinPart α J) y z := by
    conv_lhs => rw [hdec]
    exact mixedDiff_sum Finset.univ (fun J => multilinPart α J) y z
  rw [h1, Finset.sum_eq_single Finset.univ]
  · exact (mixedDiff_of_additive (fun i x a b => multilinPart_add hα (Finset.mem_univ i) x a b) y z).symm
  · intro J _ hJ
    obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
      by_contra hcon
      push Not at hcon
      exact hJ (Finset.eq_univ_iff_forall.2 hcon)
    refine mixedDiff_eq_zero_of_indep (j := j) (fun x x' h => ?_) y z
    exact multilinPart_congr α J fun i hi => h i (fun hij => hj (hij ▸ hi))
  · simp

end Ident

end RestrictedAPInverse.Mil26E
