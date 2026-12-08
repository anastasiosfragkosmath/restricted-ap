module

public import RestrictedAPInverse.Mil26E.SimExtBasic

/-!
# [Mil26] §4: the counting for the gluing
The adaptation of `failing_pairs_markov` (`SimExtBasic.lean`) to the failing pairs inside the slice `V_a²` that
`almost_multilinear_extension_weak` requires (with the corrected reading of the hypothesis). `glue_count_dir` bounds the total
number, over all base points `a_d = 0`, of the pairs `(q₁, q₂)` with `a[d := q₁], a[d := q₂] ∈ W` for which the relation
"the three points are good and (in a direction outside `I`) the pair of slices is quasirandom" fails, by
`|G_d|² |{a_d = 0}| (3 c₁ + θ + c₂)`, where `c₁ |G|` bounds the number of points of `W` outside the good set (the points
`a[d := q₁]`, `a[d := q₂]`, `a[d := q₁ + q₂]` each contribute `|G_d| |W ∖ A|`, `sum_fail_ell`) and `θ`, `c₂` are the
parameters of `pair_slices_quasirandom` (the exceptional set `T` is invariant under the `d`-coordinate, `card_inv_mul`).
The per-base-point count follows by Markov's inequality in `SimExtGlueMain.lean`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Count

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

open Classical

/-- Reindexing of the full product by the base point `a_d = 0` and the `d`-coordinate. -/
lemma sum_base_coord (d : ι) (f : (∀ i, G i) → ℝ) :
    ∑ a ∈ univ.filter (fun a : ∀ i, G i => a d = 0), ∑ c : G d, f (Function.update a d c) = ∑ x, f x := by
  let e : (∀ i, G i) ≃ {a : ∀ i, G i // a d = 0} × G d :=
    { toFun := fun x => (⟨Function.update x d 0, by simp⟩, x d)
      invFun := fun y => Function.update y.1.1 d y.2
      left_inv := fun x => by simp
      right_inv := fun y => by
        obtain ⟨⟨a, ha⟩, c⟩ := y
        refine Prod.ext (Subtype.ext ?_) ?_
        · show Function.update (Function.update a d c) d 0 = a
          rw [Function.update_idem, ← ha, Function.update_eq_self]
        · show Function.update a d c d = c
          simp }
  symm
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  exact (Finset.sum_subtype (univ.filter (fun a : ∀ i, G i => a d = 0)) (p := fun a : ∀ i, G i => a d = 0) (by simp)
    (fun a => ∑ c : G d, f (Function.update a d c))).symm ▸ rfl

lemma sum_pairs_fst (d : ι) (F : G d → ℝ) :
    ∑ q : G d × G d, F q.1 = Fintype.card (G d) * ∑ c, F c := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]

lemma sum_pairs_snd (d : ι) (F : G d → ℝ) :
    ∑ q : G d × G d, F q.2 = Fintype.card (G d) * ∑ c, F c := by
  rw [Fintype.sum_prod_type_right]
  simp [Finset.mul_sum]

lemma sum_pairs_add (d : ι) (F : G d → ℝ) :
    ∑ q : G d × G d, F (q.1 + q.2) = Fintype.card (G d) * ∑ c, F c := by
  rw [Fintype.sum_prod_type]
  have : ∀ q₁ : G d, ∑ q₂ : G d, F (q₁ + q₂) = ∑ c, F c := fun q₁ => Equiv.sum_comp (Equiv.addLeft q₁) F
  simp [this]

/-- The number of triples `(a, q)` (`a` a base point) with the point `a[d := ℓ(q)]` in a set `P` is `|G_d| |P|`, for
`ℓ ∈ {fst, snd, +}`. -/
lemma sum_fail_ell (d : ι) (P : (∀ i, G i) → Prop) (ℓ : G d × G d → G d)
    (hℓ : ∀ F : G d → ℝ, ∑ q : G d × G d, F (ℓ q) = Fintype.card (G d) * ∑ c, F c) :
    ∑ a ∈ univ.filter (fun a : ∀ i, G i => a d = 0),
      ((univ.filter fun q : G d × G d => P (Function.update a d (ℓ q))).card : ℝ) =
        Fintype.card (G d) * (univ.filter P).card := by
  have h1 : ∀ a : ∀ i, G i, ((univ.filter fun q : G d × G d => P (Function.update a d (ℓ q))).card : ℝ) =
      Fintype.card (G d) * ∑ c : G d, (if P (Function.update a d c) then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.card_filter]
    push_cast
    exact hℓ (fun c => if P (Function.update a d c) then (1 : ℝ) else 0)
  rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.mul_sum,
    sum_base_coord d (fun x => if P x then (1 : ℝ) else 0)]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- A subset of the full product invariant under changing the `d`-coordinate: `|T| = |G_d| |T ∩ {a_d = 0}|`. -/
lemma card_inv_mul (d : ι) (T : Finset (∀ i, G i)) (hT : ∀ y t, y ∈ T ↔ Function.update y d t ∈ T) :
    (T.card : ℝ) = Fintype.card (G d) * (T.filter fun a => a d = 0).card := by
  have h := sum_base_coord d (fun x => if x ∈ T then (1 : ℝ) else 0)
  have h1 : ∀ a : ∀ i, G i, ∑ c : G d, (if Function.update a d c ∈ T then (1 : ℝ) else 0) =
      Fintype.card (G d) * (if a ∈ T then (1 : ℝ) else 0) := by
    intro a
    have : ∀ c : G d, (if Function.update a d c ∈ T then (1 : ℝ) else 0) = if a ∈ T then (1 : ℝ) else 0 := by
      intro c
      simp only [← hT a c]
    simp [this]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.mul_sum] at h
  have h2 : ∑ x : ∀ i, G i, (if x ∈ T then (1 : ℝ) else 0) = T.card := by simp
  have h3 : ∑ a ∈ univ.filter (fun a : ∀ i, G i => a d = 0), (if a ∈ T then (1 : ℝ) else 0) =
      (T.filter fun a => a d = 0).card := by
    rw [Finset.sum_boole]
    congr 2
    ext a
    simp [and_comm]
  rw [h2, h3] at h
  exact h.symm

/-- The total number of failing pairs in direction `d`, over all base points: pairs involving a point outside the good
set (at most `3|G_d| |W ∖ A|`) and pairs where the pair-quasirandomness `Pg` fails (at most `θ|G_d|²` for each base
point outside the exceptional set `T`, which is invariant under the `d`-coordinate). -/
theorem glue_count_dir (d : ι) (Wz : Set (∀ i, G i)) (htc : IsTripleClosed Wz) (Gd : (∀ i, G i) → Prop)
    (K : Prop) (Pg : (∀ i, G i) → G d → G d → Prop) {θ c₁ c₂ : ℝ} (hθ : 0 ≤ θ)
    (hS : ((univ.filter fun x : ∀ i, G i => x ∈ Wz ∧ ¬ Gd x).card : ℝ) ≤ c₁ * Fintype.card (∀ i, G i))
    (hTinv : ∀ (y : ∀ i, G i) (t : G d),
      (θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ Pg y ab.1 ab.2).card : ℝ)) ↔
      (θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ Pg (Function.update y d t) ab.1 ab.2).card : ℝ)))
    (hT : ((univ.filter fun y : ∀ i, G i => θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ Pg y ab.1 ab.2).card : ℝ)).card : ℝ) ≤
        c₂ * Fintype.card (∀ i, G i)) :
    ∑ a ∈ univ.filter (fun a : ∀ i, G i => a d = 0),
      ((univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧ Function.update a d q.2 ∈ Wz ∧
        ¬ ((Function.update a d q.1 ∈ Wz ∧ Gd (Function.update a d q.1)) ∧
          (Function.update a d q.2 ∈ Wz ∧ Gd (Function.update a d q.2)) ∧
          (Function.update a d (q.1 + q.2) ∈ Wz ∧ Gd (Function.update a d (q.1 + q.2))) ∧
          (K → Pg a q.1 q.2))).card : ℝ) ≤
      (Fintype.card (G d) : ℝ) ^ 2 * (univ.filter fun a : ∀ i, G i => a d = 0).card * (3 * c₁ + θ + c₂) := by
  set g : ℝ := (Fintype.card (G d) : ℝ) with hg
  have hg0 : 0 < g := by rw [hg]; exact_mod_cast Fintype.card_pos
  set M : ℝ := ((univ.filter fun a : ∀ i, G i => a d = 0).card : ℝ) with hM
  set D : ℝ := g ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hNM : N = g * M := by
    have := card_inv_mul d (univ : Finset (∀ i, G i)) (fun y t => by simp)
    rw [hN, hM, hg, ← Finset.card_univ (α := ∀ i, G i), this]
  obtain ⟨P, hP⟩ : ∃ P : (∀ i, G i) → Prop, P = fun x => x ∈ Wz ∧ ¬ Gd x := ⟨_, rfl⟩
  set Bd : Finset (∀ i, G i) := univ.filter (fun a : ∀ i, G i => a d = 0) with hBd
  -- the three exceptional families
  have hE1 := sum_fail_ell d P Prod.fst (fun F => sum_pairs_fst d F)
  have hE2 := sum_fail_ell d P Prod.snd (fun F => sum_pairs_snd d F)
  have hE3 := sum_fail_ell d P (fun q => q.1 + q.2) (fun F => sum_pairs_add d F)
  -- the pair-quasirandomness failures
  set n : (∀ i, G i) → ℝ := fun a => ((univ.filter fun ab : G d × G d => ¬ Pg a ab.1 ab.2).card : ℝ) with hn
  set T : Finset (∀ i, G i) := univ.filter fun y : ∀ i, G i => θ * D < n y with hTdef
  have hnT : ∀ a, n a ≤ θ * D + (if a ∈ T then D else 0) := by
    intro a
    by_cases ha : a ∈ T
    · rw [show (if a ∈ T then D else 0) = D by simp [ha]]
      have : n a ≤ D := by
        simp only [hn, hD, hg]
        calc ((univ.filter fun ab : G d × G d => ¬ Pg a ab.1 ab.2).card : ℝ)
            ≤ ((univ : Finset (G d × G d)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (Fintype.card (G d) : ℝ) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod]; push_cast; ring
      nlinarith
    · rw [show (if a ∈ T then D else 0) = 0 by simp [ha]]
      have : ¬ θ * D < n a := fun h => ha (by simp [hTdef, h])
      linarith [not_lt.1 this]
  have hTcard : (T.filter fun a => a d = 0).card ≤ c₂ * M := by
    have h1 := card_inv_mul d T (fun y t => by simpa [hTdef, hn] using hTinv y t)
    have h2 : (T.card : ℝ) ≤ c₂ * N := hT
    rw [hNM] at h2
    have : g * ((T.filter fun a => a d = 0).card : ℝ) ≤ g * (c₂ * M) := by nlinarith
    exact le_of_mul_le_mul_left this hg0
  -- the failing set is covered by the four families
  have hcover : ∀ a : ∀ i, G i,
      ((univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧ Function.update a d q.2 ∈ Wz ∧
        ¬ ((Function.update a d q.1 ∈ Wz ∧ Gd (Function.update a d q.1)) ∧
          (Function.update a d q.2 ∈ Wz ∧ Gd (Function.update a d q.2)) ∧
          (Function.update a d (q.1 + q.2) ∈ Wz ∧ Gd (Function.update a d (q.1 + q.2))) ∧
          (K → Pg a q.1 q.2))).card : ℝ) ≤
      ((univ.filter fun q : G d × G d => P (Function.update a d q.1)).card : ℝ) +
      ((univ.filter fun q : G d × G d => P (Function.update a d q.2)).card : ℝ) +
      ((univ.filter fun q : G d × G d => P (Function.update a d (q.1 + q.2))).card : ℝ) + n a := by
    intro a
    have hsub : (univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧ Function.update a d q.2 ∈ Wz ∧
        ¬ ((Function.update a d q.1 ∈ Wz ∧ Gd (Function.update a d q.1)) ∧
          (Function.update a d q.2 ∈ Wz ∧ Gd (Function.update a d q.2)) ∧
          (Function.update a d (q.1 + q.2) ∈ Wz ∧ Gd (Function.update a d (q.1 + q.2))) ∧
          (K → Pg a q.1 q.2))) ⊆
        (((univ.filter fun q : G d × G d => P (Function.update a d q.1)) ∪
          (univ.filter fun q : G d × G d => P (Function.update a d q.2))) ∪
          (univ.filter fun q : G d × G d => P (Function.update a d (q.1 + q.2)))) ∪
          (univ.filter fun ab : G d × G d => ¬ Pg a ab.1 ab.2) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨h1, h2, hnot⟩ := hq
      have h3 := (htc d a q.1 q.2).1 h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hP]
      tauto
    have c0 := Finset.card_le_card hsub
    have c1 := Finset.card_union_le (((univ.filter fun q : G d × G d => P (Function.update a d q.1)) ∪
          (univ.filter fun q : G d × G d => P (Function.update a d q.2))) ∪
          (univ.filter fun q : G d × G d => P (Function.update a d (q.1 + q.2))))
          (univ.filter fun ab : G d × G d => ¬ Pg a ab.1 ab.2)
    have c2 := Finset.card_union_le ((univ.filter fun q : G d × G d => P (Function.update a d q.1)) ∪
          (univ.filter fun q : G d × G d => P (Function.update a d q.2)))
          (univ.filter fun q : G d × G d => P (Function.update a d (q.1 + q.2)))
    have c3 := Finset.card_union_le (univ.filter fun q : G d × G d => P (Function.update a d q.1))
          (univ.filter fun q : G d × G d => P (Function.update a d q.2))
    have c0' := (Nat.cast_le (α := ℝ)).2 c0
    have c1' := (Nat.cast_le (α := ℝ)).2 c1
    have c2' := (Nat.cast_le (α := ℝ)).2 c2
    have c3' := (Nat.cast_le (α := ℝ)).2 c3
    push_cast at c0' c1' c2' c3'
    simp only [hn]
    linarith
  rw [← hBd] at hE1 hE2 hE3
  refine (Finset.sum_le_sum fun a _ => hcover a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hE1, hE2, hE3]
  have hsumn : ∑ a ∈ Bd, n a ≤ θ * D * M + D * ((T.filter fun a => a d = 0).card : ℝ) := by
    calc ∑ a ∈ Bd, n a ≤ ∑ a ∈ Bd, (θ * D + (if a ∈ T then D else 0)) := Finset.sum_le_sum fun a _ => hnT a
      _ = θ * D * M + ∑ a ∈ Bd, (if a ∈ T then D else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hM]; ring
      _ = θ * D * M + D * ((T.filter fun a => a d = 0).card : ℝ) := by
          congr 1
          have hfil : Bd ∩ T = T.filter (fun a => a d = 0) := by ext a; simp [hBd, and_comm]
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm, hfil]
  have hS' : ((univ.filter P).card : ℝ) ≤ c₁ * (g * M) := by
    have : univ.filter P = univ.filter fun x : ∀ i, G i => x ∈ Wz ∧ ¬ Gd x := by ext x; simp [hP]
    rw [this, ← hNM]; exact hS
  have hc₂ : D * ((T.filter fun a => a d = 0).card : ℝ) ≤ D * (c₂ * M) := mul_le_mul_of_nonneg_left hTcard hD0
  have : g * ((univ.filter P).card : ℝ) ≤ g * (c₁ * (g * M)) := mul_le_mul_of_nonneg_left hS' hg0.le
  have hDg : D = g ^ 2 := hD
  nlinarith [hsumn, hc₂, this]

end Count

end RestrictedAPInverse.Mil26E
