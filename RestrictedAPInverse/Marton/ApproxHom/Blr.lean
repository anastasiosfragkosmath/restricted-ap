module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# [Mil26] `invhomm`: stability of approximate homomorphisms near density `1`

If at least `(1 - ε) |G|³` triples `(x, y, a)` satisfy `x, y, x + a, y + a ∈ A` and
`φ(x+a) - φ(x) = φ(y+a) - φ(y)` with `ε ≤ 1/20`, then a global affine map `Φ` agrees with `φ` on at least
`(1 - 2 ε) |G|` points of `A` (`approxHom_near_one`).  This is a Blum-Luby-Rubinfeld argument for an
arbitrary pair of finite abelian groups `G`, `H`: `Φ(w)` is the plurality value of
`φ(p) + φ(q) - φ(p + q - w)` (`blr_mass`), and every identity is checked on a random tuple by a union bound.
It is used to handle `c` near `1`, where the `c^{O(1)}` bound of the Marton route is not enough.

New definitions: `goodRel` (the second-difference relation) and `blrVal` (the candidate value of the
affine map).
-/

@[expose] public section

open Finset Classical

namespace RestrictedAPInverse.Marton

lemma card_filter_equiv {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (e : X ≃ Y × Z)
    (P : Y → Prop) :
    #(univ.filter fun x => P (e x).1) = Fintype.card Z * #(univ.filter P) := by
  calc #(univ.filter fun x => P (e x).1) = #(univ.filter fun yz : Y × Z => P yz.1) :=
        Finset.card_equiv e (by intro x; simp)
    _ = #((univ.filter P) ×ˢ (univ : Finset Z)) := by
        congr 1; ext ⟨y, z⟩; simp
    _ = _ := by rw [Finset.card_product, Finset.card_univ, mul_comm]

lemma card_filter_equiv' {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (e : X ≃ Y × Z)
    (f : X → Y) (hf : ∀ x, (e x).1 = f x) (P : Y → Prop) [DecidablePred P]
    [DecidablePred fun x => P (f x)] :
    #(univ.filter fun x => P (f x)) = Fintype.card Z * #(univ.filter P) := by
  calc #(univ.filter fun x => P (f x)) = #(univ.filter fun yz : Y × Z => P yz.1) :=
        Finset.card_equiv e (by intro x; simp [hf])
    _ = #((univ.filter P) ×ˢ (univ : Finset Z)) := by
        congr 1; ext ⟨y, z⟩; simp
    _ = _ := by rw [Finset.card_product, Finset.card_univ, mul_comm]

section blr

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]

/-- The second-difference relation `φ(x+a) - φ(x) = φ(y+a) - φ(y)`. -/
def goodRel (φ : G → H) (x y a : G) : Prop := φ (x + a) - φ x = φ (y + a) - φ y

/-- The candidate value `φ p + φ q - φ (p + q - w)` of an affine map at `w`. -/
def blrVal (φ : G → H) (w p q : G) : H := φ p + φ q - φ (p + q - w)

lemma blr_collision (φ : G → H) (w : G) :
    (Fintype.card G : ℝ) ^ 4 -
        2 * (#(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) : ℝ) *
          Fintype.card G ≤
      #(univ.filter fun t : (G × G) × (G × G) =>
        blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2) := by
  set b := #(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) with hb
  let e1 : (G × G) × (G × G) ≃ (G × G × G) × G :=
    { toFun := fun t => ((t.1.2, t.2.2, t.1.1 - w), t.2.1)
      invFun := fun s => ((s.1.2.2 + w, s.1.1), (s.2, s.1.2.1))
      left_inv := by rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩; simp
      right_inv := by rintro ⟨⟨q, q', a⟩, p'⟩; simp }
  let e2 : (G × G) × (G × G) ≃ (G × G × G) × G :=
    { toFun := fun t => ((t.1.1, t.2.1, t.2.2 - w), t.1.2)
      invFun := fun s => ((s.1.1, s.2), (s.1.2.1, s.1.2.2 + w))
      left_inv := by rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩; simp
      right_inv := by rintro ⟨⟨q, q', a⟩, p'⟩; simp }
  have h1 : #(univ.filter fun x => ¬ goodRel φ (e1 x).1.1 (e1 x).1.2.1 (e1 x).1.2.2) =
      Fintype.card G * b :=
    by rw [hb]; convert card_filter_equiv e1 (fun u : G × G × G => ¬ goodRel φ u.1 u.2.1 u.2.2)
  have h2 : #(univ.filter fun x => ¬ goodRel φ (e2 x).1.1 (e2 x).1.2.1 (e2 x).1.2.2) =
      Fintype.card G * b :=
    by rw [hb]; convert card_filter_equiv e2 (fun u : G × G × G => ¬ goodRel φ u.1 u.2.1 u.2.2)
  have hsub : (univ.filter fun t : (G × G) × (G × G) =>
        ¬ blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2) ⊆
      (univ.filter fun x => ¬ goodRel φ (e1 x).1.1 (e1 x).1.2.1 (e1 x).1.2.2) ∪
      (univ.filter fun x => ¬ goodRel φ (e2 x).1.1 (e2 x).1.2.1 (e2 x).1.2.2) := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩ ht
    simp only [mem_filter, mem_univ, true_and, mem_union] at ht ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨R1, R2⟩ := hcon
    apply ht
    simp only [e1, e2, Equiv.coe_fn_mk, goodRel] at R1 R2
    have a1 : q + (p - w) = p + q - w := by abel
    have a2 : q' + (p - w) = p + q' - w := by abel
    have a3 : p + (q' - w) = p + q' - w := by abel
    have a4 : p' + (q' - w) = p' + q' - w := by abel
    rw [a1, a2] at R1
    rw [a3, a4] at R2
    unfold blrVal
    linear_combination (norm := abel) -R1 - R2
  have hc := Finset.card_le_card hsub
  have hc2 := hc.trans (Finset.card_union_le _ _)
  rw [h1, h2] at hc2
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset ((G × G) × (G × G))))
    (fun t : (G × G) × (G × G) => blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod] at hsum
  have hN : (#(univ.filter fun t : (G × G) × (G × G) =>
        blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2) : ℝ) +
      #(univ.filter fun t : (G × G) × (G × G) =>
        ¬ blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2) =
      (Fintype.card G : ℝ) ^ 4 := by
    rw [← Nat.cast_add, hsum]; push_cast; ring
  have hc3 : (#(univ.filter fun t : (G × G) × (G × G) =>
        ¬ blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2) : ℝ) ≤
      2 * b * Fintype.card G := by
    have : (#(univ.filter fun t : (G × G) × (G × G) =>
        ¬ blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2) : ℝ) ≤
        (Fintype.card G * b + Fintype.card G * b : ℕ) := by exact_mod_cast hc2
    push_cast at this; linarith
  linarith

lemma blr_mass (φ : G → H) {ε : ℝ}
    (hb : (#(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) : ℝ) ≤
      ε * (Fintype.card G : ℝ) ^ 3) (w : G) :
    ∃ v : H, (1 - 2 * ε) * (Fintype.card G : ℝ) ^ 2 ≤
      #(univ.filter fun pq : G × G => blrVal φ w pq.1 pq.2 = v) := by
  have hcol := blr_collision φ w
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsum : (#(univ.filter fun t : (G × G) × (G × G) =>
        blrVal φ w t.1.1 t.1.2 = blrVal φ w t.2.1 t.2.2) : ℝ) =
      ∑ pq : G × G, (#(univ.filter fun pq' : G × G =>
        blrVal φ w pq'.1 pq'.2 = blrVal φ w pq.1 pq.2) : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [eq_comm]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ pq : G × G, (#(univ.filter fun pq' : G × G =>
        blrVal φ w pq'.1 pq'.2 = blrVal φ w pq.1 pq.2) : ℝ) <
      ∑ _pq : G × G, (1 - 2 * ε) * (Fintype.card G : ℝ) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨(0, 0), mem_univ _⟩ fun pq _ =>
      hcon (blrVal φ w pq.1 pq.2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul] at hlt
  push_cast at hlt
  nlinarith [hb, hcol, hsum]

lemma blr_fixed (φ : G → H) (a0 : G) :
    (Fintype.card G : ℝ) *
        #(univ.filter fun xy : G × G => ¬ goodRel φ xy.1 xy.2 a0) ≤
      2 * #(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) := by
  let e0 : G × G × G ≃ (G × G) × G := (Equiv.prodAssoc G G G).symm
  have h0 : #(univ.filter fun t : G × G × G => ¬ goodRel φ (e0 t).1.1 (e0 t).1.2 a0) =
      Fintype.card G * #(univ.filter fun xy : G × G => ¬ goodRel φ xy.1 xy.2 a0) := by
    convert card_filter_equiv e0 (fun xy : G × G => ¬ goodRel φ xy.1 xy.2 a0)
  let f1 : G × G × G ≃ G × G × G :=
    { toFun := fun t => (t.2.2, t.2.1, t.1 + a0 - t.2.2)
      invFun := fun s => (s.2.2 + s.1 - a0, s.2.1, s.1)
      left_inv := by rintro ⟨x, y, z⟩; simp
      right_inv := by rintro ⟨z, y, b⟩; simp }
  let f2 : G × G × G ≃ G × G × G :=
    { toFun := fun t => (t.2.2, t.1, t.2.1 + a0 - t.2.2)
      invFun := fun s => (s.2.1, s.2.2 + s.1 - a0, s.1)
      left_inv := by rintro ⟨x, y, z⟩; simp
      right_inv := by rintro ⟨z, y, b⟩; simp }
  have c1 : #(univ.filter fun t : G × G × G => ¬ goodRel φ (f1 t).1 (f1 t).2.1 (f1 t).2.2) =
      #(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) :=
    Finset.card_equiv f1 (by intro t; simp)
  have c2 : #(univ.filter fun t : G × G × G => ¬ goodRel φ (f2 t).1 (f2 t).2.1 (f2 t).2.2) =
      #(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) :=
    Finset.card_equiv f2 (by intro t; simp)
  have hsub : (univ.filter fun t : G × G × G => ¬ goodRel φ (e0 t).1.1 (e0 t).1.2 a0) ⊆
      (univ.filter fun t : G × G × G => ¬ goodRel φ (f1 t).1 (f1 t).2.1 (f1 t).2.2) ∪
      (univ.filter fun t : G × G × G => ¬ goodRel φ (f2 t).1 (f2 t).2.1 (f2 t).2.2) := by
    rintro ⟨x, y, z⟩ ht
    simp only [mem_filter, mem_univ, true_and, mem_union] at ht ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨R1, R2⟩ := hcon
    apply ht
    simp only [f1, f2, e0, Equiv.coe_fn_mk, goodRel, Equiv.prodAssoc, Equiv.coe_fn_symm_mk] at R1 R2 ⊢
    have a1 : z + (x + a0 - z) = x + a0 := by abel
    have a2 : z + (y + a0 - z) = y + a0 := by abel
    have a3 : y + (x + a0 - z) = x + (y + a0 - z) := by abel
    rw [a1, a3] at R1
    rw [a2] at R2
    linear_combination (norm := abel) R1 - R2
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [h0, c1, c2] at this
  have : (Fintype.card G * #(univ.filter fun xy : G × G => ¬ goodRel φ xy.1 xy.2 a0) : ℕ) ≤
      #(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) +
      #(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) := this
  have h' : ((Fintype.card G * #(univ.filter fun xy : G × G => ¬ goodRel φ xy.1 xy.2 a0) : ℕ) : ℝ) ≤
      ((#(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) +
      #(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at h'
  linarith

lemma blr_agree (A : Finset G) (φ Φ : G → H) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    (T : Finset (G × G × G))
    (hTmem : ∀ t, t ∈ T ↔ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
      goodRel φ t.1 t.2.1 t.2.2)
    (hT : (1 - ε) * (Fintype.card G : ℝ) ^ 3 ≤ #T)
    (hΦ : ∀ w, (1 - 2 * ε) * (Fintype.card G : ℝ) ^ 2 ≤
      #(univ.filter fun pq : G × G => blrVal φ w pq.1 pq.2 = Φ w)) :
    (1 - 2 * ε) * (Fintype.card G : ℝ) ≤ #(A.filter fun x => φ x = Φ x) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Fintype.card G : ℝ) := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  rw [← hNdef] at hT hΦ ⊢
  obtain ⟨tx, htx⟩ : ∃ tx : G → ℕ, ∀ x, tx x = #(T.filter fun t => t.1 = x) :=
    ⟨_, fun _ => rfl⟩
  have hagree : ∀ x, 2 * ε * N ^ 2 < (tx x : ℝ) → x ∈ A ∧ φ x = Φ x := by
    intro x hx
    have hpos : 0 < tx x := by
      have : (0 : ℝ) < tx x := lt_of_le_of_lt (by positivity) hx
      exact_mod_cast this
    rw [htx] at hpos
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter, hTmem] at ht
    refine ⟨ht.2 ▸ ht.1.1, ?_⟩
    obtain ⟨S1, hS1def⟩ : ∃ S1 : Finset (G × G),
        S1 = univ.filter fun pq : G × G => (x, pq.1, pq.2 - x) ∈ T := ⟨_, rfl⟩
    have hS1 : #S1 = tx x := by
      rw [htx]
      refine Finset.card_nbij' (fun pq => (x, pq.1, pq.2 - x)) (fun t => (t.2.1, t.2.2 + x))
        ?_ ?_ ?_ ?_
      · intro pq hpq
        rw [hS1def] at hpq
        simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and] at hpq ⊢
        exact ⟨hpq, trivial⟩
      · intro t ht'
        simp only [Finset.mem_coe, Finset.mem_filter] at ht'
        rw [hS1def]
        simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and]
        obtain ⟨h1, h2⟩ := ht'
        have : (x, t.2.1, t.2.2 + x - x) = t := by
          rw [← h2]; simp
        rw [this]; exact h1
      · rintro ⟨p, q⟩ _; simp
      · rintro ⟨y, z, w⟩ ht'
        simp only [Finset.mem_coe, Finset.mem_filter] at ht'
        have : y = x := ht'.2
        subst this
        simp
    have hS2 := hΦ x
    obtain ⟨S2, hS2def⟩ : ∃ S2 : Finset (G × G),
        S2 = univ.filter fun pq : G × G => blrVal φ x pq.1 pq.2 = Φ x := ⟨_, rfl⟩
    rw [← hS2def] at hS2
    have hnd : ¬ Disjoint S1 S2 := by
      intro hd
      have h1 := Finset.card_union_of_disjoint hd
      have h2 : #(S1 ∪ S2) ≤ Fintype.card (G × G) := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (subset_univ _)
      rw [Fintype.card_prod] at h2
      have h3 : ((#S1 : ℕ) : ℝ) + #S2 ≤ N ^ 2 := by
        have : (#S1 + #S2 : ℕ) ≤ Fintype.card G * Fintype.card G := h1 ▸ h2
        have h4 : ((#S1 + #S2 : ℕ) : ℝ) ≤ ((Fintype.card G * Fintype.card G : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at h4; rw [hNdef]; nlinarith
      rw [hS1] at h3
      nlinarith
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨⟨p, q⟩, h1, h2⟩ := hnd
    rw [hS1def] at h1
    rw [hS2def] at h2
    simp only [mem_filter, mem_univ, true_and, hTmem] at h1 h2
    have R := h1.2.2.2.2
    unfold goodRel at R
    have e1 : x + (q - x) = q := by abel
    have e2 : p + (q - x) = p + q - x := by abel
    simp only [e1, e2] at R
    rw [← h2]
    unfold blrVal
    linear_combination (norm := abel) -R
  obtain ⟨Z, hZdef⟩ : ∃ Z : Finset G, Z = univ.filter fun x => (tx x : ℝ) ≤ 2 * ε * N ^ 2 :=
    ⟨_, rfl⟩
  have hsum : #T = ∑ x, tx x := by
    simp only [htx]
    exact Finset.card_eq_sum_card_fiberwise (f := fun t : G × G × G => t.1) (t := univ)
      (fun _ _ => mem_univ _)
  have htxle : ∀ x, (tx x : ℝ) ≤ N ^ 2 := by
    intro x
    have : tx x ≤ Fintype.card (G × G) := by
      rw [← Finset.card_univ (α := G × G), htx]
      refine Finset.card_le_card_of_injOn (fun t => (t.2.1, t.2.2)) (by intro t _; simp) ?_
      intro t ht t' ht' h
      simp only [Finset.mem_coe, Finset.mem_filter] at ht ht'
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ht.2.trans ht'.2.symm) (Prod.ext h.1 h.2)
    have h' : (tx x : ℝ) ≤ (Fintype.card (G × G) : ℝ) := by exact_mod_cast this
    rw [Fintype.card_prod] at h'
    push_cast at h'
    rw [hNdef]; nlinarith
  have hs : (#T : ℝ) = ∑ x, (tx x : ℝ) := by rw [hsum]; push_cast; rfl
  have hs2 := Finset.sum_filter_add_sum_filter_not (univ : Finset G)
    (fun x => (tx x : ℝ) ≤ 2 * ε * N ^ 2) (fun x => (tx x : ℝ))
  rw [← hZdef] at hs2
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset G))
    (fun x => (tx x : ℝ) ≤ 2 * ε * N ^ 2)
  rw [Finset.card_univ, ← hZdef] at hc
  obtain ⟨W, hWdef⟩ : ∃ W : Finset G, W = univ.filter fun x => ¬ (tx x : ℝ) ≤ 2 * ε * N ^ 2 :=
    ⟨_, rfl⟩
  rw [← hWdef] at hc hs2
  have hcr : (#Z : ℝ) + #W = N := by
    rw [hNdef, ← Nat.cast_add, hc]
  have hA1 : ∑ x ∈ Z, (tx x : ℝ) ≤ #Z * (2 * ε * N ^ 2) := by
    calc _ ≤ ∑ x ∈ Z, 2 * ε * N ^ 2 := Finset.sum_le_sum fun x hx => by
            rw [hZdef] at hx; exact (mem_filter.1 hx).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hA2 : ∑ x ∈ W, (tx x : ℝ) ≤ #W * N ^ 2 := by
    calc _ ≤ ∑ x ∈ W, N ^ 2 := Finset.sum_le_sum fun x _ => htxle x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have key : (#Z : ℝ) * (1 - 2 * ε) * N ^ 2 ≤ ε * N ^ 3 := by nlinarith
  have key2 : (#Z : ℝ) * (1 - 2 * ε) ≤ ε * N := by
    have : ((#Z : ℝ) * (1 - 2 * ε)) * N ^ 2 ≤ (ε * N) * N ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hZcard : (#Z : ℝ) ≤ 2 * ε * N := by
    have : (0 : ℝ) ≤ #Z := by positivity
    nlinarith
  have hsub : W ⊆ A.filter fun x => φ x = Φ x := by
    intro x hx
    rw [hWdef] at hx
    simp only [mem_filter, mem_univ, true_and, not_le] at hx
    obtain ⟨h1, h2⟩ := hagree x hx
    exact mem_filter.2 ⟨h1, h2⟩
  have hle : (#W : ℝ) ≤ #(A.filter fun x => φ x = Φ x) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- Stability of approximate homomorphisms when `c` is close to `1` (a Blum-Luby-Rubinfeld
type argument): `1 - 2 ε` of the group agrees with a global affine map. -/
theorem approxHom_near_one (A : Finset G) (φ : G → H) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    (hT : (1 - ε) * (Fintype.card G : ℝ) ^ 3 ≤ (#(univ.filter fun t : G × G × G =>
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
        φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1) : ℝ)) :
    ∃ Φ : G → H, (∀ a b c : G, Φ (a + b - c) = Φ a + Φ b - Φ c) ∧
      (1 - 2 * ε) * (Fintype.card G : ℝ) ≤ #(A.filter fun x => φ x = Φ x) := by
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  set T := univ.filter fun t : G × G × G =>
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
        φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1 with hTdef
  have hbad : (#(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) : ℝ) ≤
      ε * N ^ 3 := by
    have hsub : T ⊆ univ.filter fun t : G × G × G => goodRel φ t.1 t.2.1 t.2.2 := by
      intro t ht
      simp only [hTdef, mem_filter, mem_univ, true_and] at ht ⊢
      exact ht.2.2.2.2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (G × G × G))) (fun t : G × G × G => goodRel φ t.1 t.2.1 t.2.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod] at h2
    have h3 : ((#T : ℕ) : ℝ) ≤ ((#(univ.filter fun t : G × G × G => goodRel φ t.1 t.2.1 t.2.2) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h4 : ((#(univ.filter fun t : G × G × G => goodRel φ t.1 t.2.1 t.2.2) : ℕ) : ℝ) +
        (#(univ.filter fun t : G × G × G => ¬ goodRel φ t.1 t.2.1 t.2.2) : ℝ) = N ^ 3 := by
      rw [hNdef, ← Nat.cast_add, h2]; push_cast; ring
    nlinarith
  choose Φ hΦ using blr_mass φ hbad
  refine ⟨Φ, ?_, ?_⟩
  · -- affineness
    intro a b c
    let X := (G × G) × (G × G)
    have hmass : ∀ w, (#(univ.filter fun pq : G × G => ¬ blrVal φ w pq.1 pq.2 = Φ w) : ℝ) ≤
        2 * ε * N ^ 2 := by
      intro w
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (G × G)))
        (fun pq : G × G => blrVal φ w pq.1 pq.2 = Φ w)
      rw [Finset.card_univ, Fintype.card_prod] at h
      have h' : (#(univ.filter fun pq : G × G => blrVal φ w pq.1 pq.2 = Φ w) : ℝ) +
          (#(univ.filter fun pq : G × G => ¬ blrVal φ w pq.1 pq.2 = Φ w) : ℝ) = N ^ 2 := by
        rw [hNdef, ← Nat.cast_add, h]; push_cast; ring
      have := hΦ w
      nlinarith
    have hfix : (#(univ.filter fun xy : G × G => ¬ goodRel φ xy.1 xy.2 (a - c)) : ℝ) ≤
        2 * ε * N ^ 2 := by
      have := blr_fixed φ (a - c)
      have h2 : N * (#(univ.filter fun xy : G × G => ¬ goodRel φ xy.1 xy.2 (a - c)) : ℝ) ≤
          2 * (ε * N ^ 3) := by nlinarith
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_left hcon hN]
    let E1 : Finset X := univ.filter fun t => ¬ blrVal φ a t.1.1 t.1.2 = Φ a
    let E3 : Finset X := univ.filter fun t => ¬ blrVal φ c t.1.1 t.1.2 = Φ c
    let E2 : Finset X := univ.filter fun t => ¬ blrVal φ b t.2.1 t.2.2 = Φ b
    let E4 : Finset X := univ.filter fun t => ¬ blrVal φ (a + b - c) t.2.1 t.2.2 = Φ (a + b - c)
    let E5 : Finset X := univ.filter fun t =>
      ¬ goodRel φ (t.1.1 + t.1.2 - a) (t.2.1 + t.2.2 - b - (a - c)) (a - c)
    have cX : (Fintype.card X : ℝ) = N ^ 4 := by
      simp only [X, Fintype.card_prod, hNdef]; push_cast; ring
    have cG2 : (Fintype.card (G × G) : ℝ) = N ^ 2 := by
      simp only [Fintype.card_prod, hNdef]; push_cast; ring
    have cE1 : (#E1 : ℝ) ≤ 2 * ε * N ^ 4 := by
      have h : #E1 = Fintype.card (G × G) *
          #(univ.filter fun pq : G × G => ¬ blrVal φ a pq.1 pq.2 = Φ a) :=
        card_filter_equiv' (Equiv.refl X) (fun t => t.1) (fun _ => rfl) (fun pq : G × G => ¬ blrVal φ a pq.1 pq.2 = Φ a)
      rw [h]; push_cast; rw [cG2]; nlinarith [hmass a]
    have cE3 : (#E3 : ℝ) ≤ 2 * ε * N ^ 4 := by
      have h : #E3 = Fintype.card (G × G) *
          #(univ.filter fun pq : G × G => ¬ blrVal φ c pq.1 pq.2 = Φ c) :=
        card_filter_equiv' (Equiv.refl X) (fun t => t.1) (fun _ => rfl) (fun pq : G × G => ¬ blrVal φ c pq.1 pq.2 = Φ c)
      rw [h]; push_cast; rw [cG2]; nlinarith [hmass c]
    have cE2 : (#E2 : ℝ) ≤ 2 * ε * N ^ 4 := by
      have h : #E2 = Fintype.card (G × G) *
          #(univ.filter fun pq : G × G => ¬ blrVal φ b pq.1 pq.2 = Φ b) :=
        card_filter_equiv' (Equiv.prodComm (G × G) (G × G)) (fun t => t.2) (fun _ => rfl)
          (fun pq : G × G => ¬ blrVal φ b pq.1 pq.2 = Φ b)
      rw [h]; push_cast; rw [cG2]; nlinarith [hmass b]
    have cE4 : (#E4 : ℝ) ≤ 2 * ε * N ^ 4 := by
      have h : #E4 = Fintype.card (G × G) *
          #(univ.filter fun pq : G × G => ¬ blrVal φ (a + b - c) pq.1 pq.2 = Φ (a + b - c)) :=
        card_filter_equiv' (Equiv.prodComm (G × G) (G × G)) (fun t => t.2) (fun _ => rfl)
          (fun pq : G × G => ¬ blrVal φ (a + b - c) pq.1 pq.2 = Φ (a + b - c))
      rw [h]; push_cast; rw [cG2]; nlinarith [hmass (a + b - c)]
    have cE5 : (#E5 : ℝ) ≤ 2 * ε * N ^ 4 := by
      let e5 : X ≃ (G × G) × (G × G) :=
        { toFun := fun t => ((t.1.1 + t.1.2 - a, t.2.1 + t.2.2 - b - (a - c)), (t.1.2, t.2.2))
          invFun := fun s => ((s.1.1 + a - s.2.1, s.2.1), (s.1.2 + b + (a - c) - s.2.2, s.2.2))
          left_inv := by
            rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩
            ext <;> (try simp) <;> (try abel)
          right_inv := by
            rintro ⟨⟨u, w⟩, ⟨q, q'⟩⟩
            ext <;> (try simp) <;> (try abel) }
      have h : #E5 = Fintype.card (G × G) *
          #(univ.filter fun uw : G × G => ¬ goodRel φ uw.1 uw.2 (a - c)) :=
        card_filter_equiv' e5 (fun t => (t.1.1 + t.1.2 - a, t.2.1 + t.2.2 - b - (a - c))) (fun _ => rfl)
          (fun uw : G × G => ¬ goodRel φ uw.1 uw.2 (a - c))
      rw [h]; push_cast; rw [cG2]; nlinarith [hfix]
    have hex : ∃ t : X, t ∉ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
      by_contra hcon
      push Not at hcon
      have h1 : (univ : Finset X) ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := fun t _ => hcon t
      have h2 := (Finset.card_le_card h1).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              (Finset.card_union_le _ _) _)) _)) _))
      rw [Finset.card_univ] at h2
      have h3 : (Fintype.card X : ℝ) ≤ (#E1 : ℝ) + #E2 + #E3 + #E4 + #E5 := by
        exact_mod_cast h2
      rw [cX] at h3
      have : (0 : ℝ) < N ^ 4 := by positivity
      nlinarith
    obtain ⟨⟨⟨p, q⟩, ⟨p', q'⟩⟩, ht⟩ := hex
    simp only [E1, E2, E3, E4, E5, mem_union, mem_filter, mem_univ, true_and, not_or,
      not_not] at ht
    obtain ⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, R⟩ := ht
    unfold goodRel at R
    have k1 : p + q - a + (a - c) = p + q - c := by abel
    have k2 : p' + q' - b - (a - c) + (a - c) = p' + q' - b := by abel
    have k3 : p' + q' - b - (a - c) = p' + q' - (a + b - c) := by abel
    rw [k1, k2, k3] at R
    unfold blrVal at v1 v2 v3 v4
    rw [← v1, ← v2, ← v3, ← v4]
    linear_combination (norm := abel) -R
  · -- agreement
    refine blr_agree A φ Φ hε0 hε T ?_ ?_ ?_
    · intro t; rw [hTdef, mem_filter]; simp [goodRel]
    · exact hT
    · intro w; have := hΦ w; exact this

end blr


end RestrictedAPInverse.Marton
