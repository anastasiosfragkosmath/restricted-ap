module

public import RestrictedAPInverse.Mil26E.PassStepFace
public import RestrictedAPInverse.Mil26E.PassStepMain

/-!
# [Mil26] §2.3: Proposition 2', both conclusions for one `X`

Proposition `mlmaps-pass-step-proposition` (arXiv:2609.33733v2/multihom2.tex L711-L735), in a corrected form
(Proposition 2').

`mlmaps_pass_step` is Proposition 2': under the strong induction hypothesis (Theorem 4 for all arities `1 ≤ n ≤ k`,
`hIH`, a source premise) there are constants `C, e > 0` (depending on `p, k` only, chosen before the spaces) such that for
`A ⊆ G_{[0,k]}` of density `c` and a Freiman multihomomorphism `φ` on `A` there are `X ⊆ G_0`, multilinear `φ_x` (`x ∈ X`),
`t ∈ G_{[k]}`, a multiaffine `ψ : G_{[0,k]} → H` and sets `Y_x ⊆ G_{[k]}` (`x ∈ X`) with

* (1) at least `eplog(c)|G_0|³` additive quadruples in `X` with `|Z(φ_{x₁} - φ_{x₂} + φ_{x₃} - φ_{x₄})| ≥ eplog(c)|G_{[k]}|`;
* (2) for every `x ∈ X`: `|Y_x| ≥ eplog(c)|G_{[k]}|` and for every `y ∈ Y_x`: `(x, y + t) ∈ A` and
  `φ_x(y) = φ(x, y + t) + ψ(x, y)`;

with `eplog(c) = qpLower C e c`. The proof runs as follows:

1. `slice_affine_maps` (`PassStepMain`): popular slices `X₀`, multiaffine `Φ_x`, agreement sets `S_x`;
2. `cube_count_le` (`PassStepCube`): each `x ∈ X₀` has `≥ ε^{2^k} N²` cube pairs `(w, z)` in `S_x`;
3. `exists_good_t`: one `t` for all `x` (pigeonhole on the total mass), `R₀ = cubeSlice X₀ S t` of density `(c/2) ε^{2^k}`;
4. the identity `multilinPart_univ_sub_eq_mixedDiff` (`PassStepIdent`) on the corners `(w_K, t_{K^c})`;
5. the face-agreement lemma `face_agreement` (`PassStepFace`) applied with `s = t`, `R = R₀`: `R' ⊆ R₀` and multiaffine `Ψ_K`;
   `ψ(z) = ∑_{K ⊊ [k]} (-1)^{k-|K|} Ψ_K(z + (0, t))` is multiaffine (`isMultiaffine_shift`, `_zsmul`, `_sum`);
6. the refined `X = {x : |R'_x| ≥ (ρ'/2)N}` (`card_popular_fst`) and `Y_x = {y : (x, y + t) ∈ R'}` (`card_fiber_shift`);
7. conclusion (1) is redone on `X` by mass (`card_goodQuads`, `card_zero_ge`, which take an arbitrary `X`).

The constants are one `qpLower C e` below `min {ρ'/2, (δ⁴/2)^{2^k}}`, a quasipolynomial in `c` by `QPL.mul/pow/comp/min`.
The hypothesis `1 ≤ k` is the source's `k ≥ 1` (it is needed to apply `slice_affine_maps` at arity `k`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Mil26E

section Helpers

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- Composition of a multiaffine map with a translation is multiaffine. -/
lemma isMultiaffine_shift {f : (∀ i, G i) → H} (hf : IsMultiaffine f) (a : ∀ i, G i) :
    IsMultiaffine (fun z => f (z + a)) := by
  intro d z u v w
  have e : ∀ x : G d, Function.update z d x + a = Function.update (z + a) d (x + a d) := by
    intro x
    funext i
    by_cases h : i = d
    · subst h; simp
    · simp [Function.update_of_ne h]
  simp only [e]
  have := hf d (z + a) (u + a d) (v + a d) (w + a d)
  rw [show u + v - w + a d = u + a d + (v + a d) - (w + a d) by abel]
  exact this

lemma isMultiaffine_zsmul {f : (∀ i, G i) → H} (hf : IsMultiaffine f) (n : ℤ) :
    IsMultiaffine (fun z => n • f z) := by
  intro d z u v w
  simp only [hf d z u v w, smul_sub, smul_add]

lemma isMultiaffine_sum {J : Type*} (s : Finset J) {f : J → (∀ i, G i) → H} (hf : ∀ j ∈ s, IsMultiaffine (f j)) :
    IsMultiaffine (fun z => ∑ j ∈ s, f j z) := by
  intro d z u v w
  simp only [Finset.sum_add_distrib.symm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j hj => hf j hj d z u v w

end Helpers

section Cube

variable {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]

set_option linter.unusedSectionVars false

lemma cons_add_cons (x x' : G 0) (y y' : ∀ i : Fin k, G i.succ) :
    (Fin.cons x y : ∀ i, G i) + Fin.cons x' y' = Fin.cons (x + x') (y + y') := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The pairs `(x, w)`, `x ∈ X₀`, all of whose `2^k` mixed points `(w_K, t_{K^c})` lie in `S x`. -/
def cubeSlice (X₀ : Finset (G 0)) (S : G 0 → Finset (∀ i : Fin k, G i.succ)) (t : ∀ i : Fin k, G i.succ) :
    Finset (G 0 × ∀ i : Fin k, G i.succ) :=
  (X₀ ×ˢ Finset.univ).filter fun q => ∀ K : Finset (Fin k), K.piecewise q.2 t ∈ S q.1

lemma sum_card_cubeSlice (X₀ : Finset (G 0)) (S : G 0 → Finset (∀ i : Fin k, G i.succ)) :
    ∑ t, (cubeSlice X₀ S t).card = ∑ x ∈ X₀, cubeCount (G := fun i : Fin k => G i.succ) (S x) := by
  have h1 : ∀ t, (cubeSlice X₀ S t).card =
      ∑ x ∈ X₀, ∑ w : ∀ i : Fin k, G i.succ, if (∀ K : Finset (Fin k), K.piecewise w t ∈ S x) then 1 else 0 := by
    intro t
    unfold cubeSlice
    rw [Finset.card_filter, Finset.sum_product]
  have h2 : ∀ x, cubeCount (G := fun i : Fin k => G i.succ) (S x) =
      ∑ w : ∀ i : Fin k, G i.succ, ∑ t : ∀ i : Fin k, G i.succ,
        if (∀ K : Finset (Fin k), K.piecewise w t ∈ S x) then 1 else 0 := by
    intro x
    unfold cubeCount
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end Cube

section Counting

variable {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]

/-- **Pigeonhole on `t`** (Step 3): if every `x ∈ X₀` has at least `β N²` cube pairs in `S x`, some `t` has
`|cubeSlice X₀ S t| ≥ |X₀| β N`. -/
lemma exists_good_t (X₀ : Finset (G 0)) (S : G 0 → Finset (∀ i : Fin k, G i.succ)) (β : ℝ)
    (hβ : ∀ x ∈ X₀, β * (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) ^ 2 ≤
      (cubeCount (G := fun i : Fin k => G i.succ) (S x) : ℝ)) :
    ∃ t : ∀ i : Fin k, G i.succ, (X₀.card : ℝ) * β * Fintype.card (∀ i : Fin k, G i.succ) ≤
      ((cubeSlice X₀ S t).card : ℝ) := by
  set N : ℕ := Fintype.card (∀ i : Fin k, G i.succ) with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ t : ∀ i : Fin k, G i.succ, ((cubeSlice X₀ S t).card : ℝ)) =
      ∑ x ∈ X₀, (cubeCount (G := fun i : Fin k => G i.succ) (S x) : ℝ) := by
    exact_mod_cast sum_card_cubeSlice X₀ S
  have hle : (∑ _t : ∀ i : Fin k, G i.succ, (X₀.card : ℝ) * β * N) ≤
      ∑ t : ∀ i : Fin k, G i.succ, ((cubeSlice X₀ S t).card : ℝ) := by
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    calc (N : ℝ) * ((X₀.card : ℝ) * β * N) = ∑ _x ∈ X₀, β * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hβ
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := ∀ i : Fin k, G i.succ)) hle
  exact ⟨t, ht⟩

/-- Popular `x` (Step 6): `X = {x : |R'_x| ≥ (ρ'/2) N}` has `|X| ≥ (ρ'/2) |G_0|`. -/
lemma card_popular_fst (R : Finset (G 0 × ∀ i : Fin k, G i.succ)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hR : ρ * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ R.card) :
    ρ / 2 * Fintype.card (G 0) ≤
      ((Finset.univ.filter fun x : G 0 =>
        ρ / 2 * (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) ≤ ((R.filter fun q => q.1 = x).card : ℝ)).card : ℝ) := by
  have := (popular_projection (Prod.fst : G 0 × (∀ i : Fin k, G i.succ) → G 0)
    (Fintype.card (∀ i : Fin k, G i.succ)) Fintype.card_pos R ?_ ?_ ρ hρ ?_).1
  · exact this
  · intro x
    refine (Finset.card_le_card_of_injOn (fun q => q.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_).trans
      (by rw [Finset.card_univ])
    intro q hq q' hq' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
    exact Prod.ext (hq.2.trans hq'.2.symm) h
  · rw [Fintype.card_prod]
  · rw [Fintype.card_prod]; exact_mod_cast hR

lemma card_fiber_shift (R : Finset (G 0 × ∀ i : Fin k, G i.succ)) (t : ∀ i : Fin k, G i.succ) (x : G 0) :
    (R.filter fun q => q.1 = x).card ≤ (Finset.univ.filter fun y : ∀ i : Fin k, G i.succ => (x, y + t) ∈ R).card := by
  refine Finset.card_le_card_of_injOn (fun q => q.2 - t) ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have : (x, q.2 - t + t) = q := by rw [sub_add_cancel, ← hq.2]
    rw [this]; exact hq.1
  · intro q hq q' hq' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
    exact Prod.ext (hq.2.trans hq'.2.symm) (sub_left_inj.1 h)

end Counting

section Main

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

set_option linter.unusedSectionVars false

/-- **`mlmaps-pass-step-proposition`** ([Mil26] L711-L735), in the corrected form Proposition 2'
(both conclusions for one and the same `X`). The induction hypothesis
`hIH` (Theorem 4 for the arities `1 ≤ n ≤ k`) is the source premise. -/
theorem mlmaps_pass_step (hk : 1 ≤ k) (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ A.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (A : Set (∀ i, G i)) φ →
          ∃ (X : Finset (G 0)) (φx : G 0 → (∀ i : Fin k, G i.succ) → H) (t : ∀ i : Fin k, G i.succ)
            (ψ : (∀ i, G i) → H) (Y : G 0 → Finset (∀ i : Fin k, G i.succ)),
            IsMultiaffine ψ ∧ (∀ x ∈ X, IsMultilinearOn Set.univ (φx x)) ∧
            (∃ Q : Finset (G 0 × G 0 × G 0 × G 0),
              qpLower C e c * (Fintype.card (G 0) : ℝ) ^ 3 ≤ Q.card ∧
              ∀ q ∈ Q, q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.1 = q.2.1 + q.2.2.2 ∧
                qpLower C e c * Fintype.card (∀ i : Fin k, G i.succ) ≤
                  ((Finset.univ.filter fun y => φx q.1 y - φx q.2.1 y + φx q.2.2.1 y - φx q.2.2.2 y = 0).card : ℝ)) ∧
            ∀ x ∈ X, qpLower C e c * Fintype.card (∀ i : Fin k, G i.succ) ≤ (Y x).card ∧
              ∀ y ∈ Y x, (Fin.cons x (y + t) : ∀ i, G i) ∈ A ∧
                φx x y = φ (Fin.cons x (y + t)) + ψ (Fin.cons x y) := by
  obtain ⟨C₀, e₀, hC₀, he₀, hS⟩ := slice_affine_maps (hIH k hk le_rfl)
  obtain ⟨CF, eF, hCF, heF, hFL⟩ := face_agreement hIH
  -- the quasipolynomial bookkeeping
  have hq₀ : QPL (fun c => qpLower C₀ e₀ c) := ⟨C₀, e₀, hC₀, he₀, fun _ _ _ => le_rfl⟩
  have hqF : QPL (fun c => qpLower CF eF c) := ⟨CF, eF, hCF, heF, fun _ _ _ => le_rfl⟩
  have hε : QPL (fun c => qpLower C₀ e₀ (c / 2)) := hq₀.half_arg
  have hρ₀ : QPL (fun c => c / 2 * qpLower C₀ e₀ (c / 2) ^ 2 ^ k) := QPL.half.mul (hε.pow _)
  have hρ₀1 : ∀ c : ℝ, 0 < c → c ≤ 1 → c / 2 * qpLower C₀ e₀ (c / 2) ^ 2 ^ k ≤ 1 := by
    intro c hc hc1
    have h1 : qpLower C₀ e₀ (c / 2) ≤ 1 := qpLower_le_one hC₀.le (by positivity) (by linarith)
    have h2 : qpLower C₀ e₀ (c / 2) ^ 2 ^ k ≤ 1 := pow_le_one₀ (qpLower_pos _ _ _).le h1
    nlinarith
  have hρ' : QPL (fun c => qpLower CF eF (c / 2 * qpLower C₀ e₀ (c / 2) ^ 2 ^ k)) := hρ₀.comp hqF hρ₀1
  have hρ'1 : ∀ c : ℝ, 0 < c → c ≤ 1 → qpLower CF eF (c / 2 * qpLower C₀ e₀ (c / 2) ^ 2 ^ k) ≤ 1 := by
    intro c hc hc1
    refine qpLower_le_one hCF.le ?_ (hρ₀1 c hc hc1)
    have := qpLower_pos C₀ e₀ (c / 2)
    positivity
  have hf1 : QPL (fun c => qpLower CF eF (c / 2 * qpLower C₀ e₀ (c / 2) ^ 2 ^ k) / 2) := hρ'.comp QPL.half hρ'1
  have hδ : QPL (fun c => qpLower CF eF (c / 2 * qpLower C₀ e₀ (c / 2) ^ 2 ^ k) / 2 * qpLower C₀ e₀ (c / 2)) :=
    hf1.mul hε
  have hhalf : QPL (fun _ => (1 : ℝ) / 2) := QPL.half.mono (fun c _ _ => by linarith)
  have hθ : QPL (fun c => (qpLower CF eF (c / 2 * qpLower C₀ e₀ (c / 2) ^ 2 ^ k) / 2 *
      qpLower C₀ e₀ (c / 2)) ^ 4 / 2) := by
    have := (hδ.pow 4).mul hhalf
    exact this.mono (fun c _ _ => by rw [mul_one_div])
  have hf2 := hθ.pow (2 ^ k)
  obtain ⟨C, e, hC, he, hmin⟩ := QPL.min hf1 hf2
  refine ⟨C, e, hC, he, ?_⟩
  intro G _ _ _ H _ _ _ A c hc hA φ hφ
  have hG0 : (0 : ℝ) < Fintype.card (G 0) := by exact_mod_cast Fintype.card_pos
  have hGk : (0 : ℝ) < Fintype.card (∀ i : Fin k, G i.succ) := by exact_mod_cast Fintype.card_pos
  have hc1 : c ≤ 1 := by
    have h1 : (A.card : ℝ) ≤ Fintype.card (∀ i, G i) := by exact_mod_cast Finset.card_le_univ A
    have hNp : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    by_contra hcon
    have := not_le.1 hcon
    nlinarith
  obtain ⟨X₀, Φ, hX₀c, hX₀⟩ := hS G H A c hc hA φ hφ
  set N : ℕ := Fintype.card (∀ i : Fin k, G i.succ) with hNdef
  set N0 : ℕ := Fintype.card (G 0) with hN0def
  set ε : ℝ := qpLower C₀ e₀ (c / 2) with hεdef
  have hε0 : 0 < ε := qpLower_pos _ _ _
  have hε1 : ε ≤ 1 := qpLower_le_one hC₀.le (by positivity) (by linarith)
  set S : G 0 → Finset (∀ i : Fin k, G i.succ) := fun x =>
    (sliceSet A x).filter fun y => φ (Fin.cons x y) = Φ x y with hSdef
  -- Steps 2-3: cube pairs and one `t`
  have : ∀ i : Fin k, Nonempty (G i.succ) := fun i => ⟨0⟩
  have hcube : ∀ x ∈ X₀, ε ^ 2 ^ k * (N : ℝ) ^ 2 ≤
      (cubeCount (G := fun i : Fin k => G i.succ) (S x) : ℝ) := by
    intro x hx
    have h1 := cube_count_le (G := fun i : Fin k => G i.succ) (S x)
    rw [Fintype.card_fin] at h1
    have h2 : ε ≤ ((S x).card : ℝ) / N := by
      rw [le_div_iff₀ hGk]; exact (hX₀ x hx).2.2
    have h3 : ε ^ 2 ^ k ≤ (((S x).card : ℝ) / N) ^ 2 ^ k := pow_le_pow_left₀ hε0.le h2 _
    have := h3.trans h1
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  obtain ⟨t, ht⟩ := exists_good_t X₀ S (ε ^ 2 ^ k) hcube
  set R₀ := cubeSlice X₀ S t with hR₀def
  set ρ₀ : ℝ := c / 2 * ε ^ 2 ^ k with hρ₀def
  have hρ₀pos : 0 < ρ₀ := by positivity
  have hR₀ : ρ₀ * ((N0 : ℝ) * N) ≤ R₀.card := by
    calc ρ₀ * ((N0 : ℝ) * N) = (c / 2 * N0) * ε ^ 2 ^ k * N := by rw [hρ₀def]; ring
      _ ≤ (X₀.card : ℝ) * ε ^ 2 ^ k * N := by
        have : 0 ≤ ε ^ 2 ^ k * (N : ℝ) := by positivity
        nlinarith
      _ ≤ R₀.card := ht
  have hmemR₀ : ∀ q ∈ R₀, q.1 ∈ X₀ ∧ ∀ K : Finset (Fin k), K.piecewise q.2 t ∈ S q.1 := by
    intro q hq
    have := (Finset.mem_filter.1 hq)
    exact ⟨(Finset.mem_product.1 this.1).1, this.2⟩
  have hstar : ∀ q ∈ R₀, ∀ K : Finset (Fin k), (Fin.cons q.1 (K.piecewise q.2 t) : ∀ i, G i) ∈ A := by
    intro q hq K
    exact mem_sliceSet.1 (Finset.mem_filter.1 ((hmemR₀ q hq).2 K)).1
  -- Step 5: the face-agreement lemma
  obtain ⟨R', hR'sub, hR'card, Ψ, hΨma, hΨeq⟩ := hFL G H A φ hφ t ρ₀ hρ₀pos R₀ hR₀ hstar
  set ρ' : ℝ := qpLower CF eF ρ₀ with hρ'def
  have hρ'0 : 0 < ρ' := qpLower_pos _ _ _
  have hρ₀1 : ρ₀ ≤ 1 := by
    have h2 : ε ^ 2 ^ k ≤ 1 := pow_le_one₀ hε0.le hε1
    rw [hρ₀def]; nlinarith
  have hρ'1 : ρ' ≤ 1 := qpLower_le_one hCF.le hρ₀pos hρ₀1
  -- Step 6: the refined `X` and the sets `Y_x`
  set X : Finset (G 0) := Finset.univ.filter fun x : G 0 =>
    ρ' / 2 * (N : ℝ) ≤ ((R'.filter fun q => q.1 = x).card : ℝ) with hXdef
  have hXcard : ρ' / 2 * N0 ≤ (X.card : ℝ) := card_popular_fst R' ρ' hρ'0.le hR'card
  have hXsub : ∀ x ∈ X, x ∈ X₀ := by
    intro x hx
    have h1 : ρ' / 2 * (N : ℝ) ≤ ((R'.filter fun q => q.1 = x).card : ℝ) := (Finset.mem_filter.1 hx).2
    have hpos : 0 < ((R'.filter fun q => q.1 = x).card : ℝ) := lt_of_lt_of_le (by positivity) h1
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
    obtain ⟨hqR, hqx⟩ := Finset.mem_filter.1 hq
    rw [← hqx]
    exact (hmemR₀ q (hR'sub hqR)).1
  set Y : G 0 → Finset (∀ i : Fin k, G i.succ) := fun x =>
    Finset.univ.filter fun y => (x, y + t) ∈ R' with hYdef
  set ψ : (∀ i, G i) → H := fun z =>
    ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
      ((-1 : ℤ) ^ (k - K.card)) • Ψ K (z + Fin.cons 0 t) with hψdef
  have hmin' : qpLower C e c ≤ min (ρ' / 2) (((ρ' / 2 * ε) ^ 4 / 2) ^ 2 ^ k) := hmin c hc hc1
  have hm1 : qpLower C e c ≤ ρ' / 2 := hmin'.trans (min_le_left _ _)
  have hm2 : qpLower C e c ≤ ((ρ' / 2 * ε) ^ 4 / 2) ^ 2 ^ k := hmin'.trans (min_le_right _ _)
  refine ⟨X, fun x => multilinPart (Φ x) Finset.univ, t, ψ, Y, ?_, ?_, ?_, ?_⟩
  · -- `ψ` is multiaffine
    refine isMultiaffine_sum _ (fun K hK => ?_)
    exact isMultiaffine_zsmul (isMultiaffine_shift (hΨma K (Finset.mem_erase.1 hK).1) _) _
  · intro x hx i y a b _ _ _
    exact (multilinPart_add (hX₀ x (hXsub x hx)).2.1 (Finset.mem_univ i) y a b).symm
  · -- conclusion (1), on the refined `X`
    set δ : ℝ := ρ' / 2 * ε with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hmass : δ * Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) ≤ ∑ x ∈ X, ((S x).card : ℝ) := by
      have h1 : ∑ x ∈ X, ε * (N : ℝ) ≤ ∑ x ∈ X, ((S x).card : ℝ) :=
        Finset.sum_le_sum fun x hx => (hX₀ x (hXsub x hx)).2.2
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      refine le_trans ?_ h1
      have hpos : 0 ≤ ε * (N : ℝ) := by positivity
      calc δ * N0 * N = (ε * N) * (ρ' / 2 * N0) := by rw [hδdef]; ring
        _ ≤ (ε * N) * X.card := mul_le_mul_of_nonneg_left hXcard hpos
        _ = X.card * (ε * N) := mul_comm _ _
    have hQ := card_goodQuads X S δ hδ0 hmass
    have hθ1 : δ ^ 4 / 2 ≤ 1 := by
      have h3 : δ ≤ 1 := by
        rw [hδdef]; nlinarith
      have h4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0 h3
      linarith
    have hθ0 : 0 ≤ δ ^ 4 / 2 := by positivity
    have hpowle : (δ ^ 4 / 2) ^ 2 ^ k ≤ δ ^ 4 / 2 := pow_le_of_le_one hθ0 hθ1 (by positivity)
    refine ⟨goodQuads X S (δ ^ 4 / 2), le_trans (mul_le_mul_of_nonneg_right (hm2.trans hpowle) (by positivity)) hQ, ?_⟩
    intro q hq
    simp only [goodQuads, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2, h3, h4⟩, hsum, hT⟩ := hq
    refine ⟨h1, h2, h3, h4, hsum, ?_⟩
    set T := S q.1 ∩ S q.2.1 ∩ S q.2.2.1 ∩ S q.2.2.2 with hTdef
    have hmem : ∀ w ∈ T, (∀ x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (G 0)), w ∈ S x) := by
      intro w hw x hx
      simp only [hTdef, Finset.mem_inter] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hw.1.1.1
      · exact hw.1.1.2
      · exact hw.1.2
      · exact hw.2
    have hTrel : ∀ w ∈ T, Φ q.1 w - Φ q.2.1 w + Φ q.2.2.1 w - Φ q.2.2.2 w = 0 := by
      intro w hw
      have hs : ∀ x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (G 0)),
          (Fin.cons x w : ∀ i, G i) ∈ A ∧ φ (Fin.cons x w) = Φ x w := by
        intro x hx
        have := Finset.mem_filter.1 (hmem w hw x hx)
        exact ⟨mem_sliceSet.1 this.1, this.2⟩
      have a1 := hs q.1 (by simp)
      have a2 := hs q.2.1 (by simp)
      have a3 := hs q.2.2.1 (by simp)
      have a4 := hs q.2.2.2 (by simp)
      have hfr := hφ 0 (Fin.cons q.1 w) q.1 q.2.2.1 q.2.1 q.2.2.2 hsum
        (by simpa using a1.1) (by simpa using a3.1) (by simpa using a2.1) (by simpa using a4.1)
      simp only [Fin.update_cons_zero] at hfr
      rw [a1.2, a2.2, a3.2, a4.2] at hfr
      calc Φ q.1 w - Φ q.2.1 w + Φ q.2.2.1 w - Φ q.2.2.2 w
          = (Φ q.1 w + Φ q.2.2.1 w) - (Φ q.2.1 w + Φ q.2.2.2 w) := by abel
        _ = 0 := sub_eq_zero.2 hfr
    have hZ := card_zero_ge (Φ q.1) (Φ q.2.1) (Φ q.2.2.1) (Φ q.2.2.2) (hX₀ q.1 (hXsub _ h1)).2.1
      (hX₀ q.2.1 (hXsub _ h2)).2.1 (hX₀ q.2.2.1 (hXsub _ h3)).2.1 (hX₀ q.2.2.2 (hXsub _ h4)).2.1 T hTrel
      (δ ^ 4 / 2) hθ0 hT
    rw [Fintype.card_fin] at hZ
    exact le_trans (mul_le_mul_of_nonneg_right hm2 hGk.le) hZ
  · -- conclusion (2)
    intro x hx
    have hx₀ := hXsub x hx
    have hΦx : IsMultiaffine (Φ x) := (hX₀ x hx₀).2.1
    refine ⟨?_, fun y hy => ?_⟩
    · have h1 : ρ' / 2 * (N : ℝ) ≤ ((R'.filter fun q => q.1 = x).card : ℝ) := (Finset.mem_filter.1 hx).2
      have h2 : ((R'.filter fun q => q.1 = x).card : ℝ) ≤ (Y x).card := by exact_mod_cast card_fiber_shift R' t x
      exact le_trans (mul_le_mul_of_nonneg_right hm1 hGk.le) (h1.trans h2)
    · have hq : (x, y + t) ∈ R' := (Finset.mem_filter.1 hy).2
      have hq0 := hmemR₀ _ (hR'sub hq)
      have hcorn : ∀ K : Finset (Fin k), K.piecewise (y + t) t ∈ S x := hq0.2
      refine ⟨?_, ?_⟩
      · have := hcorn Finset.univ
        rw [Finset.piecewise_univ] at this
        exact mem_sliceSet.1 (Finset.mem_filter.1 this).1
      · have e1 := multilinPart_univ_sub_eq_mixedDiff hΦx (y + t) t
        rw [add_sub_cancel_right] at e1
        show multilinPart (Φ x) Finset.univ y = _
        rw [e1]
        unfold mixedDiff
        rw [Fintype.card_fin]
        have e2 : ∀ K : Finset (Fin k), Φ x (K.piecewise (y + t) t) = φ (Fin.cons x (K.piecewise (y + t) t)) :=
          fun K => ((Finset.mem_filter.1 (hcorn K)).2).symm
        simp only [e2]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin k)))]
        rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun K hK => ?_
        have hK' : K ≠ Finset.univ := (Finset.mem_erase.1 hK).1
        have := hΨeq (x, y + t) hq K hK'
        simp only [] at this
        rw [this, cons_add_cons, add_zero]

end Main

end RestrictedAPInverse.Mil26E
