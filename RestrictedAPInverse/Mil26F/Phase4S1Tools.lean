module

public import RestrictedAPInverse.Mil26F.Phase4Step1Chain
public import RestrictedAPInverse.Mil26E.LinSysExtSys
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [Mil26] Phase 4: tools for `ph4step1` and `rob-bog-ruzsa-step2`

Auxiliary statements for the proofs of `Mil26.ph4step1` (arXiv:2609.33733v2/multihom2.tex L1744-L1817) and
`Mil26.rob-bog-ruzsa-step2` (L1823-L1873). Nothing here is a source statement.

* `Ph4Poly`: "bounded by a polynomial on `[1, ∞)`", with closure lemmas; the bookkeeping device for the bounds
  `(r + log(2c⁻¹))^{O(1)}`.
* `ph4t_pad_ml`, `ph4t_pad_ls`: padding a variety or a linear system of codimension `s ≤ n` to exactly `n` components by
  zero forms on all coordinates (homogeneous).
* `ph4t_mem_sum`: `V_a` is linear in `a`, for integer combinations.
* `ph4t_ext`: the additive `(n+1)`-tuple with given first `n` entries (the parametrization of additive tuples by `G_0^n`).
* `ph4t_common_nbrs`: Cauchy-Schwarz in a bipartite graph (the count at L1800).
* `ph4t_max_family`: a maximal family of sets with pairwise small intersections (L1811) and its size bound.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Poly

/-- `f` is bounded by `K x^B` on `[1, ∞)`. -/
def Ph4Poly (f : ℝ → ℝ) : Prop := ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ x, 1 ≤ x → f x ≤ K * x ^ B

lemma ph4t_poly_id : Ph4Poly (fun x => x) := ⟨1, 1, one_pos, one_pos, fun x _ => by simp⟩

lemma ph4t_poly_const (a : ℝ) : Ph4Poly (fun _ => a) :=
  ⟨|a| + 1, 1, by positivity, one_pos, fun x hx => by
    rw [Real.rpow_one]
    have := le_abs_self a
    nlinarith [abs_nonneg a]⟩

lemma ph4t_poly_mono {f g : ℝ → ℝ} (hg : Ph4Poly g) (h : ∀ x, 1 ≤ x → f x ≤ g x) : Ph4Poly f := by
  obtain ⟨K, B, hK, hB, hb⟩ := hg
  exact ⟨K, B, hK, hB, fun x hx => (h x hx).trans (hb x hx)⟩

lemma ph4t_poly_add {f g : ℝ → ℝ} (hf : Ph4Poly f) (hg : Ph4Poly g) : Ph4Poly (fun x => f x + g x) := by
  obtain ⟨K₁, B₁, hK₁, hB₁, h₁⟩ := hf
  obtain ⟨K₂, B₂, hK₂, hB₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, max B₁ B₂, by positivity, lt_max_of_lt_left hB₁, fun x hx => ?_⟩
  have e₁ : x ^ B₁ ≤ x ^ max B₁ B₂ := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
  have e₂ : x ^ B₂ ≤ x ^ max B₁ B₂ := Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
  have a₁ := h₁ x hx
  have a₂ := h₂ x hx
  nlinarith [mul_le_mul_of_nonneg_left e₁ hK₁.le, mul_le_mul_of_nonneg_left e₂ hK₂.le]

lemma ph4t_poly_mul {f : ℝ → ℝ} (hf : Ph4Poly f) (C : ℝ) (hC : 0 ≤ C) : Ph4Poly (fun x => C * f x) := by
  obtain ⟨K, B, hK, hB, h⟩ := hf
  refine ⟨C * K + 1, B, by positivity, hB, fun x hx => ?_⟩
  have h4 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx hB.le
  nlinarith [mul_le_mul_of_nonneg_left (h x hx) hC]

lemma ph4t_poly_rpow {f : ℝ → ℝ} (hf : Ph4Poly f) (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (C D : ℝ) (hC : 0 ≤ C)
    (hD : 0 < D) : Ph4Poly (fun x => C * f x ^ D) := by
  obtain ⟨K, B, hK, hB, h⟩ := hf
  refine ⟨C * K ^ D + 1, B * D, by positivity, by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have h1 : f x ^ D ≤ (K * x ^ B) ^ D := Real.rpow_le_rpow (hf0 x hx) (h x hx) hD.le
  have h2 : (K * x ^ B) ^ D = K ^ D * x ^ (B * D) := by
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx0 _), ← Real.rpow_mul hx0]
  have h4 : (1 : ℝ) ≤ x ^ (B * D) := Real.one_le_rpow hx (by positivity)
  have h5 : 0 ≤ K ^ D := by positivity
  calc C * f x ^ D ≤ C * (K ^ D * x ^ (B * D)) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hC
    _ ≤ (C * K ^ D + 1) * x ^ (B * D) := by nlinarith

/-- The standard variable `x = r + 1 + log (2/c)` is at least `1`, and `log (2/c) ≥ 0`. -/
lemma ph4t_x_ge (r : ℝ) (hr : 0 ≤ r) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ Real.log (2 / c) ∧ 1 ≤ r + 1 + Real.log (2 / c) := by
  have h : 0 ≤ Real.log (2 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  exact ⟨h, by linarith⟩

/-- `log ((c/2)^D)⁻¹ = D log (2/c)`. -/
lemma ph4t_log_inv_pow {c : ℝ} (hc : 0 < c) (D : ℝ) : Real.log ((c / 2) ^ D)⁻¹ = D * Real.log (2 / c) := by
  have hc2 : 0 < c / 2 := by positivity
  rw [Real.log_inv, Real.log_rpow hc2]
  have : Real.log (c / 2) = - Real.log (2 / c) := by rw [← Real.log_inv, inv_div]
  rw [this]; ring

/-- `(c/2)^D ∈ (0, 1]`. -/
lemma ph4t_pow_mem {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    0 < (c / 2) ^ D ∧ (c / 2) ^ D ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (by positivity) _, Real.rpow_le_one (by positivity) (by linarith) hD⟩

end Poly

section Pad

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)]

/-- `d` zero forms on all coordinates. -/
def ph4t_zeroML (p : ℕ) (G : ι → Type) [∀ i, AddCommGroup (G i)] (d : ℕ) : MixedLinearMap p G d where
  supp _ := Finset.univ
  comp _ _ := 0
  isFormOn _ := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

/-- `d` zero forms on all coordinates, as a linear system. -/
def ph4t_zeroLS (p : ℕ) (A : Type) [AddCommGroup A] (G : ι → Type) [∀ i, AddCommGroup (G i)] [Nonempty ι]
    (d : ℕ) : LinSys p A G d where
  supp _ := Finset.univ
  comp _ _ _ := 0
  supp_nonempty _ := Finset.univ_nonempty
  isFormOn _ _ := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  additive _ _ _ _ := by simp

/-- Padding a homogeneous variety to exactly `n` components. -/
lemma ph4t_pad_ml [Nonempty ι] {s n : ℕ} (W : MixedLinearMap p G s) (hW : W.IsHomogeneous) (h : s ≤ n) :
    ∃ W' : MixedLinearMap p G n, W'.IsHomogeneous ∧ W'.zeroSet = W.zeroSet := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨W.append (ph4t_zeroML p G d), ph4s1_isHomogeneous_append hW (fun _ => Finset.univ_nonempty), ?_⟩
  rw [MixedLinearMap.zeroSet_append]
  ext x
  simp [MixedLinearMap.zeroSet, ph4t_zeroML]

/-- Padding a linear system to exactly `n` components. -/
lemma ph4t_pad_ls [Nonempty ι] {s n : ℕ} (α : LinSys p A G s) (h : s ≤ n) :
    ∃ α' : LinSys p A G n, ∀ a, α'.zeroSet a = α.zeroSet a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨α.append (ph4t_zeroLS p A G d), fun a => ?_⟩
  rw [LinSys.zeroSet_append]
  ext x
  simp [LinSys.zeroSet, ph4t_zeroLS]

end Pad

section Lin

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H] {r : ℕ}

/-- `V_a` is linear in `a`: integer combinations. -/
lemma ph4t_mem_sum (α : LinSys p A G r) {m : ℕ} (τ : Fin m → A) (c : Fin m → ℤ) {x : ∀ i, G i}
    (h : ∀ j, x ∈ α.zeroSet (τ j)) : x ∈ α.zeroSet (∑ j, c j • τ j) := by
  intro i
  let f : A →+ ZMod p := AddMonoidHom.mk' (fun a => α.comp i a x) (fun a b => α.additive i x a b)
  show f (∑ j, c j • τ j) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_zsmul]
  show c j • α.comp i (τ j) x = 0
  rw [h j i, smul_zero]

lemma ph4t_mem_zsmul (α : LinSys p A G r) {a : A} {x : ∀ i, G i} (n : ℤ) (h : x ∈ α.zeroSet a) :
    x ∈ α.zeroSet (n • a) := by
  have := ph4t_mem_sum α (fun _ : Fin 1 => a) (fun _ => n) (x := x) (fun _ => h)
  simpa using this

lemma ph4t_mem_altSum (α : LinSys p A G r) {m : ℕ} (τ : Fin m → A) {x : ∀ i, G i}
    (h : ∀ j, x ∈ α.zeroSet (τ j)) : x ∈ α.zeroSet (altSum τ) :=
  ph4t_mem_sum α τ (fun i => (-1 : ℤ) ^ (i : ℕ)) h

/-- The alternating sum of maps multilinear on `S` is multilinear on `S`. -/
lemma ph4t_mlon_altMap {S : Set (∀ i, G i)} {n : ℕ} (φ : A → (∀ i, G i) → H) (a : Fin n → A)
    (h : ∀ j, IsMultilinearOn S (φ (a j))) : IsMultilinearOn S (altMap φ a) := by
  intro i x u v hu hv huv
  simp only [altMap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, h j i x u v hu hv huv]

end Lin

section Ext

variable {G₀ : Type} [AddCommGroup G₀] {n : ℕ}

/-- The additive `(n+1)`-tuple with the given first `n` entries. -/
def ph4t_ext (τ : Fin n → G₀) : Fin (n + 1) → G₀ := Fin.snoc τ (-((-1 : ℤ) ^ n • altSum τ))

lemma ph4t_altSum_snoc (τ : Fin n → G₀) (v : G₀) :
    altSum (Fin.snoc τ v : Fin (n + 1) → G₀) = altSum τ + (-1 : ℤ) ^ n • v := by
  simp [altSum, Fin.sum_univ_castSucc]

lemma ph4t_sq_smul (v : G₀) : (-1 : ℤ) ^ n • ((-1 : ℤ) ^ n • v) = v := by
  rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_smul]

lemma ph4t_altSum_ext (τ : Fin n → G₀) : altSum (ph4t_ext τ) = 0 := by
  rw [ph4t_ext, ph4t_altSum_snoc, smul_neg, ph4t_sq_smul, add_neg_cancel]

lemma ph4t_ext_init {w : Fin (n + 1) → G₀} (h : altSum w = 0) : ph4t_ext (Fin.init w) = w := by
  have h1 := ph4t_altSum_snoc (Fin.init w) (w (Fin.last n))
  rw [Fin.snoc_init_self, h] at h1
  have h2 : altSum (Fin.init w) = -((-1 : ℤ) ^ n • w (Fin.last n)) := eq_neg_of_add_eq_zero_left h1.symm
  rw [ph4t_ext, h2, smul_neg, neg_neg, ph4t_sq_smul, Fin.snoc_init_self]

lemma ph4t_init_ext (τ : Fin n → G₀) : Fin.init (ph4t_ext τ) = τ := by
  rw [ph4t_ext, Fin.init_snoc]

lemma ph4t_ext_injective : Function.Injective (ph4t_ext : (Fin n → G₀) → Fin (n + 1) → G₀) := fun τ σ h => by
  rw [← ph4t_init_ext τ, ← ph4t_init_ext σ, h]

/-- Membership in the varieties of the entries of `ph4t_ext τ` follows from that for `τ`. -/
lemma ph4t_ext_mem {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {r : ℕ} (α : LinSys p G₀ G r) (τ : Fin n → G₀) {x : ∀ i, G i}
    (h : ∀ j, x ∈ α.zeroSet (τ j)) : ∀ j, x ∈ α.zeroSet (ph4t_ext τ j) := by
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [ph4t_ext, Fin.snoc_last]
    exact linSys_mem_neg α (ph4t_mem_zsmul α _ (ph4t_mem_altSum α τ h))
  · rw [ph4t_ext, Fin.snoc_castSucc]
    exact h j

/-- The number of additive `(n+1)`-tuples in a set is at most `|G_0|^n`. -/
lemma ph4t_card_additive [Fintype G₀] [DecidableEq G₀] (S : Finset (Fin (n + 1) → G₀))
    (hS : ∀ w ∈ S, altSum w = 0) : (S.card : ℝ) ≤ (Fintype.card G₀ : ℝ) ^ n := by
  have h1 : S.card ≤ (Finset.univ : Finset (Fin n → G₀)).card := by
    refine Finset.card_le_card_of_injOn Fin.init (fun w _ => Finset.mem_univ _) ?_
    intro w hw w' hw' h
    rw [← ph4t_ext_init (hS w hw), ← ph4t_ext_init (hS w' hw'), h]
  have h2 : (Finset.univ : Finset (Fin n → G₀)).card = Fintype.card G₀ ^ n := by simp
  rw [h2] at h1
  exact_mod_cast h1

end Ext

section Graph

/-- Cauchy-Schwarz in a bipartite graph: if every `a ∈ A` has at least `κ M` neighbours in `B` (`|B| ≤ M`), then at least
`κ²/2 · |A|²` pairs `(a, a')` have at least `κ²/2 · M` common neighbours. -/
lemma ph4t_common_nbrs {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (E : α → β → Prop) [∀ a b, Decidable (E a b)] {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 < M) (hB : (B.card : ℝ) ≤ M)
    (hdeg : ∀ a ∈ A, κ * M ≤ ((B.filter fun b => E a b).card : ℝ)) :
    κ ^ 2 / 2 * (A.card : ℝ) ^ 2 ≤
      (((A ×ˢ A).filter fun q => κ ^ 2 / 2 * M ≤ ((B.filter fun b => E q.1 b ∧ E q.2 b).card : ℝ)).card : ℝ) := by
  let ind : α → β → ℝ := fun a b => if E a b then 1 else 0
  let deg : β → ℝ := fun b => ∑ a ∈ A, ind a b
  let cn : α × α → ℝ := fun q => ((B.filter fun b => E q.1 b ∧ E q.2 b).card : ℝ)
  show κ ^ 2 / 2 * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter fun q => κ ^ 2 / 2 * M ≤ cn q).card : ℝ)
  have hcn : ∀ q, cn q = ∑ b ∈ B, ind q.1 b * ind q.2 b := by
    intro q
    simp only [cn, ind]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : E q.1 b <;> by_cases h2 : E q.2 b <;> simp [h1, h2]
  have hS : ∑ q ∈ A ×ˢ A, cn q = ∑ b ∈ B, deg b ^ 2 := by
    simp only [hcn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_product, sq, Finset.sum_mul_sum]
  have hdegsum : κ * M * A.card ≤ ∑ b ∈ B, deg b := by
    have e : ∑ b ∈ B, deg b = ∑ a ∈ A, ((B.filter fun b => E a b).card : ℝ) := by
      simp only [deg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [ind]
      split_ifs <;> simp
    rw [e]
    calc κ * M * A.card = ∑ a ∈ A, κ * M := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hdeg
  have hCS : (∑ b ∈ B, deg b) ^ 2 ≤ B.card * ∑ b ∈ B, deg b ^ 2 := sq_sum_le_card_mul_sum_sq
  have h0 : 0 ≤ ∑ b ∈ B, deg b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hlow : κ ^ 2 * M * (A.card : ℝ) ^ 2 ≤ ∑ q ∈ A ×ˢ A, cn q := by
    rw [hS]
    have h1 : (κ * M * A.card) ^ 2 ≤ (∑ b ∈ B, deg b) ^ 2 := pow_le_pow_left₀ (by positivity) hdegsum 2
    have h2 : (κ * M * A.card) ^ 2 ≤ M * ∑ b ∈ B, deg b ^ 2 :=
      h1.trans (hCS.trans (mul_le_mul_of_nonneg_right hB h0))
    have h3 : M * (κ ^ 2 * M * (A.card : ℝ) ^ 2) ≤ M * ∑ b ∈ B, deg b ^ 2 := by
      have : M * (κ ^ 2 * M * (A.card : ℝ) ^ 2) = (κ * M * A.card) ^ 2 := by ring
      rw [this]; exact h2
    exact le_of_mul_le_mul_left h3 hM
  have hcnle : ∀ q, cn q ≤ M := fun q =>
    le_trans (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))) hB
  have hup : ∑ q ∈ A ×ˢ A, cn q ≤
      (((A ×ˢ A).filter fun q => κ ^ 2 / 2 * M ≤ cn q).card : ℝ) * M + (A.card : ℝ) ^ 2 * (κ ^ 2 / 2 * M) := by
    rw [← Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun q => κ ^ 2 / 2 * M ≤ cn q)]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ q ∈ (A ×ˢ A).filter (fun q => κ ^ 2 / 2 * M ≤ cn q), M := Finset.sum_le_sum fun q _ => hcnle q
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc _ ≤ ∑ q ∈ (A ×ˢ A).filter (fun q => ¬ κ ^ 2 / 2 * M ≤ cn q), κ ^ 2 / 2 * M :=
            Finset.sum_le_sum fun q hq => (not_le.1 (Finset.mem_filter.1 hq).2).le
        _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : ((A ×ˢ A).filter (fun q => ¬ κ ^ 2 / 2 * M ≤ cn q)).card ≤ (A ×ˢ A).card :=
              Finset.card_filter_le _ _
            have h2 : ((A ×ˢ A).card : ℝ) = (A.card : ℝ) ^ 2 := by simp [sq]
            rw [← h2]
            exact_mod_cast h1
  have hfin : κ ^ 2 / 2 * (A.card : ℝ) ^ 2 * M ≤
      (((A ×ˢ A).filter fun q => κ ^ 2 / 2 * M ≤ cn q).card : ℝ) * M := by nlinarith
  exact le_of_mul_le_mul_right hfin hM

/-- A maximal family of sets of density `≥ δ` with pairwise intersections of density `< δ²/2` has at most `2/δ²` members,
and every set of the collection meets one of them in density `≥ δ²/2` ([Mil26] L1811). -/
lemma ph4t_max_family {β γ : Type*} [DecidableEq β] [DecidableEq γ] (I : Finset γ) (S : γ → Finset β)
    (Ω : Finset β) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hΩ : (Ω.card : ℝ) ≤ M)
    (hS : ∀ i ∈ I, S i ⊆ Ω ∧ δ * M ≤ (S i).card) :
    ∃ F ⊆ I, (F.card : ℝ) ≤ 2 / δ ^ 2 ∧ ∀ i ∈ I, ∃ j ∈ F, δ ^ 2 / 2 * M ≤ ((S i ∩ S j).card : ℝ) := by
  classical
  let Pr : Finset γ → Prop := fun F => ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ((S i ∩ S j).card : ℝ) < δ ^ 2 / 2 * M
  have hne : (I.powerset.filter Pr).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hFI, hFP⟩ := Finset.mem_filter.1 hF
  rw [Finset.mem_powerset] at hFI
  have hSle : ∀ i ∈ I, ((S i).card : ℝ) ≤ M := fun i hi =>
    le_trans (by exact_mod_cast Finset.card_le_card (hS i hi).1) hΩ
  refine ⟨F, hFI, ?_, ?_⟩
  · -- the size bound
    set m : ℝ := (F.card : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    let ind : γ → β → ℝ := fun i x => if x ∈ S i then 1 else 0
    let f : β → ℝ := fun x => ∑ i ∈ F, ind i x
    have hcard : ∀ i ∈ F, ((S i).card : ℝ) = ∑ x ∈ Ω, ind i x := by
      intro i hi
      simp only [ind]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hS i (hFI hi)).1]
      simp
    have hsum1 : m * (δ * M) ≤ ∑ x ∈ Ω, f x := by
      simp only [f]
      rw [Finset.sum_comm]
      calc m * (δ * M) = ∑ i ∈ F, δ * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ F, ∑ x ∈ Ω, ind i x := Finset.sum_le_sum fun i hi => by
            rw [← hcard i hi]; exact (hS i (hFI hi)).2
    have hsum2 : ∑ x ∈ Ω, f x ^ 2 ≤ m * M + m ^ 2 * (δ ^ 2 / 2 * M) := by
      have e : ∑ x ∈ Ω, f x ^ 2 = ∑ i ∈ F, ∑ j ∈ F, ∑ x ∈ Ω, ind i x * ind j x := by
        simp only [f, sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      have hij : ∀ i ∈ F, ∀ j ∈ F, ∑ x ∈ Ω, ind i x * ind j x ≤ (if j = i then M else 0) + δ ^ 2 / 2 * M := by
        intro i hi j hj
        have e1 : ∑ x ∈ Ω, ind i x * ind j x ≤ ((S i ∩ S j).card : ℝ) := by
          have : ∑ x ∈ Ω, ind i x * ind j x = ((Ω.filter fun x => x ∈ S i ∧ x ∈ S j).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [ind]
            by_cases h1 : x ∈ S i <;> by_cases h2 : x ∈ S j <;> simp [h1, h2]
          rw [this]
          have hsub : (Ω.filter fun x => x ∈ S i ∧ x ∈ S j) ⊆ S i ∩ S j := fun x hx =>
            Finset.mem_inter.2 (Finset.mem_filter.1 hx).2
          exact_mod_cast Finset.card_le_card hsub
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          have h1 : ((S j ∩ S j).card : ℝ) ≤ M := by rw [Finset.inter_self]; exact hSle j (hFI hj)
          have : 0 ≤ δ ^ 2 / 2 * M := by positivity
          linarith
        · simp only [hji, ↓reduceIte, zero_add]
          exact e1.trans (hFP i hi j hj (Ne.symm hji)).le
      rw [e]
      calc ∑ i ∈ F, ∑ j ∈ F, ∑ x ∈ Ω, ind i x * ind j x
          ≤ ∑ i ∈ F, ∑ j ∈ F, ((if j = i then M else 0) + δ ^ 2 / 2 * M) :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hij i hi j hj
        _ = ∑ i ∈ F, (M + m * (δ ^ 2 / 2 * M)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F i, Finset.sum_const, nsmul_eq_mul]
            simp only [hi, ↓reduceIte, hm]
        _ = m * M + m ^ 2 * (δ ^ 2 / 2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hCS : (∑ x ∈ Ω, f x) ^ 2 ≤ Ω.card * ∑ x ∈ Ω, f x ^ 2 := sq_sum_le_card_mul_sum_sq
    have h0 : 0 ≤ ∑ x ∈ Ω, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have h1 : (m * (δ * M)) ^ 2 ≤ M * (m * M + m ^ 2 * (δ ^ 2 / 2 * M)) :=
      (pow_le_pow_left₀ (by positivity) hsum1 2).trans
        (hCS.trans ((mul_le_mul_of_nonneg_right hΩ h0).trans (mul_le_mul_of_nonneg_left hsum2 hM.le)))
    have h2 : M ^ 2 * (m * (m * δ ^ 2 / 2)) ≤ M ^ 2 * m := by nlinarith
    have h3 : m * (m * δ ^ 2 / 2) ≤ m := le_of_mul_le_mul_left h2 (by positivity)
    rcases hm0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h4 : m * δ ^ 2 / 2 ≤ 1 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      linarith
  · intro i hi
    by_cases hiF : i ∈ F
    · refine ⟨i, hiF, ?_⟩
      rw [Finset.inter_self]
      have h1 := (hS i hi).2
      have h2 := hSle i hi
      have hδ1 : δ ≤ 1 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      nlinarith
    · by_contra hcon
      push Not at hcon
      have hins : insert i F ∈ I.powerset.filter Pr := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hi hFI), ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact hcon b hb'
        · rw [Finset.inter_comm]; exact hcon a ha'
        · exact hFP a ha' b hb' hab
      have := hmax _ hins
      rw [Finset.card_insert_of_notMem hiF] at this
      omega

end Graph

end RestrictedAPInverse.Mil26F
