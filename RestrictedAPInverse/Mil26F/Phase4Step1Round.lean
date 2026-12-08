module

public import RestrictedAPInverse.Mil26F.Phase4Step1Eq
public import RestrictedAPInverse.Frozen.Mil26.Absg

/-!
# [Mil26] Phase 4, `ph4step1`: the first round of the abstract BSG theorem

Steps of `Mil26.ph4step1`: the hypotheses of the BSG theorem (arXiv:2609.33733v2/multihom2.tex L1761-L1767), the application of `absg` (L1769-L1770),
the chain equality claim (L1771-L1780), and the part of the respected quadruples in `X'` (L1782-L1792) that does not use
`linsystextns`: the second application of `absg` to `X'` is the same theorem for the restricted system (see the docstring of
`ph4step1_round`).

* `ph4s1_qv_symm`, `ph4s1_qv_large`, `ph4s1_qv_trans`: conditions (i)-(iii) of `Mil26.absg` for the collections
  `𝒬_i = QV α φ X W_i` along a nested chain; weak transitivity from `W_{i+j-1}` to `W_{i+j}` (`TransVan`), using
  `V_{b₁} = V_{b₂} + V_{a₁} - V_{a₂}` (the redundancy of `V_{y+a}` noted at L1766) and the injection `(b₁, b₂) ↦ b₂`.
* `ph4step1_round`: steps 1-3 of the repaired proof order: the chain `W_1 ⊇ ⋯ ⊇ W_{36}`, the application of `absg`
  with `c' = (c/2)^C`, and the chain equality on `W_{36}`. The hypothesis `|G_0| ≥ 8/c` of `absg` is not stated in the source
  but is needed; for `|G_0| < 8/c` the proposition is trivial (`X' = {x}`, all additive tuples are constant) and is not part of this
  theorem.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Hyps

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] {H : Type} [AddCommGroup H] {r : ℕ}

/-- Symmetry (S1)-(S3) of the collections `QV` ([Mil26] L1762: "symmetry is obvious"). -/
lemma ph4s1_qv_symm {α : LinSys p G₀ G r} {φ : G₀ → (∀ i, G i) → H} {X : Finset G₀} {S : Set (∀ i, G i)}
    {a₁ a₂ a₃ a₄ : G₀} (h : (a₁, a₂, a₃, a₄) ∈ QV α φ X S) :
    (a₃, a₄, a₁, a₂) ∈ QV α φ X S ∧ (a₂, a₁, a₄, a₃) ∈ QV α φ X S ∧ (a₁, a₃, a₂, a₄) ∈ QV α φ X S := by
  obtain ⟨h1, h2, h3, h4, hadd, hv⟩ := h
  simp only at h1 h2 h3 h4 hadd hv
  refine ⟨⟨h3, h4, h1, h2, ?_, ?_⟩, ⟨h2, h1, h4, h3, ?_, ?_⟩, ⟨h1, h3, h2, h4, ?_, ?_⟩⟩
  · simp only; rw [add_comm a₃ a₂, add_comm a₄ a₁]; exact hadd.symm
  · intro z hz hz3 hz4 hz1 hz2
    have := hv z hz hz1 hz2 hz3 hz4
    have e : qformV φ (a₃, a₄, a₁, a₂) z = - qformV φ (a₁, a₂, a₃, a₄) z := by simp only [qformV]; abel
    rw [e, this, neg_zero]
  · simp only; exact hadd.symm
  · intro z hz hz2 hz1 hz4 hz3
    have := hv z hz hz1 hz2 hz3 hz4
    have e : qformV φ (a₂, a₁, a₄, a₃) z = - qformV φ (a₁, a₂, a₃, a₄) z := by simp only [qformV]; abel
    rw [e, this, neg_zero]
  · simp only; rw [add_comm a₃ a₂]; exact hadd
  · intro z hz hz1 hz3 hz2 hz4
    have := hv z hz hz1 hz2 hz3 hz4
    have e : qformV φ (a₁, a₃, a₂, a₄) z = qformV φ (a₁, a₂, a₃, a₄) z := by simp only [qformV]; abel
    rw [e, this]

open Classical in
/-- Largeness `|𝒬_1| ≥ c |G_0|³` ([Mil26] L1762): the hypothesis of the proposition (at least `c |G_0|³` additive quadruples
in `X` are variety-respected) read through the bijection `(y₀, y₁, y₂, y₃) ↦ (y₀, y₁, y₃, y₂)` between additive quadruples
`y₀ - y₁ + y₂ - y₃ = 0` and the quadruples `(ẋ₁, x₂, x₃, ẋ₄)` of `𝒬`. -/
lemma ph4s1_qv_large [Fintype G₀] (W : MixedLinearMap p G r) (α : LinSys p G₀ G r) (Φ : G₀ → MMMap p G H (r + r))
    (hdom : ∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) (X : Finset G₀) (c : ℝ)
    (hlarge : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun y : Fin 4 → G₀ =>
      (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ)) :
    c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((QV α (fun a => (Φ a).toFun) X W.zeroSet).ncard : ℝ) := by
  set F := Finset.univ.filter (fun y : Fin 4 → G₀ => (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y)
    with hF
  let e : (Fin 4 → G₀) → G₀ × G₀ × G₀ × G₀ := fun y => (y 0, y 1, y 3, y 2)
  have he : Function.Injective e := by
    intro y y' h
    simp only [e, Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.2
    · exact h.2.2.1
  have hsub : (↑(F.image e) : Set (G₀ × G₀ × G₀ × G₀)) ⊆ QV α (fun a => (Φ a).toFun) X W.zeroSet := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hyX, hadd, hresp⟩ := hy
    have hadd' : y 0 + y 2 = y 1 + y 3 := by
      have h0 : y 0 - y 1 + y 2 - y 3 = 0 := by
        have := hadd
        simp only [IsAdditiveTuple, altSum, Fin.sum_univ_four] at this
        simpa [sub_eq_add_neg, add_assoc] using this
      calc y 0 + y 2 = (y 0 - y 1 + y 2 - y 3) + (y 1 + y 3) := by abel
        _ = y 1 + y 3 := by rw [h0, zero_add]
    refine ⟨hyX 0, hyX 1, hyX 3, hyX 2, hadd', ?_⟩
    intro z hz hz0 hz1 hz3 hz2
    have hres := hresp z (by
      intro j
      rw [hdom]
      fin_cases j
      · exact ⟨hz, hz0⟩
      · exact ⟨hz, hz1⟩
      · exact ⟨hz, hz2⟩
      · exact ⟨hz, hz3⟩)
    simp only [Fin.sum_univ_four] at hres
    simp only [qformV, e]
    have : (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) • (Φ (y 0)).toFun z + (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) • (Φ (y 1)).toFun z +
        (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) • (Φ (y 2)).toFun z + (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) • (Φ (y 3)).toFun z =
        (Φ (y 0)).toFun z - (Φ (y 1)).toFun z - (Φ (y 3)).toFun z + (Φ (y 2)).toFun z := by
      simp
      abel
    rw [← this]
    exact hres
  have hcard : F.card ≤ (QV α (fun a => (Φ a).toFun) X W.zeroSet).ncard := by
    calc F.card = (F.image e).card := (Finset.card_image_of_injective _ he).symm
      _ = (↑(F.image e) : Set (G₀ × G₀ × G₀ × G₀)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  exact le_trans hlarge (by exact_mod_cast hcard)

open Classical in
/-- Weak transitivity of the collections `QV α φ X (S (i-1))` along a nested chain `S` with `TransVan` between consecutive
members, for `c' |G_0|` pairs `(b₁, b₂) = (y + a, y)` ([Mil26] L1763-L1767): the sum of the two relations vanishes on
`S_{i+j-2} ∩ V_{a₁} ∩ ⋯ ∩ V_{a₄} ∩ V_{b₂}` (`V_{b₁}` is redundant), and `TransVan` passes to `S_{i+j-1}`. -/
lemma ph4s1_qv_trans [Fintype G₀] (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (c' : ℝ)
    (S : ℕ → Set (∀ i, G i)) (hanti : ∀ m n, m ≤ n → S n ⊆ S m) (htrans : ∀ n, TransVan α φ X c' (S n) (S (n + 1)))
    (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (a₁ a₂ a₃ a₄ : G₀) (h₁ : a₁ ∈ X) (h₂ : a₂ ∈ X) (h₃ : a₃ ∈ X) (h₄ : a₄ ∈ X)
    (hadd : a₁ + a₄ = a₂ + a₃)
    (hb : c' * (Fintype.card G₀ : ℝ) ≤
      ({b : G₀ × G₀ | b.1 ∈ X ∧ b.2 ∈ X ∧ (a₁, a₂, b.1, b.2) ∈ QV α φ X (S (i - 1)) ∧
        (b.1, b.2, a₃, a₄) ∈ QV α φ X (S (j - 1))}.ncard : ℝ)) :
    (a₁, a₂, a₃, a₄) ∈ QV α φ X (S (i + j - 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, i + j - 1 = n + 1 := ⟨i + j - 2, by omega⟩
  have hin : S n ⊆ S (i - 1) := hanti _ _ (by omega)
  have hjn : S n ⊆ S (j - 1) := hanti _ _ (by omega)
  refine ⟨h₁, h₂, h₃, h₄, hadd, ?_⟩
  rw [hn]
  refine htrans n a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄ hadd ?_
  set Y : Finset G₀ := Finset.univ.filter fun y : G₀ => ∀ z ∈ S n, z ∈ α.zeroSet a₁ → z ∈ α.zeroSet a₂ →
    z ∈ α.zeroSet a₃ → z ∈ α.zeroSet a₄ → z ∈ α.zeroSet y → qformV φ (a₁, a₂, a₃, a₄) z = 0 with hY
  refine le_trans hb ?_
  have hle : ({b : G₀ × G₀ | b.1 ∈ X ∧ b.2 ∈ X ∧ (a₁, a₂, b.1, b.2) ∈ QV α φ X (S (i - 1)) ∧
        (b.1, b.2, a₃, a₄) ∈ QV α φ X (S (j - 1))}).ncard ≤ Y.card := by
    rw [← Set.ncard_coe_finset Y]
    refine Set.ncard_le_ncard_of_injOn (fun b => b.2) ?_ ?_ (Set.toFinite _)
    · intro b hb'
      obtain ⟨hb1, hb2, hq1, hq2⟩ := hb'
      simp only [hY, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      intro z hz hz1 hz2 hz3 hz4 hzb
      have hbadd : a₁ + b.2 = a₂ + b.1 := hq1.2.2.2.2.1
      have hb1' : b.1 = a₁ + b.2 - a₂ := by rw [hbadd]; abel
      have hzb1 : z ∈ α.zeroSet b.1 := by
        rw [hb1']
        exact linSys_mem_sub α (linSys_mem_add α hz1 hzb) hz2
      have e1 := hq1.2.2.2.2.2 z (hin hz) hz1 hz2 hzb1 hzb
      have e2 := hq2.2.2.2.2.2 z (hjn hz) hzb1 hzb hz3 hz4
      have e : qformV φ (a₁, a₂, a₃, a₄) z = qformV φ (a₁, a₂, b.1, b.2) z + qformV φ (b.1, b.2, a₃, a₄) z := by
        simp only [qformV]; abel
      rw [e, e1, e2, add_zero]
    · intro b hb' b' hb'' hbb
      obtain ⟨_, _, hq1, _⟩ := hb'
      obtain ⟨_, _, hq1', _⟩ := hb''
      have h1 : a₁ + b.2 = a₂ + b.1 := hq1.2.2.2.2.1
      have h1' : a₁ + b'.2 = a₂ + b'.1 := hq1'.2.2.2.2.1
      have hbb' : b.2 = b'.2 := hbb
      have : b.1 = b'.1 := by
        have : a₂ + b.1 = a₂ + b'.1 := by rw [← h1, ← h1', hbb']
        exact add_left_cancel this
      exact Prod.ext this hbb'
  exact_mod_cast hle

/-- Entries of `y ∈ 𝒵_{ℓ+1}^{(a)}` lie in `A`. -/
lemma ph4s1_absgZ_mem (A : Set G₀) (Q : Set (G₀ × G₀ × G₀ × G₀)) (ℓ : ℕ) (a : Fin (ℓ + 1) → G₀)
    (y : Fin (3 * (ℓ + 1)) → G₀) (hy : y ∈ absgZ A Q ℓ a) : ∀ j, y j ∈ A := by
  cases ℓ with
  | zero => exact hy.1
  | succ ℓ => exact hy.1

end Hyps

section Main

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {G₀ : Type} [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H] {r : ℕ}

open Classical in
/-- **`Mil26.ph4step1`, the choice of the chain `W`, the hypotheses of the BSG theorem, its application and the chain equality claim**
([Mil26] L1758-L1780), with repairs of the printed text: the nested chain `W_{n+1} = W_n ∩ Z_{n+1}`, the hypothesis `|G_0| ≥ 8/c` of
`absg`, `c' = (c/2)^C`. For a system of MM-maps `Φ_x = φ_x : W ∩ V_x → H` (`V_x` linear in `x`) with at least `c |G_0|³` additive
quadruples in `X` variety-respected, there are a homogeneous variety `W' = W_{36} ⊆ W` of codimension
`≤ K (r + 1 + log (2/c))^B` (the source's `(r + log c⁻¹)^{O(1)}`) and `X' ⊆ X` of size `≥ (c/2)^D |G_0|` such that for every
`(ℓ+1)`-tuple `a` in `X'` (`ℓ + 1 ≤ kabs`) the collection `𝒵_{ℓ+1}^{(a)}` (`absgZ`) of `3(ℓ+1)`-tuples in `X` has
`≥ (c/2)^{E(ℓ+1)} |G_0|^{3(ℓ+1)-1}` elements, each `b` with `∑ (-1)^{i+1} a_i = ∑ (-1)^{i+1} b_i` (so `b` is additive when `a` is) and
the chain equality `∑ (-1)^{i+1} φ_{a_i} = ∑ (-1)^{i+1} φ_{b_i}` on `W' ∩ ⋂ V_{a_j} ∩ ⋂ V_{b_j}`.

The constants `C, D, E` (from `absg`) depend on `kabs` only; `K, B` on `p`, `k` and `kabs`. The variety `W'` is the output
of a chain that does not depend on `X`, `Φ`'s values, or `a` (it depends on `W`, `α`, `c`). The printed claim restricts to
`V_{a_1} ∩ ⋯ ∩ V_{a_{ℓ-1}} ∩ V_{b_1} ∩ ⋯ ∩ V_{b_{3ℓ-1}}` for additive `a`; here all `V`'s are intersected (for additive tuples
the last `V` is implied by the others). -/
theorem ph4step1_round (kabs : ℕ) :
    ∃ (C D : ℝ) (E : ℕ → ℝ), 0 < C ∧ 0 < D ∧ (∀ ℓ, 0 < E ℓ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] [Fintype ι], ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
        ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
          (H : Type) [AddCommGroup H] [Module (ZMod p) H]
          (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
          {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r), W.IsHomogeneous →
          ∀ (Φ : G₀ → MMMap p G H (r + r)), (∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
          ∀ (X : Finset G₀) (c : ℝ), 0 < c → c ≤ 1 →
            c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun y : Fin 4 → G₀ =>
              (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ) →
            8 / c ≤ (Fintype.card G₀ : ℝ) →
          ∃ (s : ℕ) (W' : MixedLinearMap p G s), W'.IsHomogeneous ∧ W'.zeroSet ⊆ W.zeroSet ∧
            (s : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            ∃ X' : Finset G₀, X' ⊆ X ∧ (c / 2) ^ D * (Fintype.card G₀ : ℝ) ≤ X'.card ∧
              ∀ ℓ : ℕ, ℓ + 1 ≤ kabs → ∀ a : Fin (ℓ + 1) → G₀, (∀ j, a j ∈ X') →
                (c / 2) ^ (E (ℓ + 1)) * (Fintype.card G₀ : ℝ) ^ (3 * (ℓ + 1) - 1) ≤
                  (absgZ (X : Set G₀) (QV α (fun a => (Φ a).toFun) X W'.zeroSet) ℓ a).ncard ∧
                ∀ b ∈ absgZ (X : Set G₀) (QV α (fun a => (Φ a).toFun) X W'.zeroSet) ℓ a,
                  (∀ j, b j ∈ X) ∧
                  ∑ i : Fin (ℓ + 1), (-1 : ℤ) ^ (i.val + 1) • a i =
                    ∑ i : Fin (3 * (ℓ + 1)), (-1 : ℤ) ^ (i.val + 1) • b i ∧
                  ∀ z ∈ W'.zeroSet, (∀ j, z ∈ α.zeroSet (a j)) → (∀ j, z ∈ α.zeroSet (b j)) →
                    sgnMap (fun a => (Φ a).toFun) a z = sgnMap (fun a => (Φ a).toFun) b z := by
  obtain ⟨C, D, hC, hD, E, hE, habsg⟩ := Mil26.absg kabs
  refine ⟨C, D, E, hC, hD, hE, fun p _ ι _ _ => ?_⟩
  obtain ⟨C₁, D₁, hC₁, hD₁, hstep⟩ := ph4s1_step ι p
  obtain ⟨Kb, Eb, hKb, hEb, hbound⟩ := ph4s1_iter_bound C₁ D₁ hC₁ hD₁ 35
  have hm1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  refine ⟨Kb * (max 1 C) ^ Eb, Eb, by positivity, by linarith, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW Φ hdom X c hc hc1 hlarge h8
  set φ : G₀ → (∀ i, G i) → H := fun a => (Φ a).toFun with hφ
  set c' : ℝ := (c / 2) ^ C with hc'
  have hc2 : 0 < c / 2 := by positivity
  have hc'pos : 0 < c' := Real.rpow_pos_of_pos hc2 _
  have hc'1 : c' ≤ 1 := Real.rpow_le_one hc2.le (by linarith) hC.le
  obtain ⟨f, hf0, hf⟩ := ph4s1_chain C₁ D₁ α c' W hW (hstep G G₀ H α c' hc'pos hc'1)
  set S : ℕ → Set (∀ i, G i) := fun n => (f n).2.zeroSet with hS
  have hanti : ∀ m n, m ≤ n → S n ⊆ S m := by
    have := antitone_nat_of_succ_le (f := S) (fun n => (hf n).2.1)
    exact fun m n h => this h
  have hS0 : S 0 = W.zeroSet := by
    show (f 0).2.zeroSet = W.zeroSet
    rw [hf0]
  have hmlt : ∀ n, ∀ x ∈ X, IsMultilinearOn (S n ∩ α.zeroSet x) (φ x) := by
    intro n x _
    have h1 := (Φ x).isMultilinearOn
    rw [hdom x] at h1
    refine h1.mono (Set.inter_subset_inter_left _ ?_)
    rw [← hS0]
    exact hanti 0 n (Nat.zero_le _)
  have htrans : ∀ n, TransVan α φ X c' (S n) (S (n + 1)) := fun n => (hf n).2.2.2 X φ (hmlt n)
  have hQ1 : ∀ i, 1 ≤ i → i ≤ 36 → ∀ q ∈ (fun i => QV α φ X (S (i - 1))) i,
      q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1 :=
    fun i _ _ q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩
  have hQ2 : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ (((fun i => QV α φ X (S (i - 1))) 1).ncard : ℝ) := by
    have := ph4s1_qv_large W α Φ hdom X c hlarge
    simpa [hS0, hφ] using this
  have hQ3 : ∀ i, 1 ≤ i → i ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G₀, (a₁, a₂, a₃, a₄) ∈ (fun i => QV α φ X (S (i - 1))) i →
      (a₃, a₄, a₁, a₂) ∈ (fun i => QV α φ X (S (i - 1))) i ∧ (a₂, a₁, a₄, a₃) ∈ (fun i => QV α φ X (S (i - 1))) i ∧
        (a₁, a₃, a₂, a₄) ∈ (fun i => QV α φ X (S (i - 1))) i :=
    fun i _ _ a₁ a₂ a₃ a₄ h => ph4s1_qv_symm h
  have hQ4 : ∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G₀,
      a₁ ∈ X → a₂ ∈ X → a₃ ∈ X → a₄ ∈ X → a₁ + a₄ = a₂ + a₃ →
      c' * (Fintype.card G₀ : ℝ) ≤ ({b : G₀ × G₀ | b.1 ∈ X ∧ b.2 ∈ X ∧
        (a₁, a₂, b.1, b.2) ∈ (fun i => QV α φ X (S (i - 1))) i ∧
        (b.1, b.2, a₃, a₄) ∈ (fun i => QV α φ X (S (i - 1))) j}.ncard : ℝ) →
      (a₁, a₂, a₃, a₄) ∈ (fun i => QV α φ X (S (i - 1))) (i + j) :=
    fun i j hi hj _ a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄ hadd hb =>
      ph4s1_qv_trans α φ X c' S hanti htrans i j hi hj a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄ hadd hb
  obtain ⟨X', hX'X, hX'card, hX'⟩ := habsg G₀ X (fun i => QV α φ X (S (i - 1))) c c' hQ1 hQ2 hQ3 hQ4 hc
    (le_refl _) h8
  have hL0 : 0 ≤ Real.log c'⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc'pos]; exact hc'1)
  have hσ := hbound r (Real.log c'⁻¹) hL0 (fun n => (f n).1) (by rw [hf0]) (fun m => (hf m).2.2.1)
  have hlog : Real.log c'⁻¹ = C * Real.log (2 / c) := by
    rw [Real.log_inv, hc', Real.log_rpow hc2]
    have : Real.log (c / 2) = - Real.log (2 / c) := by rw [← Real.log_inv, inv_div]
    rw [this]; ring
  have hlog2 : 0 ≤ Real.log (2 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbase : (r : ℝ) + 1 + Real.log c'⁻¹ ≤ max 1 C * ((r : ℝ) + 1 + Real.log (2 / c)) := by
    rw [hlog]
    have h1 : C ≤ max 1 C := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 hlog2]
  have hbound' : ((f 35).1 : ℝ) ≤ Kb * (max 1 C) ^ Eb * ((r : ℝ) + 1 + Real.log (2 / c)) ^ Eb := by
    refine hσ.trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hbase (by linarith)) hKb.le
  have hQadd : ∀ q ∈ QV α φ X (f 35).2.zeroSet, q.1 + q.2.2.2 = q.2.1 + q.2.2.1 :=
    fun q hq => hq.2.2.2.2.1
  refine ⟨(f 35).1, (f 35).2, (hf 35).1, ?_, hbound', X', hX'X, hX'card, ?_⟩
  · rw [← hS0]
    exact hanti 0 35 (Nat.zero_le _)
  · intro ℓ hℓ a ha
    refine ⟨(hX' ℓ hℓ a ha), fun b hb => ⟨ph4s1_absgZ_mem _ _ ℓ a b hb, ph4s1_absgZ_sum _ _ hQadd ℓ a b hb, ?_⟩⟩
    intro z hz hza hzb
    exact ph4s1_chain_eq α φ X (S 35) ℓ a b hb z hz hza hzb

end Main

end RestrictedAPInverse.Mil26F
