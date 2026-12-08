module

public import RestrictedAPInverse.Mil26F.Phase1Step1Dens
public import RestrictedAPInverse.Frozen.Mil26.Absg

/-!
# [Mil26] Phase 1, Step 1.1: the collections `𝒬_i`, the hypotheses of `absg`, and the unpacking

Steps of `phase1step1prop` (arXiv:2609.33733v2/multihom2.tex L1241-L1250):

* the hypotheses of the BSG theorem (L1241-L1245): `bsg_hypotheses`, for the collections `QSet φ X c i`;
* the unpacking of tuples (L1247-L1250): `unpack_tuples`, which applies
  `RestrictedAPInverse.Mil26.absg`.

The constants of `unpack_tuples` come from `absg` and depend only on the bound `kabs` for the tuple length, not on `p`,
the spaces, `c` or the system. `absg` is used only through its statement.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section QSet

variable {G₀ : Type} [AddCommGroup G₀] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

/-- The quadruple map `φ_{q₁} - φ_{q₂} - φ_{q₃} + φ_{q₄}`. -/
def qform (φ : G₀ → (∀ i, G i) → H) (q : G₀ × G₀ × G₀ × G₀) (z : ∀ i, G i) : H :=
  φ q.1 z - φ q.2.1 z - φ q.2.2.1 z + φ q.2.2.2 z

open Classical in
/-- **The collections `𝒬_i`** of the hypotheses of the BSG theorem in `phase1step1prop` ([Mil26] L1241-L1242): the additive quadruples
`(ẋ₁, x₂, x₃, ẋ₄)` (`x₁ + x₄ = x₂ + x₃`) in `X` with `|Z(φ_{x₁} - φ_{x₂} - φ_{x₃} + φ_{x₄})| ≥ c^i |G_{[k]}|`. -/
def QSet (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (c : ℝ) (i : ℕ) : Set (G₀ × G₀ × G₀ × G₀) :=
  {q | q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1 ∧
    c ^ i * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun z => qform φ q z = 0).card : ℝ)}

/-- The quadruple map of a quadruple in `X` is multilinear. -/
lemma qform_ml {φ : G₀ → (∀ i, G i) → H} {X : Finset G₀} (hφ : ∀ x ∈ X, IsMultilinearOn Set.univ (φ x))
    {q : G₀ × G₀ × G₀ × G₀} (h1 : q.1 ∈ X) (h2 : q.2.1 ∈ X) (h3 : q.2.2.1 ∈ X) (h4 : q.2.2.2 ∈ X) :
    IsMultilinearOn Set.univ (qform φ q) :=
  mlon_add (mlon_sub (mlon_sub (hφ _ h1) (hφ _ h2)) (hφ _ h3)) (hφ _ h4)

/-- Members of `𝒬_i` have zero-density `c^i`. -/
lemma QSet.zd {φ : G₀ → (∀ i, G i) → H} {X : Finset G₀} (hφ : ∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) {c : ℝ}
    {i : ℕ} {q : G₀ × G₀ × G₀ × G₀} (hq : q ∈ QSet φ X c i) : ZD (qform φ q) (c ^ i) :=
  ⟨qform_ml hφ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1, hq.2.2.2.2.2⟩

/-- Membership criterion for `𝒬_i`. -/
lemma mem_QSet_of_zd {φ : G₀ → (∀ i, G i) → H} {X : Finset G₀} {c : ℝ} {i : ℕ} {q : G₀ × G₀ × G₀ × G₀}
    (h1 : q.1 ∈ X) (h2 : q.2.1 ∈ X) (h3 : q.2.2.1 ∈ X) (h4 : q.2.2.2 ∈ X)
    (hadd : q.1 + q.2.2.2 = q.2.1 + q.2.2.1) (hz : ZD (qform φ q) (c ^ i)) : q ∈ QSet φ X c i :=
  ⟨h1, h2, h3, h4, hadd, hz.2⟩

open Classical in
/-- The additive quadruples `(y₀, …, y₃)` in `X` (`y₀ - y₁ + y₂ - y₃ = 0`) that are `c`-respected for `φ`
([Mil26] L1225-L1228; the hypothesis of `phase1step1prop` is `c |G_0|³ ≤ |respQuads φ X c|`). -/
noncomputable def respQuads (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (c : ℝ) [Fintype G₀] :
    Finset (Fin 4 → G₀) :=
  Finset.univ.filter fun y : Fin 4 → G₀ => (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsCRespected φ c y

end QSet

section Hyp

variable (p : ℕ) [Fact p.Prime] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀] {ι : Type}
  [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type}
  [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

/-- Symmetry (S1)-(S3) of the collections `𝒬_i` ([Mil26] L1243: "(i) and (ii) trivially hold"). -/
lemma qset_symm {φ : G₀ → (∀ i, G i) → H} {X : Finset G₀} (hφ : ∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) {c : ℝ}
    {i : ℕ} {a₁ a₂ a₃ a₄ : G₀} (h : (a₁, a₂, a₃, a₄) ∈ QSet φ X c i) :
    (a₃, a₄, a₁, a₂) ∈ QSet φ X c i ∧ (a₂, a₁, a₄, a₃) ∈ QSet φ X c i ∧ (a₁, a₃, a₂, a₄) ∈ QSet φ X c i := by
  have hz := QSet.zd hφ h
  obtain ⟨h1, h2, h3, h4, hadd, _⟩ := h
  simp only at h1 h2 h3 h4 hadd
  refine ⟨?_, ?_, ?_⟩
  · refine mem_QSet_of_zd h3 h4 h1 h2 (by simp only; rw [add_comm a₃ a₂, add_comm a₄ a₁]; exact hadd.symm) ?_
    exact hz.neg.congr fun z => by simp only [qform]; abel
  · refine mem_QSet_of_zd h2 h1 h4 h3 (by simp only; exact hadd.symm) ?_
    exact hz.neg.congr fun z => by simp only [qform]; abel
  · refine mem_QSet_of_zd h1 h3 h2 h4 (by simp only; rw [add_comm a₃ a₂]; exact hadd) ?_
    exact hz.congr fun z => by simp only [qform]; abel

include p in
/-- Weak transitivity of the collections `𝒬_i` with `c' = 1/|G_0|` ([Mil26] L1244-L1245): a single pair `(b, b')`
suffices, by `Mil26.poscorvars` (zero-densities multiply under sums). -/
lemma qset_trans {φ : G₀ → (∀ i, G i) → H} {X : Finset G₀} (hφ : ∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) {c : ℝ}
    (hc : 0 ≤ c) {i j : ℕ} {a₁ a₂ a₃ a₄ : G₀} (h1 : a₁ ∈ X) (h2 : a₂ ∈ X) (h3 : a₃ ∈ X) (h4 : a₄ ∈ X)
    (hadd : a₁ + a₄ = a₂ + a₃)
    (hb : (1 / (Fintype.card G₀ : ℝ)) * (Fintype.card G₀ : ℝ) ≤
      ({b : G₀ × G₀ | b.1 ∈ X ∧ b.2 ∈ X ∧ (a₁, a₂, b.1, b.2) ∈ QSet φ X c i ∧
        (b.1, b.2, a₃, a₄) ∈ QSet φ X c j}.ncard : ℝ)) :
    (a₁, a₂, a₃, a₄) ∈ QSet φ X c (i + j) := by
  have hn : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  rw [one_div, inv_mul_cancel₀ hn.ne'] at hb
  have hne : ({b : G₀ × G₀ | b.1 ∈ X ∧ b.2 ∈ X ∧ (a₁, a₂, b.1, b.2) ∈ QSet φ X c i ∧
        (b.1, b.2, a₃, a₄) ∈ QSet φ X c j}.ncard) ≠ 0 := by
    intro h0
    rw [h0] at hb
    norm_num at hb
  obtain ⟨b, hbX, hbX', hq1, hq2⟩ := Set.nonempty_of_ncard_ne_zero hne
  have z1 := QSet.zd hφ hq1
  have z2 := QSet.zd hφ hq2
  have hz := ZD.add p (pow_nonneg hc j) z1 z2
  refine mem_QSet_of_zd h1 h2 h3 h4 hadd ?_
  rw [pow_add]
  exact hz.congr fun z => by simp only [qform]; abel

/-- Largeness `|𝒬₁| ≥ c |G_0|³` ([Mil26] L1243): the hypothesis of the proposition (at least `c |G_0|³` additive
quadruples in `X` are `c`-respected) read through the bijection `(y₀, y₁, y₂, y₃) ↦ (y₀, y₁, y₃, y₂)` between additive
quadruples `y₀ - y₁ + y₂ - y₃ = 0` and the quadruples `(ẋ₁, x₂, x₃, ẋ₄)` of `𝒬₁`. -/
lemma qset_large {φ : G₀ → (∀ i, G i) → H} {X : Finset G₀} {c : ℝ}
    (hlarge : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((respQuads φ X c).card : ℝ)) :
    c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((QSet φ X c 1).ncard : ℝ) := by
  classical
  set F := respQuads φ X c with hF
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
  have hsub : (↑(F.image e) : Set (G₀ × G₀ × G₀ × G₀)) ⊆ QSet φ X c 1 := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    simp only [hF, respQuads, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hyX, hadd, hresp⟩ := hy
    have hadd' : y 0 + y 2 = y 1 + y 3 := by
      have h0 : y 0 - y 1 + y 2 - y 3 = 0 := by
        have := hadd
        simp only [IsAdditiveTuple, altSum, Fin.sum_univ_four] at this
        simpa [sub_eq_add_neg, add_assoc] using this
      calc y 0 + y 2 = (y 0 - y 1 + y 2 - y 3) + (y 1 + y 3) := by abel
        _ = y 1 + y 3 := by rw [h0, zero_add]
    refine ⟨hyX 0, hyX 1, hyX 3, hyX 2, hadd', ?_⟩
    have hq : ∀ z, altMap φ y z = qform φ (e y) z := by
      intro z
      simp only [altMap, qform, e, Fin.sum_univ_four]
      simp [sub_eq_add_neg, add_assoc]
      abel
    have := hresp
    simp only [IsCRespected, hq] at this
    simpa using this
  have hcard : F.card ≤ (QSet φ X c 1).ncard := by
    calc F.card = (F.image e).card := (Finset.card_image_of_injective _ he).symm
      _ = (↑(F.image e) : Set (G₀ × G₀ × G₀ × G₀)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  exact le_trans hlarge (by exact_mod_cast hcard)

include p in
/-- **The hypotheses of the BSG theorem in `phase1step1prop`** ([Mil26] L1241-L1245): the collections `𝒬_i = QSet φ X c i`
(`i ∈ [36]`) of additive quadruples in `X` with `|Z(φ_{x₁} - φ_{x₂} - φ_{x₃} + φ_{x₄})| ≥ c^i |G_{[k]}|` satisfy the
hypotheses of the abstract Balog-Szemerédi-Gowers theorem `Mil26.absg` with `A = X` and `c' = 1/|G_0|`, in the exact
shape of the hypotheses of `RestrictedAPInverse.Mil26.absg`: quadruples in `X` (additive), largeness, symmetry
(S1)-(S3), and weak transitivity with `c' = 1/|G_0|` (a single pair `(b, b')` suffices). -/
theorem bsg_hypotheses (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (hφ : ∀ x ∈ X, IsMultilinearOn Set.univ (φ x))
    (c : ℝ) (hc : 0 ≤ c)
    (hlarge : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((respQuads φ X c).card : ℝ)) :
    (∀ i, 1 ≤ i → i ≤ 36 → ∀ q ∈ QSet φ X c i,
      q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1) ∧
    c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((QSet φ X c 1).ncard : ℝ) ∧
    (∀ i, 1 ≤ i → i ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G₀, (a₁, a₂, a₃, a₄) ∈ QSet φ X c i →
      (a₃, a₄, a₁, a₂) ∈ QSet φ X c i ∧ (a₂, a₁, a₄, a₃) ∈ QSet φ X c i ∧
        (a₁, a₃, a₂, a₄) ∈ QSet φ X c i) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G₀,
      a₁ ∈ X → a₂ ∈ X → a₃ ∈ X → a₄ ∈ X → a₁ + a₄ = a₂ + a₃ →
      (1 / (Fintype.card G₀ : ℝ)) * (Fintype.card G₀ : ℝ) ≤
        ({b : G₀ × G₀ | b.1 ∈ X ∧ b.2 ∈ X ∧ (a₁, a₂, b.1, b.2) ∈ QSet φ X c i ∧
          (b.1, b.2, a₃, a₄) ∈ QSet φ X c j}.ncard : ℝ) →
      (a₁, a₂, a₃, a₄) ∈ QSet φ X c (i + j)) := by
  refine ⟨fun i _ _ q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩, qset_large hlarge,
    fun i _ _ a₁ a₂ a₃ a₄ h => qset_symm hφ h, ?_⟩
  intro i j _ _ _ a₁ a₂ a₃ a₄ h1 h2 h3 h4 hadd hb
  exact qset_trans p hφ hc h1 h2 h3 h4 hadd hb

end Hyp

section Unpack

/-- **The unpacking of tuples in `phase1step1prop`** ([Mil26] L1247-L1250): applying the abstract BSG theorem
(`RestrictedAPInverse.Mil26.absg`, with `k = kabs`) to the collections `𝒬_i = QSet φ X c i` (`bsg_hypotheses`), with
`c' = 1/|G_0|` (the hypotheses `c' ≤ (c/2)^C` and `|G_0| ≥ 8/c` hold when `|G_0| ≥ max (8/c) ((2/c)^C)`), there is
`X' ⊆ X` of size `≥ (c/2)^D |G_0|` such that for every `(ℓ+1)`-tuple `a` in `X'` (`ℓ + 1 ≤ kabs`) the set
`U_a = 𝒵_{ℓ+1}^{(a)}` (`absgZ`) of `3(ℓ+1)`-tuples has at least `(c/2)^{E(ℓ+1)} |G_0|^{3(ℓ+1)-1}` elements, and every
`u ∈ U_a` has `ZD (∑ (-1)^{i+1} φ_{a_i} - ∑ (-1)^{i+1} φ_{u_i}) (c^{36})^{2ℓ+1}` (`Mil26.poscorvars` applied along the
recursion of `absgZ`: `zd_absgZ`). The constants `C, D, E` depend only on `kabs` (they come from `absg`; in particular not
on `p`, the spaces, `c`, `X` or the system). -/
theorem unpack_tuples (kabs : ℕ) :
    ∃ (C D : ℝ) (E : ℕ → ℝ), 0 < C ∧ 0 < D ∧ (∀ ℓ, 0 < E ℓ) ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀] (c : ℝ), 0 < c →
        ∀ (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H), (∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) →
        c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((respQuads φ X c).card : ℝ) →
        max (8 / c) ((2 / c) ^ C) ≤ (Fintype.card G₀ : ℝ) →
        ∃ X' : Finset G₀, X' ⊆ X ∧ (c / 2) ^ D * (Fintype.card G₀ : ℝ) ≤ X'.card ∧
          ∀ ℓ : ℕ, ℓ + 1 ≤ kabs → ∀ a : Fin (ℓ + 1) → G₀, (∀ j, a j ∈ X') →
            (c / 2) ^ (E (ℓ + 1)) * (Fintype.card G₀ : ℝ) ^ (3 * (ℓ + 1) - 1) ≤
                (absgZ (X : Set G₀) (QSet φ X c 36) ℓ a).ncard ∧
              ∀ y ∈ absgZ (X : Set G₀) (QSet φ X c 36) ℓ a,
                ZD (fun z => sgnMap φ a z - sgnMap φ y z) ((c ^ 36) ^ (2 * ℓ + 1)) := by
  obtain ⟨C, D, hC, hD, E, hE, habsg⟩ := Mil26.absg kabs
  refine ⟨C, D, E, hC, hD, hE, ?_⟩
  intro p _ ι _ _ G _ _ H _ _ _ G₀ _ _ _ c hc X φ hφ hlarge hG
  have hn : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hGmax := hG
  have h8 : 8 / c ≤ (Fintype.card G₀ : ℝ) := le_trans (le_max_left _ _) hGmax
  have hC' : (2 / c) ^ C ≤ (Fintype.card G₀ : ℝ) := le_trans (le_max_right _ _) hGmax
  obtain ⟨hs1, hs2, hs3, hs4⟩ := bsg_hypotheses p φ X hφ c hc.le hlarge
  have hc' : 1 / (Fintype.card G₀ : ℝ) ≤ (c / 2) ^ C := by
    have h2c : (0 : ℝ) < 2 / c := by positivity
    have : (c / 2) ^ C = ((2 / c) ^ C)⁻¹ := by
      rw [← Real.inv_rpow h2c.le, inv_div]
    rw [this, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos h2c _) hC'
  obtain ⟨X', hX'X, hX'card, hX'⟩ := habsg G₀ X (fun i => QSet φ X c i) c (1 / (Fintype.card G₀ : ℝ))
    hs1 hs2 hs3 (fun i j hi hj hij a₁ a₂ a₃ a₄ h1 h2 h3 h4 hadd hb =>
      hs4 i j hi hj hij a₁ a₂ a₃ a₄ h1 h2 h3 h4 hadd (by
        rw [one_div, inv_mul_cancel₀ hn.ne']
        have : (1 : ℝ) ≤ ((Fintype.card G₀ : ℝ))⁻¹ * (Fintype.card G₀ : ℝ) := by
          rw [inv_mul_cancel₀ hn.ne']
        exact le_trans this (by simpa [one_div] using hb))) hc hc' h8
  refine ⟨X', hX'X, hX'card, fun ℓ hℓ a ha => ⟨hX' ℓ hℓ a ha, ?_⟩⟩
  exact zd_absgZ p φ (X : Set G₀) (QSet φ X c 36) (c ^ 36) (by positivity) (fun q hq => QSet.zd hφ hq) ℓ a

end Unpack

end RestrictedAPInverse.Mil26F
