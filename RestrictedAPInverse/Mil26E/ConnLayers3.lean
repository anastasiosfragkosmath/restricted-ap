module

public import RestrictedAPInverse.Mil26E.ConnLayers2

/-!
# [Mil26] §3: connected layers (part C: the induction and `connectedlayerslemma`)

Source passages (arXiv:2609.33733v2/multihom2.tex L589-L637):

* `connectedlayerslemma`, common slice point (L596-L621): `common_slice_point`, from `independence_criterion` and
  `bad_pair_count`;
* `connectedlayerslemma`, slice induction hypothesis and path joining (L623-L636): `slice_path` (a common slice
  point for which the slice is `η^{1/4}`-quasirandom is found by counting against `bad_slice_count`; the induction
  hypothesis `ConnAux` is applied to the slice) and `typical_pair` (the passage from most pairs to the given points `x, y`
  by the ball bound `ball_exists`, with the strict inequality that bad pairs are fewer than pairs of ball points);
* `connectedlayerslemma` (L589-L591): `connectedlayerslemma`.

The induction (`ConnAux`) is on the number `m` of active coordinates; the base cases `m = 0, 1` (not printed) are
`connAux_zero`, `connAux_one`; the step needs `m ≥ 1`, i.e. `|A| ≥ 2` (`bad_pair_count` needs a second coordinate).
Constants: `C = 4C' + 2m + 10` from `C'` for `m` active coordinates (explicit form of the source's `\blc`).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Aux

variable (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] (G : ι → Type*)
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The statement proved by induction on `m = |A|`, the number of active coordinates (the slices of the source's induction
keep the index type and ignore the removed coordinate, so the induction runs over the active set `A`; moves are only
needed in `A`, and the layer is invariant under the other coordinates). `C` is the constant of the source (its `\blc`);
the hypothesis "constant components vanish" replaces homogeneity, which is not stable under slicing. -/
def ConnAux (m C : ℕ) : Prop :=
  ∀ (A : Finset ι), A.card = m → ∀ (r s : ℕ) (ρ : Fin r → (∀ i, G i) → ZMod p) (β : MixedLinearMap p G s),
    (∀ l, IsFormOn p A (ρ l)) → (∀ j, β.supp j ⊆ A) → (∀ j, β.supp j = ∅ → ∀ x, β.comp j x = 0) →
    ∀ η : ℝ, 0 < η → η ≤ ((p : ℝ) ^ (C * (r + s + 1)))⁻¹ → IsQuasirandomMapWrt p η ρ β →
      ∀ μ : Fin r → ZMod p, (∃ x, x ∈ connLayer ρ β μ) ∧
        ∀ x ∈ connLayer ρ β μ, ∀ y ∈ connLayer ρ β μ, (∀ i ∉ A, x i = y i) →
          NearIn (connLayer ρ β μ) ((m + 2) ^ 2) x y

end Aux

section Induction

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s : ℕ}

lemma supp_eq_empty_of_notMem {d : ι} {S : Finset ι} (hS : S ⊆ {d}) (hj : d ∉ S) : S = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => hj ?_
  have : i = d := by simpa using hS hi
  rw [← this]; exact hi

open Classical in
/-- Base case `|A| = 1` of the non-emptiness: a single linear system. -/
lemma exists_point_of_card_one {d : ι} {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p ({d} : Finset ι) (ρ l)) {β : MixedLinearMap p G s} (hβ : ∀ j, β.supp j ⊆ {d})
    (hβc : ∀ j, β.supp j = ∅ → ∀ x, β.comp j x = 0) {η : ℝ} (hη1 : η < 1)
    (hqr : IsQuasirandomMapWrt p η ρ β) (μ : Fin r → ZMod p) : ∃ x, x ∈ connLayer ρ β μ := by
  set T := soloHom (Finset.mem_singleton_self d) hρ β (0 : ∀ i, G i) with hT
  set w : Fin r ⊕ Fin s → ZMod p := Sum.elim μ (fun _ => 0) with hw
  have hmem : ∃ t, T t = w := by
    by_contra hcon
    push Not at hcon
    let Tl : G d →ₗ[ZMod p] (Fin r ⊕ Fin s → ZMod p) := AddMonoidHom.toZModLinearMap p T
    have hwW : w ∉ LinearMap.range Tl := by
      rintro ⟨z, hz⟩
      exact hcon z hz
    obtain ⟨f, hfw, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hwW inferInstance
    have hfT : ∀ z, f (T z) = 0 := by
      intro z
      have h1 : f (Tl z) ∈ (LinearMap.range Tl).map f := Submodule.mem_map_of_mem ⟨z, rfl⟩
      rw [hfW] at h1
      exact (Submodule.mem_bot _).1 h1
    set c : (Fin r ⊕ Fin s) → ZMod p := fun k => f (fun j => if k = j then 1 else 0) with hc
    have hexp : ∀ v : Fin r ⊕ Fin s → ZMod p, f v = ∑ k, v k * c k := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp [hc]
    set a : Fin r → ZMod p := fun l => c (Sum.inl l) with ha
    set e : Fin s → ZMod p := fun j => c (Sum.inr j) with he
    have hrel : ∀ t : G d, ∑ l, a l * ρ l (Function.update 0 d t) + ∑ j, e j * lineComp β d 0 j t = 0 := by
      intro t
      have := hfT t
      rw [hexp] at this
      simpa [T, soloHom, Fintype.sum_sum_type, mul_comm, ha, he] using this
    have hane : a ≠ 0 := by
      intro h0
      apply hfw
      rw [hexp, hw]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero]
      have : ∀ l, c (Sum.inl l) = 0 := fun l => congrFun h0 l
      simp [this]
    have h1 := hqr a hane e
    have hzero : ∀ x : ∀ i, G i, ∑ l, a l * ρ l x + ∑ j, e j * β.comp j x = 0 := by
      intro x
      have hρx : ∀ l, ρ l x = ρ l (Function.update 0 d (x d)) := fun l => (hρ l).1 _ _ (fun i hi => by
        have : i = d := by simpa using hi
        subst this; simp)
      have hβx : ∀ j, β.comp j x = lineComp β d 0 j (x d) := by
        intro j
        by_cases hj : d ∈ β.supp j
        · simp only [lineComp, hj, ite_true]
          exact (β.isFormOn j).1 _ _ (fun i hi => by
            have : i = d := by simpa using hβ j hi
            subst this; simp)
        · simp [lineComp, hj, hβc j (supp_eq_empty_of_notMem (hβ j) hj) x]
      simp only [hρx, hβx]
      exact hrel (x d)
    beta_reduce at h1
    simp only [hzero, ep_zero, Finset.expect_const Finset.univ_nonempty, norm_one] at h1
    linarith
  obtain ⟨t, ht⟩ := hmem
  refine ⟨Function.update 0 d t, fun l => ?_, fun j => ?_⟩
  · have := congrFun ht (Sum.inl l)
    simpa [T, soloHom, w] using this
  · by_cases hj : d ∈ β.supp j
    · have := congrFun ht (Sum.inr j)
      simpa [T, soloHom, w, lineComp, hj] using this
    · exact hβc j (supp_eq_empty_of_notMem (hβ j) hj) _

variable (p G) in
/-- Base case `m = 0` of the induction (no active coordinates): a constant map; quasirandomness forces `r = 0`. -/
lemma connAux_zero : ConnAux p G 0 1 := by
  intro A hA r s ρ β hρ hβ hβc η hη0 hηC hqr μ
  have hA0 : A = ∅ := Finset.card_eq_zero.1 hA
  subst hA0
  have hηlt : η < 1 := by
    simpa using eta_mul_lt (r := r) (s := s) (le_refl 1) hηC (Nat.zero_le 1)
  by_cases hr : r = 0
  · subst hr
    have hall : ∀ x : (∀ i, G i), x ∈ connLayer ρ β μ := by
      intro x
      refine ⟨fun l => l.elim0, fun j => ?_⟩
      exact hβc j (Finset.subset_empty.1 (hβ j)) x
    refine ⟨⟨0, hall 0⟩, fun x hx y hy hxy => ?_⟩
    have : x = y := funext fun i => hxy i (Finset.notMem_empty i)
    subst this
    exact (NearIn.refl hx 0).mono_len (Nat.zero_le _)
  · exfalso
    have hr' : 0 < r := Nat.pos_of_ne_zero hr
    set μ' : Fin r → ZMod p := Pi.single ⟨0, hr'⟩ 1 with hμ'def
    have hμ' : μ' ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hr'⟩
      simp [μ'] at this
    have h1 := hqr μ' hμ' (fun _ => 0)
    have hconst : ∀ x : ∀ i, G i, (∑ l, μ' l * ρ l x) = ρ ⟨0, hr'⟩ 0 := by
      intro x
      rw [Finset.sum_eq_single ⟨0, hr'⟩]
      · simp only [μ', Pi.single_eq_same, one_mul]
        exact (hρ _).1 x 0 (fun i hi => absurd hi (Finset.notMem_empty i))
      · intro b _ hb; simp [μ', Pi.single_eq_of_ne hb]
      · simp
    beta_reduce at h1
    simp only [zero_mul, Finset.sum_const_zero, add_zero, hconst] at h1
    rw [Finset.expect_const Finset.univ_nonempty, norm_ep] at h1
    linarith

variable (p G) in
/-- Base case `m = 1` of the induction (the printed base case `k = 1`, which is not written in the source): two points
of the layer differ only in the one active coordinate, and non-emptiness is a linear system
(`exists_point_of_card_one`). -/
lemma connAux_one : ConnAux p G 1 1 := by
  intro A hA r s ρ β hρ hβ hβc η hη0 hηC hqr μ
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.1 hA
  have hηlt : η < 1 := by
    simpa using eta_mul_lt (r := r) (s := s) (le_refl 1) hηC (Nat.zero_le 1)
  refine ⟨exists_point_of_card_one hρ hβ hβc hηlt hqr μ, fun x hx y hy hxy => ?_⟩
  have h : ∀ j, j ≠ d → x j = y j := fun j hj => hxy j (by simpa using hj)
  exact (NearIn.of_adj hx hy d h).mono_len (by norm_num)

lemma rpow_quarter_le {η : ℝ} (hη0 : 0 < η) {C C' n : ℕ} (hC : 4 * C' ≤ C)
    (hη : η ≤ ((p : ℝ) ^ (C * n))⁻¹) : η ^ (1 / 4 : ℝ) ≤ ((p : ℝ) ^ (C' * n))⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set a := η ^ (1 / 4 : ℝ) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hη0.le _
  have ha4 : a ^ 4 = η := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
  set b := ((p : ℝ) ^ (C' * n))⁻¹ with hb
  have hb0 : 0 ≤ b := by positivity
  have hb4 : b ^ 4 = ((p : ℝ) ^ (4 * C' * n))⁻¹ := by
    rw [hb, inv_pow, ← pow_mul]; congr 2; ring
  have hle : ((p : ℝ) ^ (C * n))⁻¹ ≤ ((p : ℝ) ^ (4 * C' * n))⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ hC)
  rw [← pow_le_pow_iff_left₀ ha0 hb0 (by norm_num : (4 : ℕ) ≠ 0), ha4, hb4]
  exact hη.trans hle

open Classical in
/-- **`connectedlayerslemma`, common slice point** ([Mil26] L596-L621): for all but at most
`p^{2r+2s} η |G|^2` pairs `(x, y)` of points of `V' = V^{([k]∖{d})}` (the points satisfying the components of `β` that do
not involve `d`), there are at least `p^{-2r-2s}|G_d|` values `z ∈ G_d` with `(x[d := z]), (y[d := z]) ∈ {ρ = μ} ∩ V`.
(The printed bound is `√η p^{2r+2s}`; `bad_pair_count` gives `η`, and `η ≤ √η` for `η ≤ 1`. `d` is the coordinate `k` of the
source; the quasirandomness assumption needs a second coordinate `cc ∈ I`.) -/
theorem common_slice_point {A : Finset ι} {d cc : ι} (hd : d ∈ A) (hcc : cc ∈ A) (hne : cc ≠ d)
    {ρ : Fin r → (∀ i, G i) → ZMod p} (hρ : ∀ l, IsFormOn p A (ρ l)) (β : MixedLinearMap p G s) {η : ℝ}
    (hη : 0 ≤ η) (hqr : IsQuasirandomMapWrt p η ρ β) (μ : Fin r → ZMod p) :
    ((Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) =>
        (∀ j, d ∉ β.supp j → β.comp j q.1 = 0) ∧ (∀ j, d ∉ β.supp j → β.comp j q.2 = 0) ∧
        ¬ ∃ Z : Finset (G d), ((p : ℝ) ^ (2 * r + 2 * s))⁻¹ * (Fintype.card (G d) : ℝ) ≤ Z.card ∧
          ∀ z ∈ Z, Function.update q.1 d z ∈ connLayer ρ β μ ∧
            Function.update q.2 d z ∈ connLayer ρ β μ).card : ℝ) ≤
      (p : ℝ) ^ (2 * r + 2 * s) * η * (Fintype.card (∀ i, G i) : ℝ) ^ 2 := by
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (bad_pair_count hd hcc hne hρ β hη hqr)
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨h1, h2, h3⟩ := hq
  by_contra hno
  apply h3
  obtain ⟨Z, hZc, hZ⟩ := independence_criterion hd hρ β q.1 q.2 hno μ
  refine ⟨Z, hZc, fun z hz => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hZ z hz
  refine ⟨⟨a1, fun j => ?_⟩, ⟨a2, fun j => ?_⟩⟩
  · by_cases hj : d ∈ β.supp j
    · exact a3 j hj
    · rw [(β.isFormOn j).1 _ _ (fun i hi => Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _)]
      exact h1 j hj
  · by_cases hj : d ∈ β.supp j
    · exact a4 j hj
    · rw [(β.isFormOn j).1 _ _ (fun i hi => Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _)]
      exact h2 j hj

open Classical in
/-- Most pairs of points of the layer (in fact, of the balls of two given layer points) are joined by a common slice
point: the passage from "most pairs" to given points `x, y`, by the ball bound (`ball_exists`). -/
lemma typical_pair {A : Finset ι} {d cc : ι} (hd : d ∈ A) (hcc : cc ∈ A) (hne : cc ≠ d)
    {ρ : Fin r → (∀ i, G i) → ZMod p} (hρ : ∀ l, IsFormOn p A (ρ l)) {β : MixedLinearMap p G s}
    (hβ : ∀ j, β.supp j ⊆ A) {η : ℝ} (hη0 : 0 ≤ η) (hqr : IsQuasirandomMapWrt p η ρ β)
    {μ : Fin r → ZMod p} {x y : ∀ i, G i} (hx : x ∈ connLayer ρ β μ) (hy : y ∈ connLayer ρ β μ)
    (hxy : ∀ i ∉ A, x i = y i) (hsmall : η * (p : ℝ) ^ ((2 * A.card + 2) * (r + s)) < 1) :
    ∃ x' y' : ∀ i, G i, x' ∈ connLayer ρ β μ ∧ y' ∈ connLayer ρ β μ ∧
      NearIn (connLayer ρ β μ) A.card x x' ∧ NearIn (connLayer ρ β μ) A.card y y' ∧
      NoRel ρ β d x' y' ∧ ∀ i ∉ A, x' i = y' i := by
  obtain ⟨Yx, hYx, hYx'⟩ := ball_exists hρ hβ hx
  obtain ⟨Yy, hYy, hYy'⟩ := ball_exists hρ hβ hy
  set Bad := Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) => ¬ NoRel ρ β d q.1 q.2 with hBad
  have hB := bad_pair_count hd hcc hne hρ β hη0 hqr
  have hN : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hlt := bad_lt_prod (a := 2 * r + 2 * s) (b := A.card * (r + s)) (c := A.card * (r + s)) hN hYx hYy
    (by
      have : 2 * r + 2 * s + A.card * (r + s) + A.card * (r + s) = (2 * A.card + 2) * (r + s) := by ring
      rw [this]; exact hsmall)
  obtain ⟨z, hz, w, hw, hnot⟩ := exists_pair_not_mem Yx Yy Bad (by
    have := lt_of_le_of_lt hB hlt
    exact_mod_cast this)
  have hno : NoRel ρ β d z w := by simpa [hBad] using hnot
  refine ⟨A.piecewise z x, A.piecewise w y, (hYx' z hz).2.right_mem, (hYy' w hw).2.right_mem,
    (hYx' z hz).2, (hYy' w hw).2, ?_, fun i hi => ?_⟩
  · exact noRel_congr hd hρ hβ (fun i hi => by simp [Finset.piecewise_eq_of_mem _ _ _ hi])
      (fun i hi => by simp [Finset.piecewise_eq_of_mem _ _ _ hi]) hno
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact hxy i hi

lemma pw_update_self (d : ι) (u x : ∀ i, G i) :
    ({d} : Finset ι).piecewise u (Function.update x d (u d)) = Function.update x d (u d) := by
  rw [piecewise_singleton_eq, Function.update_idem]

open Classical in
/-- **`connectedlayerslemma`, slice induction hypothesis and path joining** ([Mil26] L623-L636): for a pair
`x', y'` of points of the layer with `NoRel` (so that a common slice point exists), choose a common slice point `z` such
that the slice at `z` is `η^{1/4}`-quasirandom; the induction hypothesis (diameter `(m+2)²` for the slice, with `m` active
coordinates) then joins `x'` to `y'` by a path of length at most `(m+2)² + 2` inside the layer. -/
theorem slice_path {m C' : ℕ} (hIH : ConnAux p G m C') {A : Finset ι} (hA : A.card = m + 1) {d cc : ι}
    (hd : d ∈ A) (hcc : cc ∈ A) (hne : cc ≠ d) {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p A (ρ l)) {β : MixedLinearMap p G s} (hβ : ∀ j, β.supp j ⊆ A)
    (hβc : ∀ j, β.supp j = ∅ → ∀ x, β.comp j x = 0) {η : ℝ} (hη0 : 0 < η)
    (hη4 : η ^ (1 / 4 : ℝ) ≤ ((p : ℝ) ^ (C' * (r + s + 1)))⁻¹)
    (hsmall : η * (p : ℝ) ^ (6 * (r + s)) < 1) (hqr : IsQuasirandomMapWrt p η ρ β)
    {μ : Fin r → ZMod p} {x' y' : ∀ i, G i} (hx' : x' ∈ connLayer ρ β μ) (hy' : y' ∈ connLayer ρ β μ)
    (hno : NoRel ρ β d x' y') (hxy : ∀ i ∉ A, x' i = y' i) :
    NearIn (connLayer ρ β μ) ((m + 2) ^ 2 + 2) x' y' := by
  obtain ⟨Z, hZc, hZ⟩ := independence_criterion hd hρ β x' y' hno μ
  set Bad := Finset.univ.filter fun u : (∀ i, G i) =>
    ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (({d} : Finset ι).piecewise u w))
      (β.slice {d} u) with hBad
  have hBc := bad_slice_count hcc hne hρ β hqr
  set Cyl := Finset.univ.filter fun u : (∀ i, G i) => u d ∈ Z with hCyl
  have hN : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hGd : (0 : ℝ) < Fintype.card (G d) := by exact_mod_cast Fintype.card_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hCylc : ((p : ℝ) ^ (2 * r + 2 * s))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) ≤ Cyl.card := by
    have h := card_filter_apply_mem d Z
    refine le_of_mul_le_mul_right ?_ hGd
    rw [h]
    calc ((p : ℝ) ^ (2 * r + 2 * s))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) * (Fintype.card (G d) : ℝ)
        = (((p : ℝ) ^ (2 * r + 2 * s))⁻¹ * (Fintype.card (G d) : ℝ)) * (Fintype.card (∀ i, G i) : ℝ) := by ring
      _ ≤ (Z.card : ℝ) * (Fintype.card (∀ i, G i) : ℝ) := mul_le_mul_of_nonneg_right hZc hN.le
  have hs : Real.sqrt η * (p : ℝ) ^ (3 * (r + s)) < 1 := by
    have h2 : (Real.sqrt η * (p : ℝ) ^ (3 * (r + s))) ^ 2 = η * (p : ℝ) ^ (6 * (r + s)) := by
      rw [mul_pow, Real.sq_sqrt hη0.le, ← pow_mul]; congr 2; ring
    have h0 : 0 ≤ Real.sqrt η * (p : ℝ) ^ (3 * (r + s)) := by positivity
    by_contra h
    push Not at h
    nlinarith
  have hgood : (p : ℝ) ^ (r + s) * Real.sqrt η < ((p : ℝ) ^ (2 * r + 2 * s))⁻¹ := by
    rw [← one_div, lt_div_iff₀ (by positivity)]
    have e : (p : ℝ) ^ (r + s) * (p : ℝ) ^ (2 * r + 2 * s) = (p : ℝ) ^ (3 * (r + s)) := by
      rw [← pow_add]; congr 1; ring
    calc (p : ℝ) ^ (r + s) * Real.sqrt η * (p : ℝ) ^ (2 * r + 2 * s)
        = Real.sqrt η * ((p : ℝ) ^ (r + s) * (p : ℝ) ^ (2 * r + 2 * s)) := by ring
      _ = Real.sqrt η * (p : ℝ) ^ (3 * (r + s)) := by rw [e]
      _ < 1 := hs
  obtain ⟨u, huCyl, huBad⟩ : ∃ u ∈ Cyl, u ∉ Bad := by
    by_contra hcon
    push Not at hcon
    have hsub : Cyl ⊆ Bad := hcon
    have h1 : (Cyl.card : ℝ) ≤ Bad.card := Nat.cast_le.2 (Finset.card_le_card hsub)
    have h2 : (p : ℝ) ^ (r + s) * Real.sqrt η * (Fintype.card (∀ i, G i) : ℝ) <
        ((p : ℝ) ^ (2 * r + 2 * s))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) :=
      mul_lt_mul_of_pos_right hgood hN
    linarith
  have hz : u d ∈ Z := (Finset.mem_filter.1 huCyl).2
  have hqr' : IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (({d} : Finset ι).piecewise u w))
      (β.slice {d} u) := by
    by_contra h
    exact huBad (by rw [hBad, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
  obtain ⟨a1, a2, a3, a4⟩ := hZ (u d) hz
  have hform' : ∀ l, IsFormOn p (A.erase d) (fun w => ρ l (({d} : Finset ι).piecewise u w)) :=
    fun l => isFormOn_slice_piecewise (hρ l) d u
  have hsupp' : ∀ j, (β.slice {d} u).supp j ⊆ A.erase d := by
    intro j i hi
    have h := Finset.mem_sdiff.1 hi
    exact Finset.mem_erase.2 ⟨by simpa using h.2, hβ j h.1⟩
  have hconst' : ∀ j, (β.slice {d} u).supp j = ∅ → ∀ w, (β.slice {d} u).comp j w = 0 := by
    intro j hj w
    have hsub : β.supp j ⊆ {d} := Finset.sdiff_eq_empty_iff_subset.1 hj
    show β.comp j (({d} : Finset ι).piecewise u w) = 0
    by_cases hjd : d ∈ β.supp j
    · have h1 : β.comp j (({d} : Finset ι).piecewise u w) = β.comp j (Function.update x' d (u d)) :=
        (β.isFormOn j).1 _ _ (fun i hi => by
          have : i = d := by simpa using hsub hi
          subst this; simp)
      rw [h1]; exact a3 j hjd
    · exact hβc j (supp_eq_empty_of_notMem hsub hjd) _
  have hcard : (A.erase d).card = m := by rw [Finset.card_erase_of_mem hd, hA]; rfl
  obtain ⟨-, hdiam⟩ := hIH (A.erase d) hcard r s _ (β.slice {d} u) hform' hsupp' hconst' (η ^ (1 / 4 : ℝ))
    (Real.rpow_pos_of_pos hη0 _) hη4 hqr' μ
  have hx₁L : Function.update x' d (u d) ∈ connLayer ρ β μ := by
    refine ⟨a1, fun j => ?_⟩
    by_cases hj : d ∈ β.supp j
    · exact a3 j hj
    · rw [(β.isFormOn j).1 _ _ (fun i hi => Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _)]
      exact hx'.2 j
  have hy₁L : Function.update y' d (u d) ∈ connLayer ρ β μ := by
    refine ⟨a2, fun j => ?_⟩
    by_cases hj : d ∈ β.supp j
    · exact a4 j hj
    · rw [(β.isFormOn j).1 _ _ (fun i hi => Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _)]
      exact hy'.2 j
  have hx₁L' : Function.update x' d (u d) ∈
      connLayer (fun l w => ρ l (({d} : Finset ι).piecewise u w)) (β.slice {d} u) μ := by
    refine ⟨fun l => ?_, fun j => ?_⟩
    · show ρ l (({d} : Finset ι).piecewise u (Function.update x' d (u d))) = μ l
      rw [pw_update_self]; exact hx₁L.1 l
    · show β.comp j (({d} : Finset ι).piecewise u (Function.update x' d (u d))) = 0
      rw [pw_update_self]; exact hx₁L.2 j
  have hy₁L' : Function.update y' d (u d) ∈
      connLayer (fun l w => ρ l (({d} : Finset ι).piecewise u w)) (β.slice {d} u) μ := by
    refine ⟨fun l => ?_, fun j => ?_⟩
    · show ρ l (({d} : Finset ι).piecewise u (Function.update y' d (u d))) = μ l
      rw [pw_update_self]; exact hy₁L.1 l
    · show β.comp j (({d} : Finset ι).piecewise u (Function.update y' d (u d))) = 0
      rw [pw_update_self]; exact hy₁L.2 j
  have hagree : ∀ i ∉ A.erase d, Function.update x' d (u d) i = Function.update y' d (u d) i := by
    intro i hi
    by_cases hid : i = d
    · subst hid; simp
    · have hiA : i ∉ A := fun h => hi (Finset.mem_erase.2 ⟨hid, h⟩)
      rw [Function.update_of_ne hid, Function.update_of_ne hid]
      exact hxy i hiA
  have hpath := hdiam _ hx₁L' _ hy₁L' hagree
  have hlift := nearIn_map (S := connLayer (fun l w => ρ l (({d} : Finset ι).piecewise u w)) (β.slice {d} u) μ)
    (T := connLayer ρ β μ) (fun w => Function.update w d (u d))
    (fun w hw => by
      refine ⟨fun l => ?_, fun j => ?_⟩
      · have := hw.1 l
        simp only [piecewise_singleton_eq] at this
        exact this
      · have := hw.2 j
        have e : (β.slice {d} u).comp j w = β.comp j (Function.update w d (u d)) := by
          show β.comp j (({d} : Finset ι).piecewise u w) = _
          rw [piecewise_singleton_eq]
        rw [← e]; exact this)
    (fun w w' i h j hj => by
      by_cases hjd : j = d
      · subst hjd; simp
      · simp only [Function.update_of_ne hjd]; exact h j hj) hpath
  simp only [Function.update_idem] at hlift
  have e1 : NearIn (connLayer ρ β μ) 1 x' (Function.update x' d (u d)) :=
    NearIn.of_adj hx' hx₁L d (fun j hj => (Function.update_of_ne hj _ _).symm)
  have e3 : NearIn (connLayer ρ β μ) 1 (Function.update y' d (u d)) y' :=
    NearIn.of_adj hy₁L hy' d (fun j hj => Function.update_of_ne hj _ _)
  have := (e1.trans hlift).trans e3
  exact this.mono_len (by omega)

open Classical in
/-- The induction step of `connectedlayerslemma`: from `m ≥ 1` to `m + 1` active coordinates; the constant is
`C = 4C' + 2m + 10` (`C ≥ 4C'` for the slices, `C ≥ 2m + 4` for the pair counts, `C ≥ 6` for the good slice points). -/
lemma connAux_succ {m C' : ℕ} (hm : 1 ≤ m) (hIH : ConnAux p G m C') :
    ConnAux p G (m + 1) (4 * C' + 2 * m + 10) := by
  intro A hA r s ρ β hρ hβ hβc η hη0 hηC hqr μ
  have hC1 : 1 ≤ 4 * C' + 2 * m + 10 := by omega
  obtain ⟨d, hd, cc, hcc, hdc⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
  have hne : cc ≠ d := fun h => hdc h.symm
  have hN : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have h6 : η * (p : ℝ) ^ (6 * (r + s)) < 1 :=
    eta_mul_lt' hη0.le hC1 hηC (c := 6) (by omega) le_rfl
  have hbig : η * (p : ℝ) ^ ((2 * A.card + 2) * (r + s)) < 1 :=
    eta_mul_lt' hη0.le hC1 hηC (c := 2 * m + 4) (by omega) (by rw [hA]; exact le_of_eq (by ring))
  have hη4 : η ^ (1 / 4 : ℝ) ≤ ((p : ℝ) ^ (C' * (r + s + 1)))⁻¹ :=
    rpow_quarter_le hη0 (by omega) hηC
  refine ⟨?_, fun x hx y hy hxy => ?_⟩
  · -- non-emptiness
    obtain ⟨Yw, hYw, hYw'⟩ := exists_W_ball hβ hβc d
    have hB := bad_pair_count hd hcc hne hρ β hη0.le hqr
    have hlt := bad_lt_prod (a := 2 * r + 2 * s) (b := A.card * s) (c := A.card * s) hN hYw hYw
      (by
        refine lt_of_le_of_lt ?_ (eta_mul_lt' hη0.le hC1 hηC (c := 2 * m + 4) (by omega)
          (e := 2 * r + 2 * s + A.card * s + A.card * s) ?_)
        · exact le_rfl
        · rw [hA]; nlinarith [Nat.zero_le (m * r), Nat.zero_le (m * s)])
    obtain ⟨z, hz, w, hw, hnot⟩ := exists_pair_not_mem Yw Yw
      (Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) => ¬ NoRel ρ β d q.1 q.2) (by
        have := lt_of_le_of_lt hB hlt
        exact_mod_cast this)
    have hno : NoRel ρ β d z w := by simpa using hnot
    obtain ⟨Z, hZc, hZ⟩ := independence_criterion hd hρ β z w hno μ
    have hGd : (0 : ℝ) < Fintype.card (G d) := by exact_mod_cast Fintype.card_pos
    have hZpos : 0 < Z.card := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : (0 : ℝ) < Z.card := lt_of_lt_of_le (mul_pos (inv_pos.2 (pow_pos hp0 _)) hGd) hZc
      exact_mod_cast this
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hZpos
    obtain ⟨a1, -, a3, -⟩ := hZ t ht
    refine ⟨Function.update z d t, a1, fun j => ?_⟩
    by_cases hj : d ∈ β.supp j
    · exact a3 j hj
    · rw [(β.isFormOn j).1 _ _ (fun i hi => Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _)]
      exact hYw' z hz j hj
  · obtain ⟨x', y', hx', hy', hxx', hyy', hno, hagree⟩ :=
      typical_pair hd hcc hne hρ hβ hη0.le hqr hx hy hxy hbig
    have hpath := slice_path hIH hA hd hcc hne hρ hβ hβc hη0 hη4 h6 hqr hx' hy' hno hagree
    have := (hxx'.trans hpath).trans hyy'.symm
    refine this.mono_len ?_
    rw [hA]
    have : (m + 1 + 2) ^ 2 = (m + 2) ^ 2 + 2 * m + 5 := by ring
    omega

/-- The explicit constant of `connectedlayerslemma` for `m` active coordinates (`1, 1`, then `4 C + 2 m + 10`): it
depends on `m` only, not on `p`, the spaces or the maps. -/
def connC : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 => 4 * connC (m + 1) + 2 * (m + 1) + 10

lemma connAux_connC (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (m : ℕ) :
    ConnAux p G m (connC m) := by
  induction m with
  | zero => exact connAux_zero p G
  | succ m ih =>
    rcases m with _ | m
    · exact connAux_one p G
    · exact connAux_succ (m := m + 1) (by omega) ih

/-- The connected-layers lemma ([Mil26] L589-L637) with the explicit constant `C = connC k` (packaged with `C` chosen
first in `connectedlayerslemma`): let `ρ : G_{[k]} → F_p^r` be a multilinear map (each component a
form on all coordinates; `k = |ι|`) which is `η`-quasirandom with respect to a mixed-linear map `β : G_{[k]} → F_p^s`
(homogeneous: each component is a form on a nonempty set of coordinates). If `η ≤ p^{-C(r+s+1)}` then for every `μ ∈ F_p^r` the set `{ρ = μ} ∩ {β = 0}` is non-empty and of
diameter at most `(k+2)²` in the graph `𝒢` of points differing in one coordinate (`IsConnDiamLE`).

Reading: `β` is homogeneous (the printed "mixed-linear map" has components that are multilinear on a subset of the
coordinates; a constant component `≠ 0` would make `{β = 0}` empty even for `r = 0`). No positivity of `η` is assumed
(for `r ≥ 1` it follows from quasirandomness; for `r = 0` the hypothesis is vacuous). -/
theorem connected_layers_connC (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] :
    ∀ (r s : ℕ) (ρ : Fin r → (∀ i, G i) → ZMod p), (∀ l, IsFormOn p Finset.univ (ρ l)) →
      ∀ (β : MixedLinearMap p G s), β.IsHomogeneous →
        ∀ η : ℝ, η ≤ ((p : ℝ) ^ (connC (Fintype.card ι) * (r + s + 1)))⁻¹ →
        IsQuasirandomMapWrt p η ρ β → ∀ μ : Fin r → ZMod p,
          (connLayer ρ β μ).Nonempty ∧ IsConnDiamLE (connLayer ρ β μ) ((Fintype.card ι + 2) ^ 2) := by
  intro r s ρ hρ β hβh η hη hqr μ
  have hC := connAux_connC p G (Fintype.card ι)
  set C := connC (Fintype.card ι) with hCdef
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hβc : ∀ j, β.supp j = ∅ → ∀ x, β.comp j x = 0 := fun j hj => by
    exfalso
    obtain ⟨i, hi⟩ := hβh j
    rw [hj] at hi
    exact Finset.notMem_empty i hi
  -- a positive `η` with the quasirandomness
  obtain ⟨η', hη'0, hη'C, hqr'⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ ((p : ℝ) ^ (C * (r + s + 1)))⁻¹ ∧
      IsQuasirandomMapWrt p η' ρ β := by
    by_cases hr : r = 0
    · subst hr
      have hp0 : (0 : ℝ) < p := by linarith
      refine ⟨((p : ℝ) ^ (C * (0 + s + 1)))⁻¹, by positivity, le_rfl, fun μ' hμ' => ?_⟩
      exact absurd (Subsingleton.elim μ' 0) hμ'
    · have hr' : 0 < r := Nat.pos_of_ne_zero hr
      have hμ' : (Pi.single ⟨0, hr'⟩ 1 : Fin r → ZMod p) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hr'⟩
        simp at this
      exact ⟨η, lt_of_le_of_lt (norm_nonneg _) (hqr _ hμ' 0), hη, hqr⟩
  obtain ⟨hne, hdiam⟩ := hC Finset.univ rfl r s ρ β hρ (fun j => Finset.subset_univ _) hβc η' hη'0 hη'C hqr' μ
  exact ⟨hne, fun x hx y hy => hdiam x hx y hy (fun i hi => absurd (Finset.mem_univ i) hi)⟩

/-- **`Mil26.connectedlayerslemma`** with the constant chosen before `p` and the spaces: for an index type `ι` with
`k = |ι|` there is `C` (namely `connC k`, depending on `k` only) such that for every prime `p`, all finite `F_p`-spaces
`G_i`, every multilinear `ρ : G_{[k]} → F_p^r` that is `η`-quasirandom with respect to a homogeneous mixed-linear
`β : G_{[k]} → F_p^s` with `η ≤ p^{-C(r+s+1)}`, and every `μ`, the set `{ρ = μ} ∩ {β = 0}` is non-empty and of diameter at
most `(k+2)²`. -/
theorem connectedlayerslemma (ι : Type*) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (r s : ℕ) (ρ : Fin r → (∀ i, G i) → ZMod p), (∀ l, IsFormOn p Finset.univ (ρ l)) →
      ∀ (β : MixedLinearMap p G s), β.IsHomogeneous → ∀ η : ℝ, η ≤ ((p : ℝ) ^ (C * (r + s + 1)))⁻¹ →
        IsQuasirandomMapWrt p η ρ β → ∀ μ : Fin r → ZMod p,
          (connLayer ρ β μ).Nonempty ∧ IsConnDiamLE (connLayer ρ β μ) ((Fintype.card ι + 2) ^ 2) :=
  ⟨connC (Fintype.card ι), fun p _ G _ _ _ => connected_layers_connC p G⟩

end Induction

end RestrictedAPInverse.Mil26E
