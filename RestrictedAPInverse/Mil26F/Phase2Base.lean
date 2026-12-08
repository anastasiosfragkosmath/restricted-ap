module

public import RestrictedAPInverse.Mil26F.Phase2Defs
public import RestrictedAPInverse.Mil26E.PosCor
public import RestrictedAPInverse.Multilinear.Character
public import RestrictedAPInverse.Mil26E.ARankPRank

/-!
# [Mil26] Phase 2: the base of the induction on down-sets

Base case of `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1378-L1394): `changecategorystep_base`.

* `tildeSum dot φ m x` is `∑_{i<m} (-1)^i φ̃_{x_i}` on the product over `Option ι` (`ExtSp`), `φ̃_x(y, h) = dot(φ_x(y), h)`;
* `bias_tildeSum`: `bias(∑ ± φ̃_{x_i}) = |Z(∑ ± φ_{x_i})|/|G_{[k]}|` (the identification of L1380 that the source leaves implicit);
* `bias_chain`: the bias of the sum over an additive `2d`-tuple is at least `c^{d-1}` ("by Lemma `poscorvars`", L1392),
  by `d - 1` additive quadruples and `Mil26E.bias_mul_le`;
* `pair_forms`: transports a decomposition over `Option ι` with the factors `β` avoiding the coordinate `none` (that is
  `k+1`) to the shape `PShape`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Pair

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {G₀ : Type} [AddCommGroup G₀]

/-- The sum `∑_{i<m} (-1)^i φ̃_{x_i}` on the product over `Option ι`, with `φ̃_x(z) = φ_x(z_{[k]}) · z_{k+1}`. -/
def tildeSum (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) (m : ℕ) (x : ℕ → G₀)
    (z : ∀ o, ExtSp G H o) : ZMod p :=
  ∑ i ∈ Finset.range m, ((-1 : ℤ) ^ i) • dot (φ (x i) (restrExt z)) (z none)

lemma zsmul_eq_negOnePow (n : ℕ) (w : ZMod p) : ((-1 : ℤ) ^ n) • w = (-1 : ZMod p) ^ n * w := by
  rw [zsmul_eq_mul]; push_cast; rfl

lemma tildeSum_extPt (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) (m : ℕ) (x : ℕ → G₀)
    (y : ∀ i, G i) (h : H) :
    tildeSum dot φ m x (extPt y h) = dot (∑ i ∈ Finset.range m, ((-1 : ℤ) ^ i) • φ (x i) y) h := by
  unfold tildeSum
  simp only [extPt_none, restrExt_extPt, map_sum, AddMonoidHom.finsetSum_apply, map_zsmul,
    AddMonoidHom.smul_apply]

open Classical in
/-- Orthogonality in `h`: `𝔼_h e_p(dot v h) = 1_{v = 0}` for a non-degenerate pairing. -/
lemma expect_ep_dot (dot : H →+ H →+ ZMod p) (hdot : ∀ v, (∀ h, dot v h = 0) → v = 0) (v : H) :
    𝔼 h : H, ep p (dot v h) = if v = 0 then 1 else 0 := by
  have := expect_ep_addMonoidHom (dot v)
  rw [this]
  have hiff : dot v = 0 ↔ v = 0 :=
    ⟨fun h => hdot v (fun h' => by rw [h]; rfl), fun h => by rw [h, map_zero]⟩
  simp only [hiff]

open Classical in
/-- The bias of `∑ (-1)^i φ̃_{x_i}` is the density of the zero set of `∑ (-1)^i φ_{x_i}` (the identification that the source
leaves implicit, [Mil26] L1380: `bias(Σ ± φ̃_{x_i}) = |Z(Σ ± φ_{x_i})| / |G_{[k]}|`). -/
theorem bias_tildeSum (dot : H →+ H →+ ZMod p) (hdot : ∀ v, (∀ h, dot v h = 0) → v = 0)
    (φ : G₀ → (∀ i, G i) → H) (m : ℕ) (x : ℕ → G₀) :
    (bias p (tildeSum dot φ m x) : ℂ) =
      (((Finset.univ.filter fun y : ∀ i, G i => ∑ i ∈ Finset.range m, ((-1 : ℤ) ^ i) • φ (x i) y = 0).card : ℝ) /
        Fintype.card (∀ i, G i) : ℝ) := by
  unfold bias
  rw [← Fintype.expect_equiv (extEquiv (G := G) (H := H))
    (fun q : H × ∀ i, G i => ep p (tildeSum dot φ m x (extPt q.2 q.1)))
    (fun z => ep p (tildeSum dot φ m x z)) (fun q => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp only [tildeSum_extPt]
  rw [Finset.expect_congr rfl (g := fun y : ∀ i, G i =>
    (if (∑ i ∈ Finset.range m, ((-1 : ℤ) ^ i) • φ (x i) y) = 0 then (1 : ℂ) else 0))
    (fun y _ => expect_ep_dot dot hdot _)]
  exact (Mil26E.card_div_eq (fun y : ∀ i, G i => ∑ i ∈ Finset.range m, ((-1 : ℤ) ^ i) • φ (x i) y = 0)).symm

lemma isFormOn_tilde (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) (x : G₀) :
    IsFormOn p Finset.univ (fun z : ∀ o, ExtSp G H o => dot (φ x (restrExt z)) (z none)) := by
  refine ⟨fun a b h => ?_, fun o _ z a b => ?_⟩
  · have : a = b := funext fun o => h o (Finset.mem_univ o)
    rw [this]
  · cases o with
    | none =>
      simp only [restrExt_update_none, Function.update_self]
      exact (dot (φ x (restrExt z))).map_add a b
    | some i =>
      have hn : ∀ c : G i, (Function.update z (some i) c) none = z none := fun c =>
        Function.update_of_ne (Option.some_ne_none i).symm _ _
      simp only [restrExt_update_some]
      show dot (φ x (Function.update (restrExt z) i (a + b))) ((Function.update z (some i) (a + b)) none) =
        dot (φ x (Function.update (restrExt z) i a)) ((Function.update z (some i) a) none) +
        dot (φ x (Function.update (restrExt z) i b)) ((Function.update z (some i) b) none)
      rw [hn, hn, hn, ← hφ x i (restrExt z) a b trivial trivial trivial, map_add, AddMonoidHom.add_apply]

lemma isFormOn_tildeSum (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) (m : ℕ) (x : ℕ → G₀) :
    IsFormOn p Finset.univ (tildeSum dot φ m x) := by
  have : tildeSum dot φ m x = fun z : ∀ o, ExtSp G H o => ∑ i ∈ Finset.range m,
      (-1 : ZMod p) ^ i * dot (φ (x i) (restrExt z)) (z none) := by
    funext z
    unfold tildeSum
    exact Finset.sum_congr rfl fun i _ => zsmul_eq_negOnePow i _
  rw [this]
  exact Rank.isFormOn_sum _ _ fun i _ => Rank.isFormOn_const_mul (isFormOn_tilde dot φ hφ (x i)) _

end Pair

section Chain

lemma alt_split {M : Type} [AddCommGroup M] (w : ℕ → M) (wa : M) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * (m + 1) + 2), ((-1 : ℤ) ^ i) • w i =
      (w 0 - w 1 + w 2 - wa) + (wa + ∑ j ∈ Finset.range (2 * m + 1), ((-1 : ℤ) ^ (j + 1)) • w (j + 3)) := by
  rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ']
  have h : ∀ i : ℕ, ((-1 : ℤ) ^ (i + 1 + 1 + 1)) = (-1 : ℤ) ^ (i + 1) := fun i => by
    rw [pow_succ, pow_succ, pow_succ]; ring
  simp only [h]
  simp
  abel

lemma alt_tail {M : Type} [AddCommGroup M] (w : ℕ → M) (wa : M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), ((-1 : ℤ) ^ j) • (if j = 0 then wa else w (j + 2)) =
      wa + ∑ j ∈ Finset.range (2 * m + 1), ((-1 : ℤ) ^ (j + 1)) • w (j + 3) := by
  rw [Finset.sum_range_succ']
  simp [add_comm]

end Chain

section Chain2

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {G₀ : Type} [AddCommGroup G₀]

lemma bias_zero_form {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {F : κ → Type} [∀ i, AddCommGroup (F i)]
    [∀ i, Fintype (F i)] : bias p (fun _ : (∀ i, F i) => (0 : ZMod p)) = 1 := by
  unfold bias
  simp [ep_zero]

/-- The chain of quadruples ([Mil26] L1392: "by Lemma `poscorvars`, `bias(Σ ± φ̃_{x_i}) ≥ c^{O(1)}`"): for an additive tuple of
length `2m + 2` the bias is at least `c^m`, by writing the sum as a telescoping sum of `m` additive quadruples (`x₀, x₁, x₂,
x₀ - x₁ + x₂`, then the same for the tuple with `x₀ - x₁ + x₂` as first element) and applying the subadditivity of the bias
(`Mil26E.bias_mul_le`, the form of `poscorvars` for forms). -/
theorem bias_chain (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) (c : ℝ) (hc : 0 < c)
    (hquad : ∀ u : ℕ → G₀, ∑ i ∈ Finset.range 4, ((-1 : ℤ) ^ i) • u i = 0 →
      c ≤ (bias p (tildeSum dot φ 4 u)).re) :
    ∀ m : ℕ, ∀ x : ℕ → G₀, ∑ i ∈ Finset.range (2 * m + 2), ((-1 : ℤ) ^ i) • x i = 0 →
      c ^ m ≤ (bias p (tildeSum dot φ (2 * m + 2) x)).re := by
  intro m
  induction m with
  | zero =>
    intro x hx
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hx
    have hx01 : x 0 = x 1 := by
      simp at hx
      exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using hx)
    have hfun : tildeSum dot φ (2 * 0 + 2) x = fun _ => (0 : ZMod p) := by
      funext z
      simp [tildeSum, Finset.sum_range_succ, hx01]
    have hne : Nonempty (Option ι) := ⟨none⟩
    rw [hfun, bias_zero_form]
    simp
  | succ m ih =>
    intro x hx
    set a : G₀ := x 0 - x 1 + x 2 with ha
    set u : ℕ → G₀ := fun i => if i = 0 then x 0 else if i = 1 then x 1 else if i = 2 then x 2 else a with hu
    set x' : ℕ → G₀ := fun j => if j = 0 then a else x (j + 2) with hx'
    have hu0 : ∑ i ∈ Finset.range 4, ((-1 : ℤ) ^ i) • u i = 0 := by
      simp [Finset.sum_range_succ, hu, ha]
      abel
    have hsplit := alt_split x a m
    have hx'0 : ∑ j ∈ Finset.range (2 * m + 2), ((-1 : ℤ) ^ j) • x' j = 0 := by
      have h1 := alt_tail x a m
      have h2 : ∑ j ∈ Finset.range (2 * (m + 1) + 2), ((-1 : ℤ) ^ j) • x j = 0 := hx
      rw [hsplit] at h2
      have h3 : x 0 - x 1 + x 2 - a = 0 := by simp [ha]
      rw [h3, zero_add] at h2
      rw [← h1] at h2
      exact h2
    have hid : tildeSum dot φ (2 * (m + 1) + 2) x =
        fun z => tildeSum dot φ 4 u z + tildeSum dot φ (2 * m + 2) x' z := by
      funext z
      set w : ℕ → ZMod p := fun i => dot (φ (x i) (restrExt z)) (z none) with hw
      set wa : ZMod p := dot (φ a (restrExt z)) (z none) with hwa
      have hu4 : tildeSum dot φ 4 u z = w 0 - w 1 + w 2 - wa := by
        simp only [tildeSum, Finset.sum_range_succ, Finset.sum_range_zero, zsmul_eq_negOnePow, hu, hw, hwa]
        norm_num
        ring
      have e1 : tildeSum dot φ (2 * (m + 1) + 2) x z =
          ∑ i ∈ Finset.range (2 * (m + 1) + 2), ((-1 : ℤ) ^ i) • w i := rfl
      have e2 : tildeSum dot φ (2 * m + 2) x' z =
          ∑ j ∈ Finset.range (2 * m + 2), ((-1 : ℤ) ^ j) • (if j = 0 then wa else w (j + 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = 0
        · simp [hx', hj, hwa]
        · simp [hx', hj, hw]
      show tildeSum dot φ (2 * (m + 1) + 2) x z = tildeSum dot φ 4 u z + tildeSum dot φ (2 * m + 2) x' z
      rw [e1, hu4, e2, alt_tail w wa m]
      exact alt_split w wa m
    have hS := isFormOn_tildeSum (p := p) dot φ hφ 4 u
    have hT := isFormOn_tildeSum (p := p) dot φ hφ (2 * m + 2) x'
    have : Nonempty (Option ι) := ⟨none⟩
    obtain ⟨b1, hb1, e1⟩ := Mil26E.bias_real (Finset.univ_nonempty) hS
    obtain ⟨b2, hb2, e2⟩ := Mil26E.bias_real (Finset.univ_nonempty) hT
    have hq := hquad u hu0
    have hi := ih x' hx'0
    rw [e1] at hq
    rw [e2] at hi
    simp only [Complex.ofReal_re] at hq hi
    have hmul := Mil26E.bias_mul_le _ Finset.univ rfl hS hT
    rw [e1, e2, ← Complex.ofReal_mul, Complex.ofReal_re] at hmul
    rw [hid, pow_succ']
    calc c * c ^ m ≤ b1 * b2 := mul_le_mul hq hi (by positivity) hb1
      _ ≤ _ := hmul

end Chain2

section Transport

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {G₀ : Type} [AddCommGroup G₀]

/-- One term `β(z_I) γ(z_{I^c})` of a decomposition over `Option ι` with `none ∉ I` is a term of the shape `PShape`:
`β` is a form on `I.eraseNone ⊆ [k]` (evaluated at `(y, 0)`), `γ` a form of `[k] ∖ I.eraseNone` and `h`. -/
lemma pair_forms {I : Finset (Option ι)} (hI : (none : Option ι) ∉ I)
    {β γ : (∀ o, ExtSp G H o) → ZMod p} (hβ : IsFormOn p I β) (hγ : IsFormOn p Iᶜ γ) :
    IsFormOn p (Finset.eraseNone I) (fun y : ∀ i, G i => β (extPt y (0 : H))) ∧
    IsFormOnD p (Finset.eraseNone I)ᶜ (fun (y : ∀ i, G i) (h : H) => γ (extPt y h)) ∧
    ∀ (y : ∀ i, G i) (h : H), β (extPt y h) = β (extPt y (0 : H)) := by
  refine ⟨⟨fun y y' hy => hβ.1 _ _ fun o ho => ?_, fun i hi y a b => ?_⟩,
    ⟨fun y y' hy h => hγ.1 _ _ fun o ho => ?_, fun i hi y a b h => ?_, fun y h h' => ?_⟩, fun y h => ?_⟩
  · cases o with
    | none => exact absurd ho hI
    | some i => exact hy i (Finset.mem_eraseNone.2 ho)
  · have hi' : some i ∈ I := Finset.mem_eraseNone.1 hi
    simp only [extPt_update_some]
    exact hβ.2 (some i) hi' _ a b
  · cases o with
    | none => rfl
    | some i =>
      refine hy i ?_
      rw [Finset.mem_compl] at ho ⊢
      exact fun h' => ho (Finset.mem_eraseNone.1 h')
  · have hi' : some i ∈ Iᶜ := by
      rw [Finset.mem_compl] at hi ⊢
      exact fun h' => hi (Finset.mem_eraseNone.2 h')
    simp only [extPt_update_some]
    exact hγ.2 (some i) hi' _ a b
  · have hn : (none : Option ι) ∈ Iᶜ := Finset.mem_compl.2 hI
    have h1 := hγ.2 none hn (extPt y 0) h h'
    rwa [← extPt_update_none y 0, ← extPt_update_none y 0, ← extPt_update_none y 0] at h1
  · refine hβ.1 _ _ fun o ho => ?_
    cases o with
    | none => exact absurd ho hI
    | some i => rfl

end Transport

section Main

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {G₀ : Type} [AddCommGroup G₀]

/-- Extension of a finite tuple to a sequence (by `0`). -/
def extQ {n : ℕ} (q : Fin n → G₀) : ℕ → G₀ := fun i => if h : i < n then q ⟨i, h⟩ else 0

lemma sum_extQ {n : ℕ} (q : Fin n → G₀) :
    ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i) • extQ q i = altSum q := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • extQ q i) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extQ, i.2]

lemma tildeSum_fin (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀)
    (y : ∀ i, G i) (h : H) :
    tildeSum dot φ n (extQ q) (extPt y h) = ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • dot (φ (q i) y) h := by
  unfold tildeSum
  simp only [extPt_none, restrExt_extPt]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • dot (φ (extQ q i) y) h) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extQ, i.2]

open Classical in
lemma bias_tildeSum_re (dot : H →+ H →+ ZMod p) (hdot : ∀ v, (∀ h, dot v h = 0) → v = 0)
    (φ : G₀ → (∀ i, G i) → H) (m : ℕ) (x : ℕ → G₀) :
    (bias p (tildeSum dot φ m x)).re =
      ((Finset.univ.filter fun y : ∀ i, G i => ∑ i ∈ Finset.range m, ((-1 : ℤ) ^ i) • φ (x i) y = 0).card : ℝ) /
        Fintype.card (∀ i, G i) := by
  have h := congrArg Complex.re (bias_tildeSum dot hdot φ m x)
  rwa [Complex.ofReal_re] at h

lemma bias_chain' (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) (c : ℝ) (hc : 0 < c)
    (hquad : ∀ u : ℕ → G₀, ∑ i ∈ Finset.range 4, ((-1 : ℤ) ^ i) • u i = 0 →
      c ≤ (bias p (tildeSum dot φ 4 u)).re) (m n : ℕ) (hn : n = 2 * m + 2) :
    ∀ x : ℕ → G₀, ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ i) • x i = 0 →
      c ^ m ≤ (bias p (tildeSum dot φ n x)).re := by
  subst hn
  exact bias_chain dot φ hφ c hc hquad m

open Classical in
/-- **The base case of `changecategorystep`** ([Mil26] L1378-L1394, base of the induction on down-sets): `𝒫 = 𝒫[k] ∖ {∅}`
(`Finset.univ.erase ∅`), `V_x = G_{[k]}` (`trivialVar`), and every additive `2d`-tuple (`𝒬` = all of them) satisfies the display
`controlledprankeqonvars` with `t_q ≤ r ≤ C (log (2/c))^A`, `C, A` depending on `k` and `d` only (chosen before `p`, the
spaces and `c`).

Reading: `φ̃_x(y, h) = dot(φ_x(y), h)` for a non-degenerate pairing `dot` of `H` (the source's dot product, L1378 and L444);
`k = |ι|`; `d ≥ 0` (for `d = 0` the sum is empty); the exponent of the source's `log^{O(1)}` is the real `A`. Deviation:
none in substance; the source's `c^{O(1)}` (poscorvars, L1392) is `c^{d-1}` (`bias_chain`), and `log(2/c^{d-1}) ≤ d log(2/c)`.
The relabelling of `arankprank`'s decomposition so that the factors `β` avoid the coordinate `k+1` is
`Mil26E.arankprank_specialize` with `s0 = none`. -/
theorem changecategorystep_base (k d : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
        ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
          (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (dot : H →+ H →+ ZMod p),
          (∀ v, (∀ h, dot v h = 0) → v = 0) → ∀ {G₀ : Type} [AddCommGroup G₀] (φ : G₀ → (∀ i, G i) → H),
          (∀ x, IsMultilinearOn Set.univ (φ x)) → ∀ c : ℝ, 0 < c →
          (∀ x : Fin 4 → G₀, IsAdditiveTuple x → IsCRespected φ c x) →
          ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧
            ∀ q : Fin (2 * d) → G₀, IsAdditiveTuple q →
              ControlledPRankEq p (fun x y h => dot (φ x y) h) (Finset.univ.erase ∅)
                (fun _ => trivialVar p G r) q := by
  obtain ⟨C₀, A, hC₀, hA, hS⟩ := Mil26E.arankprank_specialize k
  have hd1 : (0 : ℝ) < ((max d 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max d 1)
  refine ⟨C₀ * ((max d 1 : ℕ) : ℝ) ^ A, A, mul_pos hC₀ (Real.rpow_pos_of_pos hd1 A), hA, ?_⟩
  intro p _ ι _ _ hι G _ _ _ H _ _ _ dot hdot G₀ _ φ hφ c hc hquad
  -- `c ≤ 1`
  have hc1 : c ≤ 1 := by
    have h := hquad (fun _ => 0) (by simp [IsAdditiveTuple, altSum])
    unfold IsCRespected at h
    have h2 : ((Finset.univ.filter fun y : ∀ i, G i => altMap φ (fun _ : Fin 4 => (0 : G₀)) y = 0).card : ℝ) ≤
        Fintype.card (∀ i, G i) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
    have h3 : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hL0 : 0 ≤ Real.log (2 / c) :=
    Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hB0 : 0 ≤ C₀ * ((max d 1 : ℕ) : ℝ) ^ A * Real.log (2 / c) ^ A :=
    mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg hd1.le A)) (Real.rpow_nonneg hL0 A)
  set B : ℝ := C₀ * ((max d 1 : ℕ) : ℝ) ^ A * Real.log (2 / c) ^ A with hB
  refine ⟨⌊B⌋₊, Nat.floor_le hB0, ?_⟩
  intro q hq
  by_cases hd : d = 0
  · subst hd
    refine ⟨fun _ _ => 0, ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j,
      fun y h => by simp⟩, fun y h _ => ?_⟩
    exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hquadN : ∀ u : ℕ → G₀, ∑ i ∈ Finset.range 4, ((-1 : ℤ) ^ i) • u i = 0 →
        c ≤ (bias p (tildeSum dot φ 4 u)).re := by
      intro u hu
      have hadd : IsAdditiveTuple (fun i : Fin 4 => u i) := by
        unfold IsAdditiveTuple altSum
        rw [Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • u i) 4]
        exact hu
      have h := hquad _ hadd
      unfold IsCRespected at h
      rw [bias_tildeSum_re dot hdot φ 4 u]
      have h3 : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
      rw [le_div_iff₀ h3]
      convert h using 3
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold altMap
      rw [Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • φ (u i) y) 4]
    have hcm : 0 < c ^ m := pow_pos hc m
    have hchain := bias_chain' dot φ hφ c hc hquadN m (2 * d) (by omega) (extQ q)
      (by rw [sum_extQ]; exact hq)
    have hκ : Fintype.card (Option ι) = k + 1 := by rw [Fintype.card_option, hι]
    obtain ⟨r', hr', I, β, γ, hform, heq⟩ := hS p hκ none (ExtSp G H) (tildeSum dot φ (2 * d) (extQ q))
      (isFormOn_tildeSum dot φ hφ _ _) (c ^ m) hcm hchain
    -- the bound on `r'`
    have hlog : Real.log (2 / c ^ m) ≤ (d : ℝ) * Real.log (2 / c) := by
      have hcm1 : c ^ m ≤ 1 := pow_le_one₀ hc.le hc1
      rw [Real.log_div (by norm_num) hcm.ne', Real.log_pow, Real.log_div (by norm_num) hc.ne']
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
      have : (d : ℝ) = m + 1 := by rw [hm]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hl2.le]
    have hlogm0 : 0 ≤ Real.log (2 / c ^ m) :=
      Real.log_nonneg (by
        rw [le_div_iff₀ hcm]
        have : c ^ m ≤ 1 := pow_le_one₀ hc.le hc1
        linarith)
    have hrB : (r' : ℝ) ≤ B := by
      refine hr'.trans ?_
      have h1 : Real.log (2 / c ^ m) ^ A ≤ ((d : ℝ) * Real.log (2 / c)) ^ A :=
        Real.rpow_le_rpow hlogm0 hlog hA.le
      rw [Real.mul_rpow (Nat.cast_nonneg d) hL0] at h1
      have h2 : ((d : ℝ)) ^ A ≤ ((max d 1 : ℕ) : ℝ) ^ A :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast le_max_left d 1) hA.le
      calc C₀ * Real.log (2 / c ^ m) ^ A ≤ C₀ * ((d : ℝ) ^ A * Real.log (2 / c) ^ A) :=
            mul_le_mul_of_nonneg_left h1 hC₀.le
        _ ≤ C₀ * (((max d 1 : ℕ) : ℝ) ^ A * Real.log (2 / c) ^ A) := by
            apply mul_le_mul_of_nonneg_left _ hC₀.le
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL0 A)
        _ = B := by rw [hB]; ring
    have hr'le : r' ≤ ⌊B⌋₊ := Nat.le_floor hrB
    refine ⟨fun y h => ∑ j, β j (extPt y (0 : H)) * γ j (extPt y h), ⟨r', hr'le, fun j => Finset.eraseNone (I j),
      fun j y => β j (extPt y (0 : H)), fun j y h => γ j (extPt y h), fun j => ?_, fun y h => rfl⟩, ?_⟩
    · obtain ⟨hne, hn, hβ, hγ⟩ := hform j
      obtain ⟨h1, h2, -⟩ := pair_forms hn hβ hγ
      refine ⟨Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, h1, h2⟩
      obtain ⟨o, ho⟩ := hne
      cases o with
      | none => exact absurd ho hn
      | some i =>
        intro hempty
        have hempty' : Finset.eraseNone (I j) = ∅ := hempty
        have : i ∈ Finset.eraseNone (I j) := Finset.mem_eraseNone.2 ho
        rw [hempty'] at this
        exact absurd this (Finset.notMem_empty i)
    · intro y h _
      have e1 := tildeSum_fin dot φ q y h
      have e2 := heq (extPt y h)
      rw [← e1, e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨hne, hn, hβ, hγ⟩ := hform j
      obtain ⟨-, -, h3⟩ := pair_forms hn hβ hγ
      rw [h3 y h]

end Main

end RestrictedAPInverse.Mil26F
