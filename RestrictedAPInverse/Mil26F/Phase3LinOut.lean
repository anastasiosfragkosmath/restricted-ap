module

public import RestrictedAPInverse.Mil26F.Phase3LinVpp

/-!
# [Mil26] `inductivemlbogstep`, linearization of the varieties: the new lists

The second half of the linearization (arXiv:2609.33733v2/multihom2.tex L1622-L1638, repaired).

* `LinIn d lam D₀ m' RW`: the input data: the points `ω = (x_i, y_i)_{i < 2 D₀}` (from `psi_exists`), the forms `θ'_j, γ'_j` of
  `mlbogregularization` (forms on `G_I`), the indices `j(x, i)` and the varieties `V''_x` (from `exists_Vpp`).
* `LinIn.out`: the new `MLBogOut`. Its index type is `LinIdx D₀ m m' = Option (LinPt D₀) × (Fin m ⊕ Fin m')`, of cardinality
  `(4 D₀ + 1)(m + m')` (`card_LinIdx`), where `LinPt D₀ = Fin (2 D₀) × Bool` indexes the `4 D₀` points `x_i, y_i`. The entry
  `(none, inl j)` is `γ_j` in the common list and `θ_j` in the linear list, `(none, inr j)` is `γ'_j` and `θ'_j`, `(some t, inl j)`
  is the common form `θ_j(v_t, ·)`, `(some t, inr j)` the common form `θ'_j(v_t, ·)` (`v_t` the `t`-th point); the linear-list
  entries `(some _, _)` are `0` (padding, with empty coordinate set).
* The index sets `A'_a ⊆` (common list), `B'_a ⊆` (linear list) (`Aidx`, `Bidx`), of size at most `32 D₀ r`, and
  `V'_a = ∩_{t, ±} (V'_{v_t (+a)} ∩ V''_{v_t (+a)})` (a `piVar` over `LinPt D₀ × Bool`, `8 D₀ (r + RW)` components).
* `LinIn.zeroSet_out_subset_Uset`: `S'_a ⊆ U_a` (the containments of L1626-L1638):
  `{θ(a)=0} ∩ {θ(v)=0} ⊆ {θ(v+a)=0}` (additivity) and `V''_v ∩ {θ'_j(v)=0} ∩ {γ'_j=0} ⊆ {α^str_{v,i'}=0}` (`exists_Vpp`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

/-- The `4 D₀` points `x_i, y_i` of the averaging choice. -/
abbrev LinPt (D₀ : ℕ) := Fin (2 * D₀) × Bool

/-- The index type of the new lists, `(4 D₀ + 1)(m + m')` elements. -/
abbrev LinIdx (D₀ m m' : ℕ) := Option (LinPt D₀) × (Fin m ⊕ Fin m')

lemma card_LinPt (D₀ : ℕ) : Fintype.card (LinPt D₀) = 4 * D₀ := by
  show Fintype.card (Fin (2 * D₀) × Bool) = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

lemma card_LinIdx (D₀ m m' : ℕ) : Fintype.card (LinIdx D₀ m m') = (4 * D₀ + 1) * (m + m') := by
  show Fintype.card (Option (LinPt D₀) × (Fin m ⊕ Fin m')) = _
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_LinPt]

lemma card_LinPt_bool (D₀ : ℕ) : Fintype.card (LinPt D₀ × Bool) = 8 * D₀ := by
  rw [Fintype.card_prod, card_LinPt, Fintype.card_bool]
  ring

section Lin

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **The input of the linearization** ([Mil26] L1619-L1638): see the module docstring. -/
structure LinIn (d : MLBogData p k m r G₀ G) {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p))
    (D₀ m' RW : ℕ) where
  ω : Fin (2 * D₀) → G₀ × G₀
  s_le : ∀ x, s x ≤ r
  θ' : Fin m' → G₀ → (∀ i : d.I, G i.1) → ZMod p
  γ' : Fin m' → (∀ i : d.I, G i.1) → ZMod p
  θ'_form : ∀ j x, IsFormOn p (Finset.univ : Finset d.I) (θ' j x)
  θ'_add : ∀ j x x' u, θ' j (x + x') u = θ' j x u + θ' j x' u
  γ'_form : ∀ j, IsFormOn p (Finset.univ : Finset d.I) (γ' j)
  jf : ∀ x, Fin (s x) → Fin m'
  V'' : G₀ → MixedLinearMap p G RW
  V''_dep : ∀ x t, (V'' x).supp t ∈ d.𝒟.erase d.I
  V''_adm : ∀ x t, ((V'' x).supp t).Nonempty ∨ ∀ w, (V'' x).comp t w = 0
  V''_spec : ∀ x i, ∀ w ∈ (V'' x).zeroSet, comb (d.α x) (lam x i) w =
    θ' (jf x i) x (d.I.restrict w) + γ' (jf x i) (d.I.restrict w)

namespace LinIn

variable {d : MLBogData p k m r G₀ G} {s : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)} {D₀ m' RW : ℕ}
  (L : LinIn d lam D₀ m' RW)

/-- The `t`-th point: `x_i` for `t = (i, false)`, `y_i` for `t = (i, true)`. -/
def vtx (t : LinPt D₀) : G₀ := if t.2 then (L.ω t.1).2 else (L.ω t.1).1

/-- The point `v_t + a` (second component `true`) or `v_t` (`false`). -/
def ptOf (a : G₀) (u : LinPt D₀ × Bool) : G₀ := if u.2 then L.vtx u.1 + a else L.vtx u.1

/-- The coordinate sets of the linear list. -/
def Iθ (_L : LinIn d lam D₀ m' RW) (q : LinIdx D₀ m m') : Finset (Fin k) :=
  match q with
  | (none, .inl j) => d.Iθ j
  | (none, .inr _) => d.I
  | (some _, _) => ∅

/-- The coordinate sets of the common list. -/
def Jγ (_L : LinIn d lam D₀ m' RW) (q : LinIdx D₀ m m') : Finset (Fin k) :=
  match q with
  | (none, .inl j) => d.Jγ j
  | (none, .inr _) => d.I
  | (some _, .inl j) => d.Iθ j
  | (some _, .inr _) => d.I

/-- The linear list. -/
def θf (q : LinIdx D₀ m m') : G₀ → (∀ i, G i) → ZMod p :=
  match q with
  | (none, .inl j) => d.θ j
  | (none, .inr j) => fun x w => L.θ' j x (d.I.restrict w)
  | (some _, _) => fun _ _ => 0

/-- The common list. -/
def γf (q : LinIdx D₀ m m') : (∀ i, G i) → ZMod p :=
  match q with
  | (none, .inl j) => d.γ j
  | (none, .inr j) => fun w => L.γ' j (d.I.restrict w)
  | (some t, .inl j) => d.θ j (L.vtx t)
  | (some t, .inr j) => fun w => L.θ' j (L.vtx t) (d.I.restrict w)

lemma θf_form (q : LinIdx D₀ m m') (x : G₀) : IsFormOn p (L.Iθ q) (L.θf q x) := by
  rcases q with ⟨_ | t, j | j⟩
  · exact d.θ_form j x
  · exact isFormOn_extI _ (L.θ'_form j x)
  · exact Rank.isFormOn_zero (p := p) (G := G) ∅
  · exact Rank.isFormOn_zero (p := p) (G := G) ∅

lemma θf_add (q : LinIdx D₀ m m') (x x' : G₀) (w : ∀ i, G i) : L.θf q (x + x') w = L.θf q x w + L.θf q x' w := by
  rcases q with ⟨_ | t, j | j⟩
  · exact d.θ_add j x x' w
  · exact L.θ'_add j x x' _
  · simp [θf]
  · simp [θf]

lemma γf_form (q : LinIdx D₀ m m') : IsFormOn p (L.Jγ q) (L.γf q) := by
  rcases q with ⟨_ | t, j | j⟩
  · exact d.γ_form j
  · exact isFormOn_extI _ (L.γ'_form j)
  · exact d.θ_form j _
  · exact isFormOn_extI _ (L.θ'_form j _)

lemma adm_θf (hadm : d.Adm) (hI : d.I.Nonempty) (q : LinIdx D₀ m m') (x : G₀) :
    (L.Iθ q).Nonempty ∨ ∀ w, L.θf q x w = 0 := by
  rcases q with ⟨_ | t, j | j⟩
  · exact hadm.θ j x
  · exact Or.inl hI
  · exact Or.inr fun w => rfl
  · exact Or.inr fun w => rfl

lemma adm_γf (hadm : d.Adm) (hI : d.I.Nonempty) (q : LinIdx D₀ m m') : (L.Jγ q).Nonempty ∨ ∀ w, L.γf q w = 0 := by
  rcases q with ⟨_ | t, j | j⟩
  · exact hadm.γ j
  · exact Or.inl hI
  · exact hadm.θ j _
  · exact Or.inl hI

/-! ### The index sets -/

/-- The common indices needed at `a`: `γ_j` for `j ∈ A_{v+a} ∪ A_v`, `θ_j(v, ·)` for `j ∈ B_{v+a} ∪ B_v`, `γ'_j`, `θ'_j(v, ·)`
for `j = j(v+a, i')` or `j(v, i')`, over the points `v = v_t`. -/
def Aidx (a : G₀) : Finset (LinIdx D₀ m m') :=
  ((((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (d.A (L.vtx t + a) ∪ d.A (L.vtx t)).image fun j => (none, Sum.inl j)) ∪
    ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (d.B (L.vtx t + a) ∪ d.B (L.vtx t)).image fun j => (some t, Sum.inl j))) ∪
    ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      ((Finset.univ : Finset (Fin (s (L.vtx t + a)))).image fun i => (none, Sum.inr (L.jf _ i))) ∪
      ((Finset.univ : Finset (Fin (s (L.vtx t)))).image fun i => (none, Sum.inr (L.jf _ i))))) ∪
    ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      ((Finset.univ : Finset (Fin (s (L.vtx t + a)))).image fun i => (some t, Sum.inr (L.jf _ i))) ∪
      ((Finset.univ : Finset (Fin (s (L.vtx t)))).image fun i => (some t, Sum.inr (L.jf _ i))))

/-- The linear indices needed at `a`: `θ_j` for `j ∈ B_{v+a}`, `θ'_j` for `j = j(v+a, i')`. -/
def Bidx (a : G₀) : Finset (LinIdx D₀ m m') :=
  ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (d.B (L.vtx t + a)).image fun j => (none, Sum.inl j)) ∪
    ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (Finset.univ : Finset (Fin (s (L.vtx t + a)))).image fun i => (none, Sum.inr (L.jf _ i)))

lemma card_biUnion_pt_le {α : Type} [DecidableEq α] (f : LinPt D₀ → Finset α) (c : ℕ) (h : ∀ t, (f t).card ≤ c) :
    ((Finset.univ : Finset (LinPt D₀)).biUnion f).card ≤ 4 * D₀ * c := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ t, (f t).card ≤ ∑ _t : LinPt D₀, c := Finset.sum_le_sum fun t _ => h t
    _ = 4 * D₀ * c := by rw [Finset.sum_const, Finset.card_univ, card_LinPt, smul_eq_mul]

lemma card_Aidx (a : G₀) : (L.Aidx a).card ≤ 32 * D₀ * r := by
  have h1 : ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (d.A (L.vtx t + a) ∪ d.A (L.vtx t)).image fun j => ((none : Option (LinPt D₀)),
        (Sum.inl j : Fin m ⊕ Fin m'))).card ≤ 4 * D₀ * (2 * r) :=
    card_biUnion_pt_le _ _ fun t => Finset.card_image_le.trans
      ((Finset.card_union_le _ _).trans (by have := d.A_card (L.vtx t + a); have := d.A_card (L.vtx t); omega))
  have h2 : ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (d.B (L.vtx t + a) ∪ d.B (L.vtx t)).image fun j => ((some t : Option (LinPt D₀)),
        (Sum.inl j : Fin m ⊕ Fin m'))).card ≤ 4 * D₀ * (2 * r) :=
    card_biUnion_pt_le _ _ fun t => Finset.card_image_le.trans
      ((Finset.card_union_le _ _).trans (by have := d.B_card (L.vtx t + a); have := d.B_card (L.vtx t); omega))
  have h3 : ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      ((Finset.univ : Finset (Fin (s (L.vtx t + a)))).image fun i => ((none : Option (LinPt D₀)),
        (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m'))) ∪
      ((Finset.univ : Finset (Fin (s (L.vtx t)))).image fun i => ((none : Option (LinPt D₀)),
        (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m')))).card ≤ 4 * D₀ * (2 * r) :=
    card_biUnion_pt_le _ _ fun t => (Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by
        have := L.s_le (L.vtx t + a); have := L.s_le (L.vtx t); simp; omega))
  have h4 : ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      ((Finset.univ : Finset (Fin (s (L.vtx t + a)))).image fun i => ((some t : Option (LinPt D₀)),
        (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m'))) ∪
      ((Finset.univ : Finset (Fin (s (L.vtx t)))).image fun i => ((some t : Option (LinPt D₀)),
        (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m')))).card ≤ 4 * D₀ * (2 * r) :=
    card_biUnion_pt_le _ _ fun t => (Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by
        have := L.s_le (L.vtx t + a); have := L.s_le (L.vtx t); simp; omega))
  unfold Aidx
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ 32 * D₀ * r := by nlinarith

lemma card_Bidx (a : G₀) : (L.Bidx a).card ≤ 32 * D₀ * r := by
  have h1 : ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (d.B (L.vtx t + a)).image fun j => ((none : Option (LinPt D₀)),
        (Sum.inl j : Fin m ⊕ Fin m'))).card ≤ 4 * D₀ * r :=
    card_biUnion_pt_le _ _ fun t => Finset.card_image_le.trans (d.B_card _)
  have h2 : ((Finset.univ : Finset (LinPt D₀)).biUnion fun t =>
      (Finset.univ : Finset (Fin (s (L.vtx t + a)))).image fun i => ((none : Option (LinPt D₀)),
        (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m'))).card ≤ 4 * D₀ * r :=
    card_biUnion_pt_le _ _ fun t => Finset.card_image_le.trans (by simpa using L.s_le _)
  unfold Bidx
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 32 * D₀ * r := by nlinarith

/-! ### Membership in the index sets -/

lemma mem_Aidx_γ (a : G₀) (t : LinPt D₀) {j : Fin m} (hj : j ∈ d.A (L.vtx t + a) ∨ j ∈ d.A (L.vtx t)) :
    ((none : Option (LinPt D₀)), (Sum.inl j : Fin m ⊕ Fin m')) ∈ L.Aidx a :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image.2 ⟨j, Finset.mem_union.2 hj, rfl⟩⟩)))

lemma mem_Aidx_θ (a : G₀) (t : LinPt D₀) {j : Fin m} (hj : j ∈ d.B (L.vtx t + a) ∨ j ∈ d.B (L.vtx t)) :
    ((some t : Option (LinPt D₀)), (Sum.inl j : Fin m ⊕ Fin m')) ∈ L.Aidx a :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image.2 ⟨j, Finset.mem_union.2 hj, rfl⟩⟩)))

lemma mem_Aidx_γ'_a (a : G₀) (t : LinPt D₀) (i : Fin (s (L.vtx t + a))) :
    ((none : Option (LinPt D₀)), (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m')) ∈ L.Aidx a :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩))

lemma mem_Aidx_γ'_v (a : G₀) (t : LinPt D₀) (i : Fin (s (L.vtx t))) :
    ((none : Option (LinPt D₀)), (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m')) ∈ L.Aidx a :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩))

lemma mem_Aidx_θ'_a (a : G₀) (t : LinPt D₀) (i : Fin (s (L.vtx t + a))) :
    ((some t : Option (LinPt D₀)), (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m')) ∈ L.Aidx a :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩)

lemma mem_Aidx_θ'_v (a : G₀) (t : LinPt D₀) (i : Fin (s (L.vtx t))) :
    ((some t : Option (LinPt D₀)), (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m')) ∈ L.Aidx a :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩)

lemma mem_Bidx_θ (a : G₀) (t : LinPt D₀) {j : Fin m} (hj : j ∈ d.B (L.vtx t + a)) :
    ((none : Option (LinPt D₀)), (Sum.inl j : Fin m ⊕ Fin m')) ∈ L.Bidx a :=
  Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩)

lemma mem_Bidx_θ' (a : G₀) (t : LinPt D₀) (i : Fin (s (L.vtx t + a))) :
    ((none : Option (LinPt D₀)), (Sum.inr (L.jf _ i) : Fin m ⊕ Fin m')) ∈ L.Bidx a :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)

end LinIn

end Lin

end RestrictedAPInverse.Mil26F
