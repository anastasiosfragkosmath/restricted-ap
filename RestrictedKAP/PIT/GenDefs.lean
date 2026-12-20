module

public import RestrictedKAP.PIT.UH4Final
public import RestrictedKAP.PIT.RanHigh4
public import RestrictedKAP.PIT.CapAdjoinInst

/-!
# The halving at general arity `d`: shared definitions

References: [H] = `halving_general.tex`, [U] = `halving_UH.tex`, [G] = `thm14_general.tex`,
[R] = `thm14_reinsertion.tex` (folder `PIT26-expanded`).  This file fixes the *language* of the
general-arity formalization.  No `sorry`.

## Conventions

* Lists are pairs `(J, φ)`, `J : Fin m → Finset (Fin d)`, `φ : Fin m → (∀ i, G i) → ZMod p`, as in
  `CommonFactors` (`ProperFactors`, `StrongList`, `HasSlope`, `GenLE`, `InIdealOf`, `RelRankLE`).
* **All forms are global**: a form on a support `A` is a function on the whole product
  `∀ i, G i` with `IsFormOn p A`.  A "form on a box `B`" of the papers is the restriction of a
  global form (extension by fixed projections, [G, Lemma 3.1]); identities "on a box" are stated
  pointwise at the points of the box (`InBox`).
* A **box** is a family of subspaces `B i ≤ G i` (`Box p G`); `≤` and `⊓` are slotwise.
  `bcodim B = codim(B ≤ X)`, `bcodimIn B B' = ∑_i codim(B_i ∩ B'_i ≤ B'_i)`.
  `Y(𝔏)` is `Thm14S16.yBox J φ` (already generic in `d`).
* `VanOn B f`: `f ∈ I(B)`;  `UHRow p J φ f B k`: `f ∈ (𝔏)_{[d]} + I(B) + {pr ≤ k}`
  (the display of [H, Definition 2.2]).

## Packings ([U, Definition 4.1, Lemma 4.2])

`IsBlock`, `IsType`, `rest P = R_P`, `Phi`, `Shrinks` (`P₁ ⊴ P₂`), `eq_of_shrinks`
([U, Lemma 4.2]), `allTypes`, the enumeration by increasing potential `liveSeq` (`𝒯_j`), with
`liveSeq_min`, `liveSeq_up`, `liveSeq_card`.

## States

* `UState` : a state of [U, Definition 4.3] (list, rows `T_h = F_h + E_h + ∑_{P ∈ live} α_h^P` on
  the box `B_h`, moving supports `U_h^A`).  The set of live types and the cap are *fields*
  (`live`, `cap`), so that all levels have one type.
* `HState` : a state of [H, Definition 6.1] (level `lev`, cap `cap`, fixed box `X0`, free boxes
  `N_h`, kernel boxes `K_h`, one presentation for each pattern `S ⊇ {lev, …, d-1}`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox)

/-! ### Boxes -/

section Boxes

variable {p : ℕ} {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)]

/-- A box: a family of subspaces of the slots ([H, §2]). -/
abbrev Box (p : ℕ) {d : ℕ} (G : Fin d → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] : Type :=
  ∀ i, Submodule (ZMod p) (G i)

/-- A point of the box. -/
def InBox (B : Box p G) (x : ∀ i, G i) : Prop := ∀ i, x i ∈ B i

/-- `codim(B ≤ X)`. -/
def bcodim (B : Box p G) : ℕ := ∑ i, finrank (ZMod p) (G i ⧸ B i)

/-- `codim(B ∩ B' ≤ B')` (it is `codim(B ≤ B')` when `B ≤ B'`). -/
def bcodimIn (B B' : Box p G) : ℕ :=
  ∑ i, (finrank (ZMod p) (B' i) - finrank (ZMod p) ↥(B i ⊓ B' i))

/-- `f ∈ I(B)`: the function vanishes on the box. -/
def VanOn (B : Box p G) (f : (∀ i, G i) → ZMod p) : Prop := ∀ x, InBox B x → f x = 0

/-- **The display of [H, Definition 2.2]**: `f ∈ (𝔏)_{[d]} + I(B) + {E : pr E ≤ k}`. -/
def UHRow {m : ℕ} (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p)
    (f : (∀ i, G i) → ZMod p) (B : Box p G) (k : ℕ) : Prop :=
  ∃ F E : (∀ i, G i) → ZMod p, InIdealOf p J φ F ∧ PartitionRankLE p E k ∧
    ∀ x, InBox B x → f x = F x + E x

end Boxes

/-! ### Blocks, types, potential ([U, Definition 4.1, Lemma 4.2]) -/

section Types

variable {d : ℕ}

/-- A block: `2 ≤ |A| ≤ d - 2`. -/
def IsBlock (d : ℕ) (A : Finset (Fin d)) : Prop := 2 ≤ A.card ∧ A.card + 2 ≤ d

/-- A type (a packing of non-unary blocks): a nonempty set of pairwise disjoint blocks. -/
def IsType (d : ℕ) (P : Finset (Finset (Fin d))) : Prop :=
  P.Nonempty ∧ (∀ A ∈ P, IsBlock d A) ∧ (P : Set (Finset (Fin d))).PairwiseDisjoint id

/-- The unused slots `R_P = [d] ∖ ⋃ P`. -/
def rest (P : Finset (Finset (Fin d))) : Finset (Fin d) := Finset.univ \ P.biUnion id

/-- The potential `Φ(P) = ∑_{A ∈ P} (d+1)^{d-|A|}`. -/
def Phi (P : Finset (Finset (Fin d))) : ℕ := ∑ A ∈ P, (d + 1) ^ (d - A.card)

/-- `P₁ ⊴ P₂`: `P₂` is obtained from `P₁` by shrinking blocks and adding blocks. -/
def Shrinks (P₁ P₂ : Finset (Finset (Fin d))) : Prop :=
  ∃ ι : Finset (Fin d) → Finset (Fin d), Set.InjOn ι (P₁ : Set (Finset (Fin d))) ∧
    ∀ A ∈ P₁, ι A ∈ P₂ ∧ ι A ⊆ A

theorem shrinks_refl (P : Finset (Finset (Fin d))) : Shrinks P P :=
  ⟨id, Set.injOn_id _, fun A hA => ⟨hA, subset_rfl⟩⟩

/-- **[U, Lemma 4.2]**: if `P₁ ⊴ P₂` then `Φ(P₁) ≤ Φ(P₂)`, with equality only if `P₁ = P₂`. -/
theorem eq_of_shrinks {P₁ P₂ : Finset (Finset (Fin d))} (h : Shrinks P₁ P₂)
    (hΦ : Phi P₂ ≤ Phi P₁) : P₁ = P₂ := by
  classical
  obtain ⟨ι, hinj, hι⟩ := h
  set f : Finset (Fin d) → ℕ := fun A => (d + 1) ^ (d - A.card) with hf
  have hfpos : ∀ A, 0 < f A := fun A => by positivity
  have hcard : ∀ A : Finset (Fin d), A.card ≤ d := fun A => by
    simpa using Finset.card_le_univ A
  have h1 : ∀ A ∈ P₁, f A ≤ f (ι A) := fun A hA =>
    Nat.pow_le_pow_right (by omega) (by have := Finset.card_le_card (hι A hA).2; omega)
  have h2 : ∑ B ∈ P₁.image ι, f B = ∑ A ∈ P₁, f (ι A) :=
    Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy
  have hsub : P₁.image ι ⊆ P₂ := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    exact (hι A hA).1
  have h3 : ∑ B ∈ P₁.image ι, f B ≤ ∑ B ∈ P₂, f B :=
    Finset.sum_le_sum_of_subset hsub
  have hP1 : Phi P₁ = ∑ A ∈ P₁, f A := rfl
  have hP2 : Phi P₂ = ∑ A ∈ P₂, f A := rfl
  have h4 : ∑ A ∈ P₁, f A ≤ ∑ A ∈ P₁, f (ι A) := Finset.sum_le_sum h1
  have e3 : P₁.image ι = P₂ := by
    by_contra hne
    obtain ⟨B, hB, hBn⟩ : ∃ B ∈ P₂, B ∉ P₁.image ι := by
      by_contra hno
      push Not at hno
      exact hne (Finset.Subset.antisymm hsub hno)
    have := Finset.sum_lt_sum_of_subset hsub hB hBn (hfpos B) (fun _ _ _ => Nat.zero_le _)
    omega
  have e1 : ∀ A ∈ P₁, ι A = A := by
    intro A hA
    have hfe : f (ι A) ≤ f A := by
      by_contra hlt
      push Not at hlt
      have := Finset.sum_lt_sum h1 ⟨A, hA, hlt⟩
      omega
    have hle := Finset.card_le_card (hι A hA).2
    have hc : A.card ≤ (ι A).card := by
      by_contra hlt
      push Not at hlt
      have : f A < f (ι A) :=
        Nat.pow_lt_pow_right (by have := hcard A; omega) (by have := hcard A; omega)
      omega
    exact Finset.eq_of_subset_of_card_le (hι A hA).2 hc
  rw [← e3]
  ext B
  constructor
  · intro hB
    exact Finset.mem_image.2 ⟨B, hB, e1 B hB⟩
  · intro hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    rw [e1 A hA]
    exact hA

/-- A type of least potential in a nonempty set of types is `⊴`-minimal. -/
theorem exists_min_type (𝒯 : Finset (Finset (Finset (Fin d)))) (h : 𝒯.Nonempty) :
    ∃ P ∈ 𝒯, ∀ P' ∈ 𝒯, Shrinks P' P → P' = P := by
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image 𝒯 Phi h
  exact ⟨P, hP, fun P' hP' hs => eq_of_shrinks hs (hmin P' hP')⟩

open Classical in
/-- The set of all types. -/
def allTypes (d : ℕ) : Finset (Finset (Finset (Fin d))) := Finset.univ.filter (IsType d)

theorem mem_allTypes {P : Finset (Finset (Fin d))} : P ∈ allTypes d ↔ IsType d P := by
  classical
  simp [allTypes]

/-- The type removed at a stage: one of least potential among the live ones. -/
def pick (𝒯 : Finset (Finset (Finset (Fin d)))) : Finset (Finset (Fin d)) :=
  if h : 𝒯.Nonempty then (exists_min_type 𝒯 h).choose else ∅

theorem pick_mem {𝒯 : Finset (Finset (Finset (Fin d)))} (h : 𝒯.Nonempty) : pick 𝒯 ∈ 𝒯 := by
  unfold pick
  split_ifs
  exact (exists_min_type 𝒯 h).choose_spec.1

theorem pick_min {𝒯 : Finset (Finset (Finset (Fin d)))} (h : 𝒯.Nonempty) :
    ∀ P' ∈ 𝒯, Shrinks P' (pick 𝒯) → P' = pick 𝒯 := by
  unfold pick
  split_ifs
  exact (exists_min_type 𝒯 h).choose_spec.2

open Classical in
/-- **The sets `𝒯_j` of [U, §4]**: the types still present at level `j`, for the enumeration of
the types by increasing potential (`𝒯_0` = all types, `𝒯_{j+1} = 𝒯_j ∖ {P_{j+1}}`). -/
def liveSeq (d : ℕ) : ℕ → Finset (Finset (Finset (Fin d)))
  | 0 => allTypes d
  | j + 1 => (liveSeq d j).erase (pick (liveSeq d j))

theorem liveSeq_subset (j : ℕ) : liveSeq d j ⊆ allTypes d := by
  classical
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact (Finset.erase_subset _ _).trans ih

theorem liveSeq_isType {j : ℕ} {P : Finset (Finset (Fin d))} (h : P ∈ liveSeq d j) :
    IsType d P :=
  mem_allTypes.1 (liveSeq_subset j h)

/-- The second half of [U, (4.1)]: `𝒯_j` is closed under `⊴` (among types). -/
theorem liveSeq_up (j : ℕ) : ∀ P₁ ∈ liveSeq d j, ∀ P₂, IsType d P₂ → Shrinks P₁ P₂ →
    P₂ ∈ liveSeq d j := by
  classical
  induction j with
  | zero => exact fun P₁ _ P₂ h₂ _ => mem_allTypes.2 h₂
  | succ j ih =>
    intro P₁ h₁ P₂ h₂ hs
    have h₁' := Finset.mem_erase.1 h₁
    refine Finset.mem_erase.2 ⟨fun he => h₁'.1 ?_, ih P₁ h₁'.2 P₂ h₂ hs⟩
    exact pick_min ⟨P₁, h₁'.2⟩ P₁ h₁'.2 (he ▸ hs)

theorem liveSeq_card (j : ℕ) : (liveSeq d j).card = (allTypes d).card - j := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : (liveSeq d j).Nonempty
    · show ((liveSeq d j).erase (pick (liveSeq d j))).card = _
      rw [Finset.card_erase_of_mem (pick_mem h), ih]
      omega
    · have h0 : liveSeq d j = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
      show ((liveSeq d j).erase (pick (liveSeq d j))).card = _
      rw [h0] at ih ⊢
      simp only [Finset.card_empty] at ih
      simp only [Finset.erase_empty, Finset.card_empty]
      omega

theorem liveSeq_nonempty {j : ℕ} (h : j < (allTypes d).card) : (liveSeq d j).Nonempty := by
  rw [← Finset.card_pos, liveSeq_card]
  omega

theorem liveSeq_last : liveSeq d (allTypes d).card = ∅ := by
  rw [← Finset.card_eq_zero, liveSeq_card]
  omega

end Types

/-! ### Moving terms and the states of [U] -/

section States

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ}

/-- `U^P ⊗ W_{R_P}` for a type `P` and moving supports `U^A ≤ W_A` ([U, Definition 4.3]): the span
of the products `(∏_{A ∈ P} u_A) · c`, `u_A ∈ U^A`, `c` a form on `R_P`. -/
def movSpan (p : ℕ) (P : Finset (Finset (Fin d)))
    (U : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p)) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  Submodule.span (ZMod p)
    {f | ∃ (u : Finset (Fin d) → (∀ i, G i) → ZMod p) (c : (∀ i, G i) → ZMod p),
      (∀ A ∈ P, u A ∈ U A) ∧ IsFormOn p (rest P) c ∧ f = fun x => (∏ A ∈ P, u A x) * c x}

/-- **A state of [U, Definition 4.3]** for the pencil `T` and the base list `(J₀, φ₀)`, at the
threshold `L`.  `live` is the set `𝒯_j` of the types still present, `cap` the cap `R`.  For a label
`h` of the domain (`has h`): the box `B_h ≤ Y(𝔏)` of codimension `≤ R`, the moving supports
`U_h^A ≤ W_A` of dimension `≤ R` (`A` a block), `F_h ∈ (𝔏)_{[d]}`, `E_h` of partition rank
`≤ cost h` (`m_h`), the moving terms `α_h^P ∈ U_h^P ⊗ W_{R_P}`, and the row
`T_h = F_h + E_h + ∑_{P ∈ live} α_h^P` on `B_h`. -/
structure UState (T : Λ → (∀ i, G i) → ZMod p) (J₀ : Fin m₀ → Finset (Fin d))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (L : ℝ) where
  /-- the list `𝔏` -/
  m : ℕ
  J : Fin m → Finset (Fin d)
  φ : Fin m → (∀ i, G i) → ZMod p
  hs : StrongList p L J φ
  hle : GenLE p (gens J₀ φ₀) (gens J φ)
  /-- the live types `𝒯_j` -/
  live : Finset (Finset (Finset (Fin d)))
  /-- the cap `R` -/
  cap : ℝ
  /-- the domain -/
  has : Λ → Prop
  B : Λ → Box p G
  U : Λ → Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p)
  F : Λ → (∀ i, G i) → ZMod p
  E : Λ → (∀ i, G i) → ZMod p
  α : Λ → Finset (Finset (Fin d)) → (∀ i, G i) → ZMod p
  /-- the error `m_h` -/
  cost : Λ → ℕ
  hB : ∀ h, has h → B h ≤ yBox J φ ∧ (bcodimIn (B h) (yBox J φ) : ℝ) ≤ cap
  hU : ∀ h, has h → ∀ A, IsBlock d A →
    (∀ u ∈ U h A, IsFormOn p A u) ∧ (finrank (ZMod p) (U h A) : ℝ) ≤ cap
  hF : ∀ h, has h → InIdealOf p J φ (F h)
  hE : ∀ h, has h → PartitionRankLE p (E h) (cost h)
  hα : ∀ h, has h → ∀ P ∈ live, α h P ∈ movSpan p P (U h)
  row : ∀ h, has h → ∀ x, InBox (B h) x → T h x = F h x + E h x + ∑ P ∈ live, α h P x

/-! ### The states of [H] -/

/-- The patterns of level `j` ([H, §6], `𝒰_j`): the sets of slots containing all slots `≥ j`
(slots are numbered from `0`). -/
def Pat (j : ℕ) (S : Finset (Fin d)) : Prop := ∀ i : Fin d, j ≤ i.val → i ∈ S

/-- **A state of [H, Definition 6.1]** of level `lev` with cap `cap`: a list `𝔏` strong at `L`, the
fixed box `X0 ≤ Y(𝔏)`, and for every label `h` of the domain the free box `N_h ≤ X0`, the kernel
box `K_h ≤ X0` with `codim((K_h)_i ≤ (X0)_i) ≤ cap`, the error `mm h`, and for every pattern `S`
of the level forms `F_h^S ∈ (𝔏)_{[d]}`, `E_h^S` of partition rank `≤ mm h` with
`T_h = F_h^S + E_h^S` at the points of `N_h` whose slots in `S` lie in `K_h`. -/
structure HState (T : Λ → (∀ i, G i) → ZMod p) (J₀ : Fin m₀ → Finset (Fin d))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (L : ℝ) where
  m : ℕ
  J : Fin m → Finset (Fin d)
  φ : Fin m → (∀ i, G i) → ZMod p
  hs : StrongList p L J φ
  hle : GenLE p (gens J₀ φ₀) (gens J φ)
  lev : ℕ
  cap : ℝ
  X0 : Box p G
  hX0 : X0 ≤ yBox J φ
  has : Λ → Prop
  N : Λ → Box p G
  K : Λ → Box p G
  F : Λ → Finset (Fin d) → (∀ i, G i) → ZMod p
  E : Λ → Finset (Fin d) → (∀ i, G i) → ZMod p
  mm : Λ → ℕ
  hN : ∀ h, has h → N h ≤ X0
  hK : ∀ h, has h → K h ≤ X0 ∧
    ∀ i, ((finrank (ZMod p) (X0 i) - finrank (ZMod p) (K h i) : ℕ) : ℝ) ≤ cap
  hF : ∀ h, has h → ∀ S, Pat lev S → InIdealOf p J φ (F h S)
  hE : ∀ h, has h → ∀ S, Pat lev S → PartitionRankLE p (E h S) (mm h)
  row : ∀ h, has h → ∀ S, Pat lev S → ∀ x, InBox (N h) x → (∀ i ∈ S, x i ∈ K h i) →
    T h x = F h S x + E h S x

variable {T : Λ → (∀ i, G i) → ZMod p} {J₀ : Fin m₀ → Finset (Fin d)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}

/-- The cost `r(h) = codim(N_h ≤ X0) + m_h` of a row. -/
def HState.rcost (S : HState T J₀ φ₀ L) (h : Λ) : ℕ := bcodimIn (S.N h) S.X0 + S.mm h

/-- The fixed cost `c₀ = codim(X0 ≤ Y(𝔏))`. -/
def HState.fcost (S : HState T J₀ φ₀ L) : ℕ := bcodimIn S.X0 (yBox S.J S.φ)

end States

/-! ### Lists: appending -/

section Append

variable {p : ℕ} {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

theorem genLE_append_left {m n : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) (J' : Fin n → Finset (Fin d))
    (φ' : Fin n → (∀ i, G i) → ZMod p) :
    GenLE p (gens J φ) (gens (Fin.append J J') (Fin.append φ φ')) := by
  rintro _ ⟨j, rfl⟩
  exact gen_mem (S := gens (Fin.append J J') (Fin.append φ φ')) (g := (J j, φ j))
    ⟨Fin.castAdd n j, by simp [Fin.append_left]⟩

end Append

end RestrictedKAP.PIT.Gen
