module

public import RestrictedKAP.PIT.GenUStageTable
public import RestrictedKAP.PIT.GenCoreCommon

/-!
# The certificate of [U, Proposition 5.1] at general arity, part 1: selections

[U] = `halving_UH.tex`.  No `sorry`.

* `Cert.GSel`, `Cert.gRest` : selections of generators indexed by an arbitrary finite type
  (`Gen.IsSel`, `Gen.selRest` are for lists indexed by `Fin m`).
* `Cert.selOf J s Q` : the selections of `s` with pattern `Q` (the supports are injective on the
  selection and their set is `Q`).
* `Cert.sum_selOf_union` : a sum over the selections with pattern `Q₁ ⊔ Q₂` of a product of a
  function of the `Q₁`-part and of a function of the `Q₂`-part is a product of two sums
  ([U, (5)], the substitution of an effective product).
* `Cert.prod_sum_selOf` : `∏_{X ∈ Q} ∑_{k ∈ s, J_k = X} a_k = ∑_{σ ∈ selOf J s Q} ∏_{k ∈ σ} a_k`.
* `Cert.prod_mem_of_gen` : a multilinear membership is checked on generators.
* `Cert.SyzBoxStmt p d` : **[U, Theorem 3.1] on a box**, for the order-`m` relations without
  terms of order `m + 1`, for a system indexed by an arbitrary finite type, in the language of
  `GenThm14Elem.lean` (slopes on the box, ideals on the box).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.Cert
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.Gen

section Sel

variable {d : ℕ} {θ : Type}

/-- A selection of order `ℓ` of the marked set `s` (cf. `Gen.IsSel`). -/
def GSel (J : θ → Finset (Fin d)) (s : Finset θ) (ℓ : ℕ) (σ : Finset θ) : Prop :=
  σ ⊆ s ∧ σ.card = ℓ ∧ (σ : Set θ).PairwiseDisjoint J

/-- The unused slots of a selection (cf. `Gen.selRest`). -/
def gRest [DecidableEq θ] (J : θ → Finset (Fin d)) (σ : Finset θ) : Finset (Fin d) :=
  Finset.univ \ σ.biUnion J

variable [DecidableEq θ]

/-- The selections of `s` with pattern `Q`. -/
def selOf (J : θ → Finset (Fin d)) (s : Finset θ) (Q : Finset (Finset (Fin d))) :
    Finset (Finset θ) :=
  s.powerset.filter fun σ => Set.InjOn J (σ : Set θ) ∧ σ.image J = Q

theorem mem_selOf {J : θ → Finset (Fin d)} {s : Finset θ} {Q : Finset (Finset (Fin d))}
    {σ : Finset θ} : σ ∈ selOf J s Q ↔ σ ⊆ s ∧ Set.InjOn J (σ : Set θ) ∧ σ.image J = Q := by
  unfold selOf
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem selOf_empty (J : θ → Finset (Fin d)) (s : Finset θ) : selOf J s ∅ = {∅} := by
  ext σ
  rw [mem_selOf, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, h⟩
    exact Finset.image_eq_empty.1 h
  · rintro rfl
    exact ⟨Finset.empty_subset _, by simp, Finset.image_empty _⟩

theorem gRest_eq {J : θ → Finset (Fin d)} {σ : Finset θ} {Q : Finset (Finset (Fin d))}
    (h : σ.image J = Q) : gRest J σ = rest Q := by
  unfold gRest rest
  rw [← h, Finset.image_biUnion]
  rfl

/-- **The substitution of an effective product** ([U, (5)]). -/
theorem sum_selOf_union {R : Type} [CommSemiring R] (J : θ → Finset (Fin d)) (s : Finset θ)
    {Q₁ Q₂ : Finset (Finset (Fin d))} (hdis : Disjoint Q₁ Q₂) (F H : Finset θ → R) :
    ∑ σ ∈ selOf J s (Q₁ ∪ Q₂), F (σ.filter fun k => J k ∈ Q₁) * H (σ.filter fun k => J k ∉ Q₁) =
      (∑ σ ∈ selOf J s Q₁, F σ) * ∑ σ ∈ selOf J s Q₂, H σ := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hf1 : ∀ σ ∈ selOf J s (Q₁ ∪ Q₂), (σ.filter fun k => J k ∈ Q₁) ∈ selOf J s Q₁ := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := mem_selOf.1 hσ
    refine mem_selOf.2 ⟨(Finset.filter_subset _ _).trans h1,
      h2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)), ?_⟩
    have e : (σ.filter fun k => J k ∈ Q₁).image J = (σ.image J).filter (· ∈ Q₁) := by
      rw [Finset.filter_image]
    rw [e, h3]
    ext X
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hf2 : ∀ σ ∈ selOf J s (Q₁ ∪ Q₂), (σ.filter fun k => J k ∉ Q₁) ∈ selOf J s Q₂ := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := mem_selOf.1 hσ
    refine mem_selOf.2 ⟨(Finset.filter_subset _ _).trans h1,
      h2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)), ?_⟩
    have e : (σ.filter fun k => J k ∉ Q₁).image J = (σ.image J).filter (· ∉ Q₁) := by
      rw [Finset.filter_image]
    rw [e, h3]
    ext X
    simp only [Finset.mem_filter, Finset.mem_union]
    have hd : X ∈ Q₁ → X ∉ Q₂ := fun h => Finset.disjoint_left.1 hdis h
    tauto
  have hfil1 : ∀ σ₁ ∈ selOf J s Q₁, ∀ σ₂ ∈ selOf J s Q₂,
      ((σ₁ ∪ σ₂).filter fun k => J k ∈ Q₁) = σ₁ := by
    intro σ₁ h1 σ₂ h2
    obtain ⟨-, -, e1⟩ := mem_selOf.1 h1
    obtain ⟨-, -, e2⟩ := mem_selOf.1 h2
    ext k
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hk | hk, hJ⟩
      · exact hk
      · exact absurd (e2 ▸ Finset.mem_image_of_mem J hk) (Finset.disjoint_left.1 hdis hJ)
    · intro hk
      exact ⟨Or.inl hk, e1 ▸ Finset.mem_image_of_mem J hk⟩
  have hfil2 : ∀ σ₁ ∈ selOf J s Q₁, ∀ σ₂ ∈ selOf J s Q₂,
      ((σ₁ ∪ σ₂).filter fun k => J k ∉ Q₁) = σ₂ := by
    intro σ₁ h1 σ₂ h2
    obtain ⟨-, -, e1⟩ := mem_selOf.1 h1
    obtain ⟨-, -, e2⟩ := mem_selOf.1 h2
    ext k
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hk | hk, hJ⟩
      · exact absurd (e1 ▸ Finset.mem_image_of_mem J hk) hJ
      · exact hk
    · intro hk
      exact ⟨Or.inr hk, Finset.disjoint_right.1 hdis (e2 ▸ Finset.mem_image_of_mem J hk)⟩
  refine Finset.sum_bij'
    (fun σ _ => ((σ.filter fun k => J k ∈ Q₁), (σ.filter fun k => J k ∉ Q₁)))
    (fun q _ => q.1 ∪ q.2) (fun σ hσ => Finset.mem_product.2 ⟨hf1 σ hσ, hf2 σ hσ⟩)
    (fun q hq => ?_) (fun σ _ => Finset.filter_union_filter_not_eq _ _)
    (fun q hq => ?_) (fun σ _ => rfl)
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    obtain ⟨a1, a2, a3⟩ := mem_selOf.1 h1
    obtain ⟨b1, b2, b3⟩ := mem_selOf.1 h2
    refine mem_selOf.2 ⟨Finset.union_subset a1 b1, ?_, by rw [Finset.image_union, a3, b3]⟩
    intro k hk l hl hkl
    rw [Finset.coe_union] at hk hl
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · exact a2 hk hl hkl
    · exact absurd (b3 ▸ Finset.mem_image_of_mem J hl)
        (Finset.disjoint_left.1 hdis (hkl ▸ a3 ▸ Finset.mem_image_of_mem J hk))
    · exact absurd (b3 ▸ Finset.mem_image_of_mem J hk)
        (Finset.disjoint_left.1 hdis (hkl ▸ a3 ▸ Finset.mem_image_of_mem J hl))
    · exact b2 hk hl hkl
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    exact Prod.ext (hfil1 _ h1 _ h2) (hfil2 _ h1 _ h2)

/-- The selections with a pattern of order one. -/
theorem sum_selOf_singleton {R : Type} [AddCommMonoid R] (J : θ → Finset (Fin d))
    (s : Finset θ) (X : Finset (Fin d)) (F : Finset θ → R) :
    ∑ σ ∈ selOf J s {X}, F σ = ∑ k ∈ s.filter (fun k => J k = X), F {k} := by
  classical
  symm
  refine Finset.sum_bij (fun k _ => ({k} : Finset θ)) (fun k hk => ?_) (fun k _ l _ h => ?_)
    (fun σ hσ => ?_) (fun k _ => rfl)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact mem_selOf.2 ⟨Finset.singleton_subset_iff.2 h1, by simp, by simp [h2]⟩
  · exact Finset.singleton_injective h
  · obtain ⟨h1, h2, h3⟩ := mem_selOf.1 hσ
    have hc : σ.card = 1 := by
      rw [← Finset.card_image_of_injOn h2, h3, Finset.card_singleton]
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hc
    refine ⟨k, Finset.mem_filter.2 ⟨h1 (Finset.mem_singleton_self k), ?_⟩, rfl⟩
    have : J k ∈ ({k} : Finset θ).image J := Finset.mem_image_of_mem J (Finset.mem_singleton_self k)
    rw [h3] at this
    exact Finset.mem_singleton.1 this

/-- **A product of sums over the generators of given supports is a sum over selections.** -/
theorem prod_sum_selOf {R : Type} [CommSemiring R] (J : θ → Finset (Fin d)) (s : Finset θ)
    (Q : Finset (Finset (Fin d))) (a : θ → R) :
    ∏ X ∈ Q, ∑ k ∈ s.filter (fun k => J k = X), a k = ∑ σ ∈ selOf J s Q, ∏ k ∈ σ, a k := by
  classical
  induction Q using Finset.induction_on with
  | empty => rw [selOf_empty]; simp
  | insert X Q hX ih =>
    have e : ∑ k ∈ s.filter (fun k => J k = X), a k = ∑ σ ∈ selOf J s {X}, ∏ k ∈ σ, a k := by
      rw [sum_selOf_singleton]
      exact Finset.sum_congr rfl fun k _ => (Finset.prod_singleton a k).symm
    rw [Finset.prod_insert hX, ih, Finset.insert_eq, e,
      ← sum_selOf_union J s (Finset.disjoint_singleton_left.2 hX)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact Finset.prod_filter_mul_prod_filter_not σ _ a

/-- For a marked set all of whose supports lie in a set `P` of pairwise disjoint nonempty sets,
the selections of order `|P|` are the selections with pattern `P`. -/
theorem gSel_iff_selOf {J : θ → Finset (Fin d)} {s : Finset θ} {P : Finset (Finset (Fin d))}
    (hP : (P : Set (Finset (Fin d))).PairwiseDisjoint id) (hne : ∀ X ∈ P, X.Nonempty)
    (hs : ∀ k ∈ s, J k ∈ P) (σ : Finset θ) : GSel J s P.card σ ↔ σ ∈ selOf J s P := by
  classical
  rw [mem_selOf]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hinj : Set.InjOn J (σ : Set θ) := by
      intro k hk l hl hkl
      by_contra hne'
      have := h3 hk hl hne'
      rw [Function.onFun, hkl, disjoint_self] at this
      exact (hne _ (hs l (h1 hl))).ne_empty this
    refine ⟨h1, hinj, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro X hX
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
      exact hs k (h1 hk)
    · rw [Finset.card_image_of_injOn hinj, h2]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by rw [← h3, Finset.card_image_of_injOn h2], ?_⟩
    intro k hk l hl hkl
    exact hP (hs k (h1 hk)) (hs l (h1 hl)) fun e => hkl (h2 hk hl e)

end Sel

section Multi

variable {F V α : Type} [Field F] [CommRing V] [Algebra F V] [DecidableEq α]

/-- A multilinear membership is checked on generators. -/
theorem prod_mem_of_gen (𝒬 : Finset α) (Gen : α → Set V) (Θ : Submodule F V) (c : V)
    (h : ∀ y : α → V, (∀ X ∈ 𝒬, y X ∈ Gen X) → (∏ X ∈ 𝒬, y X) * c ∈ Θ) :
    ∀ y : α → V, (∀ X ∈ 𝒬, y X ∈ Submodule.span F (Gen X)) → (∏ X ∈ 𝒬, y X) * c ∈ Θ := by
  classical
  have key : ∀ t : Finset α, t ⊆ 𝒬 → ∀ y : α → V, (∀ X ∈ t, y X ∈ Submodule.span F (Gen X)) →
      (∀ X ∈ 𝒬 \ t, y X ∈ Gen X) → (∏ X ∈ 𝒬, y X) * c ∈ Θ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ y _ hy
      exact h y fun X hX => hy X (by simpa using hX)
    | insert X t hX ih =>
      intro ht y hyt hy
      have hXQ : X ∈ 𝒬 := ht (Finset.mem_insert_self X t)
      have htQ : t ⊆ 𝒬 := (Finset.subset_insert X t).trans ht
      have hupd : ∀ v : V, (∏ X' ∈ 𝒬, Function.update y X v X') * c =
          v * ((∏ X' ∈ 𝒬 \ {X}, y X') * c) := by
        intro v
        rw [Finset.prod_update_of_mem hXQ, mul_assoc]
      have hP : ∀ v ∈ Submodule.span F (Gen X),
          (∏ X' ∈ 𝒬, Function.update y X v X') * c ∈ Θ := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          refine ih htQ (Function.update y X v) (fun X' hX' => ?_) (fun X' hX' => ?_)
          · have hne : X' ≠ X := fun e => hX (e ▸ hX')
            rw [Function.update_of_ne hne]
            exact hyt X' (Finset.mem_insert_of_mem hX')
          · by_cases hXX : X' = X
            · subst hXX
              rw [Function.update_self]
              exact hv
            · rw [Function.update_of_ne hXX]
              refine hy X' ?_
              rw [Finset.mem_sdiff] at hX' ⊢
              exact ⟨hX'.1, fun h' => (Finset.mem_insert.1 h').elim hXX hX'.2⟩
        | zero =>
          rw [hupd, zero_mul]
          exact Submodule.zero_mem _
        | add v w _ _ ihv ihw =>
          rw [hupd, add_mul, ← hupd, ← hupd]
          exact Submodule.add_mem _ ihv ihw
        | smul a v _ ihv =>
          rw [hupd, smul_mul_assoc, ← hupd]
          exact Submodule.smul_mem _ _ ihv
      have := hP (y X) (hyt X (Finset.mem_insert_self X t))
      rwa [Function.update_eq_self] at this
  exact fun y hy => key 𝒬 subset_rfl y hy (by simp)

end Multi

/-! ### The syzygy bound on a box -/

/-- **[U, Theorem 3.1] on a box** (the relations of order `ord` without terms of order
`ord + 1`).  A system on the box `K`: an active list `act` of generators indexed by a finite
type, with supports of size in `[2, d-1]` and slopes `≥ L_*` on `K`; a marking: the surviving
generators `s`, the quotiented ones `q = act ∖ s`; `sel` is the set of the selections of order
`ord` of `s`.  If `∑_σ (∏_{k ∈ σ} g_k) T_σ - E = ∑_{k ∈ q} g_k ψ_k` on `K`, `pr E ≤ w`, then
`T_σ = τ_σ + ε_σ` on `K` with `τ_σ ∈ (𝔖)_{R_σ}` and, for every pattern `Q` of order `ord`,
`ε` a sum of at most `C_syz w` effective products. -/
def SyzBoxStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ Lstar Csyz : ℝ, 1 ≤ Lstar ∧ 1 ≤ Csyz ∧
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (θ : Type) [Fintype θ] [DecidableEq θ] (J : θ → Finset (Fin d))
      (g : θ → (∀ i, G i) → ZMod p) (act : Finset θ) (K : Box p G),
      (∀ k ∈ act, IsFormOn p (J k) (g k)) →
      (∀ k ∈ act, 2 ≤ (J k).card ∧ (J k)ᶜ.Nonempty) →
      (∀ A : Finset (Fin d), 2 ≤ A.card → Gen14.Slope J g act A K Lstar) →
      ∀ (s q : Finset θ), s ⊆ act → (∀ k, k ∈ q ↔ k ∈ act ∧ k ∉ s) →
      ∀ (ord : ℕ), 1 ≤ ord → ∀ (sel : Finset (Finset θ)), (∀ σ, σ ∈ sel ↔ GSel J s ord σ) →
      ∀ (Tσ : Finset θ → (∀ i, G i) → ZMod p) (E : (∀ i, G i) → ZMod p) (w : ℕ)
        (ψ : θ → (∀ i, G i) → ZMod p),
      (∀ σ ∈ sel, IsFormOn p (gRest J σ) (Tσ σ)) → PartitionRankLE p E w →
      (∀ k, IsFormOn p (J k)ᶜ (ψ k)) →
      (∀ x, InBox K x → ∑ σ ∈ sel, (∏ k ∈ σ, g k x) * Tσ σ x - E x =
        ∑ k ∈ q, g k x * ψ k x) →
      ∃ τ ε : Finset θ → (∀ i, G i) → ZMod p,
        (∀ σ ∈ sel, τ σ ∈ Gen14.Idl J g act (gRest J σ) K ∧
          ∀ x, InBox K x → Tσ σ x = τ σ x + ε σ x) ∧
        ∀ Q : Finset (Finset (Fin d)), Q.card = ord →
          ∃ (n : ℕ) (Q₁ : Fin n → Finset (Finset (Fin d))) (D₁ : Fin n → Finset (Fin d))
            (β γ : Fin n → Finset θ → (∀ i, G i) → ZMod p),
            (n : ℝ) ≤ Csyz * w ∧
            (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
              ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
              (∀ σ, IsFormOn p (D₁ b) (β b σ)) ∧ ∀ σ, IsFormOn p (rest Q \ D₁ b) (γ b σ)) ∧
            ∀ σ ∈ sel, σ.image J = Q → ∀ x, InBox K x →
              ε σ x = ∑ b, β b (σ.filter fun k => J k ∈ Q₁ b) x *
                γ b (σ.filter fun k => J k ∉ Q₁ b) x

end RestrictedKAP.PIT.Gen.Cert
