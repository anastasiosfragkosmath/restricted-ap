module

public import RestrictedKAP.PIT.GenThm14Forms

/-!
# Theorem 1.4 at general arity: ideals, slopes, tuple ranks; the elementary lemmas

Reference: [G] = `thm14_general.tex`, §2-§3.

Language.  Slots are an arbitrary finite type `ι`; a list is a family `(J k, g k)`, `k : κ`, of
global forms `g k` on the supports `J k`, together with a finite set `S` of *active* indices
(sublists are subsets of `S`; no re-indexing).  A box is `Y : Bx p G`; all identities "on `Y`" in
a degree `A` are pointwise at the points with coordinates of `A` in `Y` (`OnS A Y`).

* `Idl J g S A Y` : the ideal `(B|_Y)_A` (a set of functions: equal on `Y` to `∑ g_k ψ_k`);
* `RelLE J g S A Y α r` : relative partition rank `≤ r` modulo the strictly lower ideal at `A`;
* `Slope J g S A U L` : slope `≥ L` at `A` on the box `U`;
* `TrkLE J g S I Y T P r` : the tuple `(P k)_{k ∈ T}` at the support `I` has tuple rank `≤ r` on
  `Y` ([G, Definition 2.1]; the shape of `Coordinates.TupleRelRankLE`).

Proved: [G, Lemma 3.1] (`relLE_lift`), [G, Lemma 3.2(a)] (`Slope.mono`), [G, Lemma 3.3] (`lost`),
[G, Lemma 3.4] (`TrkLE.mono`, `TrkLE.congr`, `TrkLE.lift`, `TrkLE.lift_ker`).  No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim)

section Sigma

variable {ι : Type} [DecidableEq ι]

theorem sum_sigma_coe {R : Type} [AddCommMonoid R] (A : Finset ι) (n : ι → ℕ)
    (F : ∀ i, Fin (n i) → R) :
    ∑ q : (Σ i : ↥A, Fin (n i.1)), F q.1.1 q.2 = ∑ i ∈ A, ∑ k, F i k := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort A (fun i => ∑ k, F i k)]

theorem card_sigma_coe (A : Finset ι) (n : ι → ℕ) :
    Fintype.card (Σ i : ↥A, Fin (n i.1)) = ∑ i ∈ A, n i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort A n]

end Sigma

section Defs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}

/-- **The ideal `(B|_Y)_A`** of the active generators `S`, as a set of functions: those equal, at
the points of the box `Y` (in the slots `A`), to `∑_{k ∈ S, J_k ⊆ A} g_k ψ_k` with `ψ_k` a form on
`A ∖ J_k`. -/
def Idl (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (A : Finset ι)
    (Y : Bx p G) : Set ((∀ i, G i) → ZMod p) :=
  {α | ∃ ψ : κ → (∀ i, G i) → ZMod p, (∀ k ∈ S, J k ⊆ A → IsFormOn p (A \ J k) (ψ k)) ∧
    ∀ x, OnS A Y x → α x = ∑ k ∈ S.filter (fun k => J k ⊆ A), g k x * ψ k x}

/-- **Relative partition rank `≤ r`** of `α` at `A` on `Y`, modulo the strictly lower ideal. -/
def RelLE (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (A : Finset ι)
    (Y : Bx p G) (α : (∀ i, G i) → ZMod p) (r : ℕ) : Prop :=
  ∃ β ε : (∀ i, G i) → ZMod p, β ∈ Idl J g (S.filter (fun k => J k ⊂ A)) A Y ∧
    PartitionRankOnLE p A ε r ∧ ∀ x, OnS A Y x → α x = β x + ε x

/-- **Slope `≥ L` at `A` on the box `U`** of the active list `S`: every nonzero space `W` of
labels at `A` contains a label whose form has relative rank `> L dim W`. -/
def Slope [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (A : Finset ι) (U : Bx p G) (L : ℝ) : Prop :=
  ∀ W : Submodule (ZMod p) (κ → ZMod p), (∀ c ∈ W, ∀ k, ¬ (k ∈ S ∧ J k = A) → c k = 0) →
    0 < finrank (ZMod p) W →
    ∃ c ∈ W, ∀ r : ℕ, RelLE J g S A U (fun x => ∑ k ∈ S, c k * g k x) r →
      L * (finrank (ZMod p) W : ℝ) < r

/-- **Tuple rank `≤ r`** ([G, Definition 2.1]) of the tuple `(P k)_{k ∈ T}` at the support `I`,
on the box `Y`: `P k = Q k + ∑_s b_{s,k} γ_s` with `Q k ∈ (B|_Y)_{I^c}`, `∅ ≠ C_s ⊆ I^c`, `γ_s` a
form on `C_s`, `b_{s,k}` forms on `I^c ∖ C_s`. -/
def TrkLE (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) [Fintype ι]
    (I : Finset ι) (Y : Bx p G) (T : Finset κ) (P : κ → (∀ i, G i) → ZMod p) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (_ : r' ≤ r) (C : Fin r' → Finset ι) (b : Fin r' → κ → (∀ i, G i) → ZMod p)
    (γ : Fin r' → (∀ i, G i) → ZMod p) (Q : κ → (∀ i, G i) → ZMod p),
    (∀ s, (C s).Nonempty ∧ C s ⊆ Iᶜ ∧ (∀ k, IsFormOn p (Iᶜ \ C s) (b s k)) ∧
      IsFormOn p (C s) (γ s)) ∧
    (∀ k ∈ T, Q k ∈ Idl J g S Iᶜ Y) ∧
    ∀ k ∈ T, ∀ x, OnS Iᶜ Y x → P k x = Q k x + ∑ s, b s k x * γ s x

end Defs

section Ideal

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S S' : Finset κ} {A : Finset ι}
  {Y Y' : Bx p G}

/-- The workhorse: an indexed sum of generators times forms lies in the ideal. -/
theorem idl_of_finset {θ : Type} (s : Finset θ) (idx : θ → κ)
    (ψ : θ → (∀ i, G i) → ZMod p) {α : (∀ i, G i) → ZMod p}
    (h : ∀ q ∈ s, idx q ∈ S ∧ J (idx q) ⊆ A ∧ IsFormOn p (A \ J (idx q)) (ψ q))
    (hα : ∀ x, OnS A Y x → α x = ∑ q ∈ s, g (idx q) x * ψ q x) : α ∈ Idl J g S A Y := by
  classical
  refine ⟨fun k x => ∑ q ∈ s.filter (fun q => idx q = k), ψ q x, fun k hk hkA => ?_,
    fun x hx => ?_⟩
  · refine fo_sum _ _ fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    subst hq2
    exact (h q hq1).2.2
  · rw [hα x hx]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := S.filter (fun k => J k ⊆ A))
      (fun q hq => Finset.mem_filter.2 ⟨(h q hq).1, (h q hq).2.1⟩)]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]

theorem idl_mono {α : (∀ i, G i) → ZMod p} (hS : ∀ k ∈ S, J k ⊆ A → k ∈ S')
    (hY : ∀ i, Y' i ≤ Y i) (h : α ∈ Idl J g S A Y) : α ∈ Idl J g S' A Y' := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine idl_of_finset (S.filter (fun k => J k ⊆ A)) id ψ (fun k hk => ?_)
    (fun x hx => hα x (hx.mono (Finset.Subset.refl _) hY))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  exact ⟨hS k h1 h2, h2, hψ k h1 h2⟩

theorem idl_congr {α α' : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y)
    (he : ∀ x, OnS A Y x → α' x = α x) : α' ∈ Idl J g S A Y := by
  obtain ⟨ψ, hψ, hα⟩ := h
  exact ⟨ψ, hψ, fun x hx => (he x hx).trans (hα x hx)⟩

theorem idl_zero : (fun _ : (∀ i, G i) => (0 : ZMod p)) ∈ Idl J g S A Y :=
  ⟨fun _ _ => 0, fun _ _ _ => fo_zero _, fun x _ => by simp⟩

theorem idl_add {α α' : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y)
    (h' : α' ∈ Idl J g S A Y) : (fun x => α x + α' x) ∈ Idl J g S A Y := by
  obtain ⟨ψ, hψ, hα⟩ := h
  obtain ⟨ψ', hψ', hα'⟩ := h'
  refine ⟨fun k x => ψ k x + ψ' k x, fun k hk hkA => fo_add (hψ k hk hkA) (hψ' k hk hkA),
    fun x hx => ?_⟩
  beta_reduce
  rw [hα x hx, hα' x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem idl_sum {θ : Type} (s : Finset θ) (α : θ → (∀ i, G i) → ZMod p)
    (h : ∀ q ∈ s, α q ∈ Idl J g S A Y) : (fun x => ∑ q ∈ s, α q x) ∈ Idl J g S A Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using idl_zero
  | insert a s ha ih =>
    have h1 := idl_add (h a (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
    refine idl_congr h1 fun x _ => ?_
    rw [Finset.sum_insert ha]

/-- A generator times a form on the complementary slots. -/
theorem idl_term {k : κ} (hk : k ∈ S) (hkA : J k ⊆ A) {ψ : (∀ i, G i) → ZMod p}
    (hψ : IsFormOn p (A \ J k) ψ) : (fun x => g k x * ψ x) ∈ Idl J g S A Y :=
  idl_of_finset (θ := Unit) Finset.univ (fun _ => k) (fun _ => ψ) (fun _ _ => ⟨hk, hkA, hψ⟩)
    (fun x _ => by simp)

/-- An element of the ideal in degree `A` times a form on disjoint slots `B`. -/
theorem idl_mul {A' B : Finset ι} {α f : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y)
    (hf : IsFormOn p B f) (hAB : Disjoint A B) (hA' : A ∪ B = A')
    (hS : ∀ k ∈ S, J k ⊆ A → k ∈ S') (hY : ∀ i, Y' i ≤ Y i) :
    (fun x => α x * f x) ∈ Idl J g S' A' Y' := by
  obtain ⟨ψ, hψ, hα⟩ := h
  subst hA'
  refine idl_of_finset (S.filter (fun k => J k ⊆ A)) id (fun k x => ψ k x * f x)
    (fun k hk => ?_) (fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    refine ⟨hS k h1 h2, h2.trans Finset.subset_union_left, ?_⟩
    refine fo_mul (Finset.disjoint_of_subset_left Finset.sdiff_subset hAB) ?_ (hψ k h1 h2) hf
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, id]
    constructor
    · rintro (⟨h3, h4⟩ | h3)
      · exact ⟨Or.inl h3, h4⟩
      · exact ⟨Or.inr h3, fun h4 => Finset.disjoint_left.1 hAB (h2 h4) h3⟩
    · rintro ⟨h3 | h3, h4⟩
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr h3
  · beta_reduce
    rw [hα x (hx.mono Finset.subset_union_left hY), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [id]; ring

/-- The canonical global form of an element of the ideal. -/
theorem idl_form (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) {α : (∀ i, G i) → ZMod p}
    (h : α ∈ Idl J g S A Y) :
    ∃ β : (∀ i, G i) → ZMod p, IsFormOn p A β ∧ (∀ Z : Bx p G, β ∈ Idl J g S A Z) ∧
      ∀ x, OnS A Y x → α x = β x := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine ⟨fun x => ∑ k ∈ S.filter (fun k => J k ⊆ A), g k x * ψ k x, ?_,
    fun Z => ⟨ψ, hψ, fun x _ => rfl⟩, hα⟩
  refine fo_sum _ _ fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  exact fo_mul Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h2) (hg k h1) (hψ k h1 h2)

end Ideal

section Rel

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S S' : Finset κ} {A : Finset ι}
  {Y Y' : Bx p G}

theorem RelLE.mono {α : (∀ i, G i) → ZMod p} {r r' : ℕ} (h : RelLE J g S A Y α r)
    (hS : S ⊆ S') (hY : ∀ i, Y' i ≤ Y i) (hr : r ≤ r') : RelLE J g S' A Y' α r' := by
  obtain ⟨β, ε, hβ, hε, he⟩ := h
  refine ⟨β, ε, idl_mono (fun k hk _ => ?_) hY hβ, prOn_mono hε hr,
    fun x hx => he x (hx.mono (Finset.Subset.refl _) hY)⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨hS h1, h2⟩

theorem RelLE.congr {α α' : (∀ i, G i) → ZMod p} {r : ℕ} (h : RelLE J g S A Y α r)
    (he : ∀ x, OnS A Y x → α' x = α x) : RelLE J g S A Y α' r := by
  obtain ⟨β, ε, hβ, hε, h1⟩ := h
  exact ⟨β, ε, hβ, hε, fun x hx => (he x hx).trans (h1 x hx)⟩

variable [∀ i, Fintype (G i)]

/-- **[G, Lemma 3.1], last claim.**  Relative rank `≤ r` on the box `K` gives relative rank
`≤ r + ∑_{i ∈ A} codim(K_i ∩ U_i ≤ U_i)` on the box `U`. -/
theorem relLE_lift (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hA : 2 ≤ A.card)
    {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p A α) (U K : Bx p G) {r : ℕ}
    (h : RelLE J g S A K α r) : RelLE J g S A U α (r + ∑ i ∈ A, cdim (U i) (K i)) := by
  classical
  obtain ⟨β, ε, hβ, hε, he⟩ := h
  have hg' : ∀ k ∈ S.filter (fun k => J k ⊂ A), IsFormOn p (J k) (g k) := fun k hk =>
    hg k (Finset.mem_filter.1 hk).1
  obtain ⟨β', hβ'f, hβ'i, hβ'e⟩ := idl_form hg' hβ
  obtain ⟨n, μ, hn, -, hcut⟩ := exists_cut U K
  have hf : IsFormOn p A (fun x => α x - β' x - ε x) := fo_sub (fo_sub hα hβ'f) (prOn_form hε)
  obtain ⟨γ, hγ, hfx⟩ := hcut A _ hf (fun x hx => by
    have hK : OnS A K x := fun i hi => (hx i hi).2
    beta_reduce
    rw [he x hK, hβ'e x hK]; ring)
  refine ⟨β', fun x => ε x + ∑ i ∈ A, ∑ k, μ i (x i) k * γ i k x, hβ'i U, prOn_add hε ?_,
    fun x hx => ?_⟩
  · refine prOn_of_fintype (σ := Σ i : ↥A, Fin (n i.1)) A (fun q => {q.1.1})
      (fun q x => μ q.1.1 (x q.1.1) q.2) (fun q => γ q.1.1 q.2) (fun q => ?_)
      (fun x => (sum_sigma_coe A n (fun i k => μ i (x i) k * γ i k x)).symm) ?_
    · refine ⟨Finset.singleton_subset_iff.2 q.1.2, Finset.singleton_nonempty _, ?_,
        fo_slot q.1.1 (LinearMap.proj q.2 ∘ₗ μ q.1.1), hγ _ q.1.2 _⟩
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      simp at this
      omega
    · rw [card_sigma_coe]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => hn i)
  · have := hfx x hx
    beta_reduce at this ⊢
    rw [← this]; ring

end Rel

section SlopeLemmas

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type} [Fintype κ]
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S S' : Finset κ} {A : Finset ι}
  {U : Bx p G}

/-- **[G, Lemma 3.2(a)]**: a sublist has the slopes of the list. -/
theorem Slope.mono {L : ℝ} (h : Slope J g S A U L) (hS : S' ⊆ S) : Slope J g S' A U L := by
  intro W hW hpos
  obtain ⟨c, hc, hr⟩ := h W (fun c hc k hk => hW c hc k fun hk' => hk ⟨hS hk'.1, hk'.2⟩) hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  refine (hrel.mono hS (fun i => le_rfl) le_rfl).congr fun x _ => ?_
  refine (Finset.sum_subset hS fun k _ hk' => ?_).symm
  rw [hW c hc k fun h => hk' h.1, zero_mul]

theorem Slope.anti {L L' : ℝ} (h : Slope J g S A U L) (hL : L' ≤ L) : Slope J g S A U L' := by
  intro W hW hpos
  obtain ⟨c, hc, hr⟩ := h W hW hpos
  refine ⟨c, hc, fun r hrel => lt_of_le_of_lt ?_ (hr r hrel)⟩
  exact mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)

/-- The form of a label at `A` is a form on `A`. -/
theorem fo_label (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) {c : κ → ZMod p}
    (hc : ∀ k, ¬ (k ∈ S ∧ J k = A) → c k = 0) :
    IsFormOn p A (fun x => ∑ k ∈ S, c k * g k x) := by
  refine fo_sum _ _ fun k hk => ?_
  by_cases hkA : J k = A
  · exact hkA ▸ fo_smul (c k) (hg k hk)
  · refine fo_ext (fo_zero A) fun x => ?_
    rw [hc k fun h => hkA h.2, zero_mul]

variable [∀ i, Fintype (G i)]

/-- **[G, Lemma 3.3] (lost directions).**  If every label of the space `T` at `A` has, on the box
`K`, relative rank `≤ n`, then `L dim T ≤ n + ∑_{i ∈ A} codim(K_i ∩ U_i ≤ U_i)`. -/
theorem lost (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hA : 2 ≤ A.card) {L : ℝ} (hL : 0 ≤ L)
    (hsl : Slope J g S A U L) (K : Bx p G) (T : Submodule (ZMod p) (κ → ZMod p))
    (hT : ∀ c ∈ T, ∀ k, ¬ (k ∈ S ∧ J k = A) → c k = 0) (n : ℕ)
    (h : ∀ c ∈ T, RelLE J g S A K (fun x => ∑ k ∈ S, c k * g k x) n) :
    L * (finrank (ZMod p) T : ℝ) ≤ (n : ℝ) + ∑ i ∈ A, (cdim (U i) (K i) : ℝ) := by
  rcases Nat.eq_zero_or_pos (finrank (ZMod p) T) with h0 | hpos
  · rw [h0]
    have : (0 : ℝ) ≤ ∑ i ∈ A, (cdim (U i) (K i) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [Nat.cast_zero, mul_zero]
    positivity
  · obtain ⟨c, hc, hr⟩ := hsl T hT hpos
    have := hr _ (relLE_lift hg hA (fo_label hg (hT c hc)) U K (h c hc))
    push_cast at this
    exact this.le

end SlopeLemmas

section Tuples

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S S' : Finset κ} {I : Finset ι}
  {Y Y' : Bx p G} {T T' : Finset κ} {P P' : κ → (∀ i, G i) → ZMod p}

theorem trk_of_fintype {σ : Type} [Fintype σ] (C : σ → Finset ι)
    (b : σ → κ → (∀ i, G i) → ZMod p) (γ : σ → (∀ i, G i) → ZMod p)
    (Q : κ → (∀ i, G i) → ZMod p)
    (h : ∀ s, (C s).Nonempty ∧ C s ⊆ Iᶜ ∧ (∀ k, IsFormOn p (Iᶜ \ C s) (b s k)) ∧
      IsFormOn p (C s) (γ s))
    (hQ : ∀ k ∈ T, Q k ∈ Idl J g S Iᶜ Y)
    (hP : ∀ k ∈ T, ∀ x, OnS Iᶜ Y x → P k x = Q k x + ∑ s, b s k x * γ s x) {r : ℕ}
    (hr : Fintype.card σ ≤ r) : TrkLE J g S I Y T P r :=
  ⟨Fintype.card σ, hr, fun j => C ((Fintype.equivFin σ).symm j),
    fun j => b ((Fintype.equivFin σ).symm j), fun j => γ ((Fintype.equivFin σ).symm j), Q,
    fun j => h _, hQ, fun k hk x hx => by
      rw [hP k hk x hx]
      congr 1
      exact (Equiv.sum_comp (Fintype.equivFin σ).symm (fun q => b q k x * γ q x)).symm⟩

theorem TrkLE.mono {r r' : ℕ} (h : TrkLE J g S I Y T P r) (hS : S ⊆ S') (hT : T' ⊆ T)
    (hY : ∀ i, Y' i ≤ Y i) (hr : r ≤ r') : TrkLE J g S' I Y' T' P r' := by
  obtain ⟨r0, h0, C, b, γ, Q, hC, hQ, hP⟩ := h
  exact ⟨r0, h0.trans hr, C, b, γ, Q, hC, fun k hk => idl_mono (fun k hk _ => hS hk) hY
    (hQ k (hT hk)), fun k hk x hx => hP k (hT hk) x (hx.mono (Finset.Subset.refl _) hY)⟩

/-- **[G, Lemma 3.4(a)]**: adding a trivial tuple does not change the tuple rank. -/
theorem TrkLE.congr {r : ℕ} (h : TrkLE J g S I Y T P r)
    (hP' : ∀ k ∈ T, ∃ Q' ∈ Idl J g S Iᶜ Y, ∀ x, OnS Iᶜ Y x → P' k x = P k x + Q' x) :
    TrkLE J g S I Y T P' r := by
  classical
  obtain ⟨r0, h0, C, b, γ, Q, hC, hQ, hP⟩ := h
  have : ∀ k, ∃ Q' : (∀ i, G i) → ZMod p, k ∈ T →
      (Q' ∈ Idl J g S Iᶜ Y ∧ ∀ x, OnS Iᶜ Y x → P' k x = P k x + Q' x) := by
    intro k
    by_cases hk : k ∈ T
    · obtain ⟨Q', h1, h2⟩ := hP' k hk
      exact ⟨Q', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose Q' hQ' using this
  refine ⟨r0, h0, C, b, γ, fun k x => Q k x + Q' k x, hC,
    fun k hk => idl_add (hQ k hk) (hQ' k hk).1, fun k hk x hx => ?_⟩
  rw [(hQ' k hk).2 x hx, hP k hk x hx]; ring

/-- The tuple with all entries in the ideal has tuple rank `0`. -/
theorem trk_zero (hP : ∀ k ∈ T, P k ∈ Idl J g S Iᶜ Y) : TrkLE J g S I Y T P 0 :=
  ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, P, fun s => s.elim0, hP, fun k hk x hx => by simp⟩

variable [∀ i, Fintype (G i)]

/-- **[G, Lemma 3.4(b),(c)], general form.**  Let `ℓ i` be functionals on the slots, and suppose
the tuple has rank `≤ r` on the sub-box `Y ⊓ ker ℓ`.  Then, on `Y`, each `P k` is a trivial entry
plus `r` tuple products plus `∑_{i ∈ I^c} ∑_t ℓ_i(·)_t f_{k,i,t}` with `f_{k,i,t}` forms on
`I^c ∖ {i}`. -/
theorem trk_lift_aux (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hPf : ∀ k ∈ T, IsFormOn p Iᶜ (P k))
    {κ' : ι → Type} [∀ i, Fintype (κ' i)] (ℓ : ∀ i, G i →ₗ[ZMod p] (κ' i → ZMod p))
    (hY' : ∀ i, ∀ y ∈ Y i, ℓ i y = 0 → y ∈ Y' i) {r : ℕ} (h : TrkLE J g S I Y' T P r) :
    ∃ (r' : ℕ) (_ : r' ≤ r) (C : Fin r' → Finset ι) (b : Fin r' → κ → (∀ i, G i) → ZMod p)
      (γ : Fin r' → (∀ i, G i) → ZMod p) (Q : κ → (∀ i, G i) → ZMod p)
      (f : κ → ∀ i, κ' i → (∀ i, G i) → ZMod p),
      (∀ s, (C s).Nonempty ∧ C s ⊆ Iᶜ ∧ (∀ k, IsFormOn p (Iᶜ \ C s) (b s k)) ∧
        IsFormOn p (C s) (γ s)) ∧
      (∀ k ∈ T, Q k ∈ Idl J g S Iᶜ Y) ∧
      (∀ k, ∀ i ∈ Iᶜ, ∀ t, IsFormOn p (Iᶜ \ {i}) (f k i t)) ∧
      ∀ k ∈ T, ∀ x, OnS Iᶜ Y x →
        P k x = Q k x + ∑ s, b s k x * γ s x + ∑ i ∈ Iᶜ, ∑ t, ℓ i (x i) t * f k i t x := by
  classical
  obtain ⟨r0, h0, C, b, γ, Q, hC, hQ, hP⟩ := h
  have hQ' : ∀ k, ∃ β : (∀ i, G i) → ZMod p, k ∈ T → (IsFormOn p Iᶜ β ∧
      (∀ Z : Bx p G, β ∈ Idl J g S Iᶜ Z) ∧ ∀ x, OnS Iᶜ Y' x → Q k x = β x) := by
    intro k
    by_cases hk : k ∈ T
    · obtain ⟨β, h1, h2, h3⟩ := idl_form hg (hQ k hk)
      exact ⟨β, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose β hβ using hQ'
  have hdec : ∀ k, ∃ f : ∀ i, κ' i → (∀ i, G i) → ZMod p,
      (∀ i ∈ Iᶜ, ∀ t, IsFormOn p (Iᶜ \ {i}) (f i t)) ∧ (k ∈ T → ∀ x, OnS Iᶜ Y x →
        P k x - β k x - ∑ s, b s k x * γ s x = ∑ i ∈ Iᶜ, ∑ t, ℓ i (x i) t * f i t x) := by
    intro k
    by_cases hk : k ∈ T
    · have hf : IsFormOn p Iᶜ (fun x => P k x - β k x - ∑ s, b s k x * γ s x) := by
        refine fo_sub (fo_sub (hPf k hk) (hβ k hk).1) (fo_sum _ _ fun s _ => ?_)
        obtain ⟨h1, h2, h3, h4⟩ := hC s
        refine fo_mul Finset.sdiff_disjoint ?_ (h3 k) h4
        rw [Finset.union_comm]
        exact Finset.union_sdiff_of_subset h2
      obtain ⟨f, hf1, hf2⟩ := decomp_box ℓ Y hf (fun x hx => by
        have hx' : OnS Iᶜ Y' x := fun i hi => hY' i _ (hx i hi).1 (hx i hi).2
        beta_reduce
        rw [hP k hk x hx', (hβ k hk).2.2 x hx']; ring)
      exact ⟨f, hf1, fun _ => hf2⟩
    · exact ⟨fun _ _ _ => 0, fun _ _ _ => fo_zero _, fun h => absurd h hk⟩
  choose f hf1 hf2 using hdec
  refine ⟨r0, h0, C, b, γ, β, f, hC, fun k hk => (hβ k hk).2.1 Y, hf1, fun k hk x hx => ?_⟩
  rw [← hf2 k hk x hx]; ring

/-- **[G, Lemma 3.4(b)]**: `trk_Y ≤ trk_{Y'} + ∑_{i ∈ I^c} codim(Y'_i ∩ Y_i ≤ Y_i)`. -/
theorem TrkLE.lift (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hPf : ∀ k ∈ T, IsFormOn p Iᶜ (P k))
    {r : ℕ} (h : TrkLE J g S I Y' T P r) :
    TrkLE J g S I Y T P (r + ∑ i ∈ Iᶜ, cdim (Y i) (Y' i)) := by
  classical
  choose n μ hn hμ using fun i => RanSteps.Three.exists_cutmap (Y i) (Y' i)
  obtain ⟨r0, h0, C, b, γ, Q, f, hC, hQ, hf, hP⟩ := trk_lift_aux hg hPf μ hμ h
  refine trk_of_fintype (σ := Fin r0 ⊕ (Σ i : ↥(Iᶜ : Finset ι), Fin (n i.1)))
    (Sum.elim C fun q => {q.1.1})
    (Sum.elim b fun q k => f k q.1.1 q.2)
    (Sum.elim γ fun q x => μ q.1.1 (x q.1.1) q.2) Q ?_ hQ (fun k hk x hx => ?_) ?_
  · rintro (s | q)
    · exact hC s
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.2 q.1.2,
        fun k => hf k _ q.1.2 _,
        fo_slot q.1.1 ((LinearMap.proj q.2 : (Fin (n q.1.1) → ZMod p) →ₗ[ZMod p] ZMod p) ∘ₗ
          μ q.1.1)⟩
  · rw [hP k hk x hx, Fintype.sum_sum_type, add_assoc]
    congr 2
    simp only [Sum.elim_inr]
    rw [sum_sigma_coe Iᶜ n (fun i t => f k i t x * μ i (x i) t)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => mul_comm _ _
  · rw [Fintype.card_sum, Fintype.card_fin, card_sigma_coe]
    have : ∑ i ∈ Iᶜ, n i = ∑ i ∈ Iᶜ, cdim (Y i) (Y' i) := Finset.sum_congr rfl fun i _ => hn i
    omega

end Tuples

end RestrictedKAP.PIT.Gen14
