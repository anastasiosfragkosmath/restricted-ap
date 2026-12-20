module

public import RestrictedKAP.PIT.GenThm14Elem

/-!
# Theorem 1.4 at general arity: the statement `M_m(d, h)` and peeling

Reference: [G] = `thm14_general.tex`.

* `MAt p ι m h C ϑ` : the statement `M_m(d, h)` of [G, Definition 3.5] on the slots `ι`
  (`d = |ι|`), with constant `C` and threshold `ϑ`, in the language of `GenThm14Elem.lean`:
  unary-free active list `S` with supports of size in `[2, m]` on a box `U`, slopes
  `≥ Lsl A ≥ ϑ` on `U`, a box `Y ≤ U`, a relation `∑_{k ∈ S} g_k a_k = E` on `Y`, `pr E ≤ w`,
  and `h` an upper bound for the marked degrees.  (The hypothesis that a marked generator of
  degree `h` exists is not needed: without it the conclusion is empty.)
* `PeelAt p ι m C ϑ` : the conclusion of [G, Proposition 5.2] (all tuples at once).
* `peel` : [G, Proposition 5.2].  The induction is on the number of supports of the list (at most
  `2^d`), which is equivalent to the order of the pairs `(j, h')` used in [G].

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim)

/-- `σ(B) = ∑ 1 / L_A` over the supports `A`, `|A| ≥ 2`, carrying active generators. -/
def sig {ι κ : Type} [DecidableEq ι] (J : κ → Finset ι) (S : Finset κ) (Lsl : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ (S.image J).filter (fun A => 2 ≤ A.card), 1 / Lsl A

theorem sig_nonneg {ι κ : Type} [DecidableEq ι] (J : κ → Finset ι) (S : Finset κ)
    {Lsl : Finset ι → ℝ} (h : ∀ A, 0 ≤ Lsl A) : 0 ≤ sig J S Lsl :=
  Finset.sum_nonneg fun A _ => div_nonneg zero_le_one (h A)

theorem sig_mono {ι κ : Type} [DecidableEq ι] (J : κ → Finset ι) {S S' : Finset κ}
    (hS : S' ⊆ S) {Lsl : Finset ι → ℝ} (h : ∀ A, 0 ≤ Lsl A) : sig J S' Lsl ≤ sig J S Lsl :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.image_subset_image hS))
    fun A _ _ => div_nonneg zero_le_one (h A)

/-- **`M_m(d, h)`** on the slots `ι`, with constant `C` and threshold `ϑ`
([G, Theorem 2.2, Definition 3.5]). -/
def MAt (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (m h : ℕ) (C ϑ : ℝ) :
    Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (U Y : Bx p G) (Lsl : Finset ι → ℝ) (j : ι) (a : κ → (∀ i, G i) → ZMod p)
    (E : (∀ i, G i) → ZMod p) (w : ℕ),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, 2 ≤ (J k).card ∧ (J k).card ≤ m) →
    (∀ A, ϑ ≤ Lsl A) → (∀ A, 2 ≤ A.card → Slope J g S A U (Lsl A)) → (∀ i, Y i ≤ U i) →
    (∀ k ∈ S, j ∈ J k → (J k).card ≤ h) → (∀ k ∈ S, IsFormOn p (J k)ᶜ (a k)) →
    PartitionRankLE p E w → (∀ x, OnS Finset.univ Y x → ∑ k ∈ S, g k x * a k x = E x) →
    ∃ r : Finset ι → ℕ,
      (∀ I, j ∈ I → I.card = h → TrkLE J g S I Y (S.filter fun k => J k = I) a (r I)) ∧
      ((∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, r I : ℕ) : ℝ) ≤
        C * (w + (∑ i, cdim (U i) (Y i) : ℕ) * sig J S Lsl)

/-- **The conclusion of [G, Proposition 5.2]** (all tuples at once), constant `C`, threshold
`ϑ`. -/
def PeelAt (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (C ϑ : ℝ) :
    Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (U Y : Bx p G) (Lsl : Finset ι → ℝ) (a : κ → (∀ i, G i) → ZMod p)
    (E : (∀ i, G i) → ZMod p) (w : ℕ),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, 2 ≤ (J k).card ∧ (J k).card ≤ m) →
    (∀ A, ϑ ≤ Lsl A) → (∀ A, 2 ≤ A.card → Slope J g S A U (Lsl A)) → (∀ i, Y i ≤ U i) →
    (∀ k ∈ S, IsFormOn p (J k)ᶜ (a k)) →
    PartitionRankLE p E w → (∀ x, OnS Finset.univ Y x → ∑ k ∈ S, g k x * a k x = E x) →
    ∃ r : Finset ι → ℕ,
      (∀ I, TrkLE J g S I Y (S.filter fun k => J k = I) a (r I)) ∧
      ((∑ I ∈ S.image J, r I : ℕ) : ℝ) ≤
        C * (w + (∑ i, cdim (U i) (Y i) : ℕ) * sig J S Lsl)

section Peel

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The inductive form of peeling: lists with at most `n` supports. -/
theorem peel_aux {m : ℕ} {C ϑ : ℝ} (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ)
    (hM : ∀ h, 2 ≤ h → h ≤ m → MAt p ι m h C ϑ) (n : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)]
      (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
      (U Y : Bx p G) (Lsl : Finset ι → ℝ) (a : κ → (∀ i, G i) → ZMod p)
      (E : (∀ i, G i) → ZMod p) (w : ℕ), (S.image J).card ≤ n →
      (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, 2 ≤ (J k).card ∧ (J k).card ≤ m) →
      (∀ A, ϑ ≤ Lsl A) → (∀ A, 2 ≤ A.card → Slope J g S A U (Lsl A)) → (∀ i, Y i ≤ U i) →
      (∀ k ∈ S, IsFormOn p (J k)ᶜ (a k)) →
      PartitionRankLE p E w → (∀ x, OnS Finset.univ Y x → ∑ k ∈ S, g k x * a k x = E x) →
      ∃ r : Finset ι → ℕ,
        (∀ I, TrkLE J g S I Y (S.filter fun k => J k = I) a (r I)) ∧
        ((∑ I ∈ S.image J, r I : ℕ) : ℝ) ≤
          C' * (w + (∑ i, cdim (U i) (Y i) : ℕ) * sig J S Lsl) := by
  classical
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro G _ _ _ κ _ J g S U Y Lsl a E w hn hg hsz hL hsl hYU ha hE hrel
    have hS : S = ∅ := by
      have : S.image J = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
      exact Finset.image_eq_empty.1 this
    subst hS
    exact ⟨fun _ => 0, fun I => trk_zero (by simp), by simp⟩
  | succ n ih =>
    obtain ⟨Cn, hCn, ihn⟩ := ih
    refine ⟨C + Cn * (1 + C), by positivity, ?_⟩
    intro G _ _ _ κ _ J g S U Y Lsl a E w hn hg hsz hL hsl hYU ha hE hrel
    have hL0 : ∀ A, 0 ≤ Lsl A := fun A => hϑ.trans (hL A)
    rcases S.eq_empty_or_nonempty with hS | hSne
    · subst hS
      refine ⟨fun _ => 0, fun I => trk_zero (by simp), ?_⟩
      have := sig_nonneg J (∅ : Finset κ) hL0
      simp only [Finset.image_empty, Finset.sum_empty, Nat.cast_zero]
      positivity
    -- a generator of maximal degree, and a slot of its support
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image S (fun k => (J k).card) hSne
    set h := (J k₀).card with hh
    obtain ⟨j, hj⟩ : (J k₀).Nonempty := Finset.card_pos.1 (by have := (hsz k₀ hk₀).1; omega)
    obtain ⟨r₁, hr₁, hN₁⟩ := hM h (hsz k₀ hk₀).1 (hsz k₀ hk₀).2 G κ J g S U Y Lsl j a E w hg hsz
      hL hsl hYU (fun k hk _ => hmax k hk) ha hE hrel
    set H := S.filter (fun k => j ∈ J k ∧ (J k).card = h) with hH
    set S' := S.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) with hS'
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    have hHS : H ⊆ S := Finset.filter_subset _ _
    -- the presentations of the tuples of `H`
    have hdata : ∀ I : Finset ι, ∃ (r' : ℕ) (Cc : Fin r' → Finset ι)
        (b : Fin r' → κ → (∀ i, G i) → ZMod p) (γ : Fin r' → (∀ i, G i) → ZMod p)
        (ψ : κ → κ → (∀ i, G i) → ZMod p), j ∈ I → I.card = h →
        (r' ≤ r₁ I ∧
        (∀ s, (Cc s).Nonempty ∧ Cc s ⊆ Iᶜ ∧ (∀ k, IsFormOn p (Iᶜ \ Cc s) (b s k)) ∧
          IsFormOn p (Cc s) (γ s)) ∧
        ∀ k ∈ S, J k = I → (∀ l ∈ S, J l ⊆ Iᶜ → IsFormOn p (Iᶜ \ J l) (ψ k l)) ∧
          ∀ x, OnS Iᶜ Y x → a k x = ∑ l ∈ S.filter (fun l => J l ⊆ Iᶜ), g l x * ψ k l x +
            ∑ s, b s k x * γ s x) := by
      intro I
      by_cases hI : j ∈ I ∧ I.card = h
      · obtain ⟨r', hr', Cc, b, γ, Q, hCc, hQ, hP⟩ := hr₁ I hI.1 hI.2
        have : ∀ k, ∃ ψk : κ → (∀ i, G i) → ZMod p, k ∈ S → J k = I →
            ((∀ l ∈ S, J l ⊆ Iᶜ → IsFormOn p (Iᶜ \ J l) (ψk l)) ∧
            ∀ x, OnS Iᶜ Y x → Q k x = ∑ l ∈ S.filter (fun l => J l ⊆ Iᶜ), g l x * ψk l x) := by
          intro k
          by_cases hk : k ∈ S ∧ J k = I
          · obtain ⟨ψk, h1, h2⟩ := hQ k (Finset.mem_filter.2 hk)
            exact ⟨ψk, fun _ _ => ⟨h1, h2⟩⟩
          · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
        choose ψ hψ using this
        refine ⟨r', Cc, b, γ, ψ, fun _ _ => ⟨hr', hCc, fun k hk hkI => ⟨(hψ k hk hkI).1,
          fun x hx => ?_⟩⟩⟩
        rw [hP k (Finset.mem_filter.2 ⟨hk, hkI⟩) x hx, (hψ k hk hkI).2 x hx]
      · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ _ => 0,
          fun h1 h2 => absurd ⟨h1, h2⟩ hI⟩
    choose r' Cc b γ ψ hdat using hdata
    have hHmem : ∀ k, k ∈ H ↔ k ∈ S ∧ j ∈ J k ∧ (J k).card = h := fun k => Finset.mem_filter
    have hS'mem : ∀ k, k ∈ S' ↔ k ∈ S ∧ ¬ (j ∈ J k ∧ (J k).card = h) := fun k =>
      Finset.mem_filter
    have hdatk : ∀ k ∈ H, r' (J k) ≤ r₁ (J k) ∧
        (∀ s, (Cc (J k) s).Nonempty ∧ Cc (J k) s ⊆ (J k)ᶜ ∧
          (∀ k', IsFormOn p ((J k)ᶜ \ Cc (J k) s) (b (J k) s k')) ∧
          IsFormOn p (Cc (J k) s) (γ (J k) s)) ∧
        (∀ l ∈ S, J l ⊆ (J k)ᶜ → IsFormOn p ((J k)ᶜ \ J l) (ψ (J k) k l)) ∧
        ∀ x, OnS (J k)ᶜ Y x → a k x =
          ∑ l ∈ S.filter (fun l => J l ⊆ (J k)ᶜ), g l x * ψ (J k) k l x +
            ∑ s, b (J k) s k x * γ (J k) s x := by
      intro k hk
      obtain ⟨h1, h2, h3⟩ := (hHmem k).1 hk
      obtain ⟨h4, h5, h6⟩ := hdat (J k) h2 h3
      exact ⟨h4, h5, h6 k h1 rfl⟩
    -- generators below a member of `H` are not in `H`
    have hlow : ∀ k ∈ H, ∀ l ∈ S, J l ⊆ (J k)ᶜ → l ∈ S' := by
      intro k hk l hl hlk
      refine (hS'mem l).2 ⟨hl, fun h1 => ?_⟩
      have := hlk h1.1
      rw [Finset.mem_compl] at this
      exact this ((hHmem k).1 hk).2.1
    -- the new coefficients and the new error
    set a' : κ → (∀ i, G i) → ZMod p := fun l x =>
      a l x + ∑ k ∈ H.filter (fun k => J l ⊆ (J k)ᶜ), g k x * ψ (J k) k l x with ha'
    set PP : (∀ i, G i) → ZMod p := fun x => ∑ I ∈ H.image J, ∑ s : Fin (r' I),
      γ I s x * ∑ k ∈ H.filter (fun k => J k = I), g k x * b I s k x with hPP
    set N' := ∑ I ∈ H.image J, r' I with hN'
    have hcompl : ∀ k l : κ, J l ⊆ (J k)ᶜ → J k ∪ ((J k)ᶜ \ J l) = (J l)ᶜ := by
      intro k l hlk
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · intro h2
          have := hlk h2
          rw [Finset.mem_compl] at this
          exact this h1
        · exact h2
      · intro h1
        by_cases h2 : i ∈ J k
        · exact Or.inl h2
        · exact Or.inr ⟨h2, h1⟩
    have ha'f : ∀ l ∈ S', IsFormOn p (J l)ᶜ (a' l) := by
      intro l hl
      refine fo_add (ha l (hS'S hl)) (fo_sum _ _ fun k hk => ?_)
      obtain ⟨hkH, hlk⟩ := Finset.mem_filter.1 hk
      exact fo_mul (Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_compl_right) (hcompl k l hlk) (hg k (hHS hkH))
        ((hdatk k hkH).2.2.1 l (hS'S hl) hlk)
    have hPPr : PartitionRankOnLE p Finset.univ PP N' := by
      refine prOn_of_fintype (σ := Σ I : ↥(H.image J), Fin (r' I.1)) Finset.univ
        (fun q => Cc q.1.1 q.2) (fun q => γ q.1.1 q.2)
        (fun q x => ∑ k ∈ H.filter (fun k => J k = q.1.1), g k x * b q.1.1 q.2 k x)
        (fun q => ?_) (fun x => (sum_sigma_coe (H.image J) r' (fun I s =>
          γ I s x * ∑ k ∈ H.filter (fun k => J k = I), g k x * b I s k x)).symm)
        (le_of_eq (card_sigma_coe _ _))
      obtain ⟨k, hk, hkI⟩ := Finset.mem_image.1 q.1.2
      obtain ⟨h1, h2, h3, h4⟩ := hdatk k hk
      rw [hkI] at h2 h3 h4
      obtain ⟨h5, h6, h7, h8⟩ := h2 q.2
      have hjI : j ∈ q.1.1 := hkI ▸ ((hHmem k).1 hk).2.1
      refine ⟨Finset.subset_univ _, h5, ⟨j, ?_⟩, h8, fo_sum _ _ fun k' hk' => ?_⟩
      · refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h9 => ?_⟩
        have := h6 h9
        rw [Finset.mem_compl] at this
        exact this hjI
      · obtain ⟨hk'H, hk'I⟩ := Finset.mem_filter.1 hk'
        have hdj : Disjoint (J k') ((q.1.1 : Finset ι)ᶜ \ Cc q.1.1 q.2) := by
          rw [hk'I]
          exact Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_compl_right
        refine fo_mul hdj ?_ (hg k' (hHS hk'H)) (h7 k')
        rw [hk'I]
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_univ,
          true_and]
        constructor
        · rintro (h9 | ⟨h9, h10⟩)
          · intro h10
            have := h6 h10
            rw [Finset.mem_compl] at this
            exact this h9
          · exact h10
        · intro h9
          by_cases h10 : i ∈ q.1.1
          · exact Or.inl h10
          · exact Or.inr ⟨h10, h9⟩
    have hE' : PartitionRankLE p (fun x => E x + - PP x) (w + N') :=
      (partitionRankOnLE_univ_iff _ _).1
        (prOn_add ((partitionRankOnLE_univ_iff _ _).2 hE) (prOn_neg hPPr))
    -- the new relation
    have hrel' : ∀ x, OnS Finset.univ Y x → ∑ l ∈ S', g l x * a' l x = E x + - PP x := by
      intro x hx
      have hxI : ∀ I : Finset ι, OnS I Y x := fun I i _ => hx i (Finset.mem_univ i)
      have h0 : ∑ k ∈ H, g k x * a k x + ∑ k ∈ S', g k x * a k x = E x := by
        rw [← hrel x hx]
        exact Finset.sum_filter_add_sum_filter_not S _ _
      have hA : ∑ k ∈ H, g k x * a k x =
          ∑ k ∈ H, g k x * ∑ l ∈ S.filter (fun l => J l ⊆ (J k)ᶜ), g l x * ψ (J k) k l x +
          ∑ k ∈ H, g k x * ∑ s, b (J k) s k x * γ (J k) s x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(hdatk k hk).2.2.2 x (hxI _)]; ring
      have hB : ∑ k ∈ H, g k x * ∑ l ∈ S.filter (fun l => J l ⊆ (J k)ᶜ), g l x * ψ (J k) k l x =
          ∑ l ∈ S', g l x * ∑ k ∈ H.filter (fun k => J l ⊆ (J k)ᶜ), g k x * ψ (J k) k l x := by
        have e1 : ∀ k ∈ H, g k x * ∑ l ∈ S.filter (fun l => J l ⊆ (J k)ᶜ),
            g l x * ψ (J k) k l x =
            ∑ l ∈ S', if J l ⊆ (J k)ᶜ then g k x * (g l x * ψ (J k) k l x) else 0 := by
          intro k hk
          have : S.filter (fun l => J l ⊆ (J k)ᶜ) = S'.filter (fun l => J l ⊆ (J k)ᶜ) := by
            ext l
            simp only [Finset.mem_filter]
            exact ⟨fun h1 => ⟨hlow k hk l h1.1 h1.2, h1.2⟩, fun h1 => ⟨hS'S h1.1, h1.2⟩⟩
          rw [this, Finset.mul_sum, Finset.sum_filter]
        have e2 : ∀ l ∈ S', g l x * ∑ k ∈ H.filter (fun k => J l ⊆ (J k)ᶜ),
            g k x * ψ (J k) k l x =
            ∑ k ∈ H, if J l ⊆ (J k)ᶜ then g k x * (g l x * ψ (J k) k l x) else 0 := by
          intro l hl
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_comm]
      have hC' : ∑ k ∈ H, g k x * ∑ s, b (J k) s k x * γ (J k) s x = PP x := by
        rw [hPP]
        beta_reduce
        rw [← Finset.sum_fiberwise_of_maps_to (g := J) (t := H.image J)
          (fun k hk => Finset.mem_image_of_mem J hk)]
        refine Finset.sum_congr rfl fun I _ => ?_
        have : ∑ k ∈ H.filter (fun k => J k = I), g k x * ∑ s, b (J k) s k x * γ (J k) s x =
            ∑ k ∈ H.filter (fun k => J k = I), ∑ s, γ I s x * (g k x * b I s k x) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hk
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [this, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
      have hgoal : ∑ l ∈ S', g l x * a' l x = ∑ l ∈ S', g l x * a l x +
          ∑ l ∈ S', g l x * ∑ k ∈ H.filter (fun k => J l ⊆ (J k)ᶜ), g k x * ψ (J k) k l x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [ha']; ring
      rw [hgoal]
      linear_combination h0 - hA - hB - hC'
    -- induction hypothesis for the list without `H`
    have hcard : (S'.image J).card ≤ n := by
      have hss : S'.image J ⊂ S.image J := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.image_subset_image hS'S, fun heq => ?_⟩
        have : J k₀ ∈ S'.image J := heq ▸ Finset.mem_image_of_mem J hk₀
        obtain ⟨l, hl, hlk⟩ := Finset.mem_image.1 this
        exact ((hS'mem l).1 hl).2 ⟨hlk ▸ hj, by rw [hlk]⟩
      have := Finset.card_lt_card hss
      omega
    obtain ⟨r₂, hr₂, hN₂⟩ := ihn G κ J g S' U Y Lsl a' (fun x => E x + - PP x) (w + N') hcard
      (fun k hk => hg k (hS'S hk)) (fun k hk => hsz k (hS'S hk)) hL
      (fun A hA => (hsl A hA).mono hS'S) hYU ha'f hE' hrel'
    refine ⟨fun I => if j ∈ I ∧ I.card = h then r₁ I else r₂ I, fun I => ?_, ?_⟩
    · by_cases hI : j ∈ I ∧ I.card = h
      · simp only [hI, and_self, if_true]
        exact hr₁ I hI.1 hI.2
      · simp only [hI, if_false]
        have hT : S.filter (fun k => J k = I) ⊆ S'.filter (fun k => J k = I) := by
          intro k hk
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
          exact Finset.mem_filter.2 ⟨(hS'mem k).2 ⟨h1, h2 ▸ hI⟩, h2⟩
        refine ((hr₂ I).mono hS'S hT (fun i => le_rfl) le_rfl).congr fun l hl => ?_
        obtain ⟨hlS, hlI⟩ := Finset.mem_filter.1 hl
        refine ⟨fun x => ∑ k ∈ H.filter (fun k => J l ⊆ (J k)ᶜ), g k x * (- ψ (J k) k l x),
          idl_sum _ _ fun k hk => ?_, fun x _ => ?_⟩
        · obtain ⟨hkH, hlk⟩ := Finset.mem_filter.1 hk
          have hkI : J k ⊆ Iᶜ := by
            intro i hi
            rw [Finset.mem_compl, ← hlI]
            intro h2
            have := hlk h2
            rw [Finset.mem_compl] at this
            exact this hi
          refine idl_term (hHS hkH) hkI (fo_neg (fo_congr ?_ ((hdatk k hkH).2.2.1 l hlS hlk)))
          rw [← hlI]
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_compl]
          tauto
        · rw [ha']
          simp only [mul_neg, Finset.sum_neg_distrib]
          ring
    · -- the count
      have hdisj : Disjoint (H.image J) (S'.image J) := by
        rw [Finset.disjoint_left]
        intro I h1 h2
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨l, hl, hlk⟩ := Finset.mem_image.1 h2
        exact ((hS'mem l).1 hl).2 (hlk ▸ ((hHmem k).1 hk).2)
      have hunion : S.image J = H.image J ∪ S'.image J := by
        rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
      have e1 : ∑ I ∈ H.image J, (if j ∈ I ∧ I.card = h then r₁ I else r₂ I) =
          ∑ I ∈ H.image J, r₁ I := by
        refine Finset.sum_congr rfl fun I hI => ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hI
        rw [if_pos ((hHmem k).1 hk).2]
      have e2 : ∑ I ∈ S'.image J, (if j ∈ I ∧ I.card = h then r₁ I else r₂ I) =
          ∑ I ∈ S'.image J, r₂ I := by
        refine Finset.sum_congr rfl fun I hI => ?_
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hI
        rw [if_neg ((hS'mem l).1 hl).2]
      rw [hunion, Finset.sum_union hdisj, e1, e2]
      have hN'le : N' ≤ ∑ I ∈ H.image J, r₁ I := by
        refine Finset.sum_le_sum fun I hI => ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hI
        exact (hdatk k hk).1
      have hsig := sig_mono J hS'S hL0
      have hsig0 := sig_nonneg J S' hL0
      set c : ℝ := ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) with hc
      have hc0 : 0 ≤ c := Nat.cast_nonneg _
      set X : ℝ := (w : ℝ) + c * sig J S Lsl with hX
      have hX0 : 0 ≤ X := by
        have := sig_nonneg J S hL0
        positivity
      have h1 : ((∑ I ∈ H.image J, r₁ I : ℕ) : ℝ) ≤ C * X := hN₁
      have h2 : ((∑ I ∈ S'.image J, r₂ I : ℕ) : ℝ) ≤
          Cn * (((w + N' : ℕ) : ℝ) + c * sig J S' Lsl) := hN₂
      have h3 : ((N' : ℕ) : ℝ) ≤ C * X := le_trans (by exact_mod_cast hN'le) h1
      have h4 : c * sig J S' Lsl ≤ c * sig J S Lsl := mul_le_mul_of_nonneg_left hsig hc0
      push_cast at h1 h2 h3 ⊢
      have h5 : Cn * ((w : ℝ) + (N' : ℝ) + c * sig J S' Lsl) ≤ Cn * (X + C * X) :=
        mul_le_mul_of_nonneg_left (by rw [hX]; linarith) hCn
      linarith

/-- **[G, Proposition 5.2] (peeling).**  `M_m(d, h')` for all `2 ≤ h' ≤ m` (with common constant
and threshold) gives all tuple ranks at once. -/
theorem peel {m : ℕ} {C ϑ : ℝ} (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ)
    (hM : ∀ h, 2 ≤ h → h ≤ m → MAt p ι m h C ϑ) : ∃ C' : ℝ, 0 ≤ C' ∧ PeelAt p ι m C' ϑ := by
  classical
  obtain ⟨C', hC', h⟩ := peel_aux hC hϑ hM (Fintype.card (Finset ι))
  refine ⟨C', hC', ?_⟩
  intro G _ _ _ κ _ J g S U Y Lsl a E w
  exact h G κ J g S U Y Lsl a E w (Finset.card_le_univ _)

end Peel

end RestrictedKAP.PIT.Gen14
