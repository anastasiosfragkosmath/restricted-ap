module

public import RestrictedAPInverse.LowCodim.Averaging

/-!
# [LukaLowCodim] Lemma `denseColumnsLemma`
Lemma `denseColumnsLemma` (`arXiv:2512.14529v1/ml-vars.tex` L231-L242), assembled from `convvar`,
`slice_averaging`, `parameter_choice` and `claim_fibre_density`, with the arity-`k` theorem as hypothesis (`WeakInv`).

* `WeakInv K n`: Theorem `weakinverse` for arity `n` with constant `K`, in the zero-set form of the source (L197) and
  with the variety given as the zero set of a finite set of forms on subsets of the coordinate set `S` (`|S| = n`), the
  other coordinates being inert. The density hypothesis is `|V ∩ Ω| ≥ c|Ω|` with `Ω = slab S x₀` (`G_S`); the
  conclusion is a homogeneous variety in `V` of codimension at most `K(log_p c⁻¹ + 1)`. `K` is chosen before `p` and the
  spaces.
* `denseColumns`: **codimension `K(log_p c⁻¹ + 2)` instead of the printed `K(log_p c⁻¹ + 1)`** (the source's proof of
  `denseColumnsLemma` does not give the printed bound: it applies the arity-`k` theorem to a slice of density `≥ c/2`, which gives
  `K(log_p(2/c) + 1) ≤ K(log_p c⁻¹ + 2)`; `+1` is not derivable without enlarging `K`). The fibre bound is
  `|V_x| ≥ cDense^{2^k} |G_{i₀}|` with `cDense = 2^{-2k-1} p^{-2kK} c^{kK+1}` (the `c'` of the proof and `c'^{2^k}` of
  the claim), valid for `x ∈ W` in the slab; it is `(c/p)^{O(1)}` with the exponent depending on `k` and `K`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v

namespace RestrictedAPInverse.LowCodim

open Classical in
/-- **Theorem `weakinverse` for arity `n` with constant `K`** ([LukaLowCodim] L197), in the form used by the induction:
for every prime `p`, spaces `G` over `F_p` (indexed by `ι`), set `S` of `n` active coordinates, base point `x₀` and
variety `V = zeroOf Ψ` defined by forms on subsets of `S`, with `|V ∩ G_S| ≥ c|G_S|` (`G_S = slab S x₀`), there is a
homogeneous variety `zeroOf Φ ⊆ V` (`Φ` a system on `S`) with at most `K(log_p c⁻¹ + 1)` forms. -/
def WeakInv (ι : Type v) [DecidableEq ι] [Fintype ι] (K n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (S : Finset ι), S.card = n → ∀ (x₀ : ∀ i, G i) (Ψ : Set ((∀ i, G i) → ZMod p)),
    IsFormSet p S Ψ → ∀ c : ℝ, 0 < c →
    c * (Rank.slab S x₀).card ≤ ((Rank.slab S x₀).filter (· ∈ zeroOf Ψ)).card →
    ∃ Φ : Set ((∀ i, G i) → ZMod p), IsSys p S Φ ∧ (Φ.ncard : ℝ) ≤ K * (Real.logb p c⁻¹ + 1) ∧
      zeroOf Φ ⊆ zeroOf Ψ

section Slice

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

/-- The slice of a set of functions at `w_i = t`: `f ↦ (w ↦ f(w[i := t]))`. Its zero set is the slice
`{w : w[i := t] ∈ zeroOf Ψ}` of the variety, a variety in the other coordinates (L234, "a slice of a multilinear variety
is a multilinear variety"). -/
def sliceSet (i : ι) (t : G i) (Ψ : Set ((∀ i, G i) → ZMod p)) : Set ((∀ i, G i) → ZMod p) :=
  (fun f => fun w => f (Function.update w i t)) '' Ψ

lemma mem_zeroOf_sliceSet {i : ι} {t : G i} {Ψ : Set ((∀ i, G i) → ZMod p)} {w : ∀ i, G i} :
    w ∈ zeroOf (sliceSet i t Ψ) ↔ Function.update w i t ∈ zeroOf Ψ := by
  simp only [mem_zeroOf, sliceSet, Set.forall_mem_image]

lemma IsFormSet.sliceSet {S' : Finset ι} {i : ι} (_hi : i ∉ S') {Ψ : Set ((∀ i, G i) → ZMod p)}
    (h : IsFormSet p (insert i S') Ψ) (t : G i) : IsFormSet p S' (sliceSet i t Ψ) := by
  refine ⟨h.1.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨I, hI, hfI⟩ := h.2 f hf
  refine ⟨I.erase i, ?_, Rank.isFormOn_slice hfI i t⟩
  intro j hj
  obtain ⟨hji, hjI⟩ := Finset.mem_erase.1 hj
  have := hI hjI
  rw [Finset.mem_insert] at this
  exact this.resolve_left hji

lemma ncard_sliceSet_le {i : ι} (t : G i) {Ψ : Set ((∀ i, G i) → ZMod p)} (h : Ψ.Finite) :
    (sliceSet i t Ψ).ncard ≤ Ψ.ncard := Set.ncard_image_le h

end Slice

section DenseColumns

variable {ι : Type v} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
lemma slab_eq_of_mem {G : ι → Type*} [∀ i, Fintype (G i)] [Fintype ι] {S : Finset ι} {x₀ x : ∀ i, G i}
    (hx : x ∈ Rank.slab S x₀) : Rank.slab S x = Rank.slab S x₀ := by
  ext y
  rw [Rank.mem_slab, Rank.mem_slab]
  rw [Rank.mem_slab] at hx
  exact forall_congr' fun i => forall_congr' fun hi => by rw [hx i hi]

open Classical in
/-- **`LowCodim.denseColumnsLemma`** ([LukaLowCodim] L231-L242), for `k = |S'| ≥ 1` coordinates `S'` and the extra
coordinate `i₀`; see the module docstring for the deviation `+2` and the form of the fibre bound. -/
theorem denseColumns {K k : ℕ} (hIH : WeakInv.{u, v} ι K k) {p : ℕ} [Fact p.Prime] {G : ι → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (S' : Finset ι) (hS' : S'.card = k) (hk : 1 ≤ k) (i₀ : ι) (hi₀ : i₀ ∉ S') (x₀ : ∀ i, G i)
    (Ψ : Set ((∀ i, G i) → ZMod p)) (hΨ : IsFormSet p (insert i₀ S') Ψ) {c : ℝ} (hc : 0 < c)
    (hV : c * (Rank.slab (insert i₀ S') x₀).card ≤
      ((Rank.slab (insert i₀ S') x₀).filter (· ∈ zeroOf Ψ)).card) :
    ∃ Φ : Set ((∀ i, G i) → ZMod p), IsSys p S' Φ ∧ (Φ.ncard : ℝ) ≤ K * (Real.logb p c⁻¹ + 2) ∧
      ∀ w ∈ Rank.slab (insert i₀ S') x₀, w ∈ zeroOf Φ →
        cDense p k K c ^ (2 ^ k) * Fintype.card (G i₀) ≤ ((fibre i₀ (zeroOf Ψ) w).card : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp2
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hOmpos : (0 : ℝ) < (Rank.slab (insert i₀ S') x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hc1 : c ≤ 1 := by
    by_contra h
    push Not at h
    have : ((Rank.slab (insert i₀ S') x₀).filter (· ∈ zeroOf Ψ)).card ≤ (Rank.slab (insert i₀ S') x₀).card :=
      Finset.card_filter_le _ _
    have h2 : ((Rank.slab (insert i₀ S') x₀).filter (· ∈ zeroOf Ψ)).card ≤
        ((Rank.slab (insert i₀ S') x₀).card : ℝ) := by exact_mod_cast this
    nlinarith
  set c' := cDense p k K c with hc'def
  have hc'pos : 0 < c' := cDense_pos hppos k K hc
  have hc'1 : c' ≤ 1 := cDense_le_one hppos k K hc hc1
  obtain ⟨t, ht1, ht2⟩ := slice_averaging i₀ S' hi₀ x₀ (zeroOf Ψ) hc hc'pos hV
  -- the arity-`k` theorem for the slice `U = V_{x_{k+1}}`
  have hUset : IsFormSet p S' (sliceSet i₀ t Ψ) := hΨ.sliceSet hi₀ t
  have hdens : (c / 2) * (Rank.slab S' x₀).card ≤
      ((Rank.slab S' x₀).filter (· ∈ zeroOf (sliceSet i₀ t Ψ))).card := by
    simp only [mem_zeroOf_sliceSet]
    exact ht1
  obtain ⟨Φ, hΦ, hΦr, hΦsub⟩ := hIH p G S' hS' x₀ (sliceSet i₀ t Ψ) hUset (c / 2) (by positivity) hdens
  have hlogb : Real.logb p (c / 2)⁻¹ ≤ Real.logb p c⁻¹ + 1 := by
    have : (c / 2)⁻¹ = 2 * c⁻¹ := by field_simp
    rw [this, Real.logb_mul (by norm_num) (inv_ne_zero hc.ne')]
    have h2 : Real.logb p 2 ≤ 1 := by
      calc Real.logb p 2 ≤ Real.logb p p := Real.logb_le_logb_of_le hp1 (by norm_num) (by exact_mod_cast hp2)
        _ = 1 := Real.logb_self_eq_one hp1
    linarith
  have hΦr' : (Φ.ncard : ℝ) ≤ K * (Real.logb p c⁻¹ + 2) := by
    refine hΦr.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  refine ⟨Φ, hΦ, hΦr', ?_⟩
  -- the fibre bound at the points of `Ω'`
  set l : List ι := S'.toList with hl
  have hlnd : l.Nodup := Finset.nodup_toList S'
  have hlf : l.toFinset = S' := Finset.toList_toFinset S'
  have hlen : l.length = k := by rw [hl, Finset.length_toList, hS']
  have hne : l ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hi₀l : i₀ ∉ l := fun h => hi₀ (by rw [← hlf]; exact List.mem_toFinset.2 h)
  have key : ∀ x ∈ Rank.slab S' x₀, x ∈ zeroOf Φ →
      c' ^ (2 ^ k) * Fintype.card (G i₀) ≤ ((fibre i₀ (zeroOf Ψ) x).card : ℝ) := by
    intro x hxs hxΦ
    set B' : Set (∀ i, G i) := {w | w ∈ zeroOf Φ ∧ ¬ (w ∈ Rank.slab S' x₀ ∧
        c' * Fintype.card (G i₀) < ((fibre i₀ (zeroOf Ψ) w).card : ℝ))} with hB'
    have hB'sub : B' ⊆ zeroOf Φ := fun w hw => hw.1
    have hslab : Rank.slab l.toFinset x = Rank.slab S' x₀ := by rw [hlf]; exact slab_eq_of_mem hxs
    have hcard : (((Rank.slab l.toFinset x).filter (· ∈ B')).card : ℝ) ≤
        ((2 : ℝ) ^ (2 * l.length))⁻¹ * ((p : ℝ) ^ (l.length * Φ.ncard))⁻¹ *
          (Rank.slab l.toFinset x).card := by
      rw [hslab, hlen]
      have hsubf : (Rank.slab S' x₀).filter (· ∈ B') ⊆
          (Rank.slab S' x₀).filter fun w => Function.update w i₀ t ∈ zeroOf Ψ ∧
            ((fibre i₀ (zeroOf Ψ) w).card : ℝ) ≤ c' * Fintype.card (G i₀) := by
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, ?_, ?_⟩
        · exact mem_zeroOf_sliceSet.1 (hΦsub hw.2.1)
        · by_contra hlt
          push Not at hlt
          exact hw.2.2 ⟨hw.1, hlt⟩
      have h1 : (((Rank.slab S' x₀).filter (· ∈ B')).card : ℝ) ≤ 2 * c⁻¹ * c' * (Rank.slab S' x₀).card :=
        (Nat.cast_le.2 (Finset.card_le_card hsubf)).trans ht2
      have h2 := parameter_choice hp2 k K Φ.ncard hc hΦr'
      calc _ ≤ 2 * c⁻¹ * c' * (Rank.slab S' x₀).card := h1
        _ ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * ((p : ℝ) ^ (k * Φ.ncard))⁻¹ * (Rank.slab S' x₀).card :=
            mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    have hpos := convvar l hlnd hne Φ.ncard Φ (by rw [hlf]; exact hΦ.isFormSet) le_rfl B' hB'sub x hxΦ
      (by convert hcard)
    have hΨ' : IsFormSet p (insert i₀ l.toFinset) Ψ := by rw [hlf]; exact hΨ
    have hfin := claim_fibre_density i₀ l hi₀l hΨ' hc'pos hc'1 (zeroOf Φ \ B') (fun a ha => by
      have h1 : ¬ (a ∈ zeroOf Φ ∧ ¬ (a ∈ Rank.slab S' x₀ ∧
          c' * Fintype.card (G i₀) < ((fibre i₀ (zeroOf Ψ) a).card : ℝ))) := ha.2
      by_contra hcon
      exact h1 ⟨ha.1, fun h => hcon h.2⟩) x hpos
    rw [hlen] at hfin
    exact hfin
  intro w hw hwΦ
  set x := Function.update w i₀ (x₀ i₀) with hx
  have hxs : x ∈ Rank.slab S' x₀ := by
    rw [Rank.mem_slab] at hw ⊢
    intro j hj
    by_cases hji : j = i₀
    · subst hji; simp [hx]
    · rw [hx, Function.update_of_ne hji]
      exact hw j (by simp [hji, hj])
  have hxΦ : x ∈ zeroOf Φ := by
    intro f hf
    obtain ⟨I, hI, -, hfI⟩ := hΦ.2 f hf
    have : i₀ ∉ I := fun h => hi₀ (hI h)
    rw [hx, Rank.isFormOn_update_notMem hfI this]
    exact hwΦ f hf
  have := key x hxs hxΦ
  rwa [hx, fibre_update] at this

end DenseColumns

end RestrictedAPInverse.LowCodim
