module

public import RestrictedAPInverse.LowCodim.DenseColumns
public import RestrictedAPInverse.LowCodim.StepClaims
public import RestrictedAPInverse.LowCodim.ExternalApprox

/-!
# [LukaLowCodim] Theorem `weakinverse`: the inductive step
Inductive step of Theorem `weakinverse` (`arXiv:2512.14529v1/ml-vars.tex` L248-L254): from the arity-`k` theorem
(`WeakInv K k`, `k ≥ 1`) to the arity-`k+1` theorem (`WeakInv (Kstep k K) (k+1)`).

The proof follows the printed one, with the following differences:

1. `U^{(i)}` and `Ṽ`. The forms of the varieties `W^{(i)}` (`denseColumns`, one per coordinate `i ∈ S`, codimension
   `≤ K(log_p c⁻¹ + 2)`) are collected in one set `T`; the source's `⋂_i G_i × U^{(i)}` is `zeroOf T`, because every
   form of `W^{(j)}` does not depend on `x_j` and so occurs in `U^{(j)}`. So `Ṽ = V ∩ zeroOf T`, with `|T| ≤ (k+1)K(log_p
   c⁻¹ + 2)` forms in total (the source counts `(k+1)^2 r`, repeating forms for every `i`).
2. External approximation. **The source applies `externalApprox` (for maps linear in every coordinate) to `Ṽ`; the
   zero set of forms on proper subsets of the coordinates is not of this kind and the multiaffine approximation `ℓ ∘ A` of
   `Rank.bohrApprox` is a sum of forms with different supports, not a multilinear form**. Here
   `externalApproxMixed` is used instead: one block per coordinate set `I ⊆ S`, with a loss `2^{k+1}` in the codimension
   and in the error density. The approximating variety `Ã = zeroOf (Φ_A ∪ T)` is then a multilinear variety (a system),
   and `Ã = Ṽ` on `G_S` by `claim_A_equals_V`, hence everywhere (both are cylinders over `G_S`).
3. Parameters. `d = cDense^{2^k} p^{-|T|}` (the `c''`), `ε = d^{k+1}/2` is not needed explicitly: `s = ⌈log_p(2^{k+2}
   d^{-(k+1)})⌉` gives `2^{k+1}p^{-s} ≤ d^{k+1}/2`. The final constant `Kstep k K` is an explicit natural number.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v

namespace RestrictedAPInverse.LowCodim

section Aux

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

/-- A nonempty variety of forms on subsets contains `0` (the constant forms vanish). -/
lemma zero_mem_zeroOf_of_nonempty {Ψ : Set ((∀ i, G i) → ZMod p)} (hΨ : ∀ f ∈ Ψ, ∃ I, IsFormOn p I f)
    {v : ∀ i, G i} (hv : v ∈ zeroOf Ψ) : (0 : ∀ i, G i) ∈ zeroOf Ψ := by
  intro f hf
  obtain ⟨I, hI⟩ := hΨ f hf
  by_cases hne : I.Nonempty
  · obtain ⟨i, hi⟩ := hne
    have h0 := hI.map_update_zero hi (0 : ∀ i, G i)
    have e : Function.update (0 : ∀ i, G i) i (0 : G i) = 0 := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
    rwa [e] at h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [hI.1 0 v (fun i hi => absurd hi (Finset.notMem_empty i))]
    exact hv f hf

/-- Varieties defined by forms on subsets of `S` do not depend on the coordinates outside `S`. -/
lemma piecewise_mem_zeroOf_iff {S : Finset ι} {Φ : Set ((∀ i, G i) → ZMod p)}
    (hΦ : ∀ f ∈ Φ, ∃ I ⊆ S, IsFormOn p I f) (y x₀ : ∀ i, G i) :
    S.piecewise y x₀ ∈ zeroOf Φ ↔ y ∈ zeroOf Φ := by
  have : ∀ f ∈ Φ, f (S.piecewise y x₀) = f y := by
    intro f hf
    obtain ⟨I, hI, hfI⟩ := hΦ f hf
    refine hfI.1 _ _ fun j hj => ?_
    exact Finset.piecewise_eq_of_mem _ _ _ (hI hj)
  constructor
  · intro h f hf; rw [← this f hf]; exact h f hf
  · intro h f hf; rw [this f hf]; exact h f hf

lemma piecewise_mem_slab {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)]
    (S : Finset ι) (y x₀ : ∀ i, G i) : S.piecewise y x₀ ∈ Rank.slab S x₀ := by
  rw [Rank.mem_slab]
  intro j hj
  exact Finset.piecewise_eq_of_notMem _ _ _ hj

lemma ncard_biUnion_le {α β : Type*} (S : Finset α) (F : α → Set β) (hF : ∀ i ∈ S, (F i).Finite) :
    (⋃ i ∈ S, F i).ncard ≤ ∑ i ∈ S, (F i).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 : (F a).Finite := hF a (Finset.mem_insert_self _ _)
    have h2 : (⋃ i ∈ s, F i).Finite := Set.Finite.biUnion s.finite_toSet fun i hi => hF i (Finset.mem_insert_of_mem hi)
    calc (F a ∪ ⋃ i ∈ s, F i).ncard ≤ (F a).ncard + (⋃ i ∈ s, F i).ncard := Set.ncard_union_le _ _
      _ ≤ _ := add_le_add le_rfl (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

end Aux

/-- The constant term of `Kstep`. -/
def Astep (k K : ℕ) : ℕ :=
  2 ^ (k + 1) * ((k + 3) + (k + 1) * (2 ^ k * ((2 * k + 1) + 2 * k * K) + (k + 1) * K * 2)) + (k + 1) * K * 2

/-- The coefficient of `log_p c⁻¹` in `Kstep`. -/
def Bstep (k K : ℕ) : ℕ :=
  2 ^ (k + 1) * ((k + 1) * (2 ^ k * (k * K + 1) + (k + 1) * K)) + (k + 1) * K

/-- The constant of the inductive step: `K(k+1) = Kstep k K(k)`. -/
def Kstep (k K : ℕ) : ℕ := Astep k K + Bstep k K

lemma affine_le (a b L : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) : a + b * L ≤ (a + b) * (L + 1) := by
  nlinarith [mul_nonneg ha hL]

section Step

variable {ι : Type v} [DecidableEq ι] [Fintype ι]

open Classical in
/-- **Inductive step** ([LukaLowCodim] L248-L254): arity `k ≥ 1` with constant `K` implies arity
`k+1` with constant `Kstep k K`. -/
theorem weakinverse_step {K k : ℕ} (hk : 1 ≤ k) (hIH : WeakInv.{u, v} ι K k) :
    WeakInv.{u, v} ι (Kstep k K) (k + 1) := by
  intro p hp G hG1 hG2 hG3 S hS x₀ Ψ hΨ c hc hV
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOn p I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  have hOmpos : (0 : ℝ) < (Rank.slab S x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hc1 : c ≤ 1 := by
    by_contra h
    push Not at h
    have h2 : (((Rank.slab S x₀).filter (· ∈ zeroOf Ψ)).card : ℝ) ≤ ((Rank.slab S x₀).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    nlinarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb p c⁻¹ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.logb_nonneg hp1 (one_le_inv_iff₀.2 ⟨hc, hc1⟩)
  have hcpos : 0 < cDense p k K c := cDense_pos hppos k K hc
  have hc1' : cDense p k K c ≤ 1 := cDense_le_one hppos k K hc hc1
  obtain ⟨cd, hcd⟩ : ∃ cd : ℝ, cd = cDense p k K c ^ (2 ^ k) := ⟨_, rfl⟩
  have hcdpos : 0 < cd := by rw [hcd]; exact pow_pos hcpos _
  have hcd1 : cd ≤ 1 := by rw [hcd]; exact pow_le_one₀ hcpos.le hc1'
  -- `V` is nonempty, hence contains `0`
  have hfpos : 0 < ((Rank.slab S x₀).filter (· ∈ zeroOf Ψ)).card := by
    have : (0 : ℝ) < (((Rank.slab S x₀).filter (· ∈ zeroOf Ψ)).card : ℝ) := lt_of_lt_of_le (by positivity) hV
    exact_mod_cast this
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hfpos
  have hv0 : (0 : ∀ i, G i) ∈ zeroOf Ψ := zero_mem_zeroOf_of_nonempty hΨf (Finset.mem_filter.1 hv).2
  -- (1) the varieties `W^{(i)}` of dense columns
  have hdc : ∀ i ∈ S, ∃ Φ : Set ((∀ i, G i) → ZMod p), IsSys p (S.erase i) Φ ∧
      (Φ.ncard : ℝ) ≤ K * (L + 2) ∧ ∀ w ∈ Rank.slab S x₀, w ∈ zeroOf Φ →
        cd * Fintype.card (G i) ≤ ((fibre i (zeroOf Ψ) w).card : ℝ) := by
    intro i hi
    have hcard : (S.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hS]; rfl
    have hins : insert i (S.erase i) = S := Finset.insert_erase hi
    have hΨ2 : IsFormSet p (insert i (S.erase i)) Ψ := by rwa [hins]
    have hV2 : c * (Rank.slab (insert i (S.erase i)) x₀).card ≤
        ((Rank.slab (insert i (S.erase i)) x₀).filter (· ∈ zeroOf Ψ)).card := by rwa [hins]
    obtain ⟨Φ, h1, h2, h3⟩ := denseColumns hIH (S.erase i) hcard hk i (Finset.notMem_erase i S) x₀ Ψ hΨ2 hc hV2
    rw [hins] at h3
    exact ⟨Φ, h1, by rw [hL]; exact h2, by rw [hcd]; exact h3⟩
  choose! Φ hΦsys hΦr hΦfib using hdc
  -- (2) the system `T` of all their forms
  let T : Set ((∀ i, G i) → ZMod p) := ⋃ i ∈ S, Φ i
  have hTsys : IsSys p S T := by
    refine ⟨Set.Finite.biUnion S.finite_toSet fun i hi => (hΦsys i hi).1, ?_⟩
    intro f hf
    simp only [T, Set.mem_iUnion] at hf
    obtain ⟨i, hi, hfi⟩ := hf
    obtain ⟨I, hI, hne, hfI⟩ := (hΦsys i hi).2 f hfi
    exact ⟨I, hI.trans (Finset.erase_subset i S), hne, hfI⟩
  have hTcard : (T.ncard : ℝ) ≤ (k + 1) * (K * (L + 2)) := by
    have h1 : T.ncard ≤ ∑ i ∈ S, (Φ i).ncard := ncard_biUnion_le S Φ fun i hi => (hΦsys i hi).1
    have h2 : (∑ i ∈ S, ((Φ i).ncard : ℝ)) ≤ S.card • ((K : ℝ) * (L + 2)) :=
      Finset.sum_le_card_nsmul _ _ _ fun i hi => hΦr i hi
    have h3 : (T.ncard : ℝ) ≤ ∑ i ∈ S, ((Φ i).ncard : ℝ) := by exact_mod_cast h1
    rw [nsmul_eq_mul, hS] at h2
    push_cast at h2
    exact h3.trans h2
  have hTzero : ∀ w, w ∈ zeroOf T → ∀ i ∈ S, w ∈ zeroOf (Φ i) := by
    intro w hw i hi f hf
    exact hw f (Set.mem_biUnion hi hf)
  -- (3) the fibres of `Ṽ = V ∩ zeroOf T`
  obtain ⟨tn, htn⟩ : ∃ tn : ℕ, tn = T.ncard := ⟨_, rfl⟩
  have hTcard' : (tn : ℝ) ≤ (k + 1) * (K * (L + 2)) := by rw [htn]; exact hTcard
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = cd * ((p : ℝ) ^ tn)⁻¹ := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by
    have : ((p : ℝ) ^ tn)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
    rw [hd]
    calc cd * ((p : ℝ) ^ tn)⁻¹ ≤ 1 * 1 := mul_le_mul hcd1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hTfin : T.Finite := hTsys.1
  have hTf : ∀ f ∈ T, ∃ I, IsFormOn p I f := fun f hf => (hTsys.2 f hf).imp fun I h => h.2.2
  have hfibT : ∀ i ∈ S, ∀ w ∈ Rank.slab S x₀, w ∈ zeroOf T →
      d * Fintype.card (G i) ≤ ((fibre i (zeroOf (Ψ ∪ T)) w).card : ℝ) := by
    intro i hi w hw hwT
    have h1 := hΦfib i hi w hw (hTzero w hwT i hi)
    have := claim_tilde_V_fibres i hΨ.1 hTfin hΨf hTf (x := w) (fun f hf _ => hwT f hf) hcdpos h1
    rw [hd, htn]
    exact this
  -- (4) external approximation
  have hΨTset : IsFormSet p S (Ψ ∪ T) := by
    refine ⟨hΨ.1.union hTfin, ?_⟩
    intro f hf
    rcases hf with hf | hf
    · exact hΨ.2 f hf
    · obtain ⟨I, hI, -, hfI⟩ := hTsys.2 f hf
      exact ⟨I, hI, hfI⟩
  have hne : (zeroOf (Ψ ∪ T)).Nonempty :=
    ⟨0, by rw [zeroOf_union]; exact ⟨hv0, hTsys.zero_mem⟩⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 : ℝ) ^ (k + 2) * (d ^ (k + 1))⁻¹ := ⟨_, rfl⟩
  have hdk : 0 < d ^ (k + 1) := pow_pos hdpos _
  have hX1 : 1 ≤ X := by
    rw [hX]
    have h1 : 1 ≤ (d ^ (k + 1))⁻¹ := one_le_inv_iff₀.2 ⟨hdk, pow_le_one₀ hdpos.le hd1⟩
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 2) := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 zero_le_one (by positivity)
  have hX0 : 0 < X := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈Real.logb p X⌉₊ := ⟨_, rfl⟩
  have hlogX : 0 ≤ Real.logb p X := Real.logb_nonneg hp1 hX1
  have hps : X ≤ (p : ℝ) ^ s := by
    have h1 : Real.logb p X ≤ (s : ℝ) := by rw [hs]; exact Nat.le_ceil _
    calc X = (p : ℝ) ^ (Real.logb p X) := (Real.rpow_logb hp0 hp1.ne' hX0).symm
      _ ≤ (p : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le h1
      _ = (p : ℝ) ^ s := Real.rpow_natCast _ _
  obtain ⟨ΦA, hΦA, hΦAcard, hΦAsub, hΦAerr⟩ := externalApproxMixed hΨTset hne x₀ s
  rw [hS] at hΦAcard hΦAerr
  -- (5) `Ã = Ṽ` on `G_S`
  have hΦ'set : IsFormSet p S (ΦA ∪ T) := (hΦA.union hTsys).isFormSet
  have hsub : zeroOf (Ψ ∪ T) ⊆ zeroOf (ΦA ∪ T) := by
    intro x hx
    rw [zeroOf_union] at hx ⊢
    exact ⟨hΦAsub (by rw [zeroOf_union]; exact hx), hx.2⟩
  have herr : (((Rank.slab S x₀).filter fun w => w ∈ zeroOf (ΦA ∪ T) ∧ w ∉ zeroOf (Ψ ∪ T)).card : ℝ) <
      d ^ S.card * (Rank.slab S x₀).card := by
    have h1 : ((Rank.slab S x₀).filter fun w => w ∈ zeroOf (ΦA ∪ T) ∧ w ∉ zeroOf (Ψ ∪ T)) ⊆
        (Rank.slab S x₀).filter fun x => x ∈ zeroOf ΦA ∧ x ∉ zeroOf (Ψ ∪ T) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      rw [zeroOf_union] at hw
      exact ⟨hw.1, hw.2.1.1, hw.2.2⟩
    have h2 : (((Rank.slab S x₀).filter fun w => w ∈ zeroOf (ΦA ∪ T) ∧ w ∉ zeroOf (Ψ ∪ T)).card : ℝ) ≤
        (2 : ℝ) ^ (k + 1) * ((p : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card :=
      (Nat.cast_le.2 (Finset.card_le_card h1)).trans hΦAerr
    have h3 : (2 : ℝ) ^ (k + 1) * ((p : ℝ) ^ s)⁻¹ < d ^ (k + 1) := by
      have h4 : ((p : ℝ) ^ s)⁻¹ ≤ X⁻¹ := inv_anti₀ hX0 hps
      have h5 : X⁻¹ = (2 : ℝ)⁻¹ ^ (k + 2) * d ^ (k + 1) := by
        rw [hX, mul_inv, inv_inv, inv_pow]
      calc (2 : ℝ) ^ (k + 1) * ((p : ℝ) ^ s)⁻¹ ≤ (2 : ℝ) ^ (k + 1) * X⁻¹ :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 2) * d ^ (k + 1)) := by rw [h5]
        _ = d ^ (k + 1) / 2 := by
            rw [inv_pow]; field_simp; ring
        _ < d ^ (k + 1) := by linarith
    rw [hS]
    calc _ ≤ _ := h2
      _ < d ^ (k + 1) * (Rank.slab S x₀).card := mul_lt_mul_of_pos_right h3 hOmpos
  have hAV := claim_A_equals_V (Ψ := Ψ ∪ T) (Φ' := ΦA ∪ T) hΨTset hΦ'set hsub x₀ hdpos
    (fun i hi w hw hwA => hfibT i hi w hw (by rw [zeroOf_union] at hwA; exact hwA.2)) herr
  -- (6) conclusion
  have hFsys : IsSys p S (ΦA ∪ T) := hΦA.union hTsys
  refine ⟨ΦA ∪ T, hFsys, ?_, ?_⟩
  · -- (7) the codimension count
    rw [← hL]
    have hcardU : ((ΦA ∪ T).ncard : ℝ) ≤ (ΦA.ncard : ℝ) + tn := by
      have := Set.ncard_union_le ΦA T
      rw [← htn] at this
      exact_mod_cast this
    -- `log_p d⁻¹`
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * k + 1) + 2 * k * K + (k * K + 1) * L := ⟨_, rfl⟩
    have hlog2 : Real.logb p 2 ≤ 1 := by
      calc Real.logb p 2 ≤ Real.logb p p := Real.logb_le_logb_of_le hp1 (by norm_num) (by exact_mod_cast hp2)
        _ = 1 := Real.logb_self_eq_one hp1
    have hcinv : Real.logb p (cDense p k K c)⁻¹ ≤ Q := by
      have e : (cDense p k K c)⁻¹ = (2 : ℝ) ^ (2 * k + 1) * (p : ℝ) ^ (2 * k * K) * (c⁻¹) ^ (k * K + 1) := by
        unfold cDense
        simp only [mul_inv, inv_inv, inv_pow]
      rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hp1]
      have : (2 * k + 1 : ℝ) * Real.logb p 2 ≤ 2 * k + 1 := by
        have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 2 * k + 1)
        simpa using this
      push_cast
      rw [hQ, hL]
      nlinarith [this]
    have hdinv : Real.logb p d⁻¹ ≤ 2 ^ k * Q + tn := by
      have e : d⁻¹ = ((cDense p k K c)⁻¹) ^ (2 ^ k) * (p : ℝ) ^ tn := by
        rw [hd, hcd, mul_inv, inv_inv, inv_pow]
      rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one hp1]
      have := mul_le_mul_of_nonneg_left hcinv (by positivity : (0 : ℝ) ≤ 2 ^ k)
      push_cast
      linarith
    have hlogX' : Real.logb p X ≤ (k + 2) + (k + 1) * (2 ^ k * Q + tn) := by
      have e : X = (2 : ℝ) ^ (k + 2) * (d⁻¹) ^ (k + 1) := by rw [hX, inv_pow]
      rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
      have h1 : ((k + 2 : ℕ) : ℝ) * Real.logb p 2 ≤ (k + 2 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
        simpa using this
      have h2 : ((k + 1 : ℕ) : ℝ) * Real.logb p d⁻¹ ≤ (k + 1 : ℕ) * (2 ^ k * Q + tn) :=
        mul_le_mul_of_nonneg_left hdinv (by positivity)
      push_cast at h1 h2 ⊢
      linarith
    have hsr : (s : ℝ) ≤ (k + 3) + (k + 1) * (2 ^ k * Q + tn) := by
      have := Nat.ceil_lt_add_one hlogX
      rw [← hs] at this
      linarith
    have hΦAr : (ΦA.ncard : ℝ) ≤ 2 ^ (k + 1) * s := by exact_mod_cast hΦAcard
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have hτ : (tn : ℝ) ≤ (k + 1) * (K * (L + 2)) := hTcard'
    have h2k : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    calc ((ΦA ∪ T).ncard : ℝ) ≤ 2 ^ (k + 1) * ((k + 3) + (k + 1) * (2 ^ k * Q + ((k + 1) * (K * (L + 2))))) +
          (k + 1) * (K * (L + 2)) := by
          refine hcardU.trans ?_
          have h1 : (s : ℝ) ≤ (k + 3) + (k + 1) * (2 ^ k * Q + ((k + 1) * (K * (L + 2)))) := by
            refine hsr.trans ?_
            have : (tn : ℝ) ≤ (k + 1) * (K * (L + 2)) := hτ
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
          have h2 := mul_le_mul_of_nonneg_left h1 h2k
          linarith
      _ = ((Astep k K : ℕ) : ℝ) + ((Bstep k K : ℕ) : ℝ) * L := by
          rw [hQ]; unfold Astep Bstep; push_cast; ring
      _ ≤ (Kstep k K : ℝ) * (L + 1) := by
          have := affine_le ((Astep k K : ℕ) : ℝ) ((Bstep k K : ℕ) : ℝ) L (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL0
          unfold Kstep
          push_cast at this ⊢
          exact this
  · -- `zeroOf (ΦA ∪ T) ⊆ zeroOf Ψ`
    intro y hy
    have hFform : ∀ f ∈ ΦA ∪ T, ∃ I ⊆ S, IsFormOn p I f := fun f hf =>
      (hFsys.2 f hf).imp fun I h => ⟨h.1, h.2.2⟩
    have hy' : S.piecewise y x₀ ∈ zeroOf (ΦA ∪ T) := (piecewise_mem_zeroOf_iff hFform y x₀).2 hy
    have h1 := hAV _ (piecewise_mem_slab S y x₀) hy'
    rw [zeroOf_union] at h1
    exact (piecewise_mem_zeroOf_iff hΨ.2 y x₀).1 h1.1

end Step

end RestrictedAPInverse.LowCodim
