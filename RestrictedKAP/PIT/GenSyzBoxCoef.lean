module

public import RestrictedKAP.PIT.GenCert
public import RestrictedKAP.PIT.GenFreeMain

/-!
# The syzygy bound on a box, part 1: coefficient comparison ([G, Lemma 4.4(3)])

[U] = `halving_UH.tex`, input (I6).  Internal language of `GenThm14Elem.lean`, lists on the whole
spaces (`tb p G`).  No `sorry`.

* `SyzBox.reg_all` : from `M(d, h)`, `2 ≤ h < d` (`Gen14.MFull`), a unary-free proper list with
  slopes above the thresholds has in every nonempty sublist a generator which is a nonzerodivisor
  modulo the others (`GenFree.Reg`); this is `F(d)` in its regular-sequence form.
* `SyzBox.expand` : the normal form of `(∏_{k ∈ K₀} g_k) f` in the monomials with coefficients
  in complements of the ideals.
* `SyzBox.coef_cmp` : **coefficient comparison**: if
  `∑_{K ∈ 𝒮} (∏_{k ∈ K} g_k) e_K = ∑_{k ∉ s} g_k ψ_k`, where `𝒮` is a set of selections of `s` of
  order `≥ ℓ`, then `e_K ∈ (𝔏)_{R_K}` for every `K ∈ 𝒮` of order `ℓ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree

section Coef

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

/-- **`F(d)` in regular-sequence form** from `M(d, h)`, `2 ≤ h < d`. -/
theorem reg_all [∀ i, Fintype (G i)] {L : ℝ}
    (hM : ∀ h, 2 ≤ h → h < Fintype.card ι → ∃ C ϑ : ℝ, ϑ ≤ L ∧ MFull p ι h C ϑ)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (h2 : ∀ k, 2 ≤ (J k).card ∧ J k ≠ Finset.univ)
    (hsl : ∀ A : Finset ι, 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L) :
    ∀ T : Finset κ, T.Nonempty → ∃ k ∈ T, Reg J g T k := by
  classical
  intro T hT
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image T (fun k => (J k).card) hT
  have hne : (J k₀).Nonempty := Finset.card_pos.1 (by have := (h2 k₀).1; omega)
  obtain ⟨j, hj⟩ := hne
  have hlt : (J k₀).card < Fintype.card ι := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (h2 k₀).2)
    simpa using this
  obtain ⟨C, ϑ, hϑ, hMM⟩ := hM _ (h2 k₀).1 hlt
  exact ⟨k₀, hk₀, reg_top hk₀ (fun k _ => hg k)
    (fun k _ => ⟨Finset.card_pos.1 (by have := (h2 k).1; omega), (h2 k).2⟩) hj
    (fun k hk _ => hmax k hk) hMM (fun _ => L) (fun _ => hϑ)
    (fun A hA => (hsl A hA).mono (Finset.subset_univ T))⟩

/-- The ideal `(𝔏)_A` on the whole spaces, as a subspace. -/
def idlSub (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (A : Finset ι) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) where
  carrier := {f | f ∈ Idl J g Finset.univ A (tb p G)}
  add_mem' := fun hf hg => idl_add hf hg
  zero_mem' := idl_zero
  smul_mem' := fun c f hf => GenFree.idl_smul c hf

theorem mem_idlSub {A : Finset ι} {f : (∀ i, G i) → ZMod p} :
    f ∈ idlSub J g A ↔ f ∈ Idl J g Finset.univ A (tb p G) := Iff.rfl

/-- The class of representatives: the forms on `A` in the chosen complement `C A`. -/
def RpOf (C : Finset ι → Submodule (ZMod p) ((∀ i, G i) → ZMod p)) (A : Finset ι)
    (f : (∀ i, G i) → ZMod p) : Prop := f ∈ C A ∧ IsFormOn p A f

variable {C : Finset ι → Submodule (ZMod p) ((∀ i, G i) → ZMod p)}

theorem rp_zero (A : Finset ι) : RpOf C A (fun _ => 0) := ⟨(C A).zero_mem, fo_zero A⟩

theorem rp_add {A : Finset ι} {f f' : (∀ i, G i) → ZMod p} (h : RpOf C A f) (h' : RpOf C A f') :
    RpOf C A (fun x => f x + f' x) := ⟨(C A).add_mem h.1 h'.1, fo_add h.2 h'.2⟩

theorem rp_neg {A : Finset ι} {f : (∀ i, G i) → ZMod p} (h : RpOf C A f) :
    RpOf C A (fun x => - f x) := ⟨(C A).neg_mem h.1, fo_neg h.2⟩

theorem rp_congr {A : Finset ι} {f f' : (∀ i, G i) → ZMod p} (h : RpOf C A f)
    (he : ∀ x, f' x = f x) : RpOf C A f' := by
  have : f' = f := funext he
  rw [this]; exact h

theorem rp_sum {θ : Type} {A : Finset ι} (t : Finset θ) (f : θ → (∀ i, G i) → ZMod p)
    (h : ∀ q ∈ t, RpOf C A (f q)) : RpOf C A (fun x => ∑ q ∈ t, f q x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using rp_zero (C := C) A
  | insert a t ha ih =>
    refine rp_congr (rp_add (h a (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))) fun x => ?_
    rw [Finset.sum_insert ha]

/-- The weight of a selection. -/
def wt (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (I : Finset ι) (K : Finset κ)
    (x : ∀ i, G i) : ZMod p := by
  classical
  exact if Sel J I K then ∏ k ∈ K, g k x else 0

theorem tm_eq (I : Finset ι) (ε : Finset κ → (∀ i, G i) → ZMod p) (K : Finset κ)
    (x : ∀ i, G i) : tm J g I ε K x = wt J g I K x * ε K x := by
  classical
  unfold tm wt
  split_ifs
  · rfl
  · rw [zero_mul]

theorem wt_sel {I : Finset ι} {K : Finset κ} (h : Sel J I K) (x : ∀ i, G i) :
    wt J g I K x = ∏ k ∈ K, g k x := by
  classical
  unfold wt
  rw [if_pos h]

/-- **The normal form** of `(∏_{k ∈ K₀} g_k) f`, `f` a form on the unused slots. -/
theorem expand (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hC : ∀ A, IsCompl (idlSub J g A) (C A)) (I : Finset ι) :
    ∀ (n : ℕ) (K₀ : Finset κ), Sel J I K₀ → (I \ K₀.biUnion J).card = n →
    ∀ f : (∀ i, G i) → ZMod p, IsFormOn p (I \ K₀.biUnion J) f →
    ∃ ε : Finset κ → (∀ i, G i) → ZMod p,
      (∀ K, RpOf C (I \ K.biUnion J) (ε K)) ∧
      (∀ K, ¬ K₀ ⊆ K → ∀ x, ε K x = 0) ∧
      (fun x => f x - ε K₀ x) ∈ Idl J g Finset.univ (I \ K₀.biUnion J) (tb p G) ∧
      ∀ x, (∏ k ∈ K₀, g k x) * f x =
        ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g I ε K x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K₀ hK₀ hcard f hf
  set A : Finset ι := I \ K₀.biUnion J with hA
  have hmem : f ∈ idlSub J g A ⊔ C A := by
    rw [(hC A).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hmem
  have ha' : a ∈ Idl J g Finset.univ A (tb p G) := ha
  have hfx : ∀ x, f x = a x + c x := fun x => by rw [← hac]; rfl
  have haf : IsFormOn p A a := idl_isForm (fun k _ => hg k) ha'
  have hcf : IsFormOn p A c := fo_ext (fo_sub hf haf) fun x => by rw [hfx x]; ring
  obtain ⟨ψ, hψ, hax⟩ := ha'
  set filt : Finset κ := Finset.univ.filter (fun k => J k ⊆ A) with hfilt
  have hkA : ∀ k ∈ filt, J k ⊆ A := fun k hk => (Finset.mem_filter.1 hk).2
  have hdisj : ∀ k ∈ filt, ∀ j ∈ K₀, Disjoint (J k) (J j) := by
    intro k hk j hj
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.1 (hkA k hk hi)).2 (Finset.mem_biUnion.2 ⟨j, hj, hi'⟩)
  have hknot : ∀ k ∈ filt, k ∉ K₀ := by
    intro k hk hk0
    obtain ⟨i, hi⟩ := hne k
    exact Finset.disjoint_left.1 (hdisj k hk k hk0) hi hi
  have hsel : ∀ k ∈ filt, Sel J I (insert k K₀) := by
    intro k hk
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hK₀.1, fun j hj _ => hdisj k hk j (Finset.mem_coe.1 hj)⟩
    · rw [Finset.biUnion_insert]
      exact Finset.union_subset ((hkA k hk).trans Finset.sdiff_subset) hK₀.2
  have hrest : ∀ k, I \ (insert k K₀).biUnion J = A \ J k := by
    intro k
    rw [Finset.biUnion_insert, hA]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hex : ∀ k, ∃ ε : Finset κ → (∀ i, G i) → ZMod p, k ∈ filt →
      ((∀ K, RpOf C (I \ K.biUnion J) (ε K)) ∧
      (∀ K, ¬ insert k K₀ ⊆ K → ∀ x, ε K x = 0) ∧
      ∀ x, (∏ k' ∈ insert k K₀, g k' x) * ψ k x =
        ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g I ε K x) := by
    intro k
    by_cases hk : k ∈ filt
    · have hlt : (I \ (insert k K₀).biUnion J).card < n := by
        rw [hrest, ← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset (hkA k hk) (hne k))
      have hψk : IsFormOn p (I \ (insert k K₀).biUnion J) (ψ k) := by
        rw [hrest]
        exact hψ k (Finset.mem_univ k) (hkA k hk)
      obtain ⟨ε, h1, h2, -, h4⟩ := ih _ hlt (insert k K₀) (hsel k hk) rfl (ψ k) hψk
      exact ⟨ε, fun _ => ⟨h1, h2, h4⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hk⟩
  choose εk hεk using hex
  refine ⟨fun K x => (if K = K₀ then c x else 0) + ∑ k ∈ filt, εk k K x, fun K => ?_,
    fun K hK x => ?_, ?_, fun x => ?_⟩
  · refine rp_add ?_ (rp_sum filt (fun k => εk k K) fun k hk => (hεk k hk).1 K)
    by_cases hK : K = K₀
    · subst hK
      exact rp_congr ⟨hc, hcf⟩ fun x => if_pos rfl
    · exact rp_congr (rp_zero _) fun x => if_neg hK
  · have hne' : K ≠ K₀ := fun h => hK (h ▸ Finset.Subset.refl _)
    beta_reduce
    rw [if_neg hne', zero_add]
    refine Finset.sum_eq_zero fun k hk => (hεk k hk).2.1 K (fun h => hK ?_) x
    exact (Finset.subset_insert k K₀).trans h
  · refine idl_congr (⟨ψ, hψ, hax⟩ : a ∈ Idl J g Finset.univ A (tb p G)) fun x _ => ?_
    beta_reduce
    rw [if_pos rfl, hfx x]
    have h0 : ∑ k ∈ filt, εk k K₀ x = 0 :=
      Finset.sum_eq_zero fun k hk => (hεk k hk).2.1 K₀
        (fun h => hknot k hk (h (Finset.mem_insert_self k K₀))) x
    rw [h0]
    ring
  · have h1 : ∀ K ∈ (Finset.univ : Finset κ).powerset,
        tm J g I (fun K x => (if K = K₀ then c x else 0) + ∑ k ∈ filt, εk k K x) K x =
          wt J g I K x * (if K = K₀ then c x else 0) + ∑ k ∈ filt, tm J g I (εk k) K x := by
      intro K _
      rw [tm_eq, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => (tm_eq I (εk k) K x).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    have h2 : ∑ K ∈ (Finset.univ : Finset κ).powerset,
        wt J g I K x * (if K = K₀ then c x else 0) = (∏ k ∈ K₀, g k x) * c x := by
      rw [Finset.sum_eq_single K₀]
      · rw [if_pos rfl, wt_sel hK₀]
      · intro K _ hK
        rw [if_neg hK, mul_zero]
      · intro h
        exact absurd (Finset.mem_powerset.2 (Finset.subset_univ _)) h
    have h3 : ∀ k ∈ filt, ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g I (εk k) K x =
        (∏ k' ∈ K₀, g k' x) * (g k x * ψ k x) := by
      intro k hk
      rw [← (hεk k hk).2.2 x, Finset.prod_insert (hknot k hk)]
      ring
    rw [h2, Finset.sum_congr rfl h3, ← Finset.mul_sum, hfx x,
      hax x (onS_top A x)]
    ring

/-- **Coefficient comparison** ([G, Lemma 4.4(3)]; [U, (I6)]). -/
theorem coef_cmp (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hreg : ∀ T : Finset κ, T.Nonempty → ∃ k ∈ T, Reg J g T k)
    (s : Finset κ) (ℓ : ℕ) (𝒮 : Finset (Finset κ))
    (h𝒮 : ∀ K ∈ 𝒮, K ⊆ s ∧ ℓ ≤ K.card ∧ (K : Set κ).PairwiseDisjoint J)
    (e : Finset κ → (∀ i, G i) → ZMod p)
    (he : ∀ K ∈ 𝒮, IsFormOn p (Finset.univ \ K.biUnion J) (e K))
    (ψ : κ → (∀ i, G i) → ZMod p) (hψ : ∀ k, IsFormOn p (J k)ᶜ (ψ k))
    (hrel : ∀ x, ∑ K ∈ 𝒮, (∏ k ∈ K, g k x) * e K x =
      ∑ k ∈ Finset.univ.filter (fun k => k ∉ s), g k x * ψ k x) :
    ∀ K ∈ 𝒮, K.card = ℓ → e K ∈ Idl J g Finset.univ (Finset.univ \ K.biUnion J) (tb p G) := by
  classical
  choose C hC using fun A : Finset ι => Submodule.exists_isCompl (idlSub (p := p) J g A)
  have hInd : Indep J g (RpOf C) Finset.univ ∅ := by
    refine indep_all hg (fun A f hf hid => ?_) (fun A f hf => hf.2) hreg
    have : f ∈ idlSub J g A ⊓ C A := ⟨hid, hf.1⟩
    rw [(hC A).inf_eq_bot, Submodule.mem_bot] at this
    intro x
    rw [this]
    rfl
  have hSelS : ∀ K ∈ 𝒮, Sel J Finset.univ K := fun K hK =>
    ⟨(h𝒮 K hK).2.2, Finset.subset_univ _⟩
  have hexS : ∀ K₀, ∃ ε : Finset κ → (∀ i, G i) → ZMod p, K₀ ∈ 𝒮 →
      ((∀ K, RpOf C (Finset.univ \ K.biUnion J) (ε K)) ∧
      (∀ K, ¬ K₀ ⊆ K → ∀ x, ε K x = 0) ∧
      (fun x => e K₀ x - ε K₀ x) ∈ Idl J g Finset.univ (Finset.univ \ K₀.biUnion J) (tb p G) ∧
      ∀ x, (∏ k ∈ K₀, g k x) * e K₀ x =
        ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g Finset.univ ε K x) := by
    intro K₀
    by_cases hK₀ : K₀ ∈ 𝒮
    · obtain ⟨ε, hε⟩ := expand hg hne hC Finset.univ _ K₀ (hSelS K₀ hK₀) rfl (e K₀) (he K₀ hK₀)
      exact ⟨ε, fun _ => hε⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hK₀⟩
  choose εS hεS using hexS
  have hexq : ∀ k : κ, ∃ ε : Finset κ → (∀ i, G i) → ZMod p,
      (∀ K, RpOf C (Finset.univ \ K.biUnion J) (ε K)) ∧
      (∀ K, ¬ {k} ⊆ K → ∀ x, ε K x = 0) ∧
      ∀ x, g k x * ψ k x =
        ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g Finset.univ ε K x := by
    intro k
    have hs : Sel J Finset.univ ({k} : Finset κ) := by
      refine ⟨?_, Finset.subset_univ _⟩
      rw [Finset.coe_singleton]
      exact Set.pairwiseDisjoint_singleton k J
    have hr : Finset.univ \ ({k} : Finset κ).biUnion J = (J k)ᶜ := by
      rw [Finset.singleton_biUnion, Finset.compl_eq_univ_sdiff]
    obtain ⟨ε, h1, h2, -, h4⟩ := expand hg hne hC Finset.univ _ {k} hs rfl (ψ k)
      (by rw [hr]; exact hψ k)
    refine ⟨ε, h1, h2, fun x => ?_⟩
    rw [← h4 x, Finset.prod_singleton]
  choose εq hεq using hexq
  set Qf : Finset κ := Finset.univ.filter (fun k => k ∉ s) with hQf
  set ε : Finset κ → (∀ i, G i) → ZMod p := fun K x =>
    ∑ K₀ ∈ 𝒮, εS K₀ K x + - ∑ k ∈ Qf, εq k K x with hε
  have hRp : ∀ K, RpOf C (Finset.univ \ K.biUnion J) (ε K) := fun K =>
    rp_add (rp_sum 𝒮 (fun K₀ => εS K₀ K) fun K₀ hK₀ => (hεS K₀ hK₀).1 K)
      (rp_neg (rp_sum Qf (fun k => εq k K) fun k _ => (hεq k).1 K))
  have hzero : ∀ x, ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g Finset.univ ε K x = 0 := by
    intro x
    have h1 : ∀ K ∈ (Finset.univ : Finset κ).powerset, tm J g Finset.univ ε K x =
        ∑ K₀ ∈ 𝒮, tm J g Finset.univ (εS K₀) K x +
          - ∑ k ∈ Qf, tm J g Finset.univ (εq k) K x := by
      intro K _
      rw [tm_eq, hε, mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun K₀ _ => (tm_eq _ (εS K₀) K x).symm
      · congr 1
        exact Finset.sum_congr rfl fun k _ => (tm_eq _ (εq k) K x).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ).powerset) (t := Qf)]
    rw [Finset.sum_congr rfl fun K₀ hK₀ => ((hεS K₀ hK₀).2.2.2 x).symm,
      Finset.sum_congr rfl fun k _ => ((hεq k).2.2 x).symm, hrel x]
    ring
  have hall := hInd Finset.univ ε (fun K _ _ => hRp K)
    (idl_congr idl_zero fun x _ => hzero x)
  intro K hK hcard
  have hKK : ∀ x, εS K K x = 0 := by
    intro x
    have h0 := hall K (Finset.subset_univ _) (hSelS K hK) x
    have h1 : ∑ K₀ ∈ 𝒮, εS K₀ K x = εS K K x := by
      refine Finset.sum_eq_single_of_mem K hK fun K₀ hK₀ hne' => ?_
      refine (hεS K₀ hK₀).2.1 K (fun hsub => hne' ?_) x
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact (h𝒮 K₀ hK₀).2.1)
    have h2 : ∑ k ∈ Qf, εq k K x = 0 := by
      refine Finset.sum_eq_zero fun k hk => (hεq k).2.1 K (fun hsub => ?_) x
      exact (Finset.mem_filter.1 hk).2
        ((h𝒮 K hK).1 (hsub (Finset.mem_singleton_self k)))
    rw [hε] at h0
    beta_reduce at h0
    rw [h1, h2] at h0
    simpa using h0
  refine idl_congr (hεS K hK).2.2.1 fun x _ => ?_
  rw [hKK x, sub_zero]

end Coef

end RestrictedKAP.PIT.Gen.SyzBox
