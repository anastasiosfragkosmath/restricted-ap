module

public import RestrictedKAP.PIT.GenFreeReps

/-!
# Freeness half of Theorem 1.4 at general arity: the two regularity steps

Reference: [G] = `thm14_general.tex`, proof of Theorem 5.1 (and Lemma 4.1 for the unaries).

* `reg_unary` : a unary generator, independent of the other unaries of its slot, is a
  nonzerodivisor modulo a sublist all of whose members meeting its slot are unaries
  ([G, Lemma 4.1], last step: independent linear forms).
* `reg_top` : **the zero-error case of `M(d, h)`** ([G, Theorem 5.1], case `μ > 0`): a generator
  of maximal size among those of a sublist `T` containing a slot `j` is a nonzerodivisor modulo
  the rest of `T`, in every square-free degree `I`.  For `I ≠ [d]` the statement `M(d, h)` is
  applied on the spaces `G i × 𝔽_p`, with the relation multiplied by the product of the new
  coordinates of the slots outside `I`; this replaces the use of `F(d')`, `d' < d`, on the proper
  degrees in [G].

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenFree
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
open RestrictedKAP.PIT.RanSteps.Three (cdim)

section Ext

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- The projection `∏ (G i × 𝔽_p) → ∏ G i`. -/
def prj (p : ℕ) (x : ∀ i, G i × ZMod p) : ∀ i, G i := fun i => (x i).1

/-- The point `(x_i, 0)` (`i ∈ I`), `(0, 1)` (`i ∉ I`) of `∏ (G i × 𝔽_p)`. -/
def emb (p : ℕ) (I : Finset ι) (x : ∀ i, G i) : ∀ i, G i × ZMod p :=
  fun i => if i ∈ I then (x i, 0) else (0, 1)

theorem fo_prj {A : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p A f) :
    IsFormOn p A (fun x : ∀ i, G i × ZMod p => f (prj p x)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
  · show (x i).1 = (y i).1
    rw [h i hi]
  · have key : ∀ w : G i × ZMod p, prj p (Function.update x i w) =
        Function.update (prj p x) i w.1 := by
      intro w
      funext j
      exact Function.apply_update (fun j (w : G j × ZMod p) => w.1) x i w j
    simp only [key, Prod.fst_add]
    exact hf.2 i hi _ _ _

theorem fo_emb (I : Finset ι) {A : Finset ι} {f : (∀ i, G i × ZMod p) → ZMod p}
    (hf : IsFormOn p A f) : IsFormOn p (A ∩ I) (fun x : ∀ i, G i => f (emb p I x)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
  · unfold emb
    by_cases hI : i ∈ I
    · rw [if_pos hI, if_pos hI, h i (Finset.mem_inter.2 ⟨hi, hI⟩)]
    · rw [if_neg hI, if_neg hI]
  · obtain ⟨hiA, hiI⟩ := Finset.mem_inter.1 hi
    have key : ∀ w : G i, emb p I (Function.update x i w) =
        Function.update (emb p I x) i (w, 0) := by
      intro w
      funext j
      by_cases hj : j = i
      · subst hj
        simp [emb, hiI]
      · simp [emb, Function.update_of_ne hj]
    simp only [key]
    have e : ((a + b, 0) : G i × ZMod p) = (a, 0) + (b, 0) := by simp
    rw [e]
    exact hf.2 i hiA _ _ _

theorem prj_emb_of_mem (I : Finset ι) (x : ∀ i, G i) {i : ι} (hi : i ∈ I) :
    prj p (emb p I x) i = x i := by
  simp [prj, emb, hi]

theorem prj_emb_of_notMem (I : Finset ι) (x : ∀ i, G i) {i : ι} (hi : i ∉ I) :
    prj p (emb p I x) i = 0 := by
  simp [prj, emb, hi]

/-- A form vanishes at a point with a zero coordinate in its support. -/
theorem fo_zero_at {A : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p A f) {i : ι}
    (hi : i ∈ A) {x : ∀ i, G i} (hx : x i = 0) : f x = 0 := by
  have := hf.map_update_zero hi x
  rwa [← hx, Function.update_eq_self] at this

/-- The product of the new coordinates of the slots outside `I`. -/
def xi (p : ℕ) (I : Finset ι) [Fintype ι] (x : ∀ i, G i × ZMod p) : ZMod p :=
  ∏ i ∈ Iᶜ, (x i).2

theorem fo_xi [Fintype ι] (I : Finset ι) :
    IsFormOn p Iᶜ (xi p I : (∀ i, G i × ZMod p) → ZMod p) := by
  have h := fo_prod (p := p) (G := fun i => G i × ZMod p) (J := fun i : ι => ({i} : Finset ι))
    (g := fun i x => (x i).2) (K := Iᶜ)
    (fun i _ => fo_ext (fo_slot i (LinearMap.snd (ZMod p) (G i) (ZMod p))) fun x => rfl)
    (fun a _ b _ hab => by
      show Disjoint ({a} : Finset ι) {b}
      simpa using hab)
  rwa [Finset.biUnion_singleton_eq_self] at h

theorem xi_emb [Fintype ι] (I : Finset ι) (x : ∀ i, G i) : xi p I (emb p I x) = 1 := by
  unfold xi
  refine Finset.prod_eq_one fun i hi => ?_
  simp [emb, Finset.mem_compl.1 hi]

/-- Slopes pass to the spaces `G i × 𝔽_p`. -/
theorem slope_ext {κ : Type} [Fintype κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
    {S : Finset κ} {A : Finset ι} {s : ℝ} (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (h : Slope J g S A (tb p G) s) :
    Slope J (fun k (x : ∀ i, G i × ZMod p) => g k (prj p x)) S A
      (tb p (fun i => G i × ZMod p)) s := by
  intro W hW hpos
  obtain ⟨c, hc, hr⟩ := h W hW hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  obtain ⟨β, ε, hβ, hε, he⟩ := hrel
  have hgA : ∀ k ∈ S, J k ⊆ A → ∀ x : ∀ i, G i, g k (prj p (emb p A x)) = g k x := by
    intro k hk hkA x
    exact (hg k hk).1 _ _ fun i hi => prj_emb_of_mem A x (hkA hi)
  refine ⟨fun x => β (emb p A x), fun x => ε (emb p A x), ?_, ?_, fun x _ => ?_⟩
  · obtain ⟨ψ, hψ, hβx⟩ := hβ
    refine ⟨fun k x => ψ k (emb p A x), fun k hk hkA => ?_, fun x _ => ?_⟩
    · refine fo_congr ?_ (fo_emb A (hψ k hk hkA))
      ext i
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · beta_reduce
      rw [hβx (emb p A x) (onS_top _ _)]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      beta_reduce
      rw [hgA k (Finset.mem_filter.1 h1).1 h2]
  · obtain ⟨r0, h0, B, β', γ, hB, hE⟩ := hε
    refine ⟨r0, h0, B, fun s x => β' s (emb p A x), fun s x => γ s (emb p A x), fun s => ?_,
      fun x => hE (emb p A x)⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB s
    refine ⟨h1, h2, h3, fo_congr (Finset.inter_eq_left.2 h1) (fo_emb A h4),
      fo_congr ?_ (fo_emb A h5)⟩
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · have := he (emb p A x) (onS_top _ _)
    beta_reduce at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hkA : J k = A
    · rw [hgA k hk hkA.le]
    · rw [hW c hc k fun h' => hkA h'.2, zero_mul, zero_mul]

end Ext

section Unary

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- A vector of slot `i` on which a given unary generator is `1` and the other unary generators
of the slot vanish (independent unaries). -/
theorem exists_dual (L : FormList p G) (hU : L.UnaryIndependent) {k₀ : Fin L.m} {i : ι}
    (hk₀ : L.supp k₀ = {i}) :
    ∃ v : G i, (∀ x, L.form k₀ (Function.update x i v) = 1) ∧
      ∀ l, l ≠ k₀ → L.supp l = {i} → ∀ x, L.form l (Function.update x i v) = 0 := by
  classical
  have hf : ∀ k : {k : Fin L.m // L.supp k = {i}}, IsFormOn p {i} (L.form k) :=
    fun k => fo_congr k.2 (L.isForm k)
  set Φ : G i →ₗ[ZMod p] ({k : Fin L.m // L.supp k = {i}} → ZMod p) :=
    LinearMap.pi (fun k => slotL (hf k)) with hΦ
  have hΦx : ∀ (k : {k : Fin L.m // L.supp k = {i}}) (x : ∀ i, G i) (v : G i),
      Φ v k = L.form k (Function.update x i v) := by
    intro k x v
    have := slotL_eq (hf k) (Function.update x i v)
    rw [Function.update_self] at this
    rw [← this]
    rfl
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set c : {k : Fin L.m // L.supp k = {i}} → ZMod p :=
      fun k => f (fun j => if k = j then 1 else 0) with hc
    have hsum : ∑ k, c k • L.form k = 0 := by
      funext x
      have h1 : f (Φ (x i)) = 0 := LinearMap.mem_ker.1 (hfle (LinearMap.mem_range_self _ _))
      rw [LinearMap.pi_apply_eq_sum_univ f (Φ (x i))] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΦx k x (x i), Function.update_eq_self, smul_eq_mul]
      ring
    have hc0 := Fintype.linearIndependent_iff.1 (hU i) c hsum
    apply hf0
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hc0 k
    simp only [hc] at this
    rw [this, smul_zero]
  obtain ⟨v, hv⟩ := hsurj (Pi.single ⟨k₀, hk₀⟩ 1)
  refine ⟨v, fun x => ?_, fun l hl hli x => ?_⟩
  · rw [← hΦx ⟨k₀, hk₀⟩ x v, hv, Pi.single_eq_same]
  · rw [← hΦx ⟨l, hli⟩ x v, hv, Pi.single_eq_of_ne]
    exact fun h => hl (congrArg Subtype.val h)

/-- **The unary step** ([G, Lemma 4.1], independent linear forms): a unary generator is a
nonzerodivisor modulo a sublist whose members meeting its slot are unaries. -/
theorem reg_unary (L : FormList p G) (hU : L.UnaryIndependent) {T : Finset (Fin L.m)}
    {k₀ : Fin L.m} {i : ι} (hk₀ : L.supp k₀ = {i})
    (hT : ∀ l ∈ T, i ∈ L.supp l → L.supp l = {i}) : Reg L.supp L.form T k₀ := by
  classical
  intro I hkI b hb hmem
  obtain ⟨v, hv1, hv0⟩ := exists_dual L hU hk₀
  obtain ⟨ψ, hψ, hx⟩ := hmem
  refine idl_of_finset ((T.erase k₀).filter (fun l => L.supp l ⊆ I ∧ i ∉ L.supp l)) id
    (fun l x => ψ l (Function.update x i v)) (fun l hl => ?_) (fun x _ => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hl
    refine ⟨h1, fun a ha => ?_, ?_⟩
    · rw [hk₀]
      exact Finset.mem_sdiff.2 ⟨h2 ha, by
        rw [Finset.mem_singleton]
        rintro rfl
        exact h3 ha⟩
    · refine fo_congr ?_ (fo_fix (hψ l h1 h2) i v)
      rw [hk₀]
      ext a
      simp only [Finset.mem_sdiff, id]
      tauto
  · have h1 := hx (Function.update x i v) (onS_top _ _)
    beta_reduce at h1
    rw [hv1, one_mul, fo_update_out hb (by rw [hk₀]; simp) x v] at h1
    rw [h1, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    by_cases h2 : L.supp l ⊆ I
    · by_cases h3 : i ∈ L.supp l
      · rw [if_pos h2, if_neg (fun h => h.2 h3),
          hv0 l (Finset.ne_of_mem_erase hl) (hT l (Finset.mem_of_mem_erase hl) h3), zero_mul]
      · rw [if_pos h2, if_pos ⟨h2, h3⟩, fo_update_out (L.isForm l) h3]
        rfl
    · rw [if_neg h2, if_neg (fun h => h2 h.1)]

end Unary

section Top

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

/-- **The zero-error case of `M(d, h)`** ([G, Theorem 5.1], case `μ > 0`, in every square-free
degree).  Let `T` be a proper sublist with slopes `≥ Lsl A ≥ ϑ`, `j` a slot and `k₀ ∈ T` a
generator containing `j` of maximal size `h` among the generators of `T` containing `j`.  If
`M(d, h)` holds with threshold `ϑ`, then `g_{k₀}` is a nonzerodivisor modulo `T ∖ {k₀}` in every
square-free degree. -/
theorem reg_top {T : Finset κ} {k₀ : κ} (hk₀ : k₀ ∈ T)
    (hg : ∀ k ∈ T, IsFormOn p (J k) (g k))
    (hprop : ∀ k ∈ T, (J k).Nonempty ∧ J k ≠ Finset.univ) {j : ι} (hj : j ∈ J k₀)
    (hmax : ∀ k ∈ T, j ∈ J k → (J k).card ≤ (J k₀).card) {C ϑ : ℝ}
    (hM : MFull p ι (J k₀).card C ϑ) (Lsl : Finset ι → ℝ) (hL : ∀ A, ϑ ≤ Lsl A)
    (hsl : ∀ A, 2 ≤ A.card → Slope J g T A (tb p G) (Lsl A)) : Reg J g T k₀ := by
  classical
  intro I hkI b hb hmem
  obtain ⟨ψ, hψ, hx⟩ := hmem
  set g' : κ → (∀ i, G i × ZMod p) → ZMod p := fun k x => g k (prj p x) with hg'
  set a : κ → (∀ i, G i × ZMod p) → ZMod p := fun k x =>
    if k = k₀ then b (prj p x) * xi p I x
    else if J k ⊆ I then - (ψ k (prj p x) * xi p I x) else 0 with ha
  have hun : ∀ k, J k ⊆ I → (I \ J k) ∪ Iᶜ = (J k)ᶜ := by
    intro k hk
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact fun h' => h (hk h')
    · intro h
      by_cases hi : i ∈ I
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr hi
  have hdis : ∀ k, Disjoint (I \ J k) Iᶜ := by
    intro k
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact Finset.mem_compl.1 hi' (Finset.mem_sdiff.1 hi).1
  have haf : ∀ k ∈ T, IsFormOn p (J k)ᶜ (a k) := by
    intro k hk
    by_cases hkk : k = k₀
    · subst hkk
      refine fo_ext (fo_mul (hdis k) (hun k hkI) (fo_prj hb) (fo_xi I)) fun x => ?_
      simp only [ha, if_true]
    · by_cases hkI' : J k ⊆ I
      · refine fo_ext (fo_neg (fo_mul (hdis k) (hun k hkI')
          (fo_prj (hψ k (Finset.mem_erase.2 ⟨hkk, hk⟩) hkI')) (fo_xi I))) fun x => ?_
        simp only [ha, if_neg hkk, if_pos hkI']
      · refine fo_ext (fo_zero _) fun x => ?_
        simp only [ha, if_neg hkk, if_neg hkI']
  have hrel : ∀ x : ∀ i, G i × ZMod p, OnS Finset.univ (tb p (fun i => G i × ZMod p)) x →
      ∑ k ∈ T, g' k x * a k x = (fun _ => (0 : ZMod p)) x := by
    intro x _
    have e := hx (prj p x) (onS_top _ _)
    rw [Finset.sum_filter] at e
    rw [← Finset.add_sum_erase T _ hk₀]
    have h1 : ∑ k ∈ T.erase k₀, g' k x * a k x =
        - (xi p I x * ∑ k ∈ T.erase k₀, if J k ⊆ I then g k (prj p x) * ψ k (prj p x) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [ha, hg', if_neg (Finset.ne_of_mem_erase hk)]
      split_ifs
      · ring
      · ring
    rw [h1, ← e]
    simp only [ha, hg', if_true]
    ring
  have hE0 : PartitionRankLE p (fun _ : (∀ i, G i × ZMod p) => (0 : ZMod p)) 0 :=
    ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun x => by simp⟩
  obtain ⟨r, hr1, hr2⟩ := hM (fun i => G i × ZMod p) κ J g' T (tb p (fun i => G i × ZMod p))
    Lsl j a (fun _ => 0) 0 (fun k hk => fo_prj (hg k hk)) hprop hL
    (fun A hA => slope_ext hg (hsl A hA)) hmax haf hE0 hrel
  have hcd : ∀ i : ι, cdim (⊤ : Submodule (ZMod p) (G i × ZMod p)) (⊤ : Submodule (ZMod p) (G i × ZMod p)) = 0 := by
    intro i
    unfold cdim
    rw [inf_idem]
    exact Nat.sub_self _
  have hsum0 : ∑ I' ∈ (T.filter fun k => j ∈ J k ∧ (J k).card = (J k₀).card).image J, r I' = 0 := by
    have h1 : ((∑ I' ∈ (T.filter fun k => j ∈ J k ∧ (J k).card = (J k₀).card).image J, r I' : ℕ) : ℝ)
        ≤ 0 := by
      refine hr2.trans (le_of_eq ?_)
      simp only [hcd, Finset.sum_const_zero, Nat.cast_zero, zero_mul, add_zero, mul_zero]
    exact Nat.le_zero.1 (by exact_mod_cast h1)
  have hr0 : r (J k₀) = 0 := Finset.sum_eq_zero_iff.1 hsum0 _
    (Finset.mem_image.2 ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hj, rfl⟩, rfl⟩)
  have htrk := hr1 (J k₀) hj rfl
  rw [hr0] at htrk
  obtain ⟨r', hr', Cc, bb, γ, Q, -, hQ, hP⟩ := htrk
  obtain rfl : r' = 0 := Nat.le_zero.1 hr'
  have hk₀f : k₀ ∈ T.filter (fun k => J k = J k₀) := Finset.mem_filter.2 ⟨hk₀, rfl⟩
  obtain ⟨φ, hφ, hQx⟩ := hQ k₀ hk₀f
  have hPx := hP k₀ hk₀f
  refine idl_of_finset ((T.erase k₀).filter (fun k => J k ⊆ I \ J k₀)) id
    (fun k x => φ k (emb p I x)) (fun k hk => ?_) (fun x _ => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    have hsub : J k ⊆ (J k₀)ᶜ := fun i hi =>
      Finset.mem_compl.2 (Finset.mem_sdiff.1 (h2 hi)).2
    refine ⟨h1, h2, fo_congr ?_ (fo_emb I (hφ k (Finset.mem_of_mem_erase h1) hsub))⟩
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, id]
    tauto
  · have e1 := hPx (emb p I x) (onS_top _ _)
    have e2 := hQx (emb p I x) (onS_top _ _)
    have hbx : b (prj p (emb p I x)) = b x :=
      hb.1 _ _ fun i hi => prj_emb_of_mem I x (Finset.mem_sdiff.1 hi).1
    simp only [ha, if_true, xi_emb, mul_one, hbx, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] at e1
    rw [e1, e2, Finset.sum_filter, Finset.sum_filter]
    have hk₀0 : (if J k₀ ⊆ I \ J k₀ then g (id k₀) x * φ k₀ (emb p I x) else 0) = 0 := by
      rw [if_neg]
      intro h
      obtain ⟨i, hi⟩ := (hprop k₀ hk₀).1
      exact (Finset.mem_sdiff.1 (h hi)).2 hi
    rw [Finset.sum_erase (s := T)
      (f := fun a => if J a ⊆ I \ J k₀ then g (id a) x * φ a (emb p I x) else 0) hk₀0]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h1 : J k ⊆ (J k₀)ᶜ
    · by_cases h2 : J k ⊆ I
      · have h3 : J k ⊆ I \ J k₀ := fun i hi =>
          Finset.mem_sdiff.2 ⟨h2 hi, Finset.mem_compl.1 (h1 hi)⟩
        rw [if_pos h1, if_pos h3]
        simp only [hg', id]
        rw [(hg k hk).1 _ _ fun i hi => prj_emb_of_mem I x (h2 hi)]
      · have h3 : ¬ J k ⊆ I \ J k₀ := fun h => h2 fun i hi => (Finset.mem_sdiff.1 (h hi)).1
        rw [if_pos h1, if_neg h3]
        obtain ⟨i, hi, hiI⟩ := Finset.not_subset.1 h2
        simp only [hg']
        rw [fo_zero_at (hg k hk) hi (prj_emb_of_notMem I x hiI), zero_mul]
    · have h3 : ¬ J k ⊆ I \ J k₀ := fun h => h1 fun i hi =>
        Finset.mem_compl.2 (Finset.mem_sdiff.1 (h hi)).2
      rw [if_neg h1, if_neg h3]

end Top

end RestrictedKAP.PIT.GenFree
