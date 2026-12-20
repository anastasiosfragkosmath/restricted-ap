module

public import RestrictedKAP.PIT.GenCoreR7
public import RestrictedKAP.PIT.GenFreeMain

/-!
# The reinsertion step: regular generators for lists of small marked degree

References: [R] = `thm14_reinsertion.tex`, Lemma 3.1 (freeness below marked degree `h`) and
Lemma 3.2 (a generator-free slot); [G] = `thm14_general.tex`, Lemmas 4.1, 4.3, Theorem 5.1.

Freeness is used in its regular-sequence form (`GenFree.Reg`, see `GenFreeAlg.lean`): every
nonempty sublist `T` contains a generator which is a nonzerodivisor modulo the rest of `T` in
every square-free degree.

* `exists_dual'`, `reg_unary'` : the unary step ([G, Lemma 4.1]) for a list in the internal
  language (`UnInd`).
* `reg_ext_slot` : a slot `j` lying in no support of `T`: the nonzerodivisor property in the
  degrees `I ∌ j` gives it in all degrees ([R, Lemma 3.2], case `j' ∈ D`).
* `reg_full` : a generator of full support `A` is a nonzerodivisor in degree `A` if the slope at
  `A` is `≥ 0` ([G, Lemma 4.3]).
* `idl_pull`, `idl_push`, `slope_pull`, `reg_pull` : transport between the slots `ι` and
  `Fin q` along an injection `e : Fin q → ι` (whole spaces).
* `reg_exists` : **[R, Lemma 3.1] and [R, Lemma 3.2] in regular-sequence form**: from `LowM p d`
  (the statements `M(d', ·)`, `d' < d`) and `M(d, h')`, `2 ≤ h' < h`, there is a threshold `L`
  such that every nonempty sublist `T` of a proper list with independent unaries, slopes `≥ L`
  and all generators through a slot `j` of degree `< h` contains a regular generator.
  (For `h = 2` the hypothesis on `M(d, ·)` is empty and the generators through `j` are unaries:
  this is the situation of [R, Lemma 3.2].)

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenRIn
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree

section Unary

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

/-- A vector of slot `i` on which a given unary generator is `1` and the other unary generators
of the slot vanish (independent unaries). -/
theorem exists_dual' {T : Finset κ} (hg : ∀ k ∈ T, IsFormOn p (J k) (g k))
    (hU : UnInd J g T (tb p G)) {k₀ : κ} (hk₀T : k₀ ∈ T) {i : ι} (hk₀ : J k₀ = {i}) :
    ∃ v : G i, (∀ x, g k₀ (Function.update x i v) = 1) ∧
      ∀ l ∈ T, l ≠ k₀ → J l = {i} → ∀ x, g l (Function.update x i v) = 0 := by
  classical
  have hf : ∀ k : {k : κ // k ∈ T ∧ J k = {i}}, IsFormOn p {i} (g k) :=
    fun k => fo_congr k.2.2 (hg k k.2.1)
  set Φ : G i →ₗ[ZMod p] ({k : κ // k ∈ T ∧ J k = {i}} → ZMod p) :=
    LinearMap.pi (fun k => slotL (hf k)) with hΦ
  have hΦx : ∀ (k : {k : κ // k ∈ T ∧ J k = {i}}) (x : ∀ i, G i) (v : G i),
      Φ v k = g k (Function.update x i v) := by
    intro k x v
    have := slotL_eq (hf k) (Function.update x i v)
    rw [Function.update_self] at this
    rw [← this]
    rfl
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set c' : {k : κ // k ∈ T ∧ J k = {i}} → ZMod p :=
      fun k => f (fun j => if k = j then 1 else 0) with hc'
    set c : κ → ZMod p := fun k => if h : k ∈ T ∧ J k = {i} then c' ⟨k, h⟩ else 0 with hc
    have hsum : ∀ x, OnS {i} (tb p G) x → ∑ k ∈ T, c k * g k x = 0 := by
      intro x _
      have h1 : f (Φ (x i)) = 0 := LinearMap.mem_ker.1 (hfle (LinearMap.mem_range_self _ _))
      rw [LinearMap.pi_apply_eq_sum_univ f (Φ (x i))] at h1
      have h2 : ∑ k ∈ T, c k * g k x = ∑ k ∈ T.filter (fun k => J k = {i}), c k * g k x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        by_cases hki : J k = {i}
        · rw [if_pos hki]
        · rw [if_neg hki, hc]
          simp only
          rw [dif_neg (fun h => hki h.2), zero_mul]
      rw [h2, Finset.sum_subtype (T.filter (fun k => J k = {i}))
        (p := fun k => k ∈ T ∧ J k = {i}) (fun k => by simp) (fun k => c k * g k x), ← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΦx k x (x i), Function.update_eq_self, smul_eq_mul, hc]
      simp only
      rw [dif_pos k.2]
      simp only [hc', Subtype.coe_eta]
      ring
    have hc0 := hU i c (fun k hk => by rw [hc]; simp only; rw [dif_neg hk]) hsum
    apply hf0
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hc0 k
    rw [hc] at this
    simp only at this
    rw [dif_pos k.2] at this
    simp only [hc'] at this
    rw [this, smul_zero]
  obtain ⟨v, hv⟩ := hsurj (Pi.single ⟨k₀, hk₀T, hk₀⟩ 1)
  refine ⟨v, fun x => ?_, fun l hlT hl hli x => ?_⟩
  · rw [← hΦx ⟨k₀, hk₀T, hk₀⟩ x v, hv, Pi.single_eq_same]
  · rw [← hΦx ⟨l, hlT, hli⟩ x v, hv, Pi.single_eq_of_ne]
    exact fun h => hl (congrArg Subtype.val h)

/-- **The unary step** ([G, Lemma 4.1], independent linear forms): a unary generator is a
nonzerodivisor modulo a sublist whose members meeting its slot are unaries. -/
theorem reg_unary' {T : Finset κ} (hg : ∀ k ∈ T, IsFormOn p (J k) (g k))
    (hU : UnInd J g T (tb p G)) {k₀ : κ} (hk₀T : k₀ ∈ T) {i : ι} (hk₀ : J k₀ = {i})
    (hT : ∀ l ∈ T, i ∈ J l → J l = {i}) : Reg J g T k₀ := by
  classical
  intro I hkI b hb hmem
  obtain ⟨v, hv1, hv0⟩ := exists_dual' hg hU hk₀T hk₀
  obtain ⟨ψ, hψ, hx⟩ := hmem
  refine idl_of_finset ((T.erase k₀).filter (fun l => J l ⊆ I ∧ i ∉ J l)) id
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
    by_cases h2 : J l ⊆ I
    · by_cases h3 : i ∈ J l
      · rw [if_pos h2, if_neg (fun h => h.2 h3),
          hv0 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)
            (hT l (Finset.mem_of_mem_erase hl) h3), zero_mul]
      · rw [if_pos h2, if_pos ⟨h2, h3⟩,
          fo_update_out (hg l (Finset.mem_of_mem_erase hl)) h3]
        rfl
    · rw [if_neg h2, if_neg (fun h => h2 h.1)]

end Unary

section Slot

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

/-- **A generator-free slot** ([R, Lemma 3.2], case `j' ∈ D`): if the slot `j` lies in no support
of `T`, the nonzerodivisor property in the degrees `I ∌ j` gives it in every degree (expansion in
a basis of the linear forms of slot `j`). -/
theorem reg_ext_slot {T : Finset κ} {k₀ : κ} (hg : ∀ k ∈ T, IsFormOn p (J k) (g k))
    (hk₀ : k₀ ∈ T) {j : ι} (hj : ∀ k ∈ T, j ∉ J k)
    (h : ∀ I : Finset ι, j ∉ I → J k₀ ⊆ I → ∀ b : (∀ i, G i) → ZMod p,
      IsFormOn p (I \ J k₀) b → (fun x => g k₀ x * b x) ∈ Idl J g (T.erase k₀) I (tb p G) →
      b ∈ Idl J g (T.erase k₀) (I \ J k₀) (tb p G)) : Reg J g T k₀ := by
  classical
  intro I hkI b hb hmem
  by_cases hjI : j ∈ I
  swap
  · exact h I hjI hkI b hb hmem
  have hjk : j ∉ J k₀ := hj k₀ hk₀
  have hjb : j ∈ I \ J k₀ := Finset.mem_sdiff.2 ⟨hjI, hjk⟩
  set bs := Module.finBasis (ZMod p) (G j) with hbs
  obtain ⟨ψ, hψ, hx⟩ := hmem
  -- the components
  have hbt : ∀ t, (fun x => b (Function.update x j (bs t))) ∈
      Idl J g (T.erase k₀) (I.erase j \ J k₀) (tb p G) := by
    intro t
    refine h (I.erase j) (Finset.notMem_erase j I)
      (fun a ha => Finset.mem_erase.2 ⟨fun e => hjk (e ▸ ha), hkI ha⟩) _ ?_ ?_
    · refine fo_congr ?_ (fo_fix hb j (bs t))
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      tauto
    · refine idl_of_finset ((T.erase k₀).filter (fun l => J l ⊆ I)) id
        (fun l x => ψ l (Function.update x j (bs t))) (fun l hl => ?_) (fun x _ => ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
        have hjl : j ∉ J l := hj l (Finset.mem_of_mem_erase h1)
        refine ⟨h1, fun a ha => Finset.mem_erase.2 ⟨fun e => hjl (e ▸ ha), h2 ha⟩, ?_⟩
        refine fo_congr ?_ (fo_fix (hψ l h1 h2) j (bs t))
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, id]
        tauto
      · have h1 := hx (Function.update x j (bs t)) (onS_top _ _)
        beta_reduce at h1
        rw [fo_update_out (hg k₀ hk₀) hjk] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [fo_update_out (hg l (Finset.mem_of_mem_erase (Finset.mem_filter.1 hl).1))
          (hj l (Finset.mem_of_mem_erase (Finset.mem_filter.1 hl).1))]
        rfl
  have hterm : ∀ t, (fun x => b (Function.update x j (bs t)) * bs.coord t (x j)) ∈
      Idl J g (T.erase k₀) (I \ J k₀) (tb p G) := by
    intro t
    refine idl_mul (hbt t) (fo_slot j (bs.coord t)) ?_ ?_ (fun k hk _ => hk) (fun i => le_rfl)
    · rw [Finset.disjoint_singleton_right]
      intro h'
      exact Finset.notMem_erase j I (Finset.mem_sdiff.1 h').1
    · ext a
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (⟨⟨_, h1⟩, h2⟩ | rfl)
        · exact ⟨h1, h2⟩
        · exact ⟨hjI, hjk⟩
      · rintro ⟨h1, h2⟩
        by_cases haj : a = j
        · exact Or.inr haj
        · exact Or.inl ⟨⟨haj, h1⟩, h2⟩
  refine idl_congr (idl_sum Finset.univ _ fun t _ => hterm t) fun x _ => ?_
  have hlin := lin_of_form hb hjb x
  have e1 : b x = hlin.mk' _ (x j) := by
    show b x = b (Function.update x j (x j))
    rw [Function.update_eq_self]
  rw [e1]
  conv_lhs => rw [← bs.sum_repr (x j)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **A full-support generator** ([G, Lemma 4.3]): if the slope at `A = J k₀` is `≥ 0`, then
`g_{k₀}` is a nonzerodivisor modulo the rest of `T` in the degree `A`. -/
theorem reg_full {T : Finset κ} {k₀ : κ} (hg : ∀ k ∈ T, IsFormOn p (J k) (g k)) (hk₀ : k₀ ∈ T)
    {L : ℝ} (hL : 0 ≤ L) (hsl : Slope J g T (J k₀) (tb p G) L) {b : (∀ i, G i) → ZMod p}
    (hb : IsFormOn p (J k₀ \ J k₀) b)
    (hmem : (fun x => g k₀ x * b x) ∈ Idl J g (T.erase k₀) (J k₀) (tb p G)) :
    b ∈ Idl J g (T.erase k₀) (J k₀ \ J k₀) (tb p G) := by
  classical
  obtain ⟨ψ, hψ, hx⟩ := hmem
  set A := J k₀ with hA
  have hconst : ∀ {f : (∀ i, G i) → ZMod p}, IsFormOn p (A \ A) f → ∀ x, f x = f 0 :=
    fun hf x => hf.1 _ _ fun i hi => absurd hi (by simp)
  set cc : κ → ZMod p := fun k =>
    if k = k₀ then b 0 else if k ∈ T ∧ J k = A then - ψ k 0 else 0 with hcc
  have hsum : ∀ x, ∑ k ∈ T, cc k * g k x =
      ∑ l ∈ (T.erase k₀).filter (fun l => J l ⊂ A), g l x * ψ l x := by
    intro x
    have h1 := hx x (onS_top _ _)
    beta_reduce at h1
    rw [hconst hb x, Finset.sum_filter] at h1
    rw [← Finset.add_sum_erase T _ hk₀, Finset.sum_filter]
    have e0 : cc k₀ = b 0 := by rw [hcc]; simp
    rw [e0, mul_comm, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hne, hlT⟩ := Finset.mem_erase.1 hl
    have e1 : cc l = if J l = A then - ψ l 0 else 0 := by
      rw [hcc]
      simp only
      rw [if_neg hne]
      by_cases h' : J l = A
      · rw [if_pos ⟨hlT, h'⟩, if_pos h']
      · rw [if_neg (fun h'' => h' h''.2), if_neg h']
    rw [e1]
    by_cases h1 : J l = A
    · have h2 : ¬ J l ⊂ A := fun h' => h'.ne h1
      have h3 := hψ l hl h1.le
      rw [h1] at h3
      rw [if_pos h1.le, if_pos h1, if_neg h2, hconst h3 x]
      ring
    · by_cases h2 : J l ⊆ A
      · rw [if_pos h2, if_neg h1, if_pos (Finset.ssubset_iff_subset_ne.2 ⟨h2, h1⟩)]
        ring
      · rw [if_neg h2, if_neg h1, if_neg (fun h' => h2 h'.1)]
        ring
  have hlow : ∀ a : ZMod p, (fun x => ∑ k ∈ T, (a • cc) k * g k x) ∈
      Idl J g (T.filter (fun k => J k ⊂ A)) A (tb p G) := by
    intro a
    refine idl_of_finset ((T.erase k₀).filter (fun l => J l ⊂ A)) id (fun l x => a * ψ l x)
      (fun l hl => ?_) (fun x _ => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h1, h2⟩, h2.1,
        fo_smul a (hψ l h1 h2.1)⟩
    · have : ∑ k ∈ T, (a • cc) k * g k x = a * ∑ k ∈ T, cc k * g k x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
      rw [this, hsum x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [id]; ring
  have hcc0 : cc = 0 := by
    by_contra hne
    set W : Submodule (ZMod p) (κ → ZMod p) := Submodule.span (ZMod p) {cc} with hW
    have hW1 : ∀ c ∈ W, ∀ k, ¬ (k ∈ T ∧ J k = A) → c k = 0 := by
      intro c hc k hk
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
      have : cc k = 0 := by
        rw [hcc]
        simp only
        rw [if_neg (fun e => hk (by subst e; exact ⟨hk₀, rfl⟩)), if_neg hk]
      simp [this]
    have hpos : 0 < finrank (ZMod p) W := by
      rw [hW, finrank_span_singleton hne]
      exact Nat.one_pos
    obtain ⟨c, hc, hr⟩ := hsl W hW1 hpos
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have h0 := hr 0 ⟨_, fun _ => 0, hlow a, prOn_zero A, fun x _ => by simp⟩
    have h1 : (0 : ℝ) ≤ L * (finrank (ZMod p) W : ℝ) := mul_nonneg hL (Nat.cast_nonneg _)
    have h2 : L * (finrank (ZMod p) W : ℝ) < 0 := by exact_mod_cast h0
    exact absurd h1 (not_le.2 h2)
  have hb0 : b 0 = 0 := by
    have := congrFun hcc0 k₀
    rw [hcc] at this
    simpa using this
  refine idl_congr idl_zero fun x _ => ?_
  rw [hconst hb x, hb0]

end Slot

section Transport

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {q : ℕ} {e : Fin q → ι}
  {κ : Type} {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

/-- The transported supports. -/
abbrev Jt (e : Fin q → ι) (J : κ → Finset ι) : κ → Finset (Fin q) := fun k => preT e (J k)

/-- The transported generators (on the whole spaces of the slots `e a`). -/
abbrev gt (e : Fin q → ι) (g : κ → (∀ i, G i) → ZMod p) :
    κ → (∀ a, tb p G (e a)) → ZMod p := fun k y => g k (upT e y)

theorem preT_mono {B B' : Finset ι} (h : B ⊆ B') : preT e B ⊆ preT e B' :=
  fun a ha => mem_preT.2 (h (mem_preT.1 ha))

theorem idl_pull (he : Function.Injective e) {S : Finset κ} {A : Finset ι}
    {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A (tb p G)) :
    (fun y : ∀ a, tb p G (e a) => α (upT e y)) ∈
      Idl (Jt e J) (gt e g) S (preT e A) (tb p _) := by
  classical
  obtain ⟨ψ, hψ, hα⟩ := h
  refine idl_of_finset (S.filter (fun k => J k ⊆ A)) id (fun k y => ψ k (upT e y))
    (fun k hk => ?_) (fun y _ => hα _ (onS_top _ _))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  refine ⟨h1, preT_mono h2, ?_⟩
  have := fo_pull (K := tb p G) he (hψ k h1 h2)
  rwa [preT_sdiff] at this

theorem idl_push (he : Function.Injective e) {π : ∀ i, G i →ₗ[ZMod p] tb p G i}
    (hπ : ∀ i (y : tb p G i), π i (y : G i) = y) {S : Finset κ} {A' : Finset (Fin q)}
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hJ : ∀ k ∈ S, ∀ i ∈ J k, ∃ a, e a = i)
    {β : (∀ a, tb p G (e a)) → ZMod p}
    (h : β ∈ Idl (Jt e J) (gt e g) S A' (tb p _)) :
    (fun x => β (dnT π e x)) ∈ Idl J g S (A'.image e) (tb p G) := by
  classical
  obtain ⟨ψ, hψ, hβ⟩ := h
  refine idl_of_finset (S.filter (fun k => Jt e J k ⊆ A')) id (fun k x => ψ k (dnT π e x))
    (fun k hk => ?_) (fun x _ => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    refine ⟨h1, fun i hi => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := hJ k h1 i hi
      exact Finset.mem_image_of_mem e (h2 (mem_preT.2 hi))
    · refine fo_congr ?_ (fo_push he π (hψ k h1 h2))
      ext i
      simp only [Finset.mem_image, Finset.mem_sdiff, mem_preT, id]
      constructor
      · rintro ⟨a, ⟨ha, hna⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hna⟩
      · rintro ⟨⟨a, ha, rfl⟩, hna⟩
        exact ⟨a, ⟨ha, hna⟩, rfl⟩
  · beta_reduce
    rw [hβ _ (onS_top _ _)]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    show g k (upT e (dnT π e x)) * _ = _
    rw [eval_upT_dnT he hπ (hg k h1) (hJ k h1) x (onS_top _ _)]
    rfl

theorem slope_pull [Fintype κ] (he : Function.Injective e)
    {π : ∀ i, G i →ₗ[ZMod p] tb p G i} (hπ : ∀ i (y : tb p G i), π i (y : G i) = y)
    {T : Finset κ} (hg : ∀ k ∈ T, IsFormOn p (J k) (g k))
    (hJ : ∀ k ∈ T, ∀ i ∈ J k, ∃ a, e a = i) {A' : Finset (Fin q)} {L : ℝ}
    (h : Slope J g T (A'.image e) (tb p G) L) :
    Slope (Jt e J) (gt e g) T A' (tb p _) L := by
  classical
  have himg : ∀ k ∈ T, (preT e (J k)).image e = J k := fun k hk =>
    image_preT (hJ k hk) (Finset.Subset.refl _)
  intro W hW hpos
  obtain ⟨c, hc, hr⟩ := h W (fun c hc k hk => hW c hc k fun hk' => hk ⟨hk'.1, by
    rw [← himg k hk'.1]
    exact congrArg (Finset.image e) hk'.2⟩) hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  obtain ⟨β, ε, hβ, hε, hrel⟩ := hrel
  refine ⟨fun x => β (dnT π e x), fun x => ε (dnT π e x), ?_, ?_, fun x _ => ?_⟩
  · have h1 := idl_push he hπ (S := T.filter (fun k => Jt e J k ⊂ A'))
      (fun k hk => hg k (Finset.mem_filter.1 hk).1) (fun k hk => hJ k (Finset.mem_filter.1 hk).1)
      hβ
    refine idl_mono (fun k hk _ => ?_) (fun i => le_rfl) h1
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hk
    refine Finset.mem_filter.2 ⟨h2, ?_⟩
    rw [← himg k h2]
    exact (Finset.image_ssubset_image he).2 h3
  · obtain ⟨r0, h0, As, β', γ', hA, hE⟩ := hε
    refine ⟨r0, h0, fun s => (As s).image e, fun s x => β' s (dnT π e x),
      fun s x => γ' s (dnT π e x), fun s => ?_, fun x => hE _⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hA s
    refine ⟨Finset.image_subset_image h1, h2.image e, ?_, fo_push he π h4, ?_⟩
    · rw [← Finset.image_sdiff _ _ he]
      exact h3.image e
    · rw [← Finset.image_sdiff _ _ he]
      exact fo_push he π h5
  · have := hrel (dnT π e x) (onS_top _ _)
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    show _ = c k * g k (upT e (dnT π e x))
    rw [eval_upT_dnT he hπ (hg k hk) (hJ k hk) x (onS_top _ _)]

/-- The nonzerodivisor property on the slots `Fin q` gives it on `ι` in the degrees contained in
the range of `e`. -/
theorem reg_pull [DecidableEq κ] (he : Function.Injective e) {T : Finset κ} {k₀ : κ}
    (hg : ∀ k ∈ T, IsFormOn p (J k) (g k)) (hJ : ∀ k ∈ T, ∀ i ∈ J k, ∃ a, e a = i)
    (hR : Reg (Jt e J) (gt e g) T k₀) {I : Finset ι} (hI : ∀ i ∈ I, ∃ a, e a = i)
    (hkI : J k₀ ⊆ I) {b : (∀ i, G i) → ZMod p} (hb : IsFormOn p (I \ J k₀) b)
    (hmem : (fun x => g k₀ x * b x) ∈ Idl J g (T.erase k₀) I (tb p G)) :
    b ∈ Idl J g (T.erase k₀) (I \ J k₀) (tb p G) := by
  classical
  obtain ⟨π, hπ⟩ := exists_proj (tb p G)
  have h1 := idl_pull (e := e) he hmem
  have hb' : IsFormOn p (preT e I \ Jt e J k₀) (fun y : ∀ a, tb p G (e a) => b (upT e y)) := by
    have := fo_pull (K := tb p G) he hb
    rwa [preT_sdiff] at this
  have h2 := hR (preT e I) (preT_mono hkI) _ hb' h1
  have h3 := idl_push he hπ (fun k hk => hg k (Finset.mem_of_mem_erase hk))
    (fun k hk => hJ k (Finset.mem_of_mem_erase hk)) h2
  have e1 : (preT e I \ Jt e J k₀).image e = I \ J k₀ := by
    show (preT e I \ preT e (J k₀)).image e = _
    rw [← preT_sdiff]
    exact image_preT hI Finset.sdiff_subset
  rw [e1] at h3
  refine idl_congr h3 fun x _ => ?_
  exact (eval_upT_dnT he hπ hb (fun i hi => hI i (Finset.mem_sdiff.1 hi).1) x
    (onS_top _ _)).symm

end Transport

section Main

variable {p : ℕ} [Fact p.Prime]

/-- **[R, Lemma 3.1] and [R, Lemma 3.2] (regular-sequence form).**  From `LowM p d` and
`M(d, h')`, `2 ≤ h' < h`, a threshold `L ≥ 0` such that: in a proper list on the whole spaces,
with independent unaries, slopes `≥ L`, and all generators through a slot `j` of degree `< h`,
every nonempty sublist `T` contains a generator which is a nonzerodivisor modulo the rest of `T`
in every square-free degree. -/
theorem reg_exists {ι : Type} [Fintype ι] [DecidableEq ι] (hlow : LowM p (Fintype.card ι))
    (h : ℕ) (hM : ∀ h', 2 ≤ h' → h' < h → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h' C ϑ) :
    ∃ L : ℝ, 0 ≤ L ∧
    ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι)
      (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (j : ι),
      (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
      UnInd J g S (tb p G) → (∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L) →
      (∀ k ∈ S, j ∈ J k → (J k).card < h) →
      ∀ T, T ⊆ S → T.Nonempty → ∃ k ∈ T, Reg J g T k := by
  classical
  set d := Fintype.card ι with hd
  -- thresholds at arity `d`
  have hM' : ∀ h', ∃ C ϑ : ℝ, 2 ≤ h' → h' < h → MFull p ι h' C ϑ := by
    intro h'
    by_cases hh : 2 ≤ h' ∧ h' < h
    · obtain ⟨C, ϑ, -, -, hCϑ⟩ := hM h' hh.1 hh.2
      exact ⟨C, ϑ, fun _ _ => hCϑ⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
  choose C1 ϑ1 hC1 using hM'
  -- thresholds at arity `d - 1`
  have hM2 : ∀ h', ∃ C ϑ : ℝ, 2 ≤ h' → h' < d - 1 → 0 < d → MFull p (Fin (d - 1)) h' C ϑ := by
    intro h'
    by_cases hh : 2 ≤ h' ∧ h' < d - 1 ∧ 0 < d
    · obtain ⟨C, ϑ, -, -, hCϑ⟩ := hlow (Fin (d - 1)) (by simp; omega) h' hh.1 (by simp; omega)
      exact ⟨C, ϑ, fun _ _ _ => hCϑ⟩
    · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh⟩
  choose C2 ϑ2 hC2 using hM2
  set thr1 : ℝ := ∑ h' ∈ Finset.range h, |ϑ1 h'| with hthr1
  set thr2 : ℝ := ∑ h' ∈ Finset.range d, |ϑ2 h'| with hthr2
  have h1nn : 0 ≤ thr1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2nn : 0 ≤ thr2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hϑ1 : ∀ h', h' < h → ϑ1 h' ≤ thr1 + thr2 := fun h' hh =>
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun h => |ϑ1 h|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hh))).trans (by linarith)
  have hϑ2 : ∀ h', h' < d → ϑ2 h' ≤ thr1 + thr2 := fun h' hh =>
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun h => |ϑ2 h|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hh))).trans (by linarith)
  refine ⟨thr1 + thr2, by linarith, ?_⟩
  intro G _ _ _ κ _ _ J g S j hg hprop hU hsl hdeg T hTS hTne
  have hgT : ∀ k ∈ T, IsFormOn p (J k) (g k) := fun k hk => hg k (hTS hk)
  have hpropT : ∀ k ∈ T, (J k).Nonempty ∧ J k ≠ Finset.univ := fun k hk => hprop k (hTS hk)
  have hUT : UnInd J g T (tb p G) := by
    intro i c hc h0
    refine hU i c (fun k hk => hc k fun hk' => hk ⟨hTS hk'.1, hk'.2⟩) fun x hx => ?_
    rw [← h0 x hx]
    refine (Finset.sum_subset hTS fun k _ hkT => ?_).symm
    rw [hc k fun hk' => hkT hk'.1, zero_mul]
  have hslT : ∀ A, 2 ≤ A.card → Slope J g T A (tb p G) (thr1 + thr2) :=
    fun A hA => (hsl A hA).mono hTS
  have hdpos : 0 < d := Fintype.card_pos_iff.2 ⟨j⟩
  by_cases hTj : ∃ k ∈ T, j ∈ J k
  · -- a generator through `j`
    have hne : (T.filter fun k => j ∈ J k).Nonempty := by
      obtain ⟨k, hk, hjk⟩ := hTj
      exact ⟨k, Finset.mem_filter.2 ⟨hk, hjk⟩⟩
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ (fun k => (J k).card) hne
    obtain ⟨hk₀T, hjk₀⟩ := Finset.mem_filter.1 hk₀
    have hmax' : ∀ k ∈ T, j ∈ J k → (J k).card ≤ (J k₀).card :=
      fun k hk hjk => hmax k (Finset.mem_filter.2 ⟨hk, hjk⟩)
    by_cases h2 : 2 ≤ (J k₀).card
    · have hlt := hdeg k₀ (hTS hk₀T) hjk₀
      exact ⟨k₀, hk₀T, reg_top hk₀T hgT hpropT hjk₀ hmax' (hC1 _ h2 hlt)
        (fun _ => thr1 + thr2) (fun _ => hϑ1 _ hlt) hslT⟩
    · have hc1 : (J k₀).card = 1 := by
        have := Finset.card_pos.2 ⟨j, hjk₀⟩
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc1
      have hij : j = i := by simpa [hi] using hjk₀
      subst hij
      refine ⟨k₀, hk₀T, reg_unary' hgT hUT hk₀T hi fun l hl hjl => ?_⟩
      have h3 := hmax' l hl hjl
      have h4 : (J l).card = 1 := by
        have := Finset.card_pos.2 ⟨j, hjl⟩
        omega
      obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 h4
      rw [hi'] at hjl ⊢
      rw [Finset.mem_singleton.1 hjl]
  · -- no generator through `j`
    have hnj : ∀ k ∈ T, j ∉ J k := fun k hk hjk => hTj ⟨k, hk, hjk⟩
    obtain ⟨k₀, hk₀T, hmax⟩ := Finset.exists_max_image T (fun k => (J k).card) hTne
    refine ⟨k₀, hk₀T, ?_⟩
    by_cases h2 : 2 ≤ (J k₀).card
    swap
    · have h1 : ∀ l ∈ T, (J l).card = 1 := fun l hl => by
        have := hmax l hl
        have := Finset.card_pos.2 (hpropT l hl).1
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (h1 k₀ hk₀T)
      refine reg_unary' hgT hUT hk₀T hi fun l hl hil => ?_
      obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 (h1 l hl)
      rw [hi'] at hil ⊢
      rw [Finset.mem_singleton.1 hil]
    refine reg_ext_slot hgT hk₀T hnj fun I hjI hkI b hb hmem => ?_
    have hIle : I ⊆ Finset.univ.erase j := fun i hi =>
      Finset.mem_erase.2 ⟨fun e => hjI (e ▸ hi), Finset.mem_univ i⟩
    have hcard : (Finset.univ.erase j : Finset ι).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    have hk₀le : (J k₀).card ≤ d - 1 := by
      rw [← hcard]
      exact Finset.card_le_card (hkI.trans hIle)
    by_cases hfull : (J k₀).card = d - 1
    · -- full support
      have hIeq : I = J k₀ := by
        refine (Finset.eq_of_subset_of_card_le hkI ?_).symm
        rw [hfull, ← hcard]
        exact Finset.card_le_card hIle
      subst hIeq
      exact reg_full hgT hk₀T (by linarith) (hslT _ h2) hb hmem
    · -- transport to the slots other than `j`
      set eqv : ↥(Finset.univ.erase j : Finset ι) ≃ Fin (d - 1) :=
        (Finset.univ.erase j).equivFinOfCardEq hcard with heqv
      set e : Fin (d - 1) → ι := fun a => (eqv.symm a).1 with he_def
      have he : Function.Injective e := fun a b hab => eqv.symm.injective (Subtype.ext hab)
      have hrange : ∀ i, i ≠ j → ∃ a, e a = i := fun i hi =>
        ⟨eqv ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩⟩, by
          simp only [he_def, Equiv.symm_apply_apply]⟩
      have hJ : ∀ k ∈ T, ∀ i ∈ J k, ∃ a, e a = i := fun k hk i hi =>
        hrange i fun e => hnj k hk (e ▸ hi)
      have hcp : ∀ k ∈ T, (preT e (J k)).card = (J k).card := fun k hk =>
        card_preT he (hJ k hk) (Finset.Subset.refl _)
      obtain ⟨π, hπ⟩ := exists_proj (tb p G)
      letI : ∀ a, Fintype ↥(tb p G (e a)) := fun a => Fintype.ofFinite _
      have hlt : (J k₀).card < d - 1 := lt_of_le_of_ne hk₀le hfull
      obtain ⟨i₀, hi₀⟩ := (hpropT k₀ hk₀T).1
      obtain ⟨a₀, ha₀⟩ := hJ k₀ hk₀T i₀ hi₀
      have hMq : MFull p (Fin (d - 1)) (Jt e J k₀).card (C2 (J k₀).card) (ϑ2 (J k₀).card) := by
        show MFull p (Fin (d - 1)) (preT e (J k₀)).card _ _
        rw [hcp k₀ hk₀T]
        exact hC2 _ h2 hlt hdpos
      have hR : Reg (Jt e J) (gt e g) T k₀ := by
        refine reg_top (j := a₀) hk₀T (fun k hk => fo_pull (K := tb p G) he (hgT k hk))
          (fun k hk => ⟨?_, ?_⟩) (mem_preT.2 (ha₀ ▸ hi₀)) (fun k hk _ => ?_) hMq
          (fun _ => thr1 + thr2) (fun _ => hϑ2 _ (by omega)) (fun A' hA' => ?_)
        · obtain ⟨i, hi⟩ := (hpropT k hk).1
          obtain ⟨a, ha⟩ := hJ k hk i hi
          exact ⟨a, mem_preT.2 (ha ▸ hi)⟩
        · intro huniv
          have h3 := hcp k hk
          have h4 := hmax k hk
          have h5 : (preT e (J k)).card = d - 1 := by
            show (Jt e J k).card = d - 1
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          omega
        · show (preT e (J k)).card ≤ (preT e (J k₀)).card
          rw [hcp k hk, hcp k₀ hk₀T]
          exact hmax k hk
        · refine slope_pull he hπ hgT hJ (hslT _ ?_)
          rwa [Finset.card_image_of_injective _ he]
      exact reg_pull he hgT hJ hR (fun i hi => hrange i fun e => hjI (e ▸ hi)) hkI hb hmem

end Main

end RestrictedKAP.PIT.GenRIn
