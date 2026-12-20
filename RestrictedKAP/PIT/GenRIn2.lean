module

public import RestrictedKAP.PIT.GenRIn1

/-!
# The reinsertion step: square-free monomials, coefficient comparison

References: [G] = `thm14_general.tex`, Lemma 4.4 (coefficient comparison); [R] =
`thm14_reinsertion.tex`, Lemma 3.3 Step 3(d) and Lemma 4.3 (S4).

A list is the family `(J k, g k)`, `k : κ` (all of `κ`; restrict to a subtype for an active set),
on the whole spaces.  It is assumed to have the regular-sequence property of `GenRIn1.lean`
(`hreg` : every nonempty sublist contains a nonzerodivisor modulo the rest), which gives the
independence of the square-free monomials (`GenFree.indep_all`).  Here we add the spanning.

* `IsReps J g Rp` : `Rp A` is a complement of the ideal `(B)_A` in the forms on `A`;
  `exists_isReps`.
* `Mon J g Rp U A α` : `α` is a combination of the square-free monomials `(∏_{k ∈ K} g_k) e`,
  `e ∈ Rp (A ∖ ⋃ K)`, of degree `A` with `K` in the class `U`.
* `mon_all` : **spanning**; `mon_coeff`, `mon_inter` : **uniqueness** of the expansion.
* `mon_mul`, `mon_prod`, `mon_div`, `idl_to_mon`, `mon_to_idl` : multiplication and division by
  generators; the ideal of a sublist `B` in degree `A` is `Mon (K ∩ B ≠ ∅)`
  ([G, Lemma 4.4(1)]).
* `idl_inter` : **`(O)_A ∩ (N)_A = ∑_{n ∈ N} g_n (O)_{A ∖ J_n}`** for disjoint sublists
  ([R, Lemma 3.3, Step 3(d)]).
* `Fpred Bq Bs ℓ`, `ff_of_idl`, `ff_of_prod` : the space `𝔉^ℓ_A = (Bq)_A + ((Bs)^ℓ)_A` is
  `Mon (Fpred Bq Bs ℓ) A`.
* `coeff_compare` : **[G, Lemma 4.4(3)]**: if `∑_K g_K c_K ∈ 𝔉^{ℓ+1}_A`, the sum over a set of
  `ℓ`-element selections `K ⊆ Bs`, then every `c_K` lies in the ideal of the whole list.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenRIn
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree

section Reps

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop}

/-- `Rp A` is a complement of the ideal `(B)_A` in the space of forms on `A`. -/
structure IsReps (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p)
    (Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop) : Prop where
  form : ∀ {A f}, Rp A f → IsFormOn p A f
  zero : ∀ A, Rp A (fun _ => 0)
  add : ∀ {A f f'}, Rp A f → Rp A f' → Rp A (fun x => f x + f' x)
  neg : ∀ {A f}, Rp A f → Rp A (fun x => - f x)
  inj : ∀ {A f}, Rp A f → f ∈ Idl J g Finset.univ A (tb p G) → ∀ x, f x = 0
  dec : ∀ {A f}, IsFormOn p A f → ∃ r b : (∀ i, G i) → ZMod p, Rp A r ∧
    b ∈ Idl J g Finset.univ A (tb p G) ∧ ∀ x, f x = r x + b x

theorem exists_isReps (hg : ∀ k, IsFormOn p (J k) (g k)) :
    ∃ Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop, IsReps J g Rp := by
  classical
  let NI : Finset ι → Submodule (ZMod p) ((∀ i, G i) → ZMod p) := fun I =>
    { carrier := {f | f ∈ Idl J g Finset.univ I (tb p G)}
      add_mem' := fun {f f'} hf hf' => idl_add hf hf'
      zero_mem' := idl_zero
      smul_mem' := fun c f hf => Gen14.idl_smul c hf }
  have hC : ∀ I, ∃ C : Submodule (ZMod p) ((∀ i, G i) → ZMod p), IsCompl (NI I) C :=
    fun I => Submodule.exists_isCompl _
  choose C hC using hC
  refine ⟨fun A f => f ∈ C A ∧ IsFormOn p A f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => h.2
  · exact fun A => ⟨(C A).zero_mem, fo_zero A⟩
  · exact fun h h' => ⟨(C _).add_mem h.1 h'.1, fo_add h.2 h'.2⟩
  · exact fun h => ⟨(C _).neg_mem h.1, fo_neg h.2⟩
  · intro A f h hf x
    have : f = 0 := Submodule.disjoint_def.1 (hC A).disjoint f hf h.1
    rw [this]
    rfl
  · intro A f hf
    have hmem : f ∈ NI A ⊔ C A := by
      rw [(hC A).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨b, hb, r, hr, hbr⟩ := Submodule.mem_sup.1 hmem
    have hb' : b ∈ Idl J g Finset.univ A (tb p G) := hb
    refine ⟨r, b, ⟨hr, ?_⟩, hb', fun x => ?_⟩
    · refine fo_ext (fo_sub hf (idl_isForm (fun k _ => hg k) hb')) fun x => ?_
      rw [← hbr]
      simp
    · rw [← hbr]
      simp [add_comm]

end Reps

section Mon

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop}

/-- `α` is a combination of the square-free monomials of degree `A` with selection in `U` and
coefficients in `Rp`. -/
def Mon (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p)
    (Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop) (U : Finset κ → Prop) (A : Finset ι)
    (α : (∀ i, G i) → ZMod p) : Prop :=
  ∃ ε : Finset κ → (∀ i, G i) → ZMod p, (∀ K, Sel J A K → Rp (A \ K.biUnion J) (ε K)) ∧
    (∀ K, Sel J A K → ¬ U K → ∀ x, ε K x = 0) ∧
    ∀ x, α x = ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g A ε K x

theorem sdiff_biUnion_erase {A : Finset ι} {K : Finset κ} {k : κ} (hk : k ∈ K) :
    (A \ J k) \ (K.erase k).biUnion J = A \ K.biUnion J := by
  conv_rhs => rw [← Finset.insert_erase hk]
  rw [Finset.biUnion_insert]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem sdiff_biUnion_insert {A : Finset ι} {K : Finset κ} {k : κ} :
    (A \ J k) \ K.biUnion J = A \ (insert k K).biUnion J := by
  rw [Finset.biUnion_insert]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem Mon.mono {U U' : Finset κ → Prop} {A : Finset ι} {α : (∀ i, G i) → ZMod p}
    (h : Mon J g Rp U A α) (hU : ∀ K, U K → U' K) : Mon J g Rp U' A α := by
  obtain ⟨ε, h1, h2, h3⟩ := h
  exact ⟨ε, h1, fun K hs hK => h2 K hs fun h' => hK (hU K h'), h3⟩

theorem Mon.congr {U : Finset κ → Prop} {A : Finset ι} {α α' : (∀ i, G i) → ZMod p}
    (h : Mon J g Rp U A α) (he : ∀ x, α' x = α x) : Mon J g Rp U A α' := by
  obtain ⟨ε, h1, h2, h3⟩ := h
  exact ⟨ε, h1, h2, fun x => (he x).trans (h3 x)⟩

theorem mon_zero (hR : IsReps J g Rp) (U : Finset κ → Prop) (A : Finset ι) :
    Mon J g Rp U A (fun _ => 0) := by
  classical
  refine ⟨fun _ _ => 0, fun K _ => hR.zero _, fun _ _ _ _ => rfl, fun x => ?_⟩
  refine (Finset.sum_eq_zero fun K _ => ?_).symm
  unfold tm
  split_ifs <;> simp

theorem Mon.add (hR : IsReps J g Rp) {U : Finset κ → Prop} {A : Finset ι}
    {α α' : (∀ i, G i) → ZMod p} (h : Mon J g Rp U A α) (h' : Mon J g Rp U A α') :
    Mon J g Rp U A (fun x => α x + α' x) := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := h
  obtain ⟨ε', h1', h2', h3'⟩ := h'
  refine ⟨fun K x => ε K x + ε' K x, fun K hs => hR.add (h1 K hs) (h1' K hs),
    fun K hs hK x => ?_, fun x => ?_⟩
  · beta_reduce
    rw [h2 K hs hK x, h2' K hs hK x, add_zero]
  · beta_reduce
    rw [h3 x, h3' x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    unfold tm
    split_ifs <;> ring

theorem Mon.neg (hR : IsReps J g Rp) {U : Finset κ → Prop} {A : Finset ι}
    {α : (∀ i, G i) → ZMod p} (h : Mon J g Rp U A α) : Mon J g Rp U A (fun x => - α x) := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := h
  refine ⟨fun K x => - ε K x, fun K hs => hR.neg (h1 K hs), fun K hs hK x => ?_, fun x => ?_⟩
  · beta_reduce
    rw [h2 K hs hK x, neg_zero]
  · beta_reduce
    rw [h3 x, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    unfold tm
    split_ifs <;> ring

theorem mon_sum (hR : IsReps J g Rp) {U : Finset κ → Prop} {A : Finset ι} {θ : Type}
    (s : Finset θ) (α : θ → (∀ i, G i) → ZMod p) (h : ∀ q ∈ s, Mon J g Rp U A (α q)) :
    Mon J g Rp U A (fun x => ∑ q ∈ s, α q x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mon_zero hR U A
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self _ _)).add hR
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))).congr fun x => ?_
    rw [Finset.sum_insert ha]

theorem Mon.form (hR : IsReps J g Rp) (hg : ∀ k, IsFormOn p (J k) (g k))
    {U : Finset κ → Prop} {A : Finset ι} {α : (∀ i, G i) → ZMod p} (h : Mon J g Rp U A α) :
    IsFormOn p A α := by
  obtain ⟨ε, h1, h2, h3⟩ := h
  exact fo_ext (fo_sum _ _ fun K _ => tm_form hg fun hs => hR.form (h1 K hs)) h3

/-- A single monomial. -/
theorem mon_one (hR : IsReps J g Rp) {U : Finset κ → Prop} {A : Finset ι} {K₁ : Finset κ}
    (hs : Sel J A K₁) (hU : U K₁) {e : (∀ i, G i) → ZMod p} (he : Rp (A \ K₁.biUnion J) e) :
    Mon J g Rp U A (fun x => (∏ k ∈ K₁, g k x) * e x) := by
  classical
  refine ⟨fun K => if K = K₁ then e else fun _ => 0, fun K hK => ?_, fun K hK hUK x => ?_,
    fun x => ?_⟩
  · beta_reduce
    by_cases h : K = K₁
    · subst h
      rw [if_pos rfl]
      exact he
    · rw [if_neg h]
      exact hR.zero _
  · have h : K ≠ K₁ := fun h => hUK (h ▸ hU)
    beta_reduce
    rw [if_neg h]
  · rw [Finset.sum_eq_single K₁]
    · unfold tm
      beta_reduce
      rw [if_pos hs, if_pos rfl]
    · intro K _ hK
      unfold tm
      beta_reduce
      rw [if_neg hK]
      split_ifs <;> simp
    · intro h
      exact absurd (Finset.mem_powerset.2 (Finset.subset_univ _)) h

/-- **Uniqueness of the monomial expansion.** -/
theorem mon_coeff (hR : IsReps J g Rp) (hI : Indep J g Rp Finset.univ ∅)
    {U : Finset κ → Prop} {A : Finset ι} {ε : Finset κ → (∀ i, G i) → ZMod p}
    (hε : ∀ K, Sel J A K → Rp (A \ K.biUnion J) (ε K))
    (h : Mon J g Rp U A (fun x => ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g A ε K x)) :
    ∀ K, Sel J A K → ¬ U K → ∀ x, ε K x = 0 := by
  classical
  obtain ⟨ε', h1, h2, h3⟩ := h
  intro K hs hK x
  have key := hI A (fun K x => ε K x + - ε' K x)
    (fun K _ hs => hR.add (hε K hs) (hR.neg (h1 K hs)))
    (idl_congr idl_zero fun x _ => by
      have e1 : ∀ K, tm J g A (fun K x => ε K x + - ε' K x) K x =
          tm J g A ε K x + - tm J g A ε' K x := by
        intro K
        unfold tm
        split_ifs <;> ring
      simp only [e1]
      have h3' := h3 x
      beta_reduce at h3'
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, h3']
      ring) K (Finset.subset_univ K) hs x
  beta_reduce at key
  rw [h2 K hs hK x] at key
  simpa using key

theorem Mon.inter (hR : IsReps J g Rp) (hI : Indep J g Rp Finset.univ ∅)
    {U U' : Finset κ → Prop} {A : Finset ι} {α : (∀ i, G i) → ZMod p}
    (h : Mon J g Rp U A α) (h' : Mon J g Rp U' A α) :
    Mon J g Rp (fun K => U K ∧ U' K) A α := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := h
  have h4 := mon_coeff hR hI h1 (h'.congr fun x => (h3 x).symm)
  refine ⟨ε, h1, fun K hs hK x => ?_, h3⟩
  by_cases hU : U K
  · exact h4 K hs (fun hU' => hK ⟨hU, hU'⟩) x
  · exact h2 K hs hU x

/-- Multiplication of a combination of monomials by a generator. -/
theorem mon_mul (hR : IsReps J g Rp) (hne : ∀ k, (J k).Nonempty) {U : Finset κ → Prop}
    {A : Finset ι} {k : κ} {β : (∀ i, G i) → ZMod p} (hk : J k ⊆ A)
    (h : Mon J g Rp U (A \ J k) β) :
    Mon J g Rp (fun K => k ∈ K ∧ U (K.erase k)) A (fun x => g k x * β x) := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := h
  have hsel : ∀ K, k ∈ K → Sel J A K → Sel J (A \ J k) (K.erase k) := by
    intro K hkK hs
    rw [← Finset.insert_erase hkK] at hs
    exact ((sel_insert (Finset.notMem_erase k K)).1 hs).2
  refine ⟨fun K => if k ∈ K then ε (K.erase k) else fun _ => 0, fun K hs => ?_,
    fun K hs hK x => ?_, fun x => ?_⟩
  · beta_reduce
    by_cases hkK : k ∈ K
    · rw [if_pos hkK, ← sdiff_biUnion_erase hkK]
      exact h1 _ (hsel K hkK hs)
    · rw [if_neg hkK]
      exact hR.zero _
  · beta_reduce
    by_cases hkK : k ∈ K
    · rw [if_pos hkK]
      exact h2 _ (hsel K hkK hs) (fun hU => hK ⟨hkK, hU⟩) x
    · rw [if_neg hkK]
  · beta_reduce
    rw [h3 x]
    have hkS : k ∉ (Finset.univ.erase k : Finset κ) := Finset.notMem_erase k _
    have huniv : (Finset.univ : Finset κ) = insert k (Finset.univ.erase k) :=
      (Finset.insert_erase (Finset.mem_univ k)).symm
    rw [huniv, Finset.sum_powerset_insert hkS, Finset.sum_powerset_insert hkS]
    have z1 : ∑ K ∈ (Finset.univ.erase k : Finset κ).powerset,
        tm J g A (fun K => if k ∈ K then ε (K.erase k) else fun _ => 0) K x = 0 := by
      refine Finset.sum_eq_zero fun K hK => ?_
      have hkK : k ∉ K := fun h' => hkS (Finset.mem_powerset.1 hK h')
      unfold tm
      beta_reduce
      rw [if_neg hkK]
      split_ifs <;> simp
    have z2 : ∑ K ∈ (Finset.univ.erase k : Finset κ).powerset,
        tm J g (A \ J k) ε (insert k K) x = 0 := by
      refine Finset.sum_eq_zero fun K hK => ?_
      unfold tm
      rw [if_neg]
      intro hs
      obtain ⟨i, hi⟩ := hne k
      have := hs.2 (Finset.mem_biUnion.2 ⟨k, Finset.mem_insert_self k K, hi⟩)
      exact (Finset.mem_sdiff.1 this).2 hi
    rw [z1, z2, zero_add, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hkK : k ∉ K := fun h' => hkS (Finset.mem_powerset.1 hK h')
    unfold tm
    beta_reduce
    rw [if_pos (Finset.mem_insert_self k K), Finset.erase_insert hkK]
    by_cases hs : Sel J (A \ J k) K
    · rw [if_pos hs, if_pos ((sel_insert hkK).2 ⟨hk, hs⟩), Finset.prod_insert hkK]
      ring
    · rw [if_neg hs, if_neg (fun h' => hs ((sel_insert hkK).1 h').2), mul_zero]

/-- A representative is a monomial with empty selection. -/
theorem mon_rep (hR : IsReps J g Rp) {A : Finset ι} {r : (∀ i, G i) → ZMod p} (hr : Rp A r) :
    Mon J g Rp (fun _ => True) A r := by
  have h := mon_one (g := g) hR (U := fun _ => True) (sel_empty (J := J) A) trivial
    (e := r) (by simpa using hr)
  exact h.congr fun x => by simp

/-- **Spanning**: every form on `A` is a combination of square-free monomials. -/
theorem mon_all (hR : IsReps J g Rp) (hne : ∀ k, (J k).Nonempty) :
    ∀ (N : ℕ) (A : Finset ι), A.card = N → ∀ α : (∀ i, G i) → ZMod p, IsFormOn p A α →
      Mon J g Rp (fun _ => True) A α := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A hA α hα
    obtain ⟨r, b, hr, hb, hx⟩ := hR.dec hα
    obtain ⟨ψ, hψ, hbx⟩ := hb
    have h1 : Mon J g Rp (fun _ => True) A
        (fun x => ∑ k ∈ Finset.univ.filter (fun k => J k ⊆ A), g k x * ψ k x) := by
      refine mon_sum hR _ _ fun k hk => ?_
      have hkA := (Finset.mem_filter.1 hk).2
      have hlt : (A \ J k).card < N := by
        rw [← hA]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩)
        intro he
        obtain ⟨i, hi⟩ := hne k
        have := hkA hi
        rw [← he] at this
        exact (Finset.mem_sdiff.1 this).2 hi
      exact (mon_mul hR hne hkA (ih _ hlt _ rfl _ (hψ k (Finset.mem_univ k) hkA))).mono
        fun _ _ => trivial
    refine ((mon_rep hR hr).add hR h1).congr fun x => ?_
    rw [hx x, hbx x (onS_top _ _)]

/-- A product of generators with pairwise disjoint supports times a form. -/
theorem mon_prod (hR : IsReps J g Rp) (hne : ∀ k, (J k).Nonempty) :
    ∀ (K₀ : Finset κ) (A : Finset ι) (c : (∀ i, G i) → ZMod p), Sel J A K₀ →
      IsFormOn p (A \ K₀.biUnion J) c →
      Mon J g Rp (fun K => K₀ ⊆ K) A (fun x => (∏ k ∈ K₀, g k x) * c x) := by
  classical
  intro K₀
  induction K₀ using Finset.induction_on with
  | empty =>
    intro A c _ hc
    have hc' : IsFormOn p A c := by simpa using hc
    exact ((mon_all hR hne _ A rfl c hc').mono fun K _ => Finset.empty_subset K).congr
      fun x => by simp
  | insert k K₁ hk ih =>
    intro A c hs hc
    obtain ⟨hkA, hs'⟩ := (sel_insert hk).1 hs
    rw [← sdiff_biUnion_insert] at hc
    refine ((mon_mul hR hne hkA (ih (A \ J k) c hs' hc)).mono fun K hK => ?_).congr fun x => ?_
    · exact Finset.insert_subset hK.1 (hK.2.trans (Finset.erase_subset _ _))
    · rw [Finset.prod_insert hk, mul_assoc]

/-- Division by generators: if every selection of the class `U` contains a member `l` of `B`
with `K ∖ {l}` in the class `U'`. -/
theorem mon_div (hR : IsReps J g Rp) {U U' : Finset κ → Prop} {B : Finset κ} {A : Finset ι}
    {α : (∀ i, G i) → ZMod p} (hU : ∀ K, U K → ∃ l, l ∈ B ∧ l ∈ K ∧ U' (K.erase l))
    (h : Mon J g Rp U A α) :
    ∃ ψ : κ → (∀ i, G i) → ZMod p, (∀ l ∈ B, J l ⊆ A → Mon J g Rp U' (A \ J l) (ψ l)) ∧
      ∀ x, α x = ∑ l ∈ B.filter (fun l => J l ⊆ A), g l x * ψ l x := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := h
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨fun _ _ => 0, fun l => (hκ.false l).elim, fun x => ?_⟩
    rw [h3 x]
    have : B.filter (fun l => J l ⊆ A) = ∅ := by
      ext l
      exact (hκ.false l).elim
    rw [this, Finset.sum_empty]
    refine Finset.sum_eq_zero fun K _ => ?_
    unfold tm
    split_ifs with hs
    · have hK : ¬ U K := by
        intro hUK
        obtain ⟨l, -⟩ := hU K hUK
        exact hκ.false l
      rw [h2 K hs hK x, mul_zero]
    · rfl
  choose! lf hlf using hU
  set 𝒮 : Finset (Finset κ) :=
    (Finset.univ : Finset κ).powerset.filter (fun K => U K ∧ Sel J A K) with h𝒮
  refine ⟨fun l x => ∑ K ∈ 𝒮.filter (fun K => lf K = l), (∏ k ∈ K.erase l, g k x) * ε K x,
    fun l hl hlA => ?_, fun x => ?_⟩
  · refine mon_sum hR _ _ fun K hK => ?_
    obtain ⟨hK1, hK2⟩ := Finset.mem_filter.1 hK
    obtain ⟨-, hUK, hs⟩ := Finset.mem_filter.1 hK1
    obtain ⟨hb1, hb2, hb3⟩ := hlf K hUK
    rw [hK2] at hb2 hb3
    have hs' : Sel J (A \ J l) (K.erase l) := by
      have hs2 := hs
      rw [← Finset.insert_erase hb2] at hs2
      exact ((sel_insert (Finset.notMem_erase l K)).1 hs2).2
    refine mon_one hR hs' hb3 ?_
    rw [sdiff_biUnion_erase hb2]
    exact h1 K hs
  · rw [h3 x]
    have e1 : ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g A ε K x =
        ∑ K ∈ 𝒮, (∏ k ∈ K, g k x) * ε K x := by
      rw [h𝒮, Finset.sum_filter]
      refine Finset.sum_congr rfl fun K _ => ?_
      unfold tm
      by_cases hs : Sel J A K
      · by_cases hUK : U K
        · rw [if_pos hs, if_pos ⟨hUK, hs⟩]
        · rw [if_pos hs, if_neg (fun h' => hUK h'.1), h2 K hs hUK x, mul_zero]
      · rw [if_neg hs, if_neg (fun h' => hs h'.2)]
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := lf) (s := 𝒮)
      (t := B.filter (fun l => J l ⊆ A))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      obtain ⟨hK1, hK2⟩ := Finset.mem_filter.1 hK
      obtain ⟨-, hUK, hs⟩ := Finset.mem_filter.1 hK1
      obtain ⟨hb1, hb2, hb3⟩ := hlf K hUK
      rw [hK2] at hb2
      rw [← Finset.mul_prod_erase K _ hb2]
      ring
    · intro K hK
      obtain ⟨-, hUK, hs⟩ := Finset.mem_filter.1 hK
      obtain ⟨hb1, hb2, hb3⟩ := hlf K hUK
      exact Finset.mem_filter.2 ⟨hb1,
        (Finset.subset_biUnion_of_mem J hb2).trans hs.2⟩

/-- Monomials containing a member of `B` lie in the ideal of `B`. -/
theorem mon_to_idl (hR : IsReps J g Rp) (hg : ∀ k, IsFormOn p (J k) (g k))
    {U : Finset κ → Prop} {B : Finset κ} {A : Finset ι} {α : (∀ i, G i) → ZMod p}
    (hU : ∀ K, U K → ∃ l, l ∈ B ∧ l ∈ K) (h : Mon J g Rp U A α) :
    α ∈ Idl J g B A (tb p G) := by
  classical
  obtain ⟨ψ, hψ, hx⟩ := mon_div hR (U' := fun _ => True) (B := B)
    (fun K hK => by
      obtain ⟨l, h1, h2⟩ := hU K hK
      exact ⟨l, h1, h2, trivial⟩) h
  refine idl_of_finset (B.filter (fun l => J l ⊆ A)) id ψ (fun l hl => ?_) (fun x _ => hx x)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact ⟨h1, h2, (hψ l h1 h2).form hR hg⟩

/-- The ideal of a sublist `B` consists of combinations of monomials containing a member of
`B` ([G, Lemma 4.4(1)]). -/
theorem idl_to_mon (hR : IsReps J g Rp) (hne : ∀ k, (J k).Nonempty) {B : Finset κ}
    {A : Finset ι} {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g B A (tb p G)) :
    Mon J g Rp (fun K => ∃ l, l ∈ B ∧ l ∈ K) A α := by
  classical
  obtain ⟨ψ, hψ, hα⟩ := h
  refine (mon_sum hR (B.filter (fun l => J l ⊆ A)) (fun l x => g l x * ψ l x)
    fun l hl => ?_).congr fun x => hα x (onS_top _ _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact (mon_mul hR hne h2 (mon_all hR hne _ _ rfl _ (hψ l h1 h2))).mono
    fun K hK => ⟨l, h1, hK.1⟩

/-- **`(O)_A ∩ (N)_A = ∑_{n ∈ N} g_n (O)_{A ∖ J_n}`** for disjoint sublists `O`, `N`
([R, Lemma 3.3, Step 3(d)]). -/
theorem idl_inter (hR : IsReps J g Rp) (hI : Indep J g Rp Finset.univ ∅)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty) {O N : Finset κ}
    (hON : Disjoint O N) {A : Finset ι} {α : (∀ i, G i) → ZMod p}
    (hO : α ∈ Idl J g O A (tb p G)) (hN : α ∈ Idl J g N A (tb p G)) :
    ∃ d : κ → (∀ i, G i) → ZMod p, (∀ n ∈ N, J n ⊆ A → d n ∈ Idl J g O (A \ J n) (tb p G)) ∧
      ∀ x, α x = ∑ n ∈ N.filter (fun n => J n ⊆ A), g n x * d n x := by
  classical
  have h1 := (idl_to_mon hR hne hO).inter hR hI (idl_to_mon hR hne hN)
  obtain ⟨d, hd, hx⟩ := mon_div hR (U' := fun K => ∃ o, o ∈ O ∧ o ∈ K) (B := N)
    (fun K hK => by
      obtain ⟨⟨o, ho, hoK⟩, n, hn, hnK⟩ := hK
      refine ⟨n, hn, hnK, o, ho, Finset.mem_erase.2 ⟨?_, hoK⟩⟩
      rintro rfl
      exact Finset.disjoint_left.1 hON ho hn) h1
  exact ⟨d, fun n hn hnA => mon_to_idl hR hg (fun K hK => hK) (hd n hn hnA), hx⟩

/-- The class of selections of `𝔉^ℓ = (Bq) + (Bs)^ℓ`: a factor in `Bq`, or at least `ℓ`
factors in `Bs`. -/
def Fpred (Bq Bs : Finset κ) (ℓ : ℕ) (K : Finset κ) : Prop :=
  (∃ l, l ∈ Bq ∧ l ∈ K) ∨ ℓ ≤ (K ∩ Bs).card

theorem ff_of_idl (hR : IsReps J g Rp) (hne : ∀ k, (J k).Nonempty) {Bq Bs : Finset κ} {ℓ : ℕ}
    {A : Finset ι} {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g Bq A (tb p G)) :
    Mon J g Rp (Fpred Bq Bs ℓ) A α :=
  (idl_to_mon hR hne h).mono fun K hK => Or.inl hK

theorem ff_of_prod (hR : IsReps J g Rp) (hne : ∀ k, (J k).Nonempty) {Bq Bs : Finset κ} {ℓ : ℕ}
    {A : Finset ι} {K₀ : Finset κ} (hK₀ : K₀ ⊆ Bs) (hcard : ℓ ≤ K₀.card) (hs : Sel J A K₀)
    {c : (∀ i, G i) → ZMod p} (hc : IsFormOn p (A \ K₀.biUnion J) c) :
    Mon J g Rp (Fpred Bq Bs ℓ) A (fun x => (∏ k ∈ K₀, g k x) * c x) :=
  (mon_prod hR hne K₀ A c hs hc).mono fun K hK =>
    Or.inr (hcard.trans (Finset.card_le_card (Finset.subset_inter hK hK₀)))

/-- **Coefficient comparison** ([G, Lemma 4.4(3)]): `Bq ⊔ Bs` the whole list, `𝒦` a set of
`ℓ`-element selections of members of `Bs`.  If `∑_{K ∈ 𝒦} g_K c_K ∈ 𝔉^{ℓ+1}_A`, every `c_K` lies in
the ideal of the whole list in the degree `A ∖ ⋃ K`. -/
theorem coeff_compare (hR : IsReps J g Rp) (hI : Indep J g Rp Finset.univ ∅)
    (hne : ∀ k, (J k).Nonempty) {Bq Bs : Finset κ} (hdisj : Disjoint Bq Bs)
    (hcov : ∀ k, k ∈ Bq ∨ k ∈ Bs) {A : Finset ι} {ℓ : ℕ}
    (c : Finset κ → (∀ i, G i) → ZMod p) (𝒦 : Finset (Finset κ))
    (h𝒦 : ∀ K ∈ 𝒦, K ⊆ Bs ∧ K.card = ℓ ∧ Sel J A K ∧ IsFormOn p (A \ K.biUnion J) (c K))
    (hrel : Mon J g Rp (Fpred Bq Bs (ℓ + 1)) A
      (fun x => ∑ K ∈ 𝒦, (∏ k ∈ K, g k x) * c K x)) :
    ∀ K ∈ 𝒦, c K ∈ Idl J g Finset.univ (A \ K.biUnion J) (tb p G) := by
  classical
  have hdec : ∀ K, ∃ r b : (∀ i, G i) → ZMod p, K ∈ 𝒦 → (Rp (A \ K.biUnion J) r ∧
      b ∈ Idl J g Finset.univ (A \ K.biUnion J) (tb p G) ∧ ∀ x, c K x = r x + b x) := by
    intro K
    by_cases hK : K ∈ 𝒦
    · obtain ⟨r, b, h1, h2, h3⟩ := hR.dec (h𝒦 K hK).2.2.2
      exact ⟨r, b, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hK⟩
  choose r b hrb using hdec
  -- the ideal parts
  have hb : ∀ K ∈ 𝒦, Mon J g Rp (Fpred Bq Bs (ℓ + 1)) A
      (fun x => (∏ k ∈ K, g k x) * b K x) := by
    intro K hK
    obtain ⟨hKs, hKc, hs, -⟩ := h𝒦 K hK
    obtain ⟨ψ, hψ, hbx⟩ := (hrb K hK).2.1
    refine (mon_sum hR (Finset.univ.filter (fun l => J l ⊆ A \ K.biUnion J))
      (fun l x => (∏ k ∈ insert l K, g k x) * ψ l x) fun l hl => ?_).congr fun x => ?_
    · have hlA := (Finset.mem_filter.1 hl).2
      have hlK : l ∉ K := by
        intro h'
        obtain ⟨i, hi⟩ := hne l
        exact (Finset.mem_sdiff.1 (hlA hi)).2 (Finset.mem_biUnion.2 ⟨l, h', hi⟩)
      have hs' : Sel J A (insert l K) := by
        refine (sel_insert hlK).2 ⟨hlA.trans Finset.sdiff_subset, hs.1, fun i hi => ?_⟩
        refine Finset.mem_sdiff.2 ⟨hs.2 hi, fun hil => ?_⟩
        exact (Finset.mem_sdiff.1 (hlA hil)).2 hi
      have hψ' : IsFormOn p (A \ (insert l K).biUnion J) (ψ l) := by
        refine fo_congr ?_ (hψ l (Finset.mem_univ l) hlA)
        rw [Finset.biUnion_insert]
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      refine (mon_prod hR hne (insert l K) A (ψ l) hs' hψ').mono fun K' hK' => ?_
      rcases hcov l with hq | hsv
      · exact Or.inl ⟨l, hq, hK' (Finset.mem_insert_self l K)⟩
      · refine Or.inr ?_
        have h1 : insert l K ⊆ K' ∩ Bs := Finset.subset_inter hK'
          (Finset.insert_subset hsv hKs)
        have h2 := Finset.card_le_card h1
        rw [Finset.card_insert_of_notMem hlK, hKc] at h2
        exact h2
    · rw [hbx x (onS_top _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlA := (Finset.mem_filter.1 hl).2
      have hlK : l ∉ K := by
        intro h'
        obtain ⟨i, hi⟩ := hne l
        exact (Finset.mem_sdiff.1 (hlA hi)).2 (Finset.mem_biUnion.2 ⟨l, h', hi⟩)
      rw [Finset.prod_insert hlK]
      ring
  -- the representative parts
  have hr : Mon J g Rp (Fpred Bq Bs (ℓ + 1)) A
      (fun x => ∑ K ∈ 𝒦, (∏ k ∈ K, g k x) * r K x) := by
    refine (hrel.add hR ((mon_sum hR 𝒦 _ hb).neg hR)).congr fun x => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [(hrb K hK).2.2 x]
    ring
  set ε : Finset κ → (∀ i, G i) → ZMod p := fun K => if K ∈ 𝒦 then r K else fun _ => 0
    with hε
  have hεR : ∀ K, Sel J A K → Rp (A \ K.biUnion J) (ε K) := by
    intro K _
    by_cases hK : K ∈ 𝒦
    · rw [hε]
      simp only
      rw [if_pos hK]
      exact (hrb K hK).1
    · rw [hε]
      simp only
      rw [if_neg hK]
      exact hR.zero _
  have hsum : ∀ x, ∑ K ∈ (Finset.univ : Finset κ).powerset, tm J g A ε K x =
      ∑ K ∈ 𝒦, (∏ k ∈ K, g k x) * r K x := by
    intro x
    rw [← Finset.sum_subset (s₁ := 𝒦) (s₂ := (Finset.univ : Finset κ).powerset)
      (fun K _ => Finset.mem_powerset.2 (Finset.subset_univ K))]
    · refine Finset.sum_congr rfl fun K hK => ?_
      unfold tm
      rw [if_pos (h𝒦 K hK).2.2.1, hε]
      simp only
      rw [if_pos hK]
    · intro K _ hK
      unfold tm
      rw [hε]
      simp only
      rw [if_neg hK]
      split_ifs <;> simp
  have hzero := mon_coeff hR hI hεR (hr.congr hsum)
  intro K hK
  obtain ⟨hKs, hKc, hs, -⟩ := h𝒦 K hK
  have hnot : ¬ Fpred Bq Bs (ℓ + 1) K := by
    rintro (⟨l, hl, hlK⟩ | hcard)
    · exact Finset.disjoint_left.1 hdisj hl (hKs hlK)
    · have := Finset.card_le_card (Finset.inter_subset_left (s₁ := K) (s₂ := Bs))
      omega
  have h0 := hzero K hs hnot
  refine idl_congr (hrb K hK).2.1 fun x _ => ?_
  have h1 := h0 x
  rw [hε] at h1
  simp only at h1
  rw [if_pos hK] at h1
  rw [(hrb K hK).2.2 x, h1, zero_add]

/-- Independence of the monomials from the regular-sequence property. -/
theorem indep_of_reg (hR : IsReps J g Rp) (hg : ∀ k, IsFormOn p (J k) (g k))
    (hreg : ∀ T : Finset κ, T.Nonempty → ∃ k ∈ T, Reg J g T k) :
    Indep J g Rp Finset.univ ∅ :=
  indep_all hg (fun A f h h' => hR.inj h h') (fun A f h => hR.form h) hreg

end Mon

end RestrictedKAP.PIT.GenRIn
