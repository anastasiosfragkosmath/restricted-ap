module

public import RestrictedKAP.PIT.Thm14S5Stage

/-!
# (S5) at arity four, §5 of `Thm14S5.lean`: Lemma N (few new generators)

`lemmaN`: let `𝔏₀ = (J₀, φ₀)` be strong at `L₀ ≥ 12 ω²` (`ω ≥ 1`) on four slots and let
`𝔏' = (J', φ')` be a list of proper factors with `GenLE (gens 𝔏₀) (gens 𝔏')` and
`wlen ω 𝔏' ≤ wlen ω 𝔏₀ + W`.  Then there is a set `𝒩` of at most `2 W` generators of `𝔏'` with
`GenLE (gens 𝔏') (gens 𝔏₀ ∪ 𝒩)`.

(The independence of the unaries of `𝔏'`, asked in the docstring of `Thm14S5.lean`, is not used.)

Auxiliary: `exists_complete`, `exists_new` (linear algebra: completing a subspace by members of a
spanning family, with the count), `idl_vanish`, `idl_restrict`, `idl_split`, `idl_indexed`
(ideals of sets of generators), `grade_new` (the choice of the new generators of one grade),
`wlen_grade` (the weighted length by grades).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Ledger (idl gens GenLE gen_mem idl_mono mul_mem_idl
  idl_le_of_genLE)
open RestrictedKAP.PIT.RanSteps.High (wlen)

/-! ### Linear algebra -/

section LA

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Completing a subspace `P` by members of a finite family: there is a subfamily `𝒩 ⊆ B` with
`v k ∈ P + span 𝒩` for all `k ∈ B` and `|𝒩| + dim P ≤ dim (P + span 𝒩)`. -/
theorem exists_complete {β : Type} [DecidableEq β] (P : Submodule F V) (v : β → V)
    (B : Finset β) :
    ∃ 𝒩 : Finset β, 𝒩 ⊆ B ∧ (∀ k ∈ B, v k ∈ P ⊔ Submodule.span F (v '' (𝒩 : Set β))) ∧
      𝒩.card + finrank F P ≤ finrank F ↥(P ⊔ Submodule.span F (v '' (𝒩 : Set β))) := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_rfl, by simp, ?_⟩
    rw [Finset.card_empty, zero_add]
    exact Submodule.finrank_mono le_sup_left
  | insert b B hb ih =>
    obtain ⟨𝒩, h1, h2, h3⟩ := ih
    by_cases hv : v b ∈ P ⊔ Submodule.span F (v '' (𝒩 : Set β))
    · refine ⟨𝒩, h1.trans (Finset.subset_insert _ _), fun k hk => ?_, h3⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hv
      · exact h2 k hk
    · have hsub : P ⊔ Submodule.span F (v '' (𝒩 : Set β)) ≤
          P ⊔ Submodule.span F (v '' ((insert b 𝒩 : Finset β) : Set β)) :=
        sup_le_sup_left (Submodule.span_mono (Set.image_mono (by
          intro x hx
          exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx))))) _
      have hbm : v b ∈ P ⊔ Submodule.span F (v '' ((insert b 𝒩 : Finset β) : Set β)) :=
        Submodule.mem_sup_right (Submodule.subset_span
          ⟨b, Finset.mem_coe.2 (Finset.mem_insert_self _ _), rfl⟩)
      have hlt : P ⊔ Submodule.span F (v '' (𝒩 : Set β)) <
          P ⊔ Submodule.span F (v '' ((insert b 𝒩 : Finset β) : Set β)) :=
        lt_of_le_of_ne hsub (fun e => hv (by rw [e]; exact hbm))
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      have hbN : b ∉ 𝒩 := fun h => hb (h1 h)
      refine ⟨insert b 𝒩, Finset.insert_subset_insert _ h1, fun k hk => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hbm
        · exact hsub (h2 k hk)
      · rw [Finset.card_insert_of_notMem hbN]
        omega

/-- **The new generators of one grade, linear algebra.**  `a` (the old generators), `v` (the new
ones) are finite families of vectors, `Low` a subspace, and every `a j` lies in
`Low + span v`.  Let `Z` be the space of the relations of `a` modulo `Low`.  Then there is a
subfamily `𝒩` of `v` with `v k ∈ Low + span a + span 𝒩` for all `k` and
`|𝒩| + |a| ≤ |v| + dim Z`. -/
theorem exists_new {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (Low : Submodule F V)
    (a : α → V) (v : β → V) (ha : ∀ j, a j ∈ Low ⊔ Submodule.span F (Set.range v)) :
    ∃ (𝒩 : Finset β) (Z : Submodule F (α → F)),
      (∀ c, c ∈ Z ↔ ∑ j, c j • a j ∈ Low) ∧
      (∀ k, v k ∈ Low ⊔ Submodule.span F (Set.range a) ⊔
        Submodule.span F (v '' (𝒩 : Set β))) ∧
      𝒩.card + Fintype.card α ≤ Fintype.card β + finrank F Z := by
  let Ψ : (α → F) →ₗ[F] V ⧸ Low :=
    ∑ j, (LinearMap.proj j : (α → F) →ₗ[F] F).smulRight (Low.mkQ (a j))
  have hΨ : ∀ c, Ψ c = Low.mkQ (∑ j, c j • a j) := by
    intro c
    simp only [Ψ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum,
      map_smul]
  let w : β → V ⧸ Low := fun k => Low.mkQ (v k)
  obtain ⟨𝒩, -, h2, h3⟩ := exists_complete (LinearMap.range Ψ) w Finset.univ
  refine ⟨𝒩, LinearMap.ker Ψ, fun c => ?_, fun k => ?_, ?_⟩
  · rw [LinearMap.mem_ker, hΨ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · have hk := h2 k (Finset.mem_univ k)
    have hle : LinearMap.range Ψ ⊔ Submodule.span F (w '' (𝒩 : Set β)) ≤
        (Submodule.span F (Set.range a) ⊔ Submodule.span F (v '' (𝒩 : Set β))).map Low.mkQ := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨c, rfl⟩
        rw [hΨ]
        exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
      · rintro _ ⟨k', hk', rfl⟩
        exact Submodule.mem_map_of_mem (Submodule.mem_sup_right
          (Submodule.subset_span ⟨k', hk', rfl⟩))
    obtain ⟨y, hy, hyk⟩ := Submodule.mem_map.1 (hle hk)
    have hd : v k - y ∈ Low := by
      have : Low.mkQ (v k - y) = 0 := by
        rw [map_sub, hyk]
        exact sub_self _
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    have e : v k = (v k - y) + y := by abel
    rw [e, sup_assoc]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hd) (Submodule.mem_sup_right hy)
  · have hw : ∀ j, Low.mkQ (a j) ∈ Submodule.span F (Set.range w) := by
      intro j
      obtain ⟨l, hl, s, hs, e⟩ := Submodule.mem_sup.1 (ha j)
      have e1 : Low.mkQ (a j) = Low.mkQ s := by
        rw [← e, map_add]
        have : Low.mkQ l = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hl
        rw [this, zero_add]
      rw [e1]
      have hmap : (Submodule.span F (Set.range v)).map Low.mkQ ≤
          Submodule.span F (Set.range w) := by
        rw [Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      exact hmap (Submodule.mem_map_of_mem hs)
    have hle : LinearMap.range Ψ ⊔ Submodule.span F (w '' (𝒩 : Set β)) ≤
        Submodule.span F (Set.range w) := by
      refine sup_le ?_ (Submodule.span_mono (Set.image_subset_range _ _))
      rintro _ ⟨c, rfl⟩
      rw [hΨ, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hw j)
    have h4 := Submodule.finrank_mono hle
    have h5 : finrank F ↥(Submodule.span F (Set.range w)) ≤ Fintype.card β :=
      finrank_range_le_card w
    have h6 := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [Module.finrank_fintype_fun_eq_card] at h6
    omega

end LA

/-! ### Ideals of sets of generators -/

section Idl

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))} {I : Finset (Fin d)}

/-- An element of the ideal vanishes where the generators vanish. -/
theorem idl_vanish {x : ∀ i, G i} (h : ∀ g ∈ S, g.1 ⊆ I → g.2 x = 0)
    {f : (∀ i, G i) → ZMod p} (hf : f ∈ idl p S I) : f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, hgI, ψ, -, rfl⟩ := hf
    show g.2 x * ψ x = 0
    rw [h g hg hgI, zero_mul]
  | zero => rfl
  | add f g _ _ ihf ihg =>
    show f x + g x = 0
    rw [ihf, ihg, add_zero]
  | smul c f _ ih =>
    show c * f x = 0
    rw [ih, mul_zero]

/-- The ideal on `K` only uses the generators with support in `K`. -/
theorem idl_restrict (K : Finset (Fin d)) : idl p S K ≤ idl p {g | g ∈ S ∧ g.1 ⊆ K} K :=
  Submodule.span_mono (fun f ⟨g, hg, hgK, r⟩ => ⟨g, ⟨hg, hgK⟩, hgK, r⟩)

/-- The ideal on `I` is spanned by the generators of grade `I` and the ideal of the generators of
strictly smaller grades. -/
theorem idl_split (S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))) (I : Finset (Fin d)) :
    idl p S I ≤ Submodule.span (ZMod p) {f | ∃ g ∈ S, g.1 = I ∧ f = g.2} ⊔
      idl p {g | g ∈ S ∧ g.1 ⊂ I} I := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨g, hg, hgI, ψ, hψ, rfl⟩
  by_cases hI : g.1 = I
  · refine Submodule.mem_sup_left ?_
    have hc : ∀ x, ψ x = ψ 0 := fun x => hψ.1 x 0 (fun i hi => by
      rw [hI, Finset.sdiff_self] at hi
      exact absurd hi (Finset.notMem_empty i))
    have e : (fun x => g.2 x * ψ x) = ψ 0 • g.2 := by
      funext x
      rw [hc x]
      show g.2 x * ψ 0 = ψ 0 * g.2 x
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, hI, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨g, ⟨hg, Finset.ssubset_iff_subset_ne.2 ⟨hgI, hI⟩⟩, hgI, ψ, hψ, rfl⟩)

/-- An element of the ideal of a finite family of generators, with coefficients. -/
theorem idl_indexed {κ : Type} [Fintype κ]
    (f : κ → Finset (Fin d) × ((∀ i, G i) → ZMod p)) {α : (∀ i, G i) → ZMod p}
    (h : α ∈ idl p (Set.range f) I) :
    ∃ ψ : κ → (∀ i, G i) → ZMod p, (∀ k, IsFormOn p (I \ (f k).1) (ψ k)) ∧
      ∀ x, α x = ∑ k, (f k).2 x * ψ k x := by
  classical
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨_, ⟨k₀, rfl⟩, hgI, ψ, hψ, rfl⟩ := hg
    refine ⟨fun k x => if k = k₀ then ψ x else 0, fun k => ?_, fun x => ?_⟩
    · by_cases hk : k = k₀
      · subst hk; simpa using hψ
      · simpa [hk] using Ledger.isFormOn_zero (p := p) (G := G) (I \ (f k).1)
    · simp
  | zero => exact ⟨fun _ _ => 0, fun k => Ledger.isFormOn_zero _, fun x => by simp⟩
  | add g g' _ _ ihf ihg =>
    obtain ⟨ψ₁, h₁, e₁⟩ := ihf
    obtain ⟨ψ₂, h₂, e₂⟩ := ihg
    exact ⟨fun k x => ψ₁ k x + ψ₂ k x, fun k => Ledger.isFormOn_add (h₁ k) (h₂ k), fun x => by
      simp [e₁ x, e₂ x, mul_add, Finset.sum_add_distrib]⟩
  | smul c g _ ih =>
    obtain ⟨ψ, h₁, e₁⟩ := ih
    exact ⟨fun k x => c * ψ k x, fun k => Ledger.isFormOn_smul c (h₁ k), fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, e₁ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring⟩

end Idl

/-! ### Labels of one grade -/

section Ext

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ}

/-- Extension by zero of a label of the generators of grade `I`. -/
def extI (J₀ : Fin m₀ → Finset (Fin d)) (I : Finset (Fin d)) :
    ({j // J₀ j = I} → ZMod p) →ₗ[ZMod p] (Fin m₀ → ZMod p) :=
  LinearMap.pi fun j => if h : J₀ j = I then LinearMap.proj ⟨j, h⟩ else 0

theorem extI_apply (J₀ : Fin m₀ → Finset (Fin d)) (I : Finset (Fin d))
    (c : {j // J₀ j = I} → ZMod p) (j : Fin m₀) :
    extI (p := p) J₀ I c j = if h : J₀ j = I then c ⟨j, h⟩ else 0 := by
  unfold extI
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

theorem extI_inj (J₀ : Fin m₀ → Finset (Fin d)) (I : Finset (Fin d)) :
    Function.Injective (extI (p := p) J₀ I) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext j
  have := congrFun hc j.1
  rw [extI_apply, dif_pos j.2] at this
  exact this

theorem extI_supp (J₀ : Fin m₀ → Finset (Fin d)) (I : Finset (Fin d))
    (c : {j // J₀ j = I} → ZMod p) (j : Fin m₀) (hj : extI (p := p) J₀ I c j ≠ 0) : J₀ j = I := by
  by_contra h
  exact hj (by rw [extI_apply, dif_neg h])

theorem extI_sum (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (I : Finset (Fin d)) (c : {j // J₀ j = I} → ZMod p) (x : ∀ i, G i) :
    ∑ j, extI (p := p) J₀ I c j * φ₀ j x = (∑ j : {j // J₀ j = I}, c j • φ₀ j.1) x := by
  classical
  calc ∑ j, extI (p := p) J₀ I c j * φ₀ j x
      = ∑ j ∈ Finset.univ.filter (fun j => J₀ j = I), extI (p := p) J₀ I c j * φ₀ j x :=
        (Finset.sum_filter_of_ne (fun j _ hne => by
          by_contra h
          exact hne (by rw [extI_apply, dif_neg h, zero_mul]))).symm
    _ = ∑ j : {j // J₀ j = I}, extI (p := p) J₀ I c j.1 * φ₀ j.1 x :=
        Finset.sum_subtype _ (by simp) _
    _ = (∑ j : {j // J₀ j = I}, c j • φ₀ j.1) x := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [extI_apply, dif_pos j.2]
        rfl

/-- The weighted length by grades. -/
theorem wlen_grade (ω : ℝ) (J : Fin m₀ → Finset (Fin d)) :
    wlen ω J = ∑ I : Finset (Fin d), (Fintype.card {j // J j = I} : ℝ) * ω ^ (I.card - 1) := by
  classical
  unfold wlen
  rw [← Finset.sum_fiberwise_of_maps_to (g := J) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2] :
    ∀ j ∈ Finset.univ.filter (fun j => J j = I), ω ^ ((J j).card - 1) = ω ^ (I.card - 1))]
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]

end Ext

/-! ### Lemma N -/

/-- The number of the grades `I` with `2 ≤ |I| ≤ 3` strictly above a nonempty grade is `≤ 6`. -/
theorem card_above : ∀ K : Finset (Fin 4), K.Nonempty →
    ((Finset.univ.filter (fun I : Finset (Fin 4) => 2 ≤ I.card ∧ I ⊂ Finset.univ)).filter
      (fun I => K ⊂ I)).card ≤ 6 := by
  decide

section N

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ m' : ℕ}
  {J₀ : Fin m₀ → Finset (Fin 4)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}
  {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

/-- **The new generators of the grade `I`**: a set `NI` of generators of `𝔏'` of grade `I` such
that every generator of `𝔏'` of grade `I` is a combination of the old generators of grade `I`,
of `NI` and of the ideal of the smaller grades of `𝔏'`; `|NI| + q_I ≤ q'_I + z_I`, where `z_I`
is the dimension of the space `Z` of the labels of grade `I` of `𝔏₀` which fall into the ideal of
the smaller grades of `𝔏'`. -/
theorem grade_new (hle : GenLE p (gens J₀ φ₀) (gens J' φ')) (I : Finset (Fin 4)) :
    ∃ (NI : Finset (Fin m')) (Z : Submodule (ZMod p) ({j // J₀ j = I} → ZMod p)),
      (∀ k ∈ NI, J' k = I) ∧
      (∀ c, c ∈ Z ↔ (∑ j : {j // J₀ j = I}, c j • φ₀ j.1) ∈
        idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I) ∧
      (∀ k, J' k = I → φ' k ∈ idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I ⊔
        Submodule.span (ZMod p) (Set.range fun j : {j // J₀ j = I} => φ₀ j.1) ⊔
        Submodule.span (ZMod p) ((fun k => φ' k) '' (NI : Set (Fin m')))) ∧
      NI.card + Fintype.card {j // J₀ j = I} ≤ Fintype.card {k // J' k = I} + finrank (ZMod p) Z := by
  classical
  have ha : ∀ j : {j // J₀ j = I}, φ₀ j.1 ∈ idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I ⊔
      Submodule.span (ZMod p) (Set.range fun k : {k // J' k = I} => φ' k.1) := by
    intro j
    have h1 : φ₀ j.1 ∈ idl p (gens J' φ') (J₀ j.1) := hle (J₀ j.1, φ₀ j.1) ⟨j.1, rfl⟩
    have e := j.2
    rw [e] at h1
    have h2 := idl_split (gens J' φ') I h1
    rw [sup_comm] at h2
    refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono ?_) _) h2
    rintro f ⟨g, ⟨k, rfl⟩, hgI, rfl⟩
    exact ⟨⟨k, hgI⟩, rfl⟩
  obtain ⟨𝒩, Z, hZ, hsp, hc⟩ := exists_new (idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I)
    (fun j : {j // J₀ j = I} => φ₀ j.1) (fun k : {k // J' k = I} => φ' k.1) ha
  refine ⟨𝒩.map (Function.Embedding.subtype _), Z, fun k hk => ?_, hZ, fun k hk => ?_, ?_⟩
  · obtain ⟨k', -, rfl⟩ := Finset.mem_map.1 hk
    exact k'.2
  · have h := hsp ⟨k, hk⟩
    refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono ?_) _) h
    rintro _ ⟨k', hk', rfl⟩
    exact ⟨k'.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨k', hk', rfl⟩), rfl⟩
  · rw [Finset.card_map]
    exact hc

/-- **Lemma N** (§5 of `Thm14S5.lean`): few new generators.  If `𝔏₀` is strong at
`L₀ ≥ 12 ω²`, `ω ≥ 1`, and `𝔏'` is a list of proper factors which dominates `𝔏₀` with
`wlen ω 𝔏' ≤ wlen ω 𝔏₀ + W`, then all generators of `𝔏'` lie in the ideal (on their own
supports) of `𝔏₀` and of a set `𝒩` of at most `2 W` generators of `𝔏'`. -/
theorem lemmaN {L₀ ω W : ℝ} (hω : 1 ≤ ω) (hL : 12 * ω ^ 2 ≤ L₀)
    (hs : StrongList p L₀ J₀ φ₀) (hP' : ProperFactors p J' φ')
    (hle : GenLE p (gens J₀ φ₀) (gens J' φ')) (hw : wlen ω J' ≤ wlen ω J₀ + W) :
    ∃ 𝒩 : Finset (Fin m'), (𝒩.card : ℝ) ≤ 2 * W ∧
      GenLE p (gens J' φ') (gens J₀ φ₀ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m'))) := by
  classical
  choose NI Z hNI hZ hsp hcard using grade_new (φ₀ := φ₀) (φ' := φ') hle
  set 𝒩 : Finset (Fin m') := Finset.univ.biUnion NI with h𝒩
  set S : Set (Finset (Fin 4) × ((∀ i, G i) → ZMod p)) :=
    gens J₀ φ₀ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m')) with hS
  have hmem𝒩 : ∀ I, ∀ k ∈ NI I, k ∈ 𝒩 := fun I k hk =>
    Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, hk⟩
  have hgrade : ∀ k ∈ 𝒩, k ∈ NI (J' k) := by
    intro k hk
    obtain ⟨I, -, hkI⟩ := Finset.mem_biUnion.1 hk
    rw [hNI I k hkI]
    exact hkI
  -- the ideal of the smaller grades of `𝔏'`
  have hLow : ∀ I, (∀ I' ⊂ I, ∀ k, J' k = I' → φ' k ∈ idl p S I') →
      idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I ≤ idl p {g | g ∈ S ∧ g.1 ⊂ I} I := by
    intro I ih
    refine Submodule.span_le.2 ?_
    rintro f ⟨g, ⟨⟨k, rfl⟩, hgs⟩, hgI, ψ, hψ, rfl⟩
    have h1 := idl_restrict (J' k) (ih _ hgs k rfl)
    have h2 : idl p {g | g ∈ S ∧ g.1 ⊆ J' k} (J' k) ≤ idl p {g | g ∈ S ∧ g.1 ⊂ I} (J' k) :=
      idl_mono (S := {g | g ∈ S ∧ g.1 ⊆ J' k}) (S' := {g | g ∈ S ∧ g.1 ⊂ I})
        (fun g hg => ⟨hg.1, lt_of_le_of_lt hg.2 hgs⟩) _
    exact mul_mem_idl hgI (h2 h1) hψ
  have claim : ∀ I, ∀ k, J' k = I → φ' k ∈ idl p S I := by
    intro I
    induction I using Finset.strongInduction with
    | H I ih =>
      intro k hk
      have h := hsp I k hk
      refine (sup_le (sup_le ?_ ?_) ?_ : _ ≤ idl p S I) h
      · exact (hLow I ih).trans (idl_mono (S := {g | g ∈ S ∧ g.1 ⊂ I}) (S' := S)
          (fun g hg => hg.1) I)
      · refine Submodule.span_le.2 ?_
        rintro f ⟨j, rfl⟩
        have h1 : φ₀ j.1 ∈ idl p S (J₀ j.1) :=
          gen_mem (p := p) (S := S) (g := (J₀ j.1, φ₀ j.1)) (Or.inl ⟨j.1, rfl⟩)
        have e := j.2
        rw [e] at h1
        exact h1
      · refine Submodule.span_le.2 ?_
        rintro f ⟨k', hk', rfl⟩
        have hk'' := Finset.mem_coe.1 hk'
        have h1 : φ' k' ∈ idl p S (J' k') :=
          gen_mem (p := p) (S := S) (g := (J' k', φ' k'))
            (Or.inr ⟨k', Finset.mem_coe.2 (hmem𝒩 I k' hk''), rfl⟩)
        rw [hNI I k' hk''] at h1
        exact h1
  refine ⟨𝒩, ?_, ?_⟩
  swap
  · rintro g ⟨k, rfl⟩
    exact claim _ k rfl
  -- the count
  have hP₀ := hs.1
  have hω0 : (0 : ℝ) ≤ ω := by linarith
  -- slopes
  have hz1 : ∀ I : Finset (Fin 4), 2 ≤ I.card → I ⊂ Finset.univ →
      L₀ * (finrank (ZMod p) (Z I) : ℝ) ≤ ((𝒩.filter (fun k => J' k ⊂ I)).card : ℝ) := by
    intro I hI2 hIu
    by_cases hpos : 0 < finrank (ZMod p) (Z I)
    swap
    · rw [Nat.eq_zero_of_not_pos hpos]
      simp
    by_contra hlt
    push Not at hlt
    have hfr : finrank (ZMod p) ((Z I).map (extI (p := p) J₀ I)) = finrank (ZMod p) (Z I) :=
      (Submodule.equivMapOfInjective _ (extI_inj J₀ I) (Z I)).finrank_eq.symm
    obtain ⟨c, hc, hno⟩ := hs.2.2 I hI2 hIu ((Z I).map (extI (p := p) J₀ I))
      (by
        rintro c ⟨c', -, rfl⟩ j hj
        exact extI_supp J₀ I c' j hj)
      (by rw [hfr]; exact hpos)
    obtain ⟨c', hc', rfl⟩ := hc
    have hmem := hLow I (fun I' _ => claim I') ((hZ I c').1 hc')
    let f : {j : Fin m₀ // J₀ j ⊂ I} ⊕ {k : Fin m' // k ∈ 𝒩.filter (fun k => J' k ⊂ I)} →
        Finset (Fin 4) × ((∀ i, G i) → ZMod p) :=
      Sum.elim (fun j => (J₀ j.1, φ₀ j.1)) (fun k => (J' k.1, φ' k.1))
    have hsub : {g | g ∈ S ∧ g.1 ⊂ I} ⊆ Set.range f := by
      rintro g ⟨hg | hg, hgI⟩
      · obtain ⟨j, rfl⟩ := hg
        exact ⟨Sum.inl ⟨j, hgI⟩, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := hg
        exact ⟨Sum.inr ⟨k, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hk, hgI⟩⟩, rfl⟩
    obtain ⟨ψ, hψ, heq⟩ := idl_indexed f (idl_mono hsub I hmem)
    have hrel : RelRankOnLE p I (Finset.univ.filter fun j => J₀ j ⊂ I) J₀ φ₀
        (fun x => ∑ j, extI (p := p) J₀ I c' j * φ₀ j x)
        (𝒩.filter (fun k => J' k ⊂ I)).card := by
      refine ⟨fun x => ∑ k : {k : Fin m' // k ∈ 𝒩.filter (fun k => J' k ⊂ I)},
        φ' k.1 x * ψ (Sum.inr k) x, ?_, ?_⟩
      · have hq : ∀ k : {k : Fin m' // k ∈ 𝒩.filter (fun k => J' k ⊂ I)},
            (J' k.1).Nonempty ∧ J' k.1 ⊂ I ∧ IsFormOn p (J' k.1) (φ' k.1) ∧
              IsFormOn p (I \ J' k.1) (ψ (Sum.inr k)) :=
          fun k => ⟨(hP' k.1).1, (Finset.mem_filter.1 k.2).2, (hP' k.1).2.2, hψ (Sum.inr k)⟩
        refine RanSteps.Three.prOn_of_fintype I (fun k => J' k.1) (fun k => φ' k.1)
          (fun k => ψ (Sum.inr k)) hq (fun x => rfl) ?_
        rw [Fintype.card_coe]
      · refine ⟨fun j => if h : J₀ j ⊂ I then ψ (Sum.inl ⟨j, h⟩) else fun _ => 0,
          fun j hj => ?_, fun x => ?_⟩
        · beta_reduce
          rw [dif_pos (Finset.mem_filter.1 hj).2]
          exact hψ (Sum.inl ⟨j, (Finset.mem_filter.1 hj).2⟩)
        · beta_reduce
          rw [extI_sum, heq x, Fintype.sum_sum_type]
          simp only [f, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_right]
          rw [Finset.sum_subtype (Finset.univ.filter fun j => J₀ j ⊂ I) (p := fun j => J₀ j ⊂ I)
            (by simp)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [dif_pos j.2]
    refine hno _ ?_ (by convert hrel)
    rw [hfr]
    exact hlt.le
  have hz0 : ∀ I : Finset (Fin 4), ¬ (2 ≤ I.card ∧ I ⊂ Finset.univ) →
      finrank (ZMod p) (Z I) = 0 := by
    intro I hI
    by_cases hA : IsEmpty {j // J₀ j = I}
    · have h1 := Submodule.finrank_le (Z I)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero] at h1
      omega
    · rw [not_isEmpty_iff] at hA
      obtain ⟨⟨j, hj⟩⟩ := hA
      have hne : I.Nonempty := hj ▸ (hP₀ j).1
      have hcn : Iᶜ.Nonempty := hj ▸ (hP₀ j).2.1
      have hIu : I ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        rintro rfl
        simp at hcn
      have hc1 : I.card = 1 := by
        have := Finset.card_pos.2 hne
        have : ¬ 2 ≤ I.card := fun h => hI ⟨h, hIu⟩
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc1
      have hbot : Z {i} = ⊥ := by
        rw [eq_bot_iff]
        intro c hc
        rw [Submodule.mem_bot]
        have h1 := (hZ {i} c).1 hc
        have h2 : ∀ x, ∑ j, extI (p := p) J₀ {i} c j * φ₀ j x = 0 := by
          intro x
          rw [extI_sum]
          refine idl_vanish (fun g hg hgi => ?_) h1
          obtain ⟨⟨k, rfl⟩, hgs⟩ := hg
          have h3 : J' k = ∅ := Finset.ssubset_singleton_iff.1 hgs
          have h4 := (hP' k).1
          rw [h3] at h4
          simp at h4
        have h5 := hs.2.1 i (extI (p := p) J₀ {i} c) (fun j hj => extI_supp J₀ {i} c j hj) h2
        exact extI_inj J₀ {i} (by
          rw [map_zero]
          funext j
          exact h5 j)
      rw [hbot, finrank_bot]
  -- sums
  set 𝒢 : Finset (Finset (Fin 4)) :=
    Finset.univ.filter (fun I : Finset (Fin 4) => 2 ≤ I.card ∧ I ⊂ Finset.univ) with h𝒢
  have hw1 : ∀ I : Finset (Fin 4), (1 : ℝ) ≤ ω ^ (I.card - 1) := fun I => one_le_pow₀ hω
  have hcard𝒩 : 𝒩.card = ∑ I : Finset (Fin 4), (NI I).card := by
    rw [h𝒩]
    refine Finset.card_biUnion (fun I _ I' _ hII => ?_)
    show Disjoint (NI I) (NI I')
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact hII ((hNI I k hk).symm.trans (hNI I' k hk'))
  have hA : (𝒩.card : ℝ) ≤ ∑ I : Finset (Fin 4), ω ^ (I.card - 1) * ((NI I).card : ℝ) := by
    rw [hcard𝒩]
    push_cast
    refine Finset.sum_le_sum (fun I _ => ?_)
    have h0 : (0 : ℝ) ≤ ((NI I).card : ℝ) := Nat.cast_nonneg _
    nlinarith [hw1 I]
  have hB : ∑ I : Finset (Fin 4), ω ^ (I.card - 1) * ((NI I).card : ℝ) ≤
      ∑ I : Finset (Fin 4), ω ^ (I.card - 1) *
        ((Fintype.card {k // J' k = I} : ℝ) - (Fintype.card {j // J₀ j = I} : ℝ) +
          (finrank (ZMod p) (Z I) : ℝ)) := by
    refine Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left ?_ (by linarith [hw1 I]))
    have := hcard I
    have h' : ((NI I).card : ℝ) + (Fintype.card {j // J₀ j = I} : ℝ) ≤
        (Fintype.card {k // J' k = I} : ℝ) + (finrank (ZMod p) (Z I) : ℝ) := by
      exact_mod_cast this
    linarith
  have hC : ∑ I : Finset (Fin 4), ω ^ (I.card - 1) *
        ((Fintype.card {k // J' k = I} : ℝ) - (Fintype.card {j // J₀ j = I} : ℝ) +
          (finrank (ZMod p) (Z I) : ℝ)) =
      wlen ω J' - wlen ω J₀ +
        ∑ I : Finset (Fin 4), ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) := by
    rw [wlen_grade, wlen_grade, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    ring
  have hD : ∑ I : Finset (Fin 4), ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) ≤
      ω ^ 2 * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) := by
    have e : ∑ I : Finset (Fin 4), ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) =
        ∑ I ∈ 𝒢, ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) := by
      rw [h𝒢]
      refine (Finset.sum_filter_of_ne (fun I _ hne => ?_)).symm
      by_contra hI
      exact hne (by rw [hz0 I hI]; simp)
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum (fun I hI => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hIu := (Finset.mem_filter.1 hI).2.2
    have h4 : I.card < 4 := by
      have := Finset.card_lt_card hIu
      simpa using this
    exact pow_le_pow_right₀ hω (by omega)
  have hE : L₀ * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) ≤ 6 * (𝒩.card : ℝ) := by
    rw [Finset.mul_sum]
    have h1 : ∑ I ∈ 𝒢, L₀ * (finrank (ZMod p) (Z I) : ℝ) ≤
        ∑ I ∈ 𝒢, ((𝒩.filter (fun k => J' k ⊂ I)).card : ℝ) :=
      Finset.sum_le_sum (fun I hI => hz1 I (Finset.mem_filter.1 hI).2.1 (Finset.mem_filter.1 hI).2.2)
    have h2 : ∑ I ∈ 𝒢, (𝒩.filter (fun k => J' k ⊂ I)).card ≤ 6 * 𝒩.card := by
      calc ∑ I ∈ 𝒢, (𝒩.filter (fun k => J' k ⊂ I)).card
          = ∑ I ∈ 𝒢, ∑ k ∈ 𝒩, (if J' k ⊂ I then 1 else 0) :=
            Finset.sum_congr rfl (fun I _ => Finset.card_filter _ _)
        _ = ∑ k ∈ 𝒩, ∑ I ∈ 𝒢, (if J' k ⊂ I then 1 else 0) := Finset.sum_comm
        _ = ∑ k ∈ 𝒩, (𝒢.filter (fun I => J' k ⊂ I)).card :=
            Finset.sum_congr rfl (fun k _ => (Finset.card_filter _ _).symm)
        _ ≤ ∑ k ∈ 𝒩, 6 := Finset.sum_le_sum (fun k _ => by
            have := card_above (J' k) (hP' k).1
            convert this)
        _ = 6 * 𝒩.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : (∑ I ∈ 𝒢, ((𝒩.filter (fun k => J' k ⊂ I)).card : ℝ)) ≤ 6 * (𝒩.card : ℝ) := by
      exact_mod_cast h2
    linarith
  have hF : 12 * ω ^ 2 * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) ≤
      L₀ * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) :=
    mul_le_mul_of_nonneg_right hL (Finset.sum_nonneg (fun I _ => Nat.cast_nonneg _))
  linarith

end N

end RestrictedKAP.PIT.Thm14.S5
