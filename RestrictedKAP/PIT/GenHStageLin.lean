module

public import RestrictedKAP.PIT.GenHInit

/-!
# The unary halving stage at general arity: linear algebra and form calculus

Auxiliary lemmas for `Gen.HStageStmt` ([H] = `halving_general.tex`, §5 and Proposition 6.3).

* `cdim_shift_le` ([H, Lemma 5.1]), `cdim_trans`, `cdim_biInf_le`, `exists_coords_in`
  (the vectors `e_k` and functionals `ℓ_k` of [H, Proposition 6.3, Step 3]),
  `train_var` ([H, Lemma 5.3] with a variable number `q ≤ ⌈1/β⌉` of training labels).
* forms: `isFormOn_univ_of_inIdealOf_GenHStage`, `isFormOn_univ_of_pr`, `partitionRankLE_compSlot`
  ([H, Proposition 6.3, Step 4(a)]), `partitionRankLE_neg`, `partitionRankLE_ite_sum`,
  `anchor_expand` ([H, (6.4)]), `yBox_le_of_genLE` (general arity).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply yBox_spec)
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_add cdim_inf_le cdim_mono_left cdim_anti
  cdim_chain cdim_sub cdim_inf_self cdim_inf_self' cdim_of_le cdim_top exists_coords
  training_gen isFormOn_compSlot isFormOn_fix lin_of_form isFormOn_slot)

/-! ### Linear algebra -/

section LinAlg

variable {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- **[H, Lemma 5.1]**: for `V ≤ V₀`,
`codim(A ∩ V + B ∩ V ≤ V) ≤ codim(A ∩ V₀ + B ∩ V₀ ≤ V₀) + codim(V ≤ V₀)`. -/
theorem cdim_shift_le {V V₀ : Submodule F E} (hV : V ≤ V₀) (A B : Submodule F E) :
    cdim V ((A ⊓ V) ⊔ (B ⊓ V)) ≤ cdim V₀ ((A ⊓ V₀) ⊔ (B ⊓ V₀)) + cdim V₀ V := by
  have h1 := cdim_sub V A B
  have h2 := cdim_sub V₀ A B
  have h3 : cdim V A ≤ cdim V₀ A := cdim_mono_left hV A
  have h4 : cdim (V₀ ⊓ B) (A ⊓ (V ⊓ B)) ≤ cdim (V₀ ⊓ B) (V ⊓ B) + cdim (V ⊓ B) A :=
    cdim_chain (V₀ ⊓ B) (V ⊓ B) A
  have h5 : cdim (V₀ ⊓ B) A ≤ cdim (V₀ ⊓ B) (A ⊓ (V ⊓ B)) := cdim_anti _ inf_le_left
  have h6 : cdim (V₀ ⊓ B) (V ⊓ B) ≤ cdim V₀ V := by
    have a1 : cdim (V₀ ⊓ B) (V ⊓ B) ≤ cdim (V₀ ⊓ B) (V ⊓ (V₀ ⊓ B)) :=
      cdim_anti _ (inf_le_inf_left _ inf_le_right)
    rw [cdim_inf_self] at a1
    exact a1.trans (cdim_mono_left inf_le_left V)
  omega

/-- `codim(W ≤ V₀) = codim(V ≤ V₀) + codim(W ≤ V)` for `W ≤ V ≤ V₀`. -/
theorem cdim_trans {W V V₀ : Submodule F E} (hW : W ≤ V) (hV : V ≤ V₀) :
    cdim V₀ W = cdim V₀ V + cdim V W := by
  have h1 := cdim_add V₀ W
  have h2 := cdim_add V₀ V
  have h3 := cdim_add V W
  rw [inf_eq_left.2 (hW.trans hV)] at h1
  rw [inf_eq_left.2 hV] at h2
  rw [inf_eq_left.2 hW] at h3
  omega

/-- `codim` of a finite intersection. -/
theorem cdim_biInf_le {ι : Type*} [DecidableEq ι] (V : Submodule F E) (A : ι → Submodule F E)
    (s : Finset ι) : cdim V (⨅ k ∈ s, A k) ≤ ∑ k ∈ s, cdim V (A k) := by
  induction s using Finset.induction_on with
  | empty => simp [cdim_top]
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha]
    exact (cdim_inf_le V _ _).trans (Nat.add_le_add_left ih _)

theorem cdim_iInf_le {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Submodule F E)
    (A : ι → Submodule F E) : cdim V (⨅ k, A k) ≤ ∑ k, cdim V (A k) := by
  have := cdim_biInf_le V A Finset.univ
  simpa using this

/-- `codim(K ≤ X) = dim X - dim K` for `K ≤ X`. -/
theorem cdim_eq_sub {X K : Submodule F E} (h : K ≤ X) :
    cdim X K = finrank F X - finrank F K := by
  unfold cdim
  rw [inf_eq_left.2 h]

/-- **Coordinates inside a subspace** ([H, Proposition 6.3, Step 3]): vectors of `N` (the images
of `e`) and functionals `ℓ` with `v - e (ℓ v) ∈ K ⊓ N` for `v ∈ N`, when
`codim(K ∩ N ≤ N) ≤ n`. -/
theorem exists_coords_in (N K : Submodule F E) (n : ℕ) :
    ∃ (e : (Fin n → F) →ₗ[F] E) (ℓ : E →ₗ[F] (Fin n → F)), (∀ c, e c ∈ N) ∧
      (cdim N K ≤ n → ∀ v ∈ N, v - e (ℓ v) ∈ K ⊓ N) := by
  set K' : Submodule F N := (K ⊓ N).comap N.subtype with hK'
  obtain ⟨e', ℓ', h'⟩ := exists_coords K' n
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective N.subtype (Submodule.ker_subtype N)
  have hg' : ∀ x : N, g x = x := fun x => by
    have := congrArg (fun f => f x) hg
    simpa using this
  refine ⟨N.subtype ∘ₗ e', ℓ' ∘ₗ g, fun c => (e' c).2, fun hn v hv => ?_⟩
  have hfr : finrank F (↥N ⧸ K') ≤ n := by
    have h1 := Submodule.finrank_quotient_add_finrank K'
    have h2 : finrank F K' = finrank F ↥(K ⊓ N) :=
      (Submodule.comapSubtypeEquivOfLe (inf_le_right : K ⊓ N ≤ N)).finrank_eq
    have h3 := cdim_add N K
    omega
  have h1 := h' hfr ⟨v, hv⟩
  have h2 : ((⟨v, hv⟩ : N) - e' (ℓ' ⟨v, hv⟩) : N) ∈ K' := h1
  have h3 : (((⟨v, hv⟩ : N) - e' (ℓ' ⟨v, hv⟩) : N) : E) ∈ K ⊓ N := h2
  have h4 : g v = ⟨v, hv⟩ := hg' ⟨v, hv⟩
  simpa [h4] using h3

end LinAlg

/-! ### Training with a variable number of labels -/

section Train

variable {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {Λ : Type*} [AddCommGroup Λ] [Module F Λ]

/-- **Training** ([H, Lemma 5.3]): `q ≤ ⌈1/β⌉` labels `t k ∈ 𝒦` such that, inside
`V = V₀ ⊓ ⨅ k, Kf (t k)`, the mean codimension of `Kf h ∩ V + Kf h' ∩ V` is at most `β R`. -/
theorem train_var (𝒦 : Submodule F Λ) [Fintype 𝒦] (Kf : Λ → Submodule F E)
    (V₀ : Submodule F E) (R : ℕ) (hR : ∀ h ∈ 𝒦, cdim V₀ (Kf h) ≤ R) (β : ℝ) (hβ : 0 < β) :
    ∃ (q : ℕ) (t : Fin q → Λ), q ≤ ⌈1 / β⌉₊ ∧ (∀ k, t k ∈ 𝒦) ∧
      ∑ h : 𝒦, ∑ h' : 𝒦, (cdim (V₀ ⊓ ⨅ k, Kf (t k))
        ((Kf h ⊓ (V₀ ⊓ ⨅ k, Kf (t k))) ⊔ (Kf h' ⊓ (V₀ ⊓ ⨅ k, Kf (t k)))) : ℝ) ≤
        β * R * (Fintype.card 𝒦 : ℝ) ^ 2 := by
  classical
  set Vs : Finset 𝒦 → Submodule F E := fun s => V₀ ⊓ ⨅ k ∈ s, Kf (k : Λ) with hVs
  obtain ⟨s, -, hcard, hsum⟩ := training_gen (fun s (h : 𝒦) => cdim (Vs s) (Kf h)) R ∅
    (fun h => (cdim_mono_left inf_le_left _).trans (hR h h.2)) β hβ
  rw [Finset.card_empty, zero_add] at hcard
  have e := s.equivFin
  have hV : (V₀ ⊓ ⨅ k : Fin s.card, Kf ((e.symm k : 𝒦) : Λ)) = Vs s := by
    rw [hVs]
    congr 1
    apply le_antisymm
    · refine le_iInf₂ fun x hx => ?_
      have := iInf_le (fun k : Fin s.card => Kf ((e.symm k : 𝒦) : Λ)) (e ⟨x, hx⟩)
      simpa using this
    · exact le_iInf fun k => iInf₂_le ((e.symm k : 𝒦)) (e.symm k).2
  refine ⟨s.card, fun k => ((e.symm k : 𝒦) : Λ), hcard, fun k => (e.symm k : 𝒦).2, ?_⟩
  rw [hV]
  refine le_trans (le_of_eq ?_) hsum
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  have h1 := cdim_sub (Vs s) (Kf h) (Kf h')
  have h2 : Vs s ⊓ Kf h' = Vs (insert h' s) := by
    simp only [hVs]
    rw [Finset.iInf_insert, inf_assoc, inf_comm (Kf (h' : Λ))]
  rw [h2] at h1
  show _ = ((cdim (Vs s) (Kf h) : ℕ) : ℝ) - ((cdim (Vs (insert h' s)) (Kf h) : ℕ) : ℝ)
  rw [h1]
  push_cast
  ring

end Train

/-! ### Forms -/

section Forms

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem isFormOn_prod_compl' {S : Finset (Fin d)} {f g : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) (hg : IsFormOn p Sᶜ g) : IsFormOn p Finset.univ (fun x => f x * g x) := by
  have e : S ∪ Sᶜ = (Finset.univ : Finset (Fin d)) := Finset.union_compl _
  exact e ▸ isFormOn_mul disjoint_compl_right hf hg

theorem isFormOn_univ_of_inIdealOf_GenHStage {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} (hφ : ∀ j, IsFormOn p (J j) (φ j))
    {f : (∀ i, G i) → ZMod p} (h : InIdealOf p J φ f) : IsFormOn p Finset.univ f := by
  obtain ⟨ψ, hψ, he⟩ := h
  have : f = fun x => ∑ j ∈ Finset.univ, φ j x * ψ j x := funext he
  rw [this]
  exact isFormOn_sum _ (fun j x => φ j x * ψ j x) fun j _ => isFormOn_prod_compl' (hφ j) (hψ j)

theorem isFormOn_univ_of_pr {E : (∀ i, G i) → ZMod p} {r : ℕ} (h : PartitionRankLE p E r) :
    IsFormOn p Finset.univ E := by
  obtain ⟨r', -, S, β, γ, hS, hE⟩ := h
  have : E = fun x => ∑ j ∈ Finset.univ, β j x * γ j x := funext hE
  rw [this]
  exact isFormOn_sum _ (fun j x => β j x * γ j x) fun j _ =>
    isFormOn_prod_compl' (hS j).2.2.1 (hS j).2.2.2

theorem isFormOn_sub' {I : Finset (Fin d)} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x - g x) := by
  have : (fun x => f x - g x) = fun x => f x + (-1) * g x := by funext x; ring
  rw [this]
  exact isFormOn_add hf (isFormOn_smul (-1) hg)

/-- **[H, Proposition 6.3, Step 4(a)]**: composing with a linear map in one slot does not increase
the partition rank. -/
theorem partitionRankLE_compSlot {E : (∀ i, G i) → ZMod p} {r : ℕ} (h : PartitionRankLE p E r)
    (i : Fin d) (M : G i →ₗ[ZMod p] G i) :
    PartitionRankLE p (fun x => E (Function.update x i (M (x i)))) r := by
  obtain ⟨r', hr', S, β, γ, hS, hE⟩ := h
  exact ⟨r', hr', S, fun j x => β j (Function.update x i (M (x i))),
    fun j x => γ j (Function.update x i (M (x i))),
    fun j => ⟨(hS j).1, (hS j).2.1, isFormOn_compSlot (hS j).2.2.1 i M,
      isFormOn_compSlot (hS j).2.2.2 i M⟩, fun x => hE _⟩

theorem partitionRankLE_neg {E : (∀ i, G i) → ZMod p} {r : ℕ} (h : PartitionRankLE p E r) :
    PartitionRankLE p (fun x => -E x) r := by
  obtain ⟨r', hr', S, β, γ, hS, hE⟩ := h
  refine ⟨r', hr', S, fun j x => (-1) * β j x, γ,
    fun j => ⟨(hS j).1, (hS j).2.1, isFormOn_smul (-1) (hS j).2.2.1, (hS j).2.2.2⟩, fun x => ?_⟩
  beta_reduce
  rw [hE x, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem partitionRankLE_add' {E E' : (∀ i, G i) → ZMod p} {r s : ℕ} (h : PartitionRankLE p E r)
    (h' : PartitionRankLE p E' s) : PartitionRankLE p (fun x => E x + E' x) (r + s) := by
  obtain ⟨r1, hr1, I1, β1, γ1, hI1, hsum1⟩ := h
  obtain ⟨r2, hr2, I2, β2, γ2, hI2, hsum2⟩ := h'
  refine ⟨r1 + r2, Nat.add_le_add hr1 hr2, Fin.append I1 I2, Fin.append β1 β2, Fin.append γ1 γ2,
    ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [Fin.append_left] using hI1 a
    · simpa [Fin.append_right] using hI2 b
  · intro x
    beta_reduce
    rw [Fin.sum_univ_add, hsum1 x, hsum2 x]
    simp [Fin.append_left, Fin.append_right]

/-- A sum of `n` (conditional) partition products has partition rank `≤ n`. -/
theorem partitionRankLE_ite_sum {n : ℕ} (Q : Fin n → Prop) [DecidablePred Q]
    (C : Fin n → Finset (Fin d)) (γ g : Fin n → (∀ i, G i) → ZMod p)
    (h : ∀ s, Q s → (C s).Nonempty ∧ (C s)ᶜ.Nonempty ∧ IsFormOn p (C s) (γ s) ∧
      IsFormOn p (C s)ᶜ (g s)) :
    PartitionRankLE p (fun x => ∑ s, if Q s then γ s x * g s x else 0) n := by
  classical
  refine ⟨(Finset.univ.filter Q).card, ?_, fun j => C ((Finset.univ.filter Q).equivFin.symm j),
    fun j => γ ((Finset.univ.filter Q).equivFin.symm j),
    fun j => g ((Finset.univ.filter Q).equivFin.symm j), fun j => ?_, fun x => ?_⟩
  · simpa using Finset.card_le_univ (Finset.univ.filter Q)
  · exact h _ (Finset.mem_filter.1 ((Finset.univ.filter Q).equivFin.symm j).2).2
  · beta_reduce
    rw [← Finset.sum_filter]
    rw [← Finset.sum_coe_sort (Finset.univ.filter Q) (fun s => γ s x * g s x)]
    exact (Equiv.sum_comp (Finset.univ.filter Q).equivFin.symm
      (fun s : {s // s ∈ Finset.univ.filter Q} => γ s x * g s x)).symm

/-- **The anchor expansion** ([H, (6.4)]): a form `D` on all slots, expanded in the slot `i` along
coordinates `(e, ℓ)`. -/
theorem anchor_expand {D : (∀ i, G i) → ZMod p} (hD : IsFormOn p Finset.univ D) (i : Fin d)
    {n : ℕ} (e : (Fin n → ZMod p) →ₗ[ZMod p] G i) (ℓ : G i →ₗ[ZMod p] (Fin n → ZMod p))
    (y : ∀ i, G i) :
    D y = D (Function.update y i (y i - e (ℓ (y i)))) +
      ∑ k, ℓ (y i) k * D (Function.update y i (e (fun j => if k = j then 1 else 0))) := by
  classical
  have hl := lin_of_form hD (Finset.mem_univ i) y
  have e1 : y i = (y i - e (ℓ (y i))) + e (ℓ (y i)) := by abel
  have e2 := LinearMap.pi_apply_eq_sum_univ e (ℓ (y i))
  have e3 : D y = hl.mk' _ (y i) := by simp
  have e4 : hl.mk' _ (y i) = hl.mk' _ (y i - e (ℓ (y i))) + hl.mk' _ (e (ℓ (y i))) := by
    rw [← map_add, ← e1]
  rw [e3, e4, e2, map_sum]
  simp only [map_smul, smul_eq_mul, IsLinearMap.mk'_apply]

/-- Additivity of a form on all slots in the slot `i`. -/
theorem form_split {D : (∀ i, G i) → ZMod p} (hD : IsFormOn p Finset.univ D) (i : Fin d)
    (x : ∀ i, G i) (z : G i) :
    D x = D (Function.update x i z) + D (Function.update x i (x i - z)) := by
  have h := hD.2 i (Finset.mem_univ i) x z (x i - z)
  rw [add_sub_cancel, Function.update_eq_self] at h
  exact h

end Forms

/-! ### The box of the unaries -/

section YBox

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m m' : ℕ}
  {J : Fin m → Finset (Fin d)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {J' : Fin m' → Finset (Fin d)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

theorem mem_yBox_of' (hP : ProperFactors p J φ) {u : Fin d} {x : ∀ i, G i}
    (h : ∀ j, J j = {u} → φ j x = 0) : x u ∈ yBox J φ u := by
  show unMap J φ u (x u) = 0
  funext j
  rw [unMap_apply hP u x j]
  split_ifs with hj
  · exact h j hj
  · rfl

/-- A list which dominates `𝔏` has a smaller box of unaries (general arity). -/
theorem yBox_le_of_genLE (hP : ProperFactors p J φ) (hP' : ProperFactors p J' φ')
    (hle : GenLE p (gens J φ) (gens J' φ')) (u : Fin d) : yBox J' φ' u ≤ yBox J φ u := by
  intro y hy
  have e : (Function.update (0 : ∀ i, G i) u y) u = y := Function.update_self _ _ _
  have hx : (Function.update (0 : ∀ i, G i) u y) u ∈ yBox J' φ' u := by rw [e]; exact hy
  rw [← e]
  refine mem_yBox_of' hP (fun j hj => ?_)
  have h1 : φ j ∈ idl p (gens J' φ') (J j) := hle (J j, φ j) ⟨j, rfl⟩
  rw [hj] at h1
  refine RestrictedKAP.PIT.Thm14.S5.idl_vanish (fun g hg hgu => ?_) h1
  obtain ⟨k, rfl⟩ := hg
  exact yBox_spec hP' (((hP' k).1.subset_singleton_iff).1 hgu) hx

/-- At a point of the box of the unaries, only the non-unary generators contribute. -/
theorem sum_nonunary (hP : ProperFactors p J φ) (ψ : Fin m → (∀ i, G i) → ZMod p)
    {y : ∀ i, G i} (hy : ∀ l, y l ∈ yBox J φ l) :
    ∑ k, φ k y * ψ k y = ∑ k, if 2 ≤ (J k).card then φ k y * ψ k y else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : 2 ≤ (J k).card
  · rw [if_pos h]
  · rw [if_neg h]
    have h1 : (J k).card = 1 := by
      have := Finset.card_pos.2 (hP k).1
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
    rw [yBox_spec hP hu (hy u), zero_mul]

end YBox

end RestrictedKAP.PIT.Gen
