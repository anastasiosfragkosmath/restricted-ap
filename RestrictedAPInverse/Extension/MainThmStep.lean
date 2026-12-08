module

public import RestrictedAPInverse.Extension.MainThmExt
public import RestrictedAPInverse.Rank.NzSlices

/-!
# [MultilinearExtensions] Theorem 1.4: the basis choice and the claim of the induction step (`arXiv:1906.04807v1/main.tex` L558-L580)

Setting of Proposition `mainThmIndStep`: `β` is a mixed-linear map whose coordinate sets lie in a down-set `F`, `S` is a maximal
set of `F`, and the forms of `β` with coordinate set `S` are combined linearly (`Lmap β S c = ∑_{I_j = S} c_j β_j`).

* `basis_choice`: a basis `e` of the coefficient space `F_p^m` and a set `isA` of its indices such that
  `e k`, `isA k`, are highly biased (the forms `α_i`), while every vector with a nonzero coordinate at an index outside `isA` has
  bias below the threshold `τ` (the maximality of the independent family of highly biased combinations; the other basis vectors
  are the `ρ_i`). The source orders the `ρ_i`; here the basis is indexed by a finite type and `ord` orders it.
* `claim_zero`, `claim_step`, `claim_final` (the claim of L569-L572, its induction step and its final form):
  At stage `i` the top forms `e k` with `isA k ∨ i ≤ ord k` are still imposed (`actTop`), the others have been removed, and `Bi` is
  a variety (`VarSet`) of codimension at most `i m` defined by forms with coordinate sets in `F ∖ {S}` (`PB`) that ignore the
  `S`-coordinates. The step is `extension_step` (`removal of ρ = e k₀`); at a stage where `e k₀` is an `α` nothing changes.
  The bias estimate of the source (`bias-estimate`, [MultilinearExtensions] L563-L566) is the hypothesis `hQ`; its lower-order
  terms (the `σ_i β_i(x_{S ∩ I_i})`, which the source discards with `mlBias`) never occur here, because `QrCondition` only
  puts coefficients on the forms of full support.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

section LinAlg

variable {m : ℕ} (β : MixedLinearMap p G m) (S : Finset ι)

/-- The linear combination `∑_{j : I_j = S} c_j β_j` of the forms of `β` with coordinate set `S`. -/
def Lmap : (Fin m → ZMod p) →ₗ[ZMod p] ((∀ i, G i) → ZMod p) where
  toFun c := fun w => ∑ j ∈ Finset.univ.filter (fun j => β.supp j = S), c j * β.comp j w
  map_add' c c' := by
    funext w
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext w
    simp [Finset.mul_sum, mul_assoc]

lemma Lmap_apply (c : Fin m → ZMod p) (w : ∀ i, G i) :
    Lmap β S c w = ∑ j ∈ Finset.univ.filter (fun j => β.supp j = S), c j * β.comp j w := rfl

lemma isFormOn_Lmap (c : Fin m → ZMod p) : IsFormOn p S (Lmap β S c) := by
  show IsFormOn p S (fun w => ∑ j ∈ Finset.univ.filter (fun j => β.supp j = S), c j * β.comp j w)
  refine isFormOn_sum _ _ fun j hj => ?_
  have : β.supp j = S := (Finset.mem_filter.1 hj).2
  rw [← this]
  exact isFormOn_const_mul (β.isFormOn j) _

lemma Lmap_single {j : Fin m} (hj : β.supp j = S) : Lmap β S (Pi.single j 1) = β.comp j := by
  funext w
  rw [Lmap_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · intro h
    exact (h (by simpa using hj)).elim

/-- The bias of a form on a nonempty coordinate set is a nonnegative real. -/
lemma norm_bias_eq_re {f : (∀ i, G i) → ZMod p} (hS : S.Nonempty) (hf : IsFormOn p S f) :
    ‖bias p f‖ = (bias p f).re := by
  rw [bias_sliceForm S 0 hf]
  have h := sbias_form_nonneg (ι := S) (G := fun i : S => G i.1) (J := Finset.univ) (p := p)
    (by have : Nonempty S := hS.to_subtype; exact Finset.univ_nonempty) (0 : ∀ i : S, G i.1)
    (isFormOn_sliceForm_self S 0 hf)
  rw [sbias_univ] at h
  exact norm_eq_re_of_im_eq_zero h.1 h.2

/-- **Basis choice** ([MultilinearExtensions] L558-L562): a basis `e` of `F_p^m` (the coefficient
vectors of the forms of `β`), indexed by a finite type `κ`, a subset `isA` of its indices such that the combinations `e k`,
`isA k`, are highly biased (`bias ≥ τ`: the `α_i`), and every vector with a nonzero coordinate at a non-`isA` index has bias
below `τ` (maximality of the independent family of highly biased combinations; the `ρ_i` are the other basis vectors). -/
theorem basis_choice (hS : S.Nonempty) (τ : ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (e : Module.Basis κ (ZMod p) (Fin m → ZMod p)) (isA : κ → Prop),
      (∀ k, isA k → τ ≤ (bias p (Lmap β S (e k))).re) ∧
      (∀ v, (∃ k, ¬ isA k ∧ e.repr v k ≠ 0) → ‖bias p (Lmap β S v)‖ < τ) := by
  classical
  let HB : Set (Fin m → ZMod p) := {c | τ ≤ ‖bias p (Lmap β S c)‖}
  obtain ⟨b, hbHB, -, hHBb, hbli⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty (ZMod p) (id : (Fin m → ZMod p) → Fin m → ZMod p)) (Set.empty_subset HB)
  have hfin : Finite (Fin m → ZMod p) := inferInstance
  let E : Set (Fin m → ZMod p) := hbli.extend (Set.subset_univ b)
  let e := Module.Basis.extend hbli
  have hE : ∀ k, e k = k.1 := fun k => congrFun (Module.Basis.coe_extend hbli) k
  have hbE : b ⊆ E := LinearIndepOn.subset_extend hbli (Set.subset_univ b)
  have : Finite E := inferInstance
  refine ⟨E, Fintype.ofFinite _, e, fun k => k.1 ∈ b, ?_, ?_⟩
  · intro k hk
    have h1 : τ ≤ ‖bias p (Lmap β S k.1)‖ := hbHB hk
    rw [hE, ← norm_bias_eq_re S hS (isFormOn_Lmap β S _)]
    exact h1
  · rintro v ⟨k, hk, hv⟩
    by_contra hlt
    have hv1 : v ∈ HB := not_lt.1 hlt
    have hv2 : v ∈ Submodule.span (ZMod p) b := hHBb hv1
    have himg : e '' {k : E | k.1 ∈ b} = b := by
      ext x
      constructor
      · rintro ⟨k', hk', rfl⟩
        rw [hE]; exact hk'
      · intro hx
        exact ⟨⟨x, hbE hx⟩, hx, hE _⟩
    rw [← himg, Module.Basis.mem_span_image] at hv2
    exact hk (hv2 (by simpa using hv))

lemma Lmap_eq_zero_of_mem {w : ∀ i, G i} (hw : w ∈ β.zeroSet) (v : Fin m → ZMod p) : Lmap β S v w = 0 := by
  rw [Lmap_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [hw j, mul_zero]

end LinAlg

section Claim

variable {m : ℕ} (β : MixedLinearMap p G m) (S : Finset ι) {κ : Type} [Fintype κ]
  (e : Module.Basis κ (ZMod p) (Fin m → ZMod p)) (isA : κ → Prop) (ord : κ → ℕ)
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

open Classical in
/-- The top form `k` at stage `i`: the form `e k` if it has not been removed yet (`isA k`, or its position is `≥ i`),
and the zero form otherwise. -/
def actTop (i : ℕ) (k : κ) : (∀ i, G i) → ZMod p :=
  fun w => if isA k ∨ i ≤ ord k then Lmap β S (e k) w else 0

lemma isFormOn_actTop (i : ℕ) (k : κ) : IsFormOn p S (actTop β S e isA ord i k) := by
  classical
  unfold actTop
  by_cases h : isA k ∨ i ≤ ord k
  · simp only [h, ↓reduceIte]; exact isFormOn_Lmap β S _
  · simp only [h, ↓reduceIte]; exact isFormOn_zero S

/-- The domain at stage `i`: `B`, the top forms not yet removed vanish, the lower forms vanish. -/
def DomI (B : Set (∀ i, G i)) (i : ℕ) : Set (∀ i, G i) :=
  {w | w ∈ B ∧ (∀ k, actTop β S e isA ord i k w = 0) ∧ ∀ j : {j : Fin m // β.supp j ≠ S}, β.comp j.1 w = 0}

/-- The coordinate sets allowed for the forms of the varieties `B^i`. -/
def PB (F : Set (Finset ι)) (S : Finset ι) : Finset ι → Prop := fun I => I ∈ F ∧ I ≠ S ∧ I.Nonempty

/-- The inductive claim of the proof of Proposition `mainThmIndStep` ([MultilinearExtensions] L569-L572) at stage `i`. -/
def ClaimAt (F : Set (Finset ι)) (φ : (∀ i, G i) → H) (i : ℕ) : Prop :=
  ∃ (Bi : Set (∀ i, G i)) (ψi : (∀ i, G i) → H), VarSet p (PB F S) (i * m) Bi ∧
    (∀ x x', (∀ j, j ∉ S → x j = x' j) → x ∈ Bi → x' ∈ Bi) ∧
    IsMultilinearOn (DomI β S e isA ord Bi i) ψi ∧
    ∀ w ∈ β.zeroSet, w ∈ DomI β S e isA ord Bi i → ψi w = φ w

lemma spanning {w : ∀ i, G i} (hw : ∀ k, Lmap β S (e k) w = 0) {j : Fin m} (hj : β.supp j = S) :
    β.comp j w = 0 := by
  have h1 : Lmap β S (Pi.single j 1) w = β.comp j w := by rw [Lmap_single β S hj]
  rw [← h1]
  have h2 : Lmap β S (Pi.single j 1) w = ∑ k, e.repr (Pi.single j 1) k * Lmap β S (e k) w := by
    conv_lhs => rw [← e.sum_repr (Pi.single j 1)]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    rfl
  rw [h2]
  exact Finset.sum_eq_zero fun k _ => by rw [hw k, mul_zero]

lemma claim_zero {F : Set (Finset ι)} {φ : (∀ i, G i) → H} (hφ : IsMultilinearOn β.zeroSet φ) :
    ClaimAt β S e isA ord F φ 0 := by
  have hsub : DomI β S e isA ord Set.univ 0 ⊆ β.zeroSet := by
    intro w hw j
    by_cases hj : β.supp j = S
    · refine spanning β S e (fun k => ?_) hj
      have := hw.2.1 k
      simpa [actTop] using this
    · exact hw.2.2 ⟨j, hj⟩
  refine ⟨Set.univ, φ, ?_, fun _ _ _ _ => trivial, hφ.mono hsub, fun _ _ _ => rfl⟩
  simpa using VarSet.univ p (PB F S) (0 * m)

/-- **Induction step of the claim** (inductive step of the claim, [MultilinearExtensions] L574-L580): the claim
at stage `i` gives the claim at stage `i + 1`. -/
theorem claim_step (hS : S.Nonempty) {F : Set (Finset ι)} (hF0 : ∀ I ∈ F, I.Nonempty)
    (hFd : ∀ I ∈ F, ∀ J, J ⊆ I → J.Nonempty → J ∈ F) (hSmax : ∀ I ∈ F, S ⊆ I → I = S)
    (hβ : ∀ j, β.supp j ∈ F) {φ : (∀ i, G i) → H}
    (hQ : ∀ v, (∃ k, ¬ isA k ∧ e.repr v k ≠ 0) →
      ‖bias p (Lmap β S v)‖ < Tq p (Fintype.card ι) (4 * m))
    (hcard : Fintype.card κ ≤ m) (hinj : Function.Injective ord) {i : ℕ} (hex : ∃ k, ord k = i)
    (IH : ClaimAt β S e isA ord F φ i) : ClaimAt β S e isA ord F φ (i + 1) := by
  classical
  obtain ⟨Bi, ψi, hVar, hindep, hmul, hagree⟩ := IH
  obtain ⟨k0, hk0i⟩ := hex
  have hne : ∀ k, k ≠ k0 → ((i ≤ ord k) ↔ (i + 1 ≤ ord k)) := by
    intro k hk
    have : ord k ≠ i := fun h => hk (hinj (h.trans hk0i.symm))
    omega
  by_cases hA : isA k0
  · -- the form removed at this stage is an `α`: nothing to do
    have hact : ∀ k, (isA k ∨ i ≤ ord k) ↔ (isA k ∨ i + 1 ≤ ord k) := by
      intro k
      by_cases hk : k = k0
      · have hAk : isA k := by rw [hk]; exact hA
        exact ⟨fun _ => Or.inl hAk, fun _ => Or.inl hAk⟩
      · rw [hne k hk]
    have heq : ∀ k, actTop β S e isA ord (i + 1) k = actTop β S e isA ord i k := by
      intro k
      funext w
      unfold actTop
      simp only [← hact k]
    have hdom : DomI β S e isA ord Bi (i + 1) = DomI β S e isA ord Bi i := by
      ext w
      simp only [DomI, heq, Set.mem_ofPred_eq]
    refine ⟨Bi, ψi, hVar.mono_count (by nlinarith), hindep, ?_, ?_⟩
    · rw [hdom]; exact hmul
    · rw [hdom]; exact hagree
  · -- a genuine step: remove the form `ρ = e k0`
    have hcardJ : Fintype.card {j : Fin m // β.supp j ≠ S} ≤ m := by
      simp
    have hρ0 : ∀ w ∈ β.zeroSet, Lmap β S (e k0) w = 0 := fun w hw => Lmap_eq_zero_of_mem β S hw _
    have hQ' : ∀ μ : κ → ZMod p, ‖bias p (fun w => Lmap β S (e k0) w +
        ∑ k, μ k * actTop β S e isA ord (i + 1) k w)‖ < Tq p (Fintype.card ι) (4 * m) := by
      intro μ
      let c : κ → ZMod p := fun k => if isA k ∨ i + 1 ≤ ord k then μ k else 0
      let v : Fin m → ZMod p := e k0 + ∑ k, c k • e k
      have hfun : (fun w => Lmap β S (e k0) w + ∑ k, μ k * actTop β S e isA ord (i + 1) k w) =
          Lmap β S v := by
        funext w
        simp only [v, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [c, actTop]
        split_ifs <;> simp
      rw [hfun]
      refine hQ v ⟨k0, hA, ?_⟩
      have hc0 : c k0 = 0 := by
        simp only [c]
        have : ¬ (isA k0 ∨ i + 1 ≤ ord k0) := by
          rintro (h | h)
          · exact hA h
          · omega
        simp only [this, ↓reduceIte]
      simp only [v, map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
      simp [hc0]
    have hψ' : IsMultilinearOn {w | w ∈ Bi ∧ Lmap β S (e k0) w = 0 ∧
        (∀ k, actTop β S e isA ord (i + 1) k w = 0) ∧
        ∀ j : {j : Fin m // β.supp j ≠ S}, β.comp j.1 w = 0} ψi := by
      refine hmul.mono ?_
      rintro w ⟨hwB, hw0, hwt, hwl⟩
      refine ⟨hwB, fun k => ?_, hwl⟩
      by_cases hk : k = k0
      · subst hk
        unfold actTop
        simp only [show isA k ∨ i ≤ ord k from Or.inr hk0i.ge, ↓reduceIte]
        exact hw0
      · have := hwt k
        unfold actTop at this ⊢
        simp only [hne k hk]
        exact this
    have hl1 : ∀ j : {j : Fin m // β.supp j ≠ S}, (β.supp j.1).Nonempty := fun j => hF0 _ (hβ j.1)
    have hl2 : ∀ j : {j : Fin m // β.supp j ≠ S}, ¬ S ⊆ β.supp j.1 :=
      fun j hsub => j.2 (hSmax _ (hβ j.1) hsub)
    obtain ⟨z, ψ', hmul', hagree'⟩ := extension_step S (actTop β S e isA ord (i + 1))
      (fun j : {j : Fin m // β.supp j ≠ S} => β.supp j.1) (fun j => β.comp j.1) (Lmap β S (e k0)) ψi hS
      (isFormOn_Lmap β S _) (isFormOn_actTop β S e isA ord (i + 1)) (fun j => β.isFormOn j.1) hl1 hl2 hQ'
      (le_refl _) (N := 4 * m) (by omega) hindep hψ'
    let Bnext : Set (∀ i, G i) := {x | x ∈ Bi ∧ ∀ j : {j : Fin m // β.supp j ≠ S}, ¬ β.supp j.1 ⊆ S →
      β.comp j.1 (S.piecewise z x) = 0}
    have hV2 : VarSet p (PB F S) m {x : ∀ i, G i | ∀ j : {j : {j : Fin m // β.supp j ≠ S} // ¬ β.supp j.1 ⊆ S},
        β.comp j.1.1 (S.piecewise z x) = 0} := by
      refine varSet_of_fam (κ := {j : {j : Fin m // β.supp j ≠ S} // ¬ β.supp j.1 ⊆ S})
        (fun j => β.supp j.1.1 \ S) (fun j x => β.comp j.1.1 (S.piecewise z x))
        (fun j => isFormOn_piecewise S z (β.isFormOn _)) (fun j => ?_) ?_
      · obtain ⟨a, ha, haS⟩ := Finset.not_subset.1 j.2
        have hne' : β.supp j.1.1 \ S ≠ S := by
          intro h
          obtain ⟨s0, hs0⟩ := hS
          have : s0 ∈ β.supp j.1.1 \ S := by rw [h]; exact hs0
          exact (Finset.mem_sdiff.1 this).2 hs0
        exact ⟨hFd _ (hβ j.1.1) _ Finset.sdiff_subset ⟨a, Finset.mem_sdiff.2 ⟨ha, haS⟩⟩, hne',
          ⟨a, Finset.mem_sdiff.2 ⟨ha, haS⟩⟩⟩
      · calc Fintype.card {j : {j : Fin m // β.supp j ≠ S} // ¬ β.supp j.1 ⊆ S}
            ≤ Fintype.card {j : Fin m // β.supp j ≠ S} := Fintype.card_subtype_le _
          _ ≤ m := hcardJ
    refine ⟨Bnext, ψ', ?_, ?_, hmul', ?_⟩
    · refine ((hVar.inter hV2).congr ?_).mono_count (by nlinarith)
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun j hj => h2 ⟨j, hj⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun j' => h2 j'.1 j'.2⟩
    · intro x x' hxx hx
      refine ⟨hindep x x' hxx hx.1, fun j hj => ?_⟩
      have : S.piecewise z x' = S.piecewise z x := by
        funext a
        by_cases ha : a ∈ S
        · simp [Finset.piecewise_eq_of_mem _ _ _ ha]
        · simp [Finset.piecewise_eq_of_notMem _ _ _ ha, hxx a ha]
      rw [this]
      exact hx.2 j hj
    · intro w hwB hwD
      have hρw : Lmap β S (e k0) w = 0 := hρ0 w hwB
      rw [hagree' w hwD.1 hwD.2.1 hwD.2.2 hρw]
      refine hagree w hwB ⟨hwD.1.1, fun k => ?_, hwD.2.2⟩
      by_cases hk : k = k0
      · subst hk
        unfold actTop
        simp only [show isA k ∨ i ≤ ord k from Or.inr hk0i.ge, ↓reduceIte]
        exact hρw
      · have := hwD.2.1 k
        unfold actTop at this ⊢
        simp only [hne k hk]
        exact this

/-- **Final form of the claim** ([MultilinearExtensions] L569-L572): the claim for `i = card κ`, i.e. after
removing all the quasirandom forms `ρ_j` (the non-`isA` basis vectors, in the order `ord`). -/
theorem claim_final (hS : S.Nonempty) {F : Set (Finset ι)} (hF0 : ∀ I ∈ F, I.Nonempty)
    (hFd : ∀ I ∈ F, ∀ J, J ⊆ I → J.Nonempty → J ∈ F) (hSmax : ∀ I ∈ F, S ⊆ I → I = S)
    (hβ : ∀ j, β.supp j ∈ F) {φ : (∀ i, G i) → H} (hφ : IsMultilinearOn β.zeroSet φ)
    (hQ : ∀ v, (∃ k, ¬ isA k ∧ e.repr v k ≠ 0) →
      ‖bias p (Lmap β S v)‖ < Tq p (Fintype.card ι) (4 * m))
    (hcard : Fintype.card κ ≤ m) (hinj : Function.Injective ord) (hord : ∀ i < Fintype.card κ, ∃ k, ord k = i)
    (hlt : ∀ k, ord k < Fintype.card κ) :
    ∃ (Bq : Set (∀ i, G i)) (ψq : (∀ i, G i) → H), VarSet p (PB F S) (Fintype.card κ * m) Bq ∧
      IsMultilinearOn {w | w ∈ Bq ∧ (∀ k, isA k → Lmap β S (e k) w = 0) ∧
        ∀ j : {j : Fin m // β.supp j ≠ S}, β.comp j.1 w = 0} ψq ∧
      ∀ w ∈ β.zeroSet, w ∈ Bq → (∀ k, isA k → Lmap β S (e k) w = 0) →
        (∀ j : {j : Fin m // β.supp j ≠ S}, β.comp j.1 w = 0) → ψq w = φ w := by
  have hall : ∀ i, i ≤ Fintype.card κ → ClaimAt β S e isA ord F φ i := by
    intro i
    induction i with
    | zero => exact fun _ => claim_zero β S e isA ord hφ
    | succ i ih =>
      exact fun hi => claim_step β S e isA ord hS hF0 hFd hSmax hβ hQ hcard hinj (hord i (by omega))
        (ih (by omega))
  obtain ⟨Bq, ψq, hV, -, hm, ha⟩ := hall (Fintype.card κ) le_rfl
  have hdom : DomI β S e isA ord Bq (Fintype.card κ) = {w | w ∈ Bq ∧ (∀ k, isA k → Lmap β S (e k) w = 0) ∧
      ∀ j : {j : Fin m // β.supp j ≠ S}, β.comp j.1 w = 0} := by
    ext w
    simp only [DomI, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    classical
    refine forall_congr' fun k => ?_
    unfold actTop
    have hk := hlt k
    by_cases hA : isA k
    · simp [hA]
    · have h2 : ¬ Fintype.card κ ≤ ord k := by omega
      simp [hA, h2]
  rw [hdom] at hm ha
  exact ⟨Bq, ψq, hV, hm, fun w hw h1 h2 h3 => ha w hw ⟨h1, h2, h3⟩⟩

end Claim

end RestrictedAPInverse.Extension
