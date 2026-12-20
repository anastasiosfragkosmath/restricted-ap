module

public import RestrictedKAP.PIT.GenCertClean
public import RestrictedKAP.PIT.GenHStageLin

/-!
# The certificate of [U, Proposition 5.1] at general arity, part 4: auxiliary lemmas

[U] = `halving_UH.tex`.  No `sorry`.

* `pr_sum_prod` : a sum of `z` products of a generator and a form on the complement has
  partition rank `≤ z` (the lost generators, [U, (11)]).
* `bqK_sum` : sums in `(B_q)`.
* `tau_mem` : **the `τ`-part lies in `W_A ⊗ Θ`** ([U, Proposition 5.1], relation (3)):
  `(∏_{k ∈ σ} g_k) τ` with `τ ∈ (𝔖)_{R_P}`.
* `eps_term` : **the substitution of an effective product** ([U, (5)]): it is a product of a form
  on a set `C ⊇ A` and a form on `C^c ≠ ∅`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.Cert
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.US
open RestrictedKAP.PIT.Thm14S16 (yBox unMap unMap_apply)

section Aux

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem pr_sum_prod {m : ℕ} (J : Fin m → Finset (Fin d)) (φ ψ : Fin m → (∀ i, G i) → ZMod p)
    (t : Finset (Fin m))
    (h : ∀ j ∈ t, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ IsFormOn p (J j) (φ j) ∧
      IsFormOn p (J j)ᶜ (ψ j)) :
    PartitionRankLE p (fun x => ∑ j ∈ t, φ j x * ψ j x) t.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0, le_rfl, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun x => by simp⟩
  | insert a t ha ih =>
    have h1 : PartitionRankLE p (fun x => φ a x * ψ a x) 1 :=
      ⟨1, le_rfl, fun _ => J a, fun _ => φ a, fun _ => ψ a,
        fun _ => h a (Finset.mem_insert_self _ _), fun x => by simp⟩
    have h2 := partitionRankLE_add' h1 (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem ha, add_comm]
    have e : (fun x => ∑ j ∈ insert a t, φ j x * ψ j x) =
        fun x => φ a x * ψ a x + ∑ j ∈ t, φ j x * ψ j x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [e]
    exact h2

variable {θ : Type} {Jc : θ → Finset (Fin d)} {gc : θ → (∀ i, G i) → ZMod p} {q : Finset θ}
  {K : Box p G}

theorem bqK_sum {α : Type} (t : Finset α) (f : α → (∀ i, G i) → ZMod p)
    (h : ∀ a ∈ t, BqK Jc gc q K (f a)) : BqK Jc gc q K (fun x => ∑ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact bqK_congr bqK_zero fun x _ => by simp
  | insert a t ha ih =>
    refine bqK_congr (bqK_add (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))) fun x _ => ?_
    beta_reduce
    rw [Finset.sum_insert ha]
    rfl

end Aux

section Tau

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}
  {S : UState T J₀ φ₀ L} {P : Finset (Finset (Fin d))} {A : Finset (Fin d)} {nN : ℕ}
  {JN : Fin nN → Finset (Fin d)} {φN : Fin nN → (∀ i, G i) → ZMod p}
  {θ : Type} [DecidableEq θ] {Jc : θ → Finset (Fin d)} {gc : θ → (∀ i, G i) → ZMod p}
  {act s q : Finset θ}

/-- **The `τ`-part lies in `W_A ⊗ Θ`.** -/
theorem tau_mem (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P) (hA : A ∈ P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    {σ : Finset θ} (hσ : σ ∈ selOf Jc s P) {ψ : θ → (∀ i, G i) → ZMod p}
    (hψ : ∀ k ∈ act, Jc k ⊆ rest P → IsFormOn p (rest P \ Jc k) (ψ k)) :
    (fun x => (∏ k ∈ σ, gc k x) *
        ∑ k ∈ act.filter (fun k => Jc k ⊆ rest P), gc k x * ψ k x) ∈
      formsOn p A * thetaSp S P A JN φN := by
  classical
  obtain ⟨hσs, hinj, himg⟩ := mem_selOf.1 hσ
  have hPd := hPt.2.2
  have hdisj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y := fun X hX Y hY hne => hPd hX hY hne
  obtain ⟨kA, hkA, hJA⟩ : ∃ k ∈ σ, Jc k = A := by
    have h1 : A ∈ σ.image Jc := himg ▸ hA
    exact Finset.mem_image.1 h1
  have hσP : ∀ k ∈ σ, Jc k ∈ P := fun k hk => himg ▸ Finset.mem_image_of_mem Jc hk
  have e : (fun x => (∏ k ∈ σ, gc k x) *
        ∑ k ∈ act.filter (fun k => Jc k ⊆ rest P), gc k x * ψ k x) =
      ∑ k ∈ act.filter (fun k => Jc k ⊆ rest P),
        gc kA * (fun x => (∏ k' ∈ σ.erase kA, gc k' x) * (gc k x * ψ k x)) := by
    funext x
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.mul_apply]
    rw [← Finset.mul_prod_erase σ (fun k => gc k x) hkA]
    ring
  rw [e]
  refine Submodule.sum_mem _ fun k hk => Submodule.mul_mem_mul ?_ ?_
  · show IsFormOn p A (gc kA)
    rw [← hJA]
    exact hsys.hform kA ((hsys.hact kA).2 (Or.inl (hσs hkA)))
  obtain ⟨hka, hkr⟩ := Finset.mem_filter.1 hk
  have hψk := hψ k hka hkr
  set 𝒬 := σ.erase kA with h𝒬
  have h𝒬σ : ∀ k' ∈ 𝒬, k' ∈ σ := fun k' hk' => Finset.mem_of_mem_erase hk'
  have h𝒬inj : ∀ k₁ ∈ 𝒬, ∀ k₂ ∈ 𝒬, Jc k₁ = Jc k₂ → k₁ = k₂ := fun k₁ h₁ k₂ h₂ e =>
    hinj (Finset.mem_coe.2 (h𝒬σ k₁ h₁)) (Finset.mem_coe.2 (h𝒬σ k₂ h₂)) e
  have h𝒬img : 𝒬.image Jc = P.erase A := by
    ext X
    rw [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨k', hk', rfl⟩
      refine ⟨fun e => ?_, hσP k' (h𝒬σ k' hk')⟩
      exact Finset.ne_of_mem_erase hk'
        (hinj (Finset.mem_coe.2 (h𝒬σ k' hk')) (Finset.mem_coe.2 hkA) (e.trans hJA.symm))
    · rintro ⟨hXA, hX⟩
      have h1 : X ∈ σ.image Jc := himg ▸ hX
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 h1
      exact ⟨k', Finset.mem_erase.2 ⟨fun e => hXA (e ▸ hJA), hk'⟩, rfl⟩
  have hpf : IsFormOn p ((P.erase A).biUnion id) (fun x => ∏ k' ∈ 𝒬, gc k' x) := by
    have h1 := GenFree.fo_prod (K := 𝒬) (J := Jc) (g := gc)
      (fun k' hk' => hsys.hform k' ((hsys.hact k').2 (Or.inl (hσs (h𝒬σ k' hk')))))
      (fun k₁ h₁ k₂ h₂ hne => hdisj _ (hσP k₁ (h𝒬σ k₁ (Finset.mem_coe.1 h₁))) _
        (hσP k₂ (h𝒬σ k₂ (Finset.mem_coe.1 h₂)))
        fun e => hne (h𝒬inj k₁ (Finset.mem_coe.1 h₁) k₂ (Finset.mem_coe.1 h₂) e))
    have e2 : 𝒬.biUnion Jc = (P.erase A).biUnion id := by
      rw [← h𝒬img, Finset.image_biUnion]
      rfl
    rw [e2] at h1
    exact h1
  have hkdis : ∀ X ∈ P, Disjoint (Jc k) X := by
    intro X hX
    rw [Finset.disjoint_left]
    intro i hi hiX
    exact (Finset.mem_sdiff.1 (hkr hi)).2 (Finset.mem_biUnion.2 ⟨X, hX, hiX⟩)
  have hBk : Disjoint ((P.erase A).biUnion id) (Jc k) := by
    rw [Finset.disjoint_left]
    intro i hi hik
    obtain ⟨X, hX, hiX⟩ := Finset.mem_biUnion.1 hi
    exact Finset.disjoint_left.1 (hkdis X (Finset.mem_of_mem_erase hX)) hik hiX
  rcases (hsys.hact k).1 hka with hks | hkq
  · -- impossible: a surviving generator has its support in `P`
    exfalso
    have h1 := (hsys.hs k hks).1
    obtain ⟨i, hi⟩ : (Jc k).Nonempty :=
      Finset.card_pos.1 (by have := (hPt.2.1 _ h1).1; omega)
    exact Finset.disjoint_left.1 (hkdis _ h1) hi hi
  rcases hsys.hq k hkq with ⟨j, hj, hφ⟩ | ⟨hnP, j, hj, hφ⟩
  · -- an old generator: the fixed ideal on `A^c`
    refine Submodule.mem_sup_left ?_
    have hsub : S.J j ⊆ Aᶜ := by
      rw [hj]
      intro i hi
      exact Finset.mem_compl.2 fun hiA => Finset.disjoint_left.1 (hkdis A hA) hi hiA
    have hform : IsFormOn p (Aᶜ \ S.J j) (fun x => (∏ k' ∈ 𝒬, gc k' x) * ψ k x) := by
      refine Gen14.fo_mul ?_ ?_ hpf hψk
      · exact Finset.disjoint_of_subset_right Finset.sdiff_subset (erase_disjoint_rest A P)
      · rw [hj, ← erase_union_rest hA hPd, Finset.union_sdiff_distrib,
          Finset.sdiff_eq_self_of_disjoint hBk]
    refine Submodule.subset_span ⟨(S.J j, S.φ j), ⟨j, rfl⟩, hsub, _, hform, ?_⟩
    funext x
    show (∏ k' ∈ 𝒬, gc k' x) * (gc k x * ψ k x) = S.φ j x * ((∏ k' ∈ 𝒬, gc k' x) * ψ k x)
    rw [hφ]
    ring
  · -- a new form on a block of `R_P`: the type `P ∪ {J_k}`
    have hkb : IsBlock d (Jc k) := hj ▸ (hsys.hN j).1
    have hkA : Jc k ≠ A := fun e => hnP (e ▸ hA)
    set P'' : Finset (Finset (Fin d)) := insert (Jc k) P with hP''
    have hP''t : IsType d P'' := by
      refine ⟨⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
      · intro Y hY
        rcases Finset.mem_insert.1 hY with rfl | hY
        · exact hkb
        · exact hPt.2.1 Y hY
      · intro Y hY Y' hY' hYY'
        show Disjoint Y Y'
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hY) with rfl | hY <;>
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hY') with rfl | hY'
        · exact absurd rfl hYY'
        · exact hkdis _ hY'
        · exact (hkdis _ hY).symm
        · exact hdisj _ hY _ hY' hYY'
    have hshr : Shrinks P P'' :=
      ⟨id, Set.injOn_id _, fun X hX => ⟨Finset.mem_insert_of_mem hX, subset_rfl⟩⟩
    have hP''ne : P'' ≠ P := fun e => hnP (e ▸ Finset.mem_insert_self _ _)
    have hmem : P'' ∈ (S.live.erase P).filter (fun P'' => A ∈ P'') :=
      Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hP''ne, hup P'' hP''t hshr⟩,
        Finset.mem_insert_of_mem hA⟩
    set u : Finset (Fin d) → (∀ i, G i) → ZMod p :=
      fun Y => if Y = Jc k then gc k else ∑ k' ∈ 𝒬.filter (fun k' => Jc k' = Y), gc k'
      with hu_def
    have hu : ∀ Y ∈ P''.erase A, u Y ∈ UNsp JN φN Y := by
      intro Y _
      by_cases hY : Y = Jc k
      · rw [hu_def]
        simp only [hY, if_true]
        exact Submodule.subset_span ⟨j, hj, hφ⟩
      · rw [hu_def]
        simp only [hY, if_false]
        refine Submodule.sum_mem _ fun k' hk' => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk'
        obtain ⟨j', hj', hφ'⟩ := (hsys.hs k' (hσs (h𝒬σ k' h1))).2
        exact Submodule.subset_span ⟨j', hj'.trans h2, hφ'⟩
    have hu_eq : ∀ k' ∈ 𝒬, u (Jc k') = gc k' := by
      intro k' hk'
      have hne : Jc k' ≠ Jc k := fun e => hnP (e ▸ hσP k' (h𝒬σ k' hk'))
      have e1 : 𝒬.filter (fun k'' => Jc k'' = Jc k') = {k'} := by
        ext k''
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact Iff.intro (fun h => h𝒬inj k'' h.1 k' hk' h.2) (fun h => by subst h; exact ⟨hk', rfl⟩)
      rw [hu_def]
      simp only [hne, if_false]
      rw [e1, Finset.sum_singleton]
    have hc' : IsFormOn p (rest P'') (ψ k) := by
      have e1 : rest P'' = rest P \ Jc k := by
        ext i
        simp only [rest, hP'', Finset.biUnion_insert, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_union, id]
        tauto
      rw [e1]
      exact hψk
    have hknot : Jc k ∉ P.erase A := fun h => hnP (Finset.mem_of_mem_erase h)
    have heq : (fun x => (∏ k' ∈ 𝒬, gc k' x) * (gc k x * ψ k x)) =
        fun x => (∏ Y ∈ P''.erase A, u Y x) * ψ k x := by
      funext x
      have h1 : ∏ Y ∈ P.erase A, u Y x = ∏ k' ∈ 𝒬, gc k' x := by
        rw [← h𝒬img, Finset.prod_image h𝒬inj]
        exact Finset.prod_congr rfl fun k' hk' => by rw [hu_eq k' hk']
      have h2 : u (Jc k) = gc k := by
        rw [hu_def]
        simp only [if_true]
      rw [hP'', Finset.erase_insert_of_ne hkA, Finset.prod_insert hknot, h1, h2]
      ring
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem P''
      (Submodule.mem_iSup_of_mem hmem (Submodule.subset_span ⟨u, ψ k, hu, hc', rfl⟩)))

end Tau

section Eps

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {θ : Type} [DecidableEq θ] {Jc : θ → Finset (Fin d)} {gc : θ → (∀ i, G i) → ZMod p}
  {s : Finset θ}

/-- A sum over the selections with pattern `Q` of the product of the selected generators and a
form on `D` is a form on `⋃ Q ∪ D`. -/
theorem selSum_form (hform : ∀ k ∈ s, IsFormOn p (Jc k) (gc k)) {Q : Finset (Finset (Fin d))}
    (hQ : (Q : Set (Finset (Fin d))).PairwiseDisjoint id) {D C : Finset (Fin d)}
    (hD : Disjoint (Q.biUnion id) D) (hC : Q.biUnion id ∪ D = C)
    (β : Finset θ → (∀ i, G i) → ZMod p) (hβ : ∀ σ, IsFormOn p D (β σ)) :
    IsFormOn p C (fun x => ∑ σ ∈ selOf Jc s Q, (∏ k ∈ σ, gc k x) * β σ x) := by
  classical
  refine Gen14.fo_sum _ _ fun σ hσ => ?_
  obtain ⟨hσs, hinj, himg⟩ := mem_selOf.1 hσ
  have hσQ : ∀ k ∈ σ, Jc k ∈ Q := fun k hk => himg ▸ Finset.mem_image_of_mem Jc hk
  have h1 := GenFree.fo_prod (K := σ) (J := Jc) (g := gc) (fun k hk => hform k (hσs hk))
    (fun k₁ h₁ k₂ h₂ hne => hQ (Finset.mem_coe.2 (hσQ k₁ (Finset.mem_coe.1 h₁)))
      (Finset.mem_coe.2 (hσQ k₂ (Finset.mem_coe.1 h₂))) fun e => hne (hinj h₁ h₂ e))
  have e2 : σ.biUnion Jc = Q.biUnion id := by
    rw [← himg, Finset.image_biUnion]
    rfl
  rw [e2] at h1
  exact Gen14.fo_mul hD hC h1 (hβ σ)

/-- **The substitution of an effective product** ([U, (5)]). -/
theorem eps_term (hform : ∀ k ∈ s, IsFormOn p (Jc k) (gc k)) {P : Finset (Finset (Fin d))}
    (hPt : IsType d P) {A : Finset (Fin d)} (hA : A ∈ P) {Q₁ : Finset (Finset (Fin d))}
    {D₁ : Finset (Fin d)} (hQ₁ : Q₁ ⊆ P) (hD₁ : D₁ ⊆ rest P)
    (hne1 : Q₁.Nonempty ∨ D₁.Nonempty) (hne2 : (P \ Q₁).Nonempty ∨ (rest P \ D₁).Nonempty)
    (β γ : Finset θ → (∀ i, G i) → ZMod p) (hβ : ∀ σ, IsFormOn p D₁ (β σ))
    (hγ : ∀ σ, IsFormOn p (rest P \ D₁) (γ σ)) :
    ∃ (C : Finset (Fin d)) (f f' : (∀ i, G i) → ZMod p), A ⊆ C ∧ Cᶜ.Nonempty ∧
      IsFormOn p C f ∧ IsFormOn p Cᶜ f' ∧
      ∀ x, ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) *
        (β (σ.filter fun k => Jc k ∈ Q₁) x * γ (σ.filter fun k => Jc k ∉ Q₁) x) = f x * f' x := by
  classical
  have hPd := hPt.2.2
  have hdisj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y := fun X hX Y hY hne => hPd hX hY hne
  have hne : ∀ X ∈ P, X.Nonempty := fun X hX =>
    Finset.card_pos.1 (by have := (hPt.2.1 X hX).1; omega)
  set C1 : Finset (Fin d) := Q₁.biUnion id ∪ D₁ with hC1
  set C2 : Finset (Fin d) := (P \ Q₁).biUnion id ∪ (rest P \ D₁) with hC2
  have hrest : ∀ i, i ∈ rest P ↔ ¬ ∃ X ∈ P, i ∈ X := by
    intro i
    simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, id]
  have hcompl : C1ᶜ = C2 := by
    ext i
    rw [Finset.mem_compl, hC1, hC2, Finset.mem_union, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · intro h
      by_cases hi : ∃ X ∈ P, i ∈ X
      · obtain ⟨X, hX, hiX⟩ := hi
        exact Or.inl ⟨X, Finset.mem_sdiff.2 ⟨hX, fun hXQ => h (Or.inl ⟨X, hXQ, hiX⟩)⟩, hiX⟩
      · exact Or.inr ⟨(hrest i).2 hi, fun hiD => h (Or.inr hiD)⟩
    · rintro (⟨X, hX, hiX⟩ | ⟨hir, hiD⟩)
      · obtain ⟨hXP, hXQ⟩ := Finset.mem_sdiff.1 hX
        rintro (⟨Y, hY, hiY⟩ | hiD)
        · have hYX : Y ≠ X := fun e => hXQ (e ▸ hY)
          exact Finset.disjoint_left.1 (hdisj Y (hQ₁ hY) X hXP hYX) hiY hiX
        · exact (hrest i).1 (hD₁ hiD) ⟨X, hXP, hiX⟩
      · rintro (⟨Y, hY, hiY⟩ | hiD')
        · exact (hrest i).1 hir ⟨Y, hQ₁ hY, hiY⟩
        · exact hiD hiD'
  have hd1 : Disjoint (Q₁.biUnion id) D₁ := by
    rw [Finset.disjoint_left]
    intro i hi hiD
    obtain ⟨X, hX, hiX⟩ := Finset.mem_biUnion.1 hi
    exact (hrest i).1 (hD₁ hiD) ⟨X, hQ₁ hX, hiX⟩
  have hd2 : Disjoint ((P \ Q₁).biUnion id) (rest P \ D₁) := by
    rw [Finset.disjoint_left]
    intro i hi hiD
    obtain ⟨X, hX, hiX⟩ := Finset.mem_biUnion.1 hi
    exact (hrest i).1 (Finset.mem_sdiff.1 hiD).1 ⟨X, (Finset.mem_sdiff.1 hX).1, hiX⟩
  set F1 : (∀ i, G i) → ZMod p :=
    fun x => ∑ σ ∈ selOf Jc s Q₁, (∏ k ∈ σ, gc k x) * β σ x with hF1
  set F2 : (∀ i, G i) → ZMod p :=
    fun x => ∑ σ ∈ selOf Jc s (P \ Q₁), (∏ k ∈ σ, gc k x) * γ σ x with hF2
  have hF1f : IsFormOn p C1 F1 :=
    selSum_form hform (hPd.subset (Finset.coe_subset.2 hQ₁)) hd1 rfl β hβ
  have hF2f : IsFormOn p C2 F2 :=
    selSum_form hform (hPd.subset (Finset.coe_subset.2 Finset.sdiff_subset)) hd2 rfl γ hγ
  have hprod : ∀ x, ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) *
      (β (σ.filter fun k => Jc k ∈ Q₁) x * γ (σ.filter fun k => Jc k ∉ Q₁) x) = F1 x * F2 x := by
    intro x
    have hun : Q₁ ∪ (P \ Q₁) = P := Finset.union_sdiff_of_subset hQ₁
    have h1 := sum_selOf_union Jc s (Q₁ := Q₁) (Q₂ := P \ Q₁) Finset.disjoint_sdiff
      (fun σ => (∏ k ∈ σ, gc k x) * β σ x) (fun σ => (∏ k ∈ σ, gc k x) * γ σ x)
    rw [hun] at h1
    rw [hF1, hF2]
    beta_reduce
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not σ (fun k => Jc k ∈ Q₁) (fun k => gc k x)]
    ring
  have hC1ne : C1.Nonempty := by
    rcases hne1 with ⟨X, hX⟩ | ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := hne X (hQ₁ hX)
      exact ⟨i, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨X, hX, hi⟩)⟩
    · exact ⟨i, Finset.mem_union_right _ hi⟩
  have hC2ne : C2.Nonempty := by
    rcases hne2 with ⟨X, hX⟩ | ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := hne X (Finset.mem_sdiff.1 hX).1
      exact ⟨i, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨X, hX, hi⟩)⟩
    · exact ⟨i, Finset.mem_union_right _ hi⟩
  by_cases hAQ : A ∈ Q₁
  · refine ⟨C1, F1, F2, fun i hi => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨A, hAQ, hi⟩),
      hcompl ▸ hC2ne, hF1f, hcompl ▸ hF2f, hprod⟩
  · have hcompl' : C2ᶜ = C1 := by rw [← hcompl, compl_compl]
    refine ⟨C2, F2, F1, fun i hi => Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨A, Finset.mem_sdiff.2 ⟨hA, hAQ⟩, hi⟩), hcompl' ▸ hC1ne, hF2f, hcompl' ▸ hF1f,
      fun x => by rw [hprod x, mul_comm]⟩

end Eps

end RestrictedKAP.PIT.Gen.Cert
