module

public import RestrictedKAP.PIT.GenFreeAlg

/-!
# Freeness half of Theorem 1.4 at general arity: from regular orders to free coordinates

Reference: [Exp] = `pit26_expanded.tex`, Definition 2.8 (free coordinates) and Proposition 6.9
(the syzygy criterion, direction "syzygies ⟹ free coordinates").

* `idealOn_iff_idl` : the ideal of `Coordinates.lean` is the ideal `Idl` of `GenThm14Elem.lean`.
* `exists_reps` : representatives of a basis of `W_I / (B)_I` exist, for every `I`.
* `free_of_reg` : **if every nonempty sublist `T` of a list has a member which is a nonzerodivisor
  modulo the rest of `T` (`Reg`), the list has free coordinates through every square-free
  degree** (`FormList.HasFreeCoordinatesThrough Set.univ`).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenFree
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14

section Reps

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

theorem idealOn_iff_idl (L : FormList p G) (I : Finset ι) (α : (∀ i, G i) → ZMod p) :
    α ∈ idealOn p I L (fun _ => True) ↔ α ∈ Idl L.supp L.form Finset.univ I (tb p G) := by
  classical
  constructor
  · rintro ⟨ψ, hψ, hx⟩
    refine ⟨ψ, fun k _ hk => hψ k trivial hk, fun x _ => ?_⟩
    rw [hx x]
    exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
  · rintro ⟨ψ, hψ, hx⟩
    refine ⟨ψ, fun k _ hk => hψ k (Finset.mem_univ k) hk, fun x => ?_⟩
    rw [hx x (onS_top I x)]
    exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl

theorem idl_isForm {κ : Type} {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}
    {A : Finset ι} (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) {α : (∀ i, G i) → ZMod p}
    (h : α ∈ Idl J g S A (tb p G)) : IsFormOn p A α := by
  obtain ⟨β, hβ, -, he⟩ := idl_form hg h
  exact fo_ext hβ fun x => he x (onS_top A x)

theorem idl_smul {κ : Type} {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}
    {A : Finset ι} {Y : Bx p G} (c : ZMod p) {α : (∀ i, G i) → ZMod p}
    (h : α ∈ Idl J g S A Y) : (fun x => c * α x) ∈ Idl J g S A Y := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine ⟨fun k x => c * ψ k x, fun k hk hkA => fo_smul c (hψ k hk hkA), fun x hx => ?_⟩
  beta_reduce
  rw [hα x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Representatives of a basis of `W_I / (B)_I`. -/
theorem exists_reps_at [Fintype ι] [∀ i, Fintype (G i)] (L : FormList p G) (I : Finset ι) :
    ∃ (n : ℕ) (E : Fin n → (∀ i, G i) → ZMod p), IsQuotientReps p L I E := by
  classical
  let WI : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    { carrier := {f | IsFormOn p I f}
      add_mem' := fun {f f'} hf hf' => fo_add hf hf'
      zero_mem' := fo_zero I
      smul_mem' := fun c f hf => fo_smul c hf }
  let NI : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    { carrier := {f | f ∈ Idl L.supp L.form Finset.univ I (tb p G)}
      add_mem' := fun {f f'} hf hf' => idl_add hf hf'
      zero_mem' := idl_zero
      smul_mem' := fun c f hf => idl_smul c hf }
  have hNW : ∀ f, f ∈ NI → f ∈ WI := fun f hf => idl_isForm (fun k _ => L.isForm k) hf
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl NI
  let C : Submodule (ZMod p) ((∀ i, G i) → ZMod p) := q ⊓ WI
  let b := Module.finBasis (ZMod p) C
  have hlin : ∀ c : Fin (finrank (ZMod p) C) → ZMod p,
      ((∑ e, c e • b e : C) : (∀ i, G i) → ZMod p) = fun x => ∑ e, c e * (b e : (∀ i, G i) → ZMod p) x := by
    intro c
    funext x
    simp [Submodule.coe_sum, Finset.sum_apply]
  refine ⟨finrank (ZMod p) C, fun e => (b e : (∀ i, G i) → ZMod p), fun e => (Submodule.mem_inf.1 (b e).2).2,
    fun α hα => ?_⟩
  have hmem : α ∈ NI ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨ν, hν, γ, hγ, hsum⟩ := Submodule.mem_sup.1 hmem
  have hγW : γ ∈ WI := by
    have : γ = α - ν := by rw [← hsum]; abel
    rw [this]
    exact WI.sub_mem hα (hNW ν hν)
  let γC : C := ⟨γ, Submodule.mem_inf.2 ⟨hγ, hγW⟩⟩
  set c0 : Fin (finrank (ZMod p) C) → ZMod p := fun e => b.repr γC e with hc0
  have h0 : (fun x => α x - ∑ e, c0 e * (b e : (∀ i, G i) → ZMod p) x) ∈ NI := by
    have h1 := hlin c0
    have h2 : (∑ e, c0 e • b e : C) = γC := b.sum_repr γC
    rw [h2] at h1
    have h3 : (fun x => α x - ∑ e, c0 e * (b e : (∀ i, G i) → ZMod p) x) = ν := by
      funext x
      have e1 := congrFun h1 x
      have e2 := congrFun hsum x
      beta_reduce at e1
      rw [← e1, ← e2]
      show ν x + γ x - γ x = ν x
      ring
    rw [h3]
    exact hν
  refine ⟨c0, (idealOn_iff_idl L I _).2 h0, fun c' hc' => ?_⟩
  have hc'' : (fun x => α x - ∑ e, c' e * (b e : (∀ i, G i) → ZMod p) x) ∈ NI := (idealOn_iff_idl L I _).1 hc'
  set δ : C := ∑ e, (c' e - c0 e) • b e with hδ
  have hδV : (δ : (∀ i, G i) → ZMod p) = (fun x => α x - ∑ e, c0 e * (b e : (∀ i, G i) → ZMod p) x) -
      (fun x => α x - ∑ e, c' e * (b e : (∀ i, G i) → ZMod p) x) := by
    rw [hδ, hlin]
    funext x
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hδN : (δ : (∀ i, G i) → ZMod p) ∈ NI := by
    rw [hδV]
    exact NI.sub_mem h0 hc''
  have hδq : (δ : (∀ i, G i) → ZMod p) ∈ q := (Submodule.mem_inf.1 δ.2).1
  have hδ0 : (δ : (∀ i, G i) → ZMod p) = 0 := by
    have : (δ : (∀ i, G i) → ZMod p) ∈ NI ⊓ q := Submodule.mem_inf.2 ⟨hδN, hδq⟩
    rw [hq.inf_eq_bot] at this
    exact (Submodule.mem_bot _).1 this
  have hδ0' : δ = 0 := Subtype.ext hδ0
  have hli := Fintype.linearIndependent_iff.1 b.linearIndependent (fun e => c' e - c0 e) hδ0'
  funext e
  exact sub_eq_zero.1 (hli e)

theorem exists_reps [Fintype ι] [∀ i, Fintype (G i)] (L : FormList p G) :
    ∃ (n : Finset ι → ℕ) (E : ∀ I, Fin (n I) → (∀ i, G i) → ZMod p),
      ∀ I, IsQuotientReps p L I (E I) := by
  choose n E hE using exists_reps_at L
  exact ⟨n, E, hE⟩

/-- The members of a family of representatives are linearly independent. -/
theorem reps_indep {L : FormList p G} {A : Finset ι} {n : ℕ} {E : Fin n → (∀ i, G i) → ZMod p}
    (hE : IsQuotientReps p L A E) {c : Fin n → ZMod p}
    (hc : (fun x => ∑ e, c e * E e x) ∈ idealOn p A L (fun _ => True)) : c = 0 := by
  obtain ⟨c1, -, huniq⟩ := hE.2 (fun _ => 0) (fo_zero A)
  have h1 : (fun e => - c e) = c1 := by
    refine huniq _ ?_
    have : (fun x => (0 : ZMod p) - ∑ e, (- c e) * E e x) = fun x => ∑ e, c e * E e x := by
      funext x
      simp [Finset.sum_neg_distrib]
    beta_reduce
    rw [this]
    exact hc
  have h2 : (fun _ => 0 : Fin n → ZMod p) = c1 := by
    refine huniq _ ?_
    have : (fun x => (0 : ZMod p) - ∑ e, (0 : ZMod p) * E e x) = fun _ => 0 := by
      funext x
      simp
    beta_reduce
    rw [this]
    exact (idealOn_iff_idl L A _).2 idl_zero
  funext e
  have := congrFun (h1.trans h2.symm) e
  simpa using this

theorem E_cast {n : Finset ι → ℕ} (E : ∀ I, Fin (n I) → (∀ i, G i) → ZMod p) {A B : Finset ι}
    (h : A = B) (e : Fin (n A)) : E B (Fin.cast (congrArg n h) e) = E A e := by
  subst h
  rfl

/-- **Spanning**: every form on `I` is a combination of square-free monomials (for every choice
of representatives). -/
theorem span_monomials (L : FormList p G) {n : Finset ι → ℕ}
    {E : ∀ I, Fin (n I) → (∀ i, G i) → ZMod p} (hE : ∀ I, IsQuotientReps p L I (E I)) :
    ∀ (N : ℕ) (I : Finset ι), I.card = N → ∀ α : (∀ i, G i) → ZMod p, IsFormOn p I α →
      α ∈ Submodule.span (ZMod p) (Set.range (monomial L n E I)) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro I hI α hα
    obtain ⟨c, hc, -⟩ := (hE I).2 α hα
    obtain ⟨ψ, hψ, hx⟩ := (idealOn_iff_idl L I _).1 hc
    have hα' : α = (∑ e, c e • E I e) +
        ∑ k ∈ Finset.univ.filter (fun k => L.supp k ⊆ I), L.form k * ψ k := by
      funext x
      have := hx x (onS_top I x)
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      rw [← this]
      ring
    rw [hα']
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun k hk => ?_)
    · have h0 : I \ (∅ : Finset (Fin L.m)).biUnion L.supp = I := by simp
      refine Submodule.subset_span ⟨⟨⟨∅, sel_empty I⟩, Fin.cast (congrArg n h0.symm) e⟩, ?_⟩
      funext x
      show (∏ k ∈ (∅ : Finset (Fin L.m)), L.form k x) *
        E (I \ (∅ : Finset (Fin L.m)).biUnion L.supp) (Fin.cast (congrArg n h0.symm) e) x = E I e x
      rw [E_cast E h0.symm e, Finset.prod_empty, one_mul]
    · have hkI : L.supp k ⊆ I := (Finset.mem_filter.1 hk).2
      have hlt : (I \ L.supp k).card < I.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hkI (L.supp_nonempty k))
      have hψk := ih _ (hI ▸ hlt) (I \ L.supp k) rfl (ψ k) (hψ k (Finset.mem_univ k) hkI)
      have hle : Submodule.span (ZMod p) (Set.range (monomial L n E (I \ L.supp k))) ≤
          (Submodule.span (ZMod p) (Set.range (monomial L n E I))).comap
            (LinearMap.mulLeft (ZMod p) (L.form k)) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨⟨K, hK⟩, e⟩, rfl⟩
        have hkK : k ∉ K := by
          intro hk'
          obtain ⟨i, hi⟩ := L.supp_nonempty k
          exact (Finset.mem_sdiff.1 (hK.2 (Finset.mem_biUnion.2 ⟨k, hk', hi⟩))).2 hi
        have hbi : (I \ L.supp k) \ K.biUnion L.supp = I \ (insert k K).biUnion L.supp := by
          ext i
          simp only [Finset.mem_sdiff, Finset.biUnion_insert, Finset.mem_union]
          tauto
        show LinearMap.mulLeft (ZMod p) (L.form k)
          (monomial L n E (I \ L.supp k) ⟨⟨K, hK⟩, e⟩) ∈ Submodule.span _ _
        refine Submodule.subset_span
          ⟨⟨⟨insert k K, (sel_insert hkK).2 ⟨hkI, hK⟩⟩, Fin.cast (congrArg n hbi) e⟩, ?_⟩
        funext x
        show (∏ k' ∈ insert k K, L.form k' x) *
            E (I \ (insert k K).biUnion L.supp) (Fin.cast (congrArg n hbi) e) x =
          L.form k x * ((∏ k' ∈ K, L.form k' x) * E ((I \ L.supp k) \ K.biUnion L.supp) e x)
        rw [E_cast E hbi e, Finset.prod_insert hkK]
        ring
      have := hle hψk
      simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply] using this

/-- **The syzygy criterion, direction used** ([Exp, Proposition 6.9]): if every nonempty sublist
`T` has a member which is a nonzerodivisor modulo the rest of `T`, in every square-free degree,
then the list has free coordinates through every square-free degree. -/
theorem free_of_reg [Fintype ι] [∀ i, Fintype (G i)] (L : FormList p G)
    (hreg : ∀ T : Finset (Fin L.m), T.Nonempty → ∃ k ∈ T, Reg L.supp L.form T k) :
    L.HasFreeCoordinatesThrough Set.univ := by
  classical
  obtain ⟨n, E, hE⟩ := exists_reps L
  refine ⟨n, E, hE, fun I _ α hα => ?_⟩
  set Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop := fun A f =>
    ∃ c : Fin (n A) → ZMod p, ∀ x, f x = ∑ e, c e * E A e x with hRp
  have hR2 : ∀ A f, Rp A f → IsFormOn p A f := by
    rintro A f ⟨c, hc⟩
    exact fo_ext (fo_sum _ _ fun e _ => fo_smul (c e) ((hE A).1 e)) hc
  have hR1 : ∀ A f, Rp A f → f ∈ Idl L.supp L.form Finset.univ A (tb p G) → ∀ x, f x = 0 := by
    rintro A f ⟨c, hc⟩ hf x
    have hf' : (fun x => ∑ e, c e * E A e x) ∈ idealOn p A L (fun _ => True) := by
      rw [idealOn_iff_idl]
      exact idl_congr hf fun x _ => (hc x).symm
    rw [hc x, reps_indep (hE A) hf']
    simp
  have hind := indep_all L.isForm hR1 hR2 hreg
  have hzero : ∀ c : MonIdx L n I → ZMod p,
      (∀ x, ∑ κ, c κ * monomial L n E I κ x = 0) → c = 0 := by
    intro c hc
    set ε : Finset (Fin L.m) → (∀ i, G i) → ZMod p := fun K =>
      if h : L.IsSquareFreeSel I K then fun x => ∑ e, c ⟨⟨K, h⟩, e⟩ * E _ e x
      else fun _ => 0 with hε
    have hεK : ∀ K (h : L.IsSquareFreeSel I K) x,
        ε K x = ∑ e, c ⟨⟨K, h⟩, e⟩ * E _ e x := by
      intro K h x
      simp only [hε, dif_pos h]
    have hsum : ∀ x, ∑ K ∈ (Finset.univ : Finset (Fin L.m)).powerset,
        tm L.supp L.form I ε K x = ∑ κ, c κ * monomial L n E I κ x := by
      intro x
      rw [Finset.powerset_univ, Fintype.sum_sigma]
      have h1 : ∀ K : Finset (Fin L.m), tm L.supp L.form I ε K x =
          if L.IsSquareFreeSel I K then (∏ k ∈ K, L.form k x) * ε K x else 0 := fun K => rfl
      simp only [h1]
      rw [← Finset.sum_filter,
        Finset.sum_subtype (Finset.univ.filter (L.IsSquareFreeSel I))
          (p := L.IsSquareFreeSel I) (by simp)]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [hεK K.1 K.2 x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      show _ = c ⟨K, e⟩ * ((∏ k ∈ K.1, L.form k x) * E _ e x)
      ring
    have h0 := hind I ε (fun K _ hs => ⟨fun e => c ⟨⟨K, hs⟩, e⟩, hεK K hs⟩)
      (idl_congr idl_zero fun x _ => by rw [hsum x, hc x])
    funext κ
    obtain ⟨⟨K, hK⟩, e⟩ := κ
    have hK0 := h0 K (Finset.subset_univ _) hK
    have : (fun e => c ⟨⟨K, hK⟩, e⟩) = 0 := reps_indep (hE _) (by
      rw [idealOn_iff_idl]
      exact idl_congr idl_zero fun x _ => by rw [← hεK K hK x, hK0 x])
    exact congrFun this e
  have hspan := span_monomials L hE I.card I rfl α hα
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hspan
  have hcx : ∀ x, α x = ∑ κ, c κ * monomial L n E I κ x := by
    intro x
    rw [← hc]
    simp [Finset.sum_apply]
  refine ⟨c, hcx, fun c' hc' => ?_⟩
  have := hzero (c' - c) (fun x => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← hc' x, ← hcx x]
    ring)
  exact sub_eq_zero.1 this

end Reps

end RestrictedKAP.PIT.GenFree
