module

public import RestrictedKAP.PIT.GenCertSel
public import RestrictedKAP.PIT.GenFreeAlg

/-!
# The certificate of [U, Proposition 5.1] at general arity, part 2: the relations (1), (2)

[U] = `halving_UH.tex`.  No `sorry`.

A *cleaned system* on a box `K` (`Sys`): an active list `act = s ⊔ q` indexed by a finite type,
the surviving generators `s` being new forms (`φN`) with supports in the type `P`, the quotiented
generators `q` being old generators (of the list of the state) or new forms with supports
outside `P`.

* `BqK` : the ideal `(B_q)_{[d]}` on `K`.
* `part`, `idl_split` : the `s`-part and the `q`-part of an element of the ideal of the system.
* `bq_prod` : a product of elements `s_X + q_X` is the product of the `s_X` modulo `(B_q)`.
* `theta_diff` : the factors outside the shift block `A` of the mixed terms lie in `Θ`
  (`US.thetaSp`).
* `cert_mov` : **relation (1)** of [U, Proposition 5.1] for a moving term of type `P`:
  on `K`, `α = ∑_σ (∏_{k ∈ σ} g_k) T_σ + κ + θ` with `κ ∈ 𝔪 ⊗ W_{A^c}`, `θ ∈ W_A ⊗ Θ`, and
  `α - ∑_σ (∏ g_k) T_σ ∈ (B_q)`.
* `other_mov` : **relation (2)**: a moving term of a type `P'` with `¬ P' ⊴ P` lies in `(B_q)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.Cert
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.US
open RestrictedKAP.PIT.Thm14S16 (yBox)

section Bq

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {θ : Type}
  {Jc : θ → Finset (Fin d)} {gc : θ → (∀ i, G i) → ZMod p} {q : Finset θ} {K : Box p G}

/-- `f ∈ (B_q)_{[d]}` on the box `K`. -/
def BqK (Jc : θ → Finset (Fin d)) (gc : θ → (∀ i, G i) → ZMod p) (q : Finset θ) (K : Box p G)
    (f : (∀ i, G i) → ZMod p) : Prop :=
  ∃ ψ : θ → (∀ i, G i) → ZMod p, (∀ k, IsFormOn p (Jc k)ᶜ (ψ k)) ∧
    ∀ x, InBox K x → f x = ∑ k ∈ q, gc k x * ψ k x

theorem bqK_zero : BqK Jc gc q K 0 :=
  ⟨fun _ _ => 0, fun _ => Gen14.fo_zero _, fun x _ => by simp⟩

theorem bqK_add {f f' : (∀ i, G i) → ZMod p} (h : BqK Jc gc q K f) (h' : BqK Jc gc q K f') :
    BqK Jc gc q K (f + f') := by
  obtain ⟨ψ, hψ, e⟩ := h
  obtain ⟨ψ', hψ', e'⟩ := h'
  refine ⟨fun k x => ψ k x + ψ' k x, fun k => Gen14.fo_add (hψ k) (hψ' k), fun x hx => ?_⟩
  show f x + f' x = _
  rw [e x hx, e' x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem bqK_smul {f : (∀ i, G i) → ZMod p} (a : ZMod p) (h : BqK Jc gc q K f) :
    BqK Jc gc q K (a • f) := by
  obtain ⟨ψ, hψ, e⟩ := h
  refine ⟨fun k x => a * ψ k x, fun k => Gen14.fo_smul a (hψ k), fun x hx => ?_⟩
  show a * f x = _
  rw [e x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem bqK_congr {f f' : (∀ i, G i) → ZMod p} (h : BqK Jc gc q K f)
    (he : ∀ x, InBox K x → f' x = f x) : BqK Jc gc q K f' := by
  obtain ⟨ψ, hψ, e⟩ := h
  exact ⟨ψ, hψ, fun x hx => (he x hx).trans (e x hx)⟩

theorem bqK_neg {f : (∀ i, G i) → ZMod p} (h : BqK Jc gc q K f) : BqK Jc gc q K (-f) :=
  bqK_congr (bqK_smul (-1) h) fun x _ => by simp

theorem bqK_sub {f f' : (∀ i, G i) → ZMod p} (h : BqK Jc gc q K f) (h' : BqK Jc gc q K f') :
    BqK Jc gc q K (f - f') :=
  bqK_congr (bqK_add h (bqK_neg h')) fun x _ => by simp [sub_eq_add_neg]

variable [DecidableEq θ]

/-- The part of an expansion `∑_k g_k ψ_k` in the generators of `t` with support in `X`. -/
def part (Jc : θ → Finset (Fin d)) (gc : θ → (∀ i, G i) → ZMod p) (t : Finset θ)
    (ψ : θ → (∀ i, G i) → ZMod p) (X : Finset (Fin d)) : (∀ i, G i) → ZMod p :=
  fun x => ∑ k ∈ t.filter (fun k => Jc k ⊆ X), gc k x * ψ k x

theorem part_form {t : Finset θ} {ψ : θ → (∀ i, G i) → ZMod p} {X : Finset (Fin d)}
    (hform : ∀ k ∈ t, IsFormOn p (Jc k) (gc k))
    (hψ : ∀ k ∈ t, Jc k ⊆ X → IsFormOn p (X \ Jc k) (ψ k)) :
    IsFormOn p X (part Jc gc t ψ X) := by
  refine Gen14.fo_sum _ _ fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  exact Gen14.fo_mul Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h2) (hform k h1)
    (hψ k h1 h2)

theorem part_bq {ψ : θ → (∀ i, G i) → ZMod p} {X : Finset (Fin d)}
    (hψ : ∀ k ∈ q, Jc k ⊆ X → IsFormOn p (X \ Jc k) (ψ k)) {r : (∀ i, G i) → ZMod p}
    (hr : IsFormOn p Xᶜ r) : BqK Jc gc q K (part Jc gc q ψ X * r) := by
  classical
  refine ⟨fun k => if k ∈ q ∧ Jc k ⊆ X then (fun x => ψ k x * r x) else 0, fun k => ?_,
    fun x _ => ?_⟩
  · beta_reduce
    split_ifs with h
    · refine Gen14.fo_mul ?_ ?_ (hψ k h.1 h.2) hr
      · rw [Finset.disjoint_left]
        intro i hi hi'
        exact (Finset.mem_compl.1 hi') (Finset.mem_sdiff.1 hi).1
      · ext i
        have := @h.2 i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
        tauto
    · exact Gen14.fo_zero _
  · show (∑ k ∈ q.filter (fun k => Jc k ⊆ X), gc k x * ψ k x) * r x = _
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    beta_reduce
    by_cases h : Jc k ⊆ X
    · rw [if_pos h, if_pos (⟨hk, h⟩ : k ∈ q ∧ Jc k ⊆ X)]; ring
    · rw [if_neg h, if_neg (fun h' : k ∈ q ∧ Jc k ⊆ X => h h'.2)]; simp

/-- The `s`-part and the `q`-part of an element of the ideal of the system. -/
theorem idl_split {act s : Finset θ} (hact : ∀ k, k ∈ act ↔ k ∈ s ∨ k ∈ q)
    (hdis : ∀ k ∈ s, k ∉ q) {X : Finset (Fin d)} {u : (∀ i, G i) → ZMod p}
    (hu : u ∈ Gen14.Idl Jc gc act X K) :
    ∃ ψ : θ → (∀ i, G i) → ZMod p, (∀ k ∈ act, Jc k ⊆ X → IsFormOn p (X \ Jc k) (ψ k)) ∧
      ∀ x, InBox K x → u x = part Jc gc s ψ X x + part Jc gc q ψ X x := by
  obtain ⟨ψ, hψ, hα⟩ := hu
  refine ⟨ψ, hψ, fun x hx => ?_⟩
  rw [hα x fun i _ => hx i]
  have e : act.filter (fun k => Jc k ⊆ X) =
      s.filter (fun k => Jc k ⊆ X) ∪ q.filter (fun k => Jc k ⊆ X) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, hact]
    tauto
  rw [e, Finset.sum_union]
  · rfl
  · rw [Finset.disjoint_left]
    intro k h1 h2
    exact hdis k (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1

/-- **A product of elements `s_X + q_X` is the product of the `s_X` modulo `(B_q)`.** -/
theorem bq_prod (𝒬 : Finset (Finset (Fin d))) (y s' q' : Finset (Fin d) → (∀ i, G i) → ZMod p) :
    (𝒬 : Set (Finset (Fin d))).PairwiseDisjoint id →
    (∀ X ∈ 𝒬, IsFormOn p X (y X)) → (∀ X ∈ 𝒬, IsFormOn p X (s' X)) →
    (∀ X ∈ 𝒬, ∀ r, IsFormOn p Xᶜ r → BqK Jc gc q K (q' X * r)) →
    (∀ X ∈ 𝒬, ∀ x, InBox K x → y X x = s' X x + q' X x) →
    ∀ c, IsFormOn p (rest 𝒬) c →
      BqK Jc gc q K ((∏ X ∈ 𝒬, y X) * c - (∏ X ∈ 𝒬, s' X) * c) := by
  classical
  induction 𝒬 using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ c _
    exact bqK_congr bqK_zero fun x _ => by simp
  | insert X 𝒬 hX ih =>
    intro hdis hy hs hq hyq c hc
    have hdis' : (𝒬 : Set (Finset (Fin d))).PairwiseDisjoint id := hdis.subset (by simp)
    have hXd : ∀ i ∈ X, i ∉ 𝒬.biUnion id := by
      intro i hi hi'
      obtain ⟨Y, hY, hiY⟩ := Finset.mem_biUnion.1 hi'
      exact Finset.disjoint_left.1 (hdis (by simp) (by simp [hY]) (fun e : X = Y => hX (e ▸ hY))) hi hiY
    have hrest : rest (insert X 𝒬) = Finset.univ \ (X ∪ 𝒬.biUnion id) := by
      unfold rest
      rw [Finset.biUnion_insert]
      rfl
    have hfy : IsFormOn p (𝒬.biUnion id) (fun x => ∏ Y ∈ 𝒬, y Y x) :=
      fo_prod 𝒬 hdis' y fun Y hY => hy Y (Finset.mem_insert_of_mem hY)
    -- the first term
    have hr : IsFormOn p Xᶜ (fun x => (∏ Y ∈ 𝒬, y Y x) * c x) := by
      refine Gen14.fo_mul ?_ ?_ hfy hc
      · rw [hrest, Finset.disjoint_left]
        intro i hi hi'
        exact (Finset.mem_sdiff.1 hi').2 (Finset.mem_union_right _ hi)
      · rw [hrest]
        ext i
        have := hXd i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_compl]
        tauto
    have h1 := hq X (Finset.mem_insert_self X 𝒬) _ hr
    -- the second term
    have hc' : IsFormOn p (rest 𝒬) (fun x => s' X x * c x) := by
      refine Gen14.fo_mul ?_ ?_ (hs X (Finset.mem_insert_self X 𝒬)) hc
      · rw [hrest, Finset.disjoint_left]
        intro i hi hi'
        exact (Finset.mem_sdiff.1 hi').2 (Finset.mem_union_left _ hi)
      · rw [hrest]
        unfold rest
        ext i
        have := hXd i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
    have h2 := ih hdis' (fun Y hY => hy Y (Finset.mem_insert_of_mem hY))
      (fun Y hY => hs Y (Finset.mem_insert_of_mem hY))
      (fun Y hY => hq Y (Finset.mem_insert_of_mem hY))
      (fun Y hY => hyq Y (Finset.mem_insert_of_mem hY)) _ hc'
    refine bqK_congr (bqK_add h1 h2) fun x hx => ?_
    have e := hyq X (Finset.mem_insert_self X 𝒬) x hx
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Finset.prod_apply,
      Finset.prod_insert hX]
    rw [e]
    ring

end Bq


section Theta

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}
  (S : UState T J₀ φ₀ L) {nN : ℕ} (JN : Fin nN → Finset (Fin d))
  (φN : Fin nN → (∀ i, G i) → ZMod p)

/-- The generators of the lower part of the moving ideal at `X`: the fixed ideal `(𝔏)_X` and the
products of a new form on `J ⊊ X` with a form on `X ∖ J`. -/
def PureLow (X : Finset (Fin d)) : Set ((∀ i, G i) → ZMod p) :=
  {f | f ∈ idl p (gens S.J S.φ) X} ∪
    {f | ∃ k w, JN k ⊂ X ∧ IsFormOn p (X \ JN k) w ∧ f = φN k * w}

/-- `𝔨_X = (𝔏)_X + ∑_{J ⊊ X} g(𝒩_J) W_{X ∖ J}` ([U, Proposition 5.1(ii)]). -/
def lowSp (X : Finset (Fin d)) : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  Submodule.span (ZMod p) (PureLow S JN φN X)

variable {S JN φN}

theorem pureLow_form (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    {X : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (h : f ∈ PureLow S JN φN X) :
    IsFormOn p X f := by
  rcases h with h | ⟨k, w, hk, hw, rfl⟩
  · exact idl_le_formsOn S.hs.1 X h
  · exact Gen14.fo_mul Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hk.subset)
      (hN k).2 hw

theorem lowSp_le_formsOn (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    (X : Finset (Fin d)) : lowSp S JN φN X ≤ formsOn p X :=
  Submodule.span_le.2 fun f hf => pureLow_form hN hf

theorem UNsp_le_formsOn (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    (X : Finset (Fin d)) : UNsp JN φN X ≤ formsOn p X := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨k, hk, rfl⟩
  exact (show JN k = X from hk) ▸ (hN k).2

/-- The lower part of the moving ideal lies in the moving ideal of the triangle. -/
theorem lowSp_le_atom (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    (A : Finset (Fin d)) (K : Box p G) :
    lowSp S JN φN A ≤ atomSup (mval (idl p (gens S.J S.φ) A) A) (triList K JN φN) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro f (h | ⟨k, w, hk, hw, rfl⟩)
  · exact le_atomSup (mval (idl p (gens S.J S.φ) A) A)
      (show MAtom.base ∈ triList K JN φN from List.mem_cons_self) h
  · have hmem : MAtom.low (JN k) (φN k) ∈ triList K JN φN :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩))
    refine le_atomSup (mval (idl p (gens S.J S.φ) A) A) hmem ?_
    show φN k * w ∈ lowAt p A (JN k) (φN k)
    unfold lowAt
    rw [if_pos ⟨hk, (hN k).1.1, (hN k).2⟩]
    exact Submodule.mul_mem_mul (Submodule.subset_span rfl) hw

/-- **The pure mixed terms lie in `Θ`.** -/
theorem theta_pure (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    {P : Finset (Finset (Fin d))} (hPt : IsType d P) {A : Finset (Fin d)} (hA : A ∈ P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    (y : Finset (Fin d) → (∀ i, G i) → ZMod p)
    (hy : ∀ X ∈ P.erase A, y X ∈ PureLow S JN φN X ∪ φN '' {k | JN k = X})
    {X₀ : Finset (Fin d)} (hX₀ : X₀ ∈ P.erase A) (hy₀ : y X₀ ∈ PureLow S JN φN X₀)
    {c : (∀ i, G i) → ZMod p} (hc : IsFormOn p (rest P) c) :
    (∏ X ∈ P.erase A, y X) * c ∈ thetaSp S P A JN φN := by
  classical
  set 𝒬 := P.erase A with h𝒬
  have hPd := hPt.2.2
  have hdisj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y := fun X hX Y hY hne => hPd hX hY hne
  have hne : ∀ X ∈ P, X.Nonempty := fun X hX =>
    Finset.card_pos.1 (by have := (hPt.2.1 X hX).1; omega)
  have h𝒬P : ∀ X ∈ 𝒬, X ∈ P ∧ X ≠ A := fun X hX =>
    ⟨Finset.mem_of_mem_erase hX, Finset.ne_of_mem_erase hX⟩
  have hyf : ∀ X ∈ 𝒬, IsFormOn p X (y X) := by
    intro X hX
    rcases hy X hX with h | ⟨k, hk, e⟩
    · exact pureLow_form hN h
    · rw [← e]
      exact (show JN k = X from hk) ▸ (hN k).2
  by_cases hidl : ∃ X₁ ∈ 𝒬, y X₁ ∈ idl p (gens S.J S.φ) X₁
  · obtain ⟨X₁, hX₁, hy₁⟩ := hidl
    have hX₁P : X₁ ∈ P := (h𝒬P X₁ hX₁).1
    have hX₁A : X₁ ≠ A := (h𝒬P X₁ hX₁).2
    have hsub : X₁ ⊆ Aᶜ := fun i hi => Finset.mem_compl.2 fun hiA =>
      Finset.disjoint_left.1 (hdisj X₁ hX₁P A hA hX₁A) hi hiA
    have hd' : ((𝒬.erase X₁ : Finset (Finset (Fin d))) : Set (Finset (Fin d))).PairwiseDisjoint
        id := hPd.subset fun X hX =>
      (h𝒬P X (Finset.mem_of_mem_erase (Finset.mem_coe.1 hX))).1
    have hψ : IsFormOn p (Aᶜ \ X₁) (fun x => (∏ X ∈ 𝒬.erase X₁, y X x) * c x) := by
      refine Gen14.fo_mul ?_ ?_ (fo_prod (𝒬.erase X₁) hd' y fun X hX =>
        hyf X (Finset.mem_of_mem_erase hX)) hc
      · rw [Finset.disjoint_left]
        intro i hi hr
        obtain ⟨Y, hY, hiY⟩ := Finset.mem_biUnion.1 hi
        exact (Finset.mem_sdiff.1 hr).2 (Finset.mem_biUnion.2
          ⟨Y, (h𝒬P Y (Finset.mem_of_mem_erase hY)).1, hiY⟩)
      · ext i
        constructor
        · intro hi
          rcases Finset.mem_union.1 hi with hi | hi
          · obtain ⟨Y, hY, hiY⟩ := Finset.mem_biUnion.1 hi
            have hY1 : Y ≠ X₁ := Finset.ne_of_mem_erase hY
            have hYQ := h𝒬P Y (Finset.mem_of_mem_erase hY)
            exact Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun hiA =>
              Finset.disjoint_left.1 (hdisj Y hYQ.1 A hA hYQ.2) hiY hiA, fun hi1 =>
              Finset.disjoint_left.1 (hdisj Y hYQ.1 X₁ hX₁P hY1) hiY hi1⟩
          · have hno := (Finset.mem_sdiff.1 hi).2
            exact Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun hiA =>
              hno (Finset.mem_biUnion.2 ⟨A, hA, hiA⟩), fun hi1 =>
              hno (Finset.mem_biUnion.2 ⟨X₁, hX₁P, hi1⟩)⟩
        · intro hi
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          have h1' := Finset.mem_compl.1 h1
          by_cases h : ∃ Y ∈ P, i ∈ Y
          · obtain ⟨Y, hY, hiY⟩ := h
            exact Finset.mem_union_left _ (Finset.mem_biUnion.2
              ⟨Y, Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hiY),
                Finset.mem_erase.2 ⟨fun e => h1' (e ▸ hiY), hY⟩⟩, hiY⟩)
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h' => ?_⟩)
            obtain ⟨Y, hY, hiY⟩ := Finset.mem_biUnion.1 h'
            exact h ⟨Y, hY, hiY⟩
    have h3 := mul_mem_idl hsub hy₁ hψ
    have e : (∏ X ∈ 𝒬, y X) * c = fun x => y X₁ x * ((∏ X ∈ 𝒬.erase X₁, y X x) * c x) := by
      funext x
      simp only [Pi.mul_apply, Finset.prod_apply]
      rw [← Finset.mul_prod_erase 𝒬 (fun X => y X x) hX₁, mul_assoc]
    rw [e]
    exact Submodule.mem_sup_left h3
  · have hidl' : ∀ X ∈ 𝒬, y X ∉ idl p (gens S.J S.φ) X := fun X hX h => hidl ⟨X, hX, h⟩
    obtain ⟨k₀, w₀, hk₀, hw₀, e₀⟩ : ∃ k w, JN k ⊂ X₀ ∧ IsFormOn p (X₀ \ JN k) w ∧
        y X₀ = φN k * w := by
      rcases hy₀ with h | h
      · exact absurd h (hidl' X₀ hX₀)
      · exact h
    have hex : ∀ X, ∃ (k : Fin nN) (w : (∀ i, G i) → ZMod p), X ∈ 𝒬 →
        (JN k ⊆ X ∧ (X = X₀ → JN k ≠ X) ∧ IsFormOn p (X \ JN k) w ∧ y X = φN k * w) := by
      intro X
      by_cases hX : X ∈ 𝒬
      · by_cases hXX : X = X₀
        · subst hXX
          exact ⟨k₀, w₀, fun _ => ⟨hk₀.subset, fun _ => hk₀.ne, hw₀, e₀⟩⟩
        · rcases hy X hX with (h | ⟨k, w, hk, hw, e⟩) | ⟨k, hk, e⟩
          · exact absurd h (hidl' X hX)
          · exact ⟨k, w, fun _ => ⟨hk.subset, fun e' => absurd e' hXX, hw, e⟩⟩
          · have hk' : JN k = X := hk
            refine ⟨k, 1, fun _ => ⟨hk'.le, fun e' => absurd e' hXX, ?_, by rw [mul_one, e]⟩⟩
            rw [hk', Finset.sdiff_self]
            exact Gen14.fo_const 1
      · exact ⟨k₀, 0, fun h => absurd h hX⟩
    choose kk w hkw using hex
    set f : Finset (Fin d) → Finset (Fin d) := fun X => JN (kk X) with hf
    have hfsub : ∀ X ∈ 𝒬, f X ⊆ X := fun X hX => (hkw X hX).1
    have hfne : ∀ X, (f X).Nonempty := fun X =>
      Finset.card_pos.1 (show 0 < (JN (kk X)).card by have := (hN (kk X)).1.1; omega)
    have hfinj : ∀ X ∈ 𝒬, ∀ X' ∈ 𝒬, f X = f X' → X = X' := by
      intro X hX X' hX' e
      by_contra hne'
      obtain ⟨i, hi⟩ := hfne X
      exact Finset.disjoint_left.1 (hdisj X (h𝒬P X hX).1 X' (h𝒬P X' hX').1 hne')
        (hfsub X hX hi) (hfsub X' hX' (e ▸ hi))
    have hAf : ∀ X ∈ 𝒬, Disjoint A (f X) := fun X hX =>
      Finset.disjoint_of_subset_right (hfsub X hX)
        (hdisj A hA X (h𝒬P X hX).1 (Ne.symm (h𝒬P X hX).2))
    have hAnot : A ∉ 𝒬.image f := by
      intro h
      obtain ⟨X, hX, e⟩ := Finset.mem_image.1 h
      have h1 := hAf X hX
      rw [e, disjoint_self] at h1
      exact (hne A hA).ne_empty h1
    set P'' : Finset (Finset (Fin d)) := insert A (𝒬.image f) with hP''
    have hP''t : IsType d P'' := by
      refine ⟨⟨A, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
      · intro Y hY
        rcases Finset.mem_insert.1 hY with rfl | hY
        · exact hPt.2.1 _ hA
        · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
          exact (hN (kk X)).1
      · intro Y hY Y' hY' hYY'
        show Disjoint Y Y'
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hY) with rfl | hY <;>
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hY') with rfl | hY'
        · exact absurd rfl hYY'
        · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY'
          exact hAf X hX
        · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
          exact (hAf X hX).symm
        · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
          obtain ⟨X', hX', rfl⟩ := Finset.mem_image.1 hY'
          have hXX' : X ≠ X' := fun e => hYY' (by rw [e])
          exact Finset.disjoint_of_subset_left (hfsub X hX)
            (Finset.disjoint_of_subset_right (hfsub X' hX')
              (hdisj X (h𝒬P X hX).1 X' (h𝒬P X' hX').1 hXX'))
    have hshr : Shrinks P P'' := by
      refine ⟨fun X => if X = A then A else f X, ?_, fun X hX => ?_⟩
      · intro X hX X' hX' e
        simp only at e
        by_cases h1 : X = A <;> by_cases h2 : X' = A
        · exact h1.trans h2.symm
        · rw [if_pos h1, if_neg h2] at e
          exact absurd (Finset.mem_image.2 ⟨X', Finset.mem_erase.2 ⟨h2, hX'⟩, e.symm⟩) hAnot
        · rw [if_neg h1, if_pos h2] at e
          exact absurd (Finset.mem_image.2 ⟨X, Finset.mem_erase.2 ⟨h1, hX⟩, e⟩) hAnot
        · rw [if_neg h1, if_neg h2] at e
          exact hfinj X (Finset.mem_erase.2 ⟨h1, hX⟩) X' (Finset.mem_erase.2 ⟨h2, hX'⟩) e
      · by_cases h : X = A
        · simp only [h, if_true]
          exact ⟨Finset.mem_insert_self _ _, subset_rfl⟩
        · simp only [h, if_false]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
            (Finset.mem_erase.2 ⟨h, hX⟩)), hfsub X (Finset.mem_erase.2 ⟨h, hX⟩)⟩
    have hP''ne : P'' ≠ P := by
      intro e
      have h1 : X₀ ∈ P'' := e ▸ (h𝒬P X₀ hX₀).1
      rcases Finset.mem_insert.1 h1 with h1 | h1
      · exact (h𝒬P X₀ hX₀).2 h1
      · obtain ⟨X, hX, e'⟩ := Finset.mem_image.1 h1
        have hXX : X = X₀ := by
          by_contra hne'
          obtain ⟨i, hi⟩ := hne X₀ (h𝒬P X₀ hX₀).1
          exact Finset.disjoint_left.1 (hdisj X (h𝒬P X hX).1 X₀ (h𝒬P X₀ hX₀).1 hne')
            (hfsub X hX (e' ▸ hi)) hi
        subst hXX
        exact (hkw X hX).2.1 rfl e'
    have hmem : P'' ∈ (S.live.erase P).filter (fun P'' => A ∈ P'') :=
      Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hP''ne, hup P'' hP''t hshr⟩,
        Finset.mem_insert_self _ _⟩
    set u : Finset (Fin d) → (∀ i, G i) → ZMod p :=
      fun Y => ∑ X ∈ 𝒬.filter (fun X => f X = Y), φN (kk X) with hu_def
    have hu : ∀ Y ∈ P''.erase A, u Y ∈ UNsp JN φN Y := fun Y _ =>
      Submodule.sum_mem _ fun X hX =>
        Submodule.subset_span ⟨kk X, (Finset.mem_filter.1 hX).2, rfl⟩
    have hu_eq : ∀ X ∈ 𝒬, u (f X) = φN (kk X) := by
      intro X hX
      have e : 𝒬.filter (fun X' => f X' = f X) = {X} := by
        ext X'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact Iff.intro (fun h => hfinj X' h.1 X hX h.2) (fun h => by subst h; exact ⟨hX, rfl⟩)
      show ∑ X' ∈ 𝒬.filter (fun X' => f X' = f X), φN (kk X') = _
      rw [e, Finset.sum_singleton]
    have hdw : ((𝒬 : Finset (Finset (Fin d))) : Set (Finset (Fin d))).PairwiseDisjoint
        (fun X => X \ f X) := by
      intro X hX X' hX' hXX'
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset
          (hdisj X (h𝒬P X hX).1 X' (h𝒬P X' hX').1 hXX'))
    have hc' : IsFormOn p (rest P'') (fun x => (∏ X ∈ 𝒬, w X x) * c x) := by
      refine Gen14.fo_mul ?_ ?_ (GenFree.fo_prod (K := 𝒬) (J := fun X => X \ f X) (g := w)
        (fun X hX => (hkw X hX).2.2.1) hdw) hc
      · rw [Finset.disjoint_left]
        intro i hi hr
        obtain ⟨Y, hY, hiY⟩ := Finset.mem_biUnion.1 hi
        exact (Finset.mem_sdiff.1 hr).2 (Finset.mem_biUnion.2
          ⟨Y, (h𝒬P Y hY).1, (Finset.mem_sdiff.1 hiY).1⟩)
      · have hP''u : ∀ i, i ∈ P''.biUnion id ↔ i ∈ A ∨ ∃ X ∈ 𝒬, i ∈ f X := by
          intro i
          rw [hP'', Finset.biUnion_insert, Finset.mem_union, Finset.mem_biUnion]
          constructor
          · rintro (h | ⟨Y, hY, hiY⟩)
            · exact Or.inl h
            · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
              exact Or.inr ⟨X, hX, hiY⟩
          · rintro (h | ⟨X, hX, hiX⟩)
            · exact Or.inl h
            · exact Or.inr ⟨f X, Finset.mem_image_of_mem f hX, hiX⟩
        ext i
        constructor
        · intro hi
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h' => ?_⟩
          rcases Finset.mem_union.1 hi with hi | hi
          · obtain ⟨X, hX, hiX⟩ := Finset.mem_biUnion.1 hi
            obtain ⟨hiX1, hiX2⟩ := Finset.mem_sdiff.1 hiX
            rcases (hP''u i).1 h' with hiA | ⟨X', hX', hiX'⟩
            · exact Finset.disjoint_left.1 (hdisj X (h𝒬P X hX).1 A hA (h𝒬P X hX).2) hiX1 hiA
            · by_cases hXX' : X' = X
              · subst hXX'
                exact hiX2 hiX'
              · exact Finset.disjoint_left.1
                  (hdisj X' (h𝒬P X' hX').1 X (h𝒬P X hX).1 hXX') (hfsub X' hX' hiX') hiX1
          · have hno := (Finset.mem_sdiff.1 hi).2
            rcases (hP''u i).1 h' with hiA | ⟨X', hX', hiX'⟩
            · exact hno (Finset.mem_biUnion.2 ⟨A, hA, hiA⟩)
            · exact hno (Finset.mem_biUnion.2 ⟨X', (h𝒬P X' hX').1, hfsub X' hX' hiX'⟩)
        · intro hi
          have hno := (Finset.mem_sdiff.1 hi).2
          by_cases h : ∃ Y ∈ P, i ∈ Y
          · obtain ⟨Y, hY, hiY⟩ := h
            have hYA : Y ≠ A := fun e => hno ((hP''u i).2 (Or.inl (e ▸ hiY)))
            have hYQ : Y ∈ 𝒬 := Finset.mem_erase.2 ⟨hYA, hY⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hYQ,
              Finset.mem_sdiff.2 ⟨hiY, fun h' => hno ((hP''u i).2 (Or.inr ⟨Y, hYQ, h'⟩))⟩⟩)
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h' => ?_⟩)
            obtain ⟨Y, hY, hiY⟩ := Finset.mem_biUnion.1 h'
            exact h ⟨Y, hY, hiY⟩
    have heq : (∏ X ∈ 𝒬, y X) * c =
        fun x => (∏ Y ∈ P''.erase A, u Y x) * ((∏ X ∈ 𝒬, w X x) * c x) := by
      funext x
      have h1 : ∀ X ∈ 𝒬, y X x = u (f X) x * w X x := fun X hX => by
        rw [hu_eq X hX, (hkw X hX).2.2.2]
        rfl
      rw [hP'', Finset.erase_insert hAnot,
        Finset.prod_image (fun X hX X' hX' e => hfinj X hX X' hX' e)]
      simp only [Pi.mul_apply, Finset.prod_apply]
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
      ring
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem P''
      (Submodule.mem_iSup_of_mem hmem (Submodule.subset_span ⟨u, _, hu, hc', heq⟩)))

/-- The mixed terms lie in `Θ`. -/
theorem theta_mixed (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    {P : Finset (Finset (Fin d))} (hPt : IsType d P) {A : Finset (Fin d)} (hA : A ∈ P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    (y : Finset (Fin d) → (∀ i, G i) → ZMod p)
    (hy : ∀ X ∈ P.erase A, y X ∈ lowSp S JN φN X ⊔ UNsp JN φN X)
    {X₀ : Finset (Fin d)} (hX₀ : X₀ ∈ P.erase A) (hy₀ : y X₀ ∈ lowSp S JN φN X₀)
    {c : (∀ i, G i) → ZMod p} (hc : IsFormOn p (rest P) c) :
    (∏ X ∈ P.erase A, y X) * c ∈ thetaSp S P A JN φN := by
  classical
  refine prod_mem_of_gen (F := ZMod p) (P.erase A)
    (fun X => if X = X₀ then PureLow S JN φN X else PureLow S JN φN X ∪ φN '' {k | JN k = X})
    _ c (fun y' hy' => ?_) y (fun X hX => ?_)
  · refine theta_pure hN hPt hA hup y' (fun X hX => ?_) hX₀ ?_ hc
    · have := hy' X hX
      beta_reduce at this
      by_cases h : X = X₀
      · rw [if_pos h] at this
        exact Or.inl this
      · rwa [if_neg h] at this
    · have := hy' X₀ hX₀
      beta_reduce at this
      rwa [if_pos rfl] at this
  · beta_reduce
    by_cases h : X = X₀
    · subst h
      rw [if_pos rfl]
      exact hy₀
    · rw [if_neg h, Submodule.span_union]
      exact hy X hX

/-- `(∏ (s_X + q_X) - ∏ s_X) c ∈ Θ`, the products over the blocks of `P` other than `A`. -/
theorem theta_diff (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    {P : Finset (Finset (Fin d))} (hPt : IsType d P) {A : Finset (Fin d)} (hA : A ∈ P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    (s' q' : Finset (Fin d) → (∀ i, G i) → ZMod p)
    (hs : ∀ X ∈ P.erase A, s' X ∈ UNsp JN φN X) (hq : ∀ X ∈ P.erase A, q' X ∈ lowSp S JN φN X)
    {c : (∀ i, G i) → ZMod p} (hc : IsFormOn p (rest P) c) :
    (∏ X ∈ P.erase A, (s' X + q' X) - ∏ X ∈ P.erase A, s' X) * c ∈ thetaSp S P A JN φN := by
  classical
  set 𝒬 := P.erase A with h𝒬
  have e : ∏ X ∈ 𝒬, (s' X + q' X) - ∏ X ∈ 𝒬, s' X =
      ∑ t ∈ 𝒬.powerset.erase 𝒬, (∏ X ∈ t, s' X) * ∏ X ∈ 𝒬 \ t, q' X := by
    rw [Finset.prod_add, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.2 (subset_refl 𝒬))]
    simp
  rw [e, Finset.sum_mul]
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨hne, hsub⟩ := Finset.mem_erase.1 ht
  have hsub' : t ⊆ 𝒬 := Finset.mem_powerset.1 hsub
  obtain ⟨X₀, hX₀, hX₀t⟩ : ∃ X₀ ∈ 𝒬, X₀ ∉ t := by
    by_contra h
    push_neg at h
    exact hne (Finset.Subset.antisymm hsub' h)
  have e2 : (∏ X ∈ t, s' X) * ∏ X ∈ 𝒬 \ t, q' X =
      ∏ X ∈ 𝒬, (if X ∈ t then s' X else q' X) := by
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub',
      Finset.filter_notMem_eq_sdiff]
  rw [e2]
  refine theta_mixed hN hPt hA hup (fun X => if X ∈ t then s' X else q' X) (fun X hX => ?_)
    hX₀ ?_ hc
  · beta_reduce
    split_ifs
    · exact Submodule.mem_sup_right (hs X hX)
    · exact Submodule.mem_sup_left (hq X hX)
  · beta_reduce
    rw [if_neg hX₀t]
    exact hq X₀ hX₀

/-- The decomposition of a product of elements `s_X + q_X`, `X ∈ P`, times a form on `R_P`:
the product of the `s_X`, a term of `𝔨_A ⊗ W_{A^c}` and a term of `W_A ⊗ Θ`. -/
theorem kt_decomp (hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k))
    {P : Finset (Finset (Fin d))} (hPt : IsType d P) {A : Finset (Fin d)} (hA : A ∈ P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    (s' q' : Finset (Fin d) → (∀ i, G i) → ZMod p)
    (hs : ∀ X ∈ P, s' X ∈ UNsp JN φN X) (hq : ∀ X ∈ P, q' X ∈ lowSp S JN φN X)
    {c : (∀ i, G i) → ZMod p} (hc : IsFormOn p (rest P) c) :
    ∃ κ θ' : (∀ i, G i) → ZMod p, κ ∈ lowSp S JN φN A * formsOn p Aᶜ ∧
      θ' ∈ formsOn p A * thetaSp S P A JN φN ∧
      (∏ X ∈ P, (s' X + q' X)) * c = (∏ X ∈ P, s' X) * c + κ + θ' := by
  classical
  have hPd := hPt.2.2
  have hPd' : ((P.erase A : Finset (Finset (Fin d))) : Set (Finset (Fin d))).PairwiseDisjoint
      id := hPd.subset (by simp)
  refine ⟨q' A * ((∏ X ∈ P.erase A, s' X) * c),
    (s' A + q' A) * ((∏ X ∈ P.erase A, (s' X + q' X) - ∏ X ∈ P.erase A, s' X) * c),
    Submodule.mul_mem_mul (hq A hA) ?_, Submodule.mul_mem_mul ?_ ?_, ?_⟩
  · have h1 := Gen14.fo_mul (erase_disjoint_rest A P) (erase_union_rest hA hPd)
      (fo_prod (P.erase A) hPd' s' fun X hX =>
        UNsp_le_formsOn hN X (hs X (Finset.mem_of_mem_erase hX))) hc
    exact Gen14.fo_ext h1 fun x => by simp [Finset.prod_apply]
  · exact Submodule.add_mem _ (UNsp_le_formsOn hN A (hs A hA)) (lowSp_le_formsOn hN A (hq A hA))
  · exact theta_diff hN hPt hA hup s' q' (fun X hX => hs X (Finset.mem_of_mem_erase hX))
      (fun X hX => hq X (Finset.mem_of_mem_erase hX)) hc
  · rw [← Finset.mul_prod_erase P _ hA, ← Finset.mul_prod_erase P s' hA]
    ring

end Theta


section Rel

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {T : Λ → (∀ i, G i) → ZMod p}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {L : ℝ}
  (S : UState T J₀ φ₀ L) (P : Finset (Finset (Fin d))) (A : Finset (Fin d)) {nN : ℕ}
  (JN : Fin nN → Finset (Fin d)) (φN : Fin nN → (∀ i, G i) → ZMod p)
  {θ : Type} [DecidableEq θ] (Jc : θ → Finset (Fin d)) (gc : θ → (∀ i, G i) → ZMod p)
  (act s q : Finset θ) (K : Box p G)

/-- **A cleaned system for the type `P`**: the surviving generators `s` are new forms with
supports in `P`; the quotiented generators `q` are old generators or new forms with supports
outside `P`. -/
structure Sys : Prop where
  hN : ∀ k, IsBlock d (JN k) ∧ IsFormOn p (JN k) (φN k)
  hact : ∀ k, k ∈ act ↔ k ∈ s ∨ k ∈ q
  hdis : ∀ k ∈ s, k ∉ q
  hform : ∀ k ∈ act, IsFormOn p (Jc k) (gc k)
  hs : ∀ k ∈ s, Jc k ∈ P ∧ ∃ j, JN j = Jc k ∧ φN j = gc k
  hq : ∀ k ∈ q, (∃ j, S.J j = Jc k ∧ S.φ j = gc k) ∨
    (Jc k ∉ P ∧ ∃ j, JN j = Jc k ∧ φN j = gc k)

/-- **Relation (1)** for a function `f` (a moving term of type `P`): on `K`,
`f = ∑_σ (∏_{k ∈ σ} g_k) T_σ + κ + θ` and `f - ∑_σ (∏ g_k) T_σ ∈ (B_q)`. -/
def CertRel (f : (∀ i, G i) → ZMod p) : Prop :=
  ∃ (Tσ : Finset θ → (∀ i, G i) → ZMod p) (κ θ' : (∀ i, G i) → ZMod p),
    (∀ σ ∈ selOf Jc s P, IsFormOn p (rest P) (Tσ σ)) ∧
    κ ∈ lowSp S JN φN A * formsOn p Aᶜ ∧ θ' ∈ formsOn p A * thetaSp S P A JN φN ∧
    BqK Jc gc q K (fun x => f x - ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) * Tσ σ x) ∧
    ∀ x, InBox K x → f x = ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) * Tσ σ x + κ x + θ' x

variable {S P A JN φN Jc gc act s q K}

theorem const_of_empty {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p ∅ f) (x : ∀ i, G i) :
    f x = f 0 :=
  hf.1 x 0 fun i hi => absurd hi (Finset.notMem_empty i)

theorem fo_prod_empty {σ : Finset θ} {Ψ : θ → (∀ i, G i) → ZMod p}
    (h : ∀ k ∈ σ, IsFormOn p ∅ (Ψ k)) : IsFormOn p ∅ (fun x => ∏ k ∈ σ, Ψ k x) :=
  ⟨fun x y _ => Finset.prod_congr rfl fun k hk =>
    (h k hk).1 x y fun i hi => absurd hi (Finset.notMem_empty i),
    fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem s_eq (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P) {X : Finset (Fin d)}
    (hX : X ∈ P) {k : θ} (hk : k ∈ s) (hkX : Jc k ⊆ X) : Jc k = X := by
  by_contra hne
  have h1 := (hsys.hs k hk).1
  have h2 : Disjoint (Jc k) X := hPt.2.2 h1 hX hne
  obtain ⟨i, hi⟩ : (Jc k).Nonempty :=
    Finset.card_pos.1 (by have := (hPt.2.1 _ h1).1; omega)
  exact Finset.disjoint_left.1 h2 hi (hkX hi)

theorem sPart_mem (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P) {X : Finset (Fin d)}
    (hX : X ∈ P) {ψ : θ → (∀ i, G i) → ZMod p}
    (hψ : ∀ k ∈ act, Jc k ⊆ X → IsFormOn p (X \ Jc k) (ψ k)) :
    part Jc gc s ψ X ∈ UNsp JN φN X := by
  have e : part Jc gc s ψ X = ∑ k ∈ s.filter (fun k => Jc k ⊆ X), (ψ k 0) • gc k := by
    funext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    have h3 := hψ k ((hsys.hact k).2 (Or.inl h1)) h2
    rw [s_eq hsys hPt hX h1 h2, Finset.sdiff_self] at h3
    show gc k x * ψ k x = ψ k 0 * gc k x
    rw [const_of_empty h3 x]
    ring
  rw [e]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  obtain ⟨j, hj, hφ⟩ := (hsys.hs k h1).2
  exact Submodule.subset_span ⟨j, hj.trans (s_eq hsys hPt hX h1 h2), hφ⟩

theorem qPart_mem (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P) {X : Finset (Fin d)}
    (hX : X ∈ P) {ψ : θ → (∀ i, G i) → ZMod p}
    (hψ : ∀ k ∈ act, Jc k ⊆ X → IsFormOn p (X \ Jc k) (ψ k)) :
    part Jc gc q ψ X ∈ lowSp S JN φN X := by
  have e : part Jc gc q ψ X = ∑ k ∈ q.filter (fun k => Jc k ⊆ X), gc k * ψ k := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun k hk => Submodule.subset_span ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
  have h3 := hψ k ((hsys.hact k).2 (Or.inr h1)) h2
  rcases hsys.hq k h1 with ⟨j, hj, hφ⟩ | ⟨hnP, j, hj, hφ⟩
  · left
    show gc k * ψ k ∈ idl p (gens S.J S.φ) X
    refine Submodule.subset_span ⟨(S.J j, S.φ j), ⟨j, rfl⟩, by rw [hj]; exact h2, ψ k,
      by rw [hj]; exact h3, ?_⟩
    rw [hφ]
    rfl
  · right
    refine ⟨j, ψ k, ?_, by rw [hj]; exact h3, by rw [hφ]⟩
    rw [hj]
    exact Finset.ssubset_iff_subset_ne.2 ⟨h2, fun e => hnP (e ▸ hX)⟩

theorem certRel_zero : CertRel S P A JN φN Jc gc s q K 0 :=
  ⟨fun _ => 0, 0, 0, fun _ _ => Gen14.fo_zero _, Submodule.zero_mem _, Submodule.zero_mem _,
    bqK_congr bqK_zero fun x _ => by simp, fun x _ => by simp⟩

theorem certRel_add {f f' : (∀ i, G i) → ZMod p} (h : CertRel S P A JN φN Jc gc s q K f)
    (h' : CertRel S P A JN φN Jc gc s q K f') : CertRel S P A JN φN Jc gc s q K (f + f') := by
  obtain ⟨Tσ, κ, θ₁, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Tσ', κ', θ₁', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨fun σ => Tσ σ + Tσ' σ, κ + κ', θ₁ + θ₁', fun σ hσ => Gen14.fo_add (h1 σ hσ) (h1' σ hσ),
    Submodule.add_mem _ h2 h2', Submodule.add_mem _ h3 h3',
    bqK_congr (bqK_add h4 h4') fun x _ => ?_, fun x hx => ?_⟩
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h5 x hx, h5' x hx]
    ring

theorem certRel_smul {f : (∀ i, G i) → ZMod p} (a : ZMod p)
    (h : CertRel S P A JN φN Jc gc s q K f) : CertRel S P A JN φN Jc gc s q K (a • f) := by
  obtain ⟨Tσ, κ, θ₁, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun σ => a • Tσ σ, a • κ, a • θ₁, fun σ hσ => Gen14.fo_smul a (h1 σ hσ),
    Submodule.smul_mem _ _ h2, Submodule.smul_mem _ _ h3,
    bqK_congr (bqK_smul a h4) fun x _ => ?_, fun x hx => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [h5 x hx, mul_add, mul_add, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun σ _ => by ring

/-- Relation (1) for a product of moving forms. -/
theorem cert_gen (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P) (hA : A ∈ P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    (u : Finset (Fin d) → (∀ i, G i) → ZMod p) (c : (∀ i, G i) → ZMod p)
    (hu : ∀ X ∈ P, IsFormOn p X (u X) ∧ u X ∈ Gen14.Idl Jc gc act X K)
    (hc : IsFormOn p (rest P) c) :
    CertRel S P A JN φN Jc gc s q K (fun x => (∏ X ∈ P, u X x) * c x) := by
  classical
  have hex : ∀ X, ∃ ψ : θ → (∀ i, G i) → ZMod p, X ∈ P →
      ((∀ k ∈ act, Jc k ⊆ X → IsFormOn p (X \ Jc k) (ψ k)) ∧
        ∀ x, InBox K x → u X x = part Jc gc s ψ X x + part Jc gc q ψ X x) := by
    intro X
    by_cases hX : X ∈ P
    · obtain ⟨ψ, h1, h2⟩ := idl_split hsys.hact hsys.hdis (hu X hX).2
      exact ⟨ψ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hX⟩
  choose ψ hψ using hex
  set sX : Finset (Fin d) → (∀ i, G i) → ZMod p := fun X => part Jc gc s (ψ X) X with hsX
  set qX : Finset (Fin d) → (∀ i, G i) → ZMod p := fun X => part Jc gc q (ψ X) X with hqX
  have hsm : ∀ X ∈ P, sX X ∈ UNsp JN φN X := fun X hX => sPart_mem hsys hPt hX (hψ X hX).1
  have hqm : ∀ X ∈ P, qX X ∈ lowSp S JN φN X := fun X hX => qPart_mem hsys hPt hX (hψ X hX).1
  obtain ⟨κ, θ₁, hκ, hθ, hid⟩ := kt_decomp hsys.hN hPt hA hup sX qX hsm hqm hc
  set Tσ : Finset θ → (∀ i, G i) → ZMod p := fun σ x => (∏ k ∈ σ, ψ (Jc k) k x) * c x with hT
  have hmain : ∀ x, (∏ X ∈ P, sX X x) * c x =
      ∑ σ ∈ selOf Jc s P, (∏ k ∈ σ, gc k x) * Tσ σ x := by
    intro x
    have h1 : ∀ X ∈ P, sX X x =
        ∑ k ∈ s.filter (fun k => Jc k = X), gc k x * ψ (Jc k) k x := by
      intro X hX
      show ∑ k ∈ s.filter (fun k => Jc k ⊆ X), gc k x * ψ X k x = _
      have e : s.filter (fun k => Jc k ⊆ X) = s.filter (fun k => Jc k = X) := by
        ext k
        simp only [Finset.mem_filter]
        exact Iff.intro (fun h => ⟨h.1, s_eq hsys hPt hX h.1 h.2⟩) (fun h => ⟨h.1, h.2.le⟩)
      rw [e]
      exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    rw [Finset.prod_congr rfl h1, prod_sum_selOf Jc s P (fun k => gc k x * ψ (Jc k) k x),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    show _ = (∏ k ∈ σ, gc k x) * ((∏ k ∈ σ, ψ (Jc k) k x) * c x)
    rw [Finset.prod_mul_distrib, mul_assoc]
  have hK : ∀ x, InBox K x →
      (∏ X ∈ P, u X x) * c x = (∏ X ∈ P, sX X x) * c x + κ x + θ₁ x := by
    intro x hx
    have h1 : ∏ X ∈ P, u X x = ∏ X ∈ P, (sX X x + qX X x) :=
      Finset.prod_congr rfl fun X hX => (hψ X hX).2 x hx
    have h2 := congrFun hid x
    simp only [Pi.mul_apply, Pi.add_apply, Finset.prod_apply] at h2
    rw [h1, h2]
  have hbq := bq_prod (Jc := Jc) (gc := gc) (q := q) (K := K) P u sX qX hPt.2.2
    (fun X hX => (hu X hX).1)
    (fun X hX => part_form (fun k hk => hsys.hform k ((hsys.hact k).2 (Or.inl hk)))
      (fun k hk => (hψ X hX).1 k ((hsys.hact k).2 (Or.inl hk))))
    (fun X hX r hr => part_bq (fun k hk => (hψ X hX).1 k ((hsys.hact k).2 (Or.inr hk))) hr)
    (fun X hX x hx => (hψ X hX).2 x hx) c hc
  refine ⟨Tσ, κ, θ₁, fun σ hσ => ?_, hκ, hθ, bqK_congr hbq fun x _ => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, -, -⟩ := mem_selOf.1 hσ
    have hΨ : ∀ k ∈ σ, IsFormOn p ∅ (ψ (Jc k) k) := fun k hk => by
      have hks := h1 hk
      have := (hψ (Jc k) (hsys.hs k hks).1).1 k ((hsys.hact k).2 (Or.inl hks)) subset_rfl
      rwa [Finset.sdiff_self] at this
    exact Gen14.fo_mul (Finset.disjoint_empty_left _) (Finset.empty_union _)
      (fo_prod_empty hΨ) hc
  · simp only [Pi.sub_apply, Pi.mul_apply, Finset.prod_apply]
    rw [hmain]
  · beta_reduce
    rw [hK x hx, hmain]

/-- **Relation (1)** for the moving terms of type `P`. -/
theorem cert_mov (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P) (hA : A ∈ P)
    (hup : ∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live)
    (U : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p))
    (hU : ∀ X ∈ P, ∀ u ∈ U X, IsFormOn p X u ∧ u ∈ Gen14.Idl Jc gc act X K)
    {f : (∀ i, G i) → ZMod p} (hf : f ∈ movSpan p P U) :
    CertRel S P A JN φN Jc gc s q K f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, c, hu, hc, rfl⟩ := hf
    exact cert_gen hsys hPt hA hup u c (fun X hX => hU X hX _ (hu X hX)) hc
  | zero => exact certRel_zero
  | add f g _ _ hf hg => exact certRel_add hf hg
  | smul a f _ hf => exact certRel_smul a hf

/-- Relation (2) for a product of moving forms of a type `P'` with `¬ P' ⊴ P`. -/
theorem other_gen (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P)
    {P' : Finset (Finset (Fin d))} (hP' : IsType d P') (hns : ¬ Shrinks P' P)
    (u : Finset (Fin d) → (∀ i, G i) → ZMod p) (c : (∀ i, G i) → ZMod p)
    (hu : ∀ X ∈ P', IsFormOn p X (u X) ∧ u X ∈ Gen14.Idl Jc gc act X K)
    (hc : IsFormOn p (rest P') c) :
    BqK Jc gc q K (fun x => (∏ X ∈ P', u X x) * c x) := by
  classical
  have hex : ∀ X, ∃ ψ : θ → (∀ i, G i) → ZMod p, X ∈ P' →
      ((∀ k ∈ act, Jc k ⊆ X → IsFormOn p (X \ Jc k) (ψ k)) ∧
        ∀ x, InBox K x → u X x = part Jc gc s ψ X x + part Jc gc q ψ X x) := by
    intro X
    by_cases hX : X ∈ P'
    · obtain ⟨ψ, h1, h2⟩ := idl_split hsys.hact hsys.hdis (hu X hX).2
      exact ⟨ψ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hX⟩
  choose ψ hψ using hex
  set sX : Finset (Fin d) → (∀ i, G i) → ZMod p := fun X => part Jc gc s (ψ X) X with hsX
  set qX : Finset (Fin d) → (∀ i, G i) → ZMod p := fun X => part Jc gc q (ψ X) X with hqX
  have hbq := bq_prod (Jc := Jc) (gc := gc) (q := q) (K := K) P' u sX qX hP'.2.2
    (fun X hX => (hu X hX).1)
    (fun X hX => part_form (fun k hk => hsys.hform k ((hsys.hact k).2 (Or.inl hk)))
      (fun k hk => (hψ X hX).1 k ((hsys.hact k).2 (Or.inl hk))))
    (fun X hX r hr => part_bq (fun k hk => (hψ X hX).1 k ((hsys.hact k).2 (Or.inr hk))) hr)
    (fun X hX x hx => (hψ X hX).2 x hx) c hc
  obtain ⟨X₁, hX₁, hemp⟩ : ∃ X₁ ∈ P', s.filter (fun k => Jc k ⊆ X₁) = ∅ := by
    by_contra h
    push_neg at h
    apply hns
    have hex : ∀ X, ∃ Y : Finset (Fin d), X ∈ P' → (Y ∈ P ∧ Y ⊆ X ∧ Y.Nonempty) := by
      intro X
      by_cases hX : X ∈ P'
      · obtain ⟨k, hk⟩ := h X hX
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
        have h3 := (hsys.hs k h1).1
        exact ⟨Jc k, fun _ => ⟨h3, h2,
          Finset.card_pos.1 (by have := (hPt.2.1 _ h3).1; omega)⟩⟩
      · exact ⟨∅, fun h => absurd h hX⟩
    choose ι hι using hex
    refine ⟨ι, fun X hX X' hX' e => ?_, fun X hX => ⟨(hι X hX).1, (hι X hX).2.1⟩⟩
    by_contra hne
    obtain ⟨i, hi⟩ := (hι X hX).2.2
    exact Finset.disjoint_left.1 (hP'.2.2 hX hX' hne) ((hι X hX).2.1 hi)
      ((hι X' hX').2.1 (e ▸ hi))
  refine bqK_congr hbq fun x _ => ?_
  have h0 : sX X₁ x = 0 := by
    show ∑ k ∈ s.filter (fun k => Jc k ⊆ X₁), gc k x * ψ X₁ k x = 0
    rw [hemp, Finset.sum_empty]
  simp only [Pi.sub_apply, Pi.mul_apply, Finset.prod_apply]
  have hz : ∏ X ∈ P', sX X x = 0 := Finset.prod_eq_zero hX₁ h0
  rw [hz]
  ring

/-- **Relation (2)**: the moving terms of a type `P'` with `¬ P' ⊴ P` lie in `(B_q)`. -/
theorem other_mov (hsys : Sys S P JN φN Jc gc act s q) (hPt : IsType d P)
    {P' : Finset (Finset (Fin d))} (hP' : IsType d P') (hns : ¬ Shrinks P' P)
    (U : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p))
    (hU : ∀ X ∈ P', ∀ u ∈ U X, IsFormOn p X u ∧ u ∈ Gen14.Idl Jc gc act X K)
    {f : (∀ i, G i) → ZMod p} (hf : f ∈ movSpan p P' U) : BqK Jc gc q K f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, c, hu, hc, rfl⟩ := hf
    exact other_gen hsys hPt hP' hns u c (fun X hX => hU X hX _ (hu X hX)) hc
  | zero => exact bqK_zero
  | add f g _ _ hf hg => exact bqK_add hf hg
  | smul a f _ hf => exact bqK_smul a hf

end Rel

end RestrictedKAP.PIT.Gen.Cert
