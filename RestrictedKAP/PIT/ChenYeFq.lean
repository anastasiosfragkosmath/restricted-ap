module

public import RestrictedKAP.PIT.ChenYeSmall

/-!
# Chen-Ye over a general finite field: first pieces

Plan (see the report in the commit message of this file's author): the large-field statement
`ChenYe.Small.LargeFieldStmt` needs Milicevic's dense-variety theorem (`LowCodim.weakinverse`) over an
arbitrary finite field `E` (it cannot be obtained from the `ZMod p` version by restriction of scalars:
that loses the factor `[E : F_p]`, unbounded in `LargeFieldStmt`, and produces `F_p`-forms, not `E`-forms).
Here we set up the `E`-versions of the vocabulary of `RestrictedAPInverse.LowCodim`
(`zeroOf`, `IsFormSet`, `IsSys`, `WeakInv`) and prove the fibre lemma and the base case
`weakinverse_base_caseE : WeakInvE 1 1` (arity one, `K(1) = 1`), with `log_p` replaced by `log_{|E|}`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

universe u v w

namespace RestrictedKAP.PIT.ChenYe.Fq

open RestrictedAPInverse Finset
open scoped BigOperators Classical
open RestrictedKAP.PIT.ChenYe.Small

section Defs

variable (E : Type*) [Field E] {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

/-- The common zero set of a set of `E`-valued functions. -/
def zeroOfE (Φ : Set ((∀ i, G i) → E)) : Set (∀ i, G i) := {x | ∀ f ∈ Φ, f x = 0}

variable {E}

lemma mem_zeroOfE {Φ : Set ((∀ i, G i) → E)} {x : ∀ i, G i} : x ∈ zeroOfE E Φ ↔ ∀ f ∈ Φ, f x = 0 :=
  Iff.rfl

lemma zeroOfE_anti {Φ Ψ : Set ((∀ i, G i) → E)} (h : Φ ⊆ Ψ) : zeroOfE E Ψ ⊆ zeroOfE E Φ :=
  fun _ hx f hf => hx f (h hf)

variable (E) in
/-- A finite set of `E`-forms on subsets of `S`. -/
def IsFormSetE (S : Finset ι) (Φ : Set ((∀ i, G i) → E)) : Prop :=
  Φ.Finite ∧ ∀ f ∈ Φ, ∃ I ⊆ S, IsFormOnE E I f

variable (E) in
/-- A system: a finite set of `E`-forms, each on a nonempty subset of `S`. -/
def IsSysE (S : Finset ι) (Φ : Set ((∀ i, G i) → E)) : Prop :=
  Φ.Finite ∧ ∀ f ∈ Φ, ∃ I ⊆ S, I.Nonempty ∧ IsFormOnE E I f

lemma IsSysE.isFormSetE {S : Finset ι} {Φ : Set ((∀ i, G i) → E)} (h : IsSysE E S Φ) :
    IsFormSetE E S Φ :=
  ⟨h.1, fun f hf => by obtain ⟨I, hI, -, hf⟩ := h.2 f hf; exact ⟨I, hI, hf⟩⟩

lemma IsSysE.union {S : Finset ι} {Φ Ψ : Set ((∀ i, G i) → E)} (h : IsSysE E S Φ)
    (h' : IsSysE E S Ψ) : IsSysE E S (Φ ∪ Ψ) :=
  ⟨h.1.union h'.1, fun f hf => hf.elim (h.2 f) (h'.2 f)⟩

section FormLemmas

variable {I : Finset ι} {f : (∀ i, G i) → E}

lemma isFormOnE_map_update_zero (hf : IsFormOnE E I f) {i : ι} (hi : i ∈ I) (x : ∀ j, G j) :
    f (Function.update x i 0) = 0 := by
  have h := hf.2.2 i hi x 0 0
  simpa using h

/-- A form on `I` does not see a coordinate outside `I`. -/
lemma isFormOnE_update_of_notMem (hf : IsFormOnE E I f) {i : ι} (hi : i ∉ I) (x : ∀ j, G j) (c : G i) :
    f (Function.update x i c) = f x :=
  hf.1 _ _ fun j hj => by
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [Function.update_of_ne this]

end FormLemmas

lemma IsSysE.zero_mem {S : Finset ι} {Φ : Set ((∀ i, G i) → E)} (h : IsSysE E S Φ) :
    (0 : ∀ i, G i) ∈ zeroOfE E Φ := by
  intro f hf
  obtain ⟨I, -, ⟨i, hi⟩, hf⟩ := h.2 f hf
  have h0 := isFormOnE_map_update_zero hf hi (0 : ∀ i, G i)
  have e : Function.update (0 : ∀ i, G i) i (0 : G i) = 0 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rwa [e] at h0

end Defs

section Fibres

variable {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

/-- The fibre of the variety of a finite set of `E`-forms at a point of the variety is an `E`-subspace
of codimension at most `|Φ|` (the kernel of an `E`-linear map to `E^Φ`). -/
lemma exists_fibre_submodule [∀ i, Module.Finite E (G i)] {Φ : Set ((∀ i, G i) → E)}
    (hfin : Φ.Finite) (hΦ : ∀ f ∈ Φ, ∃ I, IsFormOnE E I f) {x : ∀ i, G i} (hx : x ∈ zeroOfE E Φ)
    (i : ι) :
    ∃ H : Submodule E (G i), (∀ z, z ∈ H ↔ Function.update x i z ∈ zeroOfE E Φ) ∧
      Module.finrank E (G i ⧸ H) ≤ Φ.ncard := by
  have : Fintype Φ := hfin.fintype
  let h : G i →ₗ[E] (Φ → E) :=
    { toFun := fun z f => f.1 (Function.update x i z)
      map_add' := fun a b => by
        funext f
        obtain ⟨I, hI⟩ := hΦ f.1 f.2
        by_cases hi : i ∈ I
        · exact hI.2.1 i hi x a b
        · have hf0 : f.1 x = 0 := hx f.1 f.2
          show f.1 (Function.update x i (a + b)) = f.1 (Function.update x i a) +
            f.1 (Function.update x i b)
          rw [isFormOnE_update_of_notMem hI hi, isFormOnE_update_of_notMem hI hi, isFormOnE_update_of_notMem hI hi, hf0, add_zero]
      map_smul' := fun c a => by
        funext f
        obtain ⟨I, hI⟩ := hΦ f.1 f.2
        by_cases hi : i ∈ I
        · exact hI.2.2 i hi x c a
        · have hf0 : f.1 x = 0 := hx f.1 f.2
          show f.1 (Function.update x i (c • a)) = c * f.1 (Function.update x i a)
          rw [isFormOnE_update_of_notMem hI hi, isFormOnE_update_of_notMem hI hi, hf0, mul_zero] }
  refine ⟨LinearMap.ker h, fun z => ?_, ?_⟩
  · simp only [LinearMap.mem_ker, mem_zeroOfE]
    constructor
    · intro hz f hf; exact congrFun hz ⟨f, hf⟩
    · intro hz; funext f; exact hz f.1 f.2
  · have e := (h.quotKerEquivRange).finrank_eq
    rw [e]
    calc Module.finrank E h.range ≤ Module.finrank E (Φ → E) := Submodule.finrank_le _
      _ = Φ.ncard := by
          rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]; rfl

end Fibres

section WeakInv

/-- **Milicevic's theorem `weakinverse` for arity `n` with constant `K`, over an arbitrary finite
field `E`** (the `E`-version of `LowCodim.WeakInv`): `log_p` becomes `log_{|E|}`. -/
def WeakInvE (ι : Type v) [DecidableEq ι] [Fintype ι] (K n : ℕ) : Prop :=
  ∀ (E : Type w) [Field E] [Fintype E] (G : ι → Type u) [∀ i, AddCommGroup (G i)]
    [∀ i, Module E (G i)] [∀ i, Fintype (G i)] (S : Finset ι), S.card = n →
    ∀ (x₀ : ∀ i, G i) (Ψ : Set ((∀ i, G i) → E)), IsFormSetE E S Ψ → ∀ c : ℝ, 0 < c →
    c * (Rank.slab S x₀).card ≤ ((Rank.slab S x₀).filter (· ∈ zeroOfE E Ψ)).card →
    ∃ Φ : Set ((∀ i, G i) → E), IsSysE E S Φ ∧
      (Φ.ncard : ℝ) ≤ K * (Real.logb (Fintype.card E) c⁻¹ + 1) ∧ zeroOfE E Φ ⊆ zeroOfE E Ψ

variable {ι : Type v} [DecidableEq ι] [Fintype ι]

/-- **Base case** (arity one, `K(1) = 1`) of `weakinverse` over a finite field `E`. -/
theorem weakinverse_base_caseE : WeakInvE.{u, v, w} ι 1 1 := by
  intro E _ _ G _ _ _ S hS x₀ Ψ hΨ c hc hV
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
  have hq1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
  have hΨ' : ∀ f ∈ Ψ, ∃ I, IsFormOnE E I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  have hΩ : (Rank.slab {i} x₀).card = Fintype.card (G i) := by
    have := Rank.card_slab_split (J := {i}) x₀ (j := i) (Finset.mem_singleton_self _)
    rw [Finset.erase_singleton] at this
    have h1 : (Rank.slab (∅ : Finset ι) x₀) = {x₀} := by
      ext y
      simp only [Rank.mem_slab, Finset.notMem_empty, not_false_eq_true, forall_const,
        Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    rw [h1] at this
    simpa using this
  have hΩpos : (0 : ℝ) < (Rank.slab {i} x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hfpos : 0 < ((Rank.slab {i} x₀).filter (· ∈ zeroOfE E Ψ)).card := by
    have : (0 : ℝ) < (((Rank.slab {i} x₀).filter (· ∈ zeroOfE E Ψ)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hV
    exact_mod_cast this
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hfpos
  rw [Finset.mem_filter] at hv
  have : ∀ j, Module.Finite E (G j) := fun _ => Module.Finite.of_finite
  obtain ⟨Hm, hHmem, -⟩ := exists_fibre_submodule hΨ.1 hΨ' hv.2 i
  have hagree : ∀ f ∈ Ψ, ∀ w : ∀ i, G i, f w = f (Function.update v i (w i)) := by
    intro f hf w
    obtain ⟨I, hI, hfI⟩ := hΨ.2 f hf
    refine hfI.1 w _ fun j hj => ?_
    have : j = i := by simpa using hI hj
    subst this
    simp
  have hVeq : ∀ w : ∀ i, G i, w ∈ zeroOfE E Ψ ↔ w i ∈ Hm := by
    intro w
    rw [hHmem]
    constructor
    · intro hw f hf
      rw [← hagree f hf w]; exact hw f hf
    · intro hw f hf
      rw [hagree f hf w]; exact hw f hf
  have hHcard : c * Fintype.card (G i) ≤ (Nat.card Hm : ℝ) := by
    have h1 : ((Rank.slab {i} x₀).filter (· ∈ zeroOfE E Ψ)).card ≤
        (Finset.univ.filter fun z => z ∈ Hm).card := by
      refine Finset.card_le_card_of_injOn (fun w => w i) ?_ ?_
      · intro w hw
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at hw ⊢
        exact ⟨Finset.mem_univ _, (hVeq w).1 hw.2⟩
      · intro w hw w' hw' hww
        have h1 := Rank.mem_slab.1 (Finset.mem_filter.1 hw).1
        have h2 := Rank.mem_slab.1 (Finset.mem_filter.1 hw').1
        funext j
        by_cases hj : j = i
        · subst hj; exact hww
        · rw [h1 j (by simpa using hj), h2 j (by simpa using hj)]
    have h2 : (Finset.univ.filter fun z => z ∈ Hm).card = Nat.card Hm := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h2] at h1
    rw [hΩ] at hV
    exact hV.trans (by exact_mod_cast h1)
  let R : ℕ := Module.finrank E (G i ⧸ Hm)
  let φ : G i →ₗ[E] (Fin R → E) :=
    ((Module.finBasis E (G i ⧸ Hm)).equivFun : (G i ⧸ Hm) →ₗ[E] (Fin R → E)).comp Hm.mkQ
  let form : Fin R → (∀ i, G i) → E := fun m w => φ (w i) m
  have hform : ∀ m, IsFormOnE E {i} (form m) := by
    intro m
    refine ⟨fun x y h => ?_, fun j hj x a b => ?_, fun j hj x c a => ?_⟩
    · simp only [form, h i (Finset.mem_singleton_self i)]
    · have : j = i := by simpa using hj
      subst this
      simp [form, map_add]
    · have : j = i := by simpa using hj
      subst this
      simp [form, map_smul]
  refine ⟨Set.range form, ⟨Set.finite_range _, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨{i}, le_rfl, Finset.singleton_nonempty i, hform m⟩
  · have hcard : (Set.range form).ncard ≤ R := by
      have := Set.ncard_image_le (s := (Set.univ : Set (Fin R))) (f := form) Set.finite_univ
      rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact this
    have hrk := Submodule.finrank_quotient_add_finrank Hm
    have hNG : Fintype.card (G i) = Fintype.card E ^ Module.finrank E (G i) :=
      Module.card_eq_pow_finrank (K := E) (V := G i)
    have hNH : Nat.card Hm = Fintype.card E ^ Module.finrank E Hm := by
      rw [Module.natCard_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
    have hpow : c * (Fintype.card E : ℝ) ^ (R + Module.finrank E Hm) ≤
        (Fintype.card E : ℝ) ^ Module.finrank E Hm := by
      have := hHcard
      rw [hNG, hNH] at this
      push_cast at this
      have hrk' : R + Module.finrank E Hm = Module.finrank E (G i) := hrk
      rw [hrk']
      exact this
    have hpR : (Fintype.card E : ℝ) ^ R ≤ c⁻¹ := by
      rw [pow_add] at hpow
      have hpM : (0 : ℝ) < (Fintype.card E : ℝ) ^ Module.finrank E Hm := by positivity
      have : c * (Fintype.card E : ℝ) ^ R ≤ 1 := by
        have h2 : c * (Fintype.card E : ℝ) ^ R * (Fintype.card E : ℝ) ^ Module.finrank E Hm ≤
            1 * (Fintype.card E : ℝ) ^ Module.finrank E Hm := by nlinarith
        exact le_of_mul_le_mul_right h2 hpM
      calc (Fintype.card E : ℝ) ^ R = c⁻¹ * (c * (Fintype.card E : ℝ) ^ R) := by field_simp
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)
        _ = c⁻¹ := mul_one _
    have hlogb : (R : ℝ) ≤ Real.logb (Fintype.card E) c⁻¹ := by
      have h1 := Real.logb_le_logb_of_le hq1 (by positivity) hpR
      rwa [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at h1
    calc ((Set.range form).ncard : ℝ) ≤ R := by exact_mod_cast hcard
      _ ≤ ((1 : ℕ) : ℝ) * (Real.logb (Fintype.card E) c⁻¹ + 1) := by push_cast; linarith
  · intro w hw
    rw [hVeq]
    have h0 : φ (w i) = 0 := funext fun m => hw (form m) ⟨m, rfl⟩
    have h1 : Hm.mkQ (w i) = 0 := by
      have : ((Module.finBasis E (G i ⧸ Hm)).equivFun : (G i ⧸ Hm) →ₗ[E] (Fin R → E))
          (Hm.mkQ (w i)) = 0 := h0
      exact (LinearEquiv.map_eq_zero_iff _).1 this
    exact (Submodule.Quotient.mk_eq_zero Hm).1 h1

end WeakInv

end RestrictedKAP.PIT.ChenYe.Fq
