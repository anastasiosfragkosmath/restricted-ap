module

public import RestrictedAPInverse.LowCodim.Basic

/-!
# [LukaLowCodim] Theorem `weakinverse`: the two claims of the inductive step

The claims about the fibres of `Ṽ` (L248) and `A = V` (L250-L252)
(`arXiv:2512.14529v1/ml-vars.tex`).

* `claim_tilde_V_fibres`: let `T` be a set of forms (the forms of the varieties `W^{(j)}`), `U^{(i)}` the forms of `T` that
  do not depend on `x_i` (L248: "zero sets of all multilinear forms that do not depend on variable `x_i` that appear in the
  definition of some `W^{(j)}`"), `Ṽ = V ∩ zeroOf T`. For `x ∈ zeroOf U^{(i)}` the fibre `Ṽ_x` is the intersection of the
  subspace `V_x`, of density at least `d`, with the subspace cut out by the (at most `|T|`) forms of `T` that depend
  on `x_i`; hence `|Ṽ_x| ≥ d p^{-|T|} |G_i|`. (The source intersects with `k` subspaces `U^{(j)}_x` of codimension
  `(k+1)r`; the union of the forms of all `U^{(j)}` is contained in `T`, which gives the smaller loss `p^{-|T|}`.)
* `claim_A_equals_V`: if `Ṽ ⊆ Ã` are varieties, every point of `Ã` has fibres of `Ṽ` of density at least `d` in every
  direction `i ∈ S`, and `|Ã ∖ Ṽ| < d^{|S|}|G_S|`, then `Ã = Ṽ` on `G_S`. The printed induction on `i ∈ [0, k+1]`
  over the coordinates `1, …, k+1` is an induction on the finite set `T ⊆ S` of coordinates already freed.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RestrictedAPInverse.LowCodim

section Subgroups

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The intersection of two subgroups of densities at least `d₁`, `d₂` has density at least `d₁ d₂`. -/
lemma density_inf (H₁ H₂ : AddSubgroup A) {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hH₁ : d₁ * Fintype.card A ≤ Nat.card H₁) (hH₂ : d₂ * Fintype.card A ≤ Nat.card H₂) :
    d₁ * d₂ * Fintype.card A ≤ Nat.card (H₁ ⊓ H₂ : AddSubgroup A) := by
  have hN : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hidx : ∀ (H : AddSubgroup A) (d : ℝ), 0 < d → d * Fintype.card A ≤ Nat.card H →
      (H.index : ℝ) ≤ 1 / d := by
    intro H d hd h
    have h1 := card_mul_index_real H
    rw [le_div_iff₀ hd]
    have hi0 : (0 : ℝ) ≤ H.index := Nat.cast_nonneg _
    have : (H.index : ℝ) * d * Fintype.card A ≤ 1 * Fintype.card A := by nlinarith
    exact le_of_mul_le_mul_right this hN
  have hI : ((H₁ ⊓ H₂).index : ℝ) ≤ 1 / d₁ * (1 / d₂) := by
    calc ((H₁ ⊓ H₂).index : ℝ) ≤ ((H₁.index * H₂.index : ℕ) : ℝ) := by exact_mod_cast AddSubgroup.index_inf_le
      _ = (H₁.index : ℝ) * H₂.index := by push_cast; rfl
      _ ≤ 1 / d₁ * (1 / d₂) :=
          mul_le_mul (hidx H₁ d₁ h₁ hH₁) (hidx H₂ d₂ h₂ hH₂) (Nat.cast_nonneg _) (by positivity)
  have h1 := card_mul_index_real (H₁ ⊓ H₂)
  have hc : (0 : ℝ) ≤ Nat.card (H₁ ⊓ H₂ : AddSubgroup A) := Nat.cast_nonneg _
  have : d₁ * d₂ * ((H₁ ⊓ H₂).index : ℝ) ≤ 1 := by
    calc d₁ * d₂ * ((H₁ ⊓ H₂).index : ℝ) ≤ d₁ * d₂ * (1 / d₁ * (1 / d₂)) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 1 := by field_simp
  calc d₁ * d₂ * Fintype.card A = d₁ * d₂ * ((Nat.card (H₁ ⊓ H₂ : AddSubgroup A) : ℝ) * (H₁ ⊓ H₂).index) := by
        rw [h1]
    _ = (Nat.card (H₁ ⊓ H₂ : AddSubgroup A) : ℝ) * (d₁ * d₂ * (H₁ ⊓ H₂).index) := by ring
    _ ≤ (Nat.card (H₁ ⊓ H₂ : AddSubgroup A) : ℝ) * 1 := mul_le_mul_of_nonneg_left this hc
    _ = _ := mul_one _

end Subgroups

section Fibres

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- The fibre of the variety of a finite set of forms in the direction `i` at `x`, when the forms are additive in the
`i`-th coordinate at `x` (this is automatic for the forms depending on `i`, and holds for the forms independent of `i`
when they vanish at `x`), is a subgroup of index at most `p^{|Φ|}`. -/
lemma exists_fibre_subgroup_of_additive {Φ : Set ((∀ i, G i) → ZMod p)} (hfin : Φ.Finite) (i : ι)
    (x : ∀ i, G i) (hadd : ∀ f ∈ Φ, ∀ a b : G i,
      f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)) :
    ∃ H : AddSubgroup (G i), (∀ z, z ∈ H ↔ Function.update x i z ∈ zeroOf Φ) ∧ H.index ≤ p ^ Φ.ncard := by
  haveI : Fintype Φ := hfin.fintype
  let h : G i →+ (Φ → ZMod p) := AddMonoidHom.mk' (fun z f => f.1 (Function.update x i z)) (by
    intro a b
    funext f
    exact hadd f.1 f.2 a b)
  refine ⟨h.ker, fun z => ?_, ?_⟩
  · simp only [AddMonoidHom.mem_ker, mem_zeroOf]
    constructor
    · intro hz f hf; exact congrFun hz ⟨f, hf⟩
    · intro hz; funext f; exact hz f.1 f.2
  · rw [AddSubgroup.index_ker]
    calc Nat.card h.range ≤ Nat.card (Φ → ZMod p) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = p ^ Φ.ncard := by
          rw [Nat.card_fun, Nat.card_zmod]; rfl

open Classical in
/-- **Fibres of `Ṽ`** ([LukaLowCodim] L248). Let `V = zeroOf Ψ`, `T` a finite set of forms
and `x` a point at which every form of `T` that does not depend on `x_i` vanishes (i.e. `x ∈ U^{(i)}`). If `|V_x| ≥
d|G_i|` then the fibre of `Ṽ = V ∩ zeroOf T = zeroOf (Ψ ∪ T)` satisfies `|Ṽ_x| ≥ d p^{-|T|}|G_i|`. -/
theorem claim_tilde_V_fibres (i : ι) {Ψ T : Set ((∀ i, G i) → ZMod p)} (hΨ : Ψ.Finite) (hT : T.Finite)
    (hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOn p I f) (hTf : ∀ f ∈ T, ∃ I, IsFormOn p I f) {x : ∀ i, G i}
    (hx : ∀ f ∈ T, (∀ (y : ∀ i, G i) (a : G i), f (Function.update y i a) = f y) → f x = 0) {d : ℝ} (hd : 0 < d)
    (hfib : d * Fintype.card (G i) ≤ ((fibre i (zeroOf Ψ) x).card : ℝ)) :
    d * ((p : ℝ) ^ T.ncard)⁻¹ * Fintype.card (G i) ≤ ((fibre i (zeroOf (Ψ ∪ T)) x).card : ℝ) := by
  have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hg : (0 : ℝ) < Fintype.card (G i) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (fibre i (zeroOf Ψ) x).card := by
    have : (0 : ℝ) < ((fibre i (zeroOf Ψ) x).card : ℝ) := lt_of_lt_of_le (by positivity) hfib
    exact_mod_cast this
  obtain ⟨z0, hz0⟩ := Finset.card_pos.1 hpos
  rw [mem_fibre] at hz0
  obtain ⟨H₁, hH₁, -⟩ := exists_fibre_subgroup hΨ hΨf hz0 i
  have hH₁' : ∀ z, z ∈ H₁ ↔ z ∈ fibre i (zeroOf Ψ) x := fun z => by
    rw [hH₁, mem_fibre, Function.update_idem]
  obtain ⟨H₂, hH₂, hidx⟩ := exists_fibre_subgroup_of_additive hT i x (by
    intro f hf a b
    obtain ⟨I, hI⟩ := hTf f hf
    by_cases hi : i ∈ I
    · exact hI.2 i hi x a b
    · have e := fun c : G i => Rank.isFormOn_update_notMem hI hi x c
      have h0 : f x = 0 := hx f hf (fun y a => Rank.isFormOn_update_notMem hI hi y a)
      rw [e, e, e, h0, add_zero])
  have hc₁ : d * Fintype.card (G i) ≤ (Nat.card H₁ : ℝ) := by
    rw [← card_finset_eq_of_mem_iff hH₁']; exact hfib
  have hc₂ : ((p : ℝ) ^ T.ncard)⁻¹ * Fintype.card (G i) ≤ (Nat.card H₂ : ℝ) := by
    have h1 := card_mul_index_real H₂
    have hidx' : (H₂.index : ℝ) ≤ (p : ℝ) ^ T.ncard := by exact_mod_cast hidx
    have hHc : (0 : ℝ) ≤ Nat.card H₂ := Nat.cast_nonneg _
    rw [inv_mul_le_iff₀ (by positivity), ← h1]
    exact (mul_le_mul_of_nonneg_left hidx' hHc).trans (le_of_eq (mul_comm _ _))
  have hint := density_inf H₁ H₂ hd (by positivity) hc₁ hc₂
  have hsub : (Finset.univ.filter fun z => z ∈ (H₁ ⊓ H₂ : AddSubgroup (G i))) ⊆ fibre i (zeroOf (Ψ ∪ T)) x := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have h1 : z ∈ H₁ := hz.2.1
    have h2 : z ∈ H₂ := hz.2.2
    rw [mem_fibre, zeroOf_union]
    exact ⟨mem_fibre.1 ((hH₁' z).1 h1), (hH₂ z).1 h2⟩
  have hle : Nat.card (H₁ ⊓ H₂ : AddSubgroup (G i)) ≤ (fibre i (zeroOf (Ψ ∪ T)) x).card := by
    rw [← card_filter_mem]
    exact Finset.card_le_card hsub
  exact hint.trans (by exact_mod_cast hle)

/-- A proper subvariety has a fibre at most half as large (the fibres are subgroups). -/
lemma fibre_two_le (i : ι) {Ψ Φ' : Set ((∀ i, G i) → ZMod p)} (hΨ : Ψ.Finite) (hΦ' : Φ'.Finite)
    (hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOn p I f) (hΦ'f : ∀ f ∈ Φ', ∃ I, IsFormOn p I f)
    (hsub : zeroOf Ψ ⊆ zeroOf Φ') {y : ∀ i, G i} (hyA : y ∈ zeroOf Φ') (hyV : y ∉ zeroOf Ψ)
    (hne : (fibre i (zeroOf Ψ) y).Nonempty) :
    2 * (fibre i (zeroOf Ψ) y).card ≤ (fibre i (zeroOf Φ') y).card := by
  obtain ⟨z0, hz0⟩ := hne
  rw [mem_fibre] at hz0
  obtain ⟨HV, hHV, -⟩ := exists_fibre_subgroup hΨ hΨf hz0 i
  obtain ⟨HA, hHA, -⟩ := exists_fibre_subgroup hΦ' hΦ'f hyA i
  have hHV' : ∀ z, z ∈ HV ↔ z ∈ fibre i (zeroOf Ψ) y := fun z => by
    rw [hHV, mem_fibre, Function.update_idem]
  have hHA' : ∀ z, z ∈ HA ↔ z ∈ fibre i (zeroOf Φ') y := fun z => by rw [hHA, mem_fibre]
  have hz0' : z0 ∈ fibre i (zeroOf Ψ) y := mem_fibre.2 hz0
  have hle : HV ≤ HA := fun z hz => (hHA' z).2 (mem_fibre.2 (hsub (mem_fibre.1 ((hHV' z).1 hz))))
  have hdvd := AddSubgroup.card_dvd_of_le hle
  have c1 := card_finset_eq_of_mem_iff hHV'
  have c2 := card_finset_eq_of_mem_iff hHA'
  have hyi : y i ∈ fibre i (zeroOf Φ') y := by rw [mem_fibre, Function.update_eq_self]; exact hyA
  have hyi' : y i ∉ fibre i (zeroOf Ψ) y := by rw [mem_fibre, Function.update_eq_self]; exact hyV
  have hsub' : fibre i (zeroOf Ψ) y ⊆ fibre i (zeroOf Φ') y := fun z hz =>
    mem_fibre.2 (hsub (mem_fibre.1 hz))
  have hss : fibre i (zeroOf Ψ) y ⊂ fibre i (zeroOf Φ') y :=
    (Finset.ssubset_iff_of_subset hsub').2 ⟨y i, hyi, hyi'⟩
  have hlt : (fibre i (zeroOf Ψ) y).card < (fibre i (zeroOf Φ') y).card := Finset.card_lt_card hss
  have hpos : 0 < (fibre i (zeroOf Ψ) y).card := Finset.card_pos.2 ⟨z0, hz0'⟩
  rw [c1, c2] at hlt
  rw [c1] at hpos
  rw [c1, c2]
  obtain ⟨m, hm⟩ := hdvd
  by_contra h
  push Not at h
  have hm2 : m < 2 := by
    by_contra hm2
    push Not at hm2
    have : Nat.card HV * 2 ≤ Nat.card HV * m := Nat.mul_le_mul_left _ hm2
    omega
  interval_cases m <;> omega

end Fibres

section AEqualsV

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma slab_empty' (a : ∀ i, G i) : Rank.slab ∅ a = {a} := by
  ext y
  simp only [Rank.mem_slab, Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

lemma slab_eq_of_mem' {S : Finset ι} {x₀ x : ∀ i, G i} (hx : x ∈ Rank.slab S x₀) :
    Rank.slab S x = Rank.slab S x₀ := by
  ext y
  rw [Rank.mem_slab, Rank.mem_slab]
  rw [Rank.mem_slab] at hx
  exact forall_congr' fun i => forall_congr' fun hi => by rw [hx i hi]

lemma slab_mono {S T : Finset ι} (h : T ⊆ S) (x : ∀ i, G i) : Rank.slab T x ⊆ Rank.slab S x := by
  intro w hw
  rw [Rank.mem_slab] at hw ⊢
  exact fun j hj => hw j (fun hjT => hj (h hjT))

open Classical in
/-- **`A = V`** ([LukaLowCodim] L250-L252). Let `Ṽ = zeroOf Ψ ⊆ Ã = zeroOf Φ'` be
varieties defined by forms on subsets of `S`. Suppose that for every direction `i ∈ S` and every `w ∈ Ã ∩ G_S` the fibre
`Ṽ_w` has at least `d|G_i|` points, and that `|(Ã ∖ Ṽ) ∩ G_S| < d^{|S|}|G_S|`. Then `Ã ∩ G_S ⊆ Ṽ`.
(In the source `S = [k+1]`, `d = c''` and `ε < c''^{k+1}`.) -/
theorem claim_A_equals_V {S : Finset ι} {Ψ Φ' : Set ((∀ i, G i) → ZMod p)} (hΨ : IsFormSet p S Ψ)
    (hΦ' : IsFormSet p S Φ') (hsub : zeroOf Ψ ⊆ zeroOf Φ') (x₀ : ∀ i, G i) {d : ℝ} (hd : 0 < d)
    (hfib : ∀ i ∈ S, ∀ w ∈ Rank.slab S x₀, w ∈ zeroOf Φ' →
      d * Fintype.card (G i) ≤ ((fibre i (zeroOf Ψ) w).card : ℝ))
    (herr : (((Rank.slab S x₀).filter fun w => w ∈ zeroOf Φ' ∧ w ∉ zeroOf Ψ).card : ℝ) <
      d ^ S.card * (Rank.slab S x₀).card) :
    ∀ x ∈ Rank.slab S x₀, x ∈ zeroOf Φ' → x ∈ zeroOf Ψ := by
  intro x hx hxA
  by_contra hxV
  have hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOn p I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  have hΦ'f : ∀ f ∈ Φ', ∃ I, IsFormOn p I f := fun f hf => (hΦ'.2 f hf).imp fun I h => h.2
  have hxS : Rank.slab S x = Rank.slab S x₀ := slab_eq_of_mem' hx
  set P : (∀ i, G i) → Prop := fun w => w ∈ zeroOf Φ' ∧ w ∉ zeroOf Ψ with hP
  have key : ∀ T : Finset ι, T ⊆ S →
      d ^ T.card * (Rank.slab T x).card ≤ (((Rank.slab T x).filter P).card : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : (Rank.slab ∅ x).filter P = {x} := by
        rw [slab_empty']
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hxA, hxV⟩
      rw [this, slab_empty']
      simp
    | insert i T hiT ih =>
      intro hTS
      have hiS : i ∈ S := hTS (Finset.mem_insert_self _ _)
      have ih' := ih ((Finset.subset_insert _ _).trans hTS)
      have hg : (0 : ℝ) < Fintype.card (G i) := by exact_mod_cast Fintype.card_pos
      -- every line through a point of `Ã ∖ Ṽ` contains at least `d |G_i|` further such points
      have hline : ∀ y ∈ Rank.slab T x, P y → d * Fintype.card (G i) ≤
          ((∑ z : G i, if P (Function.update y i z) then 1 else 0 : ℕ) : ℝ) := by
        intro y hy hPy
        have hyΩ : y ∈ Rank.slab S x₀ := by
          rw [← hxS]; exact slab_mono ((Finset.subset_insert _ _).trans hTS) x hy
        have h1 := hfib i hiS y hyΩ hPy.1
        have hne : (fibre i (zeroOf Ψ) y).Nonempty := by
          have : (0 : ℝ) < ((fibre i (zeroOf Ψ) y).card : ℝ) := lt_of_lt_of_le (by positivity) h1
          exact Finset.card_pos.1 (by exact_mod_cast this)
        have h2 := fibre_two_le i hΨ.1 hΦ'.1 hΨf hΦ'f hsub hPy.1 hPy.2 hne
        have h3 : (∑ z : G i, if P (Function.update y i z) then 1 else 0 : ℕ) =
            (fibre i (zeroOf Φ') y \ fibre i (zeroOf Ψ) y).card := by
          rw [← Finset.card_filter]
          congr 1
          ext z
          simp [mem_fibre, hP]
        have h4 : (fibre i (zeroOf Ψ) y).card ≤ (fibre i (zeroOf Φ') y \ fibre i (zeroOf Ψ) y).card := by
          rw [Finset.card_sdiff_of_subset (fun z hz => mem_fibre.2 (hsub (mem_fibre.1 hz)))]
          omega
        rw [h3]
        exact h1.trans (by exact_mod_cast h4)
      have hsum : ((((Rank.slab (insert i T) x).filter P).card : ℕ) : ℝ) =
          ∑ y ∈ Rank.slab T x, ((∑ z : G i, if P (Function.update y i z) then 1 else 0 : ℕ) : ℝ) := by
        rw [Finset.card_filter]
        have := Rank.sum_slab_split (M := ℕ) (J := insert i T) x (j := i) (Finset.mem_insert_self _ _)
          (fun y => if P y then 1 else 0)
        rw [this, Finset.erase_insert hiT]
        push_cast
        rfl
      have hlow : (((Rank.slab T x).filter P).card : ℝ) * (d * Fintype.card (G i)) ≤
          ((((Rank.slab (insert i T) x).filter P).card : ℕ) : ℝ) := by
        rw [hsum, Finset.natCast_card_filter, Finset.sum_mul]
        refine Finset.sum_le_sum fun y hy => ?_
        by_cases hPy : P y
        · rw [if_pos hPy, one_mul]
          exact hline y hy hPy
        · rw [if_neg hPy, zero_mul]
          exact Nat.cast_nonneg _
      have hcard : (Rank.slab (insert i T) x).card = (Rank.slab T x).card * Fintype.card (G i) := by
        have := Rank.card_slab_split (J := insert i T) x (j := i) (Finset.mem_insert_self _ _)
        rwa [Finset.erase_insert hiT] at this
      rw [Finset.card_insert_of_notMem hiT, hcard, pow_succ]
      push_cast
      calc d ^ T.card * d * ((((Rank.slab T x).card : ℝ)) * Fintype.card (G i)) =
          (d ^ T.card * (Rank.slab T x).card) * (d * Fintype.card (G i)) := by ring
        _ ≤ (((Rank.slab T x).filter P).card : ℝ) * (d * Fintype.card (G i)) :=
            mul_le_mul_of_nonneg_right ih' (by positivity)
        _ ≤ _ := hlow
  have := key S le_rfl
  rw [hxS] at this
  linarith

end AEqualsV

end RestrictedAPInverse.LowCodim
