module

public import RestrictedAPInverse.Rank.ExtColumns
public import RestrictedAPInverse.Fourier.Basic

/-!
# The density bound of the discarded layers (used in the step of the down-set proposition)

[LukaRank] L559-L561: if `A = ∑_{I ∈ 𝓕} B_I(x_I)` (each `B_I : G_ι → F_p^d` a multilinear map on `I`) and `I_0` is a
maximal non-empty element of `𝓕`, then (Lovett's lemma `biasHomog`, on the slabs `x_{ι∖I_0} = a`)
`|{A = 0}| ≤ (𝔼_{x, h} χ(B_{I_0}(x) · h)) |G_ι|`.

* `IsHFormOn`: the components are forms on `I` (a multilinear map `G_I → F_p^d`);
* `expect_expect_slab`: `𝔼_a 𝔼_{x ∈ slab J a} f(x) = 𝔼_x f(x)`;
* `card_zero_le_topBias`: the bound.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Slab

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma card_slab_eq (J : Finset ι) (a b : ∀ i, G i) : (slab J a).card = (slab J b).card := by
  unfold slab
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> simp [h]

lemma card_slab_pos' (J : Finset ι) (a : ∀ i, G i) : 0 < (slab J a).card :=
  Finset.card_pos.2 (slab_nonempty J a)

/-- `𝔼_a 𝔼_{x ∈ slab J a} f(x) = 𝔼_x f(x)`. -/
lemma expect_expect_slab (J : Finset ι) (f : (∀ i, G i) → ℂ) :
    𝔼 a : (∀ i, G i), 𝔼 x ∈ slab J a, f x = 𝔼 x : (∀ i, G i), f x := by
  set M : ℕ := (slab J (0 : ∀ i, G i)).card with hM
  have hMpos : 0 < M := card_slab_pos' J 0
  have hcard : ∀ a, (slab J a).card = M := fun a => card_slab_eq J a 0
  have hsw : ∑ a : (∀ i, G i), ∑ x ∈ slab J a, f x = ∑ x : (∀ i, G i), ∑ a ∈ slab J x, f x := by
    refine Finset.sum_comm' fun a x => ?_
    simp only [Finset.mem_univ, mem_slab, true_and, and_true]
    constructor <;> intro h i hi <;> exact (h i hi).symm
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, hcard]
  rw [← Finset.sum_div, hsw]
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hM0]

end Slab

section Lovett

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {d : ℕ}

/-- A multilinear map `G_I → F_p^d`, as a function of the full point: every component is a form on `I`. -/
def IsHFormOn (p : ℕ) (I : Finset ι) (f : (∀ i, G i) → Fin d → ZMod p) : Prop :=
  ∀ c, IsFormOn p I (fun x => f x c)

lemma expect_ep_vec (a : Fin d → ZMod p) :
    𝔼 h : Fin d → ZMod p, ep p (∑ c, h c * a c) = if a = 0 then 1 else 0 := by
  have := expect_ep_dotProduct (p := p) a
  simpa [dotProduct, mul_comm] using this

lemma piecewise_update_mem {I0 : Finset ι} (a x : ∀ i, G i) {i : ι} (hi : i ∈ I0) (v : G i) :
    I0.piecewise (Function.update x i v) a = Function.update (I0.piecewise x a) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Finset.piecewise_eq_of_mem _ _ _ hi]
  · rw [Function.update_of_ne hj]
    by_cases hjI : j ∈ I0
    · simp [Finset.piecewise_eq_of_mem _ _ _ hjI, Function.update_of_ne hj]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hjI]

/-- **Density of the discarded layers** ([LukaRank] L559-L561, via Lovett's `biasHomog`): if `A = ∑_{I ∈ F} b_I` with
`b_I` multilinear on `I` and `I_0 ∈ F` is a maximal non-empty element of `F`, then
`|{A = 0}| ≤ (𝔼_{x,h} χ(b_{I_0}(x)·h)) |G_ι|`. -/
theorem card_zero_le_topBias {F : Finset (Finset ι)} {I0 : Finset ι} (hI0 : I0 ∈ F) (hne : I0.Nonempty)
    (hmax : ∀ I ∈ F, I0 ⊆ I → I = I0) (b : Finset ι → (∀ i, G i) → Fin d → ZMod p)
    (hb : ∀ I ∈ F, IsHFormOn p I (b I)) :
    ((Finset.univ.filter fun x : (∀ i, G i) => ∑ I ∈ F, b I x = 0).card : ℝ) ≤
      topBias p (b I0) * (Fintype.card (∀ i, G i) : ℝ) := by
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  let Φ : (Fin d → ZMod p) → (∀ i, G i) → ZMod p := fun h x => ∑ c, h c * (∑ I ∈ F, b I x) c
  have hstep1 : (((Finset.univ.filter fun x : (∀ i, G i) => ∑ I ∈ F, b I x = 0).card : ℝ) / N : ℝ) =
      (𝔼 h : Fin d → ZMod p, 𝔼 a : (∀ i, G i), sbias p I0 a (Φ h)).re := by
    have e1 : ∀ h, 𝔼 a : (∀ i, G i), sbias p I0 a (Φ h) = 𝔼 x, ep p (Φ h x) := fun h =>
      expect_expect_slab I0 (fun x => ep p (Φ h x))
    simp only [e1]
    rw [Finset.expect_comm]
    have e2 : ∀ x : (∀ i, G i), 𝔼 h : Fin d → ZMod p, ep p (Φ h x) =
        if ∑ I ∈ F, b I x = 0 then (1 : ℂ) else 0 := fun x => expect_ep_vec _
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]
    simp only [Finset.card_univ]
    have : ((((Finset.univ.filter fun x : (∀ i, G i) => ∑ I ∈ F, b I x = 0).card : ℕ) : ℂ) /
        ((Fintype.card (∀ i, G i) : ℕ) : ℂ)) =
        ((((Finset.univ.filter fun x : (∀ i, G i) => ∑ I ∈ F, b I x = 0).card : ℝ) / N : ℝ) : ℂ) := by
      rw [hN]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hbound : ∀ (h : Fin d → ZMod p) (a : ∀ i, G i), ‖sbias p I0 a (Φ h)‖ ≤
      (sbias p I0 a (fun x => ∑ c, h c * b I0 x c)).re := by
    intro h a
    let αT : Finset ι → (∀ i, G i) → ZMod p := fun T x =>
      ∑ I ∈ F.filter (fun I => I ∩ I0 = T), ∑ c, h c * b I (I0.piecewise x a) c
    have hform : ∀ T ∈ I0.powerset, IsFormOn p T (αT T) := by
      intro T hT
      have hTI0 : T ⊆ I0 := Finset.mem_powerset.1 hT
      refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
      · refine Finset.sum_congr rfl fun I hI => ?_
        obtain ⟨hIF, hIT⟩ := Finset.mem_filter.1 hI
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        refine (hb I hIF c).1 _ _ fun i hiI => ?_
        by_cases hiI0 : i ∈ I0
        · rw [Finset.piecewise_eq_of_mem _ _ _ hiI0, Finset.piecewise_eq_of_mem _ _ _ hiI0]
          exact hxy i (by rw [← hIT]; exact Finset.mem_inter.2 ⟨hiI, hiI0⟩)
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hiI0, Finset.piecewise_eq_of_notMem _ _ _ hiI0]
      · have hiI0 : i ∈ I0 := hTI0 hi
        simp only [αT, piecewise_update_mem a x hiI0]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I hI => ?_
        obtain ⟨hIF, hIT⟩ := Finset.mem_filter.1 hI
        have hiI : i ∈ I := (Finset.mem_inter.1 (hIT ▸ hi)).1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← mul_add]
        congr 1
        exact (hb I hIF c).2 i hiI _ u v
    have htop : αT I0 = fun x => ∑ c, h c * b I0 x c := by
      funext x
      have hfilt : F.filter (fun I => I ∩ I0 = I0) = {I0} := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hIF, hI⟩
          exact hmax I hIF (Finset.inter_eq_right.1 hI)
        · rintro rfl
          exact ⟨hI0, Finset.inter_self _⟩
      simp only [αT, hfilt, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      refine (hb I0 hI0 c).1 _ _ fun i hi => ?_
      rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    have hsum : ∀ x ∈ slab I0 a, Φ h x = ∑ T ∈ I0.powerset, αT T x := by
      intro x hx
      have hpw : I0.piecewise x a = x := by
        funext i
        by_cases hi : i ∈ I0
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, (mem_slab.1 hx) i hi]
      have hΦ : Φ h x = ∑ I ∈ F, ∑ c, h c * b I x c := by
        simp only [Φ, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      simp only [αT, hpw]
      rw [hΦ]
      exact (Finset.sum_fiberwise_of_maps_to (s := F) (t := I0.powerset) (g := fun I => I ∩ I0)
        (fun I _ => Finset.mem_powerset.2 Finset.inter_subset_right) (fun I => ∑ c, h c * b I x c)).symm
    have e : sbias p I0 a (Φ h) = sbias p I0 a (fun x => ∑ T ∈ I0.powerset, αT T x) := by
      unfold sbias
      exact Finset.expect_congr rfl (fun x hx => by rw [hsum x hx])
    have := (sbias_le_top I0 a αT hne hform).1
    rw [htop] at this
    rw [e]
    exact this
  have hfin : (((Finset.univ.filter fun x : (∀ i, G i) => ∑ I ∈ F, b I x = 0).card : ℝ) / N) ≤
      topBias p (b I0) := by
    rw [hstep1]
    unfold topBias
    simp only [Complex.re_expect]
    refine Finset.expect_le_expect fun h _ => ?_
    calc 𝔼 a : (∀ i, G i), (sbias p I0 a (Φ h)).re
        ≤ 𝔼 a : (∀ i, G i), (sbias p I0 a (fun x => ∑ c, h c * b I0 x c)).re :=
          Finset.expect_le_expect fun a _ => (Complex.re_le_norm _).trans (hbound h a)
      _ = (bias p (fun x => ∑ c, h c * b I0 x c)).re := by
          rw [← Complex.re_expect]
          congr 1
          exact expect_expect_slab I0 (fun x => ep p (∑ c, h c * b I0 x c))
  exact (div_le_iff₀ hNpos).1 hfin

end Lovett

end RestrictedAPInverse.Rank
