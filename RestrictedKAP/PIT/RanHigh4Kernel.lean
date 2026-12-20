module

public import RestrictedKAP.PIT.ChenYeFinal
public import RestrictedKAP.PIT.ChenYeBasic
public import RestrictedKAP.PIT.CommonFactorsProofs
public import RestrictedAPInverse.Mil26F.Phase2Restrict
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Data.FunLike.Fintype
public import RestrictedAPInverse.Proof.MLExt.QrExtension

/-!
# Capture of a bounded-rank pencil up to codimension `O(r)` (Lemma K)

`kernel_capture`: for every arity `d ≥ 2` there is `C = C(d)` such that for every prime `p` and
every pencil `T : Λ → W_[d]` all of whose members have partition rank `≤ r`, there are at most
`C r` proper physical factors and a subspace `K' ≤ Λ` of codimension `≤ C r` with
`T a ∈ (factors)` for all `a ∈ K'`.

Proof ([PIT26] does not contain it).  Regard the pencil as a `(d+1)`-linear form
`T̃(a, x) = T_a(x)`.  Its bias is `𝔼_a bias(T_a) ≥ p^{-r}` (`bias ≥ p^{-pr}` for each member), so
by Chen–Ye (`chen_ye`, proved) `pr(T̃) ≤ C r`.  In a partition product of `T̃` the factor on the
side not containing the label slot is a form on a nonempty set `A ⊆ [d]`.  If `A ≠ [d]` it is a
proper physical factor and the other side is, for each label, a form on the complement of `A`.
If `A = [d]` the other side is a linear functional of the label alone; `K'` is the common kernel
of these `≤ C r` functionals.

To stay inside one family of slot types, the `(d+1)`-form is built on the constant family
`H = Λ × ∏ G i` (slot `0` reads the label, slot `i+1` reads the `i`-th coordinate).

This gives, with no induction hypothesis and no decodability, a presentation of the pencil that
is *linear in the label* modulo `O(r)` fixed proper factors and an `O(r)`-dimensional quotient
of the label space.  The list is not decoded from boundedly many labels, so this does not give
the halving with a transcript.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.High4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedAPInverse

section Kernel

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ]

/-- The embedding of `(label, point)` into the `d+1` slots of type `Λ × ∏ G i`. -/
def emb (a : Λ) (x : ∀ i, G i) : Fin (d + 1) → Λ × (∀ i, G i) :=
  fun k => Fin.cases (a, 0) (fun i => (0, Pi.single i (x i))) k

/-- The point read off the slots `1, …, d`. -/
def tl (y : Fin (d + 1) → Λ × (∀ i, G i)) : ∀ i, G i := fun i => (y i.succ).2 i

/-- The pencil as a `(d+1)`-linear form. -/
def lift (T : Λ → (∀ i, G i) → ZMod p) (y : Fin (d + 1) → Λ × (∀ i, G i)) : ZMod p :=
  T (y 0).1 (tl y)

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem emb_zero (a : Λ) (x : ∀ i, G i) : emb a x 0 = (a, 0) := rfl

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem emb_succ (a : Λ) (x : ∀ i, G i) (i : Fin d) :
    emb a x i.succ = (0, Pi.single i (x i)) := rfl

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem tl_emb (a : Λ) (x : ∀ i, G i) : tl (emb a x) = x := by
  funext i
  simp [tl, emb_succ]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem lift_emb (T : Λ → (∀ i, G i) → ZMod p) (a : Λ) (x : ∀ i, G i) :
    lift T (emb a x) = T a x := by
  unfold lift
  rw [tl_emb, emb_zero]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem emb_update (a : Λ) (x : ∀ i, G i) (i : Fin d) (c : G i) :
    emb a (Function.update x i c) =
      Function.update (emb a x) i.succ ((0 : Λ), Pi.single i c) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [emb_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, emb_zero]
  · by_cases hj : j = i
    · subst hj
      rw [emb_succ, Function.update_self, Function.update_self]
    · rw [emb_succ, Function.update_of_ne hj,
        Function.update_of_ne (fun h => hj (Fin.succ_injective _ h)), emb_succ]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem emb_label (a : Λ) (x : ∀ i, G i) :
    emb a x = Function.update (emb (0 : Λ) x) 0 (a, 0) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [emb_zero, Function.update_self]
  · rw [emb_succ, Function.update_of_ne (Fin.succ_ne_zero j), emb_succ]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem tl_update_zero (y : Fin (d + 1) → Λ × (∀ i, G i)) (c : Λ × (∀ i, G i)) :
    tl (Function.update y 0 c) = tl y := by
  funext i
  simp [tl]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem tl_update_succ (y : Fin (d + 1) → Λ × (∀ i, G i)) (k : Fin d) (c : Λ × (∀ i, G i)) :
    tl (Function.update y k.succ c) = Function.update (tl y) k (c.2 k) := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [tl]
  · simp [tl, Function.update_of_ne hi,
      Function.update_of_ne (fun h : i.succ = k.succ => hi (Fin.succ_injective _ h))]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
/-- The lifted pencil is a form on all `d + 1` slots. -/
theorem isFormOn_lift {T : Λ → (∀ i, G i) → ZMod p} (hT : IsTensorPencil p T) :
    IsFormOn p (Finset.univ : Finset (Fin (d + 1))) (lift T) := by
  refine ⟨fun x y h => ?_, fun i _ => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  · refine Fin.cases ?_ (fun k => ?_) i
    · intro y a b
      simp only [lift, tl_update_zero, Function.update_self, Prod.fst_add]
      exact hT.1 _ _ _
    · intro y a b
      simp only [lift, tl_update_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm,
        Prod.snd_add, Pi.add_apply]
      exact (hT.2 _).2 k (Finset.mem_univ k) _ _ _

/-- The bias of a member of partition rank `≤ r` is at least `p^{-r}`. -/
theorem bias_ge_of_prank (hd : 2 ≤ d) {α : (∀ i, G i) → ZMod p}
    (hα : IsFormOn p Finset.univ α) {r : ℕ} (hr : prank p α ≤ r) :
    ((1 : ℝ) / p) ^ r ≤ (bias p α).re := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r', hr', I, β, γ, h, e⟩ := prank_spec hd α hα
  have hα' : α = fun x => ∑ j, β j x * γ j x := funext e
  have hs := ChenYe.Basic.sum_bias (fun j : Fin r' => fun x => β j x * γ j x) Finset.univ
    (fun j _ => ChenYe.Basic.isFormOn_prod_compl (h j).2.2.1 (h j).2.2.2)
    (fun j _ => ChenYe.Basic.single_bias (h j).1 (h j).2.1 (h j).2.2.1 (h j).2.2.2)
  rw [← hα'] at hs
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  refine le_trans ?_ hs.2
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h0 : (0 : ℝ) ≤ 1 / p := by positivity
  have h1 : (1 : ℝ) / p ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hp1
  exact pow_le_pow_of_le_one h0 h1 (hr'.trans hr)

/-- The surjection `(slots) → (label, point)`. -/
def rd : (Fin (d + 1) → Λ × (∀ i, G i)) →+ Λ × (∀ i, G i) where
  toFun y := ((y 0).1, tl y)
  map_zero' := by
    refine Prod.ext rfl ?_
    funext i
    simp [tl]
  map_add' y z := by
    refine Prod.ext rfl ?_
    funext i
    simp [tl]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
theorem rd_surjective : Function.Surjective (rd (G := G) (Λ := Λ)) := by
  rintro ⟨a, x⟩
  refine ⟨emb a x, ?_⟩
  show ((emb a x 0).1, tl (emb a x)) = (a, x)
  rw [tl_emb, emb_zero]

/-- The bias of the lifted pencil is the mean of the biases of its members. -/
theorem bias_lift_ge (hd : 2 ≤ d) {T : Λ → (∀ i, G i) → ZMod p} (hT : IsTensorPencil p T)
    {r : ℕ} (hr : ∀ a, prank p (T a) ≤ r) :
    ((1 : ℝ) / p) ^ r ≤ (bias p (lift T)).re := by
  classical
  have h1 : (bias p (lift T)).re =
      𝔼 y : Fin (d + 1) → Λ × (∀ i, G i), (ep p (T (rd y).1 (rd y).2)).re := by
    unfold bias
    rw [Complex.re_expect]
    rfl
  have h2 := Mil26F.expect_comp_surjective (rd (G := G) (Λ := Λ)) rd_surjective
    (fun q => (ep p (T q.1 q.2)).re)
  rw [h1, h2]
  have h4 : 𝔼 q : Λ × (∀ i, G i), (ep p (T q.1 q.2)).re =
      𝔼 a : Λ, 𝔼 x : ∀ i, G i, (ep p (T a x)).re := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [h4]
  have h3 : ∀ a : Λ, ((1 : ℝ) / p) ^ r ≤ 𝔼 x : ∀ i, G i, (ep p (T a x)).re := fun a => by
    have := bias_ge_of_prank hd (hT.2 a) (hr a)
    unfold bias at this
    rwa [Complex.re_expect] at this
  calc ((1 : ℝ) / p) ^ r = 𝔼 _a : Λ, ((1 : ℝ) / p) ^ r := by simp
    _ ≤ _ := Finset.expect_le_expect fun a _ => h3 a

/-- The analytic rank of the lifted pencil is at most the maximum partition rank. -/
theorem arank_lift_le (hd : 2 ≤ d) {T : Λ → (∀ i, G i) → ZMod p} (hT : IsTensorPencil p T)
    {r : ℕ} (hr : ∀ a, prank p (T a) ≤ r) : arank p (lift T) ≤ r := by
  have hb := bias_lift_ge hd hT hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : (0 : ℝ) < ((1 : ℝ) / p) ^ r := by positivity
  have hlog := Real.logb_le_logb_of_le hp1 hpos hb
  have : Real.logb p (((1 : ℝ) / p) ^ r) = -(r : ℝ) := by
    rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one hp1]
    ring
  unfold arank
  linarith

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
/-- The side of a cut not containing the label slot gives a form on the corresponding slots. -/
theorem factor_form {B : Finset (Fin (d + 1))} (h0 : (0 : Fin (d + 1)) ∉ B)
    {F : (Fin (d + 1) → Λ × (∀ i, G i)) → ZMod p} (hF : IsFormOn p B F) (a : Λ) :
    IsFormOn p (Finset.univ.filter fun i : Fin d => i.succ ∈ B) (fun x => F (emb a x)) := by
  refine ⟨fun x y h => hF.1 _ _ (fun k => ?_), fun i hi x b c => ?_⟩
  · refine Fin.cases (fun hk => absurd hk h0) (fun j hk => ?_) k
    rw [emb_succ, emb_succ, h j (by simp [hk])]
  · have hi' : i.succ ∈ B := (Finset.mem_filter.1 hi).2
    simp only [emb_update]
    have h1 := hF.2 i.succ hi' (emb a x) ((0 : Λ), Pi.single i b) ((0 : Λ), Pi.single i c)
    rw [← h1]
    congr 2
    rw [Prod.mk_add_mk, add_zero, Pi.single_add]

omit [Fact p.Prime] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Module (ZMod p) Λ]
  [Fintype Λ] in
/-- The side of a cut containing the label slot gives, for each label, a form on the
complementary slots. -/
theorem cofactor_form {B : Finset (Fin (d + 1))}
    {Cf : (Fin (d + 1) → Λ × (∀ i, G i)) → ZMod p} (hC : IsFormOn p Bᶜ Cf) (a : Λ) :
    IsFormOn p (Finset.univ.filter fun i : Fin d => i.succ ∈ B)ᶜ (fun x => Cf (emb a x)) := by
  refine ⟨fun x y h => hC.1 _ _ (fun k => ?_), fun i hi x b c => ?_⟩
  · refine Fin.cases (fun _ => rfl) (fun j hk => ?_) k
    rw [emb_succ, emb_succ, h j (by simpa using hk)]
  · have hi' : i.succ ∈ Bᶜ := by simpa using hi
    simp only [emb_update]
    have h1 := hC.2 i.succ hi' (emb a x) ((0 : Λ), Pi.single i b) ((0 : Λ), Pi.single i c)
    rw [← h1]
    congr 2
    rw [Prod.mk_add_mk, add_zero, Pi.single_add]

/-- The side containing the label slot is additive in the label. -/
theorem cofactor_label_add {B : Finset (Fin (d + 1))} (h0 : (0 : Fin (d + 1)) ∉ B)
    {Cf : (Fin (d + 1) → Λ × (∀ i, G i)) → ZMod p} (hC : IsFormOn p Bᶜ Cf) (a b : Λ)
    (x : ∀ i, G i) : Cf (emb (a + b) x) = Cf (emb a x) + Cf (emb b x) := by
  rw [emb_label (a + b), emb_label a, emb_label b]
  have h1 := hC.2 0 (Finset.mem_compl.2 h0) (emb (0 : Λ) x) (a, 0) (b, 0)
  rw [← h1]
  congr 2
  rw [Prod.mk_add_mk, add_zero]

end Kernel

/-- **Lemma K (capture up to codimension `O(r)`).**  For every arity `d ≥ 2` there is `C` such
that, for every prime `p`, a pencil all of whose members have partition rank `≤ r` is contained,
on a subspace `K'` of the label space of codimension `≤ C r`, in the ideal of `≤ C r` proper
physical factors.  Proved from Chen–Ye at arity `d + 1`. -/
theorem kernel_capture (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (G : Fin d → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ]
      [Module (ZMod p) Λ] [Fintype Λ] (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ r : ℕ, (∀ a, prank p (T a) ≤ r) →
      ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p)
        (K' : Submodule (ZMod p) Λ),
        (m : ℝ) ≤ C * r ∧ (finrank (ZMod p) Λ : ℝ) ≤ finrank (ZMod p) K' + C * r ∧
        ProperFactors p J φ ∧ ∀ a ∈ K', InIdealOf p J φ (T a) := by
  obtain ⟨C, hC, hcy⟩ := chen_ye (d + 1) (by omega)
  refine ⟨C, hC, fun p _ G _ _ _ Λ _ _ _ T hT r hr => ?_⟩
  classical
  have hform := isFormOn_lift hT
  obtain ⟨-, hpr⟩ := hcy p (fun _ : Fin (d + 1) => Λ × (∀ i, G i)) (lift T) hform
  have har := arank_lift_le hd hT hr
  have hprr : (prank p (lift T) : ℝ) ≤ C * r :=
    hpr.trans (mul_le_mul_of_nonneg_left har hC.le)
  obtain ⟨r', hr', S, β, γ, hS, e⟩ := prank_spec (d := d + 1) (by omega) (lift T) hform
  have hr'C : (r' : ℝ) ≤ C * r := le_trans (by exact_mod_cast hr') hprr
  -- the side `B j` without the label slot, its factor `F j`, the other factor `Cf j`
  set B : Fin r' → Finset (Fin (d + 1)) := fun j => if 0 ∈ S j then (S j)ᶜ else S j with hB
  set F : Fin r' → (Fin (d + 1) → Λ × (∀ i, G i)) → ZMod p :=
    fun j => if 0 ∈ S j then γ j else β j with hFdef
  set Cf : Fin r' → (Fin (d + 1) → Λ × (∀ i, G i)) → ZMod p :=
    fun j => if 0 ∈ S j then β j else γ j with hCfdef
  have hB0 : ∀ j, (0 : Fin (d + 1)) ∉ B j := fun j => by
    by_cases h : 0 ∈ S j
    · simp only [hB, h, ite_true, Finset.mem_compl, not_true_eq_false, not_false_eq_true]
    · simp only [hB, h, ite_false, not_false_eq_true]
  have hBne : ∀ j, (B j).Nonempty := fun j => by
    by_cases h : 0 ∈ S j
    · simp only [hB, h, ite_true]; exact (hS j).2.1
    · simp only [hB, h, ite_false]; exact (hS j).1
  have hF : ∀ j, IsFormOn p (B j) (F j) := fun j => by
    by_cases h : 0 ∈ S j
    · simp only [hB, hFdef, h, ite_true]; exact (hS j).2.2.2
    · simp only [hB, hFdef, h, ite_false]; exact (hS j).2.2.1
  have hCf : ∀ j, IsFormOn p (B j)ᶜ (Cf j) := fun j => by
    by_cases h : 0 ∈ S j
    · simp only [hB, hCfdef, h, ite_true, compl_compl]; exact (hS j).2.2.1
    · simp only [hB, hCfdef, h, ite_false]; exact (hS j).2.2.2
  have hprod : ∀ j y, β j y * γ j y = F j y * Cf j y := fun j y => by
    by_cases h : 0 ∈ S j
    · simp only [hFdef, hCfdef, h, ite_true]; ring
    · simp only [hFdef, hCfdef, h, ite_false]
  set A : Fin r' → Finset (Fin d) := fun j => Finset.univ.filter fun i : Fin d => i.succ ∈ B j
    with hA
  have hAne : ∀ j, (A j).Nonempty := fun j => by
    obtain ⟨k, hk⟩ := hBne j
    revert hk
    refine Fin.cases (fun hk => absurd hk (hB0 j)) (fun i hk => ?_) k
    exact ⟨i, by simp [hA, hk]⟩
  -- the label functionals of the products whose label-free side is everything
  have hadd : ∀ j (a b : Λ), (if A j = Finset.univ then Cf j (emb (a + b) (0 : ∀ i, G i)) else 0)
      = (if A j = Finset.univ then Cf j (emb a (0 : ∀ i, G i)) else 0) +
        (if A j = Finset.univ then Cf j (emb b (0 : ∀ i, G i)) else 0) := fun j a b => by
    by_cases h : A j = Finset.univ
    · simp only [h, ite_true]; exact cofactor_label_add (hB0 j) (hCf j) a b 0
    · simp only [h, ite_false, add_zero]
  set ℓ : Fin r' → Λ →+ ZMod p := fun j => AddMonoidHom.mk'
    (fun a => if A j = Finset.univ then Cf j (emb a (0 : ∀ i, G i)) else 0) (hadd j) with hℓ
  set Φ : Λ →ₗ[ZMod p] (Fin r' → ZMod p) :=
    LinearMap.pi fun j => (ℓ j).toZModLinearMap p with hΦ
  have hker : ∀ a ∈ LinearMap.ker Φ, ∀ j, A j = Finset.univ →
      Cf j (emb a (0 : ∀ i, G i)) = 0 := fun a ha j hj => by
    have h1 : Φ a j = 0 := by rw [LinearMap.mem_ker.1 ha]; rfl
    have h2 : Φ a j = if A j = Finset.univ then Cf j (emb a (0 : ∀ i, G i)) else 0 := rfl
    rw [h2] at h1
    simpa [hj] using h1
  have hd0 : 0 < d := by omega
  have hd1 : 1 < d := by omega
  refine ⟨r', fun j => if A j = Finset.univ then {⟨0, hd0⟩} else A j,
    fun j => if A j = Finset.univ then (fun _ => 0) else fun x => F j (emb (0 : Λ) x),
    LinearMap.ker Φ, hr'C, ?_, fun j => ?_, fun a ha => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 : finrank (ZMod p) (LinearMap.range Φ) ≤ r' := by
      have := Submodule.finrank_le (LinearMap.range Φ)
      simpa using this
    have h3 : (finrank (ZMod p) Λ : ℝ) ≤ finrank (ZMod p) (LinearMap.ker Φ) + r' := by
      exact_mod_cast (by omega : finrank (ZMod p) Λ ≤ finrank (ZMod p) (LinearMap.ker Φ) + r')
    linarith
  · by_cases h : A j = Finset.univ
    · simp only [h, ite_true]
      refine ⟨Finset.singleton_nonempty _, ⟨⟨1, hd1⟩, ?_⟩, RestrictedAPInverse.Rank.isFormOn_zero _⟩
      simp [Fin.ext_iff]
    · simp only [h, ite_false]
      exact ⟨hAne j, (by rw [← Finset.compl_ne_univ_iff_nonempty, compl_compl]; exact h), factor_form (hB0 j) (hF j) 0⟩
  · refine ⟨fun j => if A j = Finset.univ then (fun _ => 0) else fun x => Cf j (emb a x),
      fun j => ?_, fun x => ?_⟩
    · by_cases h : A j = Finset.univ
      · simp only [h, ite_true]; exact RestrictedAPInverse.Rank.isFormOn_zero _
      · simp only [h, ite_false]; exact cofactor_form (hCf j) a
    · rw [← lift_emb T a x, e (emb a x)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprod]
      by_cases h : A j = Finset.univ
      · simp only [h, ite_true, mul_zero]
        have h1 : Cf j (emb a x) = Cf j (emb a (0 : ∀ i, G i)) := by
          refine (hCf j).1 _ _ (fun k => ?_)
          refine Fin.cases (fun _ => rfl) (fun i hk => ?_) k
          exfalso
          have hi : i ∈ A j := by rw [h]; exact Finset.mem_univ i
          exact (Finset.mem_compl.1 hk) (Finset.mem_filter.1 hi).2
        rw [h1, hker a ha j h, mul_zero]
      · simp only [h, ite_false]
        congr 1
        refine (hF j).1 _ _ (fun k => ?_)
        refine Fin.cases (fun hk => absurd hk (hB0 j)) (fun i _ => ?_) k
        rw [emb_succ, emb_succ]

/-- Lemma K on a subspace `K` of the label space. -/
theorem kernel_capture_sub (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (G : Fin d → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ]
      [Module (ZMod p) Λ] [Fintype Λ] (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (K : Submodule (ZMod p) Λ) (r : ℕ), (∀ a ∈ K, prank p (T a) ≤ r) →
      ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p)
        (K' : Submodule (ZMod p) Λ), K' ≤ K ∧
        (m : ℝ) ≤ C * r ∧ (finrank (ZMod p) K : ℝ) ≤ finrank (ZMod p) K' + C * r ∧
        ProperFactors p J φ ∧ ∀ a ∈ K', InIdealOf p J φ (T a) := by
  obtain ⟨C, hC, h⟩ := kernel_capture d hd
  refine ⟨C, hC, fun p _ G _ _ _ Λ _ _ _ T hT K r hr => ?_⟩
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨m, J, φ, K', hm, hdim, hP, hin⟩ := h p G K (fun a : K => T a)
    ⟨fun a b x => hT.1 a b x, fun a => hT.2 a⟩ r (fun a => hr a a.2)
  refine ⟨m, J, φ, K'.map K.subtype, ?_, hm, ?_, hP, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · rw [Submodule.finrank_map_subtype_eq]
    exact hdim
  · rintro _ ⟨a, ha, rfl⟩
    exact hin a ha

end RestrictedKAP.PIT.RanSteps.High4
