module

public import RestrictedKAP.PIT.ChenYeE1b

/-!
# Chen-Ye over an arbitrary finite field `E`: Lovett's lemmas (part d)

`E`-version of `ChenYeLovett`: subadditivity of analytic rank, monotonicity under linear
substitution, and the analytic quotient lemma.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Small RestrictedAPInverse.Mil26E Finset
open scoped BigOperators

section Basic

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
  {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

lemma form_update_zero {S : (∀ i, G i) → E} (hS : IsFormOnE E Finset.univ S) (c : ι)
    (x : ∀ i, G i) : S (Function.update x c 0) = 0 := by
  have h := hS.2.1 c (Finset.mem_univ _) x 0 0
  simp only [add_zero] at h
  have : S (Function.update x c 0) + 0 = S (Function.update x c 0) + S (Function.update x c 0) := by
    simpa using h
  exact (add_left_cancel this).symm

lemma bias_re_pos (hι : 2 ≤ Fintype.card ι) {S : (∀ i, G i) → E}
    (hS : IsFormOnE E Finset.univ S) : 0 < (biasE p E S).re := by
  classical
  obtain ⟨c, c', hcc⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  rw [biasE_eq_expect_ind hS (Finset.mem_univ c), Complex.re_expect]
  rw [Finset.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < (Finset.univ : Finset (∀ i, G i)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨(0 : ∀ i, G i), Finset.mem_univ _⟩
  apply div_pos _ hcard
  have h0 : (0 : ℝ) < (if (∀ y : G c, S (Function.update (0 : ∀ i, G i) c y) = 0) then (1 : ℂ) else 0).re := by
    rw [if_pos]
    · simp
    · intro y
      have := form_update_zero hS c' (Function.update (0 : ∀ i, G i) c y)
      have e : Function.update (Function.update (0 : ∀ i, G i) c y) c' 0 =
          Function.update (0 : ∀ i, G i) c y := by
        funext i
        by_cases hi : i = c'
        · subst hi; simp [Function.update_of_ne hcc.symm]
        · simp [Function.update_of_ne hi]
      rwa [e] at this
  calc (0 : ℝ) < _ := h0
    _ ≤ _ := Finset.single_le_sum (f := fun x : ∀ i, G i => (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0).re) (fun x _ => by split_ifs <;> simp) (Finset.mem_univ 0)

lemma isFormOnE_add' {S T : (∀ i, G i) → E} (hS : IsFormOnE E Finset.univ S)
    (hT : IsFormOnE E Finset.univ T) : IsFormOnE E Finset.univ (fun x => S x + T x) :=
  isFormOnE_add hS hT

theorem arank_add_le_aux (hι : 2 ≤ Fintype.card ι) (S T : (∀ i, G i) → E)
    (hS : IsFormOnE E Finset.univ S) (hT : IsFormOnE E Finset.univ T) :
    arankE p E (fun x => S x + T x) ≤ arankE p E S + arankE p E T := by
  have h1 := biasE_mul_le (p := p) _ Finset.univ rfl hS hT
  obtain ⟨bS, -, hbS⟩ := biasE_real (p := p) (I := Finset.univ) (by
    obtain ⟨c, c', _⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    exact ⟨c, Finset.mem_univ _⟩) hS
  obtain ⟨bT, -, hbT⟩ := biasE_real (p := p) (I := Finset.univ) (by
    obtain ⟨c, c', _⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    exact ⟨c, Finset.mem_univ _⟩) hT
  have pS := bias_re_pos (p := p) hι hS
  have pT := bias_re_pos (p := p) hι hT
  have pST := bias_re_pos (p := p) hι (isFormOnE_add hS hT)
  rw [hbS] at h1 pS
  rw [hbT] at h1 pT
  simp only [Complex.ofReal_re] at h1 pS pT
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at h1
  have hp1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
  have := Real.logb_le_logb_of_le hp1 (mul_pos pS pT) h1
  rw [Real.logb_mul pS.ne' pT.ne'] at this
  unfold arankE
  rw [hbS, hbT]
  simp only [Complex.ofReal_re]
  linarith

lemma isFormOn_comp_linear {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (E) (H i)]
    {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) (ψ : ∀ i, H i →ₗ[E] G i) :
    IsFormOnE E Finset.univ (fun w : ∀ i, H i => T fun i => ψ i (w i)) := by
  have e : ∀ (x : ∀ i, H i) i v, (fun j => ψ j (Function.update x i v j)) =
        Function.update (fun j => ψ j (x j)) i (ψ i v) := fun x i v => by
      funext j
      exact Function.apply_update (fun j v => ψ j v) x i v j
  refine ⟨fun x y h => ?_, fun i _ x a b => ?_, fun i _ x c a => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ _)
    rw [this]
  · simp only [e, map_add]
    exact hT.2.1 i (Finset.mem_univ _) _ _ _
  · simp only [e, map_smul]
    exact hT.2.2 i (Finset.mem_univ _) _ _ _

lemma bias_endo_step (S : (∀ i, G i) → E) (hS : IsFormOnE E Finset.univ S) (c : ι)
    (φ : G c →ₗ[E] G c) :
    (biasE p E S).re ≤ (biasE p E (fun x => S (Function.update x c (φ (x c))))).re := by
  classical
  have hform : IsFormOnE E Finset.univ (fun x => S (Function.update x c (φ (x c)))) := by
    refine ⟨fun x y h => ?_, fun i _ x a b => ?_, fun i _ x d a => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ _)
      rw [this]
    · by_cases hi : i = c
      · subst hi
        simp only [Function.update_self, map_add, Function.update_idem]
        exact hS.2.1 i (Finset.mem_univ _) _ _ _
      · simp only [Function.update_of_ne (Ne.symm hi)]
        have e : ∀ v, Function.update (Function.update x i v) c (φ (x c)) =
            Function.update (Function.update x c (φ (x c))) i v := fun v =>
          Function.update_comm hi _ _ _
        simp only [e]
        exact hS.2.1 i (Finset.mem_univ _) _ _ _
    · by_cases hi : i = c
      · subst hi
        simp only [Function.update_self, map_smul, Function.update_idem]
        exact hS.2.2 i (Finset.mem_univ _) _ _ _
      · simp only [Function.update_of_ne (Ne.symm hi)]
        have e : ∀ v, Function.update (Function.update x i v) c (φ (x c)) =
            Function.update (Function.update x c (φ (x c))) i v := fun v =>
          Function.update_comm hi _ _ _
        simp only [e]
        exact hS.2.2 i (Finset.mem_univ _) _ _ _
  rw [biasE_eq_expect_ind hS (Finset.mem_univ c), biasE_eq_expect_ind hform (Finset.mem_univ c),
    Complex.re_expect, Complex.re_expect]
  refine Finset.expect_le_expect fun x _ => ?_
  by_cases h : ∀ y : G c, S (Function.update x c y) = 0
  · have h2 : ∀ y : G c, S (Function.update (Function.update x c y) c (φ ((Function.update x c y) c))) = 0 := by
      intro y
      simpa using h (φ y)
    rw [if_pos h, if_pos h2]
  · rw [if_neg h]
    simp only [Complex.zero_re]
    split_ifs <;> simp

lemma bias_endo_le (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T) (s : Finset ι) :
    ∀ e : ∀ i, G i →ₗ[E] G i, (∀ i ∉ s, e i = LinearMap.id) →
      (biasE p E T).re ≤ (biasE p E (fun x => T fun i => e i (x i))).re := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro e he
    have : (fun x : ∀ i, G i => T fun i => e i (x i)) = T := by
      funext x; congr 1; funext i; rw [he i (Finset.notMem_empty i)]; rfl
    rw [this]
  | insert c s hc ih =>
    intro e he
    set e' : ∀ i, G i →ₗ[E] G i := Function.update e c LinearMap.id with he'
    have h1 : ∀ i ∉ s, e' i = LinearMap.id := by
      intro i hi
      by_cases hic : i = c
      · subst hic; simp [he']
      · simp only [he', Function.update_of_ne hic]
        exact he i (by simp [hic, hi])
    have ih' := ih e' h1
    have hS := isFormOn_comp_linear hT e'
    have hstep := bias_endo_step (p := p) _ hS c (e c)
    have heq : (fun x : ∀ i, G i =>
        (fun w : ∀ i, G i => T fun i => e' i (w i)) (Function.update x c (e c (x c)))) =
        fun x => T fun i => e i (x i) := by
      funext x
      beta_reduce
      congr 1
      funext i
      by_cases hic : i = c
      · subst hic; simp [he']
      · simp [he', Function.update_of_ne hic]
    rw [heq] at hstep
    exact ih'.trans hstep

lemma expect_snd {W : ι → Type*} [∀ i, Fintype (W i)] {g : (∀ i, W i) → ℂ} :
    𝔼 z : ∀ i, G i × W i, g (fun i => (z i).2) = 𝔼 w, g w := by
  rw [← Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
    (fun z : (∀ i, G i) × (∀ i, W i) => g z.2) _ (fun z => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product (f := fun i => g i.2)]
  simp only
  rw [Finset.expect_const Finset.univ_nonempty]

lemma expect_fst {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Fintype (W i)] {g : (∀ i, G i) → ℂ} :
    𝔼 z : ∀ i, G i × W i, g (fun i => (z i).1) = 𝔼 w, g w := by
  rw [← Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
    (fun z : (∀ i, G i) × (∀ i, W i) => g z.1) _ (fun z => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product (f := fun i => g i.1)]
  simp only [Finset.expect_const Finset.univ_nonempty]

theorem bias_le_bias_comp {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module (E) (W i)]
    [∀ i, Fintype (W i)] (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T)
    (φ : ∀ i, W i →ₗ[E] G i) :
    (biasE p E T).re ≤ (biasE p E (fun w : ∀ i, W i => T fun i => φ i (w i))).re := by
  have hF := isFormOn_comp_linear (H := fun i => G i × W i) hT
    (fun i => LinearMap.fst (E) (G i) (W i))
  have key := bias_endo_le (p := p) _ hF Finset.univ
    (fun i => LinearMap.prod ((φ i).comp (LinearMap.snd (E) (G i) (W i))) 0)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  have e1 : biasE p E (fun z : ∀ i, G i × W i => T fun i => LinearMap.fst (E) (G i) (W i) (z i)) =
      biasE p E T := by
    unfold biasE
    exact expect_fst (g := fun x => psiE p E (T x))
  have e2 : biasE p E (fun z : ∀ i, G i × W i => T fun i => φ i (z i).2) =
      biasE p E (fun w : ∀ i, W i => T fun i => φ i (w i)) := by
    unfold biasE
    exact expect_snd (g := fun w : ∀ i, W i => psiE p E (T fun i => φ i (w i)))
  rw [e1] at key
  change (biasE p E T).re ≤ (biasE p E (fun z : ∀ i, G i × W i => T fun i => φ i (z i).2)).re at key
  rw [e2] at key
  exact key

theorem arank_comp_le_aux (hι : 2 ≤ Fintype.card ι) {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module (E) (W i)] [∀ i, Fintype (W i)] (T : (∀ i, G i) → E)
    (hT : IsFormOnE E Finset.univ T) (φ : ∀ i, W i →ₗ[E] G i) :
    arankE p E (fun w : ∀ i, W i => T fun i => φ i (w i)) ≤ arankE p E T := by
  have h := bias_le_bias_comp (p := p) T hT φ
  have pT := bias_re_pos (p := p) hι hT
  have hp1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
  have := Real.logb_le_logb_of_le hp1 pT h
  unfold arankE
  linarith

end Basic

section Quotient

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
  {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

lemma expect_off (c : ι) (K : (∀ j : {j // j ≠ c}, G j) → ℝ) :
    𝔼 x : ∀ i, G i, K (fun j => x j) = 𝔼 x', K x' := by
  rw [← Fintype.expect_equiv (Equiv.piSplitAt c G).symm
    (fun z : G c × (∀ j : {j // j ≠ c}, G j) => K z.2) _ (fun z => ?_)]
  · rw [← Finset.univ_product_univ, Finset.expect_product (f := fun i => K i.2)]
    simp only [Finset.expect_const Finset.univ_nonempty]
  · congr 1
    funext j
    simp [Equiv.piSplitAt, j.2]

/-- Indicator that the slice functional of `T` at `x` vanishes on the image `ψ_c`. -/
def indU {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (E) (H i)]
    (T : (∀ i, G i) → E) (c : ι) (ψc : H c →ₗ[E] G c) (x : ∀ i, G i) : ℝ :=
  @ite ℝ (∀ y : H c, T (Function.update x c (ψc y)) = 0) (Classical.propDecidable _) 1 0

lemma indU_update {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (E) (H i)]
    (T : (∀ i, G i) → E) (c : ι) (ψc : H c →ₗ[E] G c) (x : ∀ i, G i) (y : G c) :
    indU T c ψc (Function.update x c y) = indU T c ψc x := by
  have h : ∀ y1 : H c, Function.update (Function.update x c y) c (ψc y1) =
      Function.update x c (ψc y1) := fun y1 => Function.update_idem _ _ _
  unfold indU
  have hp : (∀ y1 : H c, T (Function.update (Function.update x c y) c (ψc y1)) = 0) ↔
      (∀ y1 : H c, T (Function.update x c (ψc y1)) = 0) := by
    simp only [h]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hp.1 h1) h2
  · exact absurd (hp.2 h2) h1
  · rfl

theorem bias_comp_eq {G' : ι → Type*} [∀ i, AddCommGroup (G' i)] [∀ i, Module (E) (G' i)]
    [∀ i, Fintype (G' i)] (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T)
    (ψ : ∀ i, G' i →ₗ[E] G i) (c : ι) (hψ : ∀ i, i ≠ c → Function.Bijective (ψ i)) :
    (biasE p E (fun w : ∀ i, G' i => T fun i => ψ i (w i))).re = 𝔼 x : ∀ i, G i, indU T c (ψ c) x := by
  classical
  have hform := isFormOn_comp_linear hT ψ
  rw [biasE_eq_expect_ind hform (Finset.mem_univ c), Complex.re_expect]
  -- rewrite the summand as `indU T c (ψ c) (Ψ w)`
  have h1 : ∀ w : ∀ i, G' i, (if (∀ y : G' c, T (fun i => ψ i (Function.update w c y i)) = 0)
      then (1 : ℂ) else 0).re = indU T c (ψ c) (fun i => ψ i (w i)) := by
    intro w
    have e : ∀ y : G' c, (fun i => ψ i (Function.update w c y i)) =
        Function.update (fun i => ψ i (w i)) c (ψ c y) := fun y => by
      funext j
      exact Function.apply_update (fun j v => ψ j v) w c y j
    simp only [e, indU]
    split_ifs <;> simp
  simp only [h1]
  -- the function `indU` only depends on the coordinates off `c`
  set K : (∀ j : {j // j ≠ c}, G j) → ℝ :=
    fun x' => indU T c (ψ c) ((Equiv.piSplitAt c G).symm (0, x')) with hK
  have hKx : ∀ x : ∀ i, G i, indU T c (ψ c) x = K (fun j => x j) := by
    intro x
    have : (Equiv.piSplitAt c G).symm (0, fun j : {j // j ≠ c} => x j) = Function.update x c 0 := by
      funext j
      by_cases hj : j = c
      · subst hj; simp [Equiv.piSplitAt]
      · simp [Equiv.piSplitAt, hj, Function.update_of_ne hj]
    rw [hK]
    simp only [this, indU_update]
  let χ : (∀ j : {j // j ≠ c}, G' j) ≃ (∀ j : {j // j ≠ c}, G j) :=
    Equiv.piCongrRight fun j => (LinearEquiv.ofBijective (ψ j) (hψ j j.2)).toEquiv
  calc 𝔼 w : ∀ i, G' i, indU T c (ψ c) (fun i => ψ i (w i))
      = 𝔼 w : ∀ i, G' i, K (χ (fun j => w j)) := by
        refine Finset.expect_congr rfl fun w _ => ?_
        rw [hKx]; rfl
    _ = 𝔼 w', K (χ w') := expect_off c (fun w' => K (χ w'))
    _ = 𝔼 x', K x' := Fintype.expect_equiv χ _ _ (fun _ => rfl)
    _ = 𝔼 x : ∀ i, G i, indU T c (ψ c) x := by
        rw [← expect_off c K]
        exact Finset.expect_congr rfl fun x _ => (hKx x).symm

lemma natCard_ann_mul {V : Type*} [AddCommGroup V] [Module (E) V] [Finite V]
    (U : Submodule (E) V) :
    Nat.card U.dualAnnihilator * Nat.card U = Nat.card V := by
  haveI : Module.Finite (E) V := Module.Finite.of_finite
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [Module.natCard_eq_pow_finrank (K := E) (V := V),
    Module.natCard_eq_pow_finrank (K := E) (V := U),
    Module.natCard_eq_pow_finrank (K := E) (V := U.dualAnnihilator), ← h, pow_add, mul_comm]

/-- The slice functional `y ↦ T(x with x_c := y)` of a form. -/
def Lx {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) (c : ι) (x : ∀ i, G i) :
    Module.Dual (E) (G c) where
  toFun y := T (Function.update x c y)
  map_add' a b := hT.2.1 c (Finset.mem_univ _) x a b
  map_smul' r a := by
    simpa using hT.2.2 c (Finset.mem_univ c) x r a

lemma Lx_apply {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) (c : ι)
    (x : ∀ i, G i) (y : G c) : Lx hT c x y = T (Function.update x c y) := rfl

lemma Lx_update_add {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) {c c₁ : ι}
    (hc : c₁ ≠ c) (x : ∀ i, G i) (a b : G c₁) :
    Lx hT c (Function.update x c₁ (a + b)) =
      Lx hT c (Function.update x c₁ a) + Lx hT c (Function.update x c₁ b) := by
  refine LinearMap.ext fun y => ?_
  simp only [Lx_apply, LinearMap.add_apply]
  have e : ∀ v, Function.update (Function.update x c₁ v) c y =
      Function.update (Function.update x c y) c₁ v := fun v => Function.update_comm hc _ _ _
  simp only [e]
  exact hT.2.1 c₁ (Finset.mem_univ _) _ a b

lemma indU_eq_Lx {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) (c : ι)
    {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (E) (H i)]
    (ψc : H c →ₗ[E] G c) (x : ∀ i, G i) :
    indU T c ψc x = @ite ℝ (Lx hT c x ∈ (LinearMap.range ψc).dualAnnihilator)
      (Classical.propDecidable _) 1 0 := by
  unfold indU
  have : (∀ y : H c, T (Function.update x c (ψc y)) = 0) ↔
      Lx hT c x ∈ (LinearMap.range ψc).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · rintro h _ ⟨y, rfl⟩; exact h y
    · intro h y; exact h _ ⟨y, rfl⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

open scoped Classical in
lemma fiber_le {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) {c c₁ : ι}
    (hc : c₁ ≠ c) (x : ∀ i, G i) (lam : Module.Dual (E) (G c)) :
    (Finset.univ.filter fun a : G c₁ => Lx hT c (Function.update x c₁ a) = lam).card ≤
      (Finset.univ.filter fun a : G c₁ => Lx hT c (Function.update x c₁ a) = 0).card := by
  classical
  by_cases hne : (Finset.univ.filter fun a : G c₁ => Lx hT c (Function.update x c₁ a) = lam).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    rw [Finset.mem_filter] at ha₀
    refine Finset.card_le_card_of_injOn (fun a => a - a₀) (fun a ha => ?_) (fun a _ b _ h => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := Lx_update_add hT hc x (a - a₀) a₀
      rw [sub_add_cancel] at h
      have h2 := ha.2
      rw [h] at h2
      have h3 := ha₀.2
      rw [h3] at h2
      simpa using h2
    · simpa using h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

open scoped Classical in
lemma expect_Lx_le {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) {c c₁ : ι}
    (hc : c₁ ≠ c) (lam : Module.Dual (E) (G c)) :
    𝔼 x : ∀ i, G i, (if Lx hT c x = lam then (1 : ℝ) else 0) ≤
      𝔼 x : ∀ i, G i, (if Lx hT c x = 0 then (1 : ℝ) else 0) := by
  classical
  rw [← expect_expect_update c₁ (fun x => if Lx hT c x = lam then (1 : ℝ) else 0),
    ← expect_expect_update c₁ (fun x => if Lx hT c x = 0 then (1 : ℝ) else 0)]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.sum_boole,
    Finset.sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast fiber_le hT hc x lam

open scoped Classical in
lemma indU_id_eq {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) (c : ι)
    (x : ∀ i, G i) :
    indU T c (LinearMap.id : G c →ₗ[E] G c) x = if Lx hT c x = 0 then (1 : ℝ) else 0 := by
  unfold indU
  have : (∀ y : G c, T (Function.update x c ((LinearMap.id : G c →ₗ[E] G c) y)) = 0) ↔
      Lx hT c x = 0 := by
    constructor
    · intro h; exact LinearMap.ext fun y => h y
    · intro h y; exact LinearMap.congr_fun h y
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

open scoped Classical in
theorem expect_indU_le {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T) {c c₁ : ι}
    (hc : c₁ ≠ c) {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (E) (H i)]
    (ψc : H c →ₗ[E] G c) :
    𝔼 x : ∀ i, G i, indU T c ψc x ≤
      (Nat.card (LinearMap.range ψc).dualAnnihilator : ℝ) *
        𝔼 x : ∀ i, G i, indU T c (LinearMap.id : G c →ₗ[E] G c) x := by
  have hfin : (((LinearMap.range ψc).dualAnnihilator : Submodule (E) (Module.Dual (E) (G c))) :
      Set (Module.Dual (E) (G c))).Finite := Set.toFinite _
  set A := hfin.toFinset with hA
  have hcard : (A.card : ℝ) = Nat.card (LinearMap.range ψc).dualAnnihilator := by
    rw [hA, ← Nat.card_eq_card_finite_toFinset]; rfl
  have h1 : ∀ x : ∀ i, G i, indU T c ψc x = ∑ lam ∈ A, if Lx hT c x = lam then (1 : ℝ) else 0 := by
    intro x
    rw [indU_eq_Lx hT c ψc x, Finset.sum_ite_eq]
    have : Lx hT c x ∈ A ↔ Lx hT c x ∈ (LinearMap.range ψc).dualAnnihilator := by
      rw [hA, Set.Finite.mem_toFinset]; rfl
    split_ifs with h2 h3 h3
    · rfl
    · exact absurd (this.2 h2) h3
    · exact absurd (this.1 h3) h2
    · rfl
  simp only [h1, indU_id_eq hT c]
  rw [Finset.expect_sum_comm, ← hcard]
  calc _ ≤ ∑ lam ∈ A, 𝔼 x : ∀ i, G i, (if Lx hT c x = 0 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun lam _ => expect_Lx_le hT hc lam
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem lem_analytic_quotient_aux (k : ℕ) (hk : 1 ≤ k)
    {G G' : Fin (k + 1) → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module (E) (G i)]
    [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module (E) (G' i)]
    [∀ i, Fintype (G' i)] (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T)
    (ψ : ∀ i, G' i →ₗ[E] G i) (hψ : ∀ i, i ≠ Fin.last k → Function.Bijective (ψ i))
    (hlast : Function.Injective (ψ (Fin.last k))) :
    arankE p E T - Module.finrank (E) (G (Fin.last k)) +
        Module.finrank (E) (G' (Fin.last k)) ≤
      arankE p E (fun w : ∀ i, G' i => T fun i => ψ i (w i)) := by
  classical
  set c : Fin (k + 1) := Fin.last k with hc
  have hc1 : (0 : Fin (k + 1)) ≠ c := by
    intro h
    have := congrArg Fin.val h
    simp [hc] at this
    omega
  have hcard : 2 ≤ Fintype.card (Fin (k + 1)) := by simp; omega
  have hform := isFormOn_comp_linear hT ψ
  have e1 := bias_comp_eq (p := p) T hT ψ c hψ
  have e2 := bias_comp_eq (p := p) T hT (fun i => (LinearMap.id : G i →ₗ[E] G i)) c
    (fun i _ => Function.bijective_id)
  have hle := expect_indU_le hT hc1 (ψ c)
  rw [← e1] at hle
  have e3 : (fun w : ∀ i, G i => T fun i => (LinearMap.id : G i →ₗ[E] G i) (w i)) = T := rfl
  rw [e3] at e2
  rw [← e2] at hle
  -- cardinalities
  set N := Nat.card (LinearMap.range (ψ c)).dualAnnihilator with hN
  have hmul := natCard_ann_mul (LinearMap.range (ψ c))
  have hU : Nat.card (LinearMap.range (ψ c)) = Nat.card (G' c) :=
    (Nat.card_congr (LinearEquiv.ofInjective (ψ c) hlast).toEquiv).symm
  rw [hU] at hmul
  haveI : Module.Finite (E) (G c) := Module.Finite.of_finite
  haveI : Module.Finite (E) (G' c) := Module.Finite.of_finite
  have hG := Module.natCard_eq_pow_finrank (K := E) (V := G c)
  have hG' := Module.natCard_eq_pow_finrank (K := E) (V := G' c)
  rw [Nat.card_eq_fintype_card (α := E)] at hG hG'
  have hNpos : 0 < N := by
    rw [hN]
    exact Nat.card_pos
  have hreal : (N : ℝ) * (Fintype.card E : ℝ) ^ Module.finrank (E) (G' c) =
      (Fintype.card E : ℝ) ^ Module.finrank (E) (G c) := by
    rw [hG', hG] at hmul
    exact_mod_cast hmul
  have hp1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
  have hp0 : (0 : ℝ) < Fintype.card E := by linarith
  have hlogN : Real.logb (Fintype.card E) N + Module.finrank (E) (G' c) = Module.finrank (E) (G c) := by
    have h := congrArg (Real.logb (Fintype.card E)) hreal
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one hp1] at h
    linarith
  have pT := bias_re_pos (p := p) hcard hT
  have pT' := bias_re_pos (p := p) hcard hform
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have := Real.logb_le_logb_of_le hp1 pT' hle
  rw [Real.logb_mul hNr.ne' pT.ne'] at this
  unfold arankE
  linarith

end Quotient


/-! ## Statements parallel to `ChenYePartial` -/

theorem arank_add_leE (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module E (G i)] [∀ i, Fintype (G i)] (S T : (∀ i, G i) → E)
    (hS : IsFormOnE E Finset.univ S) (hT : IsFormOnE E Finset.univ T) :
    arankE p E (fun x => S x + T x) ≤ arankE p E S + arankE p E T :=
  arank_add_le_aux hι S T hS hT

theorem arank_comp_leE (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {G W : ι → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module E (G i)] [∀ i, Fintype (G i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module E (W i)] [∀ i, Fintype (W i)] (T : (∀ i, G i) → E)
    (hT : IsFormOnE E Finset.univ T) (φ : ∀ i, W i →ₗ[E] G i) :
    arankE p E (fun w : ∀ i, W i => T fun i => φ i (w i)) ≤ arankE p E T :=
  arank_comp_le_aux hι T hT φ

theorem lem_analytic_quotientE (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] (k : ℕ) (hk : 1 ≤ k)
    {G G' : Fin (k + 1) → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
    [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module E (G' i)]
    [∀ i, Fintype (G' i)] (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T)
    (ψ : ∀ i, G' i →ₗ[E] G i) (hψ : ∀ i, i ≠ Fin.last k → Function.Bijective (ψ i))
    (hlast : Function.Injective (ψ (Fin.last k))) :
    arankE p E T - Module.finrank E (G (Fin.last k)) +
        Module.finrank E (G' (Fin.last k)) ≤
      arankE p E (fun w : ∀ i, G' i => T fun i => ψ i (w i)) :=
  lem_analytic_quotient_aux k hk T hT ψ hψ hlast

end RestrictedKAP.PIT.ChenYe.E
