module

public import RestrictedKAP.PIT.ChenYeSchur2
public import RestrictedKAP.PIT.ChenYeKernelInterp
public import RestrictedKAP.PIT.ChenYeLovett
public import RestrictedKAP.PIT.ChenYeAllFour

/-!
# `lem_kernel` and `prop_all_ge_four` (Chen–Ye, Lemma `lem:kernel`, Prop. `prop:all` (ii))
-/

@[expose] public noncomputable section
set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.ChenYe.AllFour2

open RestrictedAPInverse RestrictedKAP.PIT.ChenYe RestrictedKAP.PIT.ChenYe.Partial
  RestrictedKAP.PIT.ChenYe.Schur2

/-! ## Sub-biases -/

section SubBias

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- the point with coordinates `z` on `J` and `x` elsewhere -/
def mg (J : Finset ι) (z : ∀ i : J, G i) (x : ∀ i, G i) : ∀ i, G i :=
  fun i => if h : i ∈ J then z ⟨i, h⟩ else x i

lemma mg_update (J : Finset ι) (z : ∀ i : J, G i) (x : ∀ i, G i) (i : J) (v : G i) :
    mg J (Function.update z i v) x = Function.update (mg J z x) (i : ι) v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [mg]
  · rw [Function.update_of_ne hj]
    unfold mg
    split_ifs with h
    · exact Function.update_of_ne (fun e => hj (congrArg Subtype.val e)) _ _
    · rfl

lemma isFormOn_mg {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T) (J : Finset ι)
    (x : ∀ i, G i) : IsFormOn p Finset.univ (fun z : ∀ i : J, G i => T (mg J z x)) := by
  refine ⟨fun y z h => ?_, fun i _ z u v => ?_⟩
  · have : y = z := funext fun i => h i (Finset.mem_univ _)
    rw [this]
  · simp only [mg_update]
    exact hT.2 _ (Finset.mem_univ _) _ _ _

lemma expect_mg (J : Finset ι) (f : (∀ i, G i) → ℂ) (x : ∀ i, G i) :
    𝔼 z : (∀ i : J, G i), f (mg J z x) = 𝔼 w : ∀ i, G i, f (J.piecewise w x) := by
  rw [← Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) G).symm
    (fun q => f (mg J q.1 x)) _ (fun q => ?_)]
  · rw [← Finset.univ_product_univ, Finset.expect_product (f := fun q => f (mg J q.1 x))]
    simp only [Finset.expect_const Finset.univ_nonempty]
  · congr 1
    funext i
    by_cases h : i ∈ J <;> simp [mg, Equiv.piEquivPiSubtypeProd, h]

lemma expect_insert (J : Finset ι) {c : ι} (hc : c ∉ J) (f : (∀ i, G i) → ℂ) (x : ∀ i, G i) :
    𝔼 w : ∀ i, G i, f ((insert c J).piecewise w x) =
      𝔼 y : G c, 𝔼 w : ∀ i, G i, f (J.piecewise w (Function.update x c y)) := by
  rw [Finset.expect_comm,
    ← Mil26E.expect_expect_update c (fun w => f ((insert c J).piecewise w x))]
  refine Finset.expect_congr rfl fun w _ => Finset.expect_congr rfl fun y _ => ?_
  congr 1
  funext i
  by_cases hi : i = c
  · subst hi; simp [hc]
  · by_cases hJ : i ∈ J <;> simp [Finset.piecewise, hi, hJ]

/-- the bias of `T` on the sub-product over `J` (other coordinates fixed at `x`) -/
def sb (p : ℕ) (J : Finset ι) (T : (∀ i, G i) → ZMod p) (x : ∀ i, G i) : ℝ :=
  (𝔼 w : ∀ i, G i, ep p (T (J.piecewise w x))).re

lemma subARank_eq (J : Finset ι) (T : (∀ i, G i) → ZMod p) (x : ∀ i, G i) :
    subARank p J T x = -Real.logb p (sb p J T x) := by
  unfold subARank arank bias sb
  rw [← expect_mg J (fun v => ep p (T v)) x]
  rfl

lemma sb_pos {J : Finset ι} (hJ : 2 ≤ J.card) {T : (∀ i, G i) → ZMod p}
    (hT : IsFormOn p Finset.univ T) (x : ∀ i, G i) : 0 < sb p J T x := by
  unfold sb
  rw [← expect_mg J (fun v => ep p (T v)) x]
  exact Lovett.bias_re_pos (by rw [Fintype.card_coe]; exact hJ) (isFormOn_mg hT J x)

lemma p_one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

lemma subARank_le_of_le (J : Finset ι) (T : (∀ i, G i) → ZMod p) (x : ∀ i, G i) (B : ℝ)
    (h : (p : ℝ) ^ (-B) ≤ sb p J T x) : subARank p J T x ≤ B := by
  have hp1 := p_one_lt (p := p)
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-B) := Real.rpow_pos_of_pos (by linarith) _
  have := Real.logb_le_logb_of_le hp1 hpos h
  rw [Real.logb_rpow (by linarith) (by linarith)] at this
  rw [subARank_eq]
  linarith

lemma le_sb_of_subARank {J : Finset ι} (hJ : 2 ≤ J.card) {T : (∀ i, G i) → ZMod p}
    (hT : IsFormOn p Finset.univ T) (x : ∀ i, G i) (B : ℝ) (h : subARank p J T x ≤ B) :
    (p : ℝ) ^ (-B) ≤ sb p J T x := by
  have hp1 := p_one_lt (p := p)
  have hpos := sb_pos hJ hT x
  rw [subARank_eq] at h
  calc (p : ℝ) ^ (-B) ≤ (p : ℝ) ^ (Real.logb p (sb p J T x)) :=
        Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    _ = sb p J T x := Real.rpow_logb (by linarith) (by linarith) hpos

lemma sb_insert (J : Finset ι) {c : ι} (hc : c ∉ J) (T : (∀ i, G i) → ZMod p) (x : ∀ i, G i) :
    sb p (insert c J) T x = 𝔼 y : G c, sb p J T (Function.update x c y) := by
  unfold sb
  rw [expect_insert J hc (fun v => ep p (T v)) x, Complex.re_expect]

lemma arank_eq_sb (T : (∀ i, G i) → ZMod p) (x : ∀ i, G i) :
    arank p T = -Real.logb p (sb p Finset.univ T x) := by
  unfold arank bias sb
  simp

end SubBias

/-! ## Functions affine in each coordinate -/

section Affine

variable {p : ℕ} [Fact p.Prime] {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
  {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] (E : κ ↪ ι)

/-- `f` is affine in the coordinate `i` -/
def AffAt (f : (∀ i, G i) → ZMod p) (i : ι) : Prop :=
  ∀ (x : ∀ j, G j) (b c d : G i), f (Function.update x i (b + c - d)) =
    f (Function.update x i b) + f (Function.update x i c) - f (Function.update x i d)

lemma aff_line {f : (∀ i, G i) → ZMod p} {i : ι} (hf : AffAt f i) (P : ∀ j, G j) (b v : G i)
    (u : ZMod p) :
    f (Function.update P i (b + u • v)) = f (Function.update P i b) +
      u * (f (Function.update P i (b + v)) - f (Function.update P i b)) := by
  let h : G i →+ ZMod p :=
    { toFun := fun v => f (Function.update P i (b + v)) - f (Function.update P i b)
      map_zero' := by simp
      map_add' := fun v v' => by
        have := hf P (b + v) (b + v') b
        have e : b + v + (b + v') - b = b + (v + v') := by abel
        rw [e] at this
        rw [this]; ring }
  have h1 : h (u • v) = u * h v := by
    exact (AddMonoidHom.toZModLinearMap p h).map_smul u v
  have h2 : f (Function.update P i (b + u • v)) = f (Function.update P i b) + h (u • v) := by
    show f (Function.update P i (b + u • v)) = f (Function.update P i b) +
      (f (Function.update P i (b + u • v)) - f (Function.update P i b))
    ring
  rw [h2, h1]; rfl

/-- the point `a + 𝟙_K ⊙ w` -/
def mix (a w : ∀ i, G i) (K : Finset κ) : ∀ i, G i :=
  fun i => if i ∈ K.map E then a i + w i else a i

/-- the coefficient of `u^J` in `f (a + u ⊙ w)` -/
def cf (f : (∀ i, G i) → ZMod p) (a w : ∀ i, G i) (J : Finset κ) : ZMod p :=
  ∑ K ∈ J.powerset, (-1) ^ (J \ K).card * f (mix E a w K)

lemma mix_insert (a w : ∀ i, G i) {r : κ} {K : Finset κ} (hr : r ∉ K) :
    mix E a w (insert r K) = mix E (Function.update a (E r) (a (E r) + w (E r))) w K := by
  funext i
  have hnot : E r ∉ K.map E := by simpa using hr
  by_cases hi : i = E r
  · subst hi; simp [mix, hr]
  · simp [mix, Finset.map_insert, hi]

lemma cf_insert (f : (∀ i, G i) → ZMod p) (a w : ∀ i, G i) {r : κ} {J : Finset κ} (hr : r ∉ J) :
    cf E f a w (insert r J) =
      cf E f (Function.update a (E r) (a (E r) + w (E r))) w J - cf E f a w J := by
  unfold cf
  rw [Finset.sum_powerset_insert hr, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKJ := Finset.mem_powerset.1 hK
  have hrK : r ∉ K := fun h => hr (hKJ h)
  have e1 : insert r J \ K = insert r (J \ K) := Finset.insert_sdiff_of_notMem _ hrK
  have e2 : insert r J \ insert r K = J \ K := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h1, ?_⟩
      rintro (h | h)
      · exact hr (h ▸ h1)
      · exact h2 h
  rw [e1, e2, Finset.card_insert_of_notMem (by simp [hr]), mix_insert E a w hrK, pow_succ]
  ring

lemma aff_expand_aux {f : (∀ i, G i) → ZMod p} (hf : ∀ r, AffAt f (E r)) (w : ∀ i, G i)
    (uu : ι → ZMod p) (R : Finset κ) :
    ∀ a : ∀ i, G i, f (fun i => if i ∈ R.map E then a i + uu i • w i else a i) =
      ∑ J ∈ R.powerset, (∏ i ∈ J, uu (E i)) * cf E f a w J := by
  induction R using Finset.induction_on with
  | empty =>
    intro a
    have : mix E a w ∅ = a := by funext i; simp [mix]
    simp [cf, this]
  | insert r R hr ih =>
    intro a
    have hnot : E r ∉ R.map E := by simpa using hr
    set P : ∀ i, G i := fun i => if i ∈ R.map E then a i + uu i • w i else a i with hP
    have hP1 : (fun i => if i ∈ (insert r R).map E then a i + uu i • w i else a i) =
        Function.update P (E r) (a (E r) + uu (E r) • w (E r)) := by
      funext i
      by_cases hi : i = E r
      · subst hi; simp
      · simp [hP, Finset.map_insert, hi, Function.update_of_ne hi]
    have hPr : P (E r) = a (E r) := by simp only [hP]; exact if_neg hnot
    have e1 : Function.update P (E r) (a (E r)) = P := by
      rw [← hPr]; exact Function.update_eq_self _ _
    have e2 : Function.update P (E r) (a (E r) + w (E r)) =
        fun i => if i ∈ R.map E then
          (Function.update a (E r) (a (E r) + w (E r))) i + uu i • w i
          else (Function.update a (E r) (a (E r) + w (E r))) i := by
      funext i
      by_cases hi : i = E r
      · subst hi; simp only [Function.update_self, hnot, if_false]
      · simp only [Function.update_of_ne hi, hP]
    rw [hP1, aff_line (hf r), e1, e2, ih a, ih (Function.update a (E r) (a (E r) + w (E r))),
      Finset.sum_powerset_insert hr, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hrJ : r ∉ J := fun h => hr (Finset.mem_powerset.1 hJ h)
    rw [Finset.prod_insert hrJ, cf_insert E f a w hrJ]
    ring

lemma aff_expand {f : (∀ i, G i) → ZMod p} (hf : ∀ r, AffAt f (E r)) (a w : ∀ i, G i)
    (uu : ι → ZMod p) (h0 : ∀ i, i ∉ Finset.univ.map E → uu i = 0) :
    f (fun i => a i + uu i • w i) = ∑ J : Finset κ, (∏ i ∈ J, uu (E i)) * cf E f a w J := by
  have := aff_expand_aux E hf w uu Finset.univ a
  rw [Finset.powerset_univ] at this
  rw [← this]
  congr 1
  funext i
  by_cases hi : i ∈ Finset.univ.map E
  · simp [hi]
  · rw [if_neg hi, h0 i hi, zero_smul, add_zero]

lemma mix_congr {a w w' : ∀ i, G i} {K : Finset κ} (h : ∀ i ∈ K.map E, w i = w' i) :
    mix E a w K = mix E a w' K := by
  funext i
  by_cases hi : i ∈ K.map E
  · simp only [mix, if_pos hi, h i hi]
  · simp only [mix, if_neg hi]

lemma cf_congr (f : (∀ i, G i) → ZMod p) {a w w' : ∀ i, G i} {J : Finset κ}
    (h : ∀ i ∈ J.map E, w i = w' i) : cf E f a w J = cf E f a w' J := by
  unfold cf
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [mix_congr E fun i hi => h i (Finset.map_subset_map.2 (Finset.mem_powerset.1 hK) hi)]

lemma mix_update_a (a w : ∀ i, G i) {r : κ} {K : Finset κ} (hr : r ∉ K) (b : G (E r)) :
    mix E (Function.update a (E r) b) w K = Function.update (mix E a w K) (E r) b := by
  funext i
  have hnot : E r ∉ K.map E := by simpa using hr
  by_cases hi : i = E r
  · subst hi; simp [mix, hr]
  · simp [mix, Function.update_of_ne hi]

lemma cf_update_insert (f : (∀ i, G i) → ZMod p) (a w : ∀ i, G i) {r : κ} {J : Finset κ}
    (hr : r ∉ J) (c : G (E r)) :
    cf E f a (Function.update w (E r) c) (insert r J) =
      ∑ K ∈ J.powerset, (-1) ^ (J \ K).card *
        f (Function.update (mix E a w K) (E r) (a (E r) + c)) - cf E f a w J := by
  have hne : ∀ K : Finset κ, r ∉ K → ∀ i ∈ K.map E, Function.update w (E r) c i = w i := by
    intro K hK i hi
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hK (by simpa using hi)
  rw [cf_insert E f a _ hr]
  simp only [Function.update_self]
  congr 1
  · unfold cf
    refine Finset.sum_congr rfl fun K hK => ?_
    have hrK : r ∉ K := fun h => hr (Finset.mem_powerset.1 hK h)
    rw [mix_update_a E _ _ hrK, mix_congr E (hne K hrK)]
  · exact cf_congr E f (hne J hr)

lemma cf_form {f : (∀ i, G i) → ZMod p} (hf : ∀ r, AffAt f (E r)) (a : ∀ i, G i)
    (J : Finset κ) : IsFormOn p (J.map E) (fun w => cf E f a w J) := by
  refine ⟨fun w w' h => cf_congr E f h, fun i hi w u v => ?_⟩
  obtain ⟨r, hrJ, rfl⟩ := Finset.mem_map.1 hi
  obtain ⟨J', hr', rfl⟩ : ∃ J', r ∉ J' ∧ J = insert r J' :=
    ⟨J.erase r, Finset.notMem_erase r J, (Finset.insert_erase hrJ).symm⟩
  simp only [cf_update_insert E f a w hr']
  have hterm : ∀ K ∈ J'.powerset, (-1 : ZMod p) ^ (J' \ K).card *
      f (Function.update (mix E a w K) (E r) (a (E r) + (u + v))) =
      (-1) ^ (J' \ K).card * f (Function.update (mix E a w K) (E r) (a (E r) + u)) +
      (-1) ^ (J' \ K).card * f (Function.update (mix E a w K) (E r) (a (E r) + v)) -
      (-1) ^ (J' \ K).card * f (mix E a w K) := by
    intro K hK
    have hrK : r ∉ K := fun h => hr' (Finset.mem_powerset.1 hK h)
    have hnot : E r ∉ K.map E := by simpa using hrK
    have h1 := hf r (mix E a w K) (a (E r) + u) (a (E r) + v) (a (E r))
    have e : a (E r) + u + (a (E r) + v) - a (E r) = a (E r) + (u + v) := by abel
    have e2 : Function.update (mix E a w K) (E r) (a (E r)) = mix E a w K := by
      have : mix E a w K (E r) = a (E r) := by simp [mix, hrK]
      rw [← this]; exact Function.update_eq_self _ _
    rw [e, e2] at h1
    rw [h1]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold cf
  ring

end Affine

/-! ## Coordinates of `lem:kernel` -/

section Coords

variable {p : ℕ} {k l : ℕ}

/-- the embedding of the `X`-coordinates -/
def EX (k l : ℕ) : Fin k ↪ Fin (k + 1 + l) :=
  ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] lemma EX_val (i : Fin k) : ((EX k l i : Fin (k + 1 + l)) : ℕ) = i.1 := rfl

lemma EX_ne_kY (i : Fin k) : EX k l i ≠ kY k l := by
  intro h
  have := congrArg Fin.val h
  have h2 := i.2
  simp [kY] at this
  omega

lemma EX_notin_kW (i : Fin k) : EX k l i ∉ kW k l := by
  have h2 := i.2
  simp only [kW, Finset.mem_filter, Finset.mem_univ, true_and, EX_val]
  omega

lemma kY_notin_kW : kY k l ∉ kW k l := by simp [kW, kY]

lemma i_casesK (i : Fin (k + 1 + l)) :
    (∃ j : Fin k, EX k l j = i) ∨ i = kY k l ∨ i ∈ kW k l := by
  rcases lt_trichotomy i.val k with h | h | h
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (by simp [kW, h]))

lemma kX_eq_map : kX k l = Finset.univ.map (EX k l) := by
  ext i
  simp only [kX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · rintro ⟨j, rfl⟩; exact j.2

lemma ne_kY_of_mem_map {J : Finset (Fin k)} {i : Fin (k + 1 + l)} (h : i ∈ J.map (EX k l)) :
    i ≠ kY k l := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
  exact EX_ne_kY j

lemma notin_kW_of_mem_map {J : Finset (Fin k)} {i : Fin (k + 1 + l)} (h : i ∈ J.map (EX k l)) :
    i ∉ kW k l := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
  exact EX_notin_kW j

/-- extension by zero of `u : F^k` -/
def extk (u : Fin k → ZMod p) (i : Fin (k + 1 + l)) : ZMod p :=
  if h : i.val < k then u ⟨i.val, h⟩ else 0

lemma extk_EX (u : Fin k → ZMod p) (j : Fin k) : extk (l := l) u (EX k l j) = u j := by
  simp [extk]

lemma extk_zero (u : Fin k → ZMod p) (i : Fin (k + 1 + l)) (hi : i ∉ Finset.univ.map (EX k l)) :
    extk u i = 0 := by
  unfold extk
  split_ifs with h
  · exact absurd (Finset.mem_map.2 ⟨(⟨i.val, h⟩ : Fin k), Finset.mem_univ _, Fin.ext rfl⟩) hi
  · rfl

end Coords

/-! ## The polynomial matrix `L(a + u ⊙ w)` -/

section LP

variable {p : ℕ} [Fact p.Prime] {k l : ℕ} {G : Fin (k + 1 + l) → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {ρ γ : Type} [Fintype ρ] [Fintype γ]
  (L : ρ → (∀ i, G i) → ZMod p) (a : ∀ i, G i) (bW : γ → G (kY k l))

/-- the entry `(s, t)` of the matrix of `L` at a point -/
def fL (s : ρ) (t : γ) : (∀ i, G i) → ZMod p :=
  fun v => L s (Function.update v (kY k l) (bW t))

lemma fL_aff (hL : ∀ s r, AffAt (L s) (EX k l r)) (s : ρ) (t : γ) (r : Fin k) :
    AffAt (fL L bW s t) (EX k l r) := by
  intro x b c d
  unfold fL
  simp only [Function.update_comm (EX_ne_kY (l := l) r)]
  exact hL s r _ b c d

/-- The polynomial matrix `L(a + u ⊙ w)` in the variables `u`. -/
def Lpoly (w : ∀ i, G i) : Matrix ρ γ (MvPolynomial (Fin k) (ZMod p)) :=
  Matrix.of fun s t => ∑ J : Finset (Fin k),
    MvPolynomial.monomial (Schur2.sq J) (cf (EX k l) (fL L bW s t) a w J)

lemma coeff_Lpoly (w : ∀ i, G i) (s : ρ) (t : γ) (J : Finset (Fin k)) :
    (Lpoly L a bW w s t).coeff (Schur2.sq J) = cf (EX k l) (fL L bW s t) a w J := by
  classical
  simp only [Lpoly, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single J]
  · simp
  · intro J' _ hJ'
    have : Schur2.sq J' ≠ Schur2.sq J := fun h => hJ' (sq_injective h)
    simp [this]
  · simp

lemma constantCoeff_Lpoly (w : ∀ i, G i) (s : ρ) (t : γ) :
    MvPolynomial.constantCoeff (Lpoly L a bW w s t) =
      L s (Function.update a (kY k l) (bW t)) := by
  classical
  have h0 : Schur2.sq (∅ : Finset (Fin k)) = 0 := by simp [Schur2.sq]
  have h := coeff_Lpoly L a bW w s t ∅
  rw [h0, ← MvPolynomial.constantCoeff_eq] at h
  rw [h]
  have : mix (EX k l) a w ∅ = a := by funext i; simp [mix]
  simp [cf, this, fL]

lemma degreeOf_Lpoly (w : ∀ i, G i) (s : ρ) (t : γ) (v : Fin k) :
    MvPolynomial.degreeOf v (Lpoly L a bW w s t) ≤ 1 := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  simp only [Lpoly, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm
  obtain ⟨J, -, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have : Schur2.sq J = m := by
    by_contra h
    exact hJ (by simp [h])
  subst this
  rw [sq_apply]
  split_ifs <;> simp

lemma aeval_Lpoly (hL : ∀ s r, AffAt (L s) (EX k l r)) (w : ∀ i, G i) (s : ρ) (t : γ)
    (u : Fin k → ZMod p) :
    MvPolynomial.aeval u (Lpoly L a bW w s t) =
      L s (Function.update (fun i => a i + extk u i • w i) (kY k l) (bW t)) := by
  classical
  have h := aff_expand (EX k l) (fL_aff L bW hL s t) a w (extk u) (extk_zero u)
  simp only [extk_EX] at h
  show _ = fL L bW s t _
  rw [h]
  simp only [Lpoly, Matrix.of_apply, map_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finsupp.prod_of_support_subset (Schur2.sq J) (s := J) ?_ _ (fun i _ => pow_zero _)]
  · simp [sq_apply, mul_comm]
  · intro i hi
    rw [Finsupp.mem_support_iff, sq_apply] at hi
    by_contra h
    simp [h] at hi

end LP

/-! ## The kernel projector as a matrix of power series depending on the point -/

section PS

variable {p : ℕ} [Fact p.Prime] {k l : ℕ} {G : Fin (k + 1 + l) → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {ℓ m' n' : ℕ}
  (L : Fin ℓ ⊕ Fin m' → (∀ i, G i) → ZMod p) (a : ∀ i, G i)
  (bW : Fin ℓ ⊕ Fin n' → G (kY k l))

/-- `L(a + u ⊙ w)` as a matrix of power series in `u` depending on `w` -/
def MPk : Matrix (Fin ℓ ⊕ Fin m') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)) :=
  Matrix.of fun s t w => ((Lpoly L a bW w s t : MvPolynomial (Fin k) (ZMod p)) :
    MvPowerSeries (Fin k) (ZMod p))

lemma sqfreeCoeff_MPk (J : Finset (Fin k)) (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n')
    (w : ∀ i, G i) :
    sqfreeCoeff J (MPk L a bW s t w) = cf (EX k l) (fL L bW s t) a w J := by
  show MvPowerSeries.coeff (Schur2.sq J) ((Lpoly L a bW w s t : MvPolynomial (Fin k)
    (ZMod p)) : MvPowerSeries (Fin k) (ZMod p)) = _
  rw [MvPolynomial.coeff_coe]
  exact coeff_Lpoly L a bW w s t J

/-- `det A` -/
def dK : (∀ i, G i) → MvPowerSeries (Fin k) (ZMod p) := (MPk L a bW).toBlocks₁₁.det

/-- `(det A)⁻¹` -/
def dKinv : (∀ i, G i) → MvPowerSeries (Fin k) (ZMod p) := fun w => (dK L a bW w)⁻¹

/-- `A⁻¹ B` -/
def XPi : Matrix (Fin ℓ) (Fin n') ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)) :=
  (dKinv L a bW • (MPk L a bW).toBlocks₁₁.adjugate) * (MPk L a bW).toBlocks₁₂

/-- the kernel projector `P` -/
def PPi : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)) :=
  Matrix.fromBlocks 0 (-(XPi L a bW)) 0 1

/-- `1 - P` -/
def EPi : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)) :=
  Matrix.fromBlocks 1 (XPi L a bW) 0 0

lemma one_sub_PPi : 1 - PPi L a bW = EPi L a bW := by
  unfold PPi EPi
  rw [← Matrix.fromBlocks_one]
  refine Matrix.ext fun s t => ?_
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
      sub_zero, sub_self, sub_neg_eq_add, zero_add]

variable {L a bW}
variable (hL : ∀ s r, AffAt (L s) (EX k l r))
  (hnorm : ∀ s t, L s (Function.update a (kY k l) (bW t)) =
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
      (Fin ℓ ⊕ Fin n') (ZMod p)) s t)

include hL in
lemma MPk_mem (s : Fin ℓ ⊕ Fin m') (t : Fin ℓ ⊕ Fin n') :
    MPk L a bW s t ∈ Good (EX k l) p G := by
  intro J
  refine isFormOn_congr (cf_form (EX k l) (fL_aff L bW hL s t) a J) rfl (fun w => ?_)
  rw [sqfreeCoeff_MPk]

include hnorm in
lemma dK_cc (w : ∀ i, G i) : MvPowerSeries.constantCoeff (dK L a bW w) = 1 := by
  let ψ : ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)) →+* ZMod p :=
    MvPowerSeries.constantCoeff.comp (Pi.evalRingHom (fun _ : (∀ i, G i) =>
      MvPowerSeries (Fin k) (ZMod p)) w)
  have h1 : ψ (dK L a bW) = MvPowerSeries.constantCoeff (dK L a bW w) := rfl
  rw [← h1, dK, RingHom.map_det]
  have : ψ.mapMatrix (MPk L a bW).toBlocks₁₁ = 1 := by
    ext s t
    show MvPowerSeries.constantCoeff (MPk L a bW (Sum.inl s) (Sum.inl t) w) = _
    unfold MPk
    simp only [Matrix.of_apply, cc_coe, constantCoeff_Lpoly, hnorm]
    simp [Matrix.one_apply]
  rw [this]; simp

include hL in
lemma dK_mem : dK L a bW ∈ Good (EX k l) p G :=
  subring_det_mem _ _ fun s t => MPk_mem hL (Sum.inl s) (Sum.inl t)

include hL hnorm in
lemma dKinv_mem : dKinv L a bW ∈ Good (EX k l) p G :=
  good_inv (EX k l) (dK_mem hL) (dK_cc hnorm)

include hL hnorm in
lemma XPi_mem : ∀ i j, XPi L a bW i j ∈ Good (EX k l) p G :=
  subring_mul_mem _ _ _ (subring_smul_mem _ _ (dKinv_mem hL hnorm) _
    (subring_adj_mem _ _ fun s t => MPk_mem hL (Sum.inl s) (Sum.inl t)))
    (fun s t => MPk_mem hL (Sum.inl s) (Sum.inr t))

include hL hnorm in
lemma PPi_mem : ∀ s t, PPi L a bW s t ∈ Good (EX k l) p G := by
  intro s t
  rcases s with s | s <;> rcases t with t | t
  · exact (Good (EX k l) p G).zero_mem
  · exact (Good (EX k l) p G).neg_mem (XPi_mem hL hnorm s t)
  · exact (Good (EX k l) p G).zero_mem
  · show (1 : Matrix (Fin n') (Fin n') _) s t ∈ _
    rw [Matrix.one_apply]
    split_ifs
    · exact (Good (EX k l) p G).one_mem
    · exact (Good (EX k l) p G).zero_mem

include hL hnorm in
lemma EPi_mem : ∀ s t, EPi L a bW s t ∈ Good (EX k l) p G := by
  intro s t
  rcases s with s | s <;> rcases t with t | t
  · show (1 : Matrix (Fin ℓ) (Fin ℓ) _) s t ∈ _
    rw [Matrix.one_apply]
    split_ifs
    · exact (Good (EX k l) p G).one_mem
    · exact (Good (EX k l) p G).zero_mem
  · exact XPi_mem hL hnorm s t
  · exact (Good (EX k l) p G).zero_mem
  · exact (Good (EX k l) p G).zero_mem

lemma PPi_eval (w : ∀ i, G i) (s t : Fin ℓ ⊕ Fin n') :
    PPi L a bW s t w =
      kernelProjector (Lpoly L a bW w).toBlocks₁₁ (Lpoly L a bW w).toBlocks₁₂ s t := by
  let ψ : ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p)) →+* MvPowerSeries (Fin k) (ZMod p) :=
    Pi.evalRingHom (fun _ : (∀ i, G i) => MvPowerSeries (Fin k) (ZMod p)) w
  set A := (MPk L a bW).toBlocks₁₁ with hAdef
  set B := (MPk L a bW).toBlocks₁₂ with hBdef
  have hA : A.map ψ = (Lpoly L a bW w).toBlocks₁₁.map
      (fun x => (x : MvPowerSeries (Fin k) (ZMod p))) := rfl
  have hB : B.map ψ = (Lpoly L a bW w).toBlocks₁₂.map
      (fun x => (x : MvPowerSeries (Fin k) (ZMod p))) := rfl
  have hadj : A.adjugate.map ψ = (A.map ψ).adjugate := RingHom.map_adjugate ψ A
  have hs : (dKinv L a bW • A.adjugate).map ψ = ψ (dKinv L a bW) • (A.map ψ).adjugate := by
    rw [← hadj]
    ext i j
    simp [Matrix.map_apply]
  have h1 : (XPi L a bW).map ψ = ψ (dKinv L a bW) • (A.map ψ).adjugate * B.map ψ := by
    unfold XPi
    rw [Matrix.map_mul, hs]
  have hd : ψ (dKinv L a bW) = ((A.map ψ).det)⁻¹ := by
    show (dK L a bW w)⁻¹ = _
    congr 1
    show ψ (A.det) = _
    rw [RingHom.map_det]
    rfl
  rw [hd, hA, hB] at h1
  rcases s with s | s <;> rcases t with t | t
  · simp [PPi, kernelProjector]
  · have h2 := congrFun (congrFun h1 s) t
    simp only [Matrix.map_apply] at h2
    simp only [PPi, kernelProjector, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
    rw [← h2]
    rfl
  · simp [PPi, kernelProjector]
  · simp only [PPi, kernelProjector, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    split_ifs <;> rfl

end PS

/-! ## The form `T'` of `lem:kernel` -/

section TP

lemma form_update_sum {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {T : (∀ i, G i) → ZMod p}
    {S : Finset ι} (hT : IsFormOn p S T) {c : ι} (hc : c ∈ S) (P : ∀ i, G i) {σ : Type}
    (A : Finset σ) (cs : σ → ZMod p) (b : σ → G c) :
    T (Function.update P c (∑ s ∈ A, cs s • b s)) =
      ∑ s ∈ A, cs s * T (Function.update P c (b s)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hT.map_update_zero hc P
  | insert s A hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, hT.2 c hc, ih, hT.map_update_smul hc]

variable {p : ℕ} [Fact p.Prime] {k l : ℕ} {G : Fin (k + 1 + l) → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {ℓ m' n' : ℕ}
  (T : (∀ i, G i) → ZMod p)
  (L : Fin ℓ ⊕ Fin m' → (∀ i, G i) → ZMod p) (a : ∀ i, G i)
  (bW : Module.Basis (Fin ℓ ⊕ Fin n') (ZMod p) (G (kY k l)))

/-- the point with `X`-coordinates `w_I`, `a_{I^c}`, `Y`-coordinate `y` and the
`W`-coordinates of `w` -/
def Qpt (I : Finset (Fin k)) (y : G (kY k l)) (w : ∀ i, G i) : ∀ i, G i :=
  Function.update ((I.map (EX k l) ∪ kW k l).piecewise w a) (kY k l) y

lemma kY_notin_IW (I : Finset (Fin k)) : kY k l ∉ I.map (EX k l) ∪ kW k l := by
  intro h
  rcases Finset.mem_union.1 h with h | h
  · exact ne_kY_of_mem_map h rfl
  · exact kY_notin_kW h

lemma compl_IW (I : Finset (Fin k)) :
    (I.map (EX k l) ∪ kW k l)ᶜ = Iᶜ.map (EX k l) ∪ {kY k l} := by
  ext i
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton]
  rcases i_casesK i with ⟨j, rfl⟩ | rfl | h
  · have h1 : EX k l j ∈ I.map (EX k l) ↔ j ∈ I := by simp
    have h2 : EX k l j ∈ Iᶜ.map (EX k l) ↔ j ∉ I := by simp
    rw [h1, h2]
    have h3 := EX_notin_kW (l := l) j
    have h4 := EX_ne_kY (l := l) j
    tauto
  · have h1 : kY k l ∉ I.map (EX k l) := fun h => ne_kY_of_mem_map h rfl
    have h3 := kY_notin_kW (k := k) (l := l)
    tauto
  · have h1 : i ∉ Iᶜ.map (EX k l) := fun h' => notin_kW_of_mem_map h' h
    have h2 : i ≠ kY k l := fun h' => kY_notin_kW (h' ▸ h)
    tauto

lemma Qpt_congr (I : Finset (Fin k)) (y : G (kY k l)) {w w' : ∀ i, G i}
    (h : ∀ i ∈ I.map (EX k l) ∪ kW k l, w i = w' i) : Qpt a I y w = Qpt a I y w' := by
  unfold Qpt
  congr 1
  funext i
  by_cases hi : i ∈ I.map (EX k l) ∪ kW k l
  · simp [Finset.piecewise, hi, h i hi]
  · simp [Finset.piecewise, hi]

lemma Qpt_update (I : Finset (Fin k)) (y : G (kY k l)) (w : ∀ i, G i) {i : Fin (k + 1 + l)}
    (hi : i ∈ I.map (EX k l) ∪ kW k l) (c : G i) :
    Qpt a I y (Function.update w i c) = Function.update (Qpt a I y w) i c := by
  have hne : i ≠ kY k l := fun h => kY_notin_IW I (h ▸ hi)
  unfold Qpt
  rw [← Finset.update_piecewise_of_mem (s := I.map (EX k l) ∪ kW k l) (f := w) (g := a) hi c,
    Function.update_comm hne]

lemma isFormOn_TQ {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T)
    (I : Finset (Fin k)) (y : G (kY k l)) :
    IsFormOn p (I.map (EX k l) ∪ kW k l) (fun w => T (Qpt a I y w)) := by
  refine ⟨fun w w' h => by simp only [Qpt_congr a I y h], fun i hi w u v => ?_⟩
  simp only [Qpt_update a I y w hi]
  exact hT.2 _ (Finset.mem_univ _) _ _ _

lemma Qpt_univ (y : G (kY k l)) (w : ∀ i, G i) :
    Qpt a Finset.univ y w = Function.update w (kY k l) y := by
  unfold Qpt
  funext i
  by_cases hi : i = kY k l
  · subst hi; simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    have : i ∈ (Finset.univ : Finset (Fin k)).map (EX k l) ∪ kW k l := by
      rcases i_casesK i with ⟨j, rfl⟩ | h | h
      · exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩)
      · exact absurd h hi
      · exact Finset.mem_union_right _ h
    simp [Finset.piecewise, this]

/-- the factor in the variables `x_{I^c}`, `y` built from the matrix `M` of power series -/
def gam (M : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p))) (I : Finset (Fin k)) (s : Fin ℓ ⊕ Fin n')
    (w : ∀ i, G i) : ZMod p :=
  ∑ t, sqfreeCoeff Iᶜ (M s t w) * bW.repr (w (kY k l)) t

lemma gam_form {M : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p))} (hM : ∀ s t, M s t ∈ Good (EX k l) p G)
    (I : Finset (Fin k)) (s : Fin ℓ ⊕ Fin n') :
    IsFormOn p (I.map (EX k l) ∪ kW k l)ᶜ (gam bW M I s) := by
  rw [compl_IW]
  refine isFormOn_sum _ fun t _ => ?_
  have hd : Disjoint (Iᶜ.map (EX k l)) ({kY k l} : Finset (Fin (k + 1 + l))) := by
    rw [Finset.disjoint_singleton_right]
    exact fun h => ne_kY_of_mem_map h rfl
  have := isFormOn_mul hd (hM s t Iᶜ) (isFormOn_coord (p := p) (kY k l) (bW.coord t))
  exact isFormOn_congr this rfl (fun w => by simp [Module.Basis.coord_apply])

lemma gam_sub (M N : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p))) (I : Finset (Fin k)) (s : Fin ℓ ⊕ Fin n')
    (w : ∀ i, G i) : gam bW (M - N) I s w = gam bW M I s w - gam bW N I s w := by
  unfold gam
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.sub_apply, Pi.sub_apply, map_sub]
  ring

lemma gam_one (I : Finset (Fin k)) (s : Fin ℓ ⊕ Fin n') (w : ∀ i, G i) :
    gam bW 1 I s w = if I = Finset.univ then bW.repr (w (kY k l)) s else 0 := by
  classical
  unfold gam
  have h1 : ∀ t, sqfreeCoeff Iᶜ ((1 : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
      ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p))) s t w) =
      if s = t ∧ I = Finset.univ then 1 else 0 := by
    intro t
    rw [Matrix.one_apply]
    by_cases hst : s = t
    · simp only [hst, if_true, true_and, Pi.one_apply]
      rw [KernelInterp.sqfreeCoeff_one]
      simp [Finset.compl_eq_empty_iff]
    · simp [hst]
  simp only [h1]
  by_cases hI : I = Finset.univ
  · simp [hI]
  · simp [hI]

/-- the form `T' = [N P]_a` -/
def Tp (w : ∀ i, G i) : ZMod p :=
  ∑ I : Finset (Fin k), ∑ s, T (Qpt a I (bW s) w) * gam bW (PPi L a bW) I s w

variable {T L a bW}
variable (hT : IsFormOn p Finset.univ T) (hL : ∀ s r, AffAt (L s) (EX k l r))
  (hnorm : ∀ s t, L s (Function.update a (kY k l) (bW t)) =
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
      (Fin ℓ ⊕ Fin n') (ZMod p)) s t)

include hT in
lemma term_form {M : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
    ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p))} (hM : ∀ s t, M s t ∈ Good (EX k l) p G)
    (I : Finset (Fin k)) (s : Fin ℓ ⊕ Fin n') :
    IsFormOn p Finset.univ (fun w => T (Qpt a I (bW s) w) * gam bW M I s w) :=
  isFormOn_congr (isFormOn_mul disjoint_compl_right (isFormOn_TQ a hT I (bW s))
    (gam_form bW hM I s)) (Finset.union_compl _) (fun _ => rfl)

include hT hL hnorm in
lemma Tp_form : IsFormOn p Finset.univ (Tp T L a bW) :=
  isFormOn_sum _ fun I _ => isFormOn_sum _ fun s _ => term_form hT (PPi_mem hL hnorm) I s

include hT in
lemma T_eq_one (w : ∀ i, G i) :
    T w = ∑ I : Finset (Fin k), ∑ s, T (Qpt a I (bW s) w) *
      gam bW (1 : Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n')
        ((∀ i, G i) → MvPowerSeries (Fin k) (ZMod p))) I s w := by
  classical
  simp only [gam_one, mul_ite, mul_zero]
  rw [Finset.sum_eq_single Finset.univ]
  · simp only [if_true, Qpt_univ]
    have h1 : T w = T (Function.update w (kY k l) (w (kY k l))) := by
      rw [Function.update_eq_self]
    conv_lhs => rw [h1, ← bW.sum_repr (w (kY k l))]
    rw [form_update_sum hT (Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  · intro I _ hI
    simp [hI]
  · intro h; exact absurd (Finset.mem_univ _) h

include hT in
lemma T_sub_Tp (w : ∀ i, G i) :
    T w - Tp T L a bW w = ∑ q : Finset (Fin k) × Fin ℓ,
      T (Qpt a q.1 (bW (Sum.inl q.2)) w) * gam bW (EPi L a bW) q.1 (Sum.inl q.2) w := by
  have h0 : ∀ (I : Finset (Fin k)) (j : Fin n'), gam bW (EPi L a bW) I (Sum.inr j) w = 0 := by
    intro I j
    unfold gam
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases t with t | t <;> simp [EPi]
  conv_lhs => rw [T_eq_one (bW := bW) (a := a) hT w]
  unfold Tp
  rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, ← gam_sub, one_sub_PPi]
  rw [Fintype.sum_sum_type]
  simp [h0]

include hT hL hnorm in
theorem prank_T_sub_Tp (hl : 1 ≤ l) :
    PartitionRankLE p (fun w => T w - Tp T L a bW w) (2 ^ k * ℓ) := by
  have := partitionRankLE_of_sum (p := p) (G := G) (κ := Finset (Fin k) × Fin ℓ)
    (fun q => q.1.map (EX k l) ∪ kW k l)
    (fun q w => T (Qpt a q.1 (bW (Sum.inl q.2)) w))
    (fun q => gam bW (EPi L a bW) q.1 (Sum.inl q.2))
    (fun q => ⟨⟨⟨k + 1, by omega⟩, Finset.mem_union_right _ (by simp [kW])⟩,
      ⟨kY k l, Finset.mem_compl.2 (kY_notin_IW q.1)⟩, isFormOn_TQ a hT q.1 _,
      gam_form bW (EPi_mem hL hnorm) q.1 _⟩)
    (fun w => T w - Tp T L a bW w) (fun w => T_sub_Tp hT w)
  simpa [Fintype.card_prod, Fintype.card_finset] using this

end TP

/-! ## Tools for the analytic rank bound -/

section Tools

lemma expect_ge_of_submodule {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] (W : Submodule (ZMod p) V) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (c0 : ℝ) (hc : ∀ v ∈ W, c0 ≤ g v) :
    (p : ℝ) ^ (-(Module.finrank (ZMod p) (V ⧸ W) : ℝ)) * c0 ≤ 𝔼 v, g v := by
  classical
  have hfin : Module.finrank (ZMod p) (V ⧸ W) + Module.finrank (ZMod p) W =
      Module.finrank (ZMod p) V := Submodule.finrank_quotient_add_finrank W
  have hcW : Nat.card W = p ^ Module.finrank (ZMod p) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hcV : Fintype.card V = p ^ Module.finrank (ZMod p) V := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hfilt : (Finset.univ.filter fun v => v ∈ W).card = Nat.card W := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p : ℝ) ^ Module.finrank (ZMod p) W) * c0 ≤ ∑ v, g v := by
    calc ((p : ℝ) ^ Module.finrank (ZMod p) W) * c0
        = ∑ v ∈ Finset.univ.filter fun v => v ∈ W, c0 := by
          rw [Finset.sum_const, nsmul_eq_mul, hfilt, hcW]; push_cast; ring
      _ ≤ ∑ v ∈ Finset.univ.filter fun v => v ∈ W, g v :=
          Finset.sum_le_sum fun v hv => hc v (Finset.mem_filter.1 hv).2
      _ ≤ ∑ v, g v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ => hg v)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hcV,
    le_div_iff₀ (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos _)]
  have h2 : (p : ℝ) ^ (-(Module.finrank (ZMod p) (V ⧸ W) : ℝ)) *
      ((p ^ Module.finrank (ZMod p) V : ℕ) : ℝ) = (p : ℝ) ^ Module.finrank (ZMod p) W := by
    rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← hfin]
    push_cast
    rw [pow_add]
    field_simp
  calc _ = (p : ℝ) ^ (-(Module.finrank (ZMod p) (V ⧸ W) : ℝ)) *
        ((p ^ Module.finrank (ZMod p) V : ℕ) : ℝ) * c0 := by ring
    _ = _ := by rw [h2]
    _ ≤ _ := h1

lemma bias_sum_ge {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    {I : Finset ι} (hI : I.Nonempty) {σ : Type} (A : Finset σ)
    (F : σ → (∀ i, G i) → ZMod p) (hF : ∀ ξ ∈ A, IsFormOn p I (F ξ)) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ ξ ∈ A, c ≤ (bias p (F ξ)).re) :
    IsFormOn p I (fun x => ∑ ξ ∈ A, F ξ x) ∧
      c ^ A.card ≤ (bias p (fun x => ∑ ξ ∈ A, F ξ x)).re := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using Schur2.isFormOn_zero (p := p) (G := G) I
    · have : bias p (fun x : (∀ i, G i) => ∑ ξ ∈ (∅ : Finset σ), F ξ x) = 1 := by
        simp [bias, ep_zero]
      rw [this, Finset.card_empty]; simp
  | insert j s hj ih =>
    have ih' := ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))
      (fun k hk => hc k (Finset.mem_insert_of_mem hk))
    have hfj := hF j (Finset.mem_insert_self _ _)
    have hbj := hc j (Finset.mem_insert_self _ _)
    have hform : IsFormOn p I (fun x => ∑ k ∈ insert j s, F k x) := by
      have := Schur2.isFormOn_add hfj ih'.1
      simpa [Finset.sum_insert hj] using this
    refine ⟨hform, ?_⟩
    have hmul := Mil26E.bias_mul_le _ I rfl hfj ih'.1
    obtain ⟨b1, hb1, e1⟩ := Mil26E.bias_real hI hfj
    obtain ⟨b2, hb2, e2⟩ := Mil26E.bias_real hI ih'.1
    rw [e1, e2] at hmul
    rw [e1] at hbj
    have h2 := ih'.2
    rw [e2] at h2
    simp only [Complex.ofReal_re, ← Complex.ofReal_mul] at hmul hbj h2
    simp only [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    calc c ^ s.card * c ≤ b2 * b1 := mul_le_mul h2 hbj hc0 hb2
      _ ≤ _ := by rw [mul_comm]; exact hmul

lemma card_omegaSet_le {F : Type*} [Field F] (Δ : Finset F) (h0 : (0 : F) ∈ Δ) (k : ℕ) :
    ((omegaSet Δ k).card : ℝ) ≤ 1 + (2 ^ k - 1) * ((Δ.card : ℝ) - 1) := by
  classical
  let φ : F × Finset (Fin k) → (Fin k → F) := fun q i => if i ∈ q.2 then q.1 else 0
  have hsub : omegaSet Δ k ⊆ insert 0 (((Δ.erase 0) ×ˢ
      ((Finset.univ : Finset (Finset (Fin k))).erase ∅)).image φ) := by
    intro ξ hξ
    unfold omegaSet at hξ
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.exists] at hξ
    obtain ⟨a, I, ha, rfl⟩ := hξ
    by_cases h : a = 0 ∨ I = ∅
    · have : (fun i => if i ∈ I then a else (0 : F)) = 0 := by
        funext i
        rcases h with h | h <;> simp [h]
      rw [this]; exact Finset.mem_insert_self _ _
    · rw [not_or] at h
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, I), ?_, rfl⟩)
      simp [h.1, h.2, ha]
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h2 : (((Δ.erase 0) ×ˢ ((Finset.univ : Finset (Finset (Fin k))).erase ∅)).image φ).card ≤
      (Δ.card - 1) * (2 ^ k - 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_erase_of_mem h0,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have h3 : (omegaSet Δ k).card ≤ (Δ.card - 1) * (2 ^ k - 1) + 1 := h1.trans (by omega)
  have h4 : ((omegaSet Δ k).card : ℝ) ≤ (((Δ.card - 1) * (2 ^ k - 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast h3
  have hΔ1 : 1 ≤ Δ.card := Finset.card_pos.2 ⟨0, h0⟩
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hΔ1, Nat.cast_sub hk1] at h4
  push_cast at h4
  linarith

lemma add_lin_sum {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (f : V → ZMod p) (hf : ∀ y y', f (y + y') = f y + f y') {σ : Type} (A : Finset σ)
    (cs : σ → ZMod p) (b : σ → V) :
    f (∑ s ∈ A, cs s • b s) = ∑ s ∈ A, cs s * f (b s) := by
  have h0 : f 0 = 0 := by
    have := hf 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  let h : V →+ ZMod p := { toFun := f, map_zero' := h0, map_add' := hf }
  have h1 : ∀ s, (AddMonoidHom.toZModLinearMap p h) (cs s • b s) = cs s * f (b s) :=
    fun s => (AddMonoidHom.toZModLinearMap p h).map_smul (cs s) (b s)
  show (AddMonoidHom.toZModLinearMap p h) (∑ s ∈ A, cs s • b s) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => h1 s

end Tools

/-! ## The analytic rank of the fibers of `T'` -/

section Arank

variable {p : ℕ} [Fact p.Prime] {k l : ℕ} {G : Fin (k + 1 + l) → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {ℓ m' n' : ℕ}
  {T : (∀ i, G i) → ZMod p}
  {L : Fin ℓ ⊕ Fin m' → (∀ i, G i) → ZMod p} {a : ∀ i, G i}
  {bW : Module.Basis (Fin ℓ ⊕ Fin n') (ZMod p) (G (kY k l))}

/-- the point with the `X`-coordinates of `u`, `Y`-coordinate `y`, `W`-coordinates of `w'` -/
def Rpt (w' : ∀ i, G i) (y : G (kY k l)) (u : ∀ i, G i) : ∀ i, G i :=
  Function.update ((kW k l).piecewise w' u) (kY k l) y

lemma Rpt_eq (w' : ∀ i, G i) (y : G (kY k l)) (u : ∀ i, G i) :
    (kW k l).piecewise w' (Function.update u (kY k l) y) = Rpt w' y u := by
  funext i
  by_cases hi : i = kY k l
  · subst hi; simp [Rpt, kY_notin_kW]
  · by_cases hW : i ∈ kW k l <;> simp [Rpt, Finset.piecewise, hW, Function.update_of_ne hi]

lemma Rpt_form (hT : IsFormOn p Finset.univ T) (w' : ∀ i, G i) (y : G (kY k l)) :
    IsFormOn p (Finset.univ.map (EX k l)) (fun u => T (Rpt w' y u)) := by
  refine ⟨fun u u' h => ?_, fun i hi u b c => ?_⟩
  · show T (Rpt w' y u) = T (Rpt w' y u')
    congr 1
    funext i
    by_cases hi : i = kY k l
    · subst hi; simp [Rpt]
    · by_cases hW : i ∈ kW k l
      · simp [Rpt, Finset.piecewise, hW, Function.update_of_ne hi]
      · have hX : i ∈ Finset.univ.map (EX k l) := by
          rcases i_casesK i with ⟨j, rfl⟩ | h' | h'
          · exact Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩
          · exact absurd h' hi
          · exact absurd h' hW
        simp [Rpt, Finset.piecewise, hW, Function.update_of_ne hi, h i hX]
  · have hne : i ≠ kY k l := ne_kY_of_mem_map hi
    have hW : i ∉ kW k l := notin_kW_of_mem_map hi
    have key : ∀ c, Rpt w' y (Function.update u i c) = Function.update (Rpt w' y u) i c := by
      intro c
      unfold Rpt
      rw [Function.update_comm hne.symm,
        Finset.update_piecewise_of_notMem (s := kW k l) (f := w') (g := u) hW c]
    simp only [key]
    exact hT.2 _ (Finset.mem_univ _) _ _ _

lemma Rpt_piecewise (w' : ∀ i, G i) (y yy : G (kY k l)) (x : ∀ i, G i) (K : Finset (Fin k)) :
    Rpt w' yy ((K.map (EX k l)).piecewise x a) = Qpt a K yy (Rpt w' y x) := by
  funext i
  by_cases hi : i = kY k l
  · subst hi; simp [Rpt, Qpt]
  · by_cases hW : i ∈ kW k l
    · simp [Rpt, Qpt, Finset.piecewise, hW, Function.update_of_ne hi]
    · by_cases hK : i ∈ K.map (EX k l) <;>
        simp [Rpt, Qpt, Finset.piecewise, hW, hK, Function.update_of_ne hi]

variable (hT : IsFormOn p Finset.univ T) (hL : ∀ s r, AffAt (L s) (EX k l r))
  (hnorm : ∀ s t, L s (Function.update a (kY k l) (bW t)) =
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod p)) 0 0 0 : Matrix (Fin ℓ ⊕ Fin m')
      (Fin ℓ ⊕ Fin n') (ZMod p)) s t)

include hT hL hnorm in
lemma Tp_eq_sum (x : ∀ i, G i) (y : G (kY k l)) (Ω : Finset (Fin k → ZMod p))
    (v : (Fin k → ZMod p) → (Fin ℓ ⊕ Fin n' → ZMod p))
    (hv : ∀ I : Finset (Fin k),
      ((kernelProjector (Lpoly L a bW x).toBlocks₁₁ (Lpoly L a bW x).toBlocks₁₂).map
        (sqfreeCoeff Iᶜ)).mulVec (bW.equivFun y) = ∑ ξ ∈ Ω, (∏ i ∈ I, ξ i) • v ξ)
    (w' : ∀ i, G i) :
    Tp T L a bW ((kW k l).piecewise w' (Function.update x (kY k l) y)) =
      ∑ ξ ∈ Ω, T ((kW k l).piecewise w' (Function.update (fun i => a i + extk ξ i • x i)
        (kY k l) (∑ s, v ξ s • bW s))) := by
  classical
  simp only [Rpt_eq]
  set w := Rpt w' y x with hw
  have hwY : w (kY k l) = y := by simp [hw, Rpt]
  have hwX : ∀ J : Finset (Fin k), ∀ i ∈ J.map (EX k l), w i = x i := by
    intro J i hi
    have hne : i ≠ kY k l := ne_kY_of_mem_map hi
    have hW : i ∉ kW k l := notin_kW_of_mem_map hi
    simp [hw, Rpt, Finset.piecewise, hW, Function.update_of_ne hne]
  have hgam : ∀ (I : Finset (Fin k)) (s : Fin ℓ ⊕ Fin n'),
      gam bW (PPi L a bW) I s w = ∑ ξ ∈ Ω, (∏ i ∈ I, ξ i) * v ξ s := by
    intro I s
    have h := congrFun (hv I) s
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Module.Basis.equivFun_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    unfold gam
    refine Finset.sum_congr rfl fun t _ => ?_
    have e : sqfreeCoeff Iᶜ (PPi L a bW s t w) = sqfreeCoeff Iᶜ (PPi L a bW s t x) :=
      (PPi_mem hL hnorm s t Iᶜ).1 w x (hwX Iᶜ)
    rw [hwY, e, PPi_eval]
  have hR : ∀ ξ : Fin k → ZMod p,
      T (Rpt w' (∑ s, v ξ s • bW s) (fun i => a i + extk ξ i • x i)) =
        ∑ K : Finset (Fin k), (∏ i ∈ K, ξ i) * ∑ s, v ξ s * T (Qpt a K (bW s) w) := by
    intro ξ
    have h := expand_form (EX k l) (Rpt_form hT w' (∑ s, v ξ s • bW s)) a x (extk ξ)
    simp only [extk_EX] at h
    rw [h]
    refine Finset.sum_congr rfl fun K _ => ?_
    congr 1
    have e : ∀ yy : G (kY k l), Rpt w' yy ((K.map (EX k l)).piecewise x a) =
        Function.update (Qpt a K 0 w) (kY k l) yy := by
      intro yy
      rw [Rpt_piecewise (a := a) w' y yy x K]
      unfold Qpt
      rw [Function.update_idem]
    rw [e, form_update_sum hT (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← e, Rpt_piecewise (a := a) w' y (bW s) x K]
  simp only [hR]
  unfold Tp
  simp only [hgam]
  rw [Finset.sum_comm (s := Ω)]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun s _ => ?_
  ring

include hT hL hnorm in
theorem Tp_arank [∀ i, Fintype (G i)] (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hLlin : ∀ s (v : ∀ i, G i) (y y' : G (kY k l)),
      L s (Function.update v (kY k l) (y + y')) =
        L s (Function.update v (kY k l) y) + L s (Function.update v (kY k l) y'))
    (x : ∀ i, G i) (β : ℝ) (hβ0 : 0 ≤ β) (Δ : Finset (ZMod p)) (h0 : (0 : ZMod p) ∈ Δ)
    (hΔ : k < Δ.card)
    (hrk : ∀ ξ ∈ omegaSet Δ k, (Matrix.of fun s t =>
      L s (Function.update (fun i => a i + extk ξ i • x i) (kY k l) (bW t))).rank ≤ ℓ)
    (hker : ∀ ξ ∈ omegaSet Δ k, ∀ V : G (kY k l),
      (∀ s, L s (Function.update (fun i => a i + extk ξ i • x i) (kY k l) V) = 0) →
        subARank p (kW k l) T
          (Function.update (fun i => a i + extk ξ i • x i) (kY k l) V) ≤ β) :
    subARank p (insert (kY k l) (kW k l)) (Tp T L a bW) x ≤
      k * 2 ^ (k - 1) * ℓ / ((Δ.card : ℝ) - k) +
        (1 + (2 ^ k - 1) * ((Δ.card : ℝ) - 1)) * β := by
  classical
  set Lx := Lpoly L a bW x with hLx
  have hLb : Matrix.fromBlocks Lx.toBlocks₁₁ Lx.toBlocks₁₂ Lx.toBlocks₂₁ Lx.toBlocks₂₂ = Lx :=
    Matrix.fromBlocks_toBlocks Lx
  have hmap : ∀ ξ : Fin k → ZMod p, Lx.map (MvPolynomial.aeval ξ) = Matrix.of fun s t =>
      L s (Function.update (fun i => a i + extk ξ i • x i) (kY k l) (bW t)) := by
    intro ξ
    ext s t
    simp only [Matrix.map_apply, Matrix.of_apply, hLx]
    exact aeval_Lpoly L a bW hL x s t ξ
  obtain ⟨W, hWset, hcd⟩ := KernelInterp.lem_kernel_interpolation_proof Δ h0 hΔ hk
    Lx.toBlocks₁₁ Lx.toBlocks₁₂ Lx.toBlocks₂₁ Lx.toBlocks₂₂
    (by intro i j v; rw [hLb]; exact degreeOf_Lpoly L a bW x i j v)
    (by rw [hLb]; ext s t; exact (constantCoeff_Lpoly L a bW x s t).trans (hnorm s t))
    (by intro ξ hξ; rw [hLb, hmap]; exact hrk ξ hξ)
  rw [hLb] at hWset
  set Ω := omegaSet Δ k with hΩ
  have hp1 := p_one_lt (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  set c : ℝ := (p : ℝ) ^ (-β) with hc
  have hc0 : 0 ≤ c := (Real.rpow_pos_of_pos hp0 _).le
  have h2 : 2 ≤ (kW k l).card := by
    refine Finset.one_lt_card.2 ⟨⟨k + 1, by omega⟩, by simp [kW], ⟨k + 2, by omega⟩,
      by simp [kW], ?_⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  have hne : (kW k l).Nonempty := Finset.card_pos.1 (by omega)
  have hTp : IsFormOn p Finset.univ (Tp T L a bW) := Tp_form hT hL hnorm
  have key : ∀ y : G (kY k l), bW.equivFun y ∈ W →
      c ^ Ω.card ≤ sb p (kW k l) (Tp T L a bW) (Function.update x (kY k l) y) := by
    intro y hy
    have hy' : bW.equivFun y ∈ (W : Set (Fin ℓ ⊕ Fin n' → ZMod p)) := hy
    rw [hWset] at hy'
    obtain ⟨v, hv1, hv2⟩ := hy'
    have hfun := Tp_eq_sum hT hL hnorm x y Ω v hv2
    have hb := (bias_sum_ge (p := p) hne Ω (fun ξ w' => T ((kW k l).piecewise w'
      (Function.update (fun i => a i + extk ξ i • x i) (kY k l) (∑ s, v ξ s • bW s))))
      (fun ξ _ => AllFour.isFormOn_piecewise (Finset.subset_univ _) hT _) c hc0
      (fun ξ hξ => ?_)).2
    · unfold sb
      simp only [hfun]
      exact hb
    · refine le_sb_of_subARank h2 hT _ β (hker ξ hξ _ fun s => ?_)
      have h3 := congrFun (hv1 ξ hξ) s
      rw [hmap] at h3
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h3
      rw [add_lin_sum (fun yy => L s (Function.update _ (kY k l) yy)) (hLlin s _), ← h3]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hnn : ∀ y, 0 ≤ sb p (kW k l) (Tp T L a bW) (Function.update x (kY k l) y) :=
    fun y => (sb_pos h2 hTp _).le
  have hE : 𝔼 y : G (kY k l), sb p (kW k l) (Tp T L a bW) (Function.update x (kY k l) y) =
      𝔼 vv : (Fin ℓ ⊕ Fin n' → ZMod p), sb p (kW k l) (Tp T L a bW)
        (Function.update x (kY k l) (bW.equivFun.symm vv)) :=
    Fintype.expect_equiv bW.equivFun.toEquiv _ _ (fun y => by simp)
  have hmain := expect_ge_of_submodule W (fun vv => sb p (kW k l) (Tp T L a bW)
    (Function.update x (kY k l) (bW.equivFun.symm vv))) (fun vv => hnn _) (c ^ Ω.card)
    (fun vv hvv => key _ (by rw [LinearEquiv.apply_symm_apply]; exact hvv))
  apply subARank_le_of_le
  rw [sb_insert _ kY_notin_kW, hE]
  refine le_trans ?_ hmain
  have hcN : c ^ Ω.card = (p : ℝ) ^ (-(β * Ω.card)) := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  rw [hcN, ← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hN := card_omegaSet_le Δ h0 k
  have h5 : β * Ω.card ≤ (1 + (2 ^ k - 1) * ((Δ.card : ℝ) - 1)) * β := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hN hβ0
  linarith

end Arank

/-! ## Normalisation and proof of `lem:kernel` -/

section Norm

lemma rank_normal_le {K : Type*} [Field K] (ℓ m' n' : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) K) 0 0 0 :
      Matrix (Fin ℓ ⊕ Fin m') (Fin ℓ ⊕ Fin n') K).rank ≤ ℓ := by
  have h : (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) K) 0 0 0 :
      Matrix (Fin ℓ ⊕ Fin m') (Fin ℓ ⊕ Fin n') K) =
      Matrix.fromRows (1 : Matrix (Fin ℓ) (Fin ℓ) K) (0 : Matrix (Fin m') (Fin ℓ) K) *
        Matrix.fromCols (1 : Matrix (Fin ℓ) (Fin ℓ) K) (0 : Matrix (Fin ℓ) (Fin n') K) := by
    rw [Matrix.fromRows_mul_fromCols]
    simp
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using Matrix.rank_le_card_width (Matrix.fromRows (1 : Matrix (Fin ℓ) (Fin ℓ) K)
    (0 : Matrix (Fin m') (Fin ℓ) K))

lemma rank_normal_ge {K : Type*} [Field K] (ℓ m' n' : ℕ) :
    ℓ ≤ (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) K) 0 0 0 :
      Matrix (Fin ℓ ⊕ Fin m') (Fin ℓ ⊕ Fin n') K).rank := by
  have h : (1 : Matrix (Fin ℓ) (Fin ℓ) K) =
      Matrix.fromCols (1 : Matrix (Fin ℓ) (Fin ℓ) K) (0 : Matrix (Fin ℓ) (Fin m') K) *
        (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) K) 0 0 0 :
          Matrix (Fin ℓ ⊕ Fin m') (Fin ℓ ⊕ Fin n') K) *
        Matrix.fromRows (1 : Matrix (Fin ℓ) (Fin ℓ) K) (0 : Matrix (Fin n') (Fin ℓ) K) := by
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp
  have h1 : (1 : Matrix (Fin ℓ) (Fin ℓ) K).rank = ℓ := by simp
  calc ℓ = (1 : Matrix (Fin ℓ) (Fin ℓ) K).rank := h1.symm
    _ = _ := congrArg Matrix.rank h
    _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma add_lin_smul {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (f : V → ZMod p) (hf : ∀ y y', f (y + y') = f y + f y') (r : ZMod p) (y : V) :
    f (r • y) = r * f y := by
  have := add_lin_sum f hf (Finset.univ : Finset (Fin 1)) (fun _ => r) (fun _ => y)
  simpa using this

variable {p : ℕ} [Fact p.Prime] {k l : ℕ} {G : Fin (k + 1 + l) → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {m : ℕ}
  (Lc : Fin m → (∀ i, G i) → ZMod p)
  (hLlin : ∀ c (x : ∀ i, G i) (a b : G (kY k l)),
      Lc c (Function.update x (kY k l) (a + b)) =
        Lc c (Function.update x (kY k l) a) + Lc c (Function.update x (kY k l) b))
  {γ : Type} [Fintype γ] [DecidableEq γ] (bW : Module.Basis γ (ZMod p) (G (kY k l)))

include hLlin in
lemma rank_le_matRank (v : ∀ i, G i) :
    (Matrix.of fun c t => Lc c (Function.update v (kY k l) (bW t))).rank ≤
      matRank (k := k) (l := l) Lc v := by
  rw [← Matrix.finrank_range_mulVecLin]
  unfold matRank
  apply Submodule.finrank_mono
  rintro _ ⟨u, rfl⟩
  apply Submodule.subset_span
  refine ⟨∑ t, u t • bW t, ?_⟩
  funext c
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [add_lin_sum (fun yy => Lc c (Function.update v (kY k l) yy)) (hLlin c v)]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

include hLlin in
lemma matRank_le_rank (v : ∀ i, G i) :
    matRank (k := k) (l := l) Lc v ≤
      (Matrix.of fun c t => Lc c (Function.update v (kY k l) (bW t))).rank := by
  rw [← Matrix.finrank_range_mulVecLin]
  unfold matRank
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  refine ⟨bW.equivFun y, ?_⟩
  funext c
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Module.Basis.equivFun_apply]
  have h := add_lin_sum (fun yy => Lc c (Function.update v (kY k l) yy)) (hLlin c v)
    Finset.univ (fun t => bW.repr y t) (fun t => bW t)
  rw [bW.sum_repr y] at h
  rw [h]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end Norm

section KernelMain

variable {p : ℕ} {k l : ℕ} {G : Fin (k + 1 + l) → Type}

/-- Lemma `lem:kernel` (chenye.tex L588-L603): elimination of multilinear equations. -/
theorem lem_kernel_proof [Fact p.Prime] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (hk : 1 ≤ k) (hl : 2 ≤ l) {s : ℕ} (Γ : MixedLinearMap p G s)
    (hΓh : Γ.IsHomogeneous) (hΓ : ∀ j, Γ.supp j ⊆ kX k l) {m : ℕ}
    (Lc : Fin m → (∀ i, G i) → ZMod p)
    (hLaff : ∀ c, IsAffineOn (insert (kY k l) (kX k l)) (Lc c))
    (hLlin : ∀ c (x : ∀ i, G i) (a b : G (kY k l)),
      Lc c (Function.update x (kY k l) (a + b)) =
        Lc c (Function.update x (kY k l) a) + Lc c (Function.update x (kY k l) b))
    (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T) (β : ℝ) (ℓ : ℕ)
    (hℓ : ∀ x ∈ Γ.zeroSet, matRank (k := k) (l := l) Lc x ≤ ℓ)
    (hβ : ∀ x ∈ Γ.zeroSet, ∀ y : G (kY k l),
      (∀ c, Lc c (Function.update x (kY k l) y) = 0) →
        subARank p (kW k l) T (Function.update x (kY k l) y) ≤ β) :
    ∃ (s' : ℕ) (Γ' : MixedLinearMap p G s') (T' : (∀ i, G i) → ZMod p),
      s' ≤ (2 ^ k - 1) * s ∧ Γ'.IsHomogeneous ∧ (∀ j, Γ'.supp j ⊆ kX k l) ∧
      Γ'.zeroSet ⊆ Γ.zeroSet ∧ IsFormOn p Finset.univ T' ∧
      PartitionRankLE p (fun x => T x - T' x) (2 ^ k * ℓ) ∧
      ∀ s₀ : ℕ, k < s₀ → s₀ ≤ p → ∀ x ∈ Γ'.zeroSet,
        subARank p (insert (kY k l) (kW k l)) T' x ≤
          k * 2 ^ (k - 1) * ℓ / ((s₀ : ℝ) - k) + (1 + (2 ^ k - 1) * ((s₀ : ℝ) - 1)) * β := by
  classical
  have h0Z : (0 : ∀ i, G i) ∈ Γ.zeroSet := MixedLinearMap.zero_mem_zeroSet hΓh
  have hLzero : ∀ c (x : ∀ i, G i), Lc c (Function.update x (kY k l) 0) = 0 := by
    intro c x
    have := hLlin c x 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have hLsmul : ∀ c (x : ∀ i, G i) (r : ZMod p) (y : G (kY k l)),
      Lc c (Function.update x (kY k l) (r • y)) = r * Lc c (Function.update x (kY k l) y) :=
    fun c x r y => add_lin_smul (fun yy => Lc c (Function.update x (kY k l) yy)) (hLlin c x) r y
  have hβ0 : 0 ≤ β := by
    have h1 := hβ 0 h0Z 0 (fun c => hLzero c 0)
    have e : subARank p (kW k l) T (Function.update (0 : ∀ i, G i) (kY k l) 0) = 0 := by
      rw [subARank_eq]
      unfold sb
      have hz : ∀ w : ∀ i, G i,
          T ((kW k l).piecewise w (Function.update (0 : ∀ i, G i) (kY k l) 0)) = 0 := by
        intro w
        rw [Rpt_eq]
        exact hT.map_update_zero (Finset.mem_univ _) _
      simp only [hz, ep_zero]
      simp
    linarith
  -- a point of maximal rank
  obtain ⟨a, haZ, hmax⟩ : ∃ a ∈ Γ.zeroSet, ∀ x ∈ Γ.zeroSet,
      matRank (k := k) (l := l) Lc x ≤ matRank (k := k) (l := l) Lc a := by
    have hbdd : BddAbove ((fun x => matRank (k := k) (l := l) Lc x) '' Γ.zeroSet) :=
      ⟨ℓ, by rintro _ ⟨x, hx, rfl⟩; exact hℓ x hx⟩
    obtain ⟨a, ha, h⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨0, h0Z⟩) hbdd
    exact ⟨a, ha, fun x hx => le_trans (le_csSup hbdd ⟨x, hx, rfl⟩) h.ge⟩
  have : FiniteDimensional (ZMod p) (G (kY k l)) := Module.Finite.of_finite
  let B : (Fin m → ZMod p) →ₗ[ZMod p] G (kY k l) →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun lam y => ∑ c, lam c * Lc c (Function.update a (kY k l) y))
      (fun lam lam' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun r lam y => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
      (fun lam y y' => by simp only [hLlin, mul_add, Finset.sum_add_distrib])
      (fun r lam y => by
        simp only [hLsmul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring)
  obtain ⟨ℓ0, m', n', bV, bW, -, hB⟩ := exists_normal_form B
  let L : Fin ℓ0 ⊕ Fin m' → (∀ i, G i) → ZMod p := fun s v => ∑ c, bV s c * Lc c v
  have hnorm : ∀ s t, L s (Function.update a (kY k l) (bW t)) =
      (Matrix.fromBlocks (1 : Matrix (Fin ℓ0) (Fin ℓ0) (ZMod p)) 0 0 0 :
        Matrix (Fin ℓ0 ⊕ Fin m') (Fin ℓ0 ⊕ Fin n') (ZMod p)) s t := fun s t => hB s t
  have hL : ∀ s r, AffAt (L s) (EX k l r) := by
    intro s r x b c d
    have hmem : EX k l r ∈ insert (kY k l) (kX k l) := Finset.mem_insert_of_mem (by
      rw [kX_eq_map]; exact Finset.mem_map.2 ⟨r, Finset.mem_univ _, rfl⟩)
    show ∑ c', bV s c' * Lc c' _ = ∑ c', bV s c' * Lc c' _ + ∑ c', bV s c' * Lc c' _ -
      ∑ c', bV s c' * Lc c' _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [(hLaff c').2 _ hmem x b c d]; ring
  have hLlin' : ∀ s (v : ∀ i, G i) (y y' : G (kY k l)),
      L s (Function.update v (kY k l) (y + y')) =
        L s (Function.update v (kY k l) y) + L s (Function.update v (kY k l) y') := by
    intro s v y y'
    show ∑ c, _ = ∑ c, _ + ∑ c, _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [hLlin]; ring
  have hback : ∀ v : ∀ i, G i, (∀ s, L s v = 0) → ∀ c, Lc c v = 0 := by
    intro v hv c
    have h1 := bV.sum_repr (Pi.single c (1 : ZMod p))
    have h2 : Lc c v = ∑ c', (Pi.single c (1 : ZMod p) : Fin m → ZMod p) c' * Lc c' v := by
      simp [Pi.single_apply]
    rw [h2, ← h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h3 : ∑ c, bV s c * Lc c v = 0 := hv s
    simp only [mul_assoc, ← Finset.mul_sum, h3, mul_zero]
  let Mc : (∀ i, G i) → Matrix (Fin m) (Fin ℓ0 ⊕ Fin n') (ZMod p) :=
    fun v => Matrix.of fun c t => Lc c (Function.update v (kY k l) (bW t))
  let ML : (∀ i, G i) → Matrix (Fin ℓ0 ⊕ Fin m') (Fin ℓ0 ⊕ Fin n') (ZMod p) :=
    fun v => Matrix.of fun s t => L s (Function.update v (kY k l) (bW t))
  let Vm : Matrix (Fin ℓ0 ⊕ Fin m') (Fin m) (ZMod p) := Matrix.of fun s c => bV s c
  let Vi : Matrix (Fin m) (Fin ℓ0 ⊕ Fin m') (ZMod p) :=
    Matrix.of fun c s => bV.repr (Pi.single c 1) s
  have hML : ∀ v, ML v = Vm * Mc v := by
    intro v
    ext s t
    simp [ML, Vm, Mc, Matrix.mul_apply, L]
  have hVi : Vi * Vm = 1 := by
    ext c c'
    simp only [Matrix.mul_apply, Vi, Vm, Matrix.of_apply, Matrix.one_apply]
    have h1 := congrFun (bV.sum_repr (Pi.single c (1 : ZMod p))) c'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, Pi.single_apply]
    simp [eq_comm]
  have hR1 : ∀ v, (ML v).rank ≤ matRank (k := k) (l := l) Lc v := fun v => by
    rw [hML]
    exact (Matrix.rank_mul_le_right _ _).trans (rank_le_matRank Lc hLlin bW v)
  have hR2 : ∀ v, matRank (k := k) (l := l) Lc v ≤ (ML v).rank := fun v => by
    refine (matRank_le_rank Lc hLlin bW v).trans ?_
    have h4 : Mc v = Vi * ML v := by rw [hML, ← Matrix.mul_assoc, hVi, Matrix.one_mul]
    show (Mc v).rank ≤ _
    rw [h4]
    exact Matrix.rank_mul_le_right _ _
  have hMLa : ML a = Matrix.fromBlocks 1 0 0 0 := by
    ext s t
    exact hnorm s t
  have hℓ0 : ℓ0 ≤ ℓ := by
    calc ℓ0 ≤ (ML a).rank := by rw [hMLa]; exact rank_normal_ge ℓ0 m' n'
      _ ≤ matRank (k := k) (l := l) Lc a := hR1 a
      _ ≤ ℓ := hℓ a haZ
  have hrkZ : ∀ v ∈ Γ.zeroSet, (ML v).rank ≤ ℓ0 := fun v hv =>
    calc (ML v).rank ≤ matRank (k := k) (l := l) Lc v := hR1 v
      _ ≤ matRank (k := k) (l := l) Lc a := hmax v hv
      _ ≤ (ML a).rank := hR2 a
      _ ≤ ℓ0 := by rw [hMLa]; exact rank_normal_le ℓ0 m' n'
  obtain ⟨s', Γa, hs', hsupp, hhom, hsub, hprop⟩ :=
    AllFour.lem_refine_proof p Γ (kX k l) hΓ a haZ
  have hcardX : (kX k l).card = k := by
    rw [kX_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcardX] at hs'
  refine ⟨s', Γa, Tp T L a bW, hs', hhom hΓh, hsupp, hsub, Tp_form hT hL hnorm,
    (prank_T_sub_Tp hT hL hnorm (by omega)).mono (Nat.mul_le_mul_left _ hℓ0), ?_⟩
  intro s₀ hks hsp x hx
  obtain ⟨Δ, hΔ0, -, hΔc⟩ := Finset.exists_subsuperset_card_eq
    (s := ({0} : Finset (ZMod p))) (t := Finset.univ) (n := s₀) (Finset.subset_univ _)
    (by rw [Finset.card_singleton]; omega) (by rw [Finset.card_univ, ZMod.card]; exact hsp)
  have h0Δ : (0 : ZMod p) ∈ Δ := hΔ0 (Finset.mem_singleton_self _)
  have hxξ : ∀ ξ : Fin k → ZMod p, (fun i => a i + extk ξ i • x i) ∈ Γ.zeroSet :=
    fun ξ => hprop x hx _ (fun i _ => Submodule.mem_span_pair.2 ⟨1, extk ξ i, by simp⟩)
  have key := Tp_arank (T := T) (L := L) (a := a) (bW := bW) hT hL hnorm hk hl hLlin' x β hβ0
    Δ h0Δ (by rw [hΔc]; exact hks)
    (fun ξ _ => hrkZ _ (hxξ ξ)) (fun ξ _ V hV => hβ _ (hxξ ξ) V (hback _ hV))
  rw [hΔc] at key
  refine key.trans ?_
  have hpos : (0 : ℝ) < (s₀ : ℝ) - k := by
    have : (k : ℝ) < s₀ := by exact_mod_cast hks
    linarith
  have hmono : (k : ℝ) * 2 ^ (k - 1) * ℓ0 / ((s₀ : ℝ) - k) ≤
      (k : ℝ) * 2 ^ (k - 1) * ℓ / ((s₀ : ℝ) - k) := by
    apply div_le_div_of_nonneg_right _ hpos.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ0) (by positivity)
  linarith


end KernelMain

end RestrictedKAP.PIT.ChenYe.AllFour2
