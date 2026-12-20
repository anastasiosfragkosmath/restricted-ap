module

public import RestrictedKAP.PIT.ChenYeE1a

/-!
# Chen-Ye over an arbitrary finite field `E`: `ar ≤ pr` and the matrix case (part b)

`E`-version of `ChenYeBasic`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Small Finset
open scoped BigOperators Classical

lemma density_kerE {E : Type*} [Field E] [Fintype E] {A : Type*} [AddCommGroup A] [Fintype A]
    (φ : A →+ E) :
    (1 : ℝ) / Fintype.card E ≤ 𝔼 y : A, (if φ y = 0 then (1 : ℝ) else 0) := by
  have h1 := AddSubgroup.card_ker_mul_card_range φ
  have h2 : Nat.card φ.range ≤ Fintype.card E := by
    have := Nat.card_le_card_of_injective (Subtype.val : φ.range → E) Subtype.val_injective
    simpa [Nat.card_eq_fintype_card] using this
  have h3 : Nat.card φ.ker = (univ.filter fun y => φ y = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  have h4 : Nat.card A = Fintype.card A := Nat.card_eq_fintype_card
  have hr : 0 < Nat.card φ.range := Nat.card_pos
  have hp : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, ← h3]
  simp only [Finset.card_univ]
  rw [div_le_div_iff₀ hp hA]
  have : (Nat.card φ.ker : ℝ) * Nat.card φ.range = Fintype.card A := by
    rw [← h4]; exact_mod_cast h1
  have h2' : (Nat.card φ.range : ℝ) ≤ Fintype.card E := by exact_mod_cast h2
  have hk : (0 : ℝ) ≤ Nat.card φ.ker := Nat.cast_nonneg _
  nlinarith

section Single

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
  {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

lemma single_biasE {I : Finset ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    {β γ : (∀ i, G i) → E} (hβ : IsFormOnE E I β) (hγ : IsFormOnE E Iᶜ γ) :
    (1 : ℝ) / Fintype.card E ≤ (biasE p E (fun x => β x * γ x)).re := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨c, hc⟩ := hIc
  have hform := isFormOnE_prod_compl hβ hγ
  rw [biasE_eq_expect_ind hform (Finset.mem_univ c), Complex.re_expect]
  have h1 : ∀ x : ∀ i, G i, (if β x = 0 then (1 : ℝ) else 0) ≤
      (if (∀ y : G c, (fun x => β x * γ x) (Function.update x c y) = 0) then (1 : ℂ)
        else 0).re := by
    intro x
    by_cases h : β x = 0
    · have : ∀ y : G c, (fun x => β x * γ x) (Function.update x c y) = 0 := by
        intro y
        have : β (Function.update x c y) = β x :=
          hβ.1 _ _ (fun j hj => Function.update_of_ne
            (fun e => (Finset.mem_compl.1 hc) (by rw [← e]; exact hj)) _ _)
        simp [this, h]
      simp [h, this]
    · simp [h]
      split_ifs <;> simp
  refine le_trans ?_ (Finset.expect_le_expect fun x _ => h1 x)
  rw [← RestrictedAPInverse.Mil26E.expect_expect_update (G := G) i
    (fun x => if β x = 0 then (1 : ℝ) else 0)]
  calc (1 : ℝ) / Fintype.card E = 𝔼 x : ∀ i, G i, (1 : ℝ) / Fintype.card E := by simp
    _ ≤ _ := Finset.expect_le_expect fun x _ =>
        density_kerE (sliceLin hβ hi x).toAddMonoidHom

lemma sum_biasE [Nonempty ι] {J : Type} [DecidableEq J] (f : J → (∀ i, G i) → E) (s : Finset J)
    (hf : ∀ j ∈ s, IsFormOnE E Finset.univ (f j))
    (hb : ∀ j ∈ s, (1 : ℝ) / Fintype.card E ≤ (biasE p E (f j)).re) :
    IsFormOnE E Finset.univ (fun x => ∑ j ∈ s, f j x) ∧
      ((1 : ℝ) / Fintype.card E) ^ s.card ≤ (biasE p E (fun x => ∑ j ∈ s, f j x)).re := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using isFormOnE_zero (E := E) (G := G) Finset.univ
    · have : biasE p E (fun x : (∀ i, G i) => ∑ j ∈ (∅ : Finset J), f j x) = 1 := by
        simp [biasE, psiE_zero]
      rw [this, Finset.card_empty]; simp
  | insert j s hj ih =>
    have ih' := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have hfj := hf j (Finset.mem_insert_self _ _)
    have hbj := hb j (Finset.mem_insert_self _ _)
    have hform : IsFormOnE E Finset.univ (fun x => ∑ k ∈ insert j s, f k x) := by
      have := isFormOnE_add hfj ih'.1
      simpa [Finset.sum_insert hj] using this
    refine ⟨hform, ?_⟩
    have hmul := biasE_mul_le (p := p) _ Finset.univ rfl hfj ih'.1
    obtain ⟨b1, hb1, e1⟩ := biasE_real (p := p) Finset.univ_nonempty hfj
    obtain ⟨b2, hb2, e2⟩ := biasE_real (p := p) Finset.univ_nonempty ih'.1
    rw [e1, e2] at hmul
    rw [e1] at hbj
    have h2 := ih'.2
    rw [e2] at h2
    simp only [Complex.ofReal_re, ← Complex.ofReal_mul] at hmul hbj h2
    simp only [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hq : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    calc ((1 : ℝ) / Fintype.card E) ^ s.card * (1 / Fintype.card E) ≤ b2 * b1 := by
          apply mul_le_mul h2 hbj (by positivity) hb2
      _ ≤ _ := by rw [mul_comm]; exact hmul

end Single

/-- `ar ≤ pr` over `E`: a partition-rank decomposition of rank `r` forces `ar ≤ r`. -/
theorem arankE_le_of_PRLE {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]
    (T : (∀ i, G i) → E) {r : ℕ} (hT : PRLE E T r) : arankE p E T ≤ r := by
  obtain ⟨r', hr', I, β, γ, h, e⟩ := hT
  have hT' : T = fun x => ∑ j, β j x * γ j x := funext e
  have hq1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
  have hr'' : (r' : ℝ) ≤ r := by exact_mod_cast hr'
  rcases Nat.eq_zero_or_pos r' with h0 | hpos
  · subst h0
    have hb : biasE p E T = 1 := by
      simp [biasE, hT', psiE_zero]
    unfold arankE
    rw [hb]
    simp
  · have : Nonempty ι := by
      obtain ⟨i, _⟩ := (h ⟨0, hpos⟩).1
      exact ⟨i⟩
    have hs := sum_biasE (p := p) (fun j : Fin r' => fun x => β j x * γ j x) Finset.univ
      (fun j _ => isFormOnE_prod_compl (h j).2.2.1 (h j).2.2.2)
      (fun j _ => single_biasE (h j).1 (h j).2.1 (h j).2.2.1 (h j).2.2.2)
    rw [← hT'] at hs
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    have hpos' : (0 : ℝ) < ((1 : ℝ) / Fintype.card E) ^ r' := by
      have : (0 : ℝ) < Fintype.card E := by linarith
      positivity
    have hlog := Real.logb_le_logb_of_le hq1 hpos' hs.2
    have : Real.logb (Fintype.card E) (((1 : ℝ) / Fintype.card E) ^ r') = -(r' : ℝ) := by
      rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one hq1]
      ring
    unfold arankE
    linarith

section Matrix

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
  {G : Fin 2 → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

/-- The point of `∏ Gᵢ` with coordinates `a, b`. -/
def ptE (a : G 0) (b : G 1) : ∀ i, G i :=
  Function.update (Function.update (0 : ∀ i, G i) 1 b) 0 a

lemma ptE_zero (a : G 0) (b : G 1) : ptE a b 0 = a := by simp [ptE]

lemma ptE_one (a : G 0) (b : G 1) : ptE a b 1 = b := by
  simp [ptE]

lemma ptE_eq' (a : G 0) (b : G 1) :
    ptE a b = Function.update (Function.update (0 : ∀ i, G i) 0 a) 1 b := by
  unfold ptE
  exact (Function.update_comm (show (0 : Fin 2) ≠ 1 by decide) _ _ _).symm

variable {T : (∀ i, G i) → E} (hT : IsFormOnE E Finset.univ T)
include hT

lemma T_eqE (x : ∀ i, G i) : T x = T (ptE (x 0) (x 1)) := by
  refine hT.1 _ _ fun i _ => ?_
  fin_cases i
  · simp [ptE_zero]
  · simp [ptE_one]

lemma T_add0E (a a' : G 0) (b : G 1) : T (ptE (a + a') b) = T (ptE a b) + T (ptE a' b) :=
  hT.2.1 0 (Finset.mem_univ _) (Function.update (0 : ∀ i, G i) 1 b) a a'

lemma T_smul0E (c : E) (a : G 0) (b : G 1) : T (ptE (c • a) b) = c * T (ptE a b) :=
  hT.2.2 0 (Finset.mem_univ _) (Function.update (0 : ∀ i, G i) 1 b) c a

lemma T_add1E (a : G 0) (b b' : G 1) : T (ptE a (b + b')) = T (ptE a b) + T (ptE a b') := by
  simp only [ptE_eq']
  exact hT.2.1 1 (Finset.mem_univ _) (Function.update (0 : ∀ i, G i) 0 a) b b'

lemma T_smul1E (a : G 0) (c : E) (b : G 1) : T (ptE a (c • b)) = c * T (ptE a b) := by
  simp only [ptE_eq']
  exact hT.2.2 1 (Finset.mem_univ _) (Function.update (0 : ∀ i, G i) 0 a) c b

/-- The linear map `a ↦ T(a, ·)`. -/
def LamE : G 0 →ₗ[E] (G 1 → E) where
  toFun a := fun b => T (ptE a b)
  map_add' a a' := funext fun b => T_add0E hT a a' b
  map_smul' c a := funext fun b => T_smul0E hT c a b

lemma biasE_Lam :
    (biasE p E T).re = ((Fintype.card E : ℝ) ^
      Module.finrank E (G 0 ⧸ LinearMap.ker (LamE hT)))⁻¹ := by
  set K : Submodule E (G 0) := LinearMap.ker (LamE hT) with hK
  have hmemK : ∀ a, a ∈ K ↔ ∀ b, T (ptE a b) = 0 := fun a => by
    simp [K, LinearMap.mem_ker, LamE, funext_iff]
  rw [biasE_eq_expect_ind hT (Finset.mem_univ (1 : Fin 2))]
  have h1 : ∀ x : ∀ i, G i,
      (if (∀ y : G 1, T (Function.update x 1 y) = 0) then (1 : ℂ) else 0) =
      (fun a : G 0 => if a ∈ K then (1 : ℂ) else 0) (x 0) := by
    intro x
    have : ∀ y : G 1, T (Function.update x 1 y) = T (ptE (x 0) y) := by
      intro y
      rw [T_eqE hT (Function.update x 1 y)]
      simp
    simp only [this, hmemK]
  simp_rw [h1]
  have h2 : 𝔼 x : ∀ i, G i, (fun a : G 0 => if a ∈ K then (1 : ℂ) else 0) (x 0) =
      𝔼 a : G 0, (if a ∈ K then (1 : ℂ) else 0) := by
    rw [← RestrictedAPInverse.Mil26E.expect_expect_update (G := G) 0
      (fun x => (fun a : G 0 => if a ∈ K then (1 : ℂ) else 0) (x 0))]
    simp
  rw [h2, Complex.re_expect]
  have h3 : ∀ a : G 0, ((if a ∈ K then (1 : ℂ) else 0)).re = if a ∈ K then (1 : ℝ) else 0 := by
    intro a; split_ifs <;> simp
  simp_rw [h3]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]
  have h4 : (univ.filter fun a : G 0 => a ∈ K).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfin : Module.finrank E (G 0 ⧸ K) + Module.finrank E K =
      Module.finrank E (G 0) := Submodule.finrank_quotient_add_finrank K
  have hc1 : Nat.card K = Fintype.card E ^ Module.finrank E K := by
    rw [Module.natCard_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
  have hc2 : Nat.card (G 0) = Fintype.card E ^ Module.finrank E (G 0) := by
    rw [Module.natCard_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
  have hp : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [h4, Finset.card_univ, ← Nat.card_eq_fintype_card, hc1, hc2, ← hfin]
  push_cast
  rw [pow_add]
  field_simp

lemma prLE_Lam :
    PRLE E T (Module.finrank E (G 0 ⧸ LinearMap.ker (LamE hT))) := by
  set K : Submodule E (G 0) := LinearMap.ker (LamE hT) with hK
  have hmemK : ∀ a, a ∈ K ↔ ∀ b, T (ptE a b) = 0 := fun a => by
    simp [K, LinearMap.mem_ker, LamE, funext_iff]
  have : Module.Finite E (G 0 ⧸ K) := Module.Finite.of_finite
  let bs := Module.finBasis E (G 0 ⧸ K)
  set r := Module.finrank E (G 0 ⧸ K)
  choose g hg using fun k => K.mkQ_surjective (bs k)
  have hdec : ∀ (a : G 0) (b : G 1),
      T (ptE a b) = ∑ k : Fin r, bs.coord k (K.mkQ a) * T (ptE (g k) b) := by
    intro a b
    have hz : K.mkQ (a - ∑ k : Fin r, bs.coord k (K.mkQ a) • g k) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hg]
      have := bs.sum_repr (K.mkQ a)
      simp only [Module.Basis.coord_apply]
      rw [this, sub_self]
    have hmem : a - ∑ k : Fin r, bs.coord k (K.mkQ a) • g k ∈ K :=
      (Submodule.Quotient.mk_eq_zero K).1 hz
    have h0 : LamE hT (a - ∑ k : Fin r, bs.coord k (K.mkQ a) • g k) = 0 := hmem
    rw [map_sub, sub_eq_zero] at h0
    have := congrFun h0 b
    have e : T (ptE a b) = LamE hT a b := rfl
    rw [e, this, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  refine ⟨r, le_rfl, fun _ => {0}, fun k x => bs.coord k (K.mkQ (x 0)),
    fun k x => T (ptE (g k) (x 1)), ?_, ?_⟩
  · intro k
    have h01 : ∀ i : Fin 2, i ∈ ({0} : Finset (Fin 2))ᶜ ↔ i = 1 := by
      intro i; fin_cases i <;> simp
    refine ⟨Finset.singleton_nonempty _, ⟨1, (h01 1).2 rfl⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro x y h
      simp [h 0 (by simp)]
    · intro i hi x a b
      obtain rfl : i = 0 := by simpa using hi
      simp
    · intro i hi x c a
      obtain rfl : i = 0 := by simpa using hi
      simp
    · intro x y h
      simp [h 1 ((h01 1).2 rfl)]
    · intro i hi x a b
      obtain rfl : i = 1 := (h01 i).1 hi
      simpa using T_add1E hT (g k) a b
    · intro i hi x c a
      obtain rfl : i = 1 := (h01 i).1 hi
      simpa using T_smul1E hT (g k) c a
  · intro x
    rw [T_eqE hT x, hdec]

end Matrix

/-- The matrix case (`a = 2`): `pr ≤ ar`. -/
theorem matrix_caseE {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (G : Fin 2 → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]
    (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T) :
    ∃ r : ℕ, (r : ℝ) ≤ arankE p E T ∧ PRLE E T r := by
  refine ⟨Module.finrank E (G 0 ⧸ LinearMap.ker (LamE hT)), ?_, prLE_Lam hT⟩
  have hq1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
  unfold arankE
  rw [biasE_Lam (p := p) hT, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one hq1]
  simp

end RestrictedKAP.PIT.ChenYe.E
