module

public import RestrictedKAP.PIT.Defs
public import RestrictedKAP.PIT.External
public import RestrictedKAP.PIT.CommonFactorsProofs
public import RestrictedAPInverse.Mil26E.PosCor
public import RestrictedAPInverse.Mil26E.LinSysVanishCore
public import RestrictedAPInverse.Rank.StrongForms

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.ChenYe.Basic

open RestrictedAPInverse RestrictedAPInverse.Mil26E RestrictedAPInverse.Rank Finset

lemma density_ker {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [Fintype A]
    (φ : A →+ ZMod p) :
    (1 : ℝ) / p ≤ 𝔼 y : A, (if φ y = 0 then (1 : ℝ) else 0) := by
  classical
  have h1 := AddSubgroup.card_ker_mul_card_range φ
  have h2 : Nat.card φ.range ≤ p := by
    have := Nat.card_le_card_of_injective (Subtype.val : φ.range → ZMod p) Subtype.val_injective
    simpa [Nat.card_zmod] using this
  have h3 : Nat.card φ.ker = (univ.filter fun y => φ y = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  have h4 : Nat.card A = Fintype.card A := Nat.card_eq_fintype_card
  have hr : 0 < Nat.card φ.range := Nat.card_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, ← h3]
  simp only [Finset.card_univ]
  rw [div_le_div_iff₀ hp hA]
  have : (Nat.card φ.ker : ℝ) * Nat.card φ.range = Fintype.card A := by
    rw [← h4]; exact_mod_cast h1
  have h2' : (Nat.card φ.range : ℝ) ≤ p := by exact_mod_cast h2
  have hk : (0 : ℝ) ≤ Nat.card φ.ker := Nat.cast_nonneg _
  nlinarith

section Single

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma isFormOn_prod_compl {I : Finset ι} {β γ : (∀ i, G i) → ZMod p}
    (hβ : IsFormOn p I β) (hγ : IsFormOn p Iᶜ γ) :
    IsFormOn p Finset.univ (fun x => β x * γ x) := by
  have := isFormOn_mul_disjoint (disjoint_compl_right (a := I)) hβ hγ
  rwa [Finset.union_compl] at this

open Classical in
lemma single_bias {I : Finset ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    {β γ : (∀ i, G i) → ZMod p} (hβ : IsFormOn p I β) (hγ : IsFormOn p Iᶜ γ) :
    (1 : ℝ) / p ≤ (bias p (fun x => β x * γ x)).re := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨c, hc⟩ := hIc
  have hform := isFormOn_prod_compl hβ hγ
  rw [bias_eq_expect_ind hform (Finset.mem_univ c), Complex.re_expect]
  have h1 : ∀ x : ∀ i, G i, (if β x = 0 then (1 : ℝ) else 0) ≤
      (if (∀ y : G c, (fun x => β x * γ x) (Function.update x c y) = 0) then (1 : ℂ) else 0).re := by
    intro x
    by_cases h : β x = 0
    · have : ∀ y : G c, (fun x => β x * γ x) (Function.update x c y) = 0 := by
        intro y
        have : β (Function.update x c y) = β x :=
          hβ.1 _ _ (fun j hj => Function.update_of_ne (fun e => (Finset.mem_compl.1 hc) (by rw [← e]; exact hj)) _ _)
        simp [this, h]
      simp [h, this]
    · simp [h]
      split_ifs <;> simp
  refine le_trans ?_ (Finset.expect_le_expect fun x _ => h1 x)
  rw [← Mil26E.expect_expect_update (G := G) i (fun x => if β x = 0 then (1 : ℝ) else 0)]
  calc (1 : ℝ) / p = 𝔼 x : ∀ i, G i, (1 : ℝ) / p := by simp
    _ ≤ _ := Finset.expect_le_expect fun x _ => density_ker (lineAdd hβ hi x)

end Single

section Sum

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma sum_bias [Nonempty ι] {J : Type} [DecidableEq J] (f : J → (∀ i, G i) → ZMod p) (s : Finset J)
    (hf : ∀ j ∈ s, IsFormOn p Finset.univ (f j)) (hb : ∀ j ∈ s, (1 : ℝ) / p ≤ (bias p (f j)).re) :
    IsFormOn p Finset.univ (fun x => ∑ j ∈ s, f j x) ∧
      ((1 : ℝ) / p) ^ s.card ≤ (bias p (fun x => ∑ j ∈ s, f j x)).re := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using isFormOn_zero (p := p) (G := G) Finset.univ
    · have : bias p (fun x : (∀ i, G i) => ∑ j ∈ (∅ : Finset J), f j x) = 1 := by
        simp [bias, ep_zero]
      rw [this, Finset.card_empty]; simp
  | insert j s hj ih =>
    have ih' := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have hfj := hf j (Finset.mem_insert_self _ _)
    have hbj := hb j (Finset.mem_insert_self _ _)
    have hform : IsFormOn p Finset.univ (fun x => ∑ k ∈ insert j s, f k x) := by
      have := isFormOn_add hfj ih'.1
      simpa [Finset.sum_insert hj] using this
    refine ⟨hform, ?_⟩
    have hmul := bias_mul_le _ Finset.univ rfl hfj ih'.1
    obtain ⟨b1, hb1, e1⟩ := bias_real Finset.univ_nonempty hfj
    obtain ⟨b2, hb2, e2⟩ := bias_real Finset.univ_nonempty ih'.1
    rw [e1, e2] at hmul
    rw [e1] at hbj
    have h2 := ih'.2
    rw [e2] at h2
    simp only [Complex.ofReal_re, ← Complex.ofReal_mul] at hmul hbj h2
    simp only [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    calc ((1 : ℝ) / p) ^ s.card * (1 / p) ≤ b2 * b1 := by
          apply mul_le_mul h2 hbj (by positivity) hb2
      _ ≤ _ := by rw [mul_comm]; exact hmul

end Sum

theorem arank_le_prank_proof (a : ℕ) (ha : 2 ≤ a) (p : ℕ) [Fact p.Prime] (G : Fin a → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T) :
    arank p T ≤ prank p T := by
  have hne : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have hspec := RestrictedKAP.PIT.CFProofs.prank_spec ha T hT
  obtain ⟨r', hr', I, β, γ, h, e⟩ := hspec
  have hT' : T = fun x => ∑ j, β j x * γ j x := funext e
  have hs := sum_bias (fun j : Fin r' => fun x => β j x * γ j x) Finset.univ
    (fun j _ => isFormOn_prod_compl (h j).2.2.1 (h j).2.2.2)
    (fun j _ => single_bias (h j).1 (h j).2.1 (h j).2.2.1 (h j).2.2.2)
  rw [← hT'] at hs
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpos : (0 : ℝ) < ((1 : ℝ) / p) ^ r' := by positivity
  have hlog := Real.logb_le_logb_of_le hp1 hpos hs.2
  have : Real.logb p (((1 : ℝ) / p) ^ r') = -(r' : ℝ) := by
    rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one hp1]
    ring
  have hr'' : (r' : ℝ) ≤ prank p T := by exact_mod_cast hr'
  unfold arank
  linarith


section Matrix

variable {p : ℕ} [Fact p.Prime] {G : Fin 2 → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The point of `∏ Gᵢ` with coordinates `a, b`. -/
def pt (a : G 0) (b : G 1) : ∀ i, G i :=
  Function.update (Function.update (0 : ∀ i, G i) 1 b) 0 a

lemma pt_zero (a : G 0) (b : G 1) : pt a b 0 = a := by simp [pt]

lemma pt_one (a : G 0) (b : G 1) : pt a b 1 = b := by
  simp [pt]

lemma pt_eq' (a : G 0) (b : G 1) :
    pt a b = Function.update (Function.update (0 : ∀ i, G i) 0 a) 1 b := by
  unfold pt
  exact (Function.update_comm (show (0 : Fin 2) ≠ 1 by decide) _ _ _).symm

variable {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p Finset.univ T)
include hT

lemma T_eq (x : ∀ i, G i) : T x = T (pt (x 0) (x 1)) := by
  refine hT.1 _ _ fun i _ => ?_
  fin_cases i
  · simp [pt_zero]
  · simp [pt_one]

lemma T_add0 (a a' : G 0) (b : G 1) : T (pt (a + a') b) = T (pt a b) + T (pt a' b) :=
  hT.2 0 (Finset.mem_univ _) (Function.update (0 : ∀ i, G i) 1 b) a a'

lemma T_smul0 (c : ZMod p) (a : G 0) (b : G 1) : T (pt (c • a) b) = c * T (pt a b) :=
  hT.map_update_smul (Finset.mem_univ _) (Function.update (0 : ∀ i, G i) 1 b) c a

lemma T_add1 (a : G 0) (b b' : G 1) : T (pt a (b + b')) = T (pt a b) + T (pt a b') := by
  simp only [pt_eq']
  exact hT.2 1 (Finset.mem_univ _) (Function.update (0 : ∀ i, G i) 0 a) b b'

/-- The linear map `a ↦ T(a, ·)`. -/
def Lam : G 0 →ₗ[ZMod p] (G 1 → ZMod p) where
  toFun a := fun b => T (pt a b)
  map_add' a a' := funext fun b => T_add0 hT a a' b
  map_smul' c a := funext fun b => T_smul0 hT c a b

lemma bias_Lam :
    (bias p T).re = ((p : ℝ) ^ Module.finrank (ZMod p) (G 0 ⧸ LinearMap.ker (Lam hT)))⁻¹ := by
  classical
  set K : Submodule (ZMod p) (G 0) := LinearMap.ker (Lam hT) with hK
  have hmemK : ∀ a, a ∈ K ↔ ∀ b, T (pt a b) = 0 := fun a => by
    simp [K, LinearMap.mem_ker, Lam, funext_iff]
  rw [bias_eq_expect_ind hT (Finset.mem_univ (1 : Fin 2))]
  have h1 : ∀ x : ∀ i, G i, (if (∀ y : G 1, T (Function.update x 1 y) = 0) then (1 : ℂ) else 0) =
      (fun a : G 0 => if a ∈ K then (1 : ℂ) else 0) (x 0) := by
    intro x
    have : ∀ y : G 1, T (Function.update x 1 y) = T (pt (x 0) y) := by
      intro y
      rw [T_eq hT (Function.update x 1 y)]
      simp
    simp only [this, hmemK]
  simp_rw [h1]
  have h2 : 𝔼 x : ∀ i, G i, (fun a : G 0 => if a ∈ K then (1 : ℂ) else 0) (x 0) =
      𝔼 a : G 0, (if a ∈ K then (1 : ℂ) else 0) := by
    rw [← Mil26E.expect_expect_update (G := G) 0
      (fun x => (fun a : G 0 => if a ∈ K then (1 : ℂ) else 0) (x 0))]
    simp
  rw [h2, Complex.re_expect]
  have h3 : ∀ a : G 0, ((if a ∈ K then (1 : ℂ) else 0)).re = if a ∈ K then (1 : ℝ) else 0 := by
    intro a; split_ifs <;> simp
  simp_rw [h3]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]
  have h4 : (univ.filter fun a : G 0 => a ∈ K).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfin : Module.finrank (ZMod p) (G 0 ⧸ K) + Module.finrank (ZMod p) K =
      Module.finrank (ZMod p) (G 0) := Submodule.finrank_quotient_add_finrank K
  have hc1 : Nat.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hc2 : Nat.card (G 0) = p ^ Module.finrank (ZMod p) (G 0) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [h4, Finset.card_univ, ← Nat.card_eq_fintype_card, hc1, hc2, ← hfin]
  push_cast
  rw [pow_add]
  field_simp

lemma prLE_Lam :
    PartitionRankLE p T (Module.finrank (ZMod p) (G 0 ⧸ LinearMap.ker (Lam hT))) := by
  classical
  set K : Submodule (ZMod p) (G 0) := LinearMap.ker (Lam hT) with hK
  have hmemK : ∀ a, a ∈ K ↔ ∀ b, T (pt a b) = 0 := fun a => by
    simp [K, LinearMap.mem_ker, Lam, funext_iff]
  have : Module.Finite (ZMod p) (G 0 ⧸ K) := Module.Finite.of_finite
  let bs := Module.finBasis (ZMod p) (G 0 ⧸ K)
  set r := Module.finrank (ZMod p) (G 0 ⧸ K)
  choose g hg using fun k => K.mkQ_surjective (bs k)
  have hdec : ∀ (a : G 0) (b : G 1),
      T (pt a b) = ∑ k : Fin r, bs.coord k (K.mkQ a) * T (pt (g k) b) := by
    intro a b
    have hz : K.mkQ (a - ∑ k : Fin r, bs.coord k (K.mkQ a) • g k) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hg]
      have := bs.sum_repr (K.mkQ a)
      simp only [Module.Basis.coord_apply]
      rw [this, sub_self]
    have hmem : a - ∑ k : Fin r, bs.coord k (K.mkQ a) • g k ∈ K :=
      (Submodule.Quotient.mk_eq_zero K).1 hz
    have h0 : Lam hT (a - ∑ k : Fin r, bs.coord k (K.mkQ a) • g k) = 0 := hmem
    rw [map_sub, sub_eq_zero] at h0
    have := congrFun h0 b
    have e : T (pt a b) = Lam hT a b := rfl
    rw [e, this, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  refine ⟨r, le_rfl, fun _ => {0}, fun k x => bs.coord k (K.mkQ (x 0)),
    fun k x => T (pt (g k) (x 1)), ?_, ?_⟩
  · intro k
    have h01 : ∀ i : Fin 2, i ∈ ({0} : Finset (Fin 2))ᶜ ↔ i = 1 := by
      intro i; fin_cases i <;> simp
    refine ⟨Finset.singleton_nonempty _, ⟨1, (h01 1).2 rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro x y h
      simp [h 0 (by simp)]
    · intro i hi x a b
      obtain rfl : i = 0 := by simpa using hi
      simp
    · intro x y h
      simp [h 1 ((h01 1).2 rfl)]
    · intro i hi x a b
      obtain rfl : i = 1 := (h01 i).1 hi
      simpa using T_add1 hT (g k) a b
  · intro x
    rw [T_eq hT x, hdec]

end Matrix

theorem matrix_case_proof (p : ℕ) [Fact p.Prime] (G : Fin 2 → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p)
    (hT : IsFormOn p Finset.univ T) :
    ∃ r : ℕ, (r : ℝ) ≤ arank p T ∧ PartitionRankLE p T r := by
  refine ⟨Module.finrank (ZMod p) (G 0 ⧸ LinearMap.ker (Lam hT)), ?_, prLE_Lam hT⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  unfold arank
  rw [bias_Lam hT, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one hp1]
  simp


end RestrictedKAP.PIT.ChenYe.Basic

