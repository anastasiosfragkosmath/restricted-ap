module

public import RestrictedAPInverse.Extension.MainThmStep
public import RestrictedAPInverse.Rank.Mono
public import RestrictedAPInverse.Rank.TypeTransport

/-!
# [MultilinearExtensions] Theorem 1.4: removing the highly biased forms and the codimension count (`arXiv:1906.04807v1/main.tex` L321, L567, L582-L587)

* `strong_on_S`: the strong inverse theorem for a form on
  a coordinate set `S` of `j + 1` coordinates, from `StrongWith j C D` (`Strong(j+1)` of [LukaRank]) transported to the index
  type `↥S` (`strongWith_on_type`). It is used in the bias form `c ≤ bias α` of [LukaRank] with `c = τ`, the threshold of
  `eq.structMap`; this is the "analytic-rank form with `r ≤ log_f c⁻¹`" (the
  translation `C (r+1)^D ≤ C 2^D (r^D+1)` is not needed: the bound is used as `logb p (p/c) ≤ 1 + 2k² + X`, `logb_div_Tq_le`).
* `prop_core`: Proposition `mainThmIndStep` with
  explicit natural-number constants, for a mixed-linear map with at most `m` components. The threshold is
  `τ = Tq p k (4 m)` (the source's `(1/2k²) p^{-(2k²+k+1)(m+1)2^{2k+3}}` with `m` replaced by `4m`, which `extension_step` needs
  for the intersection of the three slice varieties). The count of the defining forms of the new
  variety is `≤ m² + m R + m`, where `R = ⌈C⌉ (A_k (m+1))^⌈D⌉` bounds the number of factors `β_t` of each `α_j`
  (the source writes `m'`, `m^2 + m + m'`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma isFormOn_restrictLift (S : Finset ι) {I' : Finset S} {f : (∀ i : S, G i.1) → ZMod p}
    (hf : IsFormOn (ι := S) (G := fun i : S => G i.1) p I' f) :
    IsFormOn p (I'.map (Function.Embedding.subtype _)) (fun w => f (S.restrict w)) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · refine hf.1 _ _ fun i hiI => ?_
    exact h i.1 (Finset.mem_map.2 ⟨i, hiI, rfl⟩)
  · obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    have e : ∀ c : G i'.1, S.restrict (Function.update x i'.1 c) = Function.update (S.restrict x) i' c :=
      fun c => restrict_update_of_mem S x i'.2 c
    have key : ∀ a b : G i'.1, f (S.restrict (Function.update x i'.1 (a + b))) =
        f (S.restrict (Function.update x i'.1 a)) + f (S.restrict (Function.update x i'.1 b)) := by
      intro a b
      rw [e, e, e]
      exact hf.2 i' hi' _ a b
    exact key a b

/-- **The strong inverse theorem**, transported to the coordinate set `S` ([MultilinearExtensions] L321): a form `α` on a set `S` of `j + 1` coordinates with bias at
least `c > 0` is a sum of products `β_t γ_t`; in particular its zero set contains the zero set of the factors `β_t`, forms on
nonempty proper subsets `I_t ⊊ S`. Uses `Strong(j+1)` of [LukaRank] (`StrongWith j C D`). -/
theorem strong_on_S {j : ℕ} {C D : ℝ} (hS : StrongWith j C D) (S : Finset ι) (hcard : S.card = j + 1)
    {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p S α) {c : ℝ} (hc : 0 < c) (hcb : c ≤ (bias p α).re) :
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
      ∃ (I : Fin r → Finset ι) (b : Fin r → (∀ i, G i) → ZMod p),
        (∀ t, (I t).Nonempty ∧ I t ⊆ S ∧ I t ≠ S ∧ IsFormOn p (I t) (b t)) ∧
          ∀ w, (∀ t, b t w = 0) → α w = 0 := by
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨s0, hs0⟩ := hSne
  have hκ : Fintype.card S = j + 1 := by rw [Fintype.card_coe]; exact hcard
  obtain ⟨r, hr, I', b', g', hI, hconc⟩ := strongWith_on_type (p := p) hS (κ := S) hκ ⟨s0, hs0⟩
    (fun i : S => G i.1) (sliceForm S 0 α) (isFormOn_sliceForm_self S 0 hα) hc
    (by rw [← bias_sliceForm S 0 hα]; exact hcb)
  refine ⟨r, hr, fun t => (I' t).map (Function.Embedding.subtype _),
    fun t w => b' t (S.restrict w), fun t => ⟨?_, ?_, ?_, ?_⟩, fun w hw => ?_⟩
  · exact (hI t).1.map
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hi
    exact i'.2
  · intro hEq
    have : s0 ∈ S := hs0
    rw [← hEq] at this
    obtain ⟨i', hi', hi's⟩ := Finset.mem_map.1 this
    have : i' = ⟨s0, hs0⟩ := Subtype.ext hi's
    subst this
    exact (hI t).2.1 hi'
  · exact isFormOn_restrictLift S (hI t).2.2.1
  · have h1 : α w = ∑ t, b' t (S.restrict w) * g' t (S.restrict w) := by
      have := hconc (S.restrict w)
      simp only [sliceForm] at this
      rw [← form_sext_zero S hα w]
      exact this
    rw [h1]
    exact Finset.sum_eq_zero fun t _ => by
      have h0 : b' t (S.restrict w) = 0 := hw t
      rw [h0, zero_mul]

/-- The logarithm of the inverse of the threshold `Tq p k N`: `log_p (p / Tq) ≤ 1 + 2k² + (2k²+k+1)(N+1)2^{2k+3}`. -/
lemma logb_div_Tq_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    Real.logb p (p / Tq p k N) ≤
      ((1 + 2 * k ^ 2 + (2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3) : ℕ) : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : 0 < Tq p k N := by
    unfold Tq
    positivity
  rw [Real.logb_le_iff_le_rpow hp1 (div_pos hp0 hT), Real.rpow_natCast]
  set X : ℕ := (2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3) with hX
  have h2k : (2 * (k : ℝ) ^ 2) ≤ (p : ℝ) ^ (2 * k ^ 2) := by
    have h1 : 2 * k ^ 2 < 2 ^ (2 * k ^ 2) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * k ^ 2) ≤ p ^ (2 * k ^ 2) := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _
    have h3 : 2 * k ^ 2 ≤ p ^ (2 * k ^ 2) := h1.le.trans h2
    exact_mod_cast h3
  have hTe : Tq p k N = 1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ X)⁻¹ := rfl
  rw [hTe, pow_add, pow_add, pow_one]
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
  have hpX : (0 : ℝ) < (p : ℝ) ^ X := by positivity
  calc (p : ℝ) / (1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ X)⁻¹) = (p : ℝ) * (2 * (k : ℝ) ^ 2) * (p : ℝ) ^ X := by
        field_simp
    _ ≤ (p : ℝ) * (p : ℝ) ^ (2 * k ^ 2) * (p : ℝ) ^ X := by gcongr

/-- The constant `A_k` with `1 + 2k² + (2k²+k+1)(4m+1)2^{2k+3} ≤ A_k (m+1)`. -/
def Aconst (k : ℕ) : ℕ := 1 + 2 * k ^ 2 + 4 * ((2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3))

lemma M_le_Aconst (k m : ℕ) :
    1 + 2 * k ^ 2 + (2 * k ^ 2 + k + 1) * (4 * m + 1) * 2 ^ (2 * k + 3) ≤ Aconst k * (m + 1) := by
  unfold Aconst
  nlinarith [Nat.zero_le (m * ((2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3))), Nat.zero_le (m * (1 + 2 * k ^ 2)),
    Nat.zero_le ((2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3))]

/-- The rank bound for a form of bias at least `Tq p k (4 m)`, with natural constants. -/
lemma rank_bound {k m : ℕ} (hk : 1 ≤ k) {Cs Ds : ℝ} (hC : 0 ≤ Cs) (hD : 0 ≤ Ds) {r : ℕ}
    (hr : (r : ℝ) ≤ Cs * Real.logb p (p / Tq p k (4 * m)) ^ Ds)
    (hL : 0 ≤ Real.logb p (p / Tq p k (4 * m))) : r ≤ ⌈Cs⌉₊ * (Aconst k * (m + 1)) ^ ⌈Ds⌉₊ := by
  have h1 := logb_div_Tq_le (p := p) hk (4 * m)
  have h2 : ((1 + 2 * k ^ 2 + (2 * k ^ 2 + k + 1) * (4 * m + 1) * 2 ^ (2 * k + 3) : ℕ) : ℝ) ≤
      ((Aconst k * (m + 1) : ℕ) : ℝ) := by exact_mod_cast M_le_Aconst k m
  have h3 : Real.logb p (p / Tq p k (4 * m)) ≤ ((Aconst k * (m + 1) : ℕ) : ℝ) := h1.trans h2
  have hA1 : (1 : ℝ) ≤ ((Aconst k * (m + 1) : ℕ) : ℝ) := by
    have : 1 ≤ Aconst k * (m + 1) := by
      unfold Aconst
      have : 1 ≤ 1 + 2 * k ^ 2 + 4 * ((2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3)) := by omega
      nlinarith
    exact_mod_cast this
  have h4 : Real.logb p (p / Tq p k (4 * m)) ^ Ds ≤ ((Aconst k * (m + 1) : ℕ) : ℝ) ^ Ds :=
    Real.rpow_le_rpow hL h3 hD
  have h5 : ((Aconst k * (m + 1) : ℕ) : ℝ) ^ Ds ≤ ((Aconst k * (m + 1) : ℕ) : ℝ) ^ (⌈Ds⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (Nat.le_ceil Ds)
  rw [Real.rpow_natCast] at h5
  have h6 : (r : ℝ) ≤ (⌈Cs⌉₊ : ℝ) * ((Aconst k * (m + 1) : ℕ) : ℝ) ^ ⌈Ds⌉₊ := by
    calc (r : ℝ) ≤ Cs * Real.logb p (p / Tq p k (4 * m)) ^ Ds := hr
      _ ≤ Cs * ((Aconst k * (m + 1) : ℕ) : ℝ) ^ ⌈Ds⌉₊ :=
          mul_le_mul_of_nonneg_left (h4.trans h5) hC
      _ ≤ (⌈Cs⌉₊ : ℝ) * ((Aconst k * (m + 1) : ℕ) : ℝ) ^ ⌈Ds⌉₊ :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil Cs) (by positivity)
  exact_mod_cast h6

lemma Tq_pos (k N : ℕ) (hk : 1 ≤ k) : 0 < Tq p k N := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold Tq
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

lemma Tq_le_one (k N : ℕ) (hk : 1 ≤ k) : Tq p k N ≤ 1 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold Tq
  have h1 : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h2 : ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  calc 1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3)))⁻¹
      ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

open Classical in
/-- **`MLExt.mainThmIndStep`** ([MultilinearExtensions] Proposition `mainThmIndStep`, L553-L587) with explicit constants: if
`Strong(j+1)` holds with constants `Cs, Ds` for all `j ≤ |ι|`, then a multilinear map on the variety of a mixed-linear map `β`
with `m` components whose coordinate sets lie in the down-set `F` (of nonempty sets), with `S` maximal in `F`, agrees with a
multilinear map `Φ` on a variety defined by at most `m² + m R + m` forms with coordinate sets in `F ∖ {S}`,
`R = ⌈Cs⌉ (A_k (m+1))^⌈Ds⌉`. -/
theorem prop_core {Cs Ds : ℝ} (hCs : 0 ≤ Cs) (hDs : 0 ≤ Ds)
    (hSt : ∀ j ≤ Fintype.card ι, StrongWith j Cs Ds) {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    {F : Set (Finset ι)} (hF0 : ∀ I ∈ F, I.Nonempty) (hFd : ∀ I ∈ F, ∀ J, J ⊆ I → J.Nonempty → J ∈ F)
    {S : Finset ι} (hSF : S ∈ F) (hSmax : ∀ I ∈ F, S ⊆ I → I = S) {m : ℕ} (β : MixedLinearMap p G m)
    (hβ : ∀ j, β.supp j ∈ F) {φ : (∀ i, G i) → H} (hφ : IsMultilinearOn β.zeroSet φ) :
    ∃ (r : ℕ), r ≤ m * m + (m * (⌈Cs⌉₊ * (Aconst (Fintype.card ι) * (m + 1)) ^ ⌈Ds⌉₊) + m) ∧
      ∃ γ : MixedLinearMap p G r, (∀ j, γ.supp j ∈ F ∧ γ.supp j ≠ S) ∧
        ∃ Φ : (∀ i, G i) → H, IsMultilinearOn γ.zeroSet Φ ∧ ∀ x ∈ β.zeroSet, x ∈ γ.zeroSet → Φ x = φ x := by
  have hS : S.Nonempty := hF0 S hSF
  have hk1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨hS.choose⟩
  set τ := Tq p (Fintype.card ι) (4 * m) with hτ
  obtain ⟨κ, _, e, isA, hA, hlow⟩ := basis_choice β S hS τ
  have hcard : Fintype.card κ = m := by
    have h1 := Module.finrank_eq_card_basis e
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let ord : κ → ℕ := fun k => (Fintype.equivFin κ k : ℕ)
  have hinj : Function.Injective ord := fun a b h => (Fintype.equivFin κ).injective (Fin.ext h)
  have hord : ∀ i < Fintype.card κ, ∃ k, ord k = i := fun i hi =>
    ⟨(Fintype.equivFin κ).symm ⟨i, hi⟩, by simp [ord]⟩
  have hlt : ∀ k, ord k < Fintype.card κ := fun k => (Fintype.equivFin κ k).2
  obtain ⟨Bq, ψq, hV, hmul, hagree⟩ :=
    claim_final β S e isA ord hS hF0 hFd hSmax hβ hφ hlow hcard.le hinj hord hlt
  -- removal of the `α`'s by the strong inverse theorem
  have hScard : 1 ≤ S.card := Finset.card_pos.2 hS
  have hSj : StrongWith (S.card - 1) Cs Ds :=
    hSt _ (by have := Finset.card_le_univ S; omega)
  have hτ0 : 0 < τ := Tq_pos _ _ hk1
  have hstr : ∀ k : {k // isA k}, ∃ r : ℕ, (r : ℝ) ≤ Cs * Real.logb p (p / τ) ^ Ds ∧
      ∃ (I : Fin r → Finset ι) (b : Fin r → (∀ i, G i) → ZMod p),
        (∀ t, (I t).Nonempty ∧ I t ⊆ S ∧ I t ≠ S ∧ IsFormOn p (I t) (b t)) ∧
          ∀ w, (∀ t, b t w = 0) → Lmap β S (e k.1) w = 0 := fun k =>
    strong_on_S hSj S (by omega) (isFormOn_Lmap β S _) hτ0 (hA k.1 k.2)
  choose r hr I b hIb hz using hstr
  have hrk : ∀ k, r k ≤ ⌈Cs⌉₊ * (Aconst (Fintype.card ι) * (m + 1)) ^ ⌈Ds⌉₊ := fun k =>
    rank_bound hk1 hCs hDs (hr k) (le_trans zero_le_one (logb_div_nonneg hτ0 (Tq_le_one _ _ hk1)))
  set R := ⌈Cs⌉₊ * (Aconst (Fintype.card ι) * (m + 1)) ^ ⌈Ds⌉₊ with hR
  -- the varieties
  have hVα : VarSet p (fun I => I ∈ F ∧ I ≠ S) (m * R)
      {w : ∀ i, G i | ∀ x : (Σ k : {k // isA k}, Fin (r k)), b x.1 x.2 w = 0} := by
    refine varSet_of_fam (fun x : (Σ k : {k // isA k}, Fin (r k)) => I x.1 x.2) (fun x w => b x.1 x.2 w)
      (fun x => (hIb x.1 x.2).2.2.2) (fun x => ?_) ?_
    · obtain ⟨hne, hsub, hneS, -⟩ := hIb x.1 x.2
      exact ⟨hFd S hSF _ hsub hne, hneS⟩
    · rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      calc ∑ k : {k // isA k}, r k ≤ ∑ k : {k // isA k}, R := Finset.sum_le_sum fun k _ => hrk k
        _ = Fintype.card {k // isA k} * R := by simp
        _ ≤ m * R := by
          apply Nat.mul_le_mul_right
          rw [← hcard]
          exact Fintype.card_subtype_le _
  have hVl : VarSet p (fun I => I ∈ F ∧ I ≠ S) m
      {w : ∀ i, G i | ∀ j : {j : Fin m // β.supp j ≠ S}, β.comp j.1 w = 0} := by
    refine varSet_of_fam (fun j : {j : Fin m // β.supp j ≠ S} => β.supp j.1) (fun j w => β.comp j.1 w)
      (fun j => β.isFormOn j.1) (fun j => ⟨hβ j.1, j.2⟩) ?_
    simp
  have hVB : VarSet p (fun I => I ∈ F ∧ I ≠ S) (m * m) Bq := by
    have := hV.mono_pred (P' := fun I => I ∈ F ∧ I ≠ S) (fun I hI => ⟨hI.1, hI.2.1⟩)
    rwa [hcard] at this
  obtain ⟨r', hr', γ, hγP, hγz⟩ := hVB.inter (hVα.inter hVl)
  refine ⟨r', hr', γ, hγP, ψq, ?_, ?_⟩
  · refine hmul.mono ?_
    rw [hγz]
    rintro w ⟨hwB, hwα, hwl⟩
    refine ⟨hwB, fun k hk => ?_, hwl⟩
    exact hz ⟨k, hk⟩ w (fun t => hwα ⟨⟨k, hk⟩, t⟩)
  · intro x hxβ hxγ
    rw [hγz] at hxγ
    obtain ⟨hxB, hxα, hxl⟩ := hxγ
    exact hagree x hxβ hxB (fun k hk => hz ⟨k, hk⟩ x (fun t => hxα ⟨⟨k, hk⟩, t⟩)) hxl

end RestrictedAPInverse.Extension
