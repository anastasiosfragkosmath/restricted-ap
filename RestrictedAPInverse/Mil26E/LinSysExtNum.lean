module

public import RestrictedAPInverse.Mil26E.LinSysExtStruct
public import RestrictedAPInverse.Mil26E.LinSysExtPoly

/-!
# [Mil26] §3: `linsystextns-induction`, the parameters of the inductive step

Step `choose-eta-and-variety-Z` of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1100-L1102):

* `extC2`: the density `c₂ = (c₁²/4)^E` of the induction hypothesis for the density `c₁²/2` (L1100);
* `extU`, `extEta`: the quasirandomness threshold `u = p^{-M(N+1)}` and the parameter
  `η = (c₁³c₂²/32) u³ / ((k+1) p^N)` (`N = 20r + 2s'`), for which the bad pairs and triples are at most
  `(c₁³c₂²/32)|G_0|²`, `(c₁³c₂²/32)|G_0|³` (L1101);
* `log_extEta`, `pbd_extLogEta`: `log (2/η)` is linear in `r + s' + log c₁⁻¹` (the printed
  `η ≥ p^{-O(r+r')} c^{O(1)}`);
* `ext_Zbeta`: the `G_0`-independent variety `Z ⊆ {β_a = 0}` for all `a` (L1102, via `cf_uniform`).

Deviation from the printed choice (L1100-L1101): `c₂` is defined with the density `c₁²/2` actually used at L1105 (the printed
`c₁²/100` is a slip), and the bounds `|X''| ≥ (1 - c₁²c₂²/100)|X'|`, `|T_x| ≥ …` are replaced by the two counts
above.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section Num

/-- The density `c₂ = (c²/4)^E` given by the induction hypothesis for the density `c²/2`. -/
def extC2 (E : ℕ) (c : ℝ) : ℝ := (c ^ 2 / 4) ^ E

/-- The quasirandomness threshold `u = p^{-M(N+1)}`. -/
def extU (p M N : ℕ) : ℝ := ((p : ℝ) ^ (M * (N + 1)))⁻¹

/-- The parameter `η = (c³c₂²/32) u³ / ((k+1) p^N)` of the split. -/
def extEta (p k M N E : ℕ) (c : ℝ) : ℝ :=
  c ^ 3 * extC2 E c ^ 2 / 32 * extU p M N ^ 3 / (((k : ℝ) + 1) * (p : ℝ) ^ N)

/-- `log (2/η)`. -/
def extLogEta (p k M N E : ℕ) (c : ℝ) : ℝ :=
  Real.log 2 + (Real.log 32 + 3 * Real.log c⁻¹ + 2 * (E * (Real.log 4 + 2 * Real.log c⁻¹))) +
    3 * (M * ((N : ℝ) + 1)) * Real.log p + Real.log ((k : ℝ) + 1) + N * Real.log p

lemma extC2_pos {c : ℝ} (hc : 0 < c) (E : ℕ) : 0 < extC2 E c := by
  unfold extC2
  positivity

lemma extC2_le_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (E : ℕ) : extC2 E c ≤ 1 := by
  unfold extC2
  refine pow_le_one₀ (by positivity) ?_
  nlinarith

lemma log_inv_extC2 {c : ℝ} (hc : 0 < c) (E : ℕ) :
    Real.log (extC2 E c)⁻¹ = E * (Real.log 4 + 2 * Real.log c⁻¹) := by
  unfold extC2
  rw [Real.log_inv, Real.log_pow, Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv]
  push_cast
  ring

lemma extU_pos {p : ℕ} (hp : 0 < p) (M N : ℕ) : 0 < extU p M N := by
  unfold extU
  have : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

lemma extU_le_one {p : ℕ} (hp : 0 < p) (M N : ℕ) : extU p M N ≤ 1 := by
  unfold extU
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp))

lemma log_extU {p : ℕ} (M N : ℕ) : Real.log (extU p M N) = -((M * ((N : ℝ) + 1)) * Real.log p) := by
  unfold extU
  rw [Real.log_inv, Real.log_pow]
  push_cast
  ring

lemma extEta_pos {p : ℕ} (hp : 0 < p) (k M N E : ℕ) {c : ℝ} (hc : 0 < c) : 0 < extEta p k M N E c := by
  unfold extEta
  have h1 := extC2_pos hc E
  have h2 := extU_pos hp M N
  have h3 : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

lemma extEta_mul {p : ℕ} (hp : 0 < p) (k M N E : ℕ) (c : ℝ) :
    ((k : ℝ) + 1) * (p : ℝ) ^ N * (extEta p k M N E c / extU p M N ^ 3) = c ^ 3 * extC2 E c ^ 2 / 32 := by
  unfold extEta
  have h2 : extU p M N ≠ 0 := (extU_pos hp M N).ne'
  have h3 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma extEta_le_half {p : ℕ} (hp : 0 < p) (k M N E : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    extEta p k M N E c ≤ 1 / 2 := by
  have hm := extEta_mul hp k M N E c
  have h1 := extC2_pos hc E
  have h1' := extC2_le_one hc hc1 E
  have h2 := extU_pos hp M N
  have h2' := extU_le_one hp M N
  have hη := extEta_pos hp k M N E hc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hD : (1 : ℝ) ≤ ((k : ℝ) + 1) * (p : ℝ) ^ N := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ N := one_le_pow₀ hp1
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hu3 : extU p M N ^ 3 ≤ 1 := pow_le_one₀ h2.le h2'
  have hq : extEta p k M N E c ≤ extEta p k M N E c / extU p M N ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hη.le hu3
  have hq0 : 0 ≤ extEta p k M N E c / extU p M N ^ 3 := by positivity
  have hle : extEta p k M N E c / extU p M N ^ 3 ≤ c ^ 3 * extC2 E c ^ 2 / 32 := by
    rw [← hm]
    exact le_mul_of_one_le_left hq0 hD
  have hc3 : c ^ 3 ≤ 1 := pow_le_one₀ hc.le hc1
  have hc22 : extC2 E c ^ 2 ≤ 1 := pow_le_one₀ h1.le h1'
  have : c ^ 3 * extC2 E c ^ 2 ≤ 1 := by
    have h0 : 0 ≤ c ^ 3 := by positivity
    have h0' : 0 ≤ extC2 E c ^ 2 := by positivity
    nlinarith
  linarith

lemma log_extEta {p : ℕ} (hp : 0 < p) (k M N E : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.log (2 / extEta p k M N E c) = extLogEta p k M N E c := by
  have hc2 := extC2_pos hc E
  have hu := extU_pos hp M N
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have e : 2 / extEta p k M N E c = 2 * (32 * (c⁻¹ ^ 3 * ((extC2 E c)⁻¹ ^ 2 *
      ((extU p M N)⁻¹ ^ 3 * (((k : ℝ) + 1) * (p : ℝ) ^ N))))) := by
    unfold extEta
    field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, log_inv_extC2 hc, Real.log_inv (extU p M N),
    log_extU]
  unfold extLogEta
  push_cast
  ring

/-- `log (2/η)` is linear in `r + s + log c⁻¹` (`N = 20r + 2s`). -/
lemma pbd_extLogEta (p k M E : ℕ) (hp : 0 < p) :
    PBd fun r s c => extLogEta p k M (20 * r + 2 * s) E c := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hlk : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  refine PBd.mono (f := fun r s c => (Real.log 2 + Real.log 32 + 2 * E * Real.log 4 + 3 * M * Real.log p +
      Real.log ((k : ℝ) + 1)) + (60 * M * Real.log p + 20 * Real.log p) * r +
      (6 * M * Real.log p + 2 * Real.log p) * s + (3 + 4 * E) * Real.log c⁻¹) ?_ ?_
  · exact (((PBd.const _ (by positivity)).add (PBd.rr.const_mul _ (by positivity))).add
      (PBd.ss.const_mul _ (by positivity))).add (PBd.logc.const_mul _ (by positivity))
  · intro r s c hr hc hc1
    obtain ⟨hL, -⟩ := pbd_base (s := s) hr hc hc1
    constructor
    · unfold extLogEta
      positivity
    · refine le_of_eq ?_
      unfold extLogEta
      push_cast
      ring

end Num

section Zbeta

/-- **`linsystextns-induction` (`choose-eta-and-variety-Z`)**, the variety `Z` ([Mil26] L1102): a multilinear variety
`Z_β`, independent of `G_0`, of codimension at most `r C (log (2/η))^A`, inside `{β_a = 0}` for every `a`, where
`β_i = λ_i · α'` are the combinations of bias at least `η`. -/
theorem ext_Zbeta (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ Ccf Acf : ℝ, 0 < Ccf ∧ 0 < Acf ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ)
        (α : LinSys p A G r) (I : Finset ι) (m : ℕ) (lam : Fin m → Fin r → ZMod p), m ≤ r →
        ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → (∀ i, η ≤ ‖biasA (α.combA I (lam i))‖) →
        ∃ (tβ : ℕ) (Zβ : MixedLinearMap p G tβ), Zβ.IsHomogeneous ∧
          (tβ : ℝ) ≤ r * (Ccf * Real.log (2 / η) ^ Acf) ∧ ∀ a, Zβ.zeroSet ⊆ α.combSet I lam a := by
  obtain ⟨Ccf, Acf, hCcf, hAcf, hcf⟩ := cf_uniform ι
  refine ⟨Ccf, Acf, hCcf, hAcf, ?_⟩
  intro p _ G _ _ _ A _ _ _ r α I m lam hmr η hη0 hη2 hbiased
  classical
  have hLog : 0 ≤ Real.log (2 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hbd : 0 ≤ Ccf * Real.log (2 / η) ^ Acf := mul_nonneg hCcf.le (Real.rpow_nonneg hLog _)
  have hcfi : ∀ i : Fin m, ∃ (ri : ℕ) (ζ : MixedLinearMap p G ri),
      (ri : ℝ) ≤ Ccf * Real.log (2 / η) ^ Acf ∧ ζ.IsHomogeneous ∧ (∀ t, ζ.supp t ⊆ I) ∧
        ∀ x ∈ ζ.zeroSet, ∀ a, α.combA I (lam i) a x = 0 := fun i =>
    hcf p G A I (α.combA I (lam i)) (fun a => α.combA_isFormOn I (lam i) a)
      (fun x a b => α.combA_additive I (lam i) x a b) η hη0 hη2 (hbiased i)
  choose ri ζ hri hζh hζs hζz using hcfi
  let κσ := Σ i : Fin m, Fin (ri i)
  let γσ : MixedLinearMap p G (Fintype.card κσ) := Extension.mlmOfFam (κ := κσ)
    (fun k => (ζ k.1).supp k.2) (fun k => (ζ k.1).comp k.2) (fun k => (ζ k.1).isFormOn k.2)
  refine ⟨Fintype.card κσ, γσ, fun j => hζh _ _, ?_, ?_⟩
  · have h1 : Fintype.card κσ = ∑ i : Fin m, ri i := by simp [κσ, Fintype.card_sigma]
    rw [h1]
    push_cast
    calc ∑ i : Fin m, (ri i : ℝ) ≤ ∑ _i : Fin m, Ccf * Real.log (2 / η) ^ Acf :=
          Finset.sum_le_sum fun i _ => hri i
      _ = m * (Ccf * Real.log (2 / η) ^ Acf) := by simp
      _ ≤ r * (Ccf * Real.log (2 / η) ^ Acf) := by
          refine mul_le_mul_of_nonneg_right ?_ hbd
          exact_mod_cast hmr
  · intro a x hx i
    refine hζz i x (fun t => ?_) a
    exact (Extension.mem_zeroSet_mlmOfFam (supp := fun k : κσ => (ζ k.1).supp k.2)
      (comp := fun k : κσ => (ζ k.1).comp k.2) (h := fun k => (ζ k.1).isFormOn k.2)).1 hx ⟨i, t⟩

end Zbeta

end RestrictedAPInverse.Mil26E
