module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import RestrictedAPInverse.Mil26E.LinSysVanishStep

/-!
# [Mil26] §3: `lin-sys-vanishing`
Source passages (arXiv:2609.33733v2/multihom2.tex L992-L1021):

* `lin-sys-vanishing`, down-set induction (L1001-L1007): `vclaim_all`, the downward induction on down-sets `𝒬` of
  coordinate sets (`IsDown`), by `|missingSets 𝒬|`: base `vclaim_base` (every coordinate set in `𝒬`, `V^𝒬 = V`), step
  `vclaim_step` (the set `I` removed is of minimal cardinality among the missing ones, so no member of `𝒬` contains it);
  the printed order "downward in `d`, then in down-sets" is replaced by this order, which gives the same sets `I` the
  maximality property `I ⊄ J` for `J ∈ 𝒬` used in the proof;
* `lin-sys-vanishing` (L992-L994): `lin_sys_vanishing`: the final claim for `𝒬 = ∅` (`V^∅_a = G_{[k]}`) gives a tuple
  `τ`, and `φ = 0` on `W ∩ Z`; the codimension `Bseq` is polynomial in `r + s + log c⁻¹` (`Bseq_bound`).

The constants `C, D` of the theorem depend on `p` and `k = |ι|` only (as in the source, "`O(1)` depends on `p, k`").
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Mil26E

/-- The density sequence of the downward induction: `c_0 = c`, `c_{n+1} = c_n² / 2`. -/
def cpSeq (c : ℝ) : ℕ → ℝ
  | 0 => c
  | n + 1 => cpSeq c n ^ 2 / 2

lemma cpSeq_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < cpSeq c n := by
  induction n with
  | zero => exact hc
  | succ n ih => simp only [cpSeq]; positivity

lemma cpSeq_le_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) : cpSeq c n ≤ 1 := by
  induction n with
  | zero => exact hc1
  | succ n ih =>
    simp only [cpSeq]
    have := cpSeq_pos hc n
    nlinarith

/-- `log (1/c_n) ≤ 2^n (log (1/c) + 1) - 1`. -/
lemma log_inv_cpSeq_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) :
    Real.log (cpSeq c n)⁻¹ ≤ 2 ^ n * (Real.log c⁻¹ + 1) - 1 := by
  induction n with
  | zero =>
    simp only [cpSeq, pow_zero, one_mul]; linarith
  | succ n ih =>
    have hp := cpSeq_pos hc n
    have h1 : Real.log (cpSeq c (n + 1))⁻¹ = 2 * Real.log (cpSeq c n)⁻¹ + Real.log 2 := by
      simp only [cpSeq]
      rw [Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv]
      push_cast
      ring
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
    rw [h1, pow_succ]
    nlinarith

/-- The codimension bound of the downward induction after `n` steps (the recursion of `vclaim_step`). -/
def Bseq (Cv : ℕ) (Ccf Acf : ℝ) (p r s : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Bseq Cv Ccf Acf p r s c n + r * (Ccf * Real.log (2 / (cpSeq c n ^ 2 /
      (2 * (p : ℝ) ^ ((Cv + 1) * (4 * 2 ^ n * r + s + ⌈Bseq Cv Ccf Acf p r s c n⌉₊)))) ^ 4) ^ Acf)

lemma log_two_div_pow4 (cp P : ℝ) (hcp : 0 < cp) (hP : 0 < P) :
    Real.log (2 / (cp ^ 2 / (2 * P)) ^ 4) =
      Real.log 2 + 4 * (Real.log 2 + Real.log P + 2 * Real.log cp⁻¹) := by
  have h1 : (cp ^ 2 / (2 * P)) ^ 4 ≠ 0 := by positivity
  rw [Real.log_div (by norm_num) h1, Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by norm_num) hP.ne', Real.log_inv]
  push_cast
  ring

/-- The logarithm `log (2/η)` of the induction step, `η = u⁴`, `u = c_n²/(2 p^{(Cv+1)N})`, is nonnegative and at most
`M (T + X)` with `M` depending on `n, Cv, p` only (`T = r + s + log (1/c)`, `X ≥ 0` the codimension bound). -/
lemma log_eta_le (Cv : ℕ) (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (r s : ℕ) (c : ℝ), 0 < c → c ≤ 1 → 1 ≤ r → ∀ X : ℝ, 0 ≤ X →
      0 ≤ Real.log (2 / (cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * (4 * 2 ^ n * r + s + ⌈X⌉₊)))) ^ 4) ∧
      Real.log (2 / (cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * (4 * 2 ^ n * r + s + ⌈X⌉₊)))) ^ 4) ≤
        M * ((r : ℝ) + s + Real.log c⁻¹ + X) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  set q : ℝ := 2 ^ n with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  set lp : ℝ := Real.log p with hlp
  have hlp0 : 0 ≤ lp := Real.log_nonneg hp1.le
  have hCv0 : (0 : ℝ) ≤ (Cv : ℝ) + 1 := by positivity
  set M : ℝ := 5 + 16 * q + 4 * ((Cv : ℝ) + 1) * (4 * q + 2) * lp with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 4 * ((Cv : ℝ) + 1) * (4 * q + 2) * lp := by positivity
    linarith
  refine ⟨M, hM1, ?_⟩
  intro r s c hc hc1 hr X hX0
  set T : ℝ := (r : ℝ) + s + Real.log c⁻¹ with hT
  have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hT1 : 1 ≤ T := by linarith
  have hrT : (r : ℝ) ≤ T := by linarith
  have hsT : (s : ℝ) ≤ T := by linarith
  have hLT : Real.log c⁻¹ ≤ T := by linarith
  set Nn : ℕ := 4 * 2 ^ n * r + s + ⌈X⌉₊ with hNn
  set cpn : ℝ := cpSeq c n with hcpn
  have hcp0 : 0 < cpn := cpSeq_pos hc n
  have hcp1 : cpn ≤ 1 := cpSeq_le_one hc hc1 n
  have hPpos : (0 : ℝ) < (p : ℝ) ^ ((Cv + 1) * Nn) := by positivity
  have hP1 : (1 : ℝ) ≤ (p : ℝ) ^ ((Cv + 1) * Nn) := one_le_pow₀ hp1.le
  constructor
  · apply Real.log_nonneg
    have hu : cpn ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hu0 : 0 < cpn ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn)) := by positivity
    have : (cpn ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn))) ^ 4 ≤ 1 := pow_le_one₀ hu0.le hu
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have hlog : Real.log (2 / (cpn ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn))) ^ 4) =
        Real.log 2 + 4 * (Real.log 2 + (((Cv + 1) * Nn : ℕ) : ℝ) * lp + 2 * Real.log cpn⁻¹) := by
      rw [log_two_div_pow4 cpn _ hcp0 hPpos, Real.log_pow]
    rw [hlog]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlc : Real.log cpn⁻¹ ≤ q * (Real.log c⁻¹ + 1) - 1 := log_inv_cpSeq_le hc hc1 n
    have hNle : (Nn : ℝ) ≤ (4 * q + 2) * (T + X) := by
      have hceil : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0
      have : (Nn : ℝ) = 4 * q * r + s + ⌈X⌉₊ := by simp [hNn, hq]
      rw [this]
      have h1 : 4 * q * (r : ℝ) ≤ 4 * q * T := by nlinarith
      nlinarith
    have hcast : (((Cv + 1) * Nn : ℕ) : ℝ) = ((Cv : ℝ) + 1) * Nn := by push_cast; ring
    rw [hcast]
    have h2 : ((Cv : ℝ) + 1) * Nn * lp ≤ ((Cv : ℝ) + 1) * (4 * q + 2) * lp * (T + X) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNle hCv0) hlp0
      calc ((Cv : ℝ) + 1) * Nn * lp ≤ ((Cv : ℝ) + 1) * ((4 * q + 2) * (T + X)) * lp := h
        _ = _ := by ring
    have hTX : 1 ≤ T + X := by linarith
    have h3 : q * (Real.log c⁻¹ + 1) ≤ 2 * q * (T + X) := by nlinarith
    have hMexp : M * (T + X) = 5 * (T + X) + 16 * q * (T + X) +
        4 * ((Cv : ℝ) + 1) * (4 * q + 2) * lp * (T + X) := by
      simp only [hM]; ring
    have h5 : 5 ≤ 5 * (T + X) := by linarith
    have hfin : M * (T + X) = M * ((r : ℝ) + s + Real.log c⁻¹ + X) := by rw [hT]
    rw [← hfin, hMexp]
    nlinarith [h2, h3, h5, hlc, hl2]

/-- The codimension bound is polynomial in `r + s + log (1/c)` for each fixed number of steps `n`
(constants depending on `n, Cv, Ccf, Acf, p` only). -/
lemma Bseq_bound (Cv : ℕ) (Ccf Acf : ℝ) (hC : 0 < Ccf) (hA : 0 < Acf) (p : ℕ) (hp : 2 ≤ p) :
    ∀ n : ℕ, ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ (r s : ℕ) (c : ℝ), 0 < c → c ≤ 1 → 1 ≤ r →
      0 ≤ Bseq Cv Ccf Acf p r s c n ∧
      Bseq Cv Ccf Acf p r s c n ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
    intro r s c hc hc1 hr
    have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
    have : 0 ≤ (r : ℝ) + s + Real.log c⁻¹ := by positivity
    simp only [Bseq]
    refine ⟨le_rfl, ?_⟩
    rw [Real.rpow_one]; linarith
  | succ n ih =>
    obtain ⟨C, D, hC1, hD1, hih⟩ := ih
    obtain ⟨M, hM1, hM⟩ := log_eta_le Cv p hp n
    set K : ℝ := Ccf * M ^ Acf * (1 + C) ^ Acf with hK
    have hK0 : 0 ≤ K := by positivity
    refine ⟨C + K, D + 1 + D * Acf, by linarith, by nlinarith, ?_⟩
    intro r s c hc hc1 hr
    obtain ⟨hX0, hXle⟩ := hih r s c hc hc1 hr
    obtain ⟨hLg0, hLg⟩ := hM r s c hc hc1 hr _ hX0
    set T : ℝ := (r : ℝ) + s + Real.log c⁻¹ with hT
    set X : ℝ := Bseq Cv Ccf Acf p r s c n with hX
    have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hT1 : 1 ≤ T := by linarith
    have hT0 : 0 ≤ T := by linarith
    have hrT : (r : ℝ) ≤ T := by linarith
    simp only [Bseq]
    set Lg := Real.log (2 / (cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * (4 * 2 ^ n * r + s + ⌈X⌉₊)))) ^ 4)
      with hLgdef
    have hTD : T ≤ T ^ D := by
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ T ^ D := Real.rpow_le_rpow_of_exponent_le hT1 hD1
    have hTX : T + X ≤ (1 + C) * T ^ D := by nlinarith
    have hTXnn : 0 ≤ T + X := by linarith
    have h1 : Lg ^ Acf ≤ M ^ Acf * ((1 + C) ^ Acf * T ^ (D * Acf)) := by
      calc Lg ^ Acf ≤ (M * (T + X)) ^ Acf := Real.rpow_le_rpow hLg0 hLg hA.le
        _ = M ^ Acf * (T + X) ^ Acf := Real.mul_rpow (by linarith) hTXnn
        _ ≤ M ^ Acf * (((1 + C) * T ^ D) ^ Acf) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hTXnn hTX hA.le) (by positivity)
        _ = M ^ Acf * ((1 + C) ^ Acf * T ^ (D * Acf)) := by
            rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hT0]
    have h2 : (r : ℝ) * (Ccf * Lg ^ Acf) ≤ K * T ^ (1 + D * Acf) := by
      have : (r : ℝ) * (Ccf * Lg ^ Acf) ≤ T * (Ccf * (M ^ Acf * ((1 + C) ^ Acf * T ^ (D * Acf)))) := by
        refine mul_le_mul hrT (mul_le_mul_of_nonneg_left h1 hC.le) (by positivity) hT0
      calc _ ≤ _ := this
        _ = K * T ^ (1 + D * Acf) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one, hK]; ring
    have h3 : T ^ D ≤ T ^ (D + 1 + D * Acf) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith)
    have h4 : T ^ (1 + D * Acf) ≤ T ^ (D + 1 + D * Acf) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hnn : 0 ≤ (r : ℝ) * (Ccf * Lg ^ Acf) := by
      have : 0 ≤ Lg ^ Acf := Real.rpow_nonneg hLg0 _
      positivity
    refine ⟨by linarith, ?_⟩
    calc X + (r : ℝ) * (Ccf * Lg ^ Acf) ≤ C * T ^ D + K * T ^ (1 + D * Acf) := add_le_add hXle h2
      _ ≤ C * T ^ (D + 1 + D * Acf) + K * T ^ (D + 1 + D * Acf) := by
          gcongr
      _ = (C + K) * T ^ (D + 1 + D * Acf) := by ring

lemma Bseq_nonneg (Cv : ℕ) (Ccf Acf : ℝ) (hC : 0 < Ccf) (p : ℕ) (hp : 2 ≤ p) (r s : ℕ) (c : ℝ) (hc : 0 < c)
    (hc1 : c ≤ 1) (n : ℕ) : 0 ≤ Bseq Cv Ccf Acf p r s c n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  induction n with
  | zero => simp [Bseq]
  | succ n ih =>
    simp only [Bseq]
    set Nn : ℕ := 4 * 2 ^ n * r + s + ⌈Bseq Cv Ccf Acf p r s c n⌉₊
    have hcp0 : 0 < cpSeq c n := cpSeq_pos hc n
    have hcp1 : cpSeq c n ≤ 1 := cpSeq_le_one hc hc1 n
    have hP1 : (1 : ℝ) ≤ (p : ℝ) ^ ((Cv + 1) * Nn) := one_le_pow₀ hp1.le
    have hLg : 0 ≤ Real.log (2 / (cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn))) ^ 4) := by
      apply Real.log_nonneg
      have hu : cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have hu0 : 0 < cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn)) := by positivity
      have : (cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn))) ^ 4 ≤ 1 := pow_le_one₀ hu0.le hu
      rw [le_div_iff₀ (by positivity)]
      linarith
    have : 0 ≤ Real.log (2 / (cpSeq c n ^ 2 / (2 * (p : ℝ) ^ ((Cv + 1) * Nn))) ^ 4) ^ Acf :=
      Real.rpow_nonneg hLg _
    positivity

section Main

open Classical

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {A : Type}
  [AddCommGroup A] [Module (ZMod p) A] [Fintype A]

/-- A down-set of nonempty coordinate sets. -/
def IsDown (𝒬 : Finset (Finset ι)) : Prop := ∀ J ∈ 𝒬, ∀ I : Finset ι, I.Nonempty → I ⊆ J → I ∈ 𝒬

/-- The nonempty coordinate sets not in `𝒬`. -/
def missingSets (𝒬 : Finset (Finset ι)) : Finset (Finset ι) :=
  Finset.univ.filter fun I => I.Nonempty ∧ I ∉ 𝒬

/-- The base of the downward induction: all coordinate sets are in `𝒬`, `V^𝒬_a = V_a`, one tuple of length `1`. -/
lemma vclaim_base {r : ℕ} (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (hQ : missingSets 𝒬 = ∅) (s : ℕ)
    (c : ℝ) : VClaim α 𝒬 s c c 0 0 := by
  have hall : ∀ j, α.supp j ∈ 𝒬 := by
    intro j
    by_contra hj
    have : α.supp j ∈ missingSets 𝒬 := by
      simp [missingSets, α.supp_nonempty j, hj]
    rw [hQ] at this
    simp at this
  refine ⟨Unit, inferInstance, inferInstance, 0, MixedLinearMap.empty, by simp, fun j => Fin.elim0 j,
    by simp, ?_⟩
  intro W hW H _ _ φ hφ hhyp
  set fA : Finset A := Finset.univ.filter fun a : A => ∀ x ∈ W.zeroSet, x ∈ α.zeroSet a → φ x = 0 with hfA
  refine ⟨fA.map (Equiv.funUnique Unit A).symm.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map]
    have : (Fintype.card (Unit → A) : ℝ) = Fintype.card A := by simp
    rw [this]
    exact hhyp
  · intro τ hτ x hxW _ hxQ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hτ
    have ha' := (Finset.mem_filter.1 ha).2
    refine ha' x hxW ?_
    intro jj
    exact hxQ () jj (hall jj)

/-- The downward induction on down-sets ([Mil26] L1001-L1007): the claim holds for every down-set `𝒬` after
`n = |missingSets 𝒬|` steps. -/
lemma vclaim_all (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ (Cv : ℕ) (Ccf Acf : ℝ), 0 < Ccf ∧ 0 < Acf ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ)
      (α : LinSys p A G r) (s : ℕ) (c : ℝ), 0 < c → c ≤ 1 →
      ∀ (n : ℕ) (𝒬 : Finset (Finset ι)), IsDown 𝒬 → (missingSets 𝒬).card = n →
        VClaim α 𝒬 s c (cpSeq c n) n (Bseq Cv Ccf Acf p r s c n) := by
  obtain ⟨Cv, Ccf, Acf, hC, hA, hstep⟩ := vclaim_step ι
  refine ⟨Cv, Ccf, Acf, hC, hA, ?_⟩
  intro p _ G _ _ _ A _ _ _ r α s c hc hc1 n
  induction n with
  | zero =>
    intro 𝒬 _ hn
    exact vclaim_base α 𝒬 (Finset.card_eq_zero.1 hn) s c
  | succ n ih =>
    intro 𝒬 hdown hn
    have hne : (missingSets 𝒬).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨I, hIm, hImin⟩ := Finset.exists_min_image (missingSets 𝒬) Finset.card hne
    have hI : I.Nonempty ∧ I ∉ 𝒬 := by simpa [missingSets] using hIm
    have hmax : ∀ J ∈ 𝒬, ¬ I ⊆ J := fun J hJ hsub => hI.2 (hdown J hJ I hI.1 hsub)
    have hdown' : IsDown (insert I 𝒬) := by
      intro J hJ I' hI' hsub
      rcases Finset.mem_insert.1 hJ with rfl | hJ
      · by_cases heq : I' = J
        · rw [heq]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          by_contra hnot
          have hmem : I' ∈ missingSets 𝒬 := by simp [missingSets, hI', hnot]
          have := hImin I' hmem
          have hlt : I'.card < J.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, heq⟩)
          omega
      · exact Finset.mem_insert_of_mem (hdown J hJ I' hI' hsub)
    have hcard' : (missingSets (insert I 𝒬)).card = n := by
      have : missingSets (insert I 𝒬) = (missingSets 𝒬).erase I := by
        ext K
        simp only [missingSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert]
        tauto
      rw [this, Finset.card_erase_of_mem hIm]; omega
    have hcl := ih (insert I 𝒬) hdown' hcard'
    have hcp0 := cpSeq_pos hc n
    have hcp1 := cpSeq_le_one hc hc1 n
    have hB0 : 0 ≤ Bseq Cv Ccf Acf p r s c n :=
      Bseq_nonneg Cv Ccf Acf hC p (Fact.out : p.Prime).two_le r s c hc hc1 n
    exact hstep p G A r α 𝒬 I hI.1 hI.2 hmax s c (cpSeq c n) n _ hcp0 hcp1 hB0 hcl

/-- **`lin-sys-vanishing`** ([Mil26] L992-L994, Theorem "Vanishing in linear systems of varieties -- weak locality"):
for a linear system `(V_a)_{a ∈ G_0}` of multilinear varieties of codimension `r`, `s ∈ ℕ` and `0 < c ≤ 1` there is a
multilinear variety `Z = {ζ = 0} ⊆ G_{[k]}` (homogeneous mixed-linear `ζ`) of codimension `t ≤ C (r + s + log c⁻¹)^D`
(`C, D` depending on `p` and `k = |ι|` only), independent of `W` and `φ`, such that whenever `φ : W → H` is multilinear on a
multilinear variety `W` of codimension `s` and `φ = 0` on `W ∩ V_a` for at least `c|G_0|` elements `a`, then `φ = 0` on `W ∩ Z`.

Deviations from the printed statement: `0 < c ≤ 1` is assumed (for `c > 1` there is no such `φ`-set and the claim is
vacuous; for `c ≤ 0` the hypothesis is void and the printed `log c⁻¹` is not defined); the system has the representation of
`LinSys` (nonempty `[k]`-supports, components additive in `a`: the reading under which each `V_a` is a multilinear variety). -/
theorem lin_sys_vanishing (ι : Type) [DecidableEq ι] [Fintype ι] (p : ℕ) [Fact p.Prime] :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
      (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r) (s : ℕ)
      (c : ℝ), 0 < c → c ≤ 1 →
      ∃ (t : ℕ) (Z : MixedLinearMap p G t), Z.IsHomogeneous ∧
        (t : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧
        ∀ (W : MixedLinearMap p G s), W.IsHomogeneous → ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H]
          (φ : (∀ i, G i) → H), IsMultilinearOn W.zeroSet φ →
          c * (Fintype.card A : ℝ) ≤
            ((Finset.univ.filter fun a : A => ∀ x ∈ W.zeroSet, x ∈ α.zeroSet a → φ x = 0).card : ℝ) →
          ∀ x ∈ W.zeroSet, x ∈ Z.zeroSet → φ x = 0 := by
  obtain ⟨Cv, Ccf, Acf, hC, hA, hall⟩ := vclaim_all ι
  obtain ⟨C, D, hC1, hD1, hbound⟩ :=
    Bseq_bound Cv Ccf Acf hC hA p (Fact.out : p.Prime).two_le (missingSets (∅ : Finset (Finset ι))).card
  refine ⟨C, D, by linarith, by linarith, ?_⟩
  intro G _ _ _ A _ _ _ r α s c hc hc1
  by_cases hr : r = 0
  · subst hr
    have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
    refine ⟨0, MixedLinearMap.empty, fun j => Fin.elim0 j, ?_, ?_⟩
    · have : 0 ≤ ((0 : ℕ) : ℝ) + s + Real.log c⁻¹ := by positivity
      simp only [Nat.cast_zero]
      positivity
    · intro W hW H _ _ φ hφ hhyp x hxW _
      have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
      have hpos : (0 : ℝ) < ((Finset.univ.filter fun a : A => ∀ x ∈ W.zeroSet, x ∈ α.zeroSet a → φ x = 0).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hhyp
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
      refine (Finset.mem_filter.1 ha).2 x hxW ?_
      intro j; exact Fin.elim0 j
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr
    have hcl := hall p G A r α s c hc hc1 _ ∅ (fun J hJ => by simp at hJ) rfl
    obtain ⟨J, _, _, s', γ, hJ, hγh, hs', hcl'⟩ := hcl
    obtain ⟨hB0, hB⟩ := hbound r s c hc hc1 hr1
    refine ⟨s', γ, hγh, hs'.trans hB, ?_⟩
    intro W hW H _ _ φ hφ hhyp x hxW hxγ
    obtain ⟨𝒯, h𝒯c, h𝒯⟩ := hcl' W hW H φ hφ hhyp
    have hcp := cpSeq_pos hc (missingSets (∅ : Finset (Finset ι))).card
    have hcard : (0 : ℝ) < Fintype.card (J → A) := by exact_mod_cast Fintype.card_pos
    have hpos : (0 : ℝ) < 𝒯.card := lt_of_lt_of_le (by positivity) h𝒯c
    obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
    exact h𝒯 τ hτ x hxW hxγ (fun j jj hjj => by simp at hjj)

end Main

end RestrictedAPInverse.Mil26E
