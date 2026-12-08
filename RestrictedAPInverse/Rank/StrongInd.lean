module

public import RestrictedAPInverse.Rank.StrongBounds

/-!
# `Weak ⇒ Strong` ([LukaRank] L386-L496)

The induction on the up-set `𝓕 ⊆ 𝒫([k-1])` (`E = [k-1] = univ.erase (Fin.last k)`): the sets are added one at a time, a set of
minimal cardinality first (so that the remaining family is an up-set again); the case `S = ∅` costs nothing.

**Constants.** The printed closed forms `C_𝓕`, `D_𝓕` do not follow from the printed recurrences
(and the recurrences themselves are corrected, see `stage_step`). Here the constants are defined by the recurrences that
the proof gives: with `c₁ = C_w (7(k+1))^{D_w}`, `K_{N+1} = (3 + c₁) K_N^{D_w+2}`, `E_{N+1} = E_N (D_w + 2)`, starting from
`K_0 = max(C_w, 1)`, `E_0 = max(D_w, 1)`: for every up-set `𝓕` with `|𝓕| = N` the data have `n, m ≤ K_N L^{E_N}`,
`L = log_p(p/c)`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section UpsetInd

/-- **The induction on up-sets** and its closure ([LukaRank] L394-L401, L403-L488): for every
up-set `𝓕` of subsets of `[k-1]` with `|𝓕| = N` the data `ρ^𝓕, y^𝓕, β^𝓕` exist, with `n_𝓕, m_𝓕 ≤ K L^E` where `K, E` depend only
on `k, C_w, D_w, N`. The premise is `Weak(j)` for `j ≤ k` with common constants. -/
theorem upset_induction {k : ℕ} {Cw Dw : ℝ} (hC : 0 < Cw) (hD : 0 < Dw) (hW : ∀ j ≤ k, WeakWith j Cw Dw) :
    ∀ N : ℕ, ∃ K E : ℝ, 1 ≤ K ∧ 1 ≤ E ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ α → ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
        ∀ 𝓕 : Finset (Finset (Fin (k + 1))), 𝓕.card = N → 𝓕 ⊆ (Finset.univ.erase (Fin.last k)).powerset →
          (∀ T ∈ 𝓕, ∀ T', T ⊆ T' → T' ⊆ Finset.univ.erase (Fin.last k) → T' ∈ 𝓕) →
          ∃ n m : ℕ, (n : ℝ) ≤ K * Real.logb p (p / c) ^ E ∧ (m : ℝ) ≤ K * Real.logb p (p / c) ^ E ∧
            Stage α (Finset.univ.erase (Fin.last k)) 𝓕 n m := by
  intro N
  induction N with
  | zero =>
    refine ⟨max Cw 1, max Dw 1, le_max_right _ _, le_max_right _ _, ?_⟩
    intro p _ G _ _ _ α hα c hc hcb 𝓕 hcard hsub hup
    have h0 : 𝓕 = ∅ := Finset.card_eq_zero.1 hcard
    subst h0
    have hL : 1 ≤ Real.logb p (p / c) := logb_div_nonneg hc (hcb.trans (bias_re_le_one α))
    obtain ⟨m, hm, hst⟩ := stage_base (hW k le_rfl) hα hc hcb
    refine ⟨0, m, ?_, ?_, hst⟩
    · simp only [Nat.cast_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (Real.rpow_nonneg (le_trans zero_le_one hL) _)
    · exact hm.trans (mul_rpow_mono hC.le (le_max_left _ _) (le_max_left _ _) hL)
  | succ N ih =>
    obtain ⟨K, E, hK, hE, IH⟩ := ih
    set c1 : ℝ := Cw * (7 * ((k : ℝ) + 1)) ^ Dw with hc1
    have hc1nn : 0 ≤ c1 := mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
    have hK2 : 1 ≤ K ^ (Dw + 2) := Real.one_le_rpow hK (by linarith)
    refine ⟨(3 + c1) * K ^ (Dw + 2), E * (Dw + 2), ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    intro p _ G _ _ _ α hα c hc hcb 𝓕 hcard hsub hup
    have hL : 1 ≤ Real.logb p (p / c) := logb_div_nonneg hc (hcb.trans (bias_re_le_one α))
    have hL0 : 0 ≤ Real.logb p (p / c) := le_trans zero_le_one hL
    have hne : 𝓕.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image 𝓕 Finset.card hne
    set 𝓕' := 𝓕.erase S with h𝓕'
    have hcard' : 𝓕'.card = N := by rw [h𝓕', Finset.card_erase_of_mem hS]; omega
    have hsub' : 𝓕' ⊆ (Finset.univ.erase (Fin.last k)).powerset := (Finset.erase_subset _ _).trans hsub
    have hup'' : ∀ T ∈ 𝓕', ∀ T', T ⊆ T' → T' ⊆ Finset.univ.erase (Fin.last k) → T' ∈ 𝓕' := by
      intro T hT T' hTT' hT'E
      have hT𝓕 : T ∈ 𝓕 := Finset.mem_of_mem_erase hT
      refine Finset.mem_erase.2 ⟨?_, hup T hT𝓕 T' hTT' hT'E⟩
      rintro rfl
      have hTS : T ≠ T' := Finset.ne_of_mem_erase hT
      have hlt : T.card < T'.card := Finset.card_lt_card (lt_of_le_of_ne hTT' hTS)
      exact absurd (hmin T hT𝓕) (not_le.2 hlt)
    obtain ⟨n, m, hn, hm, hst⟩ := IH p G α hα c hc hcb 𝓕' hcard' hsub' hup''
    have hins : insert S 𝓕' = 𝓕 := Finset.insert_erase hS
    have hSF : S ∉ 𝓕' := Finset.notMem_erase S 𝓕
    -- monotonicity of the bound
    have hmono : ∀ X : ℝ, X ≤ K * Real.logb p (p / c) ^ E →
        X ≤ (3 + c1) * K ^ (Dw + 2) * Real.logb p (p / c) ^ (E * (Dw + 2)) := by
      intro X hX
      refine hX.trans (mul_rpow_mono (by linarith) ?_ ?_ hL)
      · have h1 : K ≤ K ^ (Dw + 2) := by
          have := Real.rpow_le_rpow_of_exponent_le hK (show (1 : ℝ) ≤ Dw + 2 by linarith)
          rwa [Real.rpow_one] at this
        nlinarith
      · nlinarith
    by_cases hS0 : S = ∅
    · subst hS0
      rw [← hins]
      exact ⟨n, m, hmono _ hn, hmono _ hm, stage_insert_empty hst⟩
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.1 hS0
      have hSE : S ⊆ Finset.univ.erase (Fin.last k) := Finset.mem_powerset.1 (hsub hS)
      have hScard : S.card ≤ k := by
        have := Finset.card_le_card hSE
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
        omega
      have hup1 : ∀ T ∈ 𝓕', ∀ T', T ⊆ T' → T' ⊆ Finset.univ.erase (Fin.last k) → T' ∈ 𝓕' := hup''
      have hup2 : ∀ T ∈ insert S 𝓕', ∀ T', T ⊆ T' → T' ⊆ Finset.univ.erase (Fin.last k) →
          T' ∈ insert S 𝓕' := by rw [hins]; exact hup
      have hstep := stage_step hα S hSne hSE (hW (S.card - 1) (by omega)) hSF hup1 hup2 hst
      -- the bounds
      set M : ℝ := K * Real.logb p (p / c) ^ E with hMdef
      have hM1 : 1 ≤ M := by
        have : 1 ≤ Real.logb p (p / c) ^ E := Real.one_le_rpow hL (by linarith)
        nlinarith
      set r : ℕ := ⌈Cw * Real.logb p (p / eta p S.card m) ^ Dw⌉₊ with hr
      have hB0 : 0 ≤ Cw * Real.logb p (p / eta p S.card m) ^ Dw :=
        mul_nonneg hC.le (Real.rpow_nonneg logb_eta_nonneg _)
      have hr1 : (r : ℝ) < Cw * Real.logb p (p / eta p S.card m) ^ Dw + 1 := Nat.ceil_lt_add_one hB0
      have hlog : Real.logb p (p / eta p S.card m) ≤ 7 * ((k : ℝ) + 1) * M := by
        refine (logb_eta_le hScard m).trans ?_
        have hmM : (m : ℝ) ≤ M := hm
        nlinarith [Nat.cast_nonneg (α := ℝ) m, (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      have hB : Cw * Real.logb p (p / eta p S.card m) ^ Dw ≤ c1 * M ^ Dw := by
        rw [hc1, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        calc Real.logb p (p / eta p S.card m) ^ Dw ≤ (7 * ((k : ℝ) + 1) * M) ^ Dw :=
              Real.rpow_le_rpow logb_eta_nonneg hlog hD.le
          _ = (7 * ((k : ℝ) + 1)) ^ Dw * M ^ Dw := Real.mul_rpow (by positivity) (by linarith)
      have hrM : (r : ℝ) ≤ c1 * M ^ Dw + 1 := by linarith
      obtain ⟨hb1, hb2⟩ := bound_arith hM1 hc1nn hD.le (n := n) (m := m) (r := r) hn hm hrM
      have hMpow : (3 + c1) * M ^ (Dw + 2) =
          (3 + c1) * K ^ (Dw + 2) * Real.logb p (p / c) ^ (E * (Dw + 2)) := by
        rw [hMdef, Real.mul_rpow (by linarith) (Real.rpow_nonneg hL0 _), ← Real.rpow_mul hL0]
        ring
      rw [← hins]
      exact ⟨n + m + m * n, m + m * m + m * r, hMpow ▸ hb1, hMpow ▸ hb2, hstep⟩

/-- **`Weak ⇒ Strong`** ([LukaRank] L386-L494): `Weak(j)` for all `j ≤ k` (the lower levels are used on the
sub-products `G_S`, L477-L478, see `weakInv_common`) implies `Strong(k)`. Applying the proposition to `𝓕 = 𝒫([k-1])` leaves no
`β`, so `α(x) = ∑ ρ_i(x_{J_i}) α(y_i, x_rest)`, and `β_i = ρ_i`, `γ_i = α(y_i, ·)`. -/
theorem strongInv_of_weak (k : ℕ) (h : ∀ j ≤ k, WeakInv j) : StrongInv k := by
  obtain ⟨Cw, Dw, hC, hD, hW⟩ := weakInv_common k h
  obtain ⟨K, E, hK, hE, IH⟩ := upset_induction hC hD hW (2 ^ k)
  refine ⟨K, E, by linarith, by linarith, ?_⟩
  intro p _ G _ _ _ α hα c hc hcb
  have hcardE : (Finset.univ.erase (Fin.last k)).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
  obtain ⟨n, m, hn, hm, ν, κ, hν, hκ, hcν, hcκ, J, ρ, y, I, β, hJ, hI, hH⟩ :=
    IH p G α hα c hc hcb (Finset.univ.erase (Fin.last k)).powerset (by rw [Finset.card_powerset, hcardE])
      (Finset.Subset.refl _) (fun T _ T' _ hT' => Finset.mem_powerset.2 hT')
  have hκe : IsEmpty κ := ⟨fun u => (hI u).2.2.1 (Finset.mem_powerset.2 (hI u).2.1)⟩
  let e : ν ≃ Fin (Fintype.card ν) := Fintype.equivFin ν
  refine ⟨Fintype.card ν, (Nat.cast_le.2 hcν).trans hn, fun j => J (e.symm j), fun j x => ρ (e.symm j) x,
    fun j x => α ((J (e.symm j)).piecewise (y (e.symm j)) x), fun j => ⟨(hJ _).1, (hJ _).2.1, (hJ _).2.2, ?_⟩, ?_⟩
  · have := isFormOn_piecewise_right hα (J (e.symm j)) (y (e.symm j))
    rwa [← Finset.compl_eq_univ_sdiff] at this
  · intro x
    have h0 := hH x (fun u => isEmptyElim u)
    have : ∑ j : Fin (Fintype.card ν), ρ (e.symm j) x * α ((J (e.symm j)).piecewise (y (e.symm j)) x) =
        ∑ i, ρ i x * α ((J i).piecewise (y i) x) :=
      Equiv.sum_comp e.symm (fun i => ρ i x * α ((J i).piecewise (y i) x))
    rw [this]
    exact sub_eq_zero.1 h0

end UpsetInd

end RestrictedAPInverse.Rank
