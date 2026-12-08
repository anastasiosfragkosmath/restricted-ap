module

public import RestrictedAPInverse.Frozen.LukaRank.StrongInvThm
public import RestrictedAPInverse.Rank.TypeTransport
public import RestrictedAPInverse.Multilinear.Rank

/-!
# [GM] Theorem `strongInvARankThm`: the strong inverse theorem for forms of low analytic rank

[GM] L810-L813 (`arXiv:2002.11667v4/quantitative-Uk.tex`), the restatement of Theorem 6 of
[LukaRank] (`Strong(k)`), obtained from the proved frozen theorem `RestrictedAPInverse.LukaRank.strongInvThm`.

* `GM.strongInvARankThm` — the statement for `F = F_p` (the only field used by [Mil26]; the chosen
  character is `e_p`), with `k + 1` variables (the source's `k ≥ 1` is `k + 1` here, `k ≥ 0`, so that the last variable
  `Fin.last k` is the one that no `I_j` contains, `[k-1]` of the source). The constants `C, D` depend on `k` only.
* `GM.strongInvARankThm_prank` — the corollary used in `GM.symmArgumentCor` ([GM] L4243): on an arbitrary index type of
  `k + 1` elements, a form with `bias ≥ c > 0` has partition rank at most `C (log (2/c))^A`, with `C, A > 0` depending on
  `k` only, the `O(1)`'s read as `C (log (2/c))^A`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedAPInverse.Rank

namespace RestrictedAPInverse
namespace GM

/-- **`GM.strongInvARankThm`** ([GM] L810-L813; `Strong(k+1)` of [LukaRank]): there are `C, D > 0` depending only on `k`
such that every multilinear form `α` on `G_0 × ⋯ × G_k` (`𝔽_p`-vector spaces) with `E χ(α) ≥ c > 0` is a sum
`∑_{j<r} β_j γ_j` with `r ≤ C log_p^D(p / c)`, `β_j` a form on a nonempty `I_j ⊆ [k] ∖ {k}` and `γ_j` a form on the
complement. Deviation: the field is `𝔽_p` (the source says an arbitrary finite field `F`), the character is `e_p`. -/
theorem strongInvARankThm (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
          ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
            ∃ (I : Fin r → Finset (Fin (k + 1))) (β γ : Fin r → (∀ i, G i) → ZMod p),
              (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last k) ∧ IsFormOn p (I j) (β j) ∧
                IsFormOn p (I j)ᶜ (γ j)) ∧
              ∀ x, α x = ∑ j, β j x * γ j x :=
  LukaRank.strongInvThm k

/-- **`GM.strongInvARankThm`, partition-rank form with the exact bound `C log_p^D(p/c)`**: as `strongInvARankThm`, for a form on
an arbitrary index type `ι` of `k + 1` elements, with the conclusion `PartitionRankLE p α r`. The constants depend on `k` only. -/
theorem strongInvARankThm_prank_logb (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (_ : Fintype.card ι = k + 1)
        (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α → ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧ PartitionRankLE p α r := by
  obtain ⟨C₀, D₀, hC₀, hD₀, hS⟩ := strongInvARankThm k
  refine ⟨C₀, D₀, hC₀, hD₀, ?_⟩
  intro p _ ι _ _ hι G _ _ _ α hα c hc hcb
  have hSW : StrongWith k C₀ D₀ := hS
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨s0⟩ := this
  obtain ⟨r, hr, I, β, γ, h1, h2⟩ := strongWith_on_type hSW hι s0 G α hα hc hcb
  exact ⟨r, hr, r, le_rfl, I, β, γ, fun t => ⟨(h1 t).1, ⟨s0, by simpa using (h1 t).2.1⟩, (h1 t).2.2⟩, h2⟩

/-- The change of notation `logb_p(p/c) ≤ log(2/c)/log 2` for `p ≥ 2`, `0 < c ≤ 1`. -/
lemma logb_div_le_log (p : ℕ) [Fact p.Prime] {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Real.logb p (p / c) ≤ Real.log (2 / c) / Real.log 2 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hlc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have e1 : Real.logb p (p / c) = 1 + (-Real.log c) / Real.log p := by
    have hne : Real.log p ≠ 0 := (hl2.trans_le hlp).ne'
    rw [Real.logb, Real.log_div hp0.ne' hc.ne']
    field_simp
    ring
  have e2 : Real.log (2 / c) / Real.log 2 = 1 + (-Real.log c) / Real.log 2 := by
    rw [Real.log_div (by norm_num) hc.ne']
    field_simp
    ring
  rw [e1, e2]
  have := div_le_div_of_nonneg_left (neg_nonneg.2 hlc) hl2 hlp
  linarith

/-- **`GM.strongInvARankThm`, partition-rank form** ([GM] L810-L820, with the remark of L815-L817 that a decomposition
`∑ β_j γ_j` with `I_j` nonempty and proper is a bound on the partition rank): for a form on an index type `ι` of `k + 1`
elements with `bias ≥ c > 0`, `PartitionRankLE p α r` for some `r ≤ C (log (2/c))^A`. The constants depend on `k` only
(the `O(1)` of the source is read as `C (log (2/c))^A`), and are chosen before `p`. -/
theorem strongInvARankThm_prank (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (_ : Fintype.card ι = k + 1)
        (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α → ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧ PartitionRankLE p α r := by
  obtain ⟨C₀, D₀, hC₀, hD₀, hS⟩ := strongInvARankThm k
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ / Real.log 2 ^ D₀, D₀, div_pos hC₀ (Real.rpow_pos_of_pos hl2 _), hD₀, ?_⟩
  intro p _ ι _ _ hι G _ _ _ α hα c hc hcb
  have hSW : StrongWith k C₀ D₀ := hS
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨s0⟩ := this
  obtain ⟨r, hr, I, β, γ, h1, h2⟩ := strongWith_on_type hSW hι s0 G α hα hc hcb
  refine ⟨r, ?_, r, le_rfl, I, β, γ, fun t => ⟨(h1 t).1, ⟨s0, by simpa using (h1 t).2.1⟩, (h1 t).2.2⟩, h2⟩
  have hc1 : c ≤ 1 := hcb.trans (bias_re_le_one α)
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hle := logb_div_le_log p hc hc1
  have hlog0 : 0 ≤ Real.logb p (p / c) :=
    Real.logb_nonneg (by linarith) (by rw [le_div_iff₀ hc]; linarith)
  have hL : 0 ≤ Real.log (2 / c) :=
    Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have h3 : Real.logb p (p / c) ^ D₀ ≤ (Real.log (2 / c) / Real.log 2) ^ D₀ :=
    Real.rpow_le_rpow hlog0 hle hD₀.le
  rw [Real.div_rpow hL hl2.le] at h3
  calc (r : ℝ) ≤ C₀ * Real.logb p (p / c) ^ D₀ := hr
    _ ≤ C₀ * (Real.log (2 / c) ^ D₀ / Real.log 2 ^ D₀) := mul_le_mul_of_nonneg_left h3 hC₀.le
    _ = C₀ / Real.log 2 ^ D₀ * Real.log (2 / c) ^ D₀ := by ring

end GM
end RestrictedAPInverse
