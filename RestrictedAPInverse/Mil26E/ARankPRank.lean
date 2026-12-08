module

public import RestrictedAPInverse.Frozen.LukaRank.StrongInvThm
public import RestrictedAPInverse.Rank.TypeTransport
public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] §2.2: partition vs. analytic rank

Source passages (arXiv:2609.33733v2/multihom2.tex L517-L523):

* `arankprank`, specialization: `arankprank_specialize`, the translation of the proved `[LukaRank]` Strong(k)
  (`RestrictedAPInverse.LukaRank.strongInvThm`, bound `C_k logb_p(p/c)^{D_k}`) into the bound `C (log (2/c))^A`, uniformly
  in `p`, for a form on an arbitrary index type with a chosen distinguished coordinate `s0` (the decomposition's first
  factors avoid `s0`);
* `arankprank`: `arankprank` (`PartitionRankLE` form);
* `arankprank`, coordinate-free variety (not proved in the source): `arankprank_coordinate_free`, a biased form vanishes on a
  multilinear variety of codimension at most `C (log (2/η))^A` which does not involve the coordinate `j₀`.

Constants. The source says `(log 2c^{-1})^{O(1)}` with `O(1)` depending on `p` and `k`: this
reads `C (log (2/c))^A`. The constants `C, A` found here depend on `k` only (not on `p`) and are chosen before `p`, the
spaces and the form. The index type has `k + 1` elements (the source's `k`-fold form, `k ≥ 1`, is `Fin (k+1)`-shaped for
`[LukaRank]` Strong(k) with `k + 1` variables).
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section ARank

variable {p : ℕ} [Fact p.Prime]

/-- The change of notation `logb_p(p/c) ≤ log(2/c)/log 2` for `p ≥ 2`, `0 < c ≤ 1`. -/
lemma logb_div_le (hp : 2 ≤ (p : ℝ)) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Real.logb p (p / c) ≤ Real.log (2 / c) / Real.log 2 := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp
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

/-- **`arankprank` (`specialize`)** ([Mil26] L519-L521, from `[LukaRank]` Strong(k) = `LukaRank.strongInvThm`): there
are `C, A > 0` depending on `k` only such that every multilinear form `α` on a product indexed by a type `κ` of `k + 1`
elements with `bias α ≥ c > 0` is a sum `∑_{t < r} β_t γ_t`, `r ≤ C (log (2/c))^A`, of products of a form `β_t` on a
nonempty `I_t ∌ s0` and a form `γ_t` on the complement, where `s0 ∈ κ` is any chosen distinguished coordinate. -/
theorem arankprank_specialize (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ] (_ : Fintype.card κ = k + 1) (s0 : κ)
        (G : κ → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α → ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧
          ∃ (I : Fin r → Finset κ) (β γ : Fin r → (∀ i, G i) → ZMod p),
            (∀ t, (I t).Nonempty ∧ s0 ∉ I t ∧ IsFormOn p (I t) (β t) ∧ IsFormOn p (I t)ᶜ (γ t)) ∧
            ∀ x, α x = ∑ t, β t x * γ t x := by
  obtain ⟨C₀, D₀, hC₀, hD₀, hS⟩ := LukaRank.strongInvThm k
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ / Real.log 2 ^ D₀, D₀, div_pos hC₀ (Real.rpow_pos_of_pos hl2 _), hD₀, ?_⟩
  intro p _ κ _ _ hκ s0 G _ _ _ α hα c hc hcb
  have hSW : StrongWith k C₀ D₀ := hS
  obtain ⟨r, hr, I, β, γ, h1, h2⟩ := strongWith_on_type hSW hκ s0 G α hα hc hcb
  refine ⟨r, ?_, I, β, γ, h1, h2⟩
  have hc1 : c ≤ 1 := hcb.trans (bias_re_le_one α)
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hle := logb_div_le hp2 hc hc1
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

/-- **`Mil26.arankprank`** ([Mil26] L519-L521, Theorem `arankprank`): for a multilinear form `φ : G_{ι} → F_p` on `k + 1`
spaces with `bias φ ≥ c > 0`, `prank φ ≤ C (log (2/c))^A`, with `C, A` depending on `k` only (chosen before `p`, the
spaces and `c`; `O(1)` reads `C (log (2/c))^A`). Deviation: the index type has exactly `k + 1`
elements (`k ≥ 1`; for no variables the statement is false, since `PartitionRankLE` of a nonzero constant form fails). -/
theorem arankprank (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (_ : Fintype.card ι = k + 1)
        (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (φ : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ φ → ∀ c : ℝ, 0 < c → c ≤ (bias p φ).re →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧ PartitionRankLE p φ r := by
  obtain ⟨C, A, hC, hA, h⟩ := arankprank_specialize k
  refine ⟨C, A, hC, hA, ?_⟩
  intro p _ ι _ _ hι G _ _ _ φ hφ c hc hcb
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨s0⟩ := this
  obtain ⟨r, hr, I, β, γ, h1, h2⟩ := h p hι s0 G φ hφ c hc hcb
  refine ⟨r, hr, r, le_rfl, I, β, γ, fun t => ⟨(h1 t).1, ?_, (h1 t).2.2⟩, h2⟩
  exact ⟨s0, by simpa using (h1 t).2.1⟩

/-- **`arankprank`, coordinate-free variety** ([Mil26] L519-L523, not proved in the source): a multilinear form `β` on a product
indexed by a type `J` of `k + 1` elements with a distinguished coordinate `j₀`, with `bias β ≥ η > 0`, vanishes on a
multilinear variety `Z = {ζ = 0}` of codimension `r ≤ C (log (2/η))^A` whose components are forms on nonempty subsets of
`J ∖ {j₀}` (so `Z × G_{j₀} ⊆ {β = 0}`: `ζ` does not involve the coordinate `j₀`). The gap in the source (the passage
from the partition-rank bound to a variety independent of one coordinate) is closed here: in a decomposition
`β = ∑ β_t γ_t` with `j₀ ∉ I_t`, the factors `β_t` (forms on `I_t ∌ j₀`) define `Z`. -/
theorem arankprank_coordinate_free (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] (_ : Fintype.card J = k + 1) (j₀ : J)
        (G : J → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (β : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ β → ∀ η : ℝ, 0 < η → η ≤ (bias p β).re →
        ∃ (r : ℕ) (ζ : MixedLinearMap p G r), (r : ℝ) ≤ C * Real.log (2 / η) ^ A ∧ ζ.IsHomogeneous ∧
          (∀ t, ζ.supp t ⊆ Finset.univ.erase j₀) ∧ ∀ x, x ∈ ζ.zeroSet → β x = 0 := by
  obtain ⟨C, A, hC, hA, h⟩ := arankprank_specialize k
  refine ⟨C, A, hC, hA, ?_⟩
  intro p _ J _ _ hJ j₀ G _ _ _ β hβ η hη hηb
  obtain ⟨r, hr, I, β', γ', h1, h2⟩ := h p hJ j₀ G β hβ η hη hηb
  refine ⟨r, ⟨I, β', fun t => (h1 t).2.2.1⟩, hr, fun t => (h1 t).1, fun t i hi => ?_, fun x hx => ?_⟩
  · exact Finset.mem_erase.2 ⟨fun h => (h1 t).2.1 (h ▸ hi), Finset.mem_univ _⟩
  · rw [h2 x]
    exact Finset.sum_eq_zero fun t _ => by
      have h0 : β' t x = 0 := hx t
      rw [h0, zero_mul]

end ARank

end RestrictedAPInverse.Mil26E
