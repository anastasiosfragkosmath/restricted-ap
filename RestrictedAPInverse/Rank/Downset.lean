module

public import RestrictedAPInverse.Rank.DownsetNumeric
public import RestrictedAPInverse.Multilinear.Decomposition

/-!
# The down-set proposition: statement and base case

The down-set proposition and its base case ([LukaRank] L519-L531).

Reading of the printed proposition (all choices are recorded in the docstrings):
* `H = F_p^d` (`Fin d → ZMod p`) with the standard dot product; a general finite `F_p`-space is reduced to this case by a
  linear equivalence (`innerInv_of_strong`);
* a multilinear map `G_I → H` is a map `Fin d`-valued each of whose components is `IsFormOn p I`; `FSupp p F B` says that
  `B = ∑_{I ∈ F} B_I` with `B_I` multilinear on `I` (the printed "𝓕-supported");
* the layers `L_1, …, L_m` of `β` are given by the finite set `T ⊆ F_p^σ` of values of `β` (so they are distinct), and the maps
  `A_i ∈ span{Γ_{[t]}}` by the coefficient vectors `μ v : τ → F_p`, `A_v = ∑_t μ_v(t) Γ_t`;
* the index sets of `β` and of the maps `Γ` are finite types `σ`, `τ` (`s = |σ|`, `t = |τ|`);
* the constants are explicit: `C, D` depend only on `ι`, `𝓕` and the Strong constants; `D` is a natural number and the
  bound is `C (r L)^D`, `L = log_p(p/ε)`; `0 < ε ≤ 1` is assumed (for `ε > 1`, `L` can be negative and the bound has no sign
  for real `D`; `innerInv_of_strong` treats `ε ≥ 1` separately);
* error: `(2^n - |𝓕|)/2^n · ε |G|` with `n = |ι|` (the source's `2^k` with `[k-1]` the index set of size `k-1`: the source
  has `|P([k-1])| = 2^{k-1}`, not `2^k`; with `2^n = |P(ι)|` the budget closes at `𝓕 = {∅}`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Defs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {d : ℕ}

/-- A down-set of subsets of `ι` ([LukaRank] L521 footnote). -/
def IsDownSet (F : Finset (Finset ι)) : Prop := ∀ I ∈ F, ∀ J ⊆ I, J ∈ F

/-- **𝓕-supported** ([LukaRank] L520): `B(x) = ∑_{I ∈ 𝓕} B_I(x_I)` for multilinear maps `B_I : G_I → F_p^d`. -/
def FSupp (p : ℕ) (F : Finset (Finset ι)) (B : (∀ i, G i) → Fin d → ZMod p) : Prop :=
  ∃ b : Finset ι → (∀ i, G i) → Fin d → ZMod p, (∀ I ∈ F, IsHFormOn p I (b I)) ∧ ∀ x, B x = ∑ I ∈ F, b I x

lemma isHFormOn_lincomb {I : Finset ι} {τ : Type} [Fintype τ] (μ : τ → ZMod p) (f : τ → (∀ i, G i) → Fin d → ZMod p)
    (hf : ∀ t, IsHFormOn p I (f t)) : IsHFormOn p I (fun x => ∑ t, μ t • f t x) := by
  intro c
  have : (fun x => (∑ t, μ t • f t x) c) = fun x => ∑ t, μ t * f t x c := by
    funext x
    simp [Finset.sum_apply]
  rw [this]
  exact isFormOn_sum _ _ fun t _ => isFormOn_const_mul (hf t c) (μ t)

lemma isHFormOn_zero (I : Finset ι) : IsHFormOn p I (fun _ : (∀ i, G i) => (0 : Fin d → ZMod p)) :=
  fun _ => isFormOn_zero I

/-- A form on a set of coordinates is multiaffine. -/
lemma isMultiaffine_of_formOn {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) : IsMultiaffine f := by
  intro e x a b c
  by_cases he : e ∈ I
  · have h1 := hf.2 e he x (a + b - c) c
    have h2 := hf.2 e he x a b
    rw [sub_add_cancel] at h1
    rw [h2] at h1
    linear_combination -h1
  · rw [isFormOn_update_notMem hf he, isFormOn_update_notMem hf he, isFormOn_update_notMem hf he,
      isFormOn_update_notMem hf he]
    ring

lemma isMultiaffine_of_components {σ : Type} {φ : (∀ i, G i) → σ → ZMod p}
    (h : ∀ i, IsMultiaffine (fun x => φ x i)) : IsMultiaffine φ := by
  intro e x a b c
  funext i
  simpa using h i e x a b c

lemma isMultiaffine_component {σ : Type} {φ : (∀ i, G i) → σ → ZMod p} (h : IsMultiaffine φ) (i : σ) :
    IsMultiaffine (fun x => φ x i) := by
  intro e x a b c
  simpa using congrFun (h e x a b c) i

/-- A multiaffine map `G_ι → F_p^d` is `P(ι)`-supported: the decomposition into multilinear parts ([LukaRank] L316). -/
lemma fSupp_univ_of_multiaffine {B : (∀ i, G i) → Fin d → ZMod p} (hB : IsMultiaffine B) :
    FSupp p (Finset.univ : Finset (Finset ι)) B := by
  refine ⟨fun I => multilinPart B I, fun I _ c => ?_, fun x => (sum_multilinPart B x).symm⟩
  have : (fun x => multilinPart B I x c) = multilinPart (fun y => B y c) I := by
    funext x
    simp [multilinPart, Finset.sum_apply]
  rw [this]
  exact isFormOn_multilinPart (isMultiaffine_component hB c) I

lemma one_le_logb_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ Real.logb p (p / ε) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Real.le_logb_iff_rpow_le hp (div_pos hp0 hε), Real.rpow_one]
  rw [le_div_iff₀ hε]
  nlinarith

end Defs

/-- **The statement of `LukaRank.prop-downset-columns`** for the down-set `F` with constants `C, D`
([LukaRank] L521-L525); see the module docstring for the reading. -/
def DownClaimWith {ι : Type} [DecidableEq ι] [Fintype ι] (F : Finset (Finset ι)) (C : ℝ) (D : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (d : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (r : ℕ) (B : Fin r → (∀ i, G i) → Fin d → ZMod p), (∀ j, IsMultiaffine (B j)) →
    ∃ (σ τ : Type) (_ : Fintype σ) (_ : Fintype τ),
      (Fintype.card σ : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
      (Fintype.card τ : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
      ∃ (β : (∀ i, G i) → σ → ZMod p) (Γ : τ → (∀ i, G i) → Fin d → ZMod p),
        IsMultiaffine β ∧ (∀ t, FSupp p F (Γ t)) ∧
        ∀ lam : Fin r → ZMod p, ∃ (T : Finset (σ → ZMod p)) (μ : (σ → ZMod p) → τ → ZMod p),
          (∀ v ∈ T, ∀ x, β x = v → ((∑ j, lam j • B j x = 0) ↔ ∑ t, μ v t • Γ t x = 0)) ∧
          ((Finset.univ.filter fun x : (∀ i, G i) => (∑ j, lam j • B j x = 0) ∧ β x ∉ T).card : ℝ) ≤
            (((2 : ℝ) ^ Fintype.card ι - F.card) / 2 ^ Fintype.card ι) * ε * Fintype.card (∀ i, G i)

/-- **Base case of the down-set proposition** ([LukaRank] L529-L530): for `𝓕 = P(ι)` take `s = 0` (the source's
`s = 1, β = 0` is replaced by `s = 0` so that `r = 0` is covered), `t = r`, `Γ_i = B_i`. -/
theorem downClaim_univ {ι : Type} [DecidableEq ι] [Fintype ι] : DownClaimWith (Finset.univ : Finset (Finset ι)) 1 1 := by
  intro p _ G _ _ _ d ε hε hε1 r B hB
  have hL := one_le_logb_div (p := p) hε hε1
  refine ⟨Fin 0, Fin r, inferInstance, inferInstance, ?_, ?_, fun _ i => i.elim0, B, ?_,
    fun j => fSupp_univ_of_multiaffine (hB j), fun lam => ⟨Finset.univ, fun _ => lam, ?_, ?_⟩⟩
  · simp only [Fintype.card_fin, Nat.cast_zero, pow_one]
    have h0 : 0 ≤ (r : ℝ) * Real.logb p (p / ε) := mul_nonneg (Nat.cast_nonneg r) (by linarith)
    linarith
  · simp only [Fintype.card_fin, pow_one, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · intro e x a b c
    exact Subsingleton.elim _ _
  · intro v _ x _
    exact Iff.rfl
  · simp only [Finset.card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, sub_self, zero_div, zero_mul]
    rw [Finset.card_eq_zero.2]
    · simp
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
      exact fun _ => trivial

end RestrictedAPInverse.Rank
