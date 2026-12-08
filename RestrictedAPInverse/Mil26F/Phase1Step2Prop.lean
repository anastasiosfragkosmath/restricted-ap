module

public import RestrictedAPInverse.Mil26F.Phase1Step2Verify

/-!
# [Mil26] Phase 1, Step 1.2: removing the error maps

Proposition `phase1step2prop` ([Mil26] L1266-L1315): `phase1step2prop`, assembled from `iteration_indep`
(`Phase1Step2VerifyIndep`), `choose_xprime` (`Phase1Step2Choose`), `verify_respected` (`Phase1Step2Verify`) and
`Mil26E.densetolowcodim_map`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Numeric

lemma small_case_numeric (p k r : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) :
    16 * (k * (r * p ^ r)) < p ^ (2 * k * r + k + 4) := by
  have h16 : 16 ≤ p ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ p ^ 4 := Nat.pow_le_pow_left hp 4
  have hk' : k < p ^ k := Nat.lt_pow_self (by omega)
  have hr' : r < p ^ r := Nat.lt_pow_self (by omega)
  have hp0 : 0 < p := by omega
  calc 16 * (k * (r * p ^ r)) < p ^ 4 * (p ^ k * (p ^ r * p ^ r)) := by
        have h1 : 16 * (k * (r * p ^ r)) ≤ p ^ 4 * (k * (r * p ^ r)) := Nat.mul_le_mul_right _ h16
        have h2 : p ^ 4 * (k * (r * p ^ r)) < p ^ 4 * (p ^ k * (p ^ r * p ^ r)) := by
          refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
          calc k * (r * p ^ r) ≤ k * (p ^ r * p ^ r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr'.le)
            _ < p ^ k * (p ^ r * p ^ r) := Nat.mul_lt_mul_of_pos_right hk' (by positivity)
        omega
    _ = p ^ (4 + k + (r + r)) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ p ^ (2 * k * r + k + 4) := by
        refine Nat.pow_le_pow_right hp0 ?_
        have : 2 * r ≤ 2 * k * r := by nlinarith
        omega

end Numeric

section Main

open Classical in
/-- **`Mil26.phase1step2prop`** ([Mil26] L1266-L1315), Step 1.2: removing the error maps by algebraic dependent random
choice. See the deviation record below.

For every `k` there is a constant `C > 0` (depending on `k` only) such that, for `|ι| = k`, `X ⊆ G_0` of density `c`,
global multilinear maps `(φ_x)_{x ∈ X}` and multilinear `ψ_1, …, ψ_m` such that every additive `2d`-tuple in `X` has some `j`
with `|Z(∑ (-1)^i φ_{x_i} - ψ_j)| ≥ c |G_{[k]}|`, there are `r ≤ k (C log(2c⁻¹) + 1) + 1`, `ℓ ≤ ⌊log₂ m⌋ + 1` and
`X' ⊆ X` with `|X| ≤ p^{ℓ (kr + 2) r^k} |X'|` such that every additive `2d`-tuple in `X'` satisfies
`|Z(∑ (-1)^i φ_{x_i})| ≥ c p^{-(2kr + k + 4)} |G_{[k]}|`.

Deviations from the printed statement (the source does not prove the printed form; the forms below are proved here):

* the size of `X'` is the product form of the proof: `|X'| ≥ p^{-ℓ s r^k} |X|` with `ℓ ≤ ⌊log₂ m⌋ + 1`, `s = kr + 2` and
  `r = k(⌊C log(2c⁻¹)⌋ + 1) + 1` (the sum form `exp(-O(log m + log^{O(1)}(2c⁻¹)))` is not what the proof gives; it follows
  when `m ≤ (2/c)^{O(1)}`, see `Phase1Main`); `ℓ` is `log₂ m + 1` rather than `log₂ m`;
* the respectedness threshold is stated as `c p^{-(2kr+k+4)}`, with `c` kept explicit (the printed `p^{-k log^{O(1)}(2c⁻¹)}`
  absorbs it; `c ≥ p^{-log_p c⁻¹}`); the extra `p^{-(kr + k + 2)}` accounts for the degenerate case below;
* the tuple has length `2d` with `d` arbitrary (the bound `d ≤ O(1)` is not used), and is indexed from `0` (sign
  `(-1)^i` with `i ∈ Fin (2d)`, the sign convention of `Mil26F.Basic`); `Z(ψ_j - ∑ …)` is written `{altMap φ x z = ψ j z}`;
* the random model is the one of `Phase1Step2RandomPair` (spans of `r` random vectors), refined to independent vectors
  (`Phase1Step2VerifyIndep`); this needs `|G_i| ≥ 16 k r p^r` for all `i`. If some `|G_i| < 16 k r p^r` the statement is
  trivial with `X' = X`, because the zero set of any global multilinear map contains `{z : z_i = 0}`, which has density
  `1/|G_i|` (the printed proof does not discuss small `G_i`, nor `dim W_i = r` requiring `dim G_i ≥ r`);
* the hypothesis `0 < c` is implicit in the source; `c ≤ 1` follows from the density hypothesis. -/
theorem phase1step2prop (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] (d : ℕ) (c : ℝ), 0 < c →
        ∀ (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H), (∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) →
        c * (Fintype.card G₀ : ℝ) ≤ X.card →
        ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ j, IsMultilinearOn Set.univ (ψ j)) →
        (∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X) → IsAdditiveTuple x →
          ∃ j, c * (Fintype.card (∀ i, G i) : ℝ) ≤
            ((Finset.univ.filter fun z => altMap φ x z = ψ j z).card : ℝ)) →
        ∃ r ℓ : ℕ, (r : ℝ) ≤ k * (C * Real.log (2 * c⁻¹) + 1) + 1 ∧ ℓ ≤ Nat.log 2 m + 1 ∧
          ∃ X' : Finset G₀, X' ⊆ X ∧ X.card ≤ p ^ (ℓ * (k * r + 2) * r ^ k) * X'.card ∧
            ∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X') → IsAdditiveTuple x →
              c * ((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) ≤
                ((Finset.univ.filter fun z => altMap φ x z = 0).card : ℝ) := by
  obtain ⟨C, hC, hmap⟩ := Mil26E.densetolowcodim_map.{0, 0, 0} k
  refine ⟨C, hC, ?_⟩
  intro p _ ι _ _ hk G _ _ _ H _ _ _ G₀ _ _ d c hc X φ hφ hdens m ψ hψ hyp
  subst hk
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : 0 < p := by omega
  have hc1 : c ≤ 1 := by
    have h1 : (X.card : ℝ) ≤ Fintype.card G₀ := by exact_mod_cast Finset.card_le_univ X
    have h2 : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
    by_contra hcon
    push Not at hcon
    nlinarith
  have hlog : 0 ≤ Real.log (2 * c⁻¹) := by
    refine Real.log_nonneg ?_
    have : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
    linarith
  set k := Fintype.card ι with hkdef
  set R₀ : ℕ := ⌊C * Real.log (2 * c⁻¹)⌋₊ with hR₀
  set r : ℕ := k * (R₀ + 1) + 1 with hrdef
  have hrle : (r : ℝ) ≤ k * (C * Real.log (2 * c⁻¹) + 1) + 1 := by
    have h1 : (R₀ : ℝ) ≤ C * Real.log (2 * c⁻¹) := Nat.floor_le (mul_nonneg hC.le hlog)
    have h2 : (r : ℝ) = k * ((R₀ : ℝ) + 1) + 1 := by simp [hrdef]
    rw [h2]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  refine ⟨r, ?_⟩
  have hGpos : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  by_cases hM : ∀ i, 16 * (k * (r * p ^ r)) ≤ Fintype.card (G i)
  · -- the main case
    set η : ℝ := 1 / 4 * ((p : ℝ) ^ (k * r))⁻¹ with hη
    have hηnn : 0 ≤ η := by positivity
    set Js : Finset (Fin m) := Finset.univ.filter fun j =>
      ((Finset.univ.filter fun z => ψ j z = 0).card : ℝ) ≤ η * Fintype.card (∀ i, G i) with hJs
    obtain ⟨ℓ, hℓ, ω, hω⟩ := iteration_indep (p := p) (G := G) (H := H) r (k * r + 2) η le_rfl le_rfl ψ Js
      (fun j hj => by simpa [hJs] using hj) hM
    have hℓ' : ℓ ≤ Nat.log 2 m + 1 := by
      refine hℓ.trans (Nat.add_le_add_right (Nat.log_mono_right ?_) 1)
      simpa using Finset.card_le_univ Js
    obtain ⟨ν, hνml, hcard⟩ := choose_xprime (p := p) (r := r) (s := k * r + 2) X φ hφ (ℓ := ℓ)
      (fun a => (ω a).1) (fun a => (ω a).2)
    set X' := X.filter fun x => ∀ a, ∀ y : ∀ i, G i, InProd (p := p) (ω a).1 y → (ω a).2 (φ x y) = ν a y with hX'
    have hX'sub : X' ⊆ X := Finset.filter_subset _ _
    refine ⟨ℓ, hrle, hℓ', X', hX'sub, hcard, ?_⟩
    have hr : k * p ^ (k * R₀) < p ^ r := by
      have h1 : k < p ^ (k + 1) :=
        lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < p)) (Nat.pow_le_pow_right hp0 (Nat.le_succ k))
      calc k * p ^ (k * R₀) < p ^ (k + 1) * p ^ (k * R₀) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = p ^ r := by rw [← pow_add]; congr 1; simp [hrdef]; ring
    have hver := verify_respected X' φ (fun x hx => hφ x (hX'sub hx)) ψ hψ c η hc.le d
      (fun x hx hadd => hyp x (fun i => hX'sub (hx i)) hadd) R₀
      (fun Φ hΦ hΦc => by
        obtain ⟨R, γ, hγh, hRle, hγsub⟩ := hmap ι rfl p G H Φ hΦ c hc hΦc
        exact ⟨R, Nat.le_floor hRle, γ, hγh, hγsub⟩)
      r (k * r + 2) ℓ ω
      (fun j hj => hω j (by simpa [hJs] using hj))
      ν (fun x hx a y hy => (Finset.mem_filter.1 hx).2 a y hy) hr
    intro x hx hadd
    refine le_trans ?_ (hver x hx hadd)
    have hE : 4 * p ^ (k * r) ≤ p ^ (2 * k * r + k + 4) := by
      calc 4 * p ^ (k * r) ≤ p ^ 2 * p ^ (k * r) :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = p ^ (k * r + 2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right hp0 (by nlinarith)
    have hER : 4 * (p : ℝ) ^ (k * r) ≤ (p : ℝ) ^ (2 * k * r + k + 4) := by exact_mod_cast hE
    have hinv : ((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ ≤ η := by
      have : ((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ ≤ (4 * (p : ℝ) ^ (k * r))⁻¹ :=
        inv_anti₀ (by positivity) hER
      rw [mul_inv] at this
      simpa [hη, mul_comm] using this
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hc.le) hGpos.le
    calc _ ≤ c * η * (Fintype.card (∀ i, G i) : ℝ) := this
      _ = η * c * (Fintype.card (∀ i, G i) : ℝ) := by ring
  · -- small `G_i`: the zero set contains `{z_i = 0}`
    push Not at hM
    obtain ⟨i, hi⟩ := hM
    have hk1 : 1 ≤ k := Fintype.card_pos_iff.2 ⟨i⟩
    refine ⟨0, hrle, Nat.zero_le _, X, Finset.Subset.refl _, by simp, ?_⟩
    intro x hx hadd
    have hnum := small_case_numeric p k r hp2 hk1
    have hsurj : Function.Surjective (Pi.evalAddMonoidHom (fun i => G i) i) := by
      intro a
      exact ⟨Pi.single i a, by simp⟩
    have hfib := card_fiber_mul_card (Pi.evalAddMonoidHom (fun i => G i) i) hsurj 0
    have hZsub : (Finset.univ.filter fun z : (∀ i, G i) => z i = 0) ⊆
        Finset.univ.filter fun z => altMap φ x z = 0 := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      unfold altMap
      refine Finset.sum_eq_zero fun t _ => ?_
      have h := hφ (x t) (hx t) i z 0 0 trivial trivial trivial
      have hz' : Function.update z i 0 = z := by
        rw [Function.update_eq_self_iff]; exact hz.symm
      rw [add_zero, hz'] at h
      have : φ (x t) z = 0 := by
        have h2 : φ (x t) z + φ (x t) z = φ (x t) z := h
        simpa using h2
      rw [this, smul_zero]
    have hcardS : ((Finset.univ.filter fun z : (∀ i, G i) => z i = 0).card : ℝ) * Fintype.card (G i) =
        Fintype.card (∀ i, G i) := by
      have : (Finset.univ.filter fun z : (∀ i, G i) => z i = 0).card * Fintype.card (G i) =
          Fintype.card (∀ i, G i) := by simpa using hfib
      exact_mod_cast this
    have hGi : (Fintype.card (G i) : ℝ) ≤ (p : ℝ) ^ (2 * k * r + k + 4) := by
      have : Fintype.card (G i) ≤ p ^ (2 * k * r + k + 4) := by omega
      exact_mod_cast this
    have hGipos : (0 : ℝ) < Fintype.card (G i) := by exact_mod_cast Fintype.card_pos
    set S := ((Finset.univ.filter fun z : (∀ i, G i) => z i = 0).card : ℝ) with hS
    have hS0 : 0 ≤ S := Nat.cast_nonneg _
    have hpE : (0 : ℝ) < (p : ℝ) ^ (2 * k * r + k + 4) := by positivity
    have h1 : (Fintype.card (∀ i, G i) : ℝ) ≤ S * (p : ℝ) ^ (2 * k * r + k + 4) := by
      rw [← hcardS]
      exact mul_le_mul_of_nonneg_left hGi hS0
    have h2 : c * ((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) ≤ S := by
      have h3 : ((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) ≤ S := by
        rw [inv_mul_le_iff₀ hpE]
        linarith
      calc c * ((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ * (Fintype.card (∀ i, G i) : ℝ)
          = c * (((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ * (Fintype.card (∀ i, G i) : ℝ)) := by ring
        _ ≤ 1 * (((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ * (Fintype.card (∀ i, G i) : ℝ)) :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ ≤ S := by rw [one_mul]; exact h3
    exact h2.trans (Nat.cast_le.2 (Finset.card_le_card hZsub))

end Main

end RestrictedAPInverse.Mil26F
