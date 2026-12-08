module

public import RestrictedAPInverse.Rank.ConvAlg
public import RestrictedAPInverse.Rank.ConvKit
public import RestrictedAPInverse.Rank.WeakConv

/-!
# The state of the induction on `l` for `Conv`

The base case `l = 0` of `Conv` ([LukaRank] L605-L606) and the bookkeeping of the step `l-1 → l`.

* `ConvOut p G n hn ε f B`: the output of `Conv` after `n` convolutions of `f` (at error `ε`, with the number of forms and
  the codimension of `γ` at most `B`): forms `β`, a multiaffine map `γ` that ignores coordinate `n - 1`, constants `c_i`,
  `ρ_i = ∑ μ_{ij} β_j`, layers `Λ` of `γ` (empty for `n = 0`), `∑ |c_i| ≤ 1`, `|{γ ∈ Λ}| ≤ ε |Ω|`, and
  `|conv_n ⋯ conv_1 f - ∑ c_i χ(ρ_i)| ≤ ε` off `{γ ∈ Λ}`.
* `ConvOutT`: the same with arbitrary finite index types (this is how the step produces its data);
  `ConvOutT.toFin` reindexes by `Fintype.equivFin`.
* `ConvOutT.zero` (the base case `l = 0`), `ConvOutT.of_rank_zero`, `ConvOutT.of_one_le` (the trivial cases `r = 0`, `ε ≥ 1`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

/-- The output of `Conv` after `n` convolutions, with `Fin`-indexed data (see the module docstring). -/
def ConvOut (p : ℕ) [Fact p.Prime] {k : ℕ} (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] (n : ℕ) (hn : n ≤ k + 1) (ε : ℝ) (f : (∀ i, G i) → ℂ) (B : ℝ) : Prop :=
  ∃ s t : ℕ, (s : ℝ) ≤ B ∧ (t : ℝ) ≤ B ∧
    ∃ (β : Fin s → (∀ i, G i) → ZMod p) (γ : (∀ i, G i) → Fin t → ZMod p) (m : ℕ) (c : Fin m → ℂ)
      (μ : Fin m → Fin s → ZMod p) (Λ : Finset (Fin t → ZMod p)),
      (∀ j, IsMultiaffine (β j)) ∧ IsMultiaffine γ ∧
      (∀ i : Fin (k + 1), i.val + 1 = n → ∀ (x : ∀ i, G i) (z : G i), γ (Function.update x i z) = γ x) ∧
      (n = 0 → Λ = ∅) ∧ (∑ i, ‖c i‖ ≤ 1) ∧
      (((Finset.univ.filter fun x : (∀ i, G i) => γ x ∈ Λ).card : ℝ) ≤ ε * Fintype.card (∀ i, G i)) ∧
      ∀ x : (∀ i, G i), γ x ∉ Λ →
        ‖convPrefix f n hn x - ∑ i, c i * ep p (∑ j, μ i j * β j x)‖ ≤ ε

/-- `ConvOut` with arbitrary finite index types. -/
def ConvOutT (p : ℕ) [Fact p.Prime] {k : ℕ} (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] (n : ℕ) (hn : n ≤ k + 1) (ε : ℝ) (f : (∀ i, G i) → ℂ) (B : ℝ) : Prop :=
  ∃ (σ τ κ : Type) (_ : Fintype σ) (_ : Fintype τ) (_ : Fintype κ) (β : σ → (∀ i, G i) → ZMod p)
    (γ : (∀ i, G i) → τ → ZMod p) (c : κ → ℂ) (μ : κ → σ → ZMod p) (Λ : Set (τ → ZMod p)),
    (Fintype.card σ : ℝ) ≤ B ∧ (Fintype.card τ : ℝ) ≤ B ∧
    (∀ j, IsMultiaffine (β j)) ∧ IsMultiaffine γ ∧
    (∀ i : Fin (k + 1), i.val + 1 = n → ∀ (x : ∀ i, G i) (z : G i), γ (Function.update x i z) = γ x) ∧
    (n = 0 → Λ = ∅) ∧ (∑ i, ‖c i‖ ≤ 1) ∧
    (((Finset.univ.filter fun x : (∀ i, G i) => γ x ∈ Λ).card : ℝ) ≤ ε * Fintype.card (∀ i, G i)) ∧
    ∀ x : (∀ i, G i), γ x ∉ Λ →
      ‖convPrefix f n hn x - ∑ i, c i * ep p (∑ j, μ i j * β j x)‖ ≤ ε

section Reindex

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

lemma isMultiaffine_comp_equiv {ι : Type*} [DecidableEq ι] {G' : ι → Type*} [∀ i, AddCommGroup (G' i)]
    {τ τ' : Type*} (e : τ' ≃ τ) {γ : (∀ i, G' i) → τ → ZMod p} (hγ : IsMultiaffine γ) :
    IsMultiaffine (fun x (a : τ') => γ x (e a)) := by
  intro d x a b c
  funext a'
  exact congrFun (hγ d x a b c) (e a')

/-- Reindexing the finite index types by `Fintype.equivFin`. -/
theorem ConvOutT.toFin {n : ℕ} {hn : n ≤ k + 1} {ε : ℝ} {f : (∀ i, G i) → ℂ} {B : ℝ}
    (h : ConvOutT p G n hn ε f B) : ConvOut p G n hn ε f B := by
  obtain ⟨σ, τ, κ, iσ, iτ, iκ, β, γ, c, μ, Λ, hs, ht, hβ, hγ, hig, hn0, hc, hden, happ⟩ := h
  let eσ := Fintype.equivFin σ
  let eτ := Fintype.equivFin τ
  let eκ := Fintype.equivFin κ
  have hmem : ∀ x, ((fun a : Fin (Fintype.card τ) => γ x (eτ.symm a)) ∈
      (Finset.univ.filter fun w : Fin (Fintype.card τ) → ZMod p => (fun b => w (eτ b)) ∈ Λ)) ↔ γ x ∈ Λ := by
    intro x
    simp [Finset.mem_filter]
  refine ⟨Fintype.card σ, Fintype.card τ, hs, ht, fun j => β (eσ.symm j), fun x a => γ x (eτ.symm a),
    Fintype.card κ, fun i => c (eκ.symm i), fun i j => μ (eκ.symm i) (eσ.symm j),
    Finset.univ.filter fun w : Fin (Fintype.card τ) → ZMod p => (fun b => w (eτ b)) ∈ Λ,
    fun j => hβ _, isMultiaffine_comp_equiv eτ.symm hγ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x z
    funext a
    exact congrFun (hig i hi x z) _
  · intro h0
    have := hn0 h0
    ext w
    simp [this]
  · have := Equiv.sum_comp eκ.symm (fun i => ‖c i‖)
    exact this.le.trans hc
  · refine le_of_eq_of_le (congrArg (fun s => (s.card : ℝ)) (Finset.filter_congr fun x _ => hmem x)) hden
  · intro x hx
    have h1 := happ x ((hmem x).not.1 hx)
    have e1 : ∑ i : Fin (Fintype.card κ), c (eκ.symm i) *
        ep p (∑ j : Fin (Fintype.card σ), μ (eκ.symm i) (eσ.symm j) * β (eσ.symm j) x) =
        ∑ i, c i * ep p (∑ j, μ i j * β j x) := by
      have := Equiv.sum_comp eκ.symm (fun i => c i * ep p (∑ j, μ i j * β j x))
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∑ j : Fin (Fintype.card σ), μ (eκ.symm i) (eσ.symm j) * β (eσ.symm j) x =
          ∑ j, μ (eκ.symm i) j * β j x := Equiv.sum_comp eσ.symm (fun j => μ (eκ.symm i) j * β j x)
      rw [h2]
    show ‖convPrefix f n hn x - ∑ i : Fin (Fintype.card κ), c (eκ.symm i) *
        ep p (∑ j : Fin (Fintype.card σ), μ (eκ.symm i) (eσ.symm j) * β (eσ.symm j) x)‖ ≤ ε
    rw [e1]
    exact h1

end Reindex

section Base

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- **Base case `l = 0` of `Conv`** ([LukaRank] L605-L606): the case `l = 0` (no convolution):
`Z = |F|^{-r} ∑_λ χ(λ · α)`. -/
theorem ConvOutT.zero {r : ℕ} (α : Fin r → (∀ i, G i) → ZMod p) (hα : ∀ j, IsMultiaffine (α j)) {B : ℝ}
    (hB : (r : ℝ) ≤ B) (hB0 : 0 ≤ B) (f : (∀ i, G i) → ℂ)
    (hf : ∀ y, f y = if ∀ j, α j y = 0 then 1 else 0) (ε : ℝ) (hε : 0 < ε) :
    ConvOutT p G 0 (Nat.zero_le _) ε f B := by
  refine ⟨Fin r, Fin 0, Fin r → ZMod p, inferInstance, inferInstance, inferInstance, α, fun _ => fun a => a.elim0,
    fun _ => ((Fintype.card (Fin r → ZMod p) : ℂ))⁻¹, fun i => i, ∅, ?_, ?_, hα, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simpa using hB
  · simpa using hB0
  · intro d x a b c
    exact Subsingleton.elim _ _
  · intro i hi x z
    exact Subsingleton.elim _ _
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_inv, Complex.norm_natCast]
    have : (Fintype.card (Fin r → ZMod p) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_inv_cancel₀ this]
  · have hpos : (0 : ℝ) ≤ ε * Fintype.card (∀ i, G i) := by positivity
    simpa using hpos
  · intro x _
    have h1 : ∑ i : Fin r → ZMod p, ((Fintype.card (Fin r → ZMod p) : ℂ))⁻¹ * ep p (∑ j, i j * α j x) =
        if ∀ j, α j x = 0 then 1 else 0 := by
      have h := expect_ep_dotProduct p (fun j => α j x)
      have h2 : ∀ i : Fin r → ZMod p, ∑ j, i j * α j x = (fun j => α j x) ⬝ᵥ i := by
        intro i
        simp only [dotProduct, mul_comm]
      simp only [h2]
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h
      rw [← Finset.mul_sum, inv_mul_eq_div, h]
      have : ((fun j => α j x) = 0) ↔ ∀ j, α j x = 0 := ⟨fun h0 j => congrFun h0 j, fun h0 => funext h0⟩
      simp only [this]
    show ‖f x - ∑ i : Fin r → ZMod p, ((Fintype.card (Fin r → ZMod p) : ℂ))⁻¹ * ep p (∑ j, i j * α j x)‖ ≤ ε
    rw [h1, hf]
    simp [hε.le]

/-- The trivial case `r = 0`: `Z` is everything, `f ≡ 1`, and `conv_n ⋯ conv_1 1 = 1`. -/
theorem ConvOutT.of_rank_zero (n : ℕ) (hn : n ≤ k + 1) (f : (∀ i, G i) → ℂ) (hf : ∀ y, f y = 1) {B : ℝ}
    (hB0 : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) : ConvOutT p G n hn ε f B := by
  have hf' : f = fun _ => 1 := funext hf
  subst hf'
  refine ⟨Fin 0, Fin 0, Unit, inferInstance, inferInstance, inferInstance, fun j => j.elim0,
    fun _ => fun a => a.elim0, fun _ => 1, fun _ j => j.elim0, ∅, ?_, ?_, fun j => j.elim0, ?_, ?_, fun _ => rfl,
    ?_, ?_, ?_⟩
  · simpa using hB0
  · simpa using hB0
  · intro d x a b c
    exact Subsingleton.elim _ _
  · intro i hi x z
    exact Subsingleton.elim _ _
  · simp
  · have hpos : (0 : ℝ) ≤ ε * Fintype.card (∀ i, G i) := by positivity
    simpa using hpos
  · intro x _
    rw [convPrefix_one n hn x]
    simp [ep_zero, hε.le]

/-- The trivial case `ε ≥ 1`: the empty sum approximates every `‖f‖ ≤ 1`. -/
theorem ConvOutT.of_one_le (n : ℕ) (hn : n ≤ k + 1) (f : (∀ i, G i) → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) {B : ℝ}
    (hB0 : 0 ≤ B) (ε : ℝ) (hε : 1 ≤ ε) : ConvOutT p G n hn ε f B := by
  refine ⟨Fin 0, Fin 0, Fin 0, inferInstance, inferInstance, inferInstance, fun j => j.elim0,
    fun _ => fun a => a.elim0, fun j => j.elim0, fun j => j.elim0, ∅, ?_, ?_, fun j => j.elim0, ?_, ?_, fun _ => rfl,
    ?_, ?_, ?_⟩
  · simpa using hB0
  · simpa using hB0
  · intro d x a b c
    exact Subsingleton.elim _ _
  · intro i hi x z
    exact Subsingleton.elim _ _
  · simp
  · have h0 : (0 : ℝ) ≤ ε := by linarith
    have hpos : (0 : ℝ) ≤ ε * Fintype.card (∀ i, G i) := by positivity
    simpa using hpos
  · intro x _
    simpa using (norm_convPrefix_le f hf n hn x).trans hε

end Base

end RestrictedAPInverse.Rank
