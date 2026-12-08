module

public import RestrictedAPInverse.Mil26F.Phase3IiiBridge
public import RestrictedAPInverse.Mil26F.BiasedSystemMain

/-!
# [Mil26] §7, `mlbogregularization`: the data of the iteration
The iteration of the claim `mlbogregularization` ([Mil26] L1523-L1567, arXiv:2609.33733v2/multihom2.tex).

* `BiasedConcl p C e k`: the conclusion of `biasedsystemmm` at arity `k` with the constants `C, e`, for the densities
  `c ∈ (0, 1]`; `biasedConcl_uniform` takes one pair of constants for all arities `1..k` from the strong premise
  `∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n` (`|I|` varies over `1..k`);
* `card_subtype_le_pow`: the number of subsets of `[m]` of size at most `r` is at most `(m+1)^r` (the classes `A_v`, `B_v`);
* `regCii`, `regCiii`, `regC0`: the densities of the biased systems produced by the failure of (ii), of (iii) at `d`, and
  their minimum over the cases `(ii)`, `(iii)` for `d ∈ {1..D₀}`;
* `RegState`: a state of the iteration: the lists `(θ'_j, γ'_j)_{j < n}` (forms on `G_I`), the independent vectors
  `λ_{x,i}` (`i < s_x`), property (i) with the bound `q`, and the progress `(n - 1) δ ≤ Σ_x s_x` (the list starts with one
  zero entry, so that `m' ≥ 1` as printed).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

section Uniform

open Classical in
/-- The conclusion of `biasedsystemmm` ([Mil26] L1449-L1457) at arity `k` with the constants `C, e`, for the densities
`c ∈ (0, 1]`. -/
def BiasedConcl (p : ℕ) [Fact p.Prime] (C e : ℝ) (k : ℕ) : Prop :=
  ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
    (ι : Type) [DecidableEq ι] [Fintype ι] (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)], Fintype.card ι = k →
    ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ (X₁ X₂ X₃ X₄ : Finset G₀) (α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ : G₀ → (∀ i, G i) → ZMod p)
      (γ : (∀ i, G i) → ZMod p),
    (∀ x ∈ X₁, IsFormOn p Finset.univ (α₁ x)) → (∀ x ∈ X₂, IsFormOn p Finset.univ (α₂ x)) →
    (∀ x ∈ X₃, IsFormOn p Finset.univ (α₃ x)) → (∀ x ∈ X₄, IsFormOn p Finset.univ (α₄ x)) →
    (∀ x, IsFormOn p Finset.univ (θ₁ x)) → (∀ x, IsFormOn p Finset.univ (θ₂ x)) →
    (∀ x, IsFormOn p Finset.univ (θ₃ x)) → (∀ x a z, θ₃ (x + a) z = θ₃ x z + θ₃ a z) →
    IsFormOn p Finset.univ γ → BiasedSystemHyp p c X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ →
    ∃ (μ : G₀ → (∀ i, G i) → ZMod p) (μ' : (∀ i, G i) → ZMod p),
      (∀ x, IsFormOn p Finset.univ (μ x)) ∧ (∀ x a z, μ (x + a) z = μ x z + μ a z) ∧
      IsFormOn p Finset.univ μ' ∧
      qpLower C e c * (Fintype.card G₀ : ℝ) ≤
        ((X₁.filter fun x => qpLower C e c ≤ (bias p fun z => α₁ x z - μ x z - μ' z).re).card : ℝ)

lemma biasedConcl_of_main (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (hIH : GM.StrFmultStmt p k) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ BiasedConcl p C e k := by
  obtain ⟨C, e, hC, he, H⟩ := biasedsystemmm p k hk hIH
  refine ⟨C, e, hC, he, ?_⟩
  intro G₀ _ _ _ ι _ _ G _ _ _ hι c hc _ X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact H G₀ ι G hι c hc X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- Weakening of the constants: a larger constant and a larger exponent (suitably compensated) still give the
conclusion. -/
lemma BiasedConcl.weaken {p : ℕ} [Fact p.Prime] {C e C' E : ℝ} {k : ℕ} (hC : 0 ≤ C) (he : e ≤ E)
    (hCC : C * Real.log 2 ^ (e - E) ≤ C') (H : BiasedConcl p C e k) : BiasedConcl p C' E k := by
  intro G₀ _ _ _ ι _ _ G _ _ _ hι c hc hc1 X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨μ, μ', hμ, hμa, hμ', hcnt⟩ :=
    H G₀ ι G hι c hc hc1 X₁ X₂ X₃ X₄ α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ γ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hq : qpLower C' E c ≤ qpLower C e c :=
    (qpLower_anti hCC hc hc1).trans (qpLower_le_of_exponent_le hC he hc hc1)
  refine ⟨μ, μ', hμ, hμa, hμ', ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)) (hcnt.trans ?_)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hq.trans hx.2⟩)

/-- Uniform constants for all the arities `1..k` (the strong premise). -/
lemma biasedConcl_uniform (p : ℕ) [Fact p.Prime] (k : ℕ) (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ n, 1 ≤ n → n ≤ k → BiasedConcl p C E n := by
  have h : ∀ n : ℕ, ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ (1 ≤ n → n ≤ k → BiasedConcl p C e n) := by
    intro n
    by_cases hn : 1 ≤ n ∧ n ≤ k
    · obtain ⟨C, e, hC, he, H⟩ := biasedConcl_of_main p n hn.1 (hIH n hn.1 hn.2)
      exact ⟨C, e, hC, he, fun _ _ => H⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hn⟩
  choose Cn en hCn hen hH using h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E : ℝ := 1 + ∑ n ∈ Finset.range (k + 1), en n with hE
  set C : ℝ := ∑ n ∈ Finset.range (k + 1), Cn n * Real.log 2 ^ (en n - E) with hC
  have hEn : ∀ n ∈ Finset.range (k + 1), en n ≤ E := by
    intro n hn
    have : en n ≤ ∑ n ∈ Finset.range (k + 1), en n :=
      Finset.single_le_sum (f := en) (fun i _ => (hen i).le) hn
    linarith
  have hterm : ∀ n ∈ Finset.range (k + 1), 0 < Cn n * Real.log 2 ^ (en n - E) := fun n _ =>
    mul_pos (hCn n) (Real.rpow_pos_of_pos hl2 _)
  have hEpos : 0 < E := by
    have : 0 ≤ ∑ n ∈ Finset.range (k + 1), en n := Finset.sum_nonneg fun i _ => (hen i).le
    linarith
  have hCpos : 0 < C := Finset.sum_pos hterm ⟨0, by simp⟩
  refine ⟨C, E, hCpos, hEpos, fun n h1 h2 => ?_⟩
  have hnr : n ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  exact (hH n h1 h2).weaken (hCn n).le (hEn n hnr)
    (Finset.single_le_sum (f := fun n => Cn n * Real.log 2 ^ (en n - E)) (fun i hi => (hterm i hi).le) hnr)

end Uniform

section Count

/-- The number of subsets of `[m]` of size at most `r` is at most `(m+1)^r`. -/
lemma card_subtype_le_pow (m r : ℕ) :
    Fintype.card {A : Finset (Fin m) // A.card ≤ r} ≤ (m + 1) ^ r := by
  classical
  let f : {A : Finset (Fin m) // A.card ≤ r} → (Fin r → Option (Fin m)) := fun A i =>
    if h : i.val < A.1.card then some (A.1.equivFin.symm ⟨i.val, h⟩).1 else none
  have hf : Function.Injective f := by
    intro A B hAB
    apply Subtype.ext
    have key : ∀ C : {A : Finset (Fin m) // A.card ≤ r}, ∀ a : Fin m, a ∈ C.1 ↔ ∃ i, f C i = some a := by
      intro C a
      constructor
      · intro ha
        have hlt := (C.1.equivFin ⟨a, ha⟩).2
        refine ⟨⟨(C.1.equivFin ⟨a, ha⟩).1, lt_of_lt_of_le hlt C.2⟩, ?_⟩
        simp only [f, hlt, ↓reduceDIte]
        simp
      · rintro ⟨i, hi⟩
        simp only [f] at hi
        split_ifs at hi with h
        · cases hi
          exact (C.1.equivFin.symm ⟨i.val, h⟩).2
    ext a
    rw [key A, key B, hAB]
  calc Fintype.card {A : Finset (Fin m) // A.card ≤ r} ≤ Fintype.card (Fin r → Option (Fin m)) :=
        Fintype.card_le_of_injective f hf
    _ = (m + 1) ^ r := by simp

end Count

section Consts

variable {p : ℕ} [Fact p.Prime]

/-- The density of the biased system produced by the failure of (ii) ([Mil26] L1541-L1559): the constant of
`MLBogData.bsh_of_ii`. -/
def regCii (p k m r n : ℕ) (η : ℝ) : ℝ := min (MLBogData.clsConst p k m r n η) (η ^ 2 ^ n / 2)

/-- The density of the biased system produced by the failure of (iii) at `d`: the constant of
`MLBogData.claim_biased_structure_iii`. -/
def regCiii (p r n dd : ℕ) (η : ℝ) : ℝ := ((η ^ (1 + 2 ^ n) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r))) ^ 4) / 2

/-- The minimum of the densities over the cases (ii) and (iii) for `d ∈ {1, …, D₀}`; `D + 1` is used as the
worst `d` (the density decreases with `d`), so that it is positive for `D = 0` too. -/
def regC0 (p k m r n D : ℕ) (η : ℝ) : ℝ := min (regCii p k m r n η) (regCiii p r n (D + 1) η)

lemma regCii_pos {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (m r n : ℕ) : 0 < regCii p k m r n η := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold regCii MLBogData.clsConst
  exact lt_min (by positivity) (by positivity)

lemma regCiii_pos (r n : ℕ) {dd : ℕ} (hdd : 1 ≤ dd) {η : ℝ} (hη : 0 < η) : 0 < regCiii p r n dd η := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd : (0 : ℝ) < dd := by exact_mod_cast hdd
  unfold regCiii
  positivity

lemma regC0_pos {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (m r n D : ℕ) : 0 < regC0 p k m r n D η :=
  lt_min (regCii_pos hk hη m r n) (regCiii_pos r n (Nat.succ_pos D) hη)

lemma regCii_le_one (k m r n : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : regCii p k m r n η ≤ 1 := by
  refine (min_le_right _ _).trans ?_
  have : η ^ 2 ^ n ≤ 1 := pow_le_one₀ hη.le hη1
  linarith

lemma regC0_le_one (k m r n D : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : regC0 p k m r n D η ≤ 1 :=
  (min_le_left _ _).trans (regCii_le_one k m r n hη hη1)

lemma regC0_le_regCii (k m r n D : ℕ) (η : ℝ) : regC0 p k m r n D η ≤ regCii p k m r n η := min_le_left _ _

lemma regC0_le_regCiii (k m r n D : ℕ) {dd : ℕ} (hdd : 1 ≤ dd) (hD : dd ≤ D) {η : ℝ} (hη : 0 < η) :
    regC0 p k m r n D η ≤ regCiii p r n dd η := by
  refine (min_le_right _ _).trans ?_
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hd : (0 : ℝ) < dd := by exact_mod_cast hdd
  have hdD : (dd : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hD
  unfold regCiii
  have hden : 8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r) ≤
      8 * ((D + 1 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r) := by
    refine mul_le_mul (by linarith) (pow_le_pow_right₀ hp ?_) (by positivity) (by positivity)
    exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left 24 (Nat.le_succ_of_le hD))
  have h1 : η ^ (1 + 2 ^ n) / (8 * ((D + 1 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r)) ≤
      η ^ (1 + 2 ^ n) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have h2 : (0 : ℝ) ≤ η ^ (1 + 2 ^ n) / (8 * ((D + 1 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r)) := by positivity
  have := pow_le_pow_left₀ h2 h1 4
  linarith

end Consts

section State

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- **A state of the iteration of `mlbogregularization`** ([Mil26] L1533-L1567): `n` entries `(θ'_j, γ'_j)_{j < n}` (a form
`θ'_j(x, ·)` on `G_I` for each `x`, additive in `x`, and a form `γ'_j` on `G_I`), for each `x` the independent vectors
`λ_{x, i}` (`i < s_x`), property (i) with the bound `q`, and the progress `(n - 1) δ ≤ Σ_x s_x`. -/
structure RegState (d : MLBogData p k m r G₀ G) (q δ : ℝ) where
  /-- The length of the lists. -/
  n : ℕ
  θ' : ℕ → G₀ → (∀ i : d.I, G i.1) → ZMod p
  γ' : ℕ → (∀ i : d.I, G i.1) → ZMod p
  /-- The number of vectors `s_x`. -/
  s : G₀ → ℕ
  lam : G₀ → ℕ → (Fin r → ZMod p)
  pos : 1 ≤ n
  θ'_form : ∀ j < n, ∀ x, IsFormOn p (Finset.univ : Finset d.I) (θ' j x)
  θ'_add : ∀ j < n, ∀ x x' u, θ' j (x + x') u = θ' j x u + θ' j x' u
  γ'_form : ∀ j < n, IsFormOn p (Finset.univ : Finset d.I) (γ' j)
  lin : ∀ x, LinearIndependent (ZMod p) (fun i : Fin (s x) => lam x i)
  inv : ∀ x, ∀ i < s x, ∃ j < n,
    q ≤ (bias p fun u : ∀ i : d.I, G i.1 => comb (d.α x) (lam x i) (sliceI d.I 0 u) - θ' j x u - γ' j u).re
  cnt : ((n : ℝ) - 1) * δ ≤ ∑ x, (s x : ℝ)

namespace RegState

variable {d : MLBogData p k m r G₀ G} {q δ : ℝ}

/-- `Λ_x = ⟨λ_{x,1}, …, λ_{x,s_x}⟩` of a state. -/
def Lam (S : RegState d q δ) : G₀ → Submodule (ZMod p) (Fin r → ZMod p) :=
  lamSpan (fun x (i : Fin (S.s x)) => S.lam x i)

/-- The initial state: one zero entry, no vectors. -/
def init (d : MLBogData p k m r G₀ G) (q δ : ℝ) : RegState d q δ where
  n := 1
  θ' := fun _ _ _ => 0
  γ' := fun _ _ => 0
  s := fun _ => 0
  lam := fun _ _ => 0
  pos := le_rfl
  θ'_form := fun _ _ _ => Rank.isFormOn_zero _
  θ'_add := fun _ _ _ _ _ => by simp
  γ'_form := fun _ _ => Rank.isFormOn_zero _
  lin := fun _ => linearIndependent_empty_type
  inv := fun _ i hi => absurd hi (Nat.not_lt_zero _)
  cnt := by simp

/-- The vectors `λ_{x,1}, …, λ_{x,s_x}` are independent in `F_p^r`, so `s_x ≤ r`. -/
lemma s_le (S : RegState d q δ) (x : G₀) : S.s x ≤ r := by
  have := (S.lin x).fintype_card_le_finrank
  simpa using this

/-- The potential `Σ_x s_x ≤ r |G₀|`. -/
lemma sum_s_le (S : RegState d q δ) : ∑ x, S.s x ≤ r * Fintype.card G₀ := by
  calc ∑ x, S.s x ≤ ∑ _x : G₀, r := Finset.sum_le_sum fun x _ => S.s_le x
    _ = r * Fintype.card G₀ := by simp [mul_comm]

end RegState

end State

end RestrictedAPInverse.Mil26F
