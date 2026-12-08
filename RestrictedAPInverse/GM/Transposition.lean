module

public import RestrictedAPInverse.GM.BoxPassage
public import RestrictedAPInverse.GM.StrongARank
public import RestrictedAPInverse.GM.SymmArgument
public import RestrictedAPInverse.GM.LevelSet
public import RestrictedAPInverse.GM.FourierReduction
public import RestrictedAPInverse.Multilinear.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [GM] Corollary `symmArgumentCor`: induction on the number of transpositions

The transposition induction ([GM] L4229-L4243; the source only sketches it) and `symmArgumentCor`
([GM] L4225-L4227).

Indexing. `k - 1 = m + 2` is the number of variables, `G = 𝔽_pⁿ`, `ψ : G^{m+2} → 𝔽_p` a form (`IsFormOn p univ ψ`),
`ψ_π(a) = ψ(a ∘ π)` (`GM.psiPerm`, [GM] L4225: `a^π_d = a_{π(d)}`). The correlation hypothesis is on the modulus, as in
`GM.symmArgumentLemma`.

* `GM.transposition_step` — the transposition step: if `prank(ψ - ψ_{π'}) ≤ R` and `c ≤ |𝔼_{a,x} d_a f(x) ω^{ψ(a)}|`, then for a
  transposition `τ = (i₁ i₂)`, `prank(ψ - ψ_{τ π'}) ≤ R + s` with `s ≤ C₁ (1 + E (log(2/c)/log 2 + 2R))^{D₁}`, `E = 2^{m+5}`.
  Steps: `GM.level_set_restriction` (pigeonhole over `(ν, ν')`), `GM.box_norm_passage_level` (`unifBound2` and Jensen,
  `δ = c p^{-2R}`, `δ^{2^{k-1}} ≤ 𝔼 d f ω^{ψ_{π'}}`), `GM.symmArgumentLemma` (`bias(ψ_{π'} - ψ_{π'}∘swap) ≥ δ^{8·2^{k-1}}`, and
  `ψ_{π'}∘swap = ψ_{τ π'}`, `GM.psiPerm_swap`), `GM.strongInvARankThm_prank_logb` (`log_p(p/b) ≤ 1 + E(…)`, independent of `p`), and
  subadditivity of the partition rank (`GM.partitionRankLE_add`).
* `GM.poly_step` — the real-analysis bookkeeping: a polynomial bound `C L^A` on `R` yields one on `R + C₁ (…)^{D₁}`.
* `GM.swap_list_claim` — induction on the length of a list of transpositions; `GM.perm_as_swaps` — every permutation is such a
  product; `GM.symmArgumentCor` — the corollary for every `π` (the finitely many permutations give one length bound).

The constants `C, A` depend on `m` only, not on `p`, `n`, `f`, `ψ`, `c`, `π`. The source's `O((log_p c^{-1})^{O(1)})` is read as
`C (log (2/c))^A`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section rank

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

omit [∀ i, Fintype (G i)] in
/-- Subadditivity of the partition rank. -/
lemma partitionRankLE_add {α α' : (∀ i, G i) → ZMod p} {r s : ℕ} (h : PartitionRankLE p α r)
    (h' : PartitionRankLE p α' s) : PartitionRankLE p (fun x => α x + α' x) (r + s) := by
  obtain ⟨r1, hr1, I1, β1, γ1, hI1, hsum1⟩ := h
  obtain ⟨r2, hr2, I2, β2, γ2, hI2, hsum2⟩ := h'
  refine ⟨r1 + r2, Nat.add_le_add hr1 hr2, Fin.append I1 I2, Fin.append β1 β2, Fin.append γ1 γ2, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left] using hI1 i
    · simpa only [Fin.append_right] using hI2 i
  · intro x
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hsum1 x, hsum2 x]

end rank

section forms

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

lemma isFormOn_univ_sub {α β : (∀ i, G i) → ZMod p} (hα : IsFormOn p Finset.univ α)
    (hβ : IsFormOn p Finset.univ β) : IsFormOn p Finset.univ (fun x => α x - β x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · show α x - β x = α y - β y
    rw [hα.1 x y h, hβ.1 x y h]
  show α _ - β _ = (α _ - β _) + (α _ - β _)
  rw [hα.2 i hi x a b, hβ.2 i hi x a b]
  ring

end forms

section perm

variable {p : ℕ} {n N : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- `ψ_π(a) = ψ(a^π)`, `a^π_d = a_{π(d)}` ([GM] L4225). -/
def psiPerm (ψ : (Fin N → 𝔾) → ZMod p) (π : Equiv.Perm (Fin N)) : (Fin N → 𝔾) → ZMod p :=
  fun a => ψ (fun j => a (π j))

lemma perm_update (π : Equiv.Perm (Fin N)) (a : Fin N → 𝔾) (i : Fin N) (v : 𝔾) :
    (fun j => (Function.update a i v) (π j)) = Function.update (fun j => a (π j)) (π.symm i) v := by
  funext j
  by_cases hj : j = π.symm i
  · subst hj; simp
  · have : π j ≠ i := fun h => hj (by rw [← h]; simp)
    simp [Function.update_of_ne hj, Function.update_of_ne this]

lemma isFormOn_psiPerm {ψ : (Fin N → 𝔾) → ZMod p} (hψ : IsFormOn p Finset.univ ψ) (π : Equiv.Perm (Fin N)) :
    IsFormOn p Finset.univ (psiPerm ψ π) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  · simp only [psiPerm, perm_update]
    exact hψ.2 (π.symm i) (Finset.mem_univ _) _ a b

/-- Swapping two arguments of `ψ_π` gives `ψ_{τ π}`. -/
lemma psiPerm_swap (ψ : (Fin N → 𝔾) → ZMod p) (π : Equiv.Perm (Fin N)) (i1 i2 : Fin N) (a : Fin N → 𝔾) :
    psiPerm ψ π (fun j => a (Equiv.swap i1 i2 j)) = psiPerm ψ (Equiv.swap i1 i2 * π) a := rfl

end perm

section step

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

lemma corr_norm_le_one (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ψ : (Fin m → 𝔾) → ZMod p) :
    ‖𝔼 a : Fin m → 𝔾, 𝔼 x : 𝔾, mderIter m a f x * ep p (ψ a)‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun a _ => ?_).trans (by simp)
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans (by simp)
  rw [norm_mul, norm_ep, mul_one]
  exact norm_mderIter_le m a hf x

/-- The logarithm bound of the step: `log_p(p / b) ≤ 1 + E (2R + L/ℓ)`, `b = (c p^{-2R})^E`. -/
lemma logb_step_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (R E : ℕ) :
    Real.logb p (p / ((c / (p : ℝ) ^ (2 * R)) ^ E)) ≤
      1 + (E : ℝ) * (Real.log (2 / c) / Real.log 2 + 2 * R) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hlp0 : 0 < Real.log p := hl2.trans_le hlp
  have hlc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hpow : (0 : ℝ) < (c / (p : ℝ) ^ (2 * R)) ^ E := by positivity
  have e1 : Real.logb p (p / ((c / (p : ℝ) ^ (2 * R)) ^ E)) =
      1 + (E : ℝ) * ((-Real.log c) / Real.log p + 2 * R) := by
    rw [Real.logb, Real.log_div hp0.ne' hpow.ne', Real.log_pow, Real.log_div hc.ne' (by positivity),
      Real.log_pow]
    field_simp
    push_cast
    ring
  rw [e1]
  have h1 : (-Real.log c) / Real.log p ≤ Real.log (2 / c) / Real.log 2 := by
    have h2 : Real.log (2 / c) = Real.log 2 - Real.log c := by
      rw [Real.log_div (by norm_num) hc.ne']
    calc (-Real.log c) / Real.log p ≤ (-Real.log c) / Real.log 2 :=
          div_le_div_of_nonneg_left (by linarith) hl2 hlp
      _ ≤ Real.log (2 / c) / Real.log 2 := by
          rw [h2]; apply div_le_div_of_nonneg_right _ hl2.le; linarith
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  nlinarith

end step

open Classical in
/-- **Transposition step** ([GM] L4229-L4243, with corrected phase): one transposition
adds bounded partition rank. If `prank(ψ - ψ_{π'}) ≤ R` and `c ≤ |𝔼_{a,x} d_a f(x) ω^{ψ(a)}|` (`c > 0`), then for `i₁ ≠ i₂`
`prank(ψ - ψ_{(i₁ i₂) π'}) ≤ R + s` with `s ≤ C₁ (1 + E (log(2/c)/log 2 + 2R))^{D₁}`, `E = 2^{m+2}·8`. The constants `C₁, D₁`
depend on `m` only. -/
theorem transposition_step (m : ℕ) :
    ∃ C₁ D₁ : ℝ, 0 < C₁ ∧ 0 < D₁ ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ (ψ : (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p), IsFormOn p Finset.univ ψ →
        ∀ c : ℝ, 0 < c → c ≤ ‖𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
            mderIter (m + 2) a f x * ep p (ψ a)‖ →
        ∀ (π' : Equiv.Perm (Fin (m + 2))) (R : ℕ), PartitionRankLE p (fun a => ψ a - psiPerm ψ π' a) R →
        ∀ i1 i2 : Fin (m + 2), i1 ≠ i2 →
          ∃ s : ℕ, (s : ℝ) ≤ C₁ * (1 + ((2 ^ (m + 2) * 8 : ℕ) : ℝ) * (Real.log (2 / c) / Real.log 2 + 2 * R)) ^ D₁ ∧
            PartitionRankLE p (fun a => ψ a - psiPerm ψ (Equiv.swap i1 i2 * π') a) (R + s) := by
  obtain ⟨C₀, D₀, hC₀, hD₀, hS⟩ := strongInvARankThm_prank_logb (m + 1)
  refine ⟨C₀, D₀, hC₀, hD₀, ?_⟩
  intro p _ n f hf ψ hψ c hc hcorr π' R hR i1 i2 h12
  have hc1 : c ≤ 1 := hcorr.trans (corr_norm_le_one p (m + 2) f hf ψ)
  have hR0 := hR
  obtain ⟨R', hR', I, β, γ, hIf, hsum⟩ := hR
  have hψ'f : IsFormOn p Finset.univ (psiPerm ψ π') := isFormOn_psiPerm hψ π'
  have hψ'add : ∀ i x a b, psiPerm ψ π' (Function.update x i (a + b)) =
      psiPerm ψ π' (Function.update x i a) + psiPerm ψ π' (Function.update x i b) :=
    fun i x a b => hψ'f.2 i (Finset.mem_univ i) x a b
  have hdec : ∀ a, ψ a - psiPerm ψ π' a = ∑ j, β j a * γ j a := hsum
  obtain ⟨ν, ν', hν⟩ := level_set_restriction p (m + 2) R' f ψ (psiPerm ψ π') β γ hdec c hcorr
  have hδ0 : 0 < c / (p : ℝ) ^ (2 * R') := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  obtain ⟨h1, h2⟩ := box_norm_passage_level p (m + 1) f hf (psiPerm ψ π') hψ'add I β γ
    (fun j => ⟨(hIf j).1, (hIf j).2.1, (hIf j).2.2.1, (hIf j).2.2.2⟩) ν ν' _ hδ0.le hν
  have hZ : (c / (p : ℝ) ^ (2 * R')) ^ (2 ^ (m + 2)) ≤
      ‖𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
        mderIter (m + 2) a f x * ep p (psiPerm ψ π' a)‖ := by
    rw [← h2, Complex.norm_real]
    exact h1.trans (le_abs_self _)
  have hb := symmArgumentLemma (p := p) (n := n) m f hf (psiPerm ψ π') hψ'add _ (by positivity) i1 i2 h12 hZ
  have hform : IsFormOn p Finset.univ (fun a => psiPerm ψ π' a - psiPerm ψ π' (fun j => a (Equiv.swap i1 i2 j))) :=
    isFormOn_univ_sub hψ'f (isFormOn_psiPerm hψ (Equiv.swap i1 i2 * π'))
  have hbpos : 0 < ((c / (p : ℝ) ^ (2 * R')) ^ (2 ^ (m + 2))) ^ 8 := by positivity
  obtain ⟨s, hs, hrank⟩ := hS p (ι := Fin (m + 2)) (by simp) (fun _ => Fin n → ZMod p)
    (fun a => psiPerm ψ π' a - psiPerm ψ π' (fun j => a (Equiv.swap i1 i2 j))) hform _ hbpos hb
  refine ⟨s, ?_, ?_⟩
  · have hpow : ((c / (p : ℝ) ^ (2 * R')) ^ (2 ^ (m + 2))) ^ 8 = (c / (p : ℝ) ^ (2 * R')) ^ (2 ^ (m + 2) * 8) := by
      rw [← pow_mul]
    rw [hpow] at hs
    have hlog := logb_step_bound p hc hc1 R' (2 ^ (m + 2) * 8)
    have hnn : 0 ≤ Real.logb p (p / ((c / (p : ℝ) ^ (2 * R')) ^ (2 ^ (m + 2) * 8))) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      refine Real.logb_nonneg (by linarith) ?_
      rw [le_div_iff₀ (by positivity)]
      have hd : c / (p : ℝ) ^ (2 * R') ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hc1.trans (one_le_pow₀ (by linarith))
      have := pow_le_one₀ hδ0.le hd (n := 2 ^ (m + 2) * 8)
      linarith
    have hRR : (R' : ℝ) ≤ R := by exact_mod_cast hR'
    have hE : (0 : ℝ) ≤ ((2 ^ (m + 2) * 8 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : Real.logb p (p / ((c / (p : ℝ) ^ (2 * R')) ^ (2 ^ (m + 2) * 8))) ≤
        1 + ((2 ^ (m + 2) * 8 : ℕ) : ℝ) * (Real.log (2 / c) / Real.log 2 + 2 * R) := by
      refine hlog.trans ?_
      nlinarith
    exact hs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hle hD₀.le) hC₀.le)
  · have e : (fun a => ψ a - psiPerm ψ (Equiv.swap i1 i2 * π') a) =
        fun a => (ψ a - psiPerm ψ π' a) + (psiPerm ψ π' a - psiPerm ψ π' (fun j => a (Equiv.swap i1 i2 j))) := by
      funext a
      rw [psiPerm_swap]
      ring
    rw [e]
    exact partitionRankLE_add hR0 hrank

/-- The bookkeeping of one transposition step: from `R ≤ C L^A` to `R + C₀ (1 + E (L/ℓ + 2R))^{D₀} ≤ C' L^{A'}` for all
`L ≥ ℓ = log 2`. -/
lemma poly_step (C₀ D₀ E : ℝ) (hC₀ : 0 < C₀) (hD₀ : 0 < D₀) (hE : 0 ≤ E) (C A : ℝ) (hC : 0 < C) :
    ∃ C' A' : ℝ, 0 < C' ∧ 0 < A' ∧ ∀ L R : ℝ, Real.log 2 ≤ L → 0 ≤ R → R ≤ C * L ^ A →
      R + C₀ * (1 + E * (L / Real.log 2 + 2 * R)) ^ D₀ ≤ C' * L ^ A' := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log 2 with hℓ
  set A₁ := max A 1 with hA₁
  have hA₁1 : 1 ≤ A₁ := le_max_right _ _
  have hA₁A : A ≤ A₁ := le_max_left _ _
  set K := 1 + E + 2 * E * (C * ℓ ^ A) with hK
  have hK0 : 0 < K := by positivity
  set A₂ := max A₁ (A₁ * D₀) with hA₂
  have hA₂0 : 0 < A₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨(C * ℓ ^ A + C₀ * K ^ D₀) / ℓ ^ A₂, A₂, by positivity, hA₂0, ?_⟩
  intro L R hL hR hRC
  have hL0 : 0 < L := lt_of_lt_of_le hl hL
  set u := L / ℓ with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hl]; linarith
  have hLu : L = ℓ * u := by rw [hu]; field_simp
  have hu0 : 0 < u := by linarith
  have h1 : R ≤ C * ℓ ^ A * u ^ A₁ := by
    calc R ≤ C * L ^ A := hRC
      _ = C * ℓ ^ A * u ^ A := by rw [hLu, Real.mul_rpow hl.le hu0.le]; ring
      _ ≤ C * ℓ ^ A * u ^ A₁ := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 hA₁A) (by positivity)
  have hu1' : 1 ≤ u ^ A₁ := Real.one_le_rpow hu1 (by linarith)
  have huA : u ≤ u ^ A₁ := by
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ A₁ := Real.rpow_le_rpow_of_exponent_le hu1 hA₁1
  have h2 : 1 + E * (u + 2 * R) ≤ K * u ^ A₁ := by
    have : E * (u + 2 * R) ≤ E * (u ^ A₁ + 2 * (C * ℓ ^ A * u ^ A₁)) := by
      apply mul_le_mul_of_nonneg_left _ hE; linarith
    calc 1 + E * (u + 2 * R) ≤ u ^ A₁ + E * (u ^ A₁ + 2 * (C * ℓ ^ A * u ^ A₁)) := by linarith
      _ = K * u ^ A₁ := by rw [hK]; ring
  have h3 : (1 + E * (u + 2 * R)) ^ D₀ ≤ K ^ D₀ * u ^ (A₁ * D₀) := by
    calc (1 + E * (u + 2 * R)) ^ D₀ ≤ (K * u ^ A₁) ^ D₀ :=
          Real.rpow_le_rpow (by positivity) h2 hD₀.le
      _ = K ^ D₀ * u ^ (A₁ * D₀) := by rw [Real.mul_rpow hK0.le (by positivity), ← Real.rpow_mul hu0.le]
  have h4 : R + C₀ * (1 + E * (u + 2 * R)) ^ D₀ ≤ (C * ℓ ^ A + C₀ * K ^ D₀) * u ^ A₂ := by
    have e1 : u ^ A₁ ≤ u ^ A₂ := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
    have e2 : u ^ (A₁ * D₀) ≤ u ^ A₂ := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ C * ℓ ^ A),
      mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ C₀ * K ^ D₀)]
  have h5 : (C * ℓ ^ A + C₀ * K ^ D₀) * u ^ A₂ = (C * ℓ ^ A + C₀ * K ^ D₀) / ℓ ^ A₂ * L ^ A₂ := by
    rw [hu, Real.div_rpow hL0.le hl.le]
    field_simp
  have hLℓ : L / ℓ = u := hu.symm
  calc R + C₀ * (1 + E * (L / ℓ + 2 * R)) ^ D₀ = R + C₀ * (1 + E * (u + 2 * R)) ^ D₀ := by rw [hLℓ]
    _ ≤ _ := h4
    _ = _ := h5

/-- Every permutation of `Fin N` is a product of transpositions. -/
lemma perm_as_swaps (N : ℕ) (π : Equiv.Perm (Fin N)) :
    ∃ l : List (Fin N × Fin N), (∀ q ∈ l, q.1 ≠ q.2) ∧
      (l.map fun q => Equiv.swap q.1 q.2).prod = π := by
  refine Equiv.Perm.swap_induction_on π ?_ ?_
  · exact ⟨[], by simp, by simp⟩
  · intro f x y hxy ih
    obtain ⟨l, hl, hprod⟩ := ih
    refine ⟨(x, y) :: l, ?_, by simp [hprod]⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hxy
    · exact hl q hq

section induction

variable {p : ℕ} {n : ℕ}

lemma partitionRankLE_psiPerm_one {N : ℕ} (ψ : (Fin N → (Fin n → ZMod p)) → ZMod p) :
    PartitionRankLE p (fun a => ψ a - psiPerm ψ 1 a) 0 := by
  rw [partitionRankLE_zero_iff]
  intro a
  simp [psiPerm]

end induction

open Classical in
/-- Induction on the number of transpositions (the iteration of the transposition induction of `symmArgumentCor`): for a
product of at most `N` transpositions the rank bound is `C (log (2/c))^A`, `C, A` depending on `m` and `N` only. -/
theorem swap_list_claim (m N : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ (ψ : (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p), IsFormOn p Finset.univ ψ →
        ∀ c : ℝ, 0 < c → c ≤ ‖𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
            mderIter (m + 2) a f x * ep p (ψ a)‖ →
        ∀ l : List (Fin (m + 2) × Fin (m + 2)), l.length ≤ N → (∀ q ∈ l, q.1 ≠ q.2) →
          ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧
            PartitionRankLE p (fun a => ψ a - psiPerm ψ (l.map fun q => Equiv.swap q.1 q.2).prod a) r := by
  induction N with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro p _ n f hf ψ hψ c hc hcorr l hl _
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    refine ⟨0, ?_, ?_⟩
    · have hc1 : c ≤ 1 := hcorr.trans (corr_norm_le_one p (m + 2) f hf ψ)
      have hL : 0 ≤ Real.log (2 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
      simpa using Real.rpow_nonneg hL 1
    · simpa using partitionRankLE_psiPerm_one ψ
  | succ N ih =>
    obtain ⟨C, A, hC, hA, hih⟩ := ih
    obtain ⟨C₁, D₁, hC₁, hD₁, hstep⟩ := transposition_step m
    obtain ⟨C', A', hC', hA', hpoly⟩ := poly_step C₁ D₁ ((2 ^ (m + 2) * 8 : ℕ) : ℝ) hC₁ hD₁ (Nat.cast_nonneg _) C A hC
    refine ⟨C', A', hC', hA', ?_⟩
    intro p _ n f hf ψ hψ c hc hcorr l hl hne
    have hc1 : c ≤ 1 := hcorr.trans (corr_norm_le_one p (m + 2) f hf ψ)
    have hLℓ : Real.log 2 ≤ Real.log (2 / c) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc]; nlinarith)
    have hL0 : 0 ≤ Real.log (2 / c) := le_trans (Real.log_nonneg (by norm_num)) hLℓ
    rcases l with _ | ⟨q, l'⟩
    · refine ⟨0, ?_, ?_⟩
      · simpa using (mul_nonneg hC'.le (Real.rpow_nonneg hL0 A'))
      · simpa using partitionRankLE_psiPerm_one ψ
    · obtain ⟨R, hR, hRrank⟩ := hih p n f hf ψ hψ c hc hcorr l' (by simpa using Nat.le_of_succ_le_succ hl)
        (fun q' hq' => hne q' (List.mem_cons_of_mem _ hq'))
      obtain ⟨s, hs, hsrank⟩ := hstep p n f hf ψ hψ c hc hcorr _ R hRrank q.1 q.2 (hne q (List.mem_cons_self))
      refine ⟨R + s, ?_, ?_⟩
      · push_cast
        have := hpoly (Real.log (2 / c)) R hLℓ (Nat.cast_nonneg R) hR
        linarith
      · simpa using hsrank

open Classical in
/-- **`GM.symmArgumentCor`** ([GM] L4225-L4227): for a multilinear form `ψ : G^{k-1} → 𝔽_p` (`k - 1 = m + 2` variables) with
`c ≤ |𝔼_{a,x} d_{a_1}⋯d_{a_{k-1}} f(x) ω^{ψ(a)}|`, `c > 0`, every `ψ - ψ_π` has partition rank at most
`C (log (2/c))^A`, with `C, A` depending on `m` only (the source's `O((log_p c^{-1})^{O(1)})`, read
as `C (log (2/c))^A`). -/
theorem symmArgumentCor (m : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ (ψ : (Fin (m + 2) → (Fin n → ZMod p)) → ZMod p), IsFormOn p Finset.univ ψ →
        ∀ c : ℝ, 0 < c → c ≤ ‖𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
            mderIter (m + 2) a f x * ep p (ψ a)‖ →
        ∀ π : Equiv.Perm (Fin (m + 2)), ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧
          PartitionRankLE p (fun a => ψ a - psiPerm ψ π a) r := by
  choose l hl using perm_as_swaps (m + 2)
  obtain ⟨C, A, hC, hA, h⟩ := swap_list_claim m (Finset.univ.sup fun π => (l π).length)
  refine ⟨C, A, hC, hA, ?_⟩
  intro p _ n f hf ψ hψ c hc hcorr π
  obtain ⟨r, hr, hrank⟩ := h p n f hf ψ hψ c hc hcorr (l π) (Finset.le_sup (f := fun π => (l π).length)
    (Finset.mem_univ π)) (hl π).1
  rw [(hl π).2] at hrank
  exact ⟨r, hr, hrank⟩

end GM
end RestrictedAPInverse
