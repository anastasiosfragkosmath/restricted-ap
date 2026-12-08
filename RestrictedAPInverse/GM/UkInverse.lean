module

public import RestrictedAPInverse.GM.Symmetrize
public import RestrictedAPInverse.GM.QpClosure
public import RestrictedAPInverse.GM.FreimanDense
public import RestrictedAPInverse.GM.MultiaffineStep
public import RestrictedAPInverse.GM.Split
public import RestrictedAPInverse.GM.FourierReduction
public import RestrictedAPInverse.GM.Bridges

/-!
# [GM] §12.3: the inverse theorem for the `U^k` norm, conditional on the structure theorem

The induction step of `UkInverseTheorem` and the theorem itself ([GM] L4126-L4283), with [Mil26] Theorem 4 (the structure
theorem for Freiman multihomomorphisms) as the explicit hypothesis `GM.StrFmultStmt p j` (verbatim the frozen statement at arity
`j`; the frozen file is not imported). The root assembly instantiates it with `Mil26.strFmult p j`.

* `GM.induction_step_of_structure` — the step `k - 1 → k` for `k = m + 3`, `m + 2 < p` (i.e. `p ≥ k`), up to the application of
  the induction hypothesis: given `‖f‖_{U^{m+3}} ≥ δ` there is a polynomial `g` of degree `≤ m + 2` such that the twist
  `f ω^g` has `‖f ω^g‖_{U^{m+2}} ≥ exp(-C (log(2/δ))^A)`. The chain is `fourier_reduction`, `dense_set_A`,
  `freiman_multihom_on_dense_set`, `global_multiaffine_map_of_structure` (the only use of Theorem 4), `correlation_with_multiaffine_phase`,
  `split_multilinear_part`, `discard_lower_order_parts`, `symmetrize`, `discard_rank_part`, `polarization_backward`/`twist_gowers_bound`;
  the quasipolynomial bookkeeping uses the closure properties `GM.QLB` of `GM/QpClosure.lean` (the explicit bound is
  `q₅(δ) = q₄(δ)^N · exp(-C_p log(2/q₄(δ))^A)` with `q₄` the `N`-th power of `q₃ = qpLower C₂ A₂ (qpLower C₁ A₁ (δ'δ'')) (δ'')²`,
  `N = 2^{k-1}`, `δ' = δ^{2^k}/2`, `δ'' = δ^{2^{k-1}}/2`).
* `GM.uk_inverse_of_structure` — the theorem, by induction on `k` (bridges `root_k1`, `root_k2` for `k = 1, 2`): for `1 ≤ k ≤ p`
  and `StrFmultStmt p j` for `1 ≤ j ≤ k - 2`, there are `C > 0`, `A ≥ 1` such that every `1`-bounded `f` with `‖f‖_{U^k} ≥ c > 0` has
  a polynomial `g` of degree `≤ k - 1` with `|𝔼_x f(x) ω^{g(x)}| ≥ exp(-C (log(2/c))^A)`. This is the statement of the frozen root
  `RestrictedAPInverse.uk_inverse_quasipoly` (same shape), with the structure theorem as hypothesis.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section

variable (p : ℕ) [Fact p.Prime]

lemma gowersNorm_le_one' {n : ℕ} (k : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    gowersNorm k f ≤ 1 := by
  unfold gowersNorm
  refine Real.rpow_le_one (norm_nonneg _) ?_ (by positivity)
  have := corr_norm_le_one p k f hf (fun _ => 0)
  simpa [ep_zero, gowersCubeAvg_eq_expect_mderIter] using this

open Classical in
/-- **`GM.UkInverseTheorem`, induction step** ([GM] L4247-L4283), conditional on `hSTR : StrFmultStmt p (m + 1)` (the structure
theorem at `k - 2 = m + 1` variables, used only for the global multiaffine map claim), `k = m + 3 ≤ p`: there are
`C > 0`, `A ≥ 1` (depending on `p` and `m` and the constants of the structure theorem) such that `δ ≤ ‖f‖_{U^{m+3}}` gives a
polynomial `g` of degree `≤ m + 2` with `exp(-C (log(2/δ))^A) ≤ ‖f ω^{g}‖_{U^{m+2}}`. -/
theorem induction_step_of_structure (m : ℕ) (hp : m + 2 < p) (hSTR : StrFmultStmt p (m + 1)) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ gowersNorm (m + 3) f →
        ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ m + 2 ∧
          qpLower C A δ ≤ gowersNorm (m + 2) (fun x => f x * ep p (MvPolynomial.eval x g)) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hF⟩ := freiman_multihom_on_dense_set p m
  obtain ⟨C₂, A₂, hC₂, hA₂, hM⟩ := global_multiaffine_map_of_structure p m hSTR
  obtain ⟨Cs, As, hCs, hAs, hSym⟩ := symmetrize m
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  set N : ℕ := 2 ^ (m + 2) with hN
  set d1 : ℝ → ℝ := fun δ => δ ^ (2 ^ (m + 3)) / 2 with hd1
  set d2 : ℝ → ℝ := fun δ => δ ^ (2 ^ (m + 2)) / 2 with hd2
  set q₁ : ℝ → ℝ := fun δ => qpLower C₁ A₁ (d1 δ * d2 δ) with hq₁
  set q₂ : ℝ → ℝ := fun δ => qpLower C₂ A₂ (q₁ δ) with hq₂
  set q₃ : ℝ → ℝ := fun δ => q₂ δ * d2 δ ^ 2 with hq₃
  set q₄ : ℝ → ℝ := fun δ => q₃ δ ^ N with hq₄
  set As' : ℝ := max As 1 with hAs'
  set Cp : ℝ := 2 * N * Real.log p * Cs * Real.log 2 ^ (As - As') with hCp
  set q₅ : ℝ → ℝ := fun δ => q₄ δ ^ N * qpLower Cp As' (q₄ δ) with hq₅
  -- positivity and range facts
  have hd1pos : ∀ δ : ℝ, 0 < δ → 0 < d1 δ := fun δ h => by simp only [hd1]; positivity
  have hd2pos : ∀ δ : ℝ, 0 < δ → 0 < d2 δ := fun δ h => by simp only [hd2]; positivity
  have hd1le : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → d1 δ ≤ 1 := fun δ h h1 => by
    simp only [hd1]
    have := pow_le_one₀ h.le h1 (n := 2 ^ (m + 3))
    linarith
  have hd2le : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → d2 δ ≤ 1 := fun δ h h1 => by
    simp only [hd2]
    have := pow_le_one₀ h.le h1 (n := 2 ^ (m + 2))
    linarith
  have hq₁pos : ∀ δ : ℝ, 0 < qpLower C₁ A₁ δ := fun δ => qpLower_pos _ _ _
  -- QLB
  have Qd1 : QLB d1 := (QLB.id.pow (2 ^ (m + 3))).mul (QLB.const (1 / 2) (by norm_num)) |>.mono
    fun δ _ _ => le_of_eq (by simp only [hd1]; ring)
  have Qd2 : QLB d2 := (QLB.id.pow (2 ^ (m + 2))).mul (QLB.const (1 / 2) (by norm_num)) |>.mono
    fun δ _ _ => le_of_eq (by simp only [hd2]; ring)
  have Qd12 : QLB (fun δ => d1 δ * d2 δ) := Qd1.mul Qd2
  have R12 : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < d1 δ * d2 δ ∧ d1 δ * d2 δ ≤ 1 := fun δ h h1 =>
    ⟨mul_pos (hd1pos δ h) (hd2pos δ h), by
      have := hd1le δ h h1; have := hd2le δ h h1; have := hd1pos δ h; have := hd2pos δ h; nlinarith⟩
  have Q₁ : QLB q₁ := (QLB.qp C₁ A₁ hC₁.le hA₁).comp Qd12 R12
  have R₁ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < q₁ δ ∧ q₁ δ ≤ 1 := fun δ h h1 =>
    ⟨qpLower_pos _ _ _, qpLower_le_one hC₁.le (R12 δ h h1).1 (R12 δ h h1).2⟩
  have Q₂ : QLB q₂ :=
    ((QLB.qp (C₂ * Real.log 2 ^ (A₂ - max A₂ 1)) (max A₂ 1) (by positivity) (le_max_right _ _)).comp Q₁ R₁).mono
      fun δ h h1 => qpLower_le_of_exponent_le hC₂.le (le_max_left _ _) (R₁ δ h h1).1 (R₁ δ h h1).2
  have R₂ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < q₂ δ ∧ q₂ δ ≤ 1 := fun δ h h1 =>
    ⟨qpLower_pos _ _ _, qpLower_le_one hC₂.le (R₁ δ h h1).1 (R₁ δ h h1).2⟩
  have Q₃ : QLB q₃ := Q₂.mul (Qd2.pow 2)
  have R₃ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < q₃ δ ∧ q₃ δ ≤ 1 := fun δ h h1 =>
    ⟨mul_pos (R₂ δ h h1).1 (pow_pos (hd2pos δ h) 2), by
      have := (R₂ δ h h1).2; have := pow_le_one₀ (hd2pos δ h).le (hd2le δ h h1) (n := 2)
      have := (R₂ δ h h1).1; have := pow_pos (hd2pos δ h) 2; nlinarith⟩
  have Q₄ : QLB q₄ := Q₃.pow N
  have R₄ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < q₄ δ ∧ q₄ δ ≤ 1 := fun δ h h1 =>
    ⟨pow_pos (R₃ δ h h1).1 N, pow_le_one₀ (R₃ δ h h1).1.le (R₃ δ h h1).2⟩
  have hCp0 : 0 ≤ Cp := by positivity
  have hAs'1 : 1 ≤ As' := le_max_right _ _
  have Q₅ : QLB q₅ := (Q₄.pow N).mul ((QLB.qp Cp As' hCp0 hAs'1).comp Q₄ R₄)
  obtain ⟨C, A, hC, hA, hq⟩ := Q₅
  refine ⟨C + 1, A, by linarith, hA, fun n f hf δ hδ hnorm => ?_⟩
  have hδ1 : δ ≤ 1 := hnorm.trans (gowersNorm_le_one' p _ f hf)
  have hqC : qpLower (C + 1) A δ ≤ qpLower C A δ := qpLower_anti (by linarith) hδ hδ1
  -- (a) Fourier reduction
  obtain ⟨hr1, hr2, hr3⟩ := fourier_reduction p (m + 1) f hf δ hδ.le hnorm
  have hred := hr1.trans (hr2.le.trans hr3)
  -- (b) the dense set
  obtain ⟨φ, A₀, -, hA₀card, hA₀bd⟩ := dense_set_A p (m + 1) f hf δ hδ hred
  -- (c) Freiman multihomomorphism on a dense subset
  obtain ⟨A'', hA''sub, hFre, hA''card⟩ := hF n f hf (d1 δ) (d2 δ) (hd1pos δ hδ) (hd2pos δ hδ) A₀ φ hA₀card hA₀bd
  -- (d) the structure theorem
  obtain ⟨Φ, hΦ, A', hA'sub, hA'card, hA'bd⟩ := hM n f (d2 δ) (q₁ δ) A'' φ (qpLower_pos _ _ _) hA''card hFre
    (fun a ha => hA₀bd a (hA''sub ha))
  -- (e) correlation with the multiaffine phase
  obtain ⟨hid, hδ₂⟩ := correlation_with_multiaffine_phase p m f δ (q₂ δ) Φ hΦ A' hA'card
    (fun a ha => (hA'bd a ha).2) hδ.le
  set δ₂ : ℝ := 𝔼 a' : Fin (m + 1) → (Fin n → ZMod p), ‖fourierCoeff p (mderIter (m + 1) a' f) (Φ a')‖ ^ 2 with hδ₂def
  have hδ₂0 : 0 ≤ δ₂ := Finset.expect_nonneg fun a _ => sq_nonneg _
  have hq₃δ : q₃ δ ≤ δ₂ := hδ₂
  -- (f) splitting
  obtain ⟨hma, φml, φi, hφml, hφi, hsplit⟩ := split_multilinear_part p m Φ hΦ
    (fun a : Fin (m + 2) → (Fin n → ZMod p) => -(Φ (Fin.init a) ⬝ᵥ a (Fin.last (m + 1)))) (fun a => rfl)
  have hφmladd : ∀ i x a b, φml (Function.update x i (a + b)) = φml (Function.update x i a) + φml (Function.update x i b) :=
    fun i x a b => hφml.2 i (Finset.mem_univ i) x a b
  have hcorr_g : δ₂ ≤ ‖𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
      mderIter (m + 2) a f x * ep p (φml a + ∑ i, φi i a)‖ := by
    have e2 : (𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
        mderIter (m + 2) a f x * ep p (φml a + ∑ i, φi i a)) =
        𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
          mderIter (m + 2) a f x * ep p (-(Φ (Fin.init a) ⬝ᵥ a (Fin.last (m + 1)))) := by
      refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun x _ => ?_
      rw [← hsplit a]
    rw [e2, hid, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ₂0]
  -- (g) discard the lower-order parts
  obtain ⟨hg1, hg2⟩ := discard_lower_order_parts p (m + 1) f hf φml hφmladd φi (fun i a v => (hφi i).2 a v) δ₂ hδ₂0 hcorr_g
  have hc0 : 0 < δ₂ ^ (2 ^ (m + 2)) := pow_pos (lt_of_lt_of_le (R₃ δ hδ hδ1).1 hq₃δ) _
  have hcorr_c : δ₂ ^ (2 ^ (m + 2)) ≤ ‖𝔼 a : Fin (m + 2) → (Fin n → ZMod p), 𝔼 x : (Fin n → ZMod p),
      mderIter (m + 2) a f x * ep p (φml a)‖ := by
    rw [← hg2, Complex.norm_real]
    exact hg1.trans (le_abs_self _)
  -- (h) symmetrize
  obtain ⟨σ, hσ, hsymσ, R, hR, hrank⟩ := hSym p hp n f hf φml hφml _ hc0 hcorr_c
  -- (i) discard the rank part
  have hdisc := discard_rank_part p m f hf φml σ hσ _ hc0 hcorr_c R hrank
  -- (j) polarization and twist
  obtain ⟨g, hg, hgow⟩ := twist_gowers_bound p m hp f hf σ hσ hsymσ _ hdisc
  refine ⟨g, hg, hqC.trans ((hq δ hδ hδ1).trans (le_trans ?_ hgow))⟩
  -- the final comparison `q₅ δ ≤ (c / p^{2R})^N`
  have hq4pos : 0 < q₄ δ := (R₄ δ hδ hδ1).1
  have hq41 : q₄ δ ≤ 1 := (R₄ δ hδ hδ1).2
  have hc_ge : q₄ δ ≤ δ₂ ^ N := pow_le_pow_left₀ (R₃ δ hδ hδ1).1.le hq₃δ N
  have hc1 : δ₂ ^ N ≤ 1 := hcorr_c.trans (corr_norm_le_one p (m + 2) f hf φml)
  have hcpos : 0 < δ₂ ^ N := hq4pos.trans_le hc_ge
  have hlog_le : Real.log (2 / δ₂ ^ N) ≤ Real.log (2 / q₄ δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hq4pos hc_ge)
  have hlog0 : 0 ≤ Real.log (2 / δ₂ ^ N) := (log_two_div_pos hcpos hc1).le
  have hRle : (R : ℝ) ≤ Cs * Real.log (2 / q₄ δ) ^ As :=
    hR.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog0 hlog_le hAs.le) hCs.le)
  have hpR : (1 : ℝ) / ((p : ℝ) ^ (2 * R)) ^ N = Real.exp (-(2 * N * Real.log p * R)) := by
    have hp0 : (0 : ℝ) < p := by linarith
    have : ((p : ℝ) ^ (2 * R)) ^ N = Real.exp (2 * N * Real.log p * R) := by
      have key : ∀ k : ℕ, (p : ℝ) ^ k = Real.exp (k * Real.log p) := fun k => by
        rw [Real.exp_natCast_mul, Real.exp_log hp0]
      rw [← pow_mul, key]
      congr 1
      push_cast
      ring
    rw [this, one_div, ← Real.exp_neg]
  have hB : qpLower Cp As' (q₄ δ) ≤ 1 / ((p : ℝ) ^ (2 * R)) ^ N := by
    have h1 : qpLower Cp As' (q₄ δ) ≤ qpLower (2 * N * Real.log p * Cs) As (q₄ δ) :=
      qpLower_le_of_exponent_le (by positivity) (le_max_left _ _) hq4pos hq41
    refine h1.trans ?_
    rw [hpR]
    unfold qpLower
    apply Real.exp_le_exp.2
    have : (2 * N * Real.log p * Cs) * Real.log (2 / q₄ δ) ^ As ≥ 2 * N * Real.log p * R := by
      have h2 : 0 ≤ (2 * N * Real.log p : ℝ) := by positivity
      calc (2 * N * Real.log p * Cs) * Real.log (2 / q₄ δ) ^ As
          = (2 * N * Real.log p) * (Cs * Real.log (2 / q₄ δ) ^ As) := by ring
        _ ≥ (2 * N * Real.log p) * R := mul_le_mul_of_nonneg_left hRle h2
    linarith
  have hA' : q₄ δ ^ N ≤ (δ₂ ^ N) ^ N := pow_le_pow_left₀ hq4pos.le hc_ge N
  have hpowpos : (0 : ℝ) < ((p : ℝ) ^ (2 * R)) ^ N := by positivity
  calc q₅ δ = q₄ δ ^ N * qpLower Cp As' (q₄ δ) := rfl
    _ ≤ (δ₂ ^ N) ^ N * (1 / ((p : ℝ) ^ (2 * R)) ^ N) :=
        mul_le_mul hA' hB (qpLower_pos _ _ _).le (by positivity)
    _ = (δ₂ ^ N / (p : ℝ) ^ (2 * R)) ^ N := by rw [div_pow]; ring

/-- **`GM.UkInverseTheorem`, conditional on the structure theorem** ([GM] L4126-L4283 with [Mil26] Theorem 4 as the structure
input): if `StrFmultStmt p j` holds for `1 ≤ j ≤ k - 2` then for `1 ≤ k ≤ p` there are `C > 0`, `A ≥ 1` (depending on `p`, `k` and
the structure theorem) such that every `1`-bounded `f : 𝔽_pⁿ → ℂ` with `‖f‖_{U^k} ≥ c > 0` has a polynomial `g` of degree `≤ k - 1`
with `|𝔼 f ω^g| ≥ exp(-C (log(2/c))^A)`. The printed `=` is read `≥`; the bound `(exp^{(O(1))}(O(δ^{-1})))^{-1}` of [GM] becomes the
quasipolynomial bound `qpLower` because the structure theorem hypothesis is the quasipolynomial `Mil26.strFmult`;
`k = 1, 2` are the bridges `root_k1`, `root_k2`. Same shape as the frozen root `uk_inverse_quasipoly`. -/
theorem uk_inverse_of_structure (k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (hSTR : ∀ j, 1 ≤ j → j + 2 ≤ k → StrFmultStmt p j) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ c : ℝ, 0 < c → c ≤ gowersNorm k f →
          ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ k - 1 ∧
            Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · interval_cases k
      · exact root_k1 p le_rfl hkp
      · exact root_k2 p (by norm_num) hkp
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      obtain ⟨C', A', hC', hA', hIH⟩ := ih (m + 2) (by omega) (by omega) (by omega)
        (fun j hj1 hj2 => hSTR j hj1 (by omega))
      obtain ⟨C, A, hC, hA, hstep⟩ := induction_step_of_structure p m (by omega) (hSTR (m + 1) (by omega) (by omega))
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨C' * (C + Real.log 2 ^ (1 - A)) ^ A', A' * A, by positivity, by nlinarith, ?_⟩
      intro n f hf c hc hcn
      have hc1 : c ≤ 1 := hcn.trans (gowersNorm_le_one' p _ f hf)
      obtain ⟨g, hg, hgow⟩ := hstep n f hf c hc hcn
      have hf' : ∀ x, ‖f x * ep p (MvPolynomial.eval x g)‖ ≤ 1 := fun x => by
        rw [norm_mul, norm_ep, mul_one]; exact hf x
      have hq0 : 0 < qpLower C A c := qpLower_pos _ _ _
      obtain ⟨g', hg', hlow⟩ := hIH n (fun x => f x * ep p (MvPolynomial.eval x g)) hf' _ hq0 hgow
      refine ⟨g + g', ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_add g g').trans (max_le ?_ ?_) <;> omega
      · have hcomp := qpLower_comp (C := C') (A := A') (C' := C) (A' := A) hC'.le (by linarith) hC.le
          (by linarith) hc hc1
        have e : (𝔼 x, f x * ep p (MvPolynomial.eval x (g + g'))) =
            𝔼 x, (f x * ep p (MvPolynomial.eval x g)) * ep p (MvPolynomial.eval x g') := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [map_add, ep_add]; ring
        rw [e]
        refine le_trans ?_ hlow
        exact hcomp

end

end GM
end RestrictedAPInverse
