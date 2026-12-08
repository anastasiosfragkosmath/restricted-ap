module

public import RestrictedAPInverse.Mil26F.StrFmultAssemblyPhase2
public import RestrictedAPInverse.Mil26F.StrFmultAssemblyInduction
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombine
public import RestrictedAPInverse.Mil26F.StrFmultFinalTranslate
public import RestrictedAPInverse.Mil26F.StrFmultFinalClose
public import RestrictedAPInverse.Mil26E.LinSysVanishSys

/-!
# [Mil26] Theorem 4: the induction step with Phases 3 and 4 as explicit hypotheses

The induction step in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L1997-L2030), conditional on Phase 3
(from `multbogstep`) and Phase 4 (from `phase4mainres`).

`Phase3Stmt` and `Phase4Stmt` are CONDITIONAL HELPERS under internal names, not source statements.  Each is stated as
an implication whose conclusion is exactly what the final step consumes (`combine_equalities`):

* `Phase3Stmt p k`: under the induction hypothesis there are `d_bog = dd ≥ 1`, a Phase 2 range `D₂` and `ε_bog = ε ∈ (0, 1]`
  such that, for the system of varieties produced by `apply_phase2` for `(D₂, ε)` (with the constants `K₂, A₂` of its
  codimension bound), the PetEqn3 data (for `dd`) exist: `s`, `c₃`, `X₃`, `φ3` (a system of MM-`s`-maps with homogeneous
  domains) with `PetEqn3 dd c₃ s U φ1 φ3 x` for `x ∈ X₃`, `s ≤ qpUpper K₃ A₃ c`, `qpLower K₃ A₃ c ≤ c₃`, and at least
  `qpLower K₃ A₃ c |G_0|³` additive quadruples of `X₃` variety-respected in `φ3` (the latter is not consumed by
  `combine_equalities` but by Phase 4).  Repair of the printed argument: the respectedness range `D₂` is chosen separately from `dd`,
  because `PetEqn3 dd` involves tuples of length `2 dd = 2^T` while the first round of `inductivemlbogstep` needs
  respectedness for `d` up to `2^{T+1} = 4 dd`.  In addition, the
  output also carries the shape of the printed conclusion of `multbogstep` (L1432-L1436), a multilinear variety `W`
  independent of `x` and a linear system `α` (`Mil26E.LinSys`) on `G_0` with the domain of `φ3 x` equal to `W ∩ V_x` for every
  `x` and `s = r₃ + r₃`, because every step of Phase 4 (weak transitivity, `lin_sys_vanishing`, `linsystextns`) needs it.
  Moreover, the subspace `U` of the Phase 1 output has codimension at most
  `qpUpper K₁ A₁ c` (a hypothesis; without it `U = {0}` satisfies the hypotheses and the quadruple count of the conclusion
  fails); at the call site it is `finrank (G_0/U) ≤ r ≤ qpUpper K' A' c` from `apply_phase1`.
* `Phase4Stmt p k`: from the Phase 3 data (without PetEqn3; with `W`, `α`, `s = r₃ + r₃` and the domains `W ∩ V_x`) the
  PetEqn4 data exist: `s₄`, the homogeneous mixed-linear `β` on
  `G_{[0,k]}`, `Ψ` affine in direction 0 (`AffineDir0 β.zeroSet Ψ`) and multilinear in the directions `[k]` on `{β = 0}`, with
  `PetEqn4` for every `x` with `(x, 0) ∈ β.subZeroSet {0}`.

`strFmult_step_of_phases` is the induction step `StrFmultStmt p (k + 1)` from the induction hypothesis, `apply_phase1`,
`apply_phase2`, `h3`, `h4`, `combine_equalities`, `translate_average`, `multilinearize_close`; the shapes compose with
`n = m + 1`, `m + 1 = 16 (2 dd) 4`.  The constants of the four phases are unified by `QPDom` (`qpDom_join`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Dom

/-- `(K', A')` dominates `(K, A)`: for `0 < c ≤ 1`, `qpUpper K A c ≤ qpUpper K' A' c` and `qpLower K' A' c ≤ qpLower K A c`. -/
def QPDom (K A K' A' : ℝ) : Prop :=
  0 ≤ K' ∧ 0 ≤ A' ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
    qpUpper K A c ≤ qpUpper K' A' c ∧ qpLower K' A' c ≤ qpLower K A c

lemma QPDom.trans {K A K' A' K'' A'' : ℝ} (h : QPDom K A K' A') (h' : QPDom K' A' K'' A'') : QPDom K A K'' A'' :=
  ⟨h'.1, h'.2.1, fun c hc hc1 => ⟨(h.2.2 c hc hc1).1.trans (h'.2.2 c hc hc1).1,
    (h'.2.2 c hc hc1).2.trans (h.2.2 c hc hc1).2⟩⟩

lemma qpDom_join {K1 A1 K2 A2 : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    ∃ K : ℝ, QPDom K1 A1 K (A1 + A2) ∧ QPDom K2 A2 K (A1 + A2) := by
  set l1 : ℝ := Real.log 2 ^ (A1 - (A1 + A2)) with hl1
  set l2 : ℝ := Real.log 2 ^ (A2 - (A1 + A2)) with hl2
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h1 : 0 ≤ l1 := Real.rpow_nonneg hlog _
  have h2 : 0 ≤ l2 := Real.rpow_nonneg hlog _
  have hk1 : 0 ≤ K1 * l1 := mul_nonneg hK1 h1
  have hk2 : 0 ≤ K2 * l2 := mul_nonneg hK2 h2
  refine ⟨K1 * l1 + K2 * l2, ⟨by linarith, by linarith, fun c hc hc1 => ⟨?_, ?_⟩⟩,
    ⟨by linarith, by linarith, fun c hc hc1 => ⟨?_, ?_⟩⟩⟩
  · exact (qpUpper_le_of_exponent_le hK1 (by linarith : A1 ≤ A1 + A2) hc hc1).trans (qpUpper_mono (by linarith) hc hc1)
  · exact (qpLower_anti (C := K1 * l1) (by linarith) hc hc1).trans
      (qpLower_le_of_exponent_le hK1 (by linarith : A1 ≤ A1 + A2) hc hc1)
  · exact (qpUpper_le_of_exponent_le hK2 (by linarith : A2 ≤ A1 + A2) hc hc1).trans (qpUpper_mono (by linarith) hc hc1)
  · exact (qpLower_anti (C := K2 * l2) (by linarith) hc hc1).trans
      (qpLower_le_of_exponent_le hK2 (by linarith : A2 ≤ A1 + A2) hc hc1)

end Dom

section Holes

open Classical in
/-- **Conditional helper (not a source theorem): Phase 3** (the application of Phase 3, [Mil26] L2007-L2011).  From the
output of `apply_phase2` for the range `D₂` (the system `V` of MM-`r₂`-maps on `U` extending `φ1`, with `r₂ ≤ qpUpper K₂ A₂ c`
and for all `d ≤ D₂` at most `ε` times the additive `2d`-tuples of `U` not variety-respected, and at least
`(1 - ε)|U|^{2d-1}` respected for `1 ≤ d ≤ D₂`) the PetEqn3 data (for `dd`) exist.  See the module docstring.  The range `D₂`
is chosen by the statement, separately from `dd` (a repair of the printed argument). -/
def Phase3Stmt (p : ℕ) [Fact p.Prime] (k : ℕ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) →
  ∃ (dd D₂ : ℕ) (ε : ℝ), 1 ≤ dd ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ K₁ A₁ K₂ A₂ : ℝ, 0 ≤ K₁ → 0 ≤ A₁ → 0 ≤ K₂ → 0 ≤ A₂ → ∃ K₃ A₃ : ℝ, 0 ≤ K₃ ∧ 0 ≤ A₃ ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (c : ℝ), 0 < c → c ≤ 1 →
        ∀ (U : Submodule (ZMod p) (G 0)) (φ1 : G 0 → (∀ i : Fin k, G i.succ) → H),
        (Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) ≤ qpUpper K₁ A₁ c →
        (∀ x ∈ U, IsMultilinearOn Set.univ (φ1 x)) →
        ∀ (r₂ : ℕ) (V : U → MMMap p (fun i : Fin k => G i.succ) H r₂),
        (∀ x, (V x).dom.IsHomogeneous) → (∀ x, (V x).toFun = φ1 x) → (r₂ : ℝ) ≤ qpUpper K₂ A₂ c →
        (∀ d : ℕ, d ≤ D₂ →
          ((Finset.univ.filter fun q : Fin (2 * d) → U => IsAdditiveTuple q ∧ ¬ IsVarietyRespected V q).card : ℝ) ≤
            ε * (Finset.univ.filter fun q : Fin (2 * d) → U => IsAdditiveTuple q).card) →
        (∀ d : ℕ, 1 ≤ d → d ≤ D₂ →
          (1 - ε) * (Fintype.card U : ℝ) ^ (2 * d - 1) ≤
            ((Finset.univ.filter fun q : Fin (2 * d) → U => IsAdditiveTuple q ∧ IsVarietyRespected V q).card : ℝ)) →
        ∃ (s : ℕ) (c₃ : ℝ) (X₃ : Finset (G 0)) (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s)
          (r₃ : ℕ) (W : MixedLinearMap p (fun i : Fin k => G i.succ) r₃)
          (α : Mil26E.LinSys p (G 0) (fun i : Fin k => G i.succ) r₃),
          (s : ℝ) ≤ qpUpper K₃ A₃ c ∧ qpLower K₃ A₃ c ≤ c₃ ∧ (∀ x ∈ X₃, (φ3 x).dom.IsHomogeneous) ∧
          (∀ x ∈ X₃, PetEqn3 dd c₃ (s : ℝ) U φ1 φ3 x) ∧
          qpLower K₃ A₃ c * (Fintype.card (G 0) : ℝ) ^ 3 ≤
            ((Finset.univ.filter fun q : Fin 4 → G 0 => (∀ i, q i ∈ X₃) ∧ IsAdditiveTuple q ∧
              IsVarietyRespected φ3 q).card : ℝ) ∧
          s = r₃ + r₃ ∧ W.IsHomogeneous ∧ ∀ x, (φ3 x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x

open Classical in
/-- **Conditional helper (not a source theorem): Phase 4** (the application of Phase 4, [Mil26] L2013-L2016).  From the
Phase 3 data (`s`, `c₃`, `X₃`, `φ3` with the bounds and the count of variety-respected quadruples) the PetEqn4 data exist,
in the form `combine_equalities` takes them. -/
def Phase4Stmt (p : ℕ) [Fact p.Prime] (k : ℕ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) →
  ∀ K₃ A₃ : ℝ, 0 ≤ K₃ → 0 ≤ A₃ → ∃ K₄ A₄ : ℝ, 0 ≤ K₄ ∧ 0 ≤ A₄ ∧
    ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
      (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (c : ℝ), 0 < c → c ≤ 1 →
      ∀ (s : ℕ) (c₃ : ℝ) (X₃ : Finset (G 0)) (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s),
      (s : ℝ) ≤ qpUpper K₃ A₃ c → qpLower K₃ A₃ c ≤ c₃ → (∀ x ∈ X₃, (φ3 x).dom.IsHomogeneous) →
      qpLower K₃ A₃ c * (Fintype.card (G 0) : ℝ) ^ 3 ≤
        ((Finset.univ.filter fun q : Fin 4 → G 0 => (∀ i, q i ∈ X₃) ∧ IsAdditiveTuple q ∧
          IsVarietyRespected φ3 q).card : ℝ) →
      ∀ (r₃ : ℕ) (W : MixedLinearMap p (fun i : Fin k => G i.succ) r₃)
        (α : Mil26E.LinSys p (G 0) (fun i : Fin k => G i.succ) r₃),
      s = r₃ + r₃ → W.IsHomogeneous → (∀ x, (φ3 x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
      ∃ (s₄ : ℕ) (β : MixedLinearMap p G s₄) (Ψ : (∀ i, G i) → H),
        β.IsHomogeneous ∧ (s₄ : ℝ) ≤ qpUpper K₄ A₄ c ∧ CombineGlobal.AffineDir0 β.zeroSet Ψ ∧
        IsMultilinearOnCoords {i | i ≠ 0} β.zeroSet Ψ ∧
        ∀ x : G 0, (Fin.cons x 0 : ∀ i, G i) ∈ β.subZeroSet ({0} : Finset (Fin (k + 1))) →
          PetEqn4 (s₄ : ℝ) β Ψ X₃ φ3 x

end Holes

open Classical in
/-- **The induction step of Theorem 4** ([Mil26] L1997-L2030), conditional on the
helpers `Phase3Stmt` and `Phase4Stmt`: `StrFmultStmt p (k + 1)` from the induction hypothesis. -/
theorem strFmult_step_of_phases (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (h3 : Phase3Stmt p k)
    (h4 : Phase4Stmt p k) (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) : GM.StrFmultStmt p (k + 1) := by
  obtain ⟨C₁, e₁, K₁, A₁, K', A', hC₁, he₁, hK₁, hA₁, hK', hA', H1⟩ := apply_phase1 p k hk hIH
  obtain ⟨dd, D₂, ε, hdd, hε0, hε1, H3⟩ := h3 hIH
  obtain ⟨A₀, hA₀, H2a⟩ := apply_phase2 k D₂ hk
  obtain ⟨K₂, hK₂, H2⟩ := H2a p K' A' hK' hA' ε hε0 hε1
  obtain ⟨K₃, A₃, hK₃, hA₃, H3'⟩ := H3 K' A' K₂ (A' * A₀) hK' hA' hK₂ (mul_nonneg hA' hA₀.le)
  obtain ⟨K₄, A₄, hK₄, hA₄, H4'⟩ := h4 hIH K₃ A₃ hK₃ hA₃
  -- common constants for the combination
  obtain ⟨Ka, d1, d2⟩ := qpDom_join hK' hK₃ hA' hA₃
  obtain ⟨K, d3, d4⟩ := qpDom_join d1.1 hK₄ d1.2.1 hA₄
  have dK' : QPDom K' A' K (A' + A₃ + A₄) := d1.trans d3
  have dK₃ : QPDom K₃ A₃ K (A' + A₃ + A₄) := d2.trans d3
  have dK₄ : QPDom K₄ A₄ K (A' + A₃ + A₄) := d4
  set A : ℝ := A' + A₃ + A₄ with hAdef
  obtain ⟨Cc, ec, hCc, hec, Hc⟩ := combine_equalities p k hk dd hdd K A dK'.1 dK'.2.1
  obtain ⟨C₃, e₃, hC₃, he₃, Hm⟩ := multilinearize_close p k hIH
  obtain ⟨Cu, d5, d6⟩ := qpDom_join hCc.le hC₁.le hec.le he₁.le
  have hCu : 0 ≤ Cu := d5.1
  have heu : 0 < ec + e₁ := by linarith
  set eu : ℝ := ec + e₁ with heudef
  refine ⟨C₃ * (Cu + Cu + Cu + Real.log 2 ^ (1 - eu)) ^ e₃, e₃ * eu, ?_, mul_pos he₃ heu, ?_⟩
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < Cu + Cu + Cu + Real.log 2 ^ (1 - eu) := by
      have := Real.rpow_pos_of_pos hl (1 - eu)
      linarith
    positivity
  intro G _ _ _ H _ _ _ S c hc hdens φ hφ
  have hc1 : c ≤ 1 := by
    have h1 : c * (Fintype.card (∀ i, G i) : ℝ) ≤ Fintype.card (∀ i, G i) :=
      le_trans hdens (by exact_mod_cast Finset.card_le_univ S)
    have h2 : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    by_contra hcon
    push Not at hcon
    nlinarith
  -- Phase 1
  obtain ⟨X, φx, t, ψ, Y, hψ, hφx, ⟨Q, hQ, hQq⟩, hY, r, hr0, -, hrK', U, hU, φ1, hφ1m, hresp, hcount⟩ :=
    H1 G H S c hc hdens φ hφ
  -- Phase 2
  obtain ⟨r₂, hr₂, V, hVh, hVf, hVbad, hVcnt⟩ :=
    H2 (fun i : Fin k => G i.succ) H c hc hc1 r hr0 hrK' U φ1 hφ1m hresp
  -- Phase 3
  obtain ⟨s, c₃, X₃, φ3, r₃, W, α, hs, hc₃, hdom, hq3, hquad, hsr, hW, hWα⟩ :=
    H3' G H c hc hc1 U φ1 (hU.trans hrK') hφ1m r₂ V hVh hVf hr₂ hVbad hVcnt
  -- Phase 4
  obtain ⟨s₄, β, Ψ, hβ, hs₄, hAff, hMul, hq4⟩ :=
    H4' G H c hc hc1 s c₃ X₃ φ3 hs hc₃ hdom hquad r₃ W α hsr hW hWα
  -- combine the equalities
  set m : ℕ := 16 * (2 * dd) * 4 - 1 with hm
  have hn : m + 1 = 16 * (2 * dd) * 4 := by omega
  obtain ⟨Ψ', hΨ', 𝒜, δ, hδ, hδpos, hX𝒜, hcard, hz⟩ :=
    Hc G H c hc hc1 X φx hφx r U φ1 hr0 ((hrK'.trans (dK'.2.2 c hc hc1).1)) hU hφ1m hcount s c₃ X₃ φ3
      (hs.trans (dK₃.2.2 c hc hc1).1) ((dK₃.2.2 c hc hc1).2.trans hc₃) hdom hq3 s₄ β Ψ hβ
      (hs₄.trans (dK₄.2.2 c hc hc1).1) hAff hMul hq4 (m + 1) hn
  -- translate and average
  have hc₀ : 0 < qpLower C₁ e₁ c := qpLower_pos _ _ _
  obtain ⟨xs, b, T, hxs, hml, hTcard, hT⟩ :=
    translate_average S φ X φx t ψ Y (qpLower C₁ e₁ c) hc₀ hφx hY Ψ' 𝒜 δ hδpos hX𝒜 hcard hz
  -- the density of `T`
  set q : ℝ := qpLower Cu eu c with hq
  have hqpos : 0 < q := qpLower_pos _ _ _
  have hδq : q ≤ δ := (d5.2.2 c hc hc1).2.trans hδ
  have hc₀q : q ≤ qpLower C₁ e₁ c := (d6.2.2 c hc hc1).2
  have hδ' : q * q * q ≤ δ ^ 2 * qpLower C₁ e₁ c := by
    have h1 : q * q ≤ δ ^ 2 := by nlinarith
    exact mul_le_mul h1 hc₀q hqpos.le (by positivity)
  have hqq : q * q * q = qpLower (Cu + Cu + Cu) eu c := by
    rw [hq, qpLower_mul, qpLower_mul]
  have hδ'pos : 0 < δ ^ 2 * qpLower C₁ e₁ c := by positivity
  have hN0 : (0 : ℝ) < Fintype.card (G 0) := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (∀ i : Fin k, G i.succ) := by exact_mod_cast Fintype.card_pos
  have hδ'1 : δ ^ 2 * qpLower C₁ e₁ c ≤ 1 := by
    have h1 : (T.card : ℝ) ≤ Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) := by
      have := Finset.card_le_univ T
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hN0 hN]
  obtain ⟨Φ, hΦ, hΦcard⟩ := Hm G H S φ hφ Ψ' ψ (fun y => -altMap φx xs y) φx (altSum xs) t b
    (δ ^ 2 * qpLower C₁ e₁ c) T hδ'pos hΨ' hψ hml hTcard (fun q hq => by
      obtain ⟨_, h2, h3⟩ := hT q hq
      exact ⟨h2, h3⟩)
  refine ⟨Φ, hΦ, ?_⟩
  have h1 : qpLower (C₃ * (Cu + Cu + Cu + Real.log 2 ^ (1 - eu)) ^ e₃) (e₃ * eu) c ≤
      qpLower C₃ e₃ (δ ^ 2 * qpLower C₁ e₁ c) := by
    refine (qpLower_comp hC₃.le he₃.le (by linarith : 0 ≤ Cu + Cu + Cu) heu.le hc hc1).trans ?_
    exact qpLower_mono_c hC₃.le he₃.le (qpLower_pos _ _ _) (by rw [← hqq]; exact hδ') hδ'1
  have hcardpos : (0 : ℝ) ≤ Fintype.card (∀ i, G i) := Nat.cast_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right h1 hcardpos) ?_
  convert hΦcard

end RestrictedAPInverse.Mil26F
