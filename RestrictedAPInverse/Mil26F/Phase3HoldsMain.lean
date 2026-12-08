module

public import RestrictedAPInverse.Mil26F.Phase3HoldsInit
public import RestrictedAPInverse.Mil26F.Phase3HoldsQp
public import RestrictedAPInverse.Mil26F.StrFmultAssemblyStep

/-!
# [Mil26] Phase 3: `Phase3Stmt` holds

Application of Phase 3 in the proof of [Mil26] Theorem 4 ([Mil26] L2007-L2011, from `multbogstep`, L1432-L1436, proof L1642-L1648).

`phase3Stmt_holds : ∀ p k, 1 ≤ k → Phase3Stmt p k`.  Choice of the parameters: `T = |{J ⊆ [k] : J ≠ ∅}| = 2^k - 1 = m + 1`
rounds, `dd = 2^m` (so that `2 dd = 2^T`), `D₂ = 2^(T+1)`, `ε = 1/(8 Lam T)` (`ε Lam T = 1/8`).  Given the Phase 2 output:

1. `initOut` (`Phase3HoldsInit.lean`) is the input stage `o₀` of `multbog_rounds_ext` (`MultBogIndexRounds.lean`), with
   `StageResp o₀ φ₁ univ ε (2^T)` from the respected-tuple counts of Phase 2 (`2 · 2^T ≤ D₂`);
2. the rounds give the systems `Φ t`, the sets `A t`, the domains `Dm t`, `ρ t ≤ Rb` and the hypothesis of the tree, and the
   final output `o'` with `V'` zero;
3. `multbog_tree_alt` (`MultBogAlt.lean`, with `mlTreeSetting`) gives for `a ∈ A T` at least `4^{-N}|U|^N` tuples `z`
   (`N = 2^T - 1`, `Fin (2^T)`) with `altSum z = a` and a variety `S ⊆ S'_a` of codimension `≤ N Rb` on which
   `Φ T a = ∑ (-1)^i φ₁(z i)` (`tree_input`);
4. `index_assemble` (`MultBogIndexAssemble.lean`): the pigeonhole on the index sets (`MultBogIndexForms.lean`), `W`, `α`, `φ₃`;
5. `Ph3Qp.consts` (`Phase3HoldsQp.lean`): the polylogarithmic bounds of `s`, `c₃` and of the number of quadruples
   (using `|U| ≥ p^{-codim}|G_0|`, `CombineAux.submodule_card_ge`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse RestrictedAPInverse.Mil26E

section Stage

variable {p k : ℕ} [Fact p.Prime] {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

open Classical in
/-- The first stage: the Phase 2 counts give `StageResp` for `initOut`. -/
lemma stageResp_init (U : Submodule (ZMod p) (G 0)) {r₂ : ℕ} (V : U → MMMap p (fun i : Fin k => G i.succ) H r₂)
    (hVh : ∀ x, (V x).dom.IsHomogeneous) {ε : ℝ} {D₂ T : ℕ} (hT : 2 * 2 ^ T ≤ D₂)
    (hgood : ∀ d : ℕ, 1 ≤ d → d ≤ D₂ →
      (1 - ε) * (Fintype.card U : ℝ) ^ (2 * d - 1) ≤
        ((Finset.univ.filter fun q : Fin (2 * d) → U => IsAdditiveTuple q ∧ IsVarietyRespected V q).card : ℝ)) :
    MultBogR.StageResp (initOut (fun x => (V x).dom) hVh) (fun x => (V x).toFun) Finset.univ ε (2 ^ T) := by
  intro d' h2 h3
  have := hgood d' (by omega) (by omega)
  refine this.trans (le_of_eq ?_)
  congr 2
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, implies_true]
  rw [resp_initOut_iff]
  rfl

open Classical in
/-- The tree count, in the form of the hypothesis of `MultBogIdx.index_assemble`. -/
lemma tree_input (U : Submodule (ZMod p) (G 0)) [Fintype U] {M R RV : ℕ}
    (o : MLBogOut p k M R RV U (fun i : Fin k => G i.succ)) (m Rb : ℕ)
    (Φ : ℕ → U → (∀ i : Fin k, G i.succ) → H) (A : ℕ → Finset U) (Dm : ℕ → U → Set (∀ i : Fin k, G i.succ))
    (ρ : ℕ → ℕ) (φ1 : G 0 → (∀ i : Fin k, G i.succ) → H) (hΦ0 : ∀ x, Φ 0 x = φ1 (x : G 0))
    (hDmn : ∀ a, Dm (m + 1) a = (o.Svar a).zeroSet) (hρ : ∀ t < m + 1, ρ t ≤ Rb)
    (hr : ∀ t < m + 1, ∀ a ∈ A (t + 1),
      2 * (Finset.univ.filter fun x => ¬ MultBog.GoodP (MultBog.MLVar p (fun i : Fin k => G i.succ)) (ρ t) (A t)
        (Φ t) (Φ (t + 1)) (Dm (t + 1)) a x).card < Fintype.card U) :
    ∀ a ∈ A (m + 1), ((1 : ℝ) / 4) ^ (2 ^ (m + 1) - 1) * (Fintype.card U : ℝ) ^ (2 ^ (m + 1) - 1) ≤
      ((Finset.univ.filter fun z : Fin (2 ^ (m + 1)) → U => altSum z = a ∧
        ∃ S, MultBog.MLVar p (fun i : Fin k => G i.succ) ((2 ^ (m + 1) - 1) * Rb) S ∧ S ⊆ (o.Svar a).zeroSet ∧
          ∀ w ∈ S, Φ (m + 1) a w =
            ∑ i : Fin (2 ^ (m + 1)), ((-1 : ℤ) ^ (i : ℕ)) • φ1 (z i : G 0) w).card : ℝ) := by
  intro a ha
  let Dm' : ℕ → U → Set (∀ i : Fin k, G i.succ) := fun t => match t with
    | 0 => fun _ => Set.univ
    | t + 1 => Dm (t + 1)
  have h := MultBog.multbog_tree_alt (MultBog.mlTreeSetting (p := p) (m + 1) Φ A Dm' (fun a => rfl) ρ)
    (R := Rb) hρ (fun t ht a ha => hr t ht a ha) a ha
  refine h.trans (Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  obtain ⟨-, h2, S, hS, hSD, hSe⟩ := hz
  refine ⟨h2, S, hS, fun w hw => ?_, fun w hw => ?_⟩
  · rw [← hDmn a]
    exact hSD hw
  · have := hSe w hw
    simp only [MultBog.mlTreeSetting] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [hΦ0]

end Stage

open Classical in
/-- **`Phase3Stmt` holds** (the application of Phase 3, [Mil26] L2007-L2011): see the module docstring. -/
theorem phase3Stmt_holds (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) : Phase3Stmt p k := by
  intro hIH
  have hk0 : 0 < k := hk
  obtain ⟨m, hm⟩ : ∃ m, ((Finset.univ : Finset (Finset (Fin k))).filter fun J => J.Nonempty).card = m + 1 := by
    have : 0 < ((Finset.univ : Finset (Finset (Fin k))).filter fun J => J.Nonempty).card :=
      Finset.card_pos.2 ⟨{⟨0, hk0⟩}, by simp⟩
    exact Nat.exists_eq_succ_of_ne_zero this.ne'
  have hLm1 : 1 ≤ MultBogR.Lam (m + 1) := MultBogR.one_le_Lam _
  set ε : ℝ := 1 / (8 * MultBogR.Lam (m + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; linarith
  have hεL : ε * MultBogR.Lam (m + 1) = 1 / 8 := by rw [hε]; field_simp
  obtain ⟨K, E, K', E', hK, hE, hK', hE', hR⟩ :=
    MultBogR.multbog_rounds_ext p k hk0 hIH (m + 1) ε hε0 hεL.le
  refine ⟨2 ^ m, 2 ^ (m + 1 + 1), ε, Nat.one_le_two_pow, hε0, hε1, ?_⟩
  intro K₁ A₁ K₂ A₂ hK₁ hA₁ hK₂ hA₂
  obtain ⟨K₃, A₃, hK₃, hA₃, hconst⟩ := Ph3Qp.consts p k (2 ^ (m + 1) - 1) (A₁ := A₁) hK hE hK' hE' hK₁ hK₂ hA₂
  refine ⟨K₃, A₃, hK₃, hA₃, ?_⟩
  intro G _ _ _ H _ _ _ c hc hc1 U φ1 hcodim hmultφ r₂ V hVh hVf hr₂ hbad hgood
  -- the first stage
  have hstage := stageResp_init U V hVh (T := m + 1) (D₂ := 2 ^ (m + 1 + 1)) (le_of_eq (by ring)) hgood
  have hmult0 : ∀ x ∈ (Finset.univ : Finset U),
      IsMultilinearOn ((initOut (p := p) (k := k) (fun x : U => (V x).dom) hVh).Svar x).zeroSet
        ((fun x : U => (V x).toFun) x) := by
    intro x _
    rw [zeroSet_svar_initOut]
    exact (V x).isMultilinearOn
  have hdown := isDownSet_initOut (p := p) (k := k) (fun x : U => (V x).dom) hVh
  have hn : ((initOut (p := p) (k := k) (fun x : U => (V x).dom) hVh).𝒟.filter fun J => J.Nonempty).card = m + 1 := hm
  obtain ⟨Φ, A, Dm, ρ, Rb, Mf, Rf, RVf, o', hΦ0, hA0, hDm0, hDmn, hρ, hr, hmult', hRf, hRb, hresp', hD0, hMb⟩ :=
    hR U (fun i : Fin k => G i.succ) H 0 0 r₂ _ hdown hn (fun x : U => (V x).toFun) Finset.univ hmult0 hstage
  -- `V'` is zero at the end
  have hV : ∀ x j w, (o'.V' x).comp j w = 0 := by
    intro x j w
    rcases o'.V'_adm x j with h | h
    · exfalso
      have hmem : (o'.V' x).supp j ∈ o'.𝒟.filter fun J => J.Nonempty :=
        Finset.mem_filter.2 ⟨o'.V'_dep x j, h⟩
      rw [Finset.card_eq_zero] at hD0
      rw [hD0] at hmem
      simp at hmem
    · exact h w
  -- the tree
  have htree := tree_input U o' m Rb Φ A Dm ρ φ1 (fun x => by rw [hΦ0]; exact hVf x) (fun a => hDmn a) hρ hr
  have hquad : (7 / 8 : ℝ) * (Fintype.card U : ℝ) ^ 3 ≤ ((Finset.univ.filter fun q : Fin 4 → U =>
      altSum q = 0 ∧ (∀ j, q j ∈ A (m + 1)) ∧ o'.Resp (Φ (m + 1)) q).card : ℝ) := by
    have h := hresp' 2 le_rfl (by norm_num)
    rw [hεL] at h
    have e : (7 / 8 : ℝ) * (Fintype.card U : ℝ) ^ 3 = (1 - 1 / 8) * (Fintype.card U : ℝ) ^ (2 * 2 - 1) := by norm_num
    rw [e]
    convert h using 3
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨X₃, φ3, W, α, hWh, hdomz, hdomh, hpet, hquadX⟩ := MultBogIdx.index_assemble hk (2 ^ (m + 1)) (2 ^ m)
    (2 ^ (m + 1) - 1) Rb (by ring) (by rw [pow_succ, mul_comm]) U φ1 o' hV (Φ (m + 1)) (A (m + 1)) hmult' (7 / 8)
    hquad htree
  -- the constants
  have hRb' : (Rb : ℝ) ≤ K * (1 + (r₂ : ℝ)) ^ E := by simpa using hRb
  have hMb' : Real.log ((Mf : ℝ) + 1) ≤ K' * (1 + (r₂ : ℝ)) ^ E' := by simpa using hMb
  obtain ⟨ha, hb, hc'⟩ := hconst c hc hc1 (Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) r₂ Rb Rf Mf (Nat.cast_nonneg _)
    (by omega) hcodim hr₂ hRb' hMb'
  refine ⟨(4 * Rf + (2 ^ (m + 1) - 1)) + (4 * Rf + (2 ^ (m + 1) - 1)),
    ((p : ℝ) ^ (k * ((2 ^ (m + 1) - 1) * Rb + ((4 * Rf + (2 ^ (m + 1) - 1)) + (4 * Rf + (2 ^ (m + 1) - 1))))))⁻¹,
    X₃, φ3, 4 * Rf + (2 ^ (m + 1) - 1), W, α, ha, hb, fun x _ => hdomh x, hpet, ?_, rfl, hWh, hdomz⟩
  -- the number of respected quadruples
  have hU := CombineAux.submodule_card_ge U (Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) le_rfl
  rw [Nat.card_eq_fintype_card] at hU
  have hMpos : (0 : ℝ) < ((Mf : ℝ) + 1) ^ (2 * (4 * Rf)) := by positivity
  have hcard0 : (0 : ℝ) ≤ (Fintype.card (G 0) : ℝ) := Nat.cast_nonneg _
  have e3 : Real.exp (-(3 * ((Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) * Real.log p))) =
      Real.exp (-((Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) * Real.log p)) ^ 3 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h1 : Real.exp (-((Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) * Real.log p)) ^ 3 *
      (Fintype.card (G 0) : ℝ) ^ 3 ≤ (Fintype.card U : ℝ) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hU 3
  refine le_of_mul_le_mul_left ?_ hMpos
  calc ((Mf : ℝ) + 1) ^ (2 * (4 * Rf)) * (qpLower K₃ A₃ c * (Fintype.card (G 0) : ℝ) ^ 3)
      = (qpLower K₃ A₃ c * ((Mf : ℝ) + 1) ^ (2 * (4 * Rf))) * (Fintype.card (G 0) : ℝ) ^ 3 := by ring
    _ ≤ ((7 / 8) * Real.exp (-(3 * ((Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) * Real.log p)))) *
          (Fintype.card (G 0) : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = (7 / 8) * (Real.exp (-((Module.finrank (ZMod p) (G 0 ⧸ U) : ℝ) * Real.log p)) ^ 3 *
          (Fintype.card (G 0) : ℝ) ^ 3) := by rw [e3]; ring
    _ ≤ (7 / 8) * (Fintype.card U : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ _ := hquadX

end RestrictedAPInverse.Mil26F
