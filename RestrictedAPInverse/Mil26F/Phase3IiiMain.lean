module

public import RestrictedAPInverse.Mil26F.Phase3IiiDefs

/-!
# [Mil26] §7, the biased structure claim, the (iii) case

Biased structure claim of `inductivemlbogstep` ([Mil26] L1561-L1563, arXiv:2609.33733v2/multihom2.tex), the case
where condition (iii) of `mlbogregularization` fails.

1. a bad tuple (`GoodTuple` fails) has coefficients `μ`, and by `MLBogData.per_tuple` (Gowers-Cauchy-Schwarz removal) a pattern
   `π = (ρ*, μ, c, e)` with `η^{2^{|I|}} ≤ 𝔼_t ‖bias N_t‖ = 𝔼_w ω(N_{q,π}(w))` (Fact A, `real_of_addOnI`: the bias of a form
   additive in the coordinates of `I ≠ ∅` is a nonnegative real);
2. pigeonhole over the `8d p^{24 d r}` patterns (`exists_class`, `card_iiiPat`), then the sum over the bad tuples of the
   pattern is extended to the sum over all tuples with the product-type side condition (every summand is `≥ 0`): the average
   `𝔼_q |G₀| 1[Σ(-1)^i a_i = 0] ∏_ρ 1_{X_ρ}(v_ρ(q)) 𝔼_w ω(N_{q,π}(w))` is `≥ c := η^{1+2^{|I|}} / (8 d p^{24 d r})`;
3. `abstract_cs` (two Cauchy-Schwarz steps, `Phase3IiiCS`) and `bsh_of_quad` give `BiasedSystemHyp` with `X₁ = X ∩ {μ ∉ Λ}`,
   the forms `(β, -β, -β, β)` and `θ = γ = 0`, and the constant `c⁴ / 2`.

Deviations from the printed statement : the printed `T, T', T'', Γ` and `(pm)^{-O(r)}` are replaced by the
`BiasedSystemHyp` with `θ = γ = 0`, the explicit constant `(η^{1+2^{|I|}} / (8 d p^{24 d r}))⁴ / 2` (no `m`), and the
positional coefficients `c, e ∈ F_p^r` of the forms `γ_{A_v[l]}`, `θ_{B_v[l]}` (so that the late pigeonhole on `(A_v, B_v)`
can be done after `biasedsystemmm`); `I ≠ ∅`; the roles are ordered `(x+a, x, y+a, y)`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E

section Main

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [Fintype G₀] [∀ i, Fintype (G i)] [∀ i, Module (ZMod p) (G i)]

/-- The patterns `(ρ*, μ, c, e)`. -/
abbrev IiiPat (p r n : ℕ) :=
  (Fin n × Fin 4) × (Fin n × Fin 4 → Fin r → ZMod p) × (Fin n × Fin 4 → Fin r → ZMod p) ×
    (Fin n × Fin 4 → Fin r → ZMod p)

lemma card_iiiPat (p r dd : ℕ) [NeZero p] :
    (Fintype.card (IiiPat p r (2 * dd)) : ℝ) = 8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r) := by
  simp only [IiiPat, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  ring

namespace MLBogData

variable {d : MLBogData p k m r G₀ G}

/-- **Fact A**: for `N` additive in every coordinate of `I ≠ ∅`, `𝔼_w ω(N(w)) = 𝔼_t bias(N_t)` is a nonnegative real. -/
lemma real_of_addOnI (hI : d.I.Nonempty) {N : (∀ i, G i) → ZMod p} (hN : AddOnI d.I N) :
    ∃ b : ℝ, 0 ≤ b ∧ 𝔼 w, ep p (N w) = b ∧
      𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : d.I, G i => N (sliceI d.I t u))‖ = b := by
  classical
  have h1 : ∀ t : ∀ i, G i, ∃ b : ℝ, 0 ≤ b ∧ 𝔼 u : ∀ i : d.I, G i, ep p (N (sliceI d.I t u)) = b := fun t =>
    bias_form_nonneg (I := (Finset.univ : Finset d.I)) (Finset.univ_nonempty_iff.2 hI.to_subtype)
      (isFormOn_sliceUniv hN t)
  choose b hb0 hb using h1
  refine ⟨𝔼 t, b t, Finset.expect_nonneg fun t _ => hb0 t, ?_, ?_⟩
  · rw [expect_eq_expect_sliceI d.I (fun x => ep p (N x)), Complex.ofReal_expect]
    exact Finset.expect_congr rfl fun t _ => hb t
  · refine Finset.expect_congr rfl fun t _ => ?_
    unfold bias
    rw [hb t, Complex.norm_real, Real.norm_of_nonneg (hb0 t)]

open Classical in
/-- **The biased structure claim of `inductivemlbogstep`, the (iii) case** ([Mil26] L1561-L1563; `I ≠ ∅`). If condition (iii) fails for `η > 0` (for some `d ∈ {1, …, D}`), there
are `μ, c, e ∈ F_p^r` and a frozen point `t` outside `I` such that, with `X₁ = {v ∈ X : μ ∉ Λ_v}` and the multilinear forms
`β_v = μ·α_v + Σ_l c_l γ_{A_v[l]}(·, t) + Σ_l e_l θ_{B_v[l]}(v, ·, t)` on `G_I` (only the forms whose coordinate set contains
`I`; `phiPat`), the biased additive-quadruple hypothesis `BiasedSystemHyp` holds on the index type `I` with
`X₁, X₁, X₁, X₁`, the forms `(β, -β, -β, β)`, `θ = γ = 0` and the constant `(η^{1+2^{|I|}} / (8 d p^{24 d r}))⁴ / 2`
(`T = T' = T'' = Γ = 0`, `μ' = ν = -μ`, `ν' = μ`, in the notation of L1541). -/
theorem claim_biased_structure_iii (hI : d.I.Nonempty) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ) (hη : 0 < η) (D : ℕ) (hfail : ¬ d.CondIII X Λ η D) :
    ∃ dd : ℕ, 1 ≤ dd ∧ dd ≤ D ∧ ∃ (μ cc ee : Fin r → ZMod p) (t : ∀ i, G i),
      BiasedSystemHyp (ι := d.I) (G := fun i => G i.1) p
        (((η ^ (1 + 2 ^ d.I.card) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r))) ^ 4) / 2)
        (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v)
        (X.filter fun v => μ ∉ Λ v)
        (fun v u => d.phiPat μ cc ee v (sliceI d.I t u)) (fun v u => - d.phiPat μ cc ee v (sliceI d.I t u))
        (fun v u => - d.phiPat μ cc ee v (sliceI d.I t u)) (fun v u => d.phiPat μ cc ee v (sliceI d.I t u))
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold CondIII at hfail
  push Not at hfail
  obtain ⟨dd, hd1, hdD, hlt⟩ := hfail
  refine ⟨dd, hd1, hdD, ?_⟩
  set n := 2 * dd with hn
  have hnpos : 0 < n := by omega
  set B : Finset (Fin n → G₀ × G₀ × G₀) := Finset.univ.filter fun q =>
    altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧ ¬ d.GoodTuple η Λ q with hB
  -- the pattern of a bad tuple
  have hpat : ∀ q ∈ B, ∃ pat : IiiPat p r n, altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧
      pat.2.1 pat.1 ∉ Λ (rolePt q pat.1) ∧
      η ^ 2 ^ d.I.card ≤ 𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : d.I, G i =>
        ∑ ρ, d.phiPat (pat.2.1 ρ) (pat.2.2.1 ρ) (pat.2.2.2 ρ) (rolePt q ρ) (sliceI d.I t u))‖ := by
    intro q hq
    obtain ⟨ha, hX, hng⟩ := (Finset.mem_filter.1 hq).2
    unfold GoodTuple at hng
    push Not at hng
    obtain ⟨μ, ⟨ρ0, hρ0⟩, hbad⟩ := hng
    obtain ⟨cc, ee, h⟩ := per_tuple (d := d) η hη.le q μ hbad
    exact ⟨(ρ0, μ, cc, ee), ha, hX, hρ0, h⟩
  have : Nonempty (IiiPat p r n) := ⟨((⟨0, hnpos⟩, 0), 0, 0, 0)⟩
  choose! patf hpatf using hpat
  obtain ⟨π, c, hπ⟩ := exists_class (T := Fin n → G₀ × G₀ × G₀) (Q := IiiPat p r n) (C := Unit) B
    (fun q => {patf q}) (fun _ _ => ())
  obtain ⟨ρ0, μ, cc, ee⟩ := π
  set Bπ := B.filter (fun q => (ρ0, μ, cc, ee) ∈ ({patf q} : Finset (IiiPat p r n)) ∧ () = c) with hBπ
  have hBπpat : ∀ q ∈ Bπ, patf q = (ρ0, μ, cc, ee) := fun q hq =>
    (Finset.mem_singleton.1 (Finset.mem_filter.1 hq).2.1).symm
  have hBπB : ∀ q ∈ Bπ, q ∈ B := fun q hq => (Finset.mem_filter.1 hq).1
  set X₁ : Finset G₀ := X.filter fun v => μ ρ0 ∉ Λ v with hX₁
  set φ : Fin n × Fin 4 → G₀ → (∀ i, G i) → ZMod p := fun ρ v w => d.phiPat (μ ρ) (cc ρ) (ee ρ) v w with hφ
  have hb : ∀ q : Fin n → G₀ × G₀ × G₀, ∃ b : ℝ, 0 ≤ b ∧ 𝔼 w, ep p (∑ ρ, φ ρ (rolePt q ρ) w) = b ∧
      𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : d.I, G i => ∑ ρ, φ ρ (rolePt q ρ) (sliceI d.I t u))‖ = b :=
    fun q => real_of_addOnI hI (N := fun w => ∑ ρ, φ ρ (rolePt q ρ) w)
      (AddOnI.sum _ _ fun ρ _ => addOnI_phiPat _ _ _ _)
  choose bq hbq0 hbq1 hbq2 using hb
  -- the average over all tuples
  have hNpos : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  set Nn : ℝ := (Fintype.card G₀ : ℝ) with hNn
  set Tr : (Fin n → G₀ × G₀ × G₀) → ℝ := fun q =>
    (if altSum (fun i => (q i).1) = 0 then Nn else 0) *
      (∏ ρ, if rolePt q ρ ∈ roleSet (ρ0) X X₁ ρ then (1 : ℝ) else 0) * bq q with hTr
  have hTr0 : ∀ q, 0 ≤ Tr q := by
    intro q
    refine mul_nonneg (mul_nonneg ?_ (Finset.prod_nonneg fun ρ _ => ?_)) (hbq0 q)
    · split_ifs <;> positivity
    · split_ifs <;> norm_num
  have hTrC : ∀ q : Fin n → G₀ × G₀ × G₀,
      (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
        (∏ ρ, if rolePt q ρ ∈ roleSet ρ0 X X₁ ρ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ ρ, φ ρ (rolePt q ρ) w) = (Tr q : ℂ) := by
    intro q
    rw [hbq1 q]
    simp only [hTr, hNn, Complex.ofReal_mul, Complex.ofReal_prod, apply_ite Complex.ofReal,
      Complex.ofReal_natCast, Complex.ofReal_zero, Complex.ofReal_one]
  have hTrB : ∀ q ∈ Bπ, Nn * η ^ 2 ^ d.I.card ≤ Tr q := by
    intro q hq
    obtain ⟨ha, hX, hng, hη2⟩ := hpatf q (hBπB q hq)
    rw [hBπpat q hq] at hng hη2
    simp only at hng hη2
    have hbq : η ^ 2 ^ d.I.card ≤ bq q := by
      rw [← hbq2 q]; exact hη2
    have hind : (∏ ρ, if rolePt q ρ ∈ roleSet ρ0 X X₁ ρ then (1 : ℝ) else 0) = 1 := by
      refine Finset.prod_eq_one fun ρ _ => ?_
      have hmem : rolePt q ρ ∈ roleSet ρ0 X X₁ ρ := by
        by_cases hρ : ρ = ρ0
        · subst hρ
          simp only [roleSet, ite_true, hX₁, Finset.mem_filter]
          exact ⟨hX ρ, hng⟩
        · simp only [roleSet, hρ, ↓reduceIte]
          exact hX ρ
      simp only [hmem, ↓reduceIte]
    simp only [hTr, ha, ↓reduceIte, hind, mul_one]
    exact mul_le_mul_of_nonneg_left hbq hNpos.le
  have hcard : (Fintype.card (Fin n → G₀ × G₀ × G₀) : ℝ) = Nn ^ (6 * dd) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    push_cast
    rw [hn, show Nn * (Nn * Nn) = Nn ^ 3 by ring, ← pow_mul]
    ring_nf
  have hQpos : (0 : ℝ) < Nn ^ (6 * dd) := by positivity
  have hPat : (Fintype.card (IiiPat p r n) : ℝ) = 8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r) := card_iiiPat p r dd
  have hPpos : (0 : ℝ) < 8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have : (0 : ℝ) < dd := by exact_mod_cast hd1
    positivity
  set cab : ℝ := η ^ (1 + 2 ^ d.I.card) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r)) with hcab
  have hcab0 : 0 < cab := by positivity
  -- lower bound of the average
  have hmain : cab ≤ 𝔼 q : Fin n → G₀ × G₀ × G₀, Tr q := by
    have h1 : (B.card : ℝ) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r)) ≤ (Bπ.card : ℝ) := by
      have := hπ
      simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one,
        Fintype.card_unit] at this
      rw [hPat] at this
      exact this
    have h2 : η * Nn ^ (6 * dd - 1) < (B.card : ℝ) := hlt
    have h3 : (η * Nn ^ (6 * dd - 1)) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r)) ≤ (Bπ.card : ℝ) :=
      (div_le_div_of_nonneg_right h2.le hPpos.le).trans h1
    have h4 : ∑ q ∈ Bπ, Tr q ≤ ∑ q, Tr q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hTr0 q
    have h5 : (Bπ.card : ℝ) * (Nn * η ^ 2 ^ d.I.card) ≤ ∑ q ∈ Bπ, Tr q := by
      calc (Bπ.card : ℝ) * (Nn * η ^ 2 ^ d.I.card) = ∑ q ∈ Bπ, (Nn * η ^ 2 ^ d.I.card) := by simp
        _ ≤ _ := Finset.sum_le_sum hTrB
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hcard, le_div_iff₀ hQpos]
    have h6 : cab * Nn ^ (6 * dd) ≤ (Bπ.card : ℝ) * (Nn * η ^ 2 ^ d.I.card) := by
      have e6 : Nn ^ (6 * dd) = Nn ^ (6 * dd - 1) * Nn := by
        rw [← pow_succ]; congr 1; omega
      have : cab * Nn ^ (6 * dd) = (η * Nn ^ (6 * dd - 1)) / (8 * (dd : ℝ) * (p : ℝ) ^ (24 * dd * r)) *
          (Nn * η ^ 2 ^ d.I.card) := by
        rw [hcab, e6, pow_add, pow_one]
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  -- the abstract core
  have hc : cab ≤ (𝔼 q : Fin n → G₀ × G₀ × G₀,
      (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) *
        (∏ ρ, if rolePt q ρ ∈ roleSet ρ0 X X₁ ρ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ ρ, φ ρ (rolePt q ρ) w)).re := by
    rw [Finset.expect_congr rfl (fun q _ => hTrC q), ← Complex.ofReal_expect, Complex.ofReal_re]
    exact hmain
  obtain ⟨t, ht⟩ := abstract_cs (G := G) (by omega) ρ0 X X₁ φ cab hcab0.le d.I hc
  refine ⟨μ ρ0, cc ρ0, ee ρ0, t, ?_⟩
  exact bsh_of_quad (ι := d.I) (G := fun i => G i.1) (cab ^ 4) (by positivity) X₁
    (fun v u => d.phiPat (μ ρ0) (cc ρ0) (ee ρ0) v (sliceI d.I t u)) ht

end MLBogData

end Main

end RestrictedAPInverse.Mil26F
