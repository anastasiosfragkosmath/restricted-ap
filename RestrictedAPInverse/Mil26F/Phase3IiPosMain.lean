module

public import RestrictedAPInverse.Mil26F.Phase3IiPosDefs

/-!
# [Mil26] §7, the biased structure claim, the (ii) case, `m`-free

Biased structure claim of `inductivemlbogstep` ([Mil26] L1539-L1559), the case where condition (ii) of
`mlbogregularization` fails, by the route of "The (ii) case by the same route", with positional coefficients, so that the constant does not involve `m`:

1. a bad triple has a direction `κ ∉ I`, coefficients `μ, μ', ν, ν'` and more than `η |G_κ|²` bad pairs `(z, z')`
   (`BadAt`, `exists_badAt`); `MLBogData.per_pair_pos` gives positional coefficients `cg, ct` with
   `η^{2^{|I|}} ≤ 𝔼_t ‖bias N_t‖ = 𝔼_w ω(N(w))` (Fact A, `real_of_addOnI`);
2. pigeonhole over `κ`, over the pair `(z, z')` and over the classes `(σ, μ_•, cg_•, ct_•)` (`4 p^{20 r}` of them, `exists_class`),
   then the sum over the bad triples of the class is extended to all triples with the product-type side condition (every summand
   is `≥ 0`): the average `𝔼_{(a,x,y)} ∏_σ 1_{X_σ}(v_σ) 𝔼_w ω(N(w))` is `≥ η^{2+2^{|I|}} / (4 k p^{20 r})`;
3. `iiPos_cs` (two Cauchy-Schwarz steps) and `bsh_of_quad` give a `BiasedSystemHyp` with `X₁ = X ∩ {μ ∉ Λ}`, the forms
   `(β, -β, -β, β)` and `θ = γ = 0`, and the constant `regCiiPos = (η^{2+2^{|I|}} / (4 k p^{20 r}))⁴ / 2`.

Deviations from the printed statement : the printed `T, T', T'', Γ` are replaced by the `BiasedSystemHyp` with
`θ = γ = 0` on the form `β_v = μ·α_v + Σ_u (Γ^{t}_{v,u} + Θ^{t}_{v,u})` at the frozen point `t` (positional coefficients `cg, ct`
of the slices at `z, z'`), the constant is explicit and free of `m`, `I ≠ ∅`, the roles are ordered `(x+a, x, y+a, y)`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E RestrictedAPInverse.Extension

/-- The density of the biased system produced by the failure of (ii), `m`-free:
`(η^{2+2^n} / (4 k p^{20 r}))⁴ / 2`, `n = |I|`. -/
def regCiiPos (p k r n : ℕ) (η : ℝ) : ℝ := ((η ^ (2 + 2 ^ n) / (4 * k * (p : ℝ) ^ (20 * r))) ^ 4) / 2

/-- The classes of the data of the (ii) case: the slot `σ` and the positional data `(μ_•, cg_•, ct_•)`. -/
abbrev ClsII (p r : ℕ) :=
  Fin 4 × ((Fin 4 → Fin r → ZMod p) × (Fin 4 → Fin 2 → Fin r → ZMod p) × (Fin 4 → Fin 2 → Fin r → ZMod p))

lemma card_clsII (p r : ℕ) [NeZero p] : (Fintype.card (ClsII p r) : ℝ) = 4 * (p : ℝ) ^ (20 * r) := by
  simp only [ClsII, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  ring

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  {d : MLBogData p k m r G₀ G} [∀ i, Fintype (G i)] [Fintype G₀] [∀ i, Module (ZMod p) (G i)]

open Classical in
/-- **The biased structure claim of `inductivemlbogstep`, the (ii) case, `m`-free** ([Mil26] L1539-L1559; `I ≠ ∅`). If condition (ii) fails for `η > 0`, there are a direction `κ ∉ I`, points
`z, z' ∈ G_κ`, `μ ∈ F_p^r`, positional coefficients `cg, ct` and a frozen point `t` such that, with `X₁ = {v ∈ X : μ ∉ Λ_v}`
and the multilinear forms `β_v = phiII κ ![z, z'] μ cg ct v (·, t)` on `G_I` (`β_v = μ·α_v + Σ_{u ∈ {z, z'}} (Σ_l cg_{u,l}
γ_{A_v[l]} + Σ_l ct_{u,l} θ_{B_v[l]}(v, ·))` at the slices of `κ`), the biased additive-quadruple hypothesis `BiasedSystemHyp`
holds on the index type `I` with `X₁, X₁, X₁, X₁`, the forms `(β, -β, -β, β)`, `θ = γ = 0` and the constant
`regCiiPos = (η^{2+2^{|I|}} / (4 k p^{20 r}))⁴ / 2`, which does not involve `m`. -/
theorem claim_biased_structure_ii_pos (hI : d.I.Nonempty) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ) (hη : 0 < η) (hfail : ¬ d.CondII X Λ η) :
    ∃ (κ : Fin k) (z z' : G κ) (μ : Fin r → ZMod p) (cg ct : Fin 2 → Fin r → ZMod p) (t : ∀ i, G i),
      κ ∉ d.I ∧
      BiasedSystemHyp (ι := d.I) (G := fun i => G i.1) p (regCiiPos p k r d.I.card η)
        (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v) (X.filter fun v => μ ∉ Λ v)
        (X.filter fun v => μ ∉ Λ v)
        (fun v u => d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
        (fun v u => - d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
        (fun v u => - d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
        (fun v u => d.phiII κ ![z, z'] μ cg ct v (sliceI d.I t u))
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) := by
  classical
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold MLBogData.CondII at hfail
  push Not at hfail
  obtain ⟨𝔅, hmem, hcard⟩ : ∃ 𝔅 : Finset (G₀ × G₀ × G₀),
      (∀ τ, τ ∈ 𝔅 ↔ (τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧
        ¬ d.GoodTriple η Λ τ.1 τ.2.1 τ.2.2)) ∧ η * (Fintype.card G₀ : ℝ) ^ 3 < 𝔅.card :=
    ⟨_, fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and], hfail⟩
  have hG₀ : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have h𝔅pos : (0 : ℝ) < 𝔅.card := lt_of_le_of_lt (by positivity) hcard
  let 𝔅κ : Fin k → Finset (G₀ × G₀ × G₀) := fun κ =>
    𝔅.filter fun τ => ∃ μ μ' ν ν', BadAt d η Λ κ τ.1 τ.2.1 τ.2.2 μ μ' ν ν'
  have hsub : 𝔅 ⊆ Finset.univ.biUnion 𝔅κ := by
    intro τ hτ
    obtain ⟨-, -, -, -, hg⟩ := (hmem τ).1 hτ
    obtain ⟨κ, μ, μ', ν, ν', hb⟩ := exists_badAt hg
    exact Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ _, Finset.mem_filter.2 ⟨hτ, μ, μ', ν, ν', hb⟩⟩
  have hk : 0 < k := by
    obtain ⟨τ, hτ⟩ : 𝔅.Nonempty := Finset.card_pos.1 (by exact_mod_cast h𝔅pos)
    obtain ⟨-, -, -, -, hg⟩ := (hmem τ).1 hτ
    obtain ⟨κ, -⟩ := exists_badAt hg
    exact Nat.pos_of_ne_zero fun h => by subst h; exact κ.elim0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨κ, hκ𝔅⟩ : ∃ κ : Fin k, (𝔅.card : ℝ) / k ≤ (𝔅κ κ).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ κ : Fin k, ((𝔅κ κ).card : ℝ) < ∑ κ : Fin k, (𝔅.card : ℝ) / k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun κ _ => hcon κ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hkR.ne'] at h1
    have h2 : (𝔅.card : ℝ) ≤ ∑ κ, ((𝔅κ κ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    linarith
  have hB : ∀ τ ∈ 𝔅κ κ, ∃ μ μ' ν ν', BadAt d η Λ κ τ.1 τ.2.1 τ.2.2 μ μ' ν ν' :=
    fun τ hτ => (Finset.mem_filter.1 hτ).2
  have hne : (𝔅κ κ).Nonempty := by
    apply Finset.card_pos.1
    have : (0 : ℝ) < (𝔅κ κ).card := lt_of_lt_of_le (by positivity) hκ𝔅
    exact_mod_cast this
  obtain ⟨τ₁, hτ₁⟩ := hne
  have hκI : κ ∉ d.I := by
    obtain ⟨μ, μ', ν, ν', hb⟩ := hB τ₁ hτ₁
    exact hb.2.1
  choose! μ₁ μ₂ μ₃ μ₄ hBad using hB
  let ms : G₀ × G₀ × G₀ → Fin 4 → Fin r → ZMod p := fun τ => ![μ₁ τ, μ₂ τ, μ₃ τ, μ₄ τ]
  have hσ : ∀ τ ∈ 𝔅κ κ, ∃ σ : Fin 4, ms τ σ ∉ Λ (xs τ.1 τ.2.1 τ.2.2 σ) := by
    intro τ hτ
    rcases (hBad τ hτ).1 with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  choose! σf hσf using hσ
  let Pr : G₀ × G₀ × G₀ → Finset (G κ × G κ) := fun τ =>
    badPairs d η τ.1 τ.2.1 τ.2.2 κ (μ₁ τ) (μ₂ τ) (μ₃ τ) (μ₄ τ)
  have hPr : ∀ τ ∈ 𝔅κ κ, η * (Fintype.card (G κ) : ℝ) ^ 2 < (Pr τ).card := fun τ hτ => (hBad τ hτ).2.2
  have hD : ∀ τ ∈ 𝔅κ κ, ∀ π ∈ Pr τ, ∃ cg ct : Fin 4 → Fin 2 → Fin r → ZMod p,
      η ^ 2 ^ d.I.card ≤ 𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : d.I, G i => ∑ σ : Fin 4,
        d.phiII κ ![π.1, π.2] (ms τ σ) (cg σ) (ct σ) (xs τ.1 τ.2.1 τ.2.2 σ) (sliceI d.I t u))‖ := by
    intro τ hτ π hπ
    exact per_pair_pos η hη.le τ.1 τ.2.1 τ.2.2 κ hκI π.1 π.2 (μ₁ τ) (μ₂ τ) (μ₃ τ) (μ₄ τ)
      (by simpa [Pr, badPairs] using hπ)
  choose! cgf ctf hdat using hD
  obtain ⟨π₀, ⟨s₀, ms₀, cg₀, ct₀⟩, hN⟩ := exists_class (𝔅κ κ) Pr
    (fun τ π => (σf τ, (ms τ, cgf τ π, ctf τ π)))
  set 𝔅'' := (𝔅κ κ).filter (fun τ => π₀ ∈ Pr τ ∧
    (σf τ, (ms τ, cgf τ π₀, ctf τ π₀)) = (s₀, (ms₀, cg₀, ct₀))) with h𝔅''
  have hcls : ∀ τ ∈ 𝔅'', τ ∈ 𝔅κ κ ∧ π₀ ∈ Pr τ ∧ σf τ = s₀ ∧ ms τ = ms₀ ∧ cgf τ π₀ = cg₀ ∧
      ctf τ π₀ = ct₀ := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hτ
    simp only [Prod.mk.injEq] at h3
    exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
  -- the phases and Fact A
  set X₁ : Finset G₀ := X.filter fun v => ms₀ s₀ ∉ Λ v with hX₁
  set φ : Fin 4 → G₀ → (∀ i, G i) → ZMod p := fun σ v w =>
    d.phiII κ ![π₀.1, π₀.2] (ms₀ σ) (cg₀ σ) (ct₀ σ) v w with hφ
  have hb : ∀ τ : G₀ × G₀ × G₀, ∃ b : ℝ, 0 ≤ b ∧ 𝔼 w, ep p (∑ σ, φ σ (iiiXs τ σ) w) = b ∧
      𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : d.I, G i => ∑ σ, φ σ (iiiXs τ σ) (sliceI d.I t u))‖ = b :=
    fun τ => real_of_addOnI hI (N := fun w => ∑ σ, φ σ (iiiXs τ σ) w)
      (AddOnI.sum _ _ fun σ _ => addOnI_phiII hκI _ _ _ _ _)
  choose bq hbq0 hbq1 hbq2 using hb
  set Tr : G₀ × G₀ × G₀ → ℝ := fun τ =>
    (∏ σ : Fin 4, if iiiXs τ σ ∈ iiPosSel s₀ X X₁ σ then (1 : ℝ) else 0) * bq τ with hTr
  have hTr0 : ∀ τ, 0 ≤ Tr τ := by
    intro τ
    refine mul_nonneg (Finset.prod_nonneg fun σ _ => ?_) (hbq0 τ)
    split_ifs <;> norm_num
  have hTrC : ∀ τ : G₀ × G₀ × G₀,
      (∏ σ : Fin 4, if iiiXs τ σ ∈ iiPosSel s₀ X X₁ σ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ σ, φ σ (iiiXs τ σ) w) = (Tr τ : ℂ) := by
    intro τ
    rw [hbq1 τ]
    simp only [hTr, Complex.ofReal_mul, Complex.ofReal_prod, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero]
  have hTrB : ∀ τ ∈ 𝔅'', η ^ 2 ^ d.I.card ≤ Tr τ := by
    intro τ hτ
    obtain ⟨h1, h2, e5, e1, e2, e3⟩ := hcls τ hτ
    have hη2 := hdat τ h1 π₀ h2
    rw [e1, e2, e3] at hη2
    have hbqτ : η ^ 2 ^ d.I.card ≤ bq τ := by
      rw [← hbq2 τ]; exact hη2
    have hind : (∏ σ : Fin 4, if iiiXs τ σ ∈ iiPosSel s₀ X X₁ σ then (1 : ℝ) else 0) = 1 := by
      refine Finset.prod_eq_one fun σ _ => ?_
      obtain ⟨hX1, hX2, hX3, hX4, -⟩ := (hmem τ).1 (Finset.mem_filter.1 h1).1
      have hs := hσf τ h1
      rw [e5, e1] at hs
      have hpt : iiiXs τ σ ∈ X := by
        fin_cases σ
        · exact hX1
        · exact hX2
        · exact hX3
        · exact hX4
      have hmem' : iiiXs τ σ ∈ iiPosSel s₀ X X₁ σ := by
        by_cases hσ : σ = s₀
        · subst hσ
          simp only [iiPosSel, ite_true, hX₁, Finset.mem_filter]
          exact ⟨hpt, hs⟩
        · simp only [iiPosSel, hσ, ↓reduceIte]
          exact hpt
      simp only [hmem', ↓reduceIte]
    simp only [hTr, hind, one_mul]
    exact hbqτ
  -- the counting
  set Nn : ℝ := (Fintype.card G₀ : ℝ) with hNn
  have hC : (Fintype.card (ClsII p r) : ℝ) = 4 * (p : ℝ) ^ (20 * r) := card_clsII p r
  have hCpos : (0 : ℝ) < Fintype.card (ClsII p r) := by exact_mod_cast Fintype.card_pos
  have hQ : (Fintype.card (G κ × G κ) : ℝ) = (Fintype.card (G κ) : ℝ) ^ 2 := by
    rw [Fintype.card_prod]; push_cast; ring
  have hQpos : (0 : ℝ) < (Fintype.card (G κ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card (G κ) := by exact_mod_cast Fintype.card_pos
    positivity
  have hA : (𝔅κ κ).card * (η * (Fintype.card (G κ) : ℝ) ^ 2) ≤ ∑ τ ∈ 𝔅κ κ, ((Pr τ).card : ℝ) := by
    calc (𝔅κ κ).card * (η * (Fintype.card (G κ) : ℝ) ^ 2) =
          ∑ τ ∈ 𝔅κ κ, η * (Fintype.card (G κ) : ℝ) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun τ hτ => (hPr τ hτ).le
  rw [hQ, div_le_iff₀ (mul_pos hQpos hCpos)] at hN
  have h2 : (𝔅κ κ).card * η ≤ 𝔅''.card * Fintype.card (ClsII p r) := by
    have h3 : (𝔅κ κ).card * η * (Fintype.card (G κ) : ℝ) ^ 2 ≤
        𝔅''.card * Fintype.card (ClsII p r) * (Fintype.card (G κ) : ℝ) ^ 2 := by
      nlinarith [hA, hN]
    exact le_of_mul_le_mul_right h3 hQpos
  have h4 : (𝔅.card : ℝ) ≤ k * (𝔅κ κ).card := by
    rwa [div_le_iff₀ hkR, mul_comm] at hκ𝔅
  have hpow : (0 : ℝ) < 4 * (p : ℝ) ^ (20 * r) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have key : η ^ 2 * Nn ^ 3 / (k * (4 * (p : ℝ) ^ (20 * r))) ≤ 𝔅''.card := by
    rw [div_le_iff₀ (by positivity)]
    rw [← hC]
    nlinarith [h2, h4, hcard, hη, hCpos, hkR]
  set cab : ℝ := η ^ (2 + 2 ^ d.I.card) / (4 * k * (p : ℝ) ^ (20 * r)) with hcab
  have hcab0 : 0 < cab := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hcabN : cab * Nn ^ 3 ≤ 𝔅''.card * η ^ 2 ^ d.I.card := by
    have e : cab * Nn ^ 3 = η ^ 2 ^ d.I.card * (η ^ 2 * Nn ^ 3 / (k * (4 * (p : ℝ) ^ (20 * r)))) := by
      rw [hcab]
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      field_simp
      ring
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right key (by positivity)
  have hmain : cab ≤ 𝔼 τ : G₀ × G₀ × G₀, Tr τ := by
    have h5 : (𝔅''.card : ℝ) * η ^ 2 ^ d.I.card ≤ ∑ τ ∈ 𝔅'', Tr τ := by
      calc (𝔅''.card : ℝ) * η ^ 2 ^ d.I.card = ∑ τ ∈ 𝔅'', η ^ 2 ^ d.I.card := by simp
        _ ≤ _ := Finset.sum_le_sum hTrB
    have h6 : ∑ τ ∈ 𝔅'', Tr τ ≤ ∑ τ, Tr τ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun τ _ _ => hTr0 τ
    have hcardG : (Fintype.card (G₀ × G₀ × G₀) : ℝ) = Nn ^ 3 := by
      simp only [Fintype.card_prod]; push_cast; ring
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hcardG, le_div_iff₀ (by positivity)]
    linarith
  have hc : cab ≤ (𝔼 τ : G₀ × G₀ × G₀,
      (∏ σ : Fin 4, if iiiXs τ σ ∈ iiPosSel s₀ X X₁ σ then (1 : ℂ) else 0) *
        𝔼 w : ∀ i, G i, ep p (∑ σ, φ σ (iiiXs τ σ) w)).re := by
    rw [Finset.expect_congr rfl (fun τ _ => hTrC τ), ← Complex.ofReal_expect, Complex.ofReal_re]
    exact hmain
  obtain ⟨t, ht⟩ := iiPos_cs s₀ X X₁ φ cab hcab0.le d.I hc
  refine ⟨κ, π₀.1, π₀.2, ms₀ s₀, cg₀ s₀, ct₀ s₀, t, hκI, ?_⟩
  unfold regCiiPos
  exact bsh_of_quad (ι := d.I) (G := fun i => G i.1) (cab ^ 4) (by positivity) X₁
    (fun v u => φ s₀ v (sliceI d.I t u)) ht

end MLBogData

end RestrictedAPInverse.Mil26F
