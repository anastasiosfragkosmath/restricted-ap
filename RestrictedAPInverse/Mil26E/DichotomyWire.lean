module

public import RestrictedAPInverse.Mil26E.DichotomyExtOp
public import RestrictedAPInverse.Mil26E.DichotomyBiased
public import RestrictedAPInverse.Mil26E.DichotomyIndep
public import RestrictedAPInverse.Mil26E.DichotomySplitFull
public import RestrictedAPInverse.Mil26E.LinSysSplit

/-!
# [Mil26] §3: wiring of the induction step of the dichotomy

Steps of `nonvanishing-or-variety-dichotomy`: `extension-invariant`, `biased-quasirandom-split`,
`claim-independent-points`, `remove-biased-part`, `extension-to-U` (arXiv:2609.33733v2/multihom2.tex L1145-L1210).

* `ExtToU k`: the statement of `extension-to-U` (L1191-L1199) in the form in which the wiring uses it: for the data of the step
  (`V`, the biased forms `β`, the quasirandom forms `ρ`, the points `e^{(l)}`), the maps multilinear on
  `V ∩ {β = 0} ∩ {ρ = 0}` extend (by `ExtOp`, with formulas of length `(k+2)^2 2^k`) to `V ∩ U ∩ {β = 0}`.
  It is a hypothesis here (a distinct, conditional statement).
* `ext_step_domain`: from `ExtToU k`, the whole step at the level of `ExtOp` from `D` to `D'` (the split, the independent points,
  `remove_biased_part`); the case `t = 0` (no quasirandom forms, `D' ⊆ D`) and `I = ∅` do not use `ExtToU`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Wire

/-- **`nonvanishing-or-variety-dichotomy` (`extension-to-U`)** ([Mil26] L1191-L1199) as a hypothesis (the constants `c`
precede `p` and the spaces; `η ≤ p^{-c (s_V + 1)(m + t + 1)}` is the printed `η ≤ p^{-C s}`): `V` is a homogeneous
variety with no component supported on a superset of `I`, `β` the `m` biased forms (supports `I`), `ρ` the `t ≥ 1` forms on
`I` that are `η`-quasirandom with respect to `V ⊕ β`, and `e^{(l)}` the independent points (differing only in the coordinate
`i₀ ∈ I`). Then maps multilinear on `V ∩ {β = 0} ∩ {ρ = 0}` extend, by formulas of length `(k+2)^2 2^k` with points in
the domain, to `V ∩ U ∩ {β = 0}` (`U = ⋂_l V_{e^{(l)}}`), agreeing with the map on the intersection. -/
def ExtToU (k : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
    ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
      (H : Type) [AddCommGroup H] [Module (ZMod p) H] (I : Finset ι) (i₀ : ι), i₀ ∈ I →
      ∀ {sV : ℕ} (V : MixedLinearMap p G sV), V.IsHomogeneous → (∀ j, ¬ I ⊆ V.supp j) →
      ∀ {m t : ℕ} (β : MixedLinearMap p G m), (∀ j, β.supp j = I) →
      ∀ (ρ : Fin t → (∀ i, G i) → ZMod p), (∀ l, IsFormOn p I (ρ l)) → 0 < t →
      ∀ η : ℝ, 0 < η → η ≤ ((p : ℝ) ^ (c * ((sV + 1) * (m + t + 1))))⁻¹ →
      IsQuasirandomMapWrt p η ρ (V.append β) →
      ∀ e : Fin t → ∀ i, G i, (∀ l l' i, i ≠ i₀ → e l i = e l' i) →
        (∀ l, e l ∈ V.subZeroSet I ∧ ∀ j, β.comp j (e l) = 0) →
        (∀ l l', ρ l' (e l) = if l' = l then 1 else 0) →
        ExtOp p ((V.append β).zeroSet ∩ {x | ∀ l, ρ l x = 0})
          (V.zeroSet ∩ {x | ∀ l, I.piecewise (e l) x ∈ V.zeroSet} ∩ {x | ∀ j, β.comp j x = 0}) H
          ((k + 2) ^ 2 * 2 ^ k)

/-- The parameter `η` of the step: `p^{-c (r'+1)^2}` (`c` depends on `k` only; the source's `η ≈ p^{-C s}`). -/
def etaOf (p c r' : ℕ) : ℝ := ((p : ℝ) ^ (c * ((r' + 1) * (r' + 1))))⁻¹

/-- The codimension bound of `D'` in the step, from `sV + t sV + m C (1 + log (2/η))^A` with `s_V, m, t ≤ r'`. -/
def Rcod (p c : ℕ) (Cz Az : ℝ) (r' : ℕ) : ℕ :=
  r' + r' * r' + r' * ⌈Cz * (1 + Real.log (2 / etaOf p c r')) ^ Az⌉₊

lemma le_Rcod (p c : ℕ) (Cz Az : ℝ) (r' : ℕ) : r' ≤ Rcod p c Cz Az r' := by
  unfold Rcod; omega

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

lemma etaOf_pos (p c r' : ℕ) [Fact p.Prime] : 0 < etaOf p c r' := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold etaOf; positivity

lemma etaOf_le (p c r' n : ℕ) [Fact p.Prime] (h : n ≤ c * ((r' + 1) * (r' + 1))) :
    etaOf p c r' ≤ ((p : ℝ) ^ n)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  unfold etaOf
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 h)

/-- The components of a form-combination: the biased forms `β_i = λ_i · α` as a mixed-linear map with supports `I`. -/
def combMap (I : Finset ι) {sA m : ℕ} (α : MixedLinearMap p G sA) (hα : ∀ j, α.supp j = I)
    (lam : Fin m → (Fin sA → ZMod p)) : MixedLinearMap p G m where
  supp _ := I
  comp i := comb α.comp (lam i)
  isFormOn i := by
    have : comb α.comp (lam i) = fun w => ∑ l ∈ Finset.univ, lam i l * α.comp l w := by
      funext w
      simp [comb, combLin]
    rw [this]
    exact Rank.isFormOn_sum _ _ fun l _ => Rank.isFormOn_const_mul (hα l ▸ α.isFormOn l) _

lemma isFormOn_comb_map (I : Finset ι) {sA : ℕ} (α : MixedLinearMap p G sA) (hα : ∀ j, α.supp j = I)
    (κ : Fin sA → ZMod p) : IsFormOn p I (comb α.comp κ) := by
  have : comb α.comp κ = fun w => ∑ l ∈ Finset.univ, κ l * α.comp l w := by
    funext w
    simp [comb, combLin]
  rw [this]
  exact Rank.isFormOn_sum _ _ fun l _ => Rank.isFormOn_const_mul (hα l ▸ α.isFormOn l) _

/-- **`nonvanishing-or-variety-dichotomy` (`extension-invariant`)**, the step at the level of varieties: from `ExtToU k`, the
constants `c, C_z, A_z` (depending on `k` only) are such that every homogeneous `𝒫`-dependent `D` of codimension at most `r'`
has a homogeneous `(𝒫 ∖ {I})`-dependent `D'` of codimension at most `Rcod p c C_z A_z r'` and an `ExtOp` of length
`(k+2)^2 2^k` from `D` to `D'`. -/
theorem ext_step_domain {k : ℕ} (hU : ExtToU k) :
    ∃ (c : ℕ) (Cz Az : ℝ), 0 < Cz ∧ 0 < Az ∧
      ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
        ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
          (H : Type) [AddCommGroup H] [Module (ZMod p) H] (P : Set (Finset ι)), IsLowerSet P →
          ∀ (I : Finset ι), I ∈ P → (∀ J ∈ P, I ⊆ J → J = I) → ∀ (r' s : ℕ) (D : MixedLinearMap p G s),
            s ≤ r' → D.IsHomogeneous → D.IsDependent P →
            ∃ (s'' : ℕ) (D' : MixedLinearMap p G s''), s'' ≤ Rcod p c Cz Az r' ∧ D'.IsHomogeneous ∧
              D'.IsDependent (P \ {I}) ∧ ExtOp p D.zeroSet D'.zeroSet H ((k + 2) ^ 2 * 2 ^ k) := by
  obtain ⟨cU, hU⟩ := hU
  obtain ⟨Cz, Az, hCz, hAz, hrem⟩ := remove_biased_part k
  refine ⟨cU + k + 1, Cz, Az, hCz, hAz, ?_⟩
  intro p _ ι _ _ hk G _ _ _ H _ _ P hP I hIP hmax r' s D hs hDh hDd
  have hL : 0 < (k + 2) ^ 2 * 2 ^ k := by positivity
  set c : ℕ := cU + k + 1 with hc
  by_cases hI : I = ∅
  · -- `P = {∅}`: no components
    subst hI
    have hs0 : s = 0 := by
      by_contra hne
      have j : Fin s := ⟨0, Nat.pos_of_ne_zero hne⟩
      have h1 : D.supp j ∈ P := hDd j
      have h2 : D.supp j = ∅ := hmax _ h1 (Finset.empty_subset _)
      obtain ⟨i, hi⟩ := hDh j
      rw [h2] at hi
      exact absurd hi (Finset.notMem_empty _)
    subst hs0
    refine ⟨0, D, Nat.zero_le _, hDh, fun j => j.elim0, extOp_of_subset (fun x hx => hx) H hL⟩
  · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.1 hI
    obtain ⟨sV, sA, V, α, hsum, hV1, hα, hV2, hDz⟩ := split_by_supp D I
    have hVh : V.IsHomogeneous := by
      intro j
      obtain ⟨j', h1, _⟩ := hV2 j
      rw [h1]; exact hDh j'
    have hVd : V.IsDependent (P \ {I}) := by
      intro j
      obtain ⟨j', h1, h2⟩ := hV1 j
      rw [h1]
      exact ⟨hDd j', h2⟩
    have hVI : ∀ j, ¬ I ⊆ V.supp j := by
      intro j hIj
      have hj := hVd j
      exact hj.2 (hmax _ hj.1 hIj)
    have hpos := etaOf_pos p c r'
    set η : ℝ := etaOf p c r' with hη
    obtain ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, h4, h5⟩ := quasirandom_split_full η α.comp V
    have hsr : sV + m + t ≤ r' := by omega
    set β : MixedLinearMap p G m := combMap I α hα lam with hβdef
    have hβs : ∀ j, β.supp j = I := fun _ => rfl
    have hβc : ∀ j, β.comp j = comb α.comp (lam j) := fun _ => rfl
    set ρ : Fin t → (∀ i, G i) → ZMod p := fun j => comb α.comp (mu j) with hρdef
    have hρ : ∀ l, IsFormOn p I (ρ l) := fun l => isFormOn_comb_map I α hα _
    have hSD : D.zeroSet = (V.append β).zeroSet ∩ {x | ∀ l, ρ l x = 0} := by
      rw [hDz, MixedLinearMap.zeroSet_append]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      have := h4 x
      have hax : x ∈ α.zeroSet ↔ ∀ l, α.comp l x = 0 := Iff.rfl
      have hbx : x ∈ β.zeroSet ↔ ∀ i, comb α.comp (lam i) x = 0 := Iff.rfl
      rw [hax, this, hbx]
      tauto
    have hIk : I.card ≤ k + 1 := by
      have := Finset.card_le_univ I
      omega
    have hbias : ∀ l, ¬ IsQuasirandomWrt p η (β.comp l) V := fun l => by rw [hβc]; exact hB l
    have hβI : ∀ l, IsFormOn p I (β.comp l) := fun l => by rw [hβc]; exact isFormOn_comb_map I α hα _
    have hcodim : ∀ (t' : ℕ), t' ≤ r' → ∀ (r : ℕ), (r : ℝ) ≤ sV + t' * sV +
        m * (Cz * (1 + Real.log (2 / η)) ^ Az) → r ≤ Rcod p c Cz Az r' := by
      intro t' ht' r hr
      have h1 : (r : ℝ) ≤ ((r' + r' * r' + r' * ⌈Cz * (1 + Real.log (2 / η)) ^ Az⌉₊ : ℕ) : ℝ) := by
        refine hr.trans ?_
        push_cast
        have hsV : (sV : ℝ) ≤ r' := by exact_mod_cast (by omega : sV ≤ r')
        have hm' : (m : ℝ) ≤ r' := by exact_mod_cast (by omega : m ≤ r')
        have ht'' : (t' : ℝ) ≤ r' := by exact_mod_cast ht'
        have hc0 : (0 : ℝ) ≤ Cz * (1 + Real.log (2 / η)) ^ Az := by
          have : 0 ≤ 1 + Real.log (2 / η) := by
            have : (1 : ℝ) ≤ 2 / η := by
              rw [le_div_iff₀ hpos]
              have hη1 : η ≤ 1 := by
                rw [hη]; unfold etaOf
                exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
              linarith
            have := Real.log_nonneg this
            linarith
          positivity
        have hce : Cz * (1 + Real.log (2 / η)) ^ Az ≤ ⌈Cz * (1 + Real.log (2 / η)) ^ Az⌉₊ := Nat.le_ceil _
        have h2 : (t' : ℝ) * sV ≤ r' * r' := mul_le_mul ht'' hsV (by positivity) (by positivity)
        have h3 : (m : ℝ) * (Cz * (1 + Real.log (2 / η)) ^ Az) ≤ r' * ⌈Cz * (1 + Real.log (2 / η)) ^ Az⌉₊ :=
          mul_le_mul hm' hce hc0 (by positivity)
        linarith
      have : r ≤ r' + r' * r' + r' * ⌈Cz * (1 + Real.log (2 / η)) ^ Az⌉₊ := by exact_mod_cast h1
      exact this
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · -- no quasirandom forms: `D' ⊆ D`
      subst ht0
      obtain ⟨rZ, ζ, r, D', hr, hζh, hζs, hD'h, hD'd, hD'z, hD'β⟩ := hrem p G hP hIP hmax hi₀ hIk V hVh hVd
        (t' := 0) (fun l => l.elim0) (fun l => l.elim0) (m := m) (fun l => β.comp l) hβI η hpos hbias
      refine ⟨r, D', hcodim 0 (Nat.zero_le _) r hr, hD'h, hD'd, ?_⟩
      refine extOp_of_subset (fun x hx => ?_) H hL
      rw [hD'z] at hx
      rw [hSD]
      refine ⟨?_, fun l => l.elim0⟩
      rw [MixedLinearMap.zeroSet_append]
      exact ⟨hx.1.1, fun l => hD'β x (by rw [hD'z]; exact hx) l⟩
    · -- quasirandom forms: `ExtToU`
      have hηc : ∀ n : ℕ, n ≤ c * ((r' + 1) * (r' + 1)) → η ≤ ((p : ℝ) ^ n)⁻¹ := fun n hn => etaOf_le p c r' n hn
      have hηA : η ≤ ((p : ℝ) ^ ((Fintype.card ι + 1) * sV + m + t))⁻¹ := by
        refine hηc _ ?_
        rw [hk]
        have h1 : (k + 1) * sV + m + t ≤ (k + 1) * r' := by
          have : (k + 1) * (sV + m + t) ≤ (k + 1) * r' := Nat.mul_le_mul_left _ hsr
          nlinarith
        calc (k + 1) * sV + m + t ≤ (k + 1) * r' := h1
          _ ≤ c * r' := Nat.mul_le_mul_right _ (by omega)
          _ ≤ c * ((r' + 1) * (r' + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      have hq : ∀ (l : Fin t) (cc : Fin t → ZMod p) (μ : Fin sV → ZMod p) (ν : Fin m → ZMod p), cc l = 1 →
          ‖𝔼 x, ep p (∑ l', cc l' * ρ l' x + ∑ j, μ j * V.comp j x + ∑ j, ν j * β.comp j x)‖ < η := by
        intro l cc μ ν hcc
        have hne : cc ≠ 0 := fun h => by simp [h] at hcc
        have := h5 cc hne μ ν
        convert this using 4 with x
        simp only [hβc, hρdef]
        ring
      obtain ⟨e, hed, he, heρ⟩ := claim_independent_points hi₀ V hVh (fun j => β.comp j) ρ hβI hρ hηA hq
      have hq2 := qrMap_append_of_split (η := η) α.comp V lam mu h5 β hβc
      obtain ⟨rZ, ζ, r, D', hr, hζh, hζs, hD'h, hD'd, hD'z, hD'β⟩ := hrem p G hP hIP hmax hi₀ hIk V hVh hVd
        (t' := t) e (fun l => (he l).1) (m := m) (fun l => β.comp l) hβI η hpos hbias
      refine ⟨r, D', hcodim t (by omega) r hr, hD'h, hD'd, ?_⟩
      have hηU : η ≤ ((p : ℝ) ^ (cU * ((sV + 1) * (m + t + 1))))⁻¹ := by
        refine hηc _ ?_
        calc cU * ((sV + 1) * (m + t + 1)) ≤ c * ((sV + 1) * (m + t + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ c * ((r' + 1) * (r' + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      have hmain := hU p ι hk G H I i₀ hi₀ V hVh hVI β hβs ρ hρ ht0 η hpos hηU hq2 e hed he heρ
      rw [hSD]
      refine hmain.mono_right ?_
      intro x hx
      rw [hD'z] at hx
      exact ⟨hx.1, fun j => hD'β x (by rw [hD'z]; exact hx) j⟩

end Wire

end RestrictedAPInverse.Mil26E
