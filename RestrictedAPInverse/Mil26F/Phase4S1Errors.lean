module

public import RestrictedAPInverse.Mil26F.Phase4S1Rounds

/-!
# [Mil26] Phase 4, `ph4step1`: the error functions

Error functions in `ph4step1` (arXiv:2609.33733v2/multihom2.tex L1807-L1817).

* `ph4x_errors`: the maximal family `q_1, …, q_m` (L1811), the bound `m ≤ 2/δ²` and the final application of
  `lin-sys-vanishing` (L1811-L1817). The codimension parameter of that application is `s + (2d) r̂` (the variety
  `W_c ∩ V̂_{q_1} ∩ ⋯ ∩ V̂_{q_{2d}}`), where the source prints `5 s̃`.
* `ph4x_dens_comp`, `ph4x_log_dens`, `ph4x_dens_claim`, `ph4x_pow_nat`, `ph4x_small`, `ph4x_m_bound`, `ph4x_log_sq`: arithmetic of
  the densities `(c/2)^e`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Dens

variable {c : ℝ}

lemma ph4x_pow_nat (hc : 0 < c) (a : ℝ) (m : ℕ) : ((c / 2) ^ a) ^ m = (c / 2) ^ ((m : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]

lemma ph4x_dens_comp (hc : 0 < c) (hc1 : c ≤ 1) {e D : ℝ} (hD : 0 ≤ D) :
    (c / 2) ^ ((e + 1) * D) ≤ ((c / 2) ^ e / 2) ^ D := by
  have hc2 : 0 < c / 2 := by positivity
  rw [Real.rpow_mul hc2.le]
  refine Real.rpow_le_rpow (by positivity) ?_ hD
  rw [Real.rpow_add hc2, Real.rpow_one]
  have h1 : 0 < (c / 2) ^ e := Real.rpow_pos_of_pos hc2 _
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 hc1)]

lemma ph4x_log_dens (hc : 0 < c) (hc1 : c ≤ 1) (e : ℝ) :
    Real.log (2 / (c / 2) ^ e) ≤ (e + 1) * Real.log (2 / c) := by
  have hc2 : 0 < c / 2 := by positivity
  rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos hc2 _).ne', Real.log_rpow hc2]
  have h1 : Real.log (c / 2) = - Real.log (2 / c) := by rw [← Real.log_inv, inv_div]
  have h2 : Real.log 2 ≤ Real.log (2 / c) := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc]; linarith)
  rw [h1]
  nlinarith

lemma ph4x_dens_claim (hc : 0 < c) (hc1 : c ≤ 1) (a b : ℝ) (E : ℕ) :
    (c / 2) ^ ((2 * a + 2 * b + 2) * E) ≤ (((c / 2) ^ a) ^ 2 * ((c / 2) ^ b) ^ 2 / 4) ^ E := by
  have hc2 : 0 < c / 2 := by positivity
  have e1 := ph4x_pow_nat hc a 2
  have e2 := ph4x_pow_nat hc b 2
  push_cast at e1 e2
  have h3 : (c / 2) ^ (2 * a + 2 * b + 2) ≤ (c / 2) ^ (2 * a) * (c / 2) ^ (2 * b) / 4 := by
    rw [Real.rpow_add hc2, Real.rpow_add hc2, Real.rpow_two]
    have h4 : (c / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hp : 0 < (c / 2) ^ (2 * a) * (c / 2) ^ (2 * b) := by positivity
    nlinarith
  rw [Real.rpow_mul hc2.le, Real.rpow_natCast, e1, e2]
  exact pow_le_pow_left₀ (by positivity) h3 E

lemma ph4x_small (hc : 0 < c) (hc1 : c ≤ 1) (e : ℝ) {N : ℝ} (hN0 : 0 ≤ N) (hN : N < 8 / (c / 2) ^ e) :
    (c / 2) ^ (e + 3) * N ≤ 1 := by
  have hc2 : 0 < c / 2 := by positivity
  have hA : 0 < (c / 2) ^ e := Real.rpow_pos_of_pos hc2 _
  rw [lt_div_iff₀ hA] at hN
  have e3 : (c / 2) ^ (e + 3) = (c / 2) ^ e * (c / 2) ^ 3 := by
    rw [Real.rpow_add hc2]
    norm_num
  rw [e3]
  have h3 : (c / 2) ^ 3 ≤ 1 / 8 := by
    have : (c / 2) ^ 3 = c ^ 3 / 8 := by ring
    rw [this]
    have : c ^ 3 ≤ 1 := pow_le_one₀ hc.le hc1
    linarith
  have h4 : 0 ≤ (c / 2) ^ 3 := by positivity
  nlinarith [mul_nonneg hN0 hA.le]

lemma ph4x_m_bound (hc : 0 < c) (hc1 : c ≤ 1) (e : ℝ) :
    2 / ((c / 2) ^ e) ^ 2 ≤ (2 / c) ^ (2 * e + 1) := by
  have hc2 : 0 < c / 2 := by positivity
  have e1 := ph4x_pow_nat hc e 2
  push_cast at e1
  have h : (2 / c) = (c / 2)⁻¹ := by rw [inv_div]
  have hA : 0 < (c / 2) ^ (2 * e) := Real.rpow_pos_of_pos hc2 _
  have h2 : (2 : ℝ) ≤ (c / 2)⁻¹ := by
    rw [inv_div, le_div_iff₀ hc]
    linarith
  rw [e1, h, Real.inv_rpow hc2.le, Real.rpow_add hc2, Real.rpow_one, mul_inv, div_eq_mul_inv]
  nlinarith [inv_pos.2 hA]

lemma ph4x_log_sq (hc : 0 < c) (hc1 : c ≤ 1) (e : ℝ) :
    Real.log (((c / 2) ^ e) ^ 2 / 2)⁻¹ ≤ (2 * e + 1) * Real.log (2 / c) := by
  have hc2 : 0 < c / 2 := by positivity
  have hA : 0 < (c / 2) ^ e := Real.rpow_pos_of_pos hc2 _
  rw [Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_rpow hc2]
  have h1 : Real.log (c / 2) = - Real.log (2 / c) := by rw [← Real.log_inv, inv_div]
  have h2 : Real.log 2 ≤ Real.log (2 / c) := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc]; linarith)
  rw [h1]
  push_cast
  nlinarith

end Dens

/-- **The error functions of `ph4step1`** ([Mil26] L1811-L1817). Let `(V̂_a)` be a linear system of codimension `r`, `s`, `ma`
(the length `2d` of the tuples `q`), `n ≥ 1` (additive `(n+1)`-tuples `b`) and `δ ∈ (0, 1]`. There is a homogeneous variety
`Z` of codimension `≤ C (r + (s + ma·r) + log (δ²/2)⁻¹)^D` such that: if for every `q ∈ Q` the collection `𝒵 q` of additive
`(n+1)`-tuples has at least `δ |G_0|^n` elements `b`, each with `∑ (-1)^i φ_{q_i} = ∑ (-1)^i φ_{b_i}` on `W ∩ ⋂ V̂_{q_i} ∩ ⋂ V̂_{b_i}`
and `ψ_q = ∑ (-1)^i φ_{b_i}` on `W ∩ ⋂ V̂_{b_i}`, then there is `F ⊆ Q` with `|F| ≤ 2/δ²` such that every `q ∈ Q` has some
`q' ∈ F` with `∑ (-1)^i φ_{q_i} - ψ_{q'} = 0` on `W ∩ Z ∩ ⋂ V̂_{q_i}`. `C, D` depend on `p, k, n`. -/
theorem ph4x_errors (k : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (r : ℕ) (β : LinSys p G₀ G r)
        (s ma : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∃ (t : ℕ) (Z : MixedLinearMap p G t), Z.IsHomogeneous ∧
          (t : ℝ) ≤ C * ((r : ℝ) + ((s + ma * r : ℕ) : ℝ) + Real.log (δ ^ 2 / 2)⁻¹) ^ D ∧
          ∀ (W : MixedLinearMap p G s), W.IsHomogeneous → ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H]
            (φ : G₀ → (∀ i, G i) → H), (∀ x, IsMultilinearOn (W.zeroSet ∩ β.zeroSet x) (φ x)) →
            ∀ (Q : Finset (Fin ma → G₀)) (𝒵 : (Fin ma → G₀) → Finset (Fin (n + 1) → G₀))
              (ψ : (Fin ma → G₀) → (∀ i, G i) → H),
              (∀ q ∈ Q, IsMultilinearOn W.zeroSet (ψ q)) →
              (∀ q ∈ Q, δ * (Fintype.card G₀ : ℝ) ^ n ≤ (𝒵 q).card ∧ ∀ b ∈ 𝒵 q, altSum b = 0 ∧
                (∀ z ∈ W.zeroSet, (∀ i, z ∈ β.zeroSet (q i)) → (∀ j, z ∈ β.zeroSet (b j)) →
                  altMap φ q z = altMap φ b z) ∧
                (∀ z ∈ W.zeroSet, (∀ j, z ∈ β.zeroSet (b j)) → ψ q z = altMap φ b z)) →
              ∃ F ⊆ Q, (F.card : ℝ) ≤ 2 / δ ^ 2 ∧ ∀ q ∈ Q, ∃ q' ∈ F,
                ∀ z ∈ W.zeroSet, z ∈ Z.zeroSet → (∀ i, z ∈ β.zeroSet (q i)) → altMap φ q z - ψ q' z = 0 := by
  classical
  obtain ⟨C, D, hC, hD, h⟩ := lin_sys_vanishing_tuple (Fin k) p n hn
  refine ⟨C, D, hC, hD, ?_⟩
  intro G _ _ _ G₀ _ _ _ r β s ma δ hδ hδ1
  have hcv : 0 < δ ^ 2 / 2 := by positivity
  have hcv1 : δ ^ 2 / 2 ≤ 1 := by
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    linarith
  obtain ⟨t, Z, hZ, ht, hv⟩ := h G G₀ r β (s + ma * r) (δ ^ 2 / 2) hcv hcv1
  refine ⟨t, Z, hZ, ht, ?_⟩
  intro W hW H _ _ φ hφ Q 𝒵 ψ hψ h𝒵
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set Ω : Finset (Fin (n + 1) → G₀) := Finset.univ.filter fun b => altSum b = 0 with hΩ
  have hΩcard : (Ω.card : ℝ) ≤ N ^ n := ph4t_card_additive Ω (fun w hw => (Finset.mem_filter.1 hw).2)
  obtain ⟨F, hFQ, hFcard, hF⟩ := ph4t_max_family Q 𝒵 Ω hδ (pow_pos hN0 n) hΩcard
    (fun q hq => ⟨fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, ((h𝒵 q hq).2 b hb).1⟩, (h𝒵 q hq).1⟩)
  refine ⟨F, hFQ, hFcard, fun q hq => ?_⟩
  obtain ⟨q', hq'F, hint⟩ := hF q hq
  refine ⟨q', hq'F, ?_⟩
  have hWq : (W.append (linSysAt (β.tuple ma) q)).IsHomogeneous :=
    ph4s1_isHomogeneous_append hW (isHomogeneous_linSysAt _ _)
  have hml : IsMultilinearOn (W.append (linSysAt (β.tuple ma) q)).zeroSet (fun z => altMap φ q z - ψ q' z) := by
    refine mlonS_sub (ph4t_mlon_altMap φ q fun j => (hφ (q j)).mono ?_) ((hψ q' (hFQ hq'F)).mono ?_)
    · intro x hx
      rw [ph4g_mem_appendTuple] at hx
      exact ⟨hx.1, hx.2 j⟩
    · intro x hx
      rw [ph4g_mem_appendTuple] at hx
      exact hx.1
  have hvan := hv _ hWq H _ hml (by
    refine hint.trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn Fin.init ?_ ?_))
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_inter] at hb
      obtain ⟨hb1, hb2⟩ := hb
      obtain ⟨hbadd, hbq, -⟩ := (h𝒵 q hq).2 b hb1
      obtain ⟨-, -, hbψ⟩ := (h𝒵 q' (hFQ hq'F)).2 b hb2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx hxτ => ?_⟩
      rw [ph4g_mem_appendTuple] at hx
      have hxb : ∀ j, x ∈ β.zeroSet (b j) := by
        have := ph4t_ext_mem β (Fin.init b) hxτ
        rwa [ph4t_ext_init hbadd] at this
      show altMap φ q x - ψ q' x = 0
      rw [hbq x hx.1 hx.2 hxb, hbψ x hx.1 hxb, sub_self]
    · intro b hb b' hb' hbb
      rw [Finset.mem_coe, Finset.mem_inter] at hb hb'
      rw [← ph4t_ext_init ((h𝒵 q hq).2 b hb.1).1, ← ph4t_ext_init ((h𝒵 q hq).2 b' hb'.1).1, hbb])
  intro z hzW hzZ hzq
  exact hvan z ((ph4g_mem_appendTuple W β q z).2 ⟨hzW, hzq⟩) hzZ

end RestrictedAPInverse.Mil26F
