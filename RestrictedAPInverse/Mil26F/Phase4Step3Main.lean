module

public import RestrictedAPInverse.Mil26F.Phase4Step3Cover
public import RestrictedAPInverse.Mil26F.Phase4Step3Func
public import RestrictedAPInverse.Mil26F.Phase4Step1Defs

/-!
# [Mil26] Phase 4: Proposition `ph4step3`, getting variety-respected additive quadruples

Proposition `ph4step3` (arXiv:2609.33733v2/multihom2.tex L1927-L1931, proof L1935-L1958) with the steps
the iterated dichotomy (`ph4s3_points`), the test vectors (`ph4s3_functionals`), the random `μ` and
the claim of vanishing on `Z`.

* `ph4step3`: the proposition in the form the proof gives: from the `ψ_j`-covering of every additive
  `2d`-tuple, there is `X ⊆ G_0` of density `≥ p^{-K (⌊log₂ m⌋ + r + 1)^2}` such that every additive `2d`-tuple in `X`
  satisfies `∑ (-1)^i φ_{x_i} = 0` on `Z ∩ V_{x_1} ∩ ⋯ ∩ V_{x_{2d}}`, where `Z ⊆ W` is **one** homogeneous variety of
  codimension `≤ K' (r+1)^B'` (depending on `W` only), not the `ℓ r^{O(1)}` of the source (`Z = ⋂ Z_i`).
* `ph4step3_respected`: the same in the format of `Mil26.def-variety-respected`: for the system of MM-maps
  `(φ_x : Z ∩ V_x → H)` every additive `2d`-tuple in `X` is `IsVarietyRespected`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

/-- `log m ≤ ⌊log₂ m⌋ + 1`. -/
lemma ph4s3_log_le (m : ℕ) : Real.log m ≤ (Nat.log 2 m : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp
  · have h1 : (m : ℝ) < 2 ^ (Nat.log 2 m + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
    have h2 : Real.log m ≤ Real.log (2 ^ (Nat.log 2 m + 1)) :=
      Real.log_le_log (by exact_mod_cast h0) h1.le
    rw [Real.log_pow] at h2
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h4 : ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 m + 1 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) h3
    push_cast at h2 h4
    linarith

open Classical in
/-- **`Mil26.ph4step3`** ([Mil26] L1927-L1931; proof L1935-L1958), with repairs of the printed text.

Let `(φ_x : W ∩ V_x → H)_{x ∈ G_0}` be a system (`V_x = α(x, ·)` a linear system of varieties of codimension `r`, `W` a
homogeneous variety of codimension `r`) and `ψ_1, …, ψ_m : W → H` maps multilinear on `W` such that every additive
`2d`-tuple `x_{[2d]}` has some `j` with `∑ (-1)^i φ_{x_i} - ψ_j = 0` on `W ∩ V_{x_1} ∩ ⋯ ∩ V_{x_{2d}}`. Then there are a
homogeneous variety `Z ⊆ W` of codimension `≤ K' (r+1)^B'` and `X ⊆ G_0` with `|X| ≥ p^{-K (⌊log₂ m⌋ + r + 1)^2} |G_0|`
such that for every additive `2d`-tuple in `X`, `∑ (-1)^i φ_{x_i} = 0` on `Z ∩ V_{x_1} ∩ ⋯ ∩ V_{x_{2d}}`.

Constants: `K` depends on `k` only (not on `p`, `d`, the spaces or the system); `K', B'` on `p` and `k` (the polynomial
bound of the dichotomy). The source's `(log m + r)^{O(1)}` is read as `K (⌊log₂ m⌋ + r + 1)^2`, so that the bound is
meaningful for `m ≤ 1`, `r = 0`. -/
theorem ph4step3 (k : ℕ) :
    ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∃ K' B' : ℕ,
      ∀ (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r),
        W.IsHomogeneous → ∀ (φ : G₀ → (∀ i, G i) → H) (m d : ℕ) (ψ : Fin m → (∀ i, G i) → H),
        (∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) → (∀ j, IsMultilinearOn W.zeroSet (ψ j)) →
        (∀ x : Fin (2 * d) → G₀, IsAdditiveTuple x → ∃ j, ∀ y ∈ W.zeroSet, (∀ i, y ∈ α.zeroSet (x i)) →
          altMap φ x y - ψ j y = 0) →
        ∃ (X : Finset G₀) (t : ℕ) (Z : MixedLinearMap p G t), Z.IsHomogeneous ∧ t ≤ K' * (r + 1) ^ B' ∧
          Z.zeroSet ⊆ W.zeroSet ∧
          ((p : ℝ) ^ (K * (Nat.log 2 m + r + 1) ^ 2))⁻¹ * (Fintype.card G₀ : ℝ) ≤ X.card ∧
          ∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X) → IsAdditiveTuple x →
            ∀ y ∈ Z.zeroSet, (∀ i, y ∈ α.zeroSet (x i)) → altMap φ x y = 0 := by
  obtain ⟨Λ, hΛ1, hpts⟩ := ph4s3_points k
  refine ⟨Λ + 1, fun p _ => ?_⟩
  obtain ⟨K', B', hK⟩ := hpts p
  refine ⟨K', B', fun ι _ _ hk G _ _ _ H _ _ G₀ _ _ r W α hW φ m d ψ hφ hψ hyp => ?_⟩
  obtain ⟨t, Z, htZ, hZh, hZW, hmain⟩ := hK ι hk G H W hW
  obtain ⟨F, hFcard, hF⟩ := hmain m ψ hψ
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- the maps that are nonzero at a point of `F`, and the test functionals
  set Jset : Finset (Fin m) := Finset.univ.filter (fun j => ∃ x ∈ F, x ∈ W.zeroSet ∧ ψ j x ≠ 0) with hJset
  have hex : ∀ j ∈ Jset, ∃ x ∈ F, x ∈ W.zeroSet ∧ ψ j x ≠ 0 := fun j hj => (Finset.mem_filter.1 hj).2
  choose! xs hxsF hxsW hxsψ using hex
  set n : ℕ := Nat.log p m + 1 with hn
  have hJcard : Fintype.card Jset < p ^ n := by
    rw [Fintype.card_coe]
    calc Jset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
      _ < p ^ n := Nat.lt_pow_succ_log_self hp m
  obtain ⟨g, hg⟩ := ph4s3_functionals n (fun j : Jset => ψ j (xs j))
    (fun j => hxsψ j j.2) hJcard
  -- the subgroup `U`
  let T : G₀ →+ (F → Fin r → ZMod p) := AddMonoidHom.mk' (fun a x j => α.comp j a x)
    (fun a b => by funext x j; exact α.additive j x a b)
  have hUdef : ∀ a, a ∈ T.ker ↔ ∀ x ∈ F, x ∈ α.zeroSet a := by
    intro a
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro h x hx j
      exact congrFun (congrFun h ⟨x, hx⟩) j
    · intro h
      funext x j
      exact h x.1 x.2 j
  have hUcard : Fintype.card G₀ ≤ (Finset.univ.filter fun a : G₀ => ∀ x ∈ F, x ∈ α.zeroSet a).card *
      p ^ (F.card * r) := by
    have h := AddSubgroup.card_ker_mul_card_range T
    have h1 : Nat.card T.range ≤ p ^ (F.card * r) := by
      calc Nat.card T.range ≤ Nat.card (F → Fin r → ZMod p) := Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = p ^ (F.card * r) := by
          rw [Nat.card_eq_fintype_card]
          simp [Fintype.card_pi, ZMod.card, ← pow_mul, mul_comm]
    have h2 : Nat.card T.ker = (Finset.univ.filter fun a : G₀ => ∀ x ∈ F, x ∈ α.zeroSet a).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hUdef), Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h3 : Nat.card G₀ = Fintype.card G₀ := Nat.card_eq_fintype_card
    rw [h2, h3] at h
    rw [← h]
    exact Nat.mul_le_mul_left _ h1
  -- the pigeonhole on the values `h_i(φ_a(x))`
  set U : Finset G₀ := Finset.univ.filter fun a : G₀ => ∀ x ∈ F, x ∈ α.zeroSet a with hU
  obtain ⟨μ, -, hμ⟩ := ph4s3_fiber U (Finset.univ : Finset (F → Fin n → ZMod p)) Finset.univ_nonempty
    (fun a => fun x i => g i (φ a x)) (fun a _ => Finset.mem_univ _)
  set X : Finset G₀ := U.filter (fun a => (fun x i => g i (φ a x) : F → Fin n → ZMod p) = μ) with hX
  have hXU : ∀ a ∈ X, a ∈ U := fun a ha => (Finset.mem_filter.1 ha).1
  have hXval : ∀ a ∈ X, ∀ (x : ∀ i, G i) (hx : x ∈ F) (i : Fin n), g i (φ a x) = μ ⟨x, hx⟩ i := fun a ha x hx i =>
    congrFun (congrFun (Finset.mem_filter.1 ha).2 ⟨x, hx⟩) i
  refine ⟨X, t, Z, hZh, htZ, hZW, ?_, ?_⟩
  · -- the size of `X`
    set N : ℕ := F.card * r + F.card * n with hN
    have hX1 : (U.card : ℝ) / ((p : ℝ) ^ (F.card * n)) ≤ X.card := by
      have := hμ
      simpa [Fintype.card_pi, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm] using this
    have hG : (Fintype.card G₀ : ℝ) ≤ X.card * (p : ℝ) ^ N := by
      have h1 : (Fintype.card G₀ : ℝ) ≤ U.card * (p : ℝ) ^ (F.card * r) := by exact_mod_cast hUcard
      have hpn : (0 : ℝ) < (p : ℝ) ^ (F.card * n) := by positivity
      have h2 : (U.card : ℝ) ≤ X.card * (p : ℝ) ^ (F.card * n) := by
        rwa [div_le_iff₀ hpn] at hX1
      calc (Fintype.card G₀ : ℝ) ≤ U.card * (p : ℝ) ^ (F.card * r) := h1
        _ ≤ (X.card * (p : ℝ) ^ (F.card * n)) * (p : ℝ) ^ (F.card * r) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = X.card * (p : ℝ) ^ N := by rw [hN, pow_add]; ring
    -- `N ≤ K (⌊log₂ m⌋ + r + 1)^2`
    have hFbound : F.card ≤ Λ * (Nat.log 2 m + 1) + 1 := by
      have h1 : (F.card : ℝ) ≤ Λ * ((Nat.log 2 m : ℝ) + 1) + 1 := by
        refine hFcard.trans ?_
        have := ph4s3_log_le m
        have hΛ0 : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
        nlinarith
      exact_mod_cast h1
    have hnle : n ≤ Nat.log 2 m + 1 := by
      have : Nat.log p m ≤ Nat.log 2 m := Nat.log_anti_left (by norm_num) (Fact.out : p.Prime).two_le
      omega
    have hNle : N ≤ (Λ + 1) * (Nat.log 2 m + r + 1) ^ 2 := by
      have h1 : F.card ≤ (Λ + 1) * (Nat.log 2 m + r + 1) := by nlinarith
      have h2 : r + n ≤ Nat.log 2 m + r + 1 := by omega
      calc N = F.card * (r + n) := by rw [hN]; ring
        _ ≤ ((Λ + 1) * (Nat.log 2 m + r + 1)) * (Nat.log 2 m + r + 1) := Nat.mul_le_mul h1 h2
        _ = _ := by ring
    have hpN : (p : ℝ) ^ N ≤ (p : ℝ) ^ ((Λ + 1) * (Nat.log 2 m + r + 1) ^ 2) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.le) hNle
    have hppos : (0 : ℝ) < (p : ℝ) ^ ((Λ + 1) * (Nat.log 2 m + r + 1) ^ 2) := by positivity
    rw [inv_mul_le_iff₀ hppos]
    calc (Fintype.card G₀ : ℝ) ≤ X.card * (p : ℝ) ^ N := hG
      _ ≤ X.card * (p : ℝ) ^ ((Λ + 1) * (Nat.log 2 m + r + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hpN (Nat.cast_nonneg _)
      _ = _ := by ring
  · -- the claim: vanishing on `Z`
    intro x hxX hadd y hyZ hyV
    obtain ⟨j, hj⟩ := hyp x hadd
    have hyW : y ∈ W.zeroSet := hZW hyZ
    have h1 : altMap φ x y = ψ j y := sub_eq_zero.1 (hj y hyW hyV)
    rcases hF j with ⟨x₀, hx₀F, hx₀W, hx₀ψ⟩ | hvan
    · -- `ψ_j(x₀) ≠ 0` for a point of `F`: contradiction with the functionals
      exfalso
      have hjJ : j ∈ Jset := Finset.mem_filter.2 ⟨Finset.mem_univ _, x₀, hx₀F, hx₀W, hx₀ψ⟩
      obtain ⟨i', hi'⟩ := hg ⟨j, hjJ⟩
      have hx₀V : ∀ i, xs j ∈ α.zeroSet (x i) := fun i => (Finset.mem_filter.1 (hXU _ (hxX i))).2 _ (hxsF j hjJ)
      have h2 := hj (xs j) (hxsW j hjJ) hx₀V
      have h3 : g i' (altMap φ x (xs j)) = 0 := by
        simp only [altMap, map_sum, map_zsmul]
        have : ∀ i, g i' (φ (x i) (xs j)) = μ ⟨xs j, hxsF j hjJ⟩ i' := fun i => hXval _ (hxX i) _ (hxsF j hjJ) i'
        simp only [this]
        rw [← Finset.sum_smul, ph4s3_alt_sum_zero d, zero_smul]
      have h4 : g i' (ψ j (xs j)) = 0 := by
        have := sub_eq_zero.1 h2
        rw [← this]; exact h3
      exact hi' h4
    · rw [h1]
      exact hvan y hyZ

open Classical in
/-- **`Mil26.ph4step3`** in the format of `Mil26.def-variety-respected` ([Mil26] L1342): for the system of MM-maps
`Φ_x = φ_x : W ∩ V_x → H` (given as `MMMap`s, `hdom`), the conclusion of `ph4step3` says that every additive `2d`-tuple in
`X` is variety-respected for the restricted system `(φ_x : Z ∩ V_x → H)_{x ∈ G_0}` (`Φ'`, MM-`(t+r)`-maps). This is the
reading of "all additive `2d`-tuples in `X` are variety-respected" that the proof gives (the variety is `Z`,
not `W`). -/
theorem ph4step3_respected (k : ℕ) :
    ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∃ K' B' : ℕ,
      ∀ (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r),
        W.IsHomogeneous → ∀ (Φ : G₀ → MMMap p G H (r + r)),
        (∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
        ∀ (m d : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ j, IsMultilinearOn W.zeroSet (ψ j)) →
        (∀ x : Fin (2 * d) → G₀, IsAdditiveTuple x → ∃ j, ∀ y ∈ W.zeroSet, (∀ i, y ∈ α.zeroSet (x i)) →
          altMap (fun a => (Φ a).toFun) x y - ψ j y = 0) →
        ∃ (X : Finset G₀) (t : ℕ) (Z : MixedLinearMap p G t) (Φ' : G₀ → MMMap p G H (t + r)),
          Z.IsHomogeneous ∧ t ≤ K' * (r + 1) ^ B' ∧ Z.zeroSet ⊆ W.zeroSet ∧
          (∀ x, (Φ' x).toFun = (Φ x).toFun) ∧ (∀ x, (Φ' x).dom.zeroSet = Z.zeroSet ∩ α.zeroSet x) ∧
          ((p : ℝ) ^ (K * (Nat.log 2 m + r + 1) ^ 2))⁻¹ * (Fintype.card G₀ : ℝ) ≤ X.card ∧
          ∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X) → IsAdditiveTuple x → IsVarietyRespected Φ' x := by
  obtain ⟨K, hK⟩ := ph4step3 k
  refine ⟨K, fun p _ => ?_⟩
  obtain ⟨K', B', hKB⟩ := hK p
  refine ⟨K', B', fun ι _ _ hk G _ _ _ H _ _ G₀ _ _ r W α hW Φ hdom m d ψ hψ hyp => ?_⟩
  have hφ : ∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (fun z => (Φ x).toFun z) := by
    intro x
    have := (Φ x).isMultilinearOn
    rw [hdom x] at this
    exact this
  obtain ⟨X, t, Z, hZh, htZ, hZW, hX, hres⟩ := hKB ι hk G H G₀ W α hW (fun a => (Φ a).toFun) m d ψ hφ hψ hyp
  have hφZ : ∀ x, IsMultilinearOn (Z.zeroSet ∩ α.zeroSet x) (fun z => (Φ x).toFun z) :=
    fun x => (hφ x).mono (Set.inter_subset_inter_left _ hZW)
  refine ⟨X, t, Z, sysMMMap Z α (fun a => (Φ a).toFun) hφZ, hZh, htZ, hZW, fun x => rfl,
    fun x => sysMMMap_dom_zeroSet Z α (fun a => (Φ a).toFun) hφZ x, hX, ?_⟩
  intro x hxX hadd y hy
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp
  · have hy0 := hy ⟨0, by omega⟩
    rw [sysMMMap_dom_zeroSet] at hy0
    have hyV : ∀ i, y ∈ α.zeroSet (x i) := fun i => by
      have := hy i
      rw [sysMMMap_dom_zeroSet] at this
      exact this.2
    exact hres x hxX hadd y hy0.1 hyV

end RestrictedAPInverse.Mil26F
