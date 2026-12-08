module

public import RestrictedAPInverse.Mil26F.Phase4S1Glue

/-!
# [Mil26] Phase 4, `ph4step1`: the extension claim

Extension claim of `ph4step1` (arXiv:2609.33733v2/multihom2.tex L1793-L1795, proof L1797-L1805), in the form
for a general tuple length `L = n + 1` (it is used with `L = 4` and `L = 6d`).

* `Ph4Chain α φ X' X S L κ`: the property of the set `X'` given by the abstract Balog-Szemerédi-Gowers theorem and the chain
  equality (L1769-L1780): every additive `L`-tuple `a` in `X'` has at least `κ |G_0|^{3L-1}` additive `3L`-tuples `b` in `X` with
  `∑ (-1)^i φ_{a_i} = ∑ (-1)^i φ_{b_i}` on `S ∩ ⋂ V_{a_i} ∩ ⋂ V_{b_i}`.
* `ph4c_claim`: the claim. The variety is `W ∩ Z` and the system `Ṽ ⊆ V`; both depend on `α`, `n`, the codimension of `W`,
  `η` and `κ` only. Additive `(n+1)`-tuples are parametrized by their first `n` entries (`ph4t_ext`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Def

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {H : Type} [AddCommGroup H] {r : ℕ}

/-- The relation between tuples `a` and `b` of the chain equality ([Mil26] L1773): `b` is an additive tuple in `X` and
`∑ (-1)^i φ_{a_i} = ∑ (-1)^i φ_{b_i}` on `S ∩ ⋂ V_{a_i} ∩ ⋂ V_{b_i}`. -/
def Ph4ChainRel (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (S : Set (∀ i, G i)) {L M : ℕ}
    (a : Fin L → G₀) (b : Fin M → G₀) : Prop :=
  (∀ j, b j ∈ X) ∧ altSum b = 0 ∧ ∀ z ∈ S, (∀ j, z ∈ α.zeroSet (a j)) → (∀ j, z ∈ α.zeroSet (b j)) →
    altMap φ a z = altMap φ b z

open Classical in
/-- The property of `X'` after the abstract BSG theorem and the chain equality ([Mil26] L1769-L1780): every additive
`L`-tuple `a` in `X'` has at least `κ |G_0|^{3L-1}` additive `3L`-tuples `b` in `X` with
`∑ (-1)^i φ_{a_i} = ∑ (-1)^i φ_{b_i}` on `S ∩ ⋂ V_{a_i} ∩ ⋂ V_{b_i}` (`Ph4ChainRel`). -/
def Ph4Chain (α : LinSys p G₀ G r) (φ : G₀ → (∀ i, G i) → H) (X' X : Finset G₀) (S : Set (∀ i, G i)) (L : ℕ)
    (κ : ℝ) : Prop :=
  ∀ a : Fin L → G₀, (∀ j, a j ∈ X') → altSum a = 0 →
    κ * (Fintype.card G₀ : ℝ) ^ (3 * L - 1) ≤
      ((Finset.univ.filter fun b : Fin (3 * L) → G₀ => Ph4ChainRel α φ X S a b).card : ℝ)

end Def

open Classical in
/-- **The extension claim of `ph4step1`** ([Mil26] L1793-L1805), for additive `(n+1)`-tuples. Let `η, κ ∈ (0, 1]`. There are a
homogeneous variety `Z` and a linear system `(Ṽ_a)`, `Ṽ_a ⊆ V_a`, of codimension `≤ K (r + s + 1 + log η⁻¹ + log κ⁻¹)^B`, such
that for every homogeneous `W` of codimension `s`, every system `φ_x : W ∩ V_x → H` with the chain property `Ph4Chain` (density
`κ`) and every collection `𝒵` of at least `η |G_0|^n` additive `(n+1)`-tuples in `X'` there is `ψ`, multilinear on `W ∩ Z`, with
`ψ = ∑ (-1)^i φ_{a_i}` on `W ∩ Z ∩ Ṽ_{a_1} ∩ ⋯ ∩ Ṽ_{a_{n+1}}` for at least `(κ²η²/4)^E |G_0|^n` tuples `a ∈ 𝒵`.
`E` depends on `k` and `n` (it comes from `linsystextns_tuple` at `ℓ = n`); `K, B` on `k, p, n`. -/
theorem ph4c_claim (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : 1 ≤ n) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (r : ℕ) (α : LinSys p G₀ G r) (s : ℕ)
        (η κ : ℝ), 0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 →
        ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (β : LinSys p G₀ G r'), Z.IsHomogeneous ∧
          (t : ℝ) ≤ K * ((r : ℝ) + s + 1 + Real.log η⁻¹ + Real.log κ⁻¹) ^ B ∧
          (r' : ℝ) ≤ K * ((r : ℝ) + s + 1 + Real.log η⁻¹ + Real.log κ⁻¹) ^ B ∧
          (∀ a, β.zeroSet a ⊆ α.zeroSet a) ∧
          ∀ (W : MixedLinearMap p G s), W.IsHomogeneous → ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H]
            (φ : G₀ → (∀ i, G i) → H) (X' X : Finset G₀),
            (∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) →
            Ph4Chain α φ X' X W.zeroSet (n + 1) κ →
            ∀ 𝒵 : Finset (Fin (n + 1) → G₀), (∀ a ∈ 𝒵, (∀ j, a j ∈ X') ∧ altSum a = 0) →
              η * (Fintype.card G₀ : ℝ) ^ n ≤ 𝒵.card →
              ∃ ψ : (∀ i, G i) → H, IsMultilinearOn (W.zeroSet ∩ Z.zeroSet) ψ ∧
                (κ ^ 2 * η ^ 2 / 4) ^ E * (Fintype.card G₀ : ℝ) ^ n ≤ ((𝒵.filter fun a =>
                  ∀ z ∈ W.zeroSet, z ∈ Z.zeroSet → (∀ j, z ∈ β.zeroSet (a j)) → ψ z = altMap φ a z).card : ℝ) := by
  obtain ⟨E, hE⟩ := ph4g_glue k hk n (3 * n + 2) hn (by omega)
  refine ⟨E, fun p _ => ?_⟩
  obtain ⟨K, B, hK, hB, hglue⟩ := hE p
  refine ⟨K * 4 ^ B, B, by positivity, hB, ?_⟩
  intro G _ _ _ G₀ _ _ _ r α s η κ hη hη1 hκ hκ1
  have hce : 0 < κ ^ 2 * η ^ 2 / 2 := by positivity
  have hce1 : κ ^ 2 * η ^ 2 / 2 ≤ 1 := by
    have h1 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
    have h2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    nlinarith [sq_nonneg κ, sq_nonneg η]
  have hcv : 0 < κ ^ 2 / 2 := by positivity
  have hcv1 : κ ^ 2 / 2 ≤ 1 := by
    have h1 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
    linarith
  obtain ⟨t, Z, r', β, hZ, ht, hr', hβα, hmain⟩ := hglue G G₀ r α s _ _ hce hce1 hcv hcv1
  have hLη : 0 ≤ Real.log η⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hη]; exact hη1)
  have hLκ : 0 ≤ Real.log κ⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hκ]; exact hκ1)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e1 : Real.log (κ ^ 2 * η ^ 2 / 2)⁻¹ = 2 * Real.log κ⁻¹ + 2 * Real.log η⁻¹ + Real.log 2 := by
    rw [Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
    push_cast; ring
  have e2 : Real.log (κ ^ 2 / 2)⁻¹ = 2 * Real.log κ⁻¹ + Real.log 2 := by
    rw [Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv]
    push_cast; ring
  set y : ℝ := (r : ℝ) + s + 1 + Real.log η⁻¹ + Real.log κ⁻¹ with hy
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hbd : K * ((r : ℝ) + s + 1 + Real.log (κ ^ 2 * η ^ 2 / 2)⁻¹ + Real.log (κ ^ 2 / 2)⁻¹) ^ B ≤
      K * 4 ^ B * y ^ B := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hy0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by rw [e1, e2]; linarith) ?_ hB.le) hK.le
    rw [e1, e2, hy]
    linarith
  refine ⟨t, Z, r', β, hZ, ht.trans hbd, hr'.trans hbd, hβα, ?_⟩
  intro W hW H _ _ φ X' X hφ hchain 𝒵 h𝒵 h𝒵card
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  -- the bipartite graph between `𝒵` and the additive `3(n+1)`-tuples
  set Bt : Finset (Fin (3 * n + 2 + 1) → G₀) := Finset.univ.filter fun b => altSum b = 0 with hBt
  let Ed : (Fin (n + 1) → G₀) → (Fin (3 * n + 2 + 1) → G₀) → Prop := fun a b =>
    ∀ z ∈ W.zeroSet, (∀ j, z ∈ α.zeroSet (a j)) → (∀ j, z ∈ α.zeroSet (b j)) → altMap φ a z = altMap φ b z
  have hBcard : (Bt.card : ℝ) ≤ N ^ (3 * n + 2) :=
    ph4t_card_additive Bt (fun w hw => (Finset.mem_filter.1 hw).2)
  have hdeg : ∀ a ∈ 𝒵, κ * N ^ (3 * n + 2) ≤ ((Bt.filter fun b => Ed a b).card : ℝ) := by
    intro a ha
    have h1 := hchain a (h𝒵 a ha).1 (h𝒵 a ha).2
    have e : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
    rw [e] at h1
    refine h1.trans (Nat.cast_le.2 (Finset.card_le_card fun b hb => ?_))
    obtain ⟨-, hb2, hb3⟩ := (Finset.mem_filter.1 hb).2
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hb2⟩, hb3⟩
  have hcn := ph4t_common_nbrs 𝒵 Bt Ed hκ.le (pow_pos hN0 _) hBcard hdeg
  -- the index set and the maps
  set Xi : Finset (Fin n → G₀) := 𝒵.image Fin.init with hXi
  let F : (Fin n → G₀) → (∀ i, G i) → H := fun τ => altMap φ (ph4t_ext τ)
  have hF : ∀ τ ∈ Xi, IsMultilinearOn (W.zeroSet ∩ {x | ∀ j, x ∈ α.zeroSet (τ j)}) (F τ) := by
    intro τ _
    refine ph4t_mlon_altMap φ _ fun j => (hφ (ph4t_ext τ j)).mono ?_
    exact fun x hx => ⟨hx.1, ph4t_ext_mem α τ hx.2 j⟩
  have hinit : ∀ a ∈ 𝒵, ph4t_ext (Fin.init a) = a := fun a ha => ph4t_ext_init (h𝒵 a ha).2
  have hpairs : κ ^ 2 * η ^ 2 / 2 * N ^ (2 * n) ≤ (((Xi ×ˢ Xi).filter fun q : (Fin n → G₀) × (Fin n → G₀) =>
      κ ^ 2 / 2 * N ^ (3 * n + 2) ≤ ((Finset.univ.filter fun σ : Fin (3 * n + 2) → G₀ =>
        ∀ x ∈ W.zeroSet, (∀ j, x ∈ α.zeroSet (q.1 j)) → (∀ j, x ∈ α.zeroSet (q.2 j)) →
          (∀ j, x ∈ α.zeroSet (σ j)) → F q.1 x = F q.2 x).card : ℝ)).card : ℝ) := by
    have h1 : κ ^ 2 * η ^ 2 / 2 * N ^ (2 * n) ≤ κ ^ 2 / 2 * (𝒵.card : ℝ) ^ 2 := by
      have h2 : (η * N ^ n) ^ 2 ≤ (𝒵.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h𝒵card 2
      have h3 : (η * N ^ n) ^ 2 = η ^ 2 * N ^ (2 * n) := by rw [mul_pow, ← pow_mul, mul_comm n 2]
      rw [h3] at h2
      nlinarith [sq_nonneg κ]
    refine h1.trans (hcn.trans ?_)
    let e : (Fin (n + 1) → G₀) × (Fin (n + 1) → G₀) → (Fin n → G₀) × (Fin n → G₀) :=
      fun q => (Fin.init q.1, Fin.init q.2)
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn e ?_ ?_)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      obtain ⟨hq𝒵, hq⟩ := hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq𝒵
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq1, Finset.mem_image_of_mem _ hq2⟩, ?_⟩
      refine hq.trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn Fin.init ?_ ?_))
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        obtain ⟨hbB, hb1, hb2⟩ := hb
        have hbadd : altSum b = 0 := (Finset.mem_filter.1 hbB).2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hxW hx1 hx2 hxσ => ?_⟩
        have hxb : ∀ j, x ∈ α.zeroSet (b j) := by
          have := ph4t_ext_mem α (Fin.init b) hxσ
          rwa [ph4t_ext_init hbadd] at this
        have hxa1 : ∀ j, x ∈ α.zeroSet (q.1 j) := by
          have := ph4t_ext_mem α (Fin.init q.1) hx1
          rwa [hinit _ hq1] at this
        have hxa2 : ∀ j, x ∈ α.zeroSet (q.2 j) := by
          have := ph4t_ext_mem α (Fin.init q.2) hx2
          rwa [hinit _ hq2] at this
        show altMap φ (ph4t_ext (Fin.init q.1)) x = altMap φ (ph4t_ext (Fin.init q.2)) x
        rw [hinit _ hq1, hinit _ hq2, hb1 x hxW hxa1 hxb, hb2 x hxW hxa2 hxb]
      · intro b hb b' hb' hbb
        rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
        rw [← ph4t_ext_init (Finset.mem_filter.1 hb.1).2, ← ph4t_ext_init (Finset.mem_filter.1 hb'.1).2, hbb]
    · intro q hq q' hq' hqq
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq.1
      obtain ⟨hq1', hq2'⟩ := Finset.mem_product.1 hq'.1
      have h1 : Fin.init q.1 = Fin.init q'.1 := congrArg Prod.fst hqq
      have h2 : Fin.init q.2 = Fin.init q'.2 := congrArg Prod.snd hqq
      refine Prod.ext ?_ ?_
      · rw [← hinit _ hq1, ← hinit _ hq1', h1]
      · rw [← hinit _ hq2, ← hinit _ hq2', h2]
  obtain ⟨Ψ, hΨ, hcount⟩ := hmain W hW H Xi F hF hpairs
  refine ⟨Ψ, hΨ, ?_⟩
  have e4 : κ ^ 2 * η ^ 2 / 4 = κ ^ 2 * η ^ 2 / 2 / 2 := by ring
  rw [e4]
  refine hcount.trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn ph4t_ext ?_ ?_))
  · intro τ hτ
    rw [Finset.mem_coe, Finset.mem_filter] at hτ
    obtain ⟨hτX, hτ⟩ := hτ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hτX
    rw [Finset.mem_coe, Finset.mem_filter, hinit a ha]
    refine ⟨ha, fun z hzW hzZ hzβ => ?_⟩
    have := hτ z hzW hzZ (fun j => hzβ j.castSucc)
    rw [this]
    show altMap φ (ph4t_ext (Fin.init a)) z = altMap φ a z
    rw [hinit a ha]
  · exact fun τ _ σ _ h => ph4t_ext_injective h

end RestrictedAPInverse.Mil26F
