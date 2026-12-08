module

public import RestrictedAPInverse.Marton.ApproxHom.Blr
public import RestrictedAPInverse.Marton.ApproxHom.Popular
public import RestrictedAPInverse.Marton.TorsionApply
public import RestrictedAPInverse.Additive.BSGPlunnecke

/-!
# [Mil26] Theorem `invhomm`: the structure theorem for approximate homomorphisms

Theorem `Mil26.invhomm` (`approxHom_structure`) and its derivation
(`approxHom_weak`, `approxHom_near_one`; `arXiv:2609.33733v2/multihom2.tex` L496-L504).

Route.  The graph `Γ = {(x, φ x) | x ∈ A}` of `φ` has at least `c |G|³` additive quadruples
(`quadrupleCount`), Balog-Szemerédi-Gowers (`Additive.bsg_of_quadruples`) gives `Γ' ⊆ Γ` with `|Γ' - Γ'|` small,
Plünnecke-Ruzsa (`Additive.plunnecke_nsmul`) gives `|Γ' + Γ'|` small, and PFR's `torsion_PFR` (`m = p`, valid for
`G × H` since both factors are `𝔽_p`-spaces) covers `Γ'` by few translates of a subspace `V ≤ G × H` with
`|V| ≤ |Γ'|`.  A linear shear and a popular fibre (`popular_affine`) give an affine map `x ↦ M x + ξ` agreeing with
`φ` on `c^{O(1)} |G|` points (`approxHom_weak`).  For `c` near `1`, where `c^C` is itself close to `1`, the weak
bound is not enough and `approxHom_near_one` (a Blum-Luby-Rubinfeld argument) gives `(2c - 1)|G|`.

`p = 2` needs no special treatment: no step uses `2 ≠ 0`.  Unequal dimensions of `G` and `H` need none either:
`V ≤ G × H` is analysed directly.
-/

@[expose] public section

open Finset Classical
open scoped Pointwise

namespace RestrictedAPInverse.Marton

section weak

variable (p : ℕ) [Fact p.Prime] {G H : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
  [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

lemma torsion_prod_zmod' (x : G × H) : p • x = 0 := by
  ext
  · show p • x.1 = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  · show p • x.2 = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

lemma K2_pow_sq (e : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ((p : ℝ) * ((2 ^ 42 * (c⁻¹) ^ 6) ^ 2) ^ e) ^ 2 =
      (p : ℝ) ^ 2 * 2 ^ (168 * e) / c ^ (24 * e) := by
  have h : ((2 : ℝ) ^ 42 * (c⁻¹) ^ 6) ^ 2 = 2 ^ 84 / c ^ 12 := by
    field_simp
  rw [h, mul_pow, ← pow_mul, div_pow, ← pow_mul, ← pow_mul, mul_div_assoc]
  have e1 : 84 * (e * 2) = 168 * e := by ring
  have e2 : 12 * (e * 2) = 24 * e := by ring
  rw [e1, e2]

lemma weak_arith (e : ℕ) {c N F : ℝ} (hp : (0 : ℝ) < p) (hc : 0 < c)
    (h : c ^ 2 * N / 64 ≤ (p : ℝ) ^ 2 * 2 ^ (168 * e) / c ^ (24 * e) * F) :
    c ^ (2 + 24 * e) / (64 * (p : ℝ) ^ 2 * 2 ^ (168 * e)) * N ≤ F := by
  have hcp : 0 < c ^ (24 * e) := by positivity
  have hP0 : (0 : ℝ) < (p : ℝ) ^ 2 * 2 ^ (168 * e) := by positivity
  have h1 : c ^ 2 * N * c ^ (24 * e) ≤ 64 * ((p : ℝ) ^ 2 * 2 ^ (168 * e) * F) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hcp] at h
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_add]
  nlinarith

/-- **Derivation of `Mil26.invhomm`, weak form** (valid for every `c > 0`): the Marton route gives a global affine
map agreeing with `φ` on at least
`c^(2 + 24 e) / (64 p² 2^(168 e)) · |G|` points of `A`, where `e = 256 p³ + 1`. -/
theorem approxHom_weak (A : Finset G) (φ : G → H) {c : ℝ} (hc : 0 < c)
    (hT : c * (Fintype.card G : ℝ) ^ 3 ≤ (#(univ.filter fun t : G × G × G =>
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
        φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1) : ℝ)) :
    ∃ Φ : G → H, (∀ a b c : G, Φ (a + b - c) = Φ a + Φ b - Φ c) ∧
      c ^ (2 + 24 * (256 * p ^ 3 + 1)) /
          (64 * (p : ℝ) ^ 2 * 2 ^ (168 * (256 * p ^ 3 + 1))) * (Fintype.card G : ℝ) ≤
        #(A.filter fun x => φ x = Φ x) := by
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (G × G × G), T = univ.filter fun t : G × G × G =>
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
        φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1 := ⟨_, rfl⟩
  rw [← hTdef] at hT
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Fintype.card G : ℝ) := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  rw [← hNdef] at hT ⊢
  have hTle : (#T : ℝ) ≤ N ^ 3 := by
    have : #T ≤ Fintype.card (G × G × G) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (subset_univ _)
    have h' : (#T : ℝ) ≤ (Fintype.card (G × G × G) : ℝ) := by exact_mod_cast this
    simpa [Fintype.card_prod, hNdef, pow_succ, mul_assoc] using h'
  have hc1 : c ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have : 0 < N ^ 3 := by positivity
    nlinarith
  have hTpos : 0 < #T := by
    have : (0 : ℝ) < #T := lt_of_lt_of_le (by positivity) hT
    exact_mod_cast this
  let g : G → G × H := fun x => (x, φ x)
  have hg : Function.Injective g := fun x y h => (Prod.ext_iff.1 h).1
  let Γ : Finset (G × H) := A.image g
  have hΓcard : #Γ = #A := Finset.card_image_of_injective _ hg
  have hmemT : ∀ t ∈ T, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
      φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1 := by
    intro t ht; rw [hTdef, mem_filter] at ht; exact ht.2
  have hΓne : Γ.Nonempty := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hTpos
    exact ⟨g t.1, mem_image_of_mem g (hmemT t ht).1⟩
  -- quadruples
  have hTquad : #T ≤ Additive.quadrupleCount Γ := by
    unfold Additive.quadrupleCount
    refine Finset.card_le_card_of_injOn
      (fun t => (g t.1, g (t.2.1 + t.2.2), g t.2.1, g (t.1 + t.2.2))) ?_ ?_
    · intro t ht
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmemT t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨mem_image_of_mem g h1, mem_image_of_mem g h4, mem_image_of_mem g h2,
        mem_image_of_mem g h3⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · show t.1 + (t.2.1 + t.2.2) = t.2.1 + (t.1 + t.2.2)
        abel
      · show φ t.1 + φ (t.2.1 + t.2.2) = φ t.2.1 + φ (t.1 + t.2.2)
        linear_combination (norm := abel) -h5
    · intro t _ t' _ h
      simp only [g, Prod.mk.injEq] at h
      obtain ⟨⟨h1, -⟩, -, ⟨h3, -⟩, ⟨h4, -⟩⟩ := h
      refine Prod.ext h1 (Prod.ext h3 ?_)
      rw [h1] at h4
      exact add_left_cancel h4
  have hquad3 : Additive.quadrupleCount Γ ≤ #Γ ^ 3 := by
    unfold Additive.quadrupleCount
    calc _ ≤ #(Γ ×ˢ Γ ×ˢ Γ) := by
          refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2.1)) ?_ ?_
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
            exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1⟩
          · intro t ht t' ht' h
            simp only [Finset.mem_coe, Finset.mem_filter] at ht ht'
            simp only [Prod.mk.injEq] at h
            obtain ⟨h1, h2, h3⟩ := h
            have e1 := ht.2
            have e2 := ht'.2
            rw [h1, h2, h3] at e1
            refine Prod.ext h1 (Prod.ext h2 (Prod.ext h3 ?_))
            exact add_left_cancel (e1.symm.trans e2)
      _ = #Γ ^ 3 := by simp [Finset.card_product, pow_succ, mul_assoc]
  have hΓle : (#Γ : ℝ) ≤ N := by
    rw [hΓcard, hNdef]
    exact_mod_cast (Finset.card_le_univ A)
  have hΓbig : c * N ≤ #Γ := by
    by_contra hcon
    push Not at hcon
    have h1 : (c * N) ^ 3 > (#Γ : ℝ) ^ 3 := by
      apply pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    have h2 : (#T : ℝ) ≤ (#Γ : ℝ) ^ 3 := by exact_mod_cast hTquad.trans hquad3
    have h3 : c ^ 3 ≤ c := by
      have : c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
      simpa using this
    have h4 : (0 : ℝ) < N ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 h4.le]
  -- BSG
  have hK : 0 < c⁻¹ := inv_pos.2 hc
  obtain ⟨Γ', hsub, hΓ'1, hΓ'2⟩ := Additive.bsg_of_quadruples (G := G × H) Γ hΓne hK (by
    have : (#Γ : ℝ) ^ 3 / c⁻¹ = #Γ ^ 3 * c := by field_simp
    rw [this]
    have h1 : (#Γ : ℝ) ^ 3 * c ≤ N ^ 3 * c := by
      gcongr
    have h2 : (#T : ℝ) ≤ Additive.quadrupleCount Γ := by exact_mod_cast hTquad
    nlinarith)
  have hΓ'big : c ^ 2 * N / 64 ≤ #Γ' := by
    refine le_trans ?_ hΓ'1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (#Γ : ℝ) * (c * 64) ≥ c * N * (c * 64) := by gcongr
    field_simp
    nlinarith
  have hΓ'pos : (0 : ℝ) < #Γ' := lt_of_lt_of_le (by positivity) hΓ'big
  have hΓ'ne : Γ'.Nonempty := Finset.card_pos.1 (by exact_mod_cast hΓ'pos)
  -- Plünnecke
  have hPl := Additive.plunnecke_nsmul Γ' hΓ'ne
    (K := 2 ^ 42 * (c⁻¹) ^ 6) hΓ'2 2
  set K2 : ℝ := (2 ^ 42 * (c⁻¹) ^ 6) ^ 2 with hK2
  have hdbl : Nat.card ((Γ' : Set (G × H)) + (Γ' : Set (G × H)) : Set (G × H)) ≤
      K2 * (Γ' : Set (G × H)).ncard := by
    rw [← Finset.coe_add, Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have : #(Γ' + Γ') = #(2 • Γ') := by rw [two_nsmul]
    rw [this]
    exact hPl
  obtain ⟨Hs, c', hc'fin, -, hc'card, hHs, hcov⟩ := torsion_PFR (G := G × H) (m := p)
    (Fact.out : p.Prime).two_le (torsion_prod_zmod' p) (Finset.finite_toSet Γ')
    (K := K2) (by simpa using hΓ'ne) hdbl
  let V : Submodule (ZMod p) (G × H) := AddSubgroup.toZModSubmodule p Hs
  let D : Finset G := A.filter fun x => g x ∈ Γ'
  have hDimg : D.image g = Γ' := by
    ext z
    simp only [mem_image, D, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (hsub hz)
      exact ⟨a, ⟨ha, hz⟩, rfl⟩
  have hDcard : #D = #Γ' := by
    rw [← hDimg]; exact (Finset.card_image_of_injective _ hg).symm
  have hDA : D ⊆ A := filter_subset _ _
  have hDne : D.Nonempty := Finset.card_pos.1 (by rw [hDcard]; exact_mod_cast hΓ'pos)
  have hVcard : Nat.card V ≤ D.card := by
    have h1 : Nat.card V = (Hs : Set (G × H)).ncard := by
      rw [← Nat.card_coe_set_eq]; rfl
    rw [h1, hDcard]
    have := hHs
    rwa [Set.ncard_coe_finset] at this
  have hcov' : ((D.image fun x => (x, φ x) : Finset (G × H)) : Set (G × H)) ⊆
      c' + (V : Set (G × H)) := by
    have e : (D.image fun x => (x, φ x)) = Γ' := hDimg
    rw [e]; exact hcov
  obtain ⟨M, ξ, hpop⟩ := popular_affine φ D V c' hc'fin hcov' hVcard hDne
  refine ⟨fun x => M x + ξ, ?_, ?_⟩
  · intro a b c0
    simp only [map_sub, map_add]
    abel
  · have hF : #(D.filter fun x => φ x = M x + ξ) ≤ #(A.filter fun x => φ x = M x + ξ) :=
      Finset.card_le_card (fun x hx => by
        rw [mem_filter] at hx ⊢; exact ⟨hDA hx.1, hx.2⟩)
    have hL : (c'.ncard : ℝ) ≤ (p : ℝ) * K2 ^ (256 * p ^ 3 + 1) := by
      have h1 : (Nat.card c' : ℝ) < (p : ℝ) * K2 ^ (256 * p ^ 3 + 1) := hc'card
      rw [Nat.card_coe_set_eq] at h1
      exact h1.le
    have hK2pos : 0 < K2 := by rw [hK2]; positivity
    have hQpos : 0 < (p : ℝ) * K2 ^ (256 * p ^ 3 + 1) := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    have hpopR : (#Γ' : ℝ) ≤ ((p : ℝ) * K2 ^ (256 * p ^ 3 + 1)) ^ 2 *
        #(D.filter fun x => φ x = M x + ξ) := by
      have h1 : ((#D : ℕ) : ℝ) ≤ ((c'.ncard ^ 2 * #(D.filter fun x => φ x = M x + ξ) : ℕ) : ℝ) := by
        exact_mod_cast hpop
      rw [hDcard] at h1
      push_cast at h1
      refine h1.trans ?_
      have hL0 : (0 : ℝ) ≤ c'.ncard := by positivity
      have : (c'.ncard : ℝ) ^ 2 ≤ ((p : ℝ) * K2 ^ (256 * p ^ 3 + 1)) ^ 2 :=
        pow_le_pow_left₀ hL0 hL 2
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    have hQ2 : ((p : ℝ) * K2 ^ (256 * p ^ 3 + 1)) ^ 2 =
        (p : ℝ) ^ 2 * 2 ^ (168 * (256 * p ^ 3 + 1)) / c ^ (24 * (256 * p ^ 3 + 1)) := by
      rw [hK2]
      exact K2_pow_sq p (256 * p ^ 3 + 1) hc.ne'
    have hF2 : c ^ 2 * N / 64 ≤ ((p : ℝ) * K2 ^ (256 * p ^ 3 + 1)) ^ 2 *
        #(D.filter fun x => φ x = M x + ξ) := hΓ'big.trans hpopR
    rw [hQ2] at hF2
    have hFR : (#(D.filter fun x => φ x = M x + ξ) : ℝ) ≤
        #(A.filter fun x => φ x = M x + ξ) := by exact_mod_cast hF
    have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact (weak_arith p (256 * p ^ 3 + 1) hpp hc hF2).trans hFR

end weak

/-- **Mil26.invhomm** ([Mil26] Theorem `invhomm`, `arXiv:2609.33733v2/multihom2.tex` L498-L504; the
structure theorem for approximate homomorphisms).  This is the exact statement of the frozen
`RestrictedAPInverse.Mil26.invhomm` (`c^{O(1)}` is `c^C` with `C` depending only on `p`; agreement
points are counted in `A`), proved from PFR's `torsion_PFR`, Balog-Szemerédi-Gowers and Plünnecke-Ruzsa
(`approxHom_weak`, valid for every `c`) and a Blum-Luby-Rubinfeld argument for `c` close to `1`
(`approxHom_near_one`).  It also proves the derivation step of [Mil26] Theorem `invhomm`. -/
theorem approxHom_structure (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G H : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset G) (φ : G → H) (c : ℝ), 0 < c →
        c * (Fintype.card G : ℝ) ^ 3 ≤
          ((Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) →
          ∃ Φ : G → H, (∀ a b c : G, Φ (a + b - c) = Φ a + Φ b - Φ c) ∧
            c ^ C * Fintype.card G ≤ ((A.filter fun x => φ x = Φ x).card : ℝ) := by
  set e : ℕ := 256 * p ^ 3 + 1 with he
  have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hκ : (0 : ℝ) < 1 / (64 * (p : ℝ) ^ 2 * 2 ^ (168 * e)) := by positivity
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hκ (by norm_num : (19 / 20 : ℝ) < 1)
  refine ⟨((2 + 24 * e + n0 + 3 : ℕ) : ℝ), by positivity, ?_⟩
  intro G H _ _ _ _ _ _ A φ c hc hT
  rw [Real.rpow_natCast]
  have hNpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc1 : c ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ((Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) ≤
        (Fintype.card G : ℝ) ^ 3 := by
      have : (Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card ≤
          Fintype.card (G × G × G) := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      have h' : ((Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) ≤
          (Fintype.card (G × G × G) : ℝ) := by exact_mod_cast this
      simpa [Fintype.card_prod, pow_succ, mul_assoc] using h'
    have : 0 < (Fintype.card G : ℝ) ^ 3 := by positivity
    nlinarith
  by_cases hnear : 19 / 20 ≤ c
  · obtain ⟨Φ, hΦ, hagree⟩ := approxHom_near_one A φ (ε := 1 - c) (by linarith) (by linarith)
      (by simpa using hT)
    refine ⟨Φ, hΦ, le_trans ?_ hagree⟩
    have h3 : c ^ (2 + 24 * e + n0 + 3) ≤ c ^ 3 :=
      pow_le_pow_of_le_one hc.le hc1 (by omega)
    have hq : 0 ≤ c ^ 2 + c - 1 := by nlinarith
    have h4 : c ^ 3 ≤ 1 - 2 * (1 - c) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) hq]
    exact mul_le_mul_of_nonneg_right (h3.trans h4) hNpos.le
  · push Not at hnear
    obtain ⟨Φ, hΦ, hagree⟩ := approxHom_weak p A φ hc hT
    refine ⟨Φ, hΦ, le_trans ?_ hagree⟩
    refine mul_le_mul_of_nonneg_right ?_ hNpos.le
    have h1 : c ^ (n0 + 3) ≤ 1 / (64 * (p : ℝ) ^ 2 * 2 ^ (168 * e)) := by
      calc c ^ (n0 + 3) ≤ c ^ n0 := pow_le_pow_of_le_one hc.le hc1 (by omega)
        _ ≤ (19 / 20) ^ n0 := pow_le_pow_left₀ hc.le hnear.le n0
        _ ≤ _ := hn0.le
    have h2 : c ^ (2 + 24 * e + n0 + 3) = c ^ (2 + 24 * e) * c ^ (n0 + 3) := by
      rw [← pow_add]; congr 1
    rw [h2, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

end RestrictedAPInverse.Marton
