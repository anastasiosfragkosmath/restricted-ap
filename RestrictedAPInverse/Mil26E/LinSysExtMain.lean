module

public import RestrictedAPInverse.Mil26E.LinSysExtGlue
public import RestrictedAPInverse.Mil26E.SimExtUnivFinal

/-!
# [Mil26] §3: Theorem `linsystextns` (weak gluing) and Proposition `linsystextns-induction`

Source passages (arXiv:2609.33733v2/multihom2.tex L1035-L1121):

* `linsystextns-induction` (L1051-L1121): `ext_step` (the inductive step: `ext_clique`, then `ext_glue_clique` for the
  clique) and `ext_all` (the induction on the down-set `𝒬` of nonempty coordinate sets, by `|𝒬|`; the set `I` added is
  of maximal cardinality in `𝒬 ∪ {I}`, hence contained in no member of `𝒬`);
* `linsystextns` (L1035-L1049): `linsystextns_of_univ` (with the statement `SimExtUnivStmt k` of
  `simextcorsinglevar` for `I = [k]` as a hypothesis) and `linsystextns` (unconditional, by `simext_cor_singlevar_univ`).

The printed order "induction on `d` and `|𝒫|`" (L1057) is replaced by the induction on `|𝒬|`: the role of `d` in the source
is to select a maximal set `I`, and the directions `ℓ ∉ I` of the Claim are all directions outside `I`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section SetStep

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {A : Type}
  [AddCommGroup A] [Fintype A]

open Classical in
/-- From the conclusion for cliques to the conclusion of the theorem (`ext_clique`, [Mil26] L1060-L1062). -/
lemma glueS_of_clique {p : ℕ} (W Z1 Z : Set (∀ i, G i)) (V V' : A → Set (∀ i, G i)) (c c' : ℝ) (hc : 0 < c)
    (hV : ∀ x y : A, ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (φ : (∀ i, G i) → H),
      IsMultilinearOn (W ∩ V x ∩ V y) φ →
      1 / 2 ^ 37 * (c / 4) ^ 11 * (Fintype.card A : ℝ) ^ 5 ≤
        ((univ.filter fun τ : Fin 5 → A => ∀ u, u ∈ W ∩ V x ∩ V y → (∀ j, u ∈ V (τ j)) → φ u = 0).card : ℝ) →
      ∀ u, u ∈ W ∩ V x ∩ V y → u ∈ Z1 → φ u = 0)
    (hGC : GlueC p (c / 128) c' (W ∩ Z1) V Z V') : GlueS p c c' W V (Z1 ∩ Z) V' := by
  intro H _ _ X φ hφ hag
  obtain ⟨X', hsub, hcard, hcl⟩ := ext_clique W Z1 V c hc hV H X φ hφ hag
  obtain ⟨Ψ, h1, h2⟩ := hGC H X' φ (fun a ha => (hφ a (hsub ha)).mono (fun u hu => ⟨hu.1.1, hu.2⟩)) hcard
    (fun x hx y hy u hu hVx hVy => hcl x hx y hy u hu.1 hu.2 hVx hVy)
  refine ⟨Ψ, h1.mono (fun u hu => ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩), h2.trans (Nat.cast_le.2 (Finset.card_le_card ?_))⟩
  intro a ha
  obtain ⟨haX, hP⟩ := Finset.mem_filter.1 ha
  exact Finset.mem_filter.2 ⟨hsub haX, fun u hW hZ hV' => hP u ⟨hW, hZ.1⟩ hZ.2 hV'⟩

/-- A smaller system in the conclusion. -/
lemma GlueS.mono_LI {p : ℕ} {c c' : ℝ} {Wx ZI : Set (∀ i, G i)} {L LI LI' : A → Set (∀ i, G i)}
    (h : GlueS p c c' Wx L ZI LI) (hsub : ∀ a, LI' a ⊆ LI a) : GlueS p c c' Wx L ZI LI' := by
  classical
  intro H _ _ X φ hφ hag
  obtain ⟨Ψ, h1, h2⟩ := h H X φ hφ hag
  refine ⟨Ψ, h1, h2.trans (Nat.cast_le.2 (Finset.card_le_card ?_))⟩
  intro a ha
  obtain ⟨haX, hP⟩ := Finset.mem_filter.1 ha
  exact Finset.mem_filter.2 ⟨haX, fun u hW hZ hV' => hP u hW hZ (hsub a hV')⟩

end SetStep

section Step

/-- The density of the step: `(c/2)^{(19+32E)E+1} ≤ ((c₁² c₂²/16)/2)^E` for `c₁ = c/128`, `c₂ = (c₁²/4)^E`. -/
lemma ext_density (E : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (c / 2) ^ ((19 + 32 * E) * E + 1) ≤ ((c / 128) ^ 2 * extC2 E (c / 128) ^ 2 / 16 / 2) ^ E := by
  set b : ℝ := c / 2 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 2 := by rw [hb]; linarith
  have hb6 : b ^ 6 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ hb0.le hb1 6
    norm_num at this
    exact this
  have hb2 : b ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hb0.le hb1 2
    norm_num at this
    exact this
  have hb5 : b ^ 5 ≤ 1 / 32 := by
    have := pow_le_pow_left₀ hb0.le hb1 5
    norm_num at this
    exact this
  have hc1' : c / 128 = b / 64 := by rw [hb]; ring
  have h7 : b ^ 7 ≤ c / 128 := by
    rw [hc1']
    have : b ^ 7 = b * b ^ 6 := by ring
    rw [this]
    nlinarith
  have h14 : b ^ 14 ≤ (c / 128) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h7 2
    have e : (b ^ 7) ^ 2 = b ^ 14 := by ring
    rwa [e] at this
  have h16 : b ^ 16 ≤ (c / 128) ^ 2 / 4 := by
    have e : b ^ 16 = b ^ 14 * b ^ 2 := by ring
    rw [e]
    have h0 : 0 ≤ b ^ 14 := by positivity
    have h0' : 0 ≤ b ^ 2 := by positivity
    nlinarith
  have hX : b ^ (16 * E) ≤ extC2 E (c / 128) := by
    unfold extC2
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 E
  have hX2 : b ^ (32 * E) ≤ extC2 E (c / 128) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hX 2
    have e : (b ^ (16 * E)) ^ 2 = b ^ (32 * E) := by rw [← pow_mul]; congr 1; ring
    rwa [e] at this
  have hinner : b ^ (19 + 32 * E) ≤ (c / 128) ^ 2 * extC2 E (c / 128) ^ 2 / 16 / 2 := by
    have e : b ^ (19 + 32 * E) = b ^ 14 * b ^ (32 * E) * b ^ 5 := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [e]
    have h1 : b ^ 14 * b ^ (32 * E) ≤ (c / 128) ^ 2 * extC2 E (c / 128) ^ 2 :=
      mul_le_mul h14 hX2 (by positivity) (by positivity)
    have h2 : b ^ 14 * b ^ (32 * E) * b ^ 5 ≤ (c / 128) ^ 2 * extC2 E (c / 128) ^ 2 * (1 / 32) :=
      mul_le_mul h1 hb5 (by positivity) (by positivity)
    linarith
  calc b ^ ((19 + 32 * E) * E + 1) = b ^ ((19 + 32 * E) * E) * b := pow_succ _ _
    _ ≤ b ^ ((19 + 32 * E) * E) := mul_le_of_le_one_right (by positivity) (by linarith)
    _ = (b ^ (19 + 32 * E)) ^ E := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hinner E

/-- The claim for a system with no components. -/
lemma extClaim_r0 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (𝒬 : Finset (Finset ι))
    (E : ℕ) (hE : 1 ≤ E) (C D : ℝ) (hC : 0 ≤ C) {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    [Fintype A] (α : LinSys p A G 0) (s : ℕ) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (α' : LinSys p A G r'), Z.IsHomogeneous ∧
      (t : ℝ) ≤ C * (((0 : ℕ) : ℝ) + s + Real.log c⁻¹) ^ D ∧
      (r' : ℝ) ≤ C * (((0 : ℕ) : ℝ) + s + Real.log c⁻¹) ^ D ∧
      (∀ j, α'.supp j ∈ 𝒬) ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
      ∀ (W : MixedLinearMap p G s), W.IsHomogeneous →
        GlueS p c ((c / 2) ^ E) W.zeroSet α.zeroSet Z.zeroSet α'.zeroSet := by
  have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
  have hbd : ((0 : ℕ) : ℝ) ≤ C * (((0 : ℕ) : ℝ) + s + Real.log c⁻¹) ^ D := by
    have : 0 ≤ ((0 : ℕ) : ℝ) + s + Real.log c⁻¹ := by positivity
    simpa using mul_nonneg hC (Real.rpow_nonneg this D)
  refine ⟨0, MixedLinearMap.empty, 0, α, fun j => Fin.elim0 j, hbd, hbd, fun j => Fin.elim0 j,
    fun a => subset_rfl, fun W _ => (ext_base α c hc W).mono_right ?_⟩
  have h1 : (c / 2) ^ E ≤ c / 2 := pow_le_of_le_one (by positivity) (by linarith) (by omega)
  linarith

/-- **`linsystextns-induction`, the inductive step** ([Mil26] L1057-L1121): from the claim for `𝒬` to the claim for
`𝒬 ∪ {I}`, `I` nonempty and contained in no member of `𝒬`. The density exponent becomes `(19 + 32E)E + 1`; the constants
`C₂, D₂` depend on `k, p, E₁, C₁, D₁` only. -/
theorem ext_step (k : ℕ) (hk : 0 < k) (huniv : SimExtUnivStmt k) (E₁ : ℕ) (p : ℕ) [Fact p.Prime]
    (C₁ D₁ : ℝ) (hC₁ : 1 ≤ C₁) (hD₁ : 1 ≤ D₁) :
    ∃ C₂ D₂ : ℝ, 1 ≤ C₂ ∧ 1 ≤ D₂ ∧ ∀ (𝒬 : Finset (Finset (Fin k))) (I : Finset (Fin k)), I.Nonempty →
      (∀ J ∈ 𝒬, ¬ I ⊆ J) → ExtClaim p 𝒬 E₁ C₁ D₁ →
      ExtClaim p (insert I 𝒬) ((19 + 32 * E₁) * E₁ + 1) C₂ D₂ := by
  obtain ⟨Ct, Dt, hCt, hDt, htup⟩ := lin_sys_vanishing_tuple (Fin k) p 5 (by norm_num)
  obtain ⟨C₃, D₃, hC₃, hD₃, hgc⟩ := ext_glue_clique k hk huniv E₁ p C₁ D₁ hC₁ hD₁
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = Real.log (2 ^ 37 * 4 ^ 11) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKd]; exact Real.log_nonneg (by norm_num)
  have hl128 : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  obtain ⟨f1, hf1⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c =
      Ct * ((r : ℝ) + ((s : ℝ) + r + r) + (K + 11 * Real.log c⁻¹)) ^ Dt := ⟨_, fun _ _ _ => rfl⟩
  have hp1 : PBd f1 := (((PBd.rr.add ((PBd.ss.add PBd.rr).add PBd.rr)).add
    ((PBd.const K hK).add (PBd.logc.const_mul 11 (by norm_num)))).cpow Ct Dt hCt.le hDt.le).congr hf1
  obtain ⟨fg, hfg⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c =
      C₃ * ((r : ℝ) + ((s : ℝ) + f1 r s c) + (Real.log 128 + Real.log c⁻¹)) ^ D₃ := ⟨_, fun _ _ _ => rfl⟩
  have hpg : PBd fg := (((PBd.rr.add (PBd.ss.add hp1)).add ((PBd.const _ hl128).add PBd.logc)).cpow
    C₃ D₃ (by linarith) (by linarith)).congr hfg
  obtain ⟨C₂, D₂, hC₂, hD₂, hbound⟩ := hp1.add hpg
  refine ⟨C₂, D₂, hC₂, hD₂, ?_⟩
  intro 𝒬 I hI hmax hIH G _ _ _ A _ _ _ r α hsupp s c hc hc1
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    exact extClaim_r0 (insert I 𝒬) _ (by omega) C₂ D₂ (by linarith) α s c hc hc1
  obtain ⟨-, hall⟩ := hbound r s c hr hc hc1
  have h10 := hp1.nonneg (s := s) hr hc hc1
  have hg0 := hpg.nonneg (s := s) hr hc hc1
  obtain ⟨hLc, -⟩ := pbd_base (s := s) hr hc hc1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  -- the clique variety
  have hcp0 : 0 < 1 / 2 ^ 37 * (c / 4) ^ 11 := by positivity
  have hcp1 : 1 / 2 ^ 37 * (c / 4) ^ 11 ≤ 1 := by
    have h1 : (c / 4) ^ 11 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 : (0 : ℝ) ≤ (c / 4) ^ 11 := by positivity
    nlinarith
  obtain ⟨t₁, Z1, hZ1h, ht₁, hZ1v⟩ := htup G A r α (s + r + r) _ hcp0 hcp1
  have hlogcp : Real.log (1 / 2 ^ 37 * (c / 4) ^ 11)⁻¹ = K + 11 * Real.log c⁻¹ := by
    have e : (1 / 2 ^ 37 * (c / 4) ^ 11 : ℝ) = c ^ 11 / (2 ^ 37 * 4 ^ 11) := by ring
    rw [e, hKd, Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have ht₁' : (t₁ : ℝ) ≤ f1 r s c := by
    rw [hf1]
    refine ht₁.trans (cpow_mono hCt.le hDt.le ?_ ?_)
    · rw [hlogcp]; positivity
    · rw [hlogcp]
      push_cast
      linarith
  have ht₁0 : (0 : ℝ) ≤ (t₁ : ℝ) := Nat.cast_nonneg _
  -- the step for the clique
  have hc128 : 0 < c / 128 := by positivity
  have hc1281 : c / 128 ≤ 1 := by linarith
  obtain ⟨tg, Zg, r', α', hZgh, htg, hr', hsupp', hsub', hGC⟩ := hgc 𝒬 I hI hmax hIH G A r α hr hsupp
    (s + t₁) (c / 128) hc128 hc1281
  have hlog128 : Real.log (c / 128)⁻¹ = Real.log 128 + Real.log c⁻¹ := by
    rw [Real.log_inv, Real.log_div hc.ne' (by norm_num), Real.log_inv]
    ring
  have hgarg : (r : ℝ) + ((s + t₁ : ℕ) : ℝ) + Real.log (c / 128)⁻¹ ≤
      (r : ℝ) + ((s : ℝ) + f1 r s c) + (Real.log 128 + Real.log c⁻¹) := by
    rw [hlog128]
    push_cast
    linarith
  have hgarg0 : 0 ≤ (r : ℝ) + ((s + t₁ : ℕ) : ℝ) + Real.log (c / 128)⁻¹ := by
    rw [hlog128]
    positivity
  have htg' : (tg : ℝ) ≤ fg r s c := by
    rw [hfg]; exact htg.trans (cpow_mono (by linarith) (by linarith) hgarg0 hgarg)
  have hr'' : (r' : ℝ) ≤ fg r s c := by
    rw [hfg]; exact hr'.trans (cpow_mono (by linarith) (by linarith) hgarg0 hgarg)
  refine ⟨t₁ + tg, Z1.append Zg, r', α', extHom_append hZ1h hZgh, ?_, ?_, hsupp', hsub', ?_⟩
  · push_cast
    linarith
  · linarith
  · intro W hW
    have hV : ∀ x y : A, ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (φ : (∀ i, G i) → H),
        IsMultilinearOn (W.zeroSet ∩ α.zeroSet x ∩ α.zeroSet y) φ →
        1 / 2 ^ 37 * (c / 4) ^ 11 * (Fintype.card A : ℝ) ^ 5 ≤
          ((@Finset.filter _ (fun τ : Fin 5 → A => ∀ u, u ∈ W.zeroSet ∩ α.zeroSet x ∩ α.zeroSet y →
            (∀ j, u ∈ α.zeroSet (τ j)) → φ u = 0) (fun _ => Classical.propDecidable _) univ).card : ℝ) →
        ∀ u, u ∈ W.zeroSet ∩ α.zeroSet x ∩ α.zeroSet y → u ∈ Z1.zeroSet → φ u = 0 := by
      intro x y H _ _ φ hφ hcount u hu hZ
      have e : ((W.append (α.toMLM x)).append (α.toMLM y)).zeroSet =
          W.zeroSet ∩ α.zeroSet x ∩ α.zeroSet y := by
        rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append, LinSys.zeroSet_toMLM,
          LinSys.zeroSet_toMLM]
      have h := hZ1v ((W.append (α.toMLM x)).append (α.toMLM y))
        (extHom_append (extHom_append hW (α.toMLM_isHomogeneous x)) (α.toMLM_isHomogeneous y)) H φ
      rw [e] at h
      exact h hφ (by convert hcount) u hu hZ
    have hGC' := hGC (W.append Z1) (extHom_append hW hZ1h)
    rw [MixedLinearMap.zeroSet_append] at hGC'
    have h := glueS_of_clique W.zeroSet Z1.zeroSet Zg.zeroSet α.zeroSet α'.zeroSet c _ hc
      (fun x y H _ _ φ hφ hcount => hV x y H φ hφ (by convert hcount)) hGC'
    rw [MixedLinearMap.zeroSet_append]
    exact h.mono_right (ext_density E₁ hc hc1)

end Step

section Induction

/-- **`linsystextns-induction`** ([Mil26] L1051-L1121): the claim for every down-set `𝒬` of nonempty coordinate
sets, by induction on `|𝒬|`. The density exponent `E` depends on `k` and `|𝒬|` only and precedes `p`; `C, D` depend on
`k, p, |𝒬|`. -/
theorem ext_all (k : ℕ) (hk : 0 < k) (huniv : SimExtUnivStmt k) (n : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧
      ∀ 𝒬 : Finset (Finset (Fin k)), IsDown 𝒬 → (∀ J ∈ 𝒬, J.Nonempty) → 𝒬.card = n →
        ExtClaim p 𝒬 E C D := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun p _ => ⟨1, 1, le_rfl, le_rfl, ?_⟩⟩
    intro 𝒬 _ _ hcard G _ _ _ A _ _ _ r α hsupp s c hc hc1
    have h𝒬 : 𝒬 = ∅ := Finset.card_eq_zero.1 hcard
    rcases Nat.eq_zero_or_pos r with hr0 | hr
    · subst hr0
      exact extClaim_r0 𝒬 1 le_rfl 1 1 zero_le_one α s c hc hc1
    · exact absurd (hsupp ⟨0, hr⟩) (by rw [h𝒬]; simp)
  | succ n ih =>
    obtain ⟨E₁, hE₁, ih⟩ := ih
    refine ⟨(19 + 32 * E₁) * E₁ + 1, by omega, fun p _ => ?_⟩
    obtain ⟨C₁, D₁, hC₁, hD₁, hcl⟩ := ih p
    obtain ⟨C₂, D₂, hC₂, hD₂, hstep⟩ := ext_step k hk huniv E₁ p C₁ D₁ hC₁ hD₁
    refine ⟨C₂, D₂, hC₂, hD₂, ?_⟩
    intro 𝒬 hdown hne hcard
    have h𝒬ne : 𝒬.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨I, hI𝒬, hImax⟩ := Finset.exists_max_image 𝒬 Finset.card h𝒬ne
    have hmax : ∀ J ∈ 𝒬.erase I, ¬ I ⊆ J := by
      intro J hJ hsub
      obtain ⟨hJI, hJ𝒬⟩ := Finset.mem_erase.1 hJ
      exact hJI (Finset.eq_of_subset_of_card_le hsub (hImax J hJ𝒬)).symm
    have hdown' : IsDown (𝒬.erase I) := by
      intro J hJ K hK hsub
      refine Finset.mem_erase.2 ⟨?_, hdown J (Finset.mem_of_mem_erase hJ) K hK hsub⟩
      rintro rfl
      exact hmax J hJ hsub
    have hcard' : (𝒬.erase I).card = n := by rw [Finset.card_erase_of_mem hI𝒬]; omega
    have h := hstep (𝒬.erase I) I (hne I hI𝒬) hmax
      (hcl (𝒬.erase I) hdown' (fun J hJ => hne J (Finset.mem_of_mem_erase hJ)) hcard')
    rwa [Finset.insert_erase hI𝒬] at h

/-- **`Mil26.linsystextns`** ([Mil26] L1035-L1049, "Common extensions in linear systems of varieties -- weak gluing"),
with the statement of `simextcorsinglevar` for `I = [k]` as a hypothesis (`SimExtUnivStmt k`). See `linsystextns`. -/
theorem linsystextns_of_univ (k : ℕ) (hk : 0 < k) (huniv : SimExtUnivStmt k) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r) (s : ℕ)
        (c : ℝ), 0 < c → c ≤ 1 →
        ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (α' : LinSys p A G r'), Z.IsHomogeneous ∧
          (t : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧
          (r' : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
          ∀ (W : MixedLinearMap p G s), W.IsHomogeneous →
            GlueS p c ((c / 2) ^ E) W.zeroSet α.zeroSet Z.zeroSet α'.zeroSet := by
  classical
  set 𝒬 : Finset (Finset (Fin k)) := Finset.univ.filter fun J => J.Nonempty with h𝒬
  obtain ⟨E, -, hE⟩ := ext_all k hk huniv 𝒬.card
  refine ⟨E, fun p _ => ?_⟩
  obtain ⟨C, D, hC, hD, hcl⟩ := hE p
  refine ⟨C, D, by linarith, by linarith, ?_⟩
  intro G _ _ _ A _ _ _ r α s c hc hc1
  have hdown : IsDown 𝒬 := fun J _ K hK _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩
  have hne : ∀ J ∈ 𝒬, J.Nonempty := fun J hJ => (Finset.mem_filter.1 hJ).2
  obtain ⟨t, Z, r', α', hZ, ht, hr', -, hsub, hG⟩ := hcl 𝒬 hdown hne rfl G A r α
    (fun j => Finset.mem_filter.2 ⟨Finset.mem_univ _, α.supp_nonempty j⟩) s c hc hc1
  exact ⟨t, Z, r', α', hZ, ht, hr', hsub, hG⟩

/-- **`Mil26.linsystextns`** ([Mil26] L1035-L1049, Theorem "Common extensions in linear systems of varieties -- weak
gluing"). For a linear system `(V_a)_{a ∈ G_0}` of multilinear varieties in `G_{[k]}` of codimension `r`, `s ∈ ℕ` and
`0 < c ≤ 1` there are a multilinear variety `Z = {ζ = 0}` (homogeneous) of codimension `t ≤ C (r + s + log c⁻¹)^D` and
a linear system `(Ṽ_a)`, `Ṽ_a ⊆ V_a`, of codimension `r' ≤ C (r + s + log c⁻¹)^D`, both depending on the system, `s`
and `c` only, such that (`GlueS`): whenever `X ⊆ G_0`, `W` is a multilinear variety of codimension `s`, `φ_a` is
multilinear on `W ∩ V_a` for `a ∈ X`, and `φ_a = φ_b` on `W ∩ V_a ∩ V_b` for at least `c|G_0|²` pairs `(a, b) ∈ X × X`
(`AgreeingPairs`, display `agreeing-triangles-cond`), there is a **multilinear** `Ψ : W ∩ Z → H` with `Ψ = φ_a` on
`W ∩ Z ∩ Ṽ_a` for at least `(c/2)^E |G_0|` elements `a ∈ X`.

Constants: `E` depends on `k` only and precedes `p`; `C, D` depend on `k, p` (the source: "`O(1)` depends on `p, k`").

Deviations from the printed statement : `Ψ` is multilinear; the elements `a` are in `X`; `0 < c ≤ 1`;
`k ≥ 1`; the varieties are homogeneous, `W` has exactly `s` components; the system has the representation `LinSys`. -/
theorem linsystextns (k : ℕ) (hk : 0 < k) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r) (s : ℕ)
        (c : ℝ), 0 < c → c ≤ 1 →
        ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (α' : LinSys p A G r'), Z.IsHomogeneous ∧
          (t : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧
          (r' : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
          ∀ (W : MixedLinearMap p G s), W.IsHomogeneous →
            GlueS p c ((c / 2) ^ E) W.zeroSet α.zeroSet Z.zeroSet α'.zeroSet :=
  linsystextns_of_univ k hk (simext_cor_singlevar_univ k hk)

end Induction

end RestrictedAPInverse.Mil26E
