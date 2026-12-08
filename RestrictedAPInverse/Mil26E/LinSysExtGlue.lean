module

public import RestrictedAPInverse.Mil26E.LinSysExtNum

/-!
# [Mil26] §3: `linsystextns-induction`, the inductive step for a clique
Steps of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1065-L1119): `choose-eta-and-variety-Z`,
`apply-induction-hypothesis`, `fix-Psi-by-vanishing`, `agreement-of-Psi`, `final-application`, with the codimension
bounds.

* `GlueC`: the conclusion of the step for a clique `X'` (all pairs of `X'` agree on `W'`), at the level of sets;
* `ext_glue_clique`: the step for a clique: from `ExtClaim` for `𝒬` to `GlueC` for the systems with coordinate sets in
  `𝒬 ∪ {I}`, for a nonempty `I` contained in no member of `𝒬`. The varieties are chosen in the order `η`, the split
  (`sys_split`), `Z_β` (`ext_Zbeta`), `Z^{IH}, V^{IH}` (induction hypothesis, density `c₁²/2`), `Z̃` (`lin_sys_vanishing`,
  density `c₂`), `Z'` (`lin_sys_vanishing`, density `c₁²c₂²/16`), `Z^{IH2}, V^{IH2}` (induction hypothesis, density
  `c₁²c₂²/16`); none depends on `W'`, `X'` or the maps (`Z̃` is the raw output of `lin-sys-vanishing`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section GlueCDef

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {A : Type}

open Classical in
/-- The conclusion of the inductive step for a clique: if all pairs of `X'` agree on `Wx` and `|X'| ≥ c|G_0|`, there is a
multilinear `Ψ` on `Wx ∩ ZI` that equals `φ_a` on `Wx ∩ ZI ∩ LI a` for at least `c'|G_0|` elements `a ∈ X'`. -/
def GlueC (p : ℕ) [Fintype A] (c c' : ℝ) (Wx : Set (∀ i, G i)) (V : A → Set (∀ i, G i))
    (ZI : Set (∀ i, G i)) (LI : A → Set (∀ i, G i)) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (X' : Finset A) (φ : A → (∀ i, G i) → H),
    (∀ a ∈ X', IsMultilinearOn (Wx ∩ V a) (φ a)) → c * (Fintype.card A : ℝ) ≤ X'.card →
    (∀ x ∈ X', ∀ y ∈ X', ∀ u, u ∈ Wx → u ∈ V x → u ∈ V y → φ x u = φ y u) →
    ∃ Ψ : (∀ i, G i) → H, IsMultilinearOn (Wx ∩ ZI) Ψ ∧
      c' * (Fintype.card A : ℝ) ≤
        ((X'.filter fun a => ∀ u, u ∈ Wx → u ∈ ZI → u ∈ LI a → Ψ u = φ a u).card : ℝ)

end GlueCDef

section Glue

lemma PBd.nonneg {f : ℕ → ℕ → ℝ → ℝ} (hf : PBd f) {r s : ℕ} {c : ℝ} (hr : 1 ≤ r) (hc : 0 < c)
    (hc1 : c ≤ 1) : 0 ≤ f r s c := by
  obtain ⟨_, _, _, _, h⟩ := hf
  exact (h r s c hr hc hc1).1

lemma PBd.congr {f g : ℕ → ℕ → ℝ → ℝ} (hf : PBd f) (h : ∀ r s c, g r s c = f r s c) : PBd g := by
  have : g = f := funext fun r => funext fun s => funext fun c => h r s c
  rw [this]
  exact hf

lemma cpow_mono {C D a b : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a) (hab : a ≤ b) :
    C * a ^ D ≤ C * b ^ D :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hD) hC

/-- **`linsystextns-induction`, the inductive step for a clique** ([Mil26] L1065-L1119). The constants `C₂, D₂`
depend on `k`, `p`, `E₁`, `C₁`, `D₁` only. -/
theorem ext_glue_clique (k : ℕ) (hk : 0 < k) (huniv : SimExtUnivStmt k) (E₁ : ℕ) (p : ℕ) [Fact p.Prime]
    (C₁ D₁ : ℝ) (hC₁ : 1 ≤ C₁) (hD₁ : 1 ≤ D₁) :
    ∃ C₂ D₂ : ℝ, 1 ≤ C₂ ∧ 1 ≤ D₂ ∧ ∀ (𝒬 : Finset (Finset (Fin k))) (I : Finset (Fin k)), I.Nonempty →
      (∀ J ∈ 𝒬, ¬ I ⊆ J) → ExtClaim p 𝒬 E₁ C₁ D₁ →
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r), 1 ≤ r →
      (∀ j, α.supp j ∈ insert I 𝒬) → ∀ (s : ℕ) (c₁ : ℝ), 0 < c₁ → c₁ ≤ 1 →
      ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (α' : LinSys p A G r'), Z.IsHomogeneous ∧
        (t : ℝ) ≤ C₂ * ((r : ℝ) + s + Real.log c₁⁻¹) ^ D₂ ∧
        (r' : ℝ) ≤ C₂ * ((r : ℝ) + s + Real.log c₁⁻¹) ^ D₂ ∧
        (∀ j, α'.supp j ∈ insert I 𝒬) ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
        ∀ (W' : MixedLinearMap p G s), W'.IsHomogeneous →
          GlueC p c₁ ((c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16 / 2) ^ E₁) W'.zeroSet α.zeroSet Z.zeroSet α'.zeroSet := by
  obtain ⟨Cv3, hT⟩ := tripvan_count (Fin k)
  obtain ⟨Cs, hP⟩ := pairext_count k hk huniv
  obtain ⟨Ccf, Acf, hCcf, hAcf, hZb⟩ := ext_Zbeta (Fin k)
  obtain ⟨Cl, Dl, hCl, hDl, hvan⟩ := lin_sys_vanishing (Fin k) p
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hC₁0 : (0 : ℝ) ≤ C₁ := by linarith
  have hD₁0 : (0 : ℝ) ≤ D₁ := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Cs + Cv3 := ⟨_, rfl⟩
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  -- the bounds (opaque functions with their equations)
  obtain ⟨fLη, hfLη⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c = extLogEta p k M (20 * r + 2 * s) E₁ c :=
    ⟨_, fun _ _ _ => rfl⟩
  have hpLη : PBd fLη := (pbd_extLogEta p k M E₁ hp0).congr hfLη
  obtain ⟨fβ, hfβ⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c = (r : ℝ) * (Ccf * fLη r s c ^ Acf) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hpβ : PBd fβ := (PBd.rr.mul (hpLη.cpow Ccf Acf hCcf.le hAcf.le)).congr hfβ
  obtain ⟨fL2, hfL2⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c,
      f r s c = (E₁ : ℝ) * (Real.log 4 + 2 * Real.log c⁻¹) := ⟨_, fun _ _ _ => rfl⟩
  have hpL2 : PBd fL2 := ((PBd.const (E₁ : ℝ) (Nat.cast_nonneg _)).mul
    ((PBd.const _ hl4).add (PBd.logc.const_mul 2 (by norm_num)))).congr hfL2
  obtain ⟨fL4, hfL4⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c,
      f r s c = Real.log 16 + 2 * Real.log c⁻¹ + 2 * fL2 r s c := ⟨_, fun _ _ _ => rfl⟩
  have hpL4 : PBd fL4 := (((PBd.const _ hl16).add (PBd.logc.const_mul 2 (by norm_num))).add
    (hpL2.const_mul 2 (by norm_num))).congr hfL4
  obtain ⟨fI, hfI⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c =
      C₁ * ((r : ℝ) + ((s : ℝ) + fβ r s c + r) + (Real.log 2 + 2 * Real.log c⁻¹)) ^ D₁ :=
    ⟨_, fun _ _ _ => rfl⟩
  have hpI : PBd fI := (((PBd.rr.add ((PBd.ss.add hpβ).add PBd.rr)).add
    ((PBd.const _ hl2).add (PBd.logc.const_mul 2 (by norm_num)))).cpow C₁ D₁ hC₁0 hD₁0).congr hfI
  obtain ⟨ft, hft⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c =
      Cl * (fI r s c + ((s : ℝ) + fβ r s c + fI r s c + r) + fL2 r s c) ^ Dl := ⟨_, fun _ _ _ => rfl⟩
  have hpt : PBd ft :=
    (((hpI.add (((PBd.ss.add hpβ).add hpI).add PBd.rr)).add hpL2).cpow Cl Dl hCl.le hDl.le).congr hft
  obtain ⟨f', hf'⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c =
      Cl * (fI r s c + ((s : ℝ) + fβ r s c + fI r s c + r + r) + fL4 r s c) ^ Dl := ⟨_, fun _ _ _ => rfl⟩
  have hp' : PBd f' := (((hpI.add ((((PBd.ss.add hpβ).add hpI).add PBd.rr).add PBd.rr)).add hpL4).cpow
    Cl Dl hCl.le hDl.le).congr hf'
  obtain ⟨f2, hf2⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ, ∀ r s c, f r s c =
      C₁ * ((r : ℝ) + ((s : ℝ) + fβ r s c + fI r s c + f' r s c) + fL4 r s c) ^ D₁ :=
    ⟨_, fun _ _ _ => rfl⟩
  have hp2 : PBd f2 :=
    (((PBd.rr.add (((PBd.ss.add hpβ).add hpI).add hp')).add hpL4).cpow C₁ D₁ hC₁0 hD₁0).congr hf2
  obtain ⟨C₂, D₂, hC₂, hD₂, hbound⟩ :=
    (hpβ.add (hpI.add (hp'.add (hp2.add hpt)))).add (PBd.rr.add hp2)
  refine ⟨C₂, D₂, hC₂, hD₂, ?_⟩
  intro 𝒬 I hI hmax hIH G _ _ _ A _ _ _ r α hr hsupp s c₁ hc₁ hc₁1
  obtain ⟨-, hallle⟩ := hbound r s c₁ hr hc₁ hc₁1
  have hβ0 := hpβ.nonneg (s := s) hr hc₁ hc₁1
  have hI0 := hpI.nonneg (s := s) hr hc₁ hc₁1
  have h'0 := hp'.nonneg (s := s) hr hc₁ hc₁1
  have h20 := hp2.nonneg (s := s) hr hc₁ hc₁1
  have ht0 := hpt.nonneg (s := s) hr hc₁ hc₁1
  have hL20 := hpL2.nonneg (r := r) (s := s) hr hc₁ hc₁1
  have hL40 := hpL4.nonneg (r := r) (s := s) hr hc₁ hc₁1
  obtain ⟨hLc, -⟩ := pbd_base (s := s) hr hc₁ hc₁1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  -- the parameters
  have hc₂ := extC2_pos hc₁ E₁
  have hc₂1 := extC2_le_one hc₁ hc₁1 E₁
  have hu0 := extU_pos hp0 M (20 * r + 2 * s)
  have hu1 := extU_le_one hp0 M (20 * r + 2 * s)
  have hη0 := extEta_pos hp0 k M (20 * r + 2 * s) E₁ hc₁
  have hη2 := extEta_le_half hp0 k M (20 * r + 2 * s) E₁ hc₁ hc₁1
  have hηm := extEta_mul hp0 k M (20 * r + 2 * s) E₁ c₁
  have hηlog := log_extEta hp0 k M (20 * r + 2 * s) E₁ hc₁
  obtain ⟨m, t, lam, mu, hmt, hbiased, hzero, hunb⟩ := sys_split α I (extEta p k M (20 * r + 2 * s) E₁ c₁)
  obtain ⟨tβ, Zβ, hZβh, htβ, hZβ⟩ := hZb p G A r α I m lam (by omega) _ hη0 hη2 hbiased
  rw [hηlog, ← hfLη, ← hfβ] at htβ
  have hlow : ((α.lowCard 𝒬 : ℕ) : ℝ) ≤ r := by exact_mod_cast α.lowCard_le 𝒬
  have hlow0 : (0 : ℝ) ≤ ((α.lowCard 𝒬 : ℕ) : ℝ) := Nat.cast_nonneg _
  have htβ0 : (0 : ℝ) ≤ (tβ : ℝ) := Nat.cast_nonneg _
  -- the induction hypothesis, first time
  have hd0 : 0 < c₁ ^ 2 / 2 := by positivity
  have hd1 : c₁ ^ 2 / 2 ≤ 1 := by nlinarith
  obtain ⟨tI, ZI, rI, αI, hZIh, htI, hrI, -, hαIsub, hG1⟩ := hIH G A (α.lowCard 𝒬) (α.lowSys 𝒬)
    (α.lowSys_supp_mem 𝒬) (s + tβ + α.lowCard 𝒬) (c₁ ^ 2 / 2) hd0 hd1
  have hlogd : Real.log (c₁ ^ 2 / 2)⁻¹ = Real.log 2 + 2 * Real.log c₁⁻¹ := by
    rw [Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hIarg : ((α.lowCard 𝒬 : ℕ) : ℝ) + ((s + tβ + α.lowCard 𝒬 : ℕ) : ℝ) + Real.log (c₁ ^ 2 / 2)⁻¹ ≤
      (r : ℝ) + ((s : ℝ) + fβ r s c₁ + r) + (Real.log 2 + 2 * Real.log c₁⁻¹) := by
    rw [hlogd]
    push_cast
    linarith
  have hIarg0 : 0 ≤ ((α.lowCard 𝒬 : ℕ) : ℝ) + ((s + tβ + α.lowCard 𝒬 : ℕ) : ℝ) +
      Real.log (c₁ ^ 2 / 2)⁻¹ := by
    rw [hlogd]
    positivity
  have htI' : (tI : ℝ) ≤ fI r s c₁ := by
    rw [hfI]; exact htI.trans (cpow_mono hC₁0 hD₁0 hIarg0 hIarg)
  have hrI' : (rI : ℝ) ≤ fI r s c₁ := by
    rw [hfI]; exact hrI.trans (cpow_mono hC₁0 hD₁0 hIarg0 hIarg)
  have htI0 : (0 : ℝ) ≤ (tI : ℝ) := Nat.cast_nonneg _
  have hrI0 : (0 : ℝ) ≤ (rI : ℝ) := Nat.cast_nonneg _
  -- the variety `Z̃`
  obtain ⟨tt, Zt, hZth, htt, hV1⟩ := hvan G A rI αI (s + tβ + tI + r) (extC2 E₁ c₁) hc₂ hc₂1
  have hlogc2 : Real.log (extC2 E₁ c₁)⁻¹ = fL2 r s c₁ := by
    rw [hfL2]; exact log_inv_extC2 hc₁ E₁
  have htt' : (tt : ℝ) ≤ ft r s c₁ := by
    rw [hft]
    refine htt.trans (cpow_mono hCl.le hDl.le ?_ ?_)
    · rw [hlogc2]; positivity
    · rw [hlogc2]
      push_cast
      linarith
  -- the variety `Z'`
  have hc₄0 : 0 < c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16 := by positivity
  have hc₄1 : c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16 ≤ 1 := by
    have h1 : c₁ ^ 2 ≤ 1 := pow_le_one₀ hc₁.le hc₁1
    have h2 : extC2 E₁ c₁ ^ 2 ≤ 1 := pow_le_one₀ hc₂.le hc₂1
    have h3 : 0 ≤ c₁ ^ 2 := by positivity
    have h4 : 0 ≤ extC2 E₁ c₁ ^ 2 := by positivity
    nlinarith
  have hlogc4 : Real.log (c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16)⁻¹ = fL4 r s c₁ := by
    have h1 := log_inv_extC2 hc₁ E₁
    rw [Real.log_inv] at h1
    rw [hfL4, hfL2, Real.log_inv, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← h1, Real.log_inv]
    push_cast
    ring
  obtain ⟨t', Z', hZ'h, ht', hV2⟩ := hvan G A rI αI (s + tβ + tI + α.lowCard 𝒬 + α.lowCard 𝒬)
    (c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16) hc₄0 hc₄1
  have ht'' : (t' : ℝ) ≤ f' r s c₁ := by
    rw [hf']
    refine ht'.trans (cpow_mono hCl.le hDl.le ?_ ?_)
    · rw [hlogc4]; positivity
    · rw [hlogc4]
      push_cast
      linarith
  have ht'0 : (0 : ℝ) ≤ (t' : ℝ) := Nat.cast_nonneg _
  -- the induction hypothesis, second time
  obtain ⟨t2, ZI2, r2, αI2, hZI2h, ht2, hr2, hαI2s, -, hG2⟩ := hIH G A (α.lowCard 𝒬) (α.lowSys 𝒬)
    (α.lowSys_supp_mem 𝒬) (s + tβ + tI + t') (c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16) hc₄0 hc₄1
  have h2arg : ((α.lowCard 𝒬 : ℕ) : ℝ) + ((s + tβ + tI + t' : ℕ) : ℝ) +
      Real.log (c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16)⁻¹ ≤
      (r : ℝ) + ((s : ℝ) + fβ r s c₁ + fI r s c₁ + f' r s c₁) + fL4 r s c₁ := by
    rw [hlogc4]
    push_cast
    linarith
  have h2arg0 : 0 ≤ ((α.lowCard 𝒬 : ℕ) : ℝ) + ((s + tβ + tI + t' : ℕ) : ℝ) +
      Real.log (c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16)⁻¹ := by
    rw [hlogc4]
    positivity
  have ht2' : (t2 : ℝ) ≤ f2 r s c₁ := by
    rw [hf2]; exact ht2.trans (cpow_mono hC₁0 hD₁0 h2arg0 h2arg)
  have hr2' : (r2 : ℝ) ≤ f2 r s c₁ := by
    rw [hf2]; exact hr2.trans (cpow_mono hC₁0 hD₁0 h2arg0 h2arg)
  refine ⟨tβ + (tI + (t' + (t2 + tt))), Zβ.append (ZI.append (Z'.append (ZI2.append Zt))), r + r2,
    α.append αI2, extHom_append hZβh (extHom_append hZIh (extHom_append hZ'h (extHom_append hZI2h hZth))),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hallle
    push_cast
    linarith
  · refine le_trans ?_ hallle
    push_cast
    linarith
  · exact LinSys.append_supp_mem α αI2 (fun S => S ∈ insert I 𝒬) hsupp
      (fun j => Finset.mem_insert_of_mem (hαI2s j))
  · intro a
    rw [LinSys.zeroSet_append]
    exact Set.inter_subset_left
  · intro W' hW' H _ _ X' φ hφ hX' hcl
    have hthrP : extU p M (20 * r + 2 * s) ≤ ((p : ℝ) ^ (Cs * (6 * r + s + 1)))⁻¹ := by
      unfold extU
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul (by omega) (by omega)))
    have hthrT : extU p M (20 * r + 2 * s) ≤ ((p : ℝ) ^ (Cv3 * (9 * r + s)))⁻¹ := by
      unfold extU
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul (by omega) (by omega)))
    have hPE := hP p G A r α 𝒬 I hI hmax m t lam mu hmt _ hη0.le hunb s W' hW' _ hu0 hthrP
    have hTV := hT p G A r α 𝒬 I hI hmax m t lam mu hmt _ hη0.le hunb s W' hW' _ hu0 hthrT
    have hq0 : 0 ≤ extEta p k M (20 * r + 2 * s) E₁ c₁ / extU p M (20 * r + 2 * s) ^ 3 := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h3 : (0 : ℝ) ≤ (p : ℝ) ^ (20 * r + 2 * s) := by positivity
    have hPE' := hPE.trans (show _ ≤ c₁ ^ 3 * extC2 E₁ c₁ ^ 2 / 32 * (Fintype.card A : ℝ) ^ 2 from by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← hηm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hp1 (by omega)) (by linarith)) hq0)
    have hTV' := hTV.trans (show _ ≤ c₁ ^ 3 * extC2 E₁ c₁ ^ 2 / 32 * (Fintype.card A : ℝ) ^ 3 from by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← hηm]
      have h1 : (p : ℝ) ^ (9 * r + s) ≤ (p : ℝ) ^ (20 * r + 2 * s) := pow_le_pow_right₀ hp1 (by omega)
      have h2 : extEta p k M (20 * r + 2 * s) E₁ c₁ / extU p M (20 * r + 2 * s) ^ 2 ≤
          extEta p k M (20 * r + 2 * s) E₁ c₁ / extU p M (20 * r + 2 * s) ^ 3 := by
        refine div_le_div_of_nonneg_left hη0.le (by positivity) ?_
        have : extU p M (20 * r + 2 * s) ^ 3 = extU p M (20 * r + 2 * s) ^ 2 * extU p M (20 * r + 2 * s) := by
          ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) hu1
      calc (p : ℝ) ^ (9 * r + s) * (extEta p k M (20 * r + 2 * s) E₁ c₁ / extU p M (20 * r + 2 * s) ^ 2)
          ≤ (p : ℝ) ^ (20 * r + 2 * s) *
            (extEta p k M (20 * r + 2 * s) E₁ c₁ / extU p M (20 * r + 2 * s) ^ 3) :=
            mul_le_mul h1 h2 (by positivity) h3
        _ ≤ ((k : ℝ) + 1) * (p : ℝ) ^ (20 * r + 2 * s) *
            (extEta p k M (20 * r + 2 * s) E₁ c₁ / extU p M (20 * r + 2 * s) ^ 3) := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (mul_nonneg h3 hq0) hk1)
    have hG1' : ∀ W : MixedLinearMap p G (s + tβ + α.lowCard 𝒬), W.IsHomogeneous →
        GlueS p (c₁ ^ 2 / 2) (extC2 E₁ c₁) W.zeroSet (α.lowSys 𝒬).zeroSet ZI.zeroSet αI.zeroSet := by
      intro W hW
      have h := hG1 W hW
      have e : (c₁ ^ 2 / 2 / 2) ^ E₁ = extC2 E₁ c₁ := by
        unfold extC2
        congr 1
        ring
      rw [e] at h
      exact h
    have hV1' : ∀ W : MixedLinearMap p G (s + tβ + tI + r), W.IsHomogeneous →
        VanS p (extC2 E₁ c₁) W.zeroSet αI.zeroSet Zt.zeroSet := by
      intro W hW H _ _ ψ hψ hcount x hx hZ
      refine hV1 W hW H ψ hψ ?_ x hx hZ
      convert hcount
    have hV2' : ∀ W : MixedLinearMap p G (s + tβ + tI + α.lowCard 𝒬 + α.lowCard 𝒬), W.IsHomogeneous →
        VanS p (c₁ ^ 2 * extC2 E₁ c₁ ^ 2 / 16) W.zeroSet αI.zeroSet Z'.zeroSet := by
      intro W hW H _ _ ψ hψ hcount x hx hZ
      refine hV2 W hW H ψ hψ ?_ x hx hZ
      convert hcount
    exact ext_glue_struct α 𝒬 I hsupp lam mu hzero s c₁ (extC2 E₁ c₁) _ _ hc₁ hc₁1 hc₂ hc₂1 le_rfl
      Zβ ZI Zt Z' ZI2 αI αI2 hZβh hZIh hZ'h hZβ
      (fun a => by rw [← α.zeroSet_lowSys]; exact hαIsub a) hG1' hV1' hV2' hG2 W' hW' hPE' hTV' H X' φ hφ hX' hcl

end Glue

end RestrictedAPInverse.Mil26E
