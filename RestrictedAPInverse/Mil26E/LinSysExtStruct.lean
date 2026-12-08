module

public import RestrictedAPInverse.Mil26E.LinSysExtCount
public import RestrictedAPInverse.Mil26E.LinSysExtClique

/-!
# [Mil26] §3: `linsystextns-induction`, the inductive claim and the gluing for varieties

Source passages (arXiv:2609.33733v2/multihom2.tex L1051-L1121):

* `linsystextns-induction` (L1051-L1053): `ExtClaim`, the statement of Theorem `linsystextns` for the systems whose
  coordinate sets lie in the down-set `𝒬`, with the further system `(Ṽ_a)` of the same kind;
* the base case (L1057, "trivial"): `ext_base`, for a system with no components a vertex of degree `≥ c|G_0|`
  gives `Ψ := φ_a`;
* `ext_glue_struct`: `ext_core` for the varieties of the inductive step (L1085-L1119), with the final assembly
  `Z_fin = Z_β ∩ Z^{IH} ∩ Z' ∩ Z^{IH2} ∩ Z̃`, `Ṽ_x = V_x ∩ V^{IH2}_x` (unwritten in the source).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section Claim

open Classical in
/-- **`linsystextns-induction`** ([Mil26] L1051-L1053): the statement of Theorem `linsystextns` for the linear systems
all of whose coordinate sets lie in `𝒬` (the `(𝒫 + {0})`-supported systems), with the density `(c/2)^E` and the
codimension bound `C (r + s + log c⁻¹)^D`; the system `(Ṽ_a)` of the conclusion has its coordinate sets in `𝒬`. -/
def ExtClaim (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (𝒬 : Finset (Finset ι)) (E : ℕ)
    (C D : ℝ) : Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r),
    (∀ j, α.supp j ∈ 𝒬) → ∀ (s : ℕ) (c : ℝ), 0 < c → c ≤ 1 →
    ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (α' : LinSys p A G r'), Z.IsHomogeneous ∧
      (t : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧ (r' : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧
      (∀ j, α'.supp j ∈ 𝒬) ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
      ∀ (W : MixedLinearMap p G s), W.IsHomogeneous →
        GlueS p c ((c / 2) ^ E) W.zeroSet α.zeroSet Z.zeroSet α'.zeroSet

end Claim

section Struct

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {A : Type} [AddCommGroup A] [Fintype A]

lemma extHom_append {r s : ℕ} {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} (hβ : β.IsHomogeneous)
    (hγ : γ.IsHomogeneous) : (β.append γ).IsHomogeneous := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

/-- A smaller density in the conclusion. -/
lemma GlueS.mono_right {c c' c'' : ℝ} {Wx ZI : Set (∀ i, G i)} {L LI : A → Set (∀ i, G i)}
    (h : GlueS p c c' Wx L ZI LI) (hle : c'' ≤ c') : GlueS p c c'' Wx L ZI LI := by
  intro H _ _ X φ hφ hag
  obtain ⟨Ψ, h1, h2⟩ := h H X φ hφ hag
  exact ⟨Ψ, h1, le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) h2⟩

/-- `V_a = V^low_a ∩ {β_a = 0} ∩ {ρ_a = 0}` ([Mil26] L1066). -/
lemma LinSys.zeroSet_split {r m t : ℕ} (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι)
    (hsupp : ∀ j, α.supp j ∈ insert I 𝒬) (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p)
    (hzero : ∀ a x, (∀ l, α.alphaI I l a x = 0) ↔
      (∀ i, α.combA I (lam i) a x = 0) ∧ ∀ j, α.combA I (mu j) a x = 0) (a : A) :
    α.zeroSet a = α.zeroSetQ 𝒬 a ∩ α.combSet I lam a ∩ α.combSet I mu a := by
  ext x
  constructor
  · intro h
    have h' : ∀ l, α.alphaI I l a x = 0 := by
      intro l
      unfold LinSys.alphaI
      split_ifs
      · exact h l
      · rfl
    exact ⟨⟨fun j _ => h j, ((hzero a x).1 h').1⟩, ((hzero a x).1 h').2⟩
  · rintro ⟨⟨hQ, hB⟩, hR⟩ j
    rcases Finset.mem_insert.1 (hsupp j) with hj | hj
    · have := (hzero a x).2 ⟨hB, hR⟩ j
      simpa [LinSys.alphaI, hj] using this
    · exact hQ j hj

open Classical in
/-- **The base case of `linsystextns-induction`** ([Mil26] L1057): for a system with no components
(`V_a = G_{[k]}`) a vertex `a` with at least `c|G_0|` agreeing partners gives `Ψ := φ_a`, `Z := G_{[k]}`. -/
theorem ext_base (α : LinSys p A G 0) {s : ℕ} (c : ℝ) (hc : 0 < c) (W : MixedLinearMap p G s) :
    GlueS p c c W.zeroSet α.zeroSet (MixedLinearMap.empty : MixedLinearMap p G 0).zeroSet α.zeroSet := by
  intro H _ _ X φ hφ hag
  unfold AgreeingPairs at hag
  set N : ℝ := (Fintype.card A : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set g : A → ℝ := fun a => ((X.filter fun b => AgreeingPair W.zeroSet α.zeroSet φ a b).card : ℝ) with hg
  have hsum : (((X ×ˢ X).filter fun q : A × A => AgreeingPair W.zeroSet α.zeroSet φ q.1 q.2).card : ℝ) =
      ∑ a ∈ X, g a := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = ((X.filter fun b => AgreeingPair W.zeroSet α.zeroSet φ a b).card : ℝ)
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hsum] at hag
  have hXne : X.Nonempty := by
    by_contra hX
    rw [Finset.not_nonempty_iff_eq_empty] at hX
    rw [hX, Finset.sum_empty] at hag
    have : 0 < c * N ^ 2 := by positivity
    linarith
  have hXc : (X.card : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Finset.card_le_univ X
  obtain ⟨a, haX, ha⟩ : ∃ a ∈ X, c * N ≤ g a := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ a ∈ X, g a < ∑ _a ∈ X, c * N := Finset.sum_lt_sum_of_nonempty hXne hcon
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (X.card : ℝ) * (c * N) ≤ N * (c * N) := mul_le_mul_of_nonneg_right hXc (by positivity)
    nlinarith
  have huniv : ∀ b, α.zeroSet b = Set.univ := fun b => Set.eq_univ_of_forall fun x j => Fin.elim0 j
  refine ⟨φ a, (hφ a haX).mono (fun u hu => ⟨hu.1, by rw [huniv]; trivial⟩), ?_⟩
  refine ha.trans (Nat.cast_le.2 (Finset.card_le_card ?_))
  intro b hb
  obtain ⟨hbX, hab⟩ := Finset.mem_filter.1 hb
  refine Finset.mem_filter.2 ⟨hbX, ?_⟩
  intro u hW _ hVb
  exact hab u hW (by rw [huniv]; trivial) hVb

open Classical in
/-- **`linsystextns-induction`, the gluing for varieties** ([Mil26] L1085-L1119): `ext_core` with the varieties
`W'`, `Z_β` (inside all `{β_a = 0}`), `Z^{IH}`, `Z̃`, `Z'`, `Z^{IH2}` and the systems `V^{IH}`, `V^{IH2}`; the conclusion is on
`Z_fin = Z_β ∩ Z^{IH} ∩ Z' ∩ Z^{IH2} ∩ Z̃` with `Ṽ_x = V_x ∩ V^{IH2}_x`. -/
theorem ext_glue_struct {r m t : ℕ} (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι)
    (hsupp : ∀ j, α.supp j ∈ insert I 𝒬) (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p)
    (hzero : ∀ a x, (∀ l, α.alphaI I l a x = 0) ↔
      (∀ i, α.combA I (lam i) a x = 0) ∧ ∀ j, α.combA I (mu j) a x = 0)
    (s : ℕ) (c₁ c₂ c₅ ε : ℝ) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1)
    (hε : ε ≤ c₁ ^ 3 * c₂ ^ 2 / 32)
    {tβ tI tt t' t2 rI r2 : ℕ} (Zβ : MixedLinearMap p G tβ) (ZI : MixedLinearMap p G tI)
    (Zt : MixedLinearMap p G tt) (Z' : MixedLinearMap p G t') (ZI2 : MixedLinearMap p G t2)
    (αI : LinSys p A G rI) (αI2 : LinSys p A G r2)
    (hZβh : Zβ.IsHomogeneous) (hZIh : ZI.IsHomogeneous) (hZ'h : Z'.IsHomogeneous)
    (hZβ : ∀ a, Zβ.zeroSet ⊆ α.combSet I lam a) (hαI : ∀ a, αI.zeroSet a ⊆ α.zeroSetQ 𝒬 a)
    (hG1 : ∀ W : MixedLinearMap p G (s + tβ + α.lowCard 𝒬), W.IsHomogeneous →
      GlueS p (c₁ ^ 2 / 2) c₂ W.zeroSet (α.lowSys 𝒬).zeroSet ZI.zeroSet αI.zeroSet)
    (hV1 : ∀ W : MixedLinearMap p G (s + tβ + tI + r), W.IsHomogeneous →
      VanS p c₂ W.zeroSet αI.zeroSet Zt.zeroSet)
    (hV2 : ∀ W : MixedLinearMap p G (s + tβ + tI + α.lowCard 𝒬 + α.lowCard 𝒬), W.IsHomogeneous →
      VanS p (c₁ ^ 2 * c₂ ^ 2 / 16) W.zeroSet αI.zeroSet Z'.zeroSet)
    (hG2 : ∀ W : MixedLinearMap p G (s + tβ + tI + t'), W.IsHomogeneous →
      GlueS p (c₁ ^ 2 * c₂ ^ 2 / 16) c₅ W.zeroSet (α.lowSys 𝒬).zeroSet ZI2.zeroSet αI2.zeroSet)
    (W' : MixedLinearMap p G s) (hW' : W'.IsHomogeneous)
    (hPE : ((univ.filter fun q : A × A =>
        ¬ PairExt p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2 ∩
            α.combSet I lam q.1 ∩ α.combSet I lam q.2)
          (α.combSet I mu q.1) (α.combSet I mu q.2)).card : ℝ) ≤ ε * (Fintype.card A : ℝ) ^ 2)
    (hTV : ((univ.filter fun q : A × (A × A) =>
        ¬ TripVan p (W'.zeroSet ∩ α.zeroSetQ 𝒬 q.1 ∩ α.zeroSetQ 𝒬 q.2.1 ∩ α.zeroSetQ 𝒬 q.2.2 ∩
            α.combSet I lam q.1 ∩ α.combSet I lam q.2.1 ∩ α.combSet I lam q.2.2)
          (α.combSet I mu q.1) (α.combSet I mu q.2.1) (α.combSet I mu q.2.2)).card : ℝ) ≤
        ε * (Fintype.card A : ℝ) ^ 3)
    (H : Type) [AddCommGroup H] [Module (ZMod p) H] (X' : Finset A) (φ : A → (∀ i, G i) → H)
    (hφ : ∀ a ∈ X', IsMultilinearOn (W'.zeroSet ∩ α.zeroSet a) (φ a))
    (hX' : c₁ * (Fintype.card A : ℝ) ≤ X'.card)
    (hcl : ∀ x ∈ X', ∀ y ∈ X', ∀ u, u ∈ W'.zeroSet → u ∈ α.zeroSet x → u ∈ α.zeroSet y → φ x u = φ y u) :
    ∃ Ψ : (∀ i, G i) → H,
      IsMultilinearOn (W'.zeroSet ∩ (Zβ.append (ZI.append (Z'.append (ZI2.append Zt)))).zeroSet) Ψ ∧
      c₅ * (Fintype.card A : ℝ) ≤ ((X'.filter fun a => ∀ u, u ∈ W'.zeroSet →
        u ∈ (Zβ.append (ZI.append (Z'.append (ZI2.append Zt)))).zeroSet → u ∈ (α.append αI2).zeroSet a →
        Ψ u = φ a u).card : ℝ) := by
  have hsplit := fun a => α.zeroSet_split 𝒬 I hsupp lam mu hzero a
  have elow : (α.lowSys 𝒬).zeroSet = α.zeroSetQ 𝒬 := funext (α.zeroSet_lowSys 𝒬)
  have hG1' : ∀ x, GlueS p (c₁ ^ 2 / 2) c₂ (W'.zeroSet ∩ Zβ.zeroSet ∩ α.zeroSetQ 𝒬 x) (α.zeroSetQ 𝒬)
      ZI.zeroSet αI.zeroSet := by
    intro x
    have h := hG1 ((W'.append Zβ).append ((α.lowSys 𝒬).toMLM x))
      (extHom_append (extHom_append hW' hZβh) ((α.lowSys 𝒬).toMLM_isHomogeneous x))
    rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append, LinSys.zeroSet_toMLM, elow] at h
    exact h
  have hV1' : ∀ x, VanS p c₂ (W'.zeroSet ∩ Zβ.zeroSet ∩ ZI.zeroSet ∩
      (α.zeroSetQ 𝒬 x ∩ α.combSet I lam x ∩ α.combSet I mu x)) αI.zeroSet Zt.zeroSet := by
    intro x
    have h := hV1 (((W'.append Zβ).append ZI).append (α.toMLM x))
      (extHom_append (extHom_append (extHom_append hW' hZβh) hZIh) (α.toMLM_isHomogeneous x))
    rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append,
      LinSys.zeroSet_toMLM, hsplit x] at h
    exact h
  have hV2' : ∀ x x', VanS p (c₁ ^ 2 * c₂ ^ 2 / 16) (W'.zeroSet ∩ Zβ.zeroSet ∩ ZI.zeroSet ∩
      α.zeroSetQ 𝒬 x ∩ α.zeroSetQ 𝒬 x') αI.zeroSet Z'.zeroSet := by
    intro x x'
    have h := hV2 ((((W'.append Zβ).append ZI).append ((α.lowSys 𝒬).toMLM x)).append
        ((α.lowSys 𝒬).toMLM x'))
      (extHom_append (extHom_append (extHom_append (extHom_append hW' hZβh) hZIh)
        ((α.lowSys 𝒬).toMLM_isHomogeneous x)) ((α.lowSys 𝒬).toMLM_isHomogeneous x'))
    rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append,
      MixedLinearMap.zeroSet_append, LinSys.zeroSet_toMLM, LinSys.zeroSet_toMLM, elow] at h
    exact h
  have hG2' : GlueS p (c₁ ^ 2 * c₂ ^ 2 / 16) c₅ (W'.zeroSet ∩ Zβ.zeroSet ∩ ZI.zeroSet ∩ Z'.zeroSet)
      (α.zeroSetQ 𝒬) ZI2.zeroSet αI2.zeroSet := by
    have h := hG2 (((W'.append Zβ).append ZI).append Z')
      (extHom_append (extHom_append (extHom_append hW' hZβh) hZIh) hZ'h)
    rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append,
      elow] at h
    exact h
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := ext_core (p := p) W'.zeroSet Zβ.zeroSet ZI.zeroSet Zt.zeroSet Z'.zeroSet ZI2.zeroSet
    (α.zeroSetQ 𝒬) (α.combSet I lam) (α.combSet I mu) αI.zeroSet αI2.zeroSet c₁ c₂ c₅ ε hc₁ hc₁1 hc₂ hc₂1 hε
    hZβ hαI hG1' hV1' hV2' hG2' hPE hTV H X' φ
    (fun a ha => by rw [← hsplit a]; exact hφ a ha) hX'
    (fun x hx y hy u hW hVx hVy => hcl x hx y hy u hW (by rw [hsplit x]; exact hVx)
      (by rw [hsplit y]; exact hVy))
  have hZ : ∀ u, u ∈ (Zβ.append (ZI.append (Z'.append (ZI2.append Zt)))).zeroSet ↔
      u ∈ Zβ.zeroSet ∧ u ∈ ZI.zeroSet ∧ u ∈ Z'.zeroSet ∧ u ∈ ZI2.zeroSet ∧ u ∈ Zt.zeroSet := by
    intro u
    simp only [MixedLinearMap.zeroSet_append, Set.mem_inter_iff]
  refine ⟨Ψ, hΨ1.mono ?_, hΨ2.trans (Nat.cast_le.2 (Finset.card_le_card ?_))⟩
  · rintro u ⟨hW, hu⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := (hZ u).1 hu
    exact ⟨⟨⟨⟨hW, h1⟩, h2⟩, h3⟩, h4⟩
  · intro a ha
    obtain ⟨haX, haΨ⟩ := Finset.mem_filter.1 ha
    refine Finset.mem_filter.2 ⟨haX, ?_⟩
    intro u hW hu hVa
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hZ u).1 hu
    rw [LinSys.zeroSet_append] at hVa
    exact haΨ u ⟨⟨⟨⟨hW, h1⟩, h2⟩, h3⟩, h4⟩ h5 (by rw [← hsplit a]; exact hVa.1) hVa.2

end Struct

end RestrictedAPInverse.Mil26E
