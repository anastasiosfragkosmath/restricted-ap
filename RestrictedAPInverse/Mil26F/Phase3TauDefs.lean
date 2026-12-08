module

public import RestrictedAPInverse.Mil26F.Phase3TauFn
public import RestrictedAPInverse.Mil26F.Phase3Split

/-!
# [Mil26] the `τ` extension and agreement claims: the objects

Definitions for the claims of the proof of Proposition `inductivemlbogstep` (arXiv:2609.33733v2/multihom2.tex L1576-L1611), in the
setting of `MLBogData` (`Phase3Defs`) with the split `(λ_x, μ_x)` of `Phase3Split`.

* `MLBogData.Svar x`: `S_x = C_x ∩ L_x ∩ V_x` (L1493-L1500) with `m + (m + (r + r))` components;
* `MLBogData.Resp φ q`: the additive tuple `q` is variety-respected for the system `(φ_x : S_x → H)` (L1342): `∑ (-1)^j φ_{q_j}(w) = 0`
  for `w ∈ ∩_j S_{q_j}`; this is `IsVarietyRespected` for the MM-maps `(S_x, φ_x)` (the maps `φ_x` are multilinear on `S_x` for
  `x ∈ X`; the value outside `X` is irrelevant for the tuples in `X`);
* `QrSplit lam`: the extension of the independent family `λ_x` to a basis `(λ_x, μ_x)` of `F_p^r` (L1569);
* `MLBogData.Dtil lam a x y`: `D̃_{a,x,y} = D_{a,x} ∩ D_{a,y} ∩ (R_{a,x} ∩ R_{a,y})` (L1604-L1606), as a mixed-linear map;
* `MLBogData.Adm`: the multilinear forms `θ_i, γ_i` have a nonempty coordinate set or are `0` (the reading of
  "multilinear form" used here; used to know that the varieties are homogeneous after the compression `nzVar`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Adm

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {N M : ℕ}

/-- Every component has a nonempty coordinate set or is identically `0`. -/
def TauAdmVar (B : MixedLinearMap p G N) : Prop := ∀ j, (B.supp j).Nonempty ∨ ∀ y, B.comp j y = 0

lemma TauAdmVar.append {A : MixedLinearMap p G N} {B : MixedLinearMap p G M} (hA : TauAdmVar A) (hB : TauAdmVar B) :
    TauAdmVar (A.append B) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hA j
  · simpa [MixedLinearMap.append] using hB j

lemma TauAdmVar.piVar {n s : ℕ} {β : Fin n → MixedLinearMap p G s} (h : ∀ i, TauAdmVar (β i)) : TauAdmVar (piVar β) :=
  fun j => h (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

lemma admVar_padVar (J : Fin N → Finset ι) (Φ : Fin N → (∀ i, G i) → ZMod p) (hΦ : ∀ i, IsFormOn p (J i) (Φ i))
    (A : Finset (Fin N)) (hadm : ∀ i, (J i).Nonempty ∨ ∀ y, Φ i y = 0) : TauAdmVar (padVar J Φ hΦ A) := by
  intro j
  by_cases hj : j ∈ A
  · simpa [padVar, hj] using hadm j
  · right
    intro y
    simp [padVar, hj]

lemma zeroSet_piVar {n s : ℕ} (β : Fin n → MixedLinearMap p G s) (y : ∀ i, G i) :
    y ∈ (piVar β).zeroSet ↔ ∀ i, y ∈ (β i).zeroSet := by
  constructor
  · intro h i j
    have := h (finProdFinEquiv (i, j))
    simp only [piVar, Equiv.symm_apply_apply] at this
    exact this
  · intro h j
    exact h (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

end Adm

section Defs

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  {H : Type} [AddCommGroup H]

/-- **The extension of the independent families `λ_x` to bases `(λ_x, μ_x)` of `F_p^r`** ([Mil26] L1569): `t x = r - s x`
vectors `μ_{x,j}` and the basis `bs x`. -/
structure QrSplit {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) where
  /-- The number `t_x = r - s_x` of the added vectors. -/
  t : G₀ → ℕ
  /-- The added vectors `μ_{x,j}`. -/
  mu : ∀ x, Fin (t x) → (Fin r → ZMod p)
  /-- The basis `(λ_x, μ_x)` of `F_p^r`. -/
  bs : ∀ x, Basis (Fin (s x) ⊕ Fin (t x)) (ZMod p) (Fin r → ZMod p)
  hl : ∀ x i, bs x (Sum.inl i) = lam x i
  hm : ∀ x j, bs x (Sum.inr j) = mu x j
  hst : ∀ x, s x + t x = r

lemma exists_qrSplit {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p))
    (hlam : ∀ x, LinearIndependent (ZMod p) (lam x)) : Nonempty (QrSplit lam) := by
  obtain ⟨t, mu, bs, h1, h2, h3⟩ := exists_split lam hlam
  exact ⟨⟨t, mu, bs, h1, h2, h3⟩⟩

namespace MLBogData

variable (d : MLBogData p k m r G₀ G)

/-- **`S_x = C_x ∩ L_x ∩ V_x`** ([Mil26] L1493-L1500, with `V_x = V'_x ∩ {α_x = 0}`). -/
def Svar (x : G₀) : MixedLinearMap p G (m + (m + (r + r))) :=
  (d.Cvar x).append ((d.Lvar x).append (d.Vvar x))

lemma mem_zeroSet_Cvar (x : G₀) (y : ∀ i, G i) : y ∈ (d.Cvar x).zeroSet ↔ ∀ i ∈ d.A x, d.γ i y = 0 :=
  mem_zeroSet_padVar _ _ _ _ _

lemma mem_zeroSet_Lvar (x : G₀) (y : ∀ i, G i) : y ∈ (d.Lvar x).zeroSet ↔ ∀ i ∈ d.B x, d.θ i x y = 0 :=
  mem_zeroSet_padVar _ _ _ _ _

lemma mem_zeroSet_alphaVar (x : G₀) (y : ∀ i, G i) : y ∈ (d.alphaVar x).zeroSet ↔ ∀ j, d.α x j y = 0 := Iff.rfl

lemma mem_zeroSet_Vvar (x : G₀) (y : ∀ i, G i) :
    y ∈ (d.Vvar x).zeroSet ↔ y ∈ (d.V' x).zeroSet ∧ ∀ j, d.α x j y = 0 := by
  unfold Vvar
  rw [MixedLinearMap.zeroSet_append]
  rfl

lemma mem_zeroSet_Svar (x : G₀) (y : ∀ i, G i) :
    y ∈ (d.Svar x).zeroSet ↔
      y ∈ (d.Cvar x).zeroSet ∧ y ∈ (d.Lvar x).zeroSet ∧ y ∈ (d.V' x).zeroSet ∧ ∀ j, d.α x j y = 0 := by
  unfold Svar
  rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append]
  simp only [Set.mem_inter_iff, d.mem_zeroSet_Vvar]

lemma mem_zeroSet_Dvar (a x : G₀) (y : ∀ i, G i) :
    y ∈ (d.Dvar a x).zeroSet ↔
      (y ∈ (d.Cvar (x + a)).zeroSet ∧ y ∈ (d.Cvar x).zeroSet) ∧
        ((y ∈ (d.Lvar (x + a)).zeroSet ∧ y ∈ (d.Lvar x).zeroSet) ∧
          (y ∈ (d.V' (x + a)).zeroSet ∧ y ∈ (d.V' x).zeroSet)) := by
  unfold Dvar
  simp only [MixedLinearMap.zeroSet_append, Set.mem_inter_iff]

lemma mem_zeroSet_Dpair (a x y' : G₀) (y : ∀ i, G i) :
    y ∈ (d.Dpair a x y').zeroSet ↔ y ∈ (d.Dvar a x).zeroSet ∧ y ∈ (d.Dvar a y').zeroSet := by
  unfold Dpair
  simp only [MixedLinearMap.zeroSet_append, Set.mem_inter_iff]

/-- **`D̃_{a,x,y} = D_{a,x} ∩ D_{a,y} ∩ (R_{a,x} ∩ R_{a,y})`** ([Mil26] L1604-L1606). -/
def Dtil {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (a x y : G₀) :
    MixedLinearMap p G ((DN m r + DN m r) + ((s (x + a) + s x) + (s (y + a) + s y))) :=
  (d.Dpair a x y).append ((d.Rvar lam a x).append (d.Rvar lam a y))

lemma mem_zeroSet_Dtil {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (a x y' : G₀) (y : ∀ i, G i) :
    y ∈ (d.Dtil lam a x y').zeroSet ↔
      y ∈ (d.Dpair a x y').zeroSet ∧ y ∈ (d.Rvar lam a x).zeroSet ∧ y ∈ (d.Rvar lam a y').zeroSet := by
  unfold Dtil
  simp only [MixedLinearMap.zeroSet_append, Set.mem_inter_iff]

/-- The variety-respected tuple (L1342): `∑_j (-1)^j φ_{q_j}(w) = 0` on `∩_j S_{q_j}`. -/
def Resp (φ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀) : Prop :=
  ∀ y, (∀ j, y ∈ (d.Svar (q j)).zeroSet) → ∑ j : Fin n, ((-1 : ℤ) ^ (j : ℕ)) • φ (q j) y = 0

/-- The data forms `θ_i, γ_i` have a nonempty coordinate set or vanish. -/
structure Adm : Prop where
  γ : ∀ i, (d.Jγ i).Nonempty ∨ ∀ w, d.γ i w = 0
  θ : ∀ i x, (d.Iθ i).Nonempty ∨ ∀ w, d.θ i x w = 0

variable {d}

lemma Adm.cvar (h : d.Adm) (x : G₀) : TauAdmVar (d.Cvar x) :=
  admVar_padVar _ _ _ _ h.γ

lemma Adm.lvar (h : d.Adm) (x : G₀) : TauAdmVar (d.Lvar x) :=
  admVar_padVar _ _ _ _ (fun i => h.θ i x)

lemma admVar_V' (x : G₀) : TauAdmVar (d.V' x) := fun j => d.V'_adm x j

lemma admVar_combVar (hI : d.I.Nonempty) {s : ℕ} (x : G₀) (v : Fin s → (Fin r → ZMod p)) :
    TauAdmVar (d.combVar x v) := fun _ => Or.inl hI

lemma Adm.dvar (h : d.Adm) (a x : G₀) : TauAdmVar (d.Dvar a x) :=
  TauAdmVar.append (TauAdmVar.append (h.cvar _) (h.cvar _))
    (TauAdmVar.append (TauAdmVar.append (h.lvar _) (h.lvar _)) (TauAdmVar.append (admVar_V' _) (admVar_V' _)))

lemma Adm.dpair (h : d.Adm) (a x y : G₀) : TauAdmVar (d.Dpair a x y) :=
  TauAdmVar.append (h.dvar a x) (h.dvar a y)

lemma admVar_Rvar (hI : d.I.Nonempty) {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (a x : G₀) :
    TauAdmVar (d.Rvar lam a x) :=
  TauAdmVar.append (admVar_combVar hI _ _) (admVar_combVar hI _ _)

lemma Adm.dtil (h : d.Adm) (hI : d.I.Nonempty) {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p))
    (a x y : G₀) : TauAdmVar (d.Dtil lam a x y) :=
  TauAdmVar.append (h.dpair a x y) (TauAdmVar.append (admVar_Rvar hI lam a x) (admVar_Rvar hI lam a y))

/-! ### Component counts -/

lemma card_nzIdx_Cvar (x : G₀) : (nzIdx (d.Cvar x)).card ≤ r := by
  refine (card_nzIdx_le (d.A x) fun j hj y => ?_).trans (d.A_card x)
  simp [Cvar, padVar, hj]

lemma card_nzIdx_Lvar (x : G₀) : (nzIdx (d.Lvar x)).card ≤ r := by
  refine (card_nzIdx_le (d.B x) fun j hj y => ?_).trans (d.B_card x)
  simp [Lvar, padVar, hj]

lemma card_nzIdx_Dvar (a x : G₀) : (nzIdx (d.Dvar a x)).card ≤ 6 * r := by
  have h1 := d.card_nzIdx_Cvar (x + a)
  have h2 := d.card_nzIdx_Cvar x
  have h3 := d.card_nzIdx_Lvar (x + a)
  have h4 := d.card_nzIdx_Lvar x
  have h5 := card_nzIdx_le_self (d.V' (x + a))
  have h6 := card_nzIdx_le_self (d.V' x)
  unfold Dvar
  simp only [card_nzIdx_append]
  omega

lemma card_nzIdx_Dpair (a x y : G₀) : (nzIdx (d.Dpair a x y)).card ≤ 12 * r := by
  have h1 := d.card_nzIdx_Dvar a x
  have h2 := d.card_nzIdx_Dvar a y
  unfold Dpair
  simp only [card_nzIdx_append]
  omega

lemma card_nzIdx_Rvar {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (hs : ∀ x, s x ≤ r) (a x : G₀) :
    (nzIdx (d.Rvar lam a x)).card ≤ 2 * r := by
  have h1 := card_nzIdx_le_self (d.combVar (x + a) (lam (x + a)))
  have h2 := card_nzIdx_le_self (d.combVar x (lam x))
  have h3 := hs (x + a)
  have h4 := hs x
  unfold Rvar
  simp only [card_nzIdx_append]
  omega

lemma card_nzIdx_Dtil {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (hs : ∀ x, s x ≤ r) (a x y : G₀) :
    (nzIdx (d.Dtil lam a x y)).card ≤ 16 * r := by
  have h1 := d.card_nzIdx_Dpair a x y
  have h2 := d.card_nzIdx_Rvar lam hs a x
  have h3 := d.card_nzIdx_Rvar lam hs a y
  unfold Dtil
  simp only [card_nzIdx_append]
  omega

/-! ### The domains of the differences -/

/-- On `D̃_{a,x,y} ∩ Q_{a,x}` the point lies in `S_{x+a} ∩ S_x`. -/
lemma mem_Svar_of_Dtil_Q {s t : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)}
    {mu : ∀ x, Fin (t x) → (Fin r → ZMod p)} (bs : ∀ x, Basis (Fin (s x) ⊕ Fin (t x)) (ZMod p) (Fin r → ZMod p))
    (hl : ∀ x i, bs x (Sum.inl i) = lam x i) (hm : ∀ x j, bs x (Sum.inr j) = mu x j) {a x y : G₀} {w : ∀ i, G i}
    (hw : w ∈ (d.Dtil lam a x y).zeroSet) (hQ : w ∈ (d.Qvar mu a x).zeroSet) :
    w ∈ (d.Svar (x + a)).zeroSet ∧ w ∈ (d.Svar x).zeroSet := by
  rw [mem_zeroSet_Dtil, mem_zeroSet_Dpair, mem_zeroSet_Dvar] at hw
  obtain ⟨⟨⟨⟨hC1, hC2⟩, ⟨hL1, hL2⟩, ⟨hV1, hV2⟩⟩, -⟩, hR, -⟩ := hw
  rw [mem_zeroSet_Rvar] at hR
  rw [mem_zeroSet_Qvar] at hQ
  rw [mem_zeroSet_Svar, mem_zeroSet_Svar]
  refine ⟨⟨hC1, hL1, hV1, ?_⟩, ⟨hC2, hL2, hV2, ?_⟩⟩
  · exact (d.alpha_zero_iff bs hl hm (x + a) w).2 ⟨hR.1, hQ.1⟩
  · exact (d.alpha_zero_iff bs hl hm x w).2 ⟨hR.2, hQ.2⟩

/-- On `D̃_{a,x,y} ∩ Q_{a,y}` the point lies in `S_{y+a} ∩ S_y`. -/
lemma mem_Svar_of_Dtil_Q' {s t : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)}
    {mu : ∀ x, Fin (t x) → (Fin r → ZMod p)} (bs : ∀ x, Basis (Fin (s x) ⊕ Fin (t x)) (ZMod p) (Fin r → ZMod p))
    (hl : ∀ x i, bs x (Sum.inl i) = lam x i) (hm : ∀ x j, bs x (Sum.inr j) = mu x j) {a x y : G₀} {w : ∀ i, G i}
    (hw : w ∈ (d.Dtil lam a x y).zeroSet) (hQ : w ∈ (d.Qvar mu a y).zeroSet) :
    w ∈ (d.Svar (y + a)).zeroSet ∧ w ∈ (d.Svar y).zeroSet := by
  rw [mem_zeroSet_Dtil, mem_zeroSet_Dpair, mem_zeroSet_Dvar, mem_zeroSet_Dvar] at hw
  obtain ⟨⟨-, ⟨⟨hC1, hC2⟩, ⟨hL1, hL2⟩, ⟨hV1, hV2⟩⟩⟩, -, hR⟩ := hw
  rw [mem_zeroSet_Rvar] at hR
  rw [mem_zeroSet_Qvar] at hQ
  rw [mem_zeroSet_Svar, mem_zeroSet_Svar]
  refine ⟨⟨hC1, hL1, hV1, ?_⟩, ⟨hC2, hL2, hV2, ?_⟩⟩
  · exact (d.alpha_zero_iff bs hl hm (y + a) w).2 ⟨hR.1, hQ.1⟩
  · exact (d.alpha_zero_iff bs hl hm y w).2 ⟨hR.2, hQ.2⟩

end MLBogData

end Defs

end RestrictedAPInverse.Mil26F
