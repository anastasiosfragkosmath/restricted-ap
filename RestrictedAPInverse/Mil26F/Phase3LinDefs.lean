module

public import RestrictedAPInverse.Mil26F.Phase3PsiMain

/-!
# [Mil26] Proposition `inductivemlbogstep`: the output data
The shape of the data produced by Proposition `inductivemlbogstep` (arXiv:2609.33733v2/multihom2.tex L1493-L1501), which is the
input of the next round of the iteration `Mil26.multbogstep` (L1432-L1436, L1642-L1648).

* `MLBogOut p k M R RV G₀ G`: the lists `θ_i : G₀ × G_{I_i} → F_p` (additive in `x`) and `γ_i : G_{J_i} → F_p` for `i ∈ [M]`,
  the index sets `A_x, B_x ⊆ [M]` of size at most `R`, a set `𝒟` and the `𝒟`-dependent mixed-linear maps `V'_x` with `RV`
  components, each homogeneous or zero. It has no `α` and no maximal set `I` (so it is not an `MLBogData`); in the
  proposition `𝒟 = 𝒟_in ∖ {I}`. The forms are *admissible* (`adm_θ`, `adm_γ`): they have a nonempty coordinate set or are `0`,
  so that all varieties built from them are homogeneous after the compression `nzVar`.
* `MLBogOut.Cvar`, `Lvar`, `Svar`: `C_x`, `L_x` and `S_x = C_x ∩ L_x ∩ V'_x` (L1495), as mixed-linear maps;
* `MLBogOut.Resp ψ q`: the additive tuple `q` is variety-respected in the system `(ψ_x : S_x → H)` (L1342).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

/-- **The output data of Proposition `inductivemlbogstep`** ([Mil26] L1493-L1501): see the module docstring. -/
structure MLBogOut (p k M R RV : ℕ) (G₀ : Type) (G : Fin k → Type) [AddCommGroup G₀] [∀ i, AddCommGroup (G i)] where
  /-- The coordinate sets `I_i` of the forms `θ_i`. -/
  Iθ : Fin M → Finset (Fin k)
  /-- The coordinate sets `J_i` of the forms `γ_i`. -/
  Jγ : Fin M → Finset (Fin k)
  /-- The forms `θ_i(x, ·)`. -/
  θ : Fin M → G₀ → (∀ i, G i) → ZMod p
  /-- The forms `γ_i`. -/
  γ : Fin M → (∀ i, G i) → ZMod p
  θ_form : ∀ i x, IsFormOn p (Iθ i) (θ i x)
  θ_add : ∀ i x x' w, θ i (x + x') w = θ i x w + θ i x' w
  γ_form : ∀ i, IsFormOn p (Jγ i) (γ i)
  adm_θ : ∀ i x, (Iθ i).Nonempty ∨ ∀ w, θ i x w = 0
  adm_γ : ∀ i, (Jγ i).Nonempty ∨ ∀ w, γ i w = 0
  /-- The index sets `A_x, B_x ⊆ [M]` of size at most `R`. -/
  A : G₀ → Finset (Fin M)
  B : G₀ → Finset (Fin M)
  A_card : ∀ x, (A x).card ≤ R
  B_card : ∀ x, (B x).card ≤ R
  /-- The down-set (in the proposition `𝒟 ∖ {I}`) in which the supports of the `V'_x` lie. -/
  𝒟 : Finset (Finset (Fin k))
  V' : G₀ → MixedLinearMap p G RV
  V'_dep : ∀ x j, (V' x).supp j ∈ 𝒟
  V'_adm : ∀ x j, ((V' x).supp j).Nonempty ∨ ∀ w, (V' x).comp j w = 0

namespace MLBogOut

variable {p k M R RV : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  (o : MLBogOut p k M R RV G₀ G)

/-- `C_x = {y : ∀ i ∈ A_x, γ_i(y) = 0}`. -/
def Cvar (x : G₀) : MixedLinearMap p G M := padVar o.Jγ o.γ o.γ_form (o.A x)

/-- `L_x = {y : ∀ i ∈ B_x, θ_i(x, y) = 0}`. -/
def Lvar (x : G₀) : MixedLinearMap p G M := padVar o.Iθ (fun i => o.θ i x) (fun i => o.θ_form i x) (o.B x)

/-- **`S_x = C_x ∩ L_x ∩ V'_x`** ([Mil26] L1495-L1500). -/
def Svar (x : G₀) : MixedLinearMap p G (M + (M + RV)) := (o.Cvar x).append ((o.Lvar x).append (o.V' x))

lemma mem_zeroSet_Cvar (x : G₀) (y : ∀ i, G i) : y ∈ (o.Cvar x).zeroSet ↔ ∀ i ∈ o.A x, o.γ i y = 0 :=
  mem_zeroSet_padVar _ _ _ _ _

lemma mem_zeroSet_Lvar (x : G₀) (y : ∀ i, G i) : y ∈ (o.Lvar x).zeroSet ↔ ∀ i ∈ o.B x, o.θ i x y = 0 :=
  mem_zeroSet_padVar _ _ _ _ _

lemma mem_zeroSet_Svar (x : G₀) (y : ∀ i, G i) :
    y ∈ (o.Svar x).zeroSet ↔
      (∀ i ∈ o.A x, o.γ i y = 0) ∧ (∀ i ∈ o.B x, o.θ i x y = 0) ∧ y ∈ (o.V' x).zeroSet := by
  unfold Svar
  rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append]
  simp only [Set.mem_inter_iff, o.mem_zeroSet_Cvar, o.mem_zeroSet_Lvar]

/-- The additive tuple `q` is variety-respected in the system `(ψ_x : S_x → H)` ([Mil26] L1342). -/
def Resp {H : Type} [AddCommGroup H] (ψ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀) : Prop :=
  ∀ y, (∀ j, y ∈ (o.Svar (q j)).zeroSet) → ∑ j : Fin n, ((-1 : ℤ) ^ (j : ℕ)) • ψ (q j) y = 0

/-- Every component of `S_x` has a nonempty coordinate set or is `0`. -/
lemma admSvar (x : G₀) : TauAdmVar (o.Svar x) :=
  TauAdmVar.append (admVar_padVar _ _ _ _ o.adm_γ)
    (TauAdmVar.append (admVar_padVar _ _ _ _ (fun i => o.adm_θ i x)) (fun j => o.V'_adm x j))

lemma card_nzIdx_Svar_le (x : G₀) : (nzIdx (o.Svar x)).card ≤ R + (R + RV) := by
  have h1 : (nzIdx (o.Cvar x)).card ≤ R :=
    (card_nzIdx_le (o.A x) fun j hj y => by simp [Cvar, padVar, hj]).trans (o.A_card x)
  have h2 : (nzIdx (o.Lvar x)).card ≤ R :=
    (card_nzIdx_le (o.B x) fun j hj y => by simp [Lvar, padVar, hj]).trans (o.B_card x)
  have h3 := card_nzIdx_le_self (o.V' x)
  unfold Svar
  rw [card_nzIdx_append, card_nzIdx_append]
  omega

end MLBogOut

end RestrictedAPInverse.Mil26F
