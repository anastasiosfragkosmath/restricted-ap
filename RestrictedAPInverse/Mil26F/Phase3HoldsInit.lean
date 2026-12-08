module

public import RestrictedAPInverse.Mil26F.MultBogIndexAssemble

/-!
# [Mil26] Phase 3: the initial stage of `multbogstep` from the Phase 2 output
The Phase 2 output (a system `V : U → MMMap … r₂` of homogeneous varieties, `toFun = φ₁`) is the input of the first round of
`multbogstep` ([Mil26] L1432-L1436): `initOut` is the structure `MLBogOut` with no forms (`M = 0`), the sets `A_x = B_x = ∅`
(so `C_x = L_x = G_{[k]}`, `R = 0`), `V'_x = (V x).dom` with `RV = r₂` components, `𝒟 = 𝒫[k]` (the whole powerset: every
`V x` is `𝒫[k]`-dependent); `S_x = {V_x = 0}` and the variety-respected tuples of `V` are the respected tuples of `initOut`
(`resp_initOut_iff`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse RestrictedAPInverse.Mil26E

section Init

variable {p k r : ℕ} {G₀ : Type} [AddCommGroup G₀] {G : Fin k → Type} [∀ i, AddCommGroup (G i)]

/-- **The initial stage**: no forms, empty index sets, `V'_x = V x`, `𝒟 = 𝒫[k]`. -/
def initOut (V' : G₀ → MixedLinearMap p G r) (hV : ∀ x, (V' x).IsHomogeneous) : MLBogOut p k 0 0 r G₀ G where
  Iθ := fun i => i.elim0
  Jγ := fun i => i.elim0
  θ := fun i => i.elim0
  γ := fun i => i.elim0
  θ_form := fun i => i.elim0
  θ_add := fun i => i.elim0
  γ_form := fun i => i.elim0
  adm_θ := fun i => i.elim0
  adm_γ := fun i => i.elim0
  A := fun _ => ∅
  B := fun _ => ∅
  A_card := fun _ => by simp
  B_card := fun _ => by simp
  𝒟 := Finset.univ
  V' := V'
  V'_dep := fun _ _ => Finset.mem_univ _
  V'_adm := fun x j => Or.inl (hV x j)

variable [Fact p.Prime] (V' : G₀ → MixedLinearMap p G r) (hV : ∀ x, (V' x).IsHomogeneous)

lemma mem_zeroSet_svar_initOut (x : G₀) (y : ∀ i, G i) :
    y ∈ ((initOut (k := k) V' hV).Svar x).zeroSet ↔ y ∈ (V' x).zeroSet := by
  rw [MLBogOut.mem_zeroSet_Svar]
  simp [initOut]

lemma zeroSet_svar_initOut (x : G₀) : ((initOut (k := k) V' hV).Svar x).zeroSet = (V' x).zeroSet :=
  Set.ext fun y => mem_zeroSet_svar_initOut V' hV x y

lemma resp_initOut_iff {H : Type} [AddCommGroup H] (ψ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀) :
    (initOut (k := k) V' hV).Resp ψ q ↔
      ∀ y, (∀ j, y ∈ (V' (q j)).zeroSet) → ∑ j : Fin n, ((-1 : ℤ) ^ (j : ℕ)) • ψ (q j) y = 0 := by
  unfold MLBogOut.Resp
  simp only [mem_zeroSet_svar_initOut]

lemma isDownSet_initOut : Rank.IsDownSet (initOut (k := k) V' hV).𝒟 :=
  fun _ _ J _ => Finset.mem_univ J

end Init

end RestrictedAPInverse.Mil26F
