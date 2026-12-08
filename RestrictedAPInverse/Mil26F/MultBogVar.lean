module

public import RestrictedAPInverse.Mil26F.MultBogAlt
public import RestrictedAPInverse.Mil26F.Phase3LinZ

/-!
# [Mil26] `multbogstep`: the multilinear varieties and the instantiation by `mlbogstep_core`

* `MLVar p G r S`: `S ⊆ G_{[k]}` is the zero set of an admissible (`TauAdmVar`) mixed-linear map with at most `r` non-zero
  components, i.e. a multilinear variety of codimension `≤ r` (after the compression `nzVar`).  It is monotone in `r`, contains
  `univ` with `r = 0`, is closed under intersection with `r + r'` (`MLVar.inter`), and satisfies `lowcodsize`:
  `|S| ≥ p^{-k r} |G_{[k]}|` (`MLVar.card_ge`).
* `GoodP`: the per-step relation of one round, in the form of `MultBog.TreeSetting.Good`.
* `core_round_good`: the per-step clause of `mlbogstep_core` (fewer than `|G_0|/2` points `x` fail `RespTriple (a, x, x₁)`,
  and `ψ_a = φ_{x+a} - φ_x` on `T_{a,x}`, a variety of codimension `≤ ρ`) gives the round hypothesis
  `2 · #{x | ¬ GoodP ...} < |G_0|` for every `a ∈ A`, with the domain `Dm a = {S'_a = 0}` of the output.
* `mlTreeSetting`: the `TreeSetting` with `Var := MLVar`; `multbog_tree_ml`: the tree composition in the shape of `PetEqn3`
  (tuples `z : Fin (2^T) → Γ` with `altSum z = a` and at least `p^{-k (2^T-1) R} |G_{[k]}|` points `w ∈ Dm T a` with
  `φ T a w = ∑ (-1)^i φ 0 (z i) w`, by `lowcodsize`).

Interface for the rounds: round `t` is an application of `mlbogstep_core` (or the proposition `inductivemlbogstep_prop`) to the
data `d_t` (`MLBogData`) with input system `φ t` on `X = A t`, giving `A (t+1)`, `φ (t+1) = ψ`, `Dm (t+1) a = {S'_a = 0}` (the zero
set of `(o.Svar a)`) and `x₁`.  The tree needs, for each `a ∈ A (t+1)` and each `x` with `RespTriple (a, x, x₁)`, the *variety*
`T_{a,x} = {S'_a = 0} ∩ Q ∩ S_{x+a} ∩ S_x` (`LinIn.T`), of bounded codimension, on which `ψ a = φ (x+a) - φ x`, and not only
the density bound `|Z(ψ_a - (φ_{x+a} - φ_x))| ≥ p^{-..}|G_{[k]}|` (the densities of the zero sets of the differences do not
multiply under composition; the varieties intersect).  `core_round_good` produces this from `LinIn.T`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.MultBog

open Finset RestrictedAPInverse.Mil26E Module

section Var

variable {p k : ℕ} [Fact p.Prime] {G : Fin k → Type} [∀ i, AddCommGroup (G i)]

/-- `S` is a multilinear variety of codimension `≤ r`: the zero set of an admissible mixed-linear map with at most `r`
non-zero components. -/
def MLVar (p : ℕ) (G : Fin k → Type) [∀ i, AddCommGroup (G i)] (r : ℕ) (S : Set (∀ i, G i)) : Prop :=
  ∃ (N : ℕ) (B : MixedLinearMap p G N), TauAdmVar B ∧ (nzIdx B).card ≤ r ∧ B.zeroSet = S

lemma MLVar.zero : MLVar p G 0 Set.univ := by
  refine ⟨0, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, fun j => j.elim0, by simp [nzIdx], ?_⟩
  ext y
  simp [MixedLinearMap.zeroSet]

lemma MLVar.mono {r r' : ℕ} {S : Set (∀ i, G i)} (h : r ≤ r') (hS : MLVar p G r S) : MLVar p G r' S := by
  obtain ⟨N, B, hB, hc, rfl⟩ := hS
  exact ⟨N, B, hB, hc.trans h, rfl⟩

lemma MLVar.inter {r r' : ℕ} {S S' : Set (∀ i, G i)} (hS : MLVar p G r S) (hS' : MLVar p G r' S') :
    MLVar p G (r + r') (S ∩ S') := by
  obtain ⟨N, B, hB, hc, rfl⟩ := hS
  obtain ⟨N', B', hB', hc', rfl⟩ := hS'
  refine ⟨N + N', B.append B', hB.append hB', ?_, by simp⟩
  rw [card_nzIdx_append]
  omega

open Classical in
/-- **`lowcodsize` for `MLVar`**: `|S| ≥ p^{-k r} |G_{[k]}|`. -/
lemma MLVar.card_ge [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ} {S : Set (∀ i, G i)}
    (hS : MLVar p G r S) :
    ((p : ℝ) ^ (k * r))⁻¹ * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun w => w ∈ S).card : ℝ) := by
  obtain ⟨N, B, hB, hc, rfl⟩ := hS
  have hlow := lowcodsize (nzVar B) (isHomogeneous_nzVar hB)
  rw [zeroSet_nzVar] at hlow
  simp only [Fintype.card_fin] at hlow
  have hmono : ((p : ℝ) ^ (k * r))⁻¹ ≤ ((p : ℝ) ^ (k * (nzIdx B).card))⁻¹ :=
    inv_pow_anti (Nat.mul_le_mul_left _ hc) le_rfl
  exact (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg _)).trans hlow

end Var

section Good

variable {Γ W H : Type} [AddCommGroup Γ] [AddCommGroup H]

/-- The per-step relation of one round: `x + a, x ∈ X` and `ψ a = φ (x+a) - φ x` on a variety `S ⊆ Dm a` of
codimension `≤ ρ`.  (`TreeSetting.Good t` is `GoodP D.Var (D.ρ t) (D.A t) (D.φ t) (D.φ (t+1)) (D.Dm (t+1))`.) -/
def GoodP (Var : ℕ → Set W → Prop) (ρ : ℕ) (X : Finset Γ) (φ ψ : Γ → W → H) (Dm : Γ → Set W) (a x : Γ) : Prop :=
  x + a ∈ X ∧ x ∈ X ∧ ∃ S, Var ρ S ∧ S ⊆ Dm a ∧ ∀ w ∈ S, ψ a w = φ (x + a) w - φ x w

lemma TreeSetting.good_eq {T : ℕ} [Fintype Γ] (D : TreeSetting T Γ W H) (t : ℕ) :
    D.Good t = GoodP D.Var (D.ρ t) (D.A t) (D.φ t) (D.φ (t + 1)) (D.Dm (t + 1)) := rfl

open Classical in
/-- Building the round hypothesis from a respectedness predicate. -/
lemma card_not_goodP_lt [Fintype Γ] {Var : ℕ → Set W → Prop} {ρ : ℕ} {X : Finset Γ} {φ ψ : Γ → W → H}
    {Dm : Γ → Set W} {a : Γ} (Resp : Γ → Prop)
    (hbad : 2 * (Finset.univ.filter fun x => ¬ Resp x).card < Fintype.card Γ)
    (hgood : ∀ x, Resp x → GoodP Var ρ X φ ψ Dm a x) :
    2 * (Finset.univ.filter fun x => ¬ GoodP Var ρ X φ ψ Dm a x).card < Fintype.card Γ := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card fun x hx => ?_)) hbad
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact fun h => hx (hgood x h)

end Good

section Core

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

open Classical in
/-- **The output of `mlbogstep_core` gives the round hypothesis of `multbog_tree`.**  Hypotheses: the per-step clause of
`mlbogstep_core` (item 3 of its docstring) for the set `A` and the point `x₁`; conclusion: for every `a ∈ A` fewer than `|G_0|/2`
points `x` fail `GoodP (MLVar p G) ρ X φ ψ Dm a x`, with `ρ = 2 (32 D₀ r) + |LinPt D₀ × Bool| (r + RW) + 10 r` (the bound on
the components of `T_{a,x}`, `LinIn.card_nzIdx_T_le`) and `Dm a = {S'_a = 0}` the zero set of the output `S'_a`. -/
theorem core_round_good (d : MLBogData p k m r G₀ G) (hI : d.I.Nonempty) (hadm : d.Adm) {s : G₀ → ℕ}
    {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)} {D₀ m' RW : ℕ} (L : LinIn d lam D₀ m' RW) (sp : QrSplit lam)
    (φ ψ : G₀ → (∀ i, G i) → H) (X A : Finset G₀) (x₁ : G₀)
    (h : ∀ a ∈ A, 2 * ((Finset.univ : Finset G₀).filter fun x => ¬ d.RespTriple φ X (a, x, x₁)).card <
        Fintype.card G₀ ∧
      ∀ x, d.RespTriple φ X (a, x, x₁) → ∀ w ∈ (L.T hadm hI sp.mu a x x₁).zeroSet, ψ a w = φ (x + a) w - φ x w) :
    ∀ a ∈ A, 2 * (Finset.univ.filter fun x => ¬ GoodP (MLVar p G)
        (2 * (32 * D₀ * r) + Fintype.card (LinPt D₀ × Bool) * (r + RW) + 10 * r) X φ ψ
        (fun a => ((L.out hadm hI).Svar a).zeroSet) a x).card < Fintype.card G₀ := by
  intro a ha
  refine card_not_goodP_lt (fun x => d.RespTriple φ X (a, x, x₁)) (h a ha).1 (fun x hx => ?_)
  refine ⟨hx.1, hx.2.1, (L.T hadm hI sp.mu a x x₁).zeroSet, ?_, ?_, (h a ha).2 x hx⟩
  · have hadmT : TauAdmVar (L.T hadm hI sp.mu a x x₁) :=
      TauAdmVar.append ((L.out hadm hI).admSvar a)
        (TauAdmVar.append (TauAdmVar.append (MLBogData.admVar_combVar (d := d) hI _ _)
            (MLBogData.admVar_combVar (d := d) hI _ _))
          (TauAdmVar.append (admVar_Svar_d hadm hI _) (admVar_Svar_d hadm hI _)))
    exact ⟨_, L.T hadm hI sp.mu a x x₁, hadmT, L.card_nzIdx_T_le hadm hI sp a x x₁, rfl⟩
  · intro w hw
    exact ((L.mem_zeroSet_T hadm hI sp.mu a x x₁ w).1 hw).1

end Core

section Final

variable {p k : ℕ} [Fact p.Prime] {G : Fin k → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  [∀ i, Fintype (G i)] {Γ H : Type} [AddCommGroup Γ] [Fintype Γ] [AddCommGroup H]

/-- The `TreeSetting` with the multilinear varieties `MLVar p G` as `Var`. -/
def mlTreeSetting (T : ℕ) (φ : ℕ → Γ → (∀ i, G i) → H) (A : ℕ → Finset Γ) (Dm : ℕ → Γ → Set (∀ i, G i))
    (hDm : ∀ a, Dm 0 a = Set.univ) (ρ : ℕ → ℕ) : TreeSetting T Γ (∀ i, G i) H where
  Var := MLVar p G
  Var_zero := MLVar.zero
  Var_mono := MLVar.mono
  Var_inter := MLVar.inter
  φ := φ
  A := A
  Dm := Dm
  Dm_zero := hDm
  ρ := ρ

open Classical in
/-- **The tree composition of `multbogstep`, in the shape of `PetEqn3`** (`T = m + 1` rounds, multilinear
varieties): if for every round `t ≤ m` and `a ∈ A (t+1)` fewer than `|Γ|/2` points `x` fail `GoodP`, with `ρ t ≤ R`, then for
`a ∈ A (m+1)` there are at least `4^{-(2^T-1)} |Γ|^{2^T-1}` tuples `z : Fin (2^T) → Γ` with entries in `A 0`, `altSum z = a`,
for which at least `p^{-k (2^T-1) R} |G_{[k]}|` points `w ∈ Dm T a` satisfy `φ T a w - ∑_i (-1)^i φ 0 (z i) w = 0`. -/
theorem multbog_tree_ml {m : ℕ} (φ : ℕ → Γ → (∀ i, G i) → H) (A : ℕ → Finset Γ) (Dm : ℕ → Γ → Set (∀ i, G i))
    (hDm : ∀ a, Dm 0 a = Set.univ) (ρ : ℕ → ℕ) {R : ℕ} (hρ : ∀ t < m + 1, ρ t ≤ R)
    (hr : ∀ t < m + 1, ∀ a ∈ A (t + 1),
      2 * (Finset.univ.filter fun x => ¬ GoodP (MLVar p G) (ρ t) (A t) (φ t) (φ (t + 1)) (Dm (t + 1)) a x).card <
        Fintype.card Γ)
    (a : Γ) (ha : a ∈ A (m + 1)) :
    ((1 : ℝ) / 4) ^ (2 ^ (m + 1) - 1) * (Fintype.card Γ : ℝ) ^ (2 ^ (m + 1) - 1) ≤
      ((Finset.univ.filter fun z : Fin (2 ^ (m + 1)) → Γ => (∀ i, z i ∈ A 0) ∧ altSum z = a ∧
        ((p : ℝ) ^ (k * ((2 ^ (m + 1) - 1) * R)))⁻¹ * Fintype.card (∀ i, G i) ≤
          ((Finset.univ.filter fun w : ∀ i, G i => w ∈ Dm (m + 1) a ∧
            φ (m + 1) a w - ∑ i : Fin (2 ^ (m + 1)), ((-1 : ℤ) ^ (i : ℕ)) • φ 0 (z i) w = 0).card : ℝ)).card : ℝ) := by
  have h := multbog_tree_alt (mlTreeSetting (p := p) (m + 1) φ A Dm hDm ρ) (R := R) hρ hr a ha
  refine h.trans (Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  obtain ⟨h1, h2, S, hS, hSD, hSe⟩ := hz
  refine ⟨h1, h2, ?_⟩
  refine (MLVar.card_ge hS).trans (Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  refine ⟨hSD hw, ?_⟩
  have := hSe w hw
  simp only [mlTreeSetting] at this
  rw [this, sub_self]

end Final

end RestrictedAPInverse.Mil26F.MultBog
