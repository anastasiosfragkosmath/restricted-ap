module

public import RestrictedKAP.PIT.GenStmts

/-!
# `HInitStmt p d` for every `d` ([H, §7], level `0`)

The state of level `0` is built from the ledger `RegOK p d L ω` applied to the proper list
`𝔏₀ ∪ 𝔡`: the fixed box is `Y(𝔏)`, the free boxes are `X0`, the kernel box of a label is
`B ⊓ X0`, and the cost is the least `k` for which the label has a display.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox)

section Aux

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- `InIdealOf` is the ideal of the generators on the full support. -/
theorem inIdealOf_iff_mem_idl {m : ℕ} (J : Fin m → Finset (Fin d))
    (φ : Fin m → (∀ i, G i) → ZMod p) (F : (∀ i, G i) → ZMod p) :
    InIdealOf p J φ F ↔ F ∈ idl p (gens J φ) Finset.univ := by
  constructor
  · intro h
    refine mem_idl_of_inIdealOn (s := Finset.univ) (fun j _ => ⟨Finset.subset_univ _, ⟨j, rfl⟩⟩) ?_
    exact (inIdealOn_univ_iff p J φ F).2 h
  · intro h
    exact (inIdealOn_univ_iff p J φ F).1 (inIdealOn_of_mem h)

theorem inIdealOf_of_genLE {m m' : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {J' : Fin m' → Finset (Fin d)}
    {φ' : Fin m' → (∀ i, G i) → ZMod p} (hle : GenLE p (gens J φ) (gens J' φ'))
    {F : (∀ i, G i) → ZMod p} (h : InIdealOf p J φ F) : InIdealOf p J' φ' F :=
  (inIdealOf_iff_mem_idl _ _ _).2 (idl_le_of_genLE hle _ ((inIdealOf_iff_mem_idl _ _ _).1 h))

theorem properFactors_append {m n : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {J' : Fin n → Finset (Fin d)}
    {φ' : Fin n → (∀ i, G i) → ZMod p} (h : ProperFactors p J φ) (h' : ProperFactors p J' φ') :
    ProperFactors p (Fin.append J J') (Fin.append φ φ') := by
  intro j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simpa [Fin.append_left] using h a
  · simpa [Fin.append_right] using h' b

/-- `codim(X ∩ B ≤ X) ≤ codim(B ≤ G)`. -/
theorem finrank_sub_inf_le {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (X B : Submodule (ZMod p) V) :
    finrank (ZMod p) X - finrank (ZMod p) ↥(B ⊓ X) ≤ finrank (ZMod p) (V ⧸ B) := by
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X B
  have h2 := Submodule.finrank_quotient_add_finrank B
  have h3 : finrank (ZMod p) ↥(X ⊔ B) ≤ finrank (ZMod p) V := Submodule.finrank_le _
  rw [inf_comm] at h1
  omega

theorem bcodimIn_self (B : Box p G) : bcodimIn B B = 0 := by
  unfold bcodimIn
  exact Finset.sum_eq_zero fun i _ => by rw [inf_idem]; exact Nat.sub_self _

end Aux

/-- **Level `0` of [H, §7]** at every arity. -/
theorem hInitStmt (p d : ℕ) [Fact p.Prime] : HInitStmt p d := by
  classical
  intro L ω hω hreg G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hP₀ n Jn φn hPn R
  obtain ⟨m', J', φ', hs, hle0, hw⟩ :=
    hreg G (m₀ + n) (Fin.append J₀ Jn) (Fin.append φ₀ φn) (properFactors_append hP₀ hPn)
  have hle : GenLE p (gens J₀ φ₀) (gens J' φ') := genLE_trans (genLE_append_left J₀ φ₀ Jn φn) hle0
  have hwn : wlen ω Jn ≤ n * ω ^ (d - 2) :=
    wlen_le_of_card hω Jn (fun k => by
      have h1 := (hPn k).2.1
      have h2 : (Jn k).card < d := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (show Jn k ≠ Finset.univ from by
          intro e; rw [e] at h1; simp at h1))
        simpa using this
      exact h2)
  have hwl : wlen ω J' ≤ wlen ω J₀ + n * ω ^ (d - 2) := by
    rw [wlen_append] at hw
    linarith
  let P : Λ → ℕ → Prop := fun h k => ∃ B : Box p G, (bcodim B : ℝ) ≤ R ∧
    UHRow (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) B k
  let mm : Λ → ℕ := fun h => if hh : ∃ k, P h k then Nat.find hh else 0
  have key : ∀ h, (∃ k, P h k) → ∃ (B : Box p G) (F E : (∀ i, G i) → ZMod p),
      (bcodim B : ℝ) ≤ R ∧ InIdealOf p J' φ' F ∧ PartitionRankLE p E (mm h) ∧
        ∀ x, InBox B x → T h x = F x + E x := by
    intro h hh
    have hm : mm h = Nat.find hh := dif_pos hh
    obtain ⟨B, hB, F, E, hF, hE, hrow⟩ := Nat.find_spec hh
    exact ⟨B, F, E, hB, inIdealOf_of_genLE hle0 hF, by rw [hm]; exact hE, hrow⟩
  choose! Bf Ff Ef hBf hFf hEf hrowf using key
  let S : HState T J₀ φ₀ L :=
    { m := m', J := J', φ := φ', hs := hs, hle := hle, lev := 0, cap := R
      X0 := yBox J' φ', hX0 := le_rfl, has := fun h => ∃ k, P h k
      N := fun _ => yBox J' φ'
      K := fun h i => Bf h i ⊓ yBox J' φ' i
      F := fun h _ => Ff h, E := fun h _ => Ef h, mm := mm
      hN := fun _ _ => le_rfl
      hK := fun h hh => ⟨fun i => inf_le_right, fun i => by
        have := finrank_sub_inf_le (p := p) (yBox J' φ' i) (Bf h i)
        have h2 : finrank (ZMod p) (G i ⧸ Bf h i) ≤ bcodim (Bf h) :=
          Finset.single_le_sum (f := fun i => finrank (ZMod p) (G i ⧸ Bf h i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h3 := hBf h hh
        have : ((finrank (ZMod p) (yBox J' φ' i) - finrank (ZMod p) ↥(Bf h i ⊓ yBox J' φ' i) : ℕ) : ℝ)
            ≤ (bcodim (Bf h) : ℝ) := by exact_mod_cast this.trans h2
        linarith⟩
      hF := fun h hh _ _ => hFf h hh
      hE := fun h hh _ _ => hEf h hh
      row := fun h hh S0 hS0 x hx hK => hrowf h hh x (fun i => (hK i (hS0 i (Nat.zero_le _))).1) }
  refine ⟨S, rfl, rfl, ?_, hwl, ?_⟩
  · show bcodimIn (yBox J' φ') (yBox J' φ') = 0
    exact bcodimIn_self _
  · intro h B k hB hrow
    have hh : ∃ k, P h k := ⟨k, B, hB, hrow⟩
    refine ⟨hh, ?_⟩
    show bcodimIn (yBox J' φ') (yBox J' φ') + mm h ≤ k
    have hm : mm h = Nat.find hh := dif_pos hh
    have : bcodimIn (yBox J' φ') (yBox J' φ') = 0 := by exact bcodimIn_self _
    rw [this, hm, zero_add]
    exact Nat.find_min' hh ⟨B, hB, hrow⟩

end RestrictedKAP.PIT.Gen
