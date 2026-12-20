module

public import RestrictedKAP.PIT.GenHInit

/-!
# `UInitStmt p d` for every `d` ([U, Theorem 7.1], level `0`)

A label of relative rank `≤ r`: `T_h = F + ∑_s β_s γ_s` with `F` in the ideal of `𝔏₀`.  The products
with a unary factor vanish on a box cut by those factors (at most one slot per product); the others
have a support which is a block, and become the terms `α^{{A}}` of the single-block types.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox unMap)
open RestrictedKAP.PIT.RanSteps.Three (slotLin slotLin_eq cdim cdim_ker cdim_inf_self')

section UInit

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem isFormOn_of_mem_span {A : Finset (Fin d)} {s : Set ((∀ i, G i) → ZMod p)}
    (hs : ∀ f ∈ s, IsFormOn p A f) {f : (∀ i, G i) → ZMod p}
    (hf : f ∈ Submodule.span (ZMod p) s) : IsFormOn p A f := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hs f hf
  | zero => exact isFormOn_zero A
  | add f g _ _ ihf ihg => exact isFormOn_add ihf ihg
  | smul c f _ ih =>
    have : (c • f) = fun x => c * f x := by funext x; simp
    rw [this]
    exact isFormOn_smul c ih

open Classical in
/-- The row of a label of relative rank `≤ r`. -/
theorem uinit_row {m₀ : ℕ} (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (Th : (∀ i, G i) → ZMod p) (r : ℕ) (hrel : RelRankLE p J₀ φ₀ Th r) :
    ∃ (B : Box p G) (U : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p))
      (F : (∀ i, G i) → ZMod p) (α : Finset (Finset (Fin d)) → (∀ i, G i) → ZMod p),
      B ≤ yBox J₀ φ₀ ∧ (bcodimIn B (yBox J₀ φ₀) : ℝ) ≤ r ∧
      (∀ A, IsBlock d A → (∀ u ∈ U A, IsFormOn p A u) ∧ (finrank (ZMod p) (U A) : ℝ) ≤ r) ∧
      InIdealOf p J₀ φ₀ F ∧ (∀ P ∈ allTypes d, α P ∈ movSpan p P U) ∧
      ∀ x, InBox B x → Th x = F x + 0 + ∑ P ∈ allTypes d, α P x := by
  have : ∀ i, FiniteDimensional (ZMod p) (G i) := fun i => Module.Finite.of_finite
  obtain ⟨E0, ⟨r', hr', S, β, γ, hSβγ, hE0⟩, ψ, hψ, hid⟩ := hrel
  let un : Fin r' → Prop := fun s => (S s).card = 1 ∨ (Finset.univ \ S s).card = 1
  have hcard : ∀ s, (Finset.univ \ S s).card + (S s).card = d := fun s => by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S s))
    simpa using this
  have hblock : ∀ s, ¬ un s → IsBlock d (S s) := by
    intro s hs
    have h1 := (hSβγ s).1
    have h2 : (Finset.univ \ S s).Nonempty := by
      obtain ⟨a, ha, hna⟩ := Finset.exists_of_ssubset (hSβγ s).2.1
      exact ⟨a, by simpa using hna⟩
    have h3 := Finset.card_pos.2 h1
    have h4 := Finset.card_pos.2 h2
    have := hcard s
    simp only [un, not_or] at hs
    unfold IsBlock
    omega
  have hun : ∀ s : Fin r', ∃ (i : Fin d) (f : (∀ i, G i) → ZMod p), un s →
      IsFormOn p {i} f ∧ ∀ x, f x = 0 → β s x * γ s x = 0 := by
    intro s
    obtain ⟨i0, hi0⟩ := (hSβγ s).1
    by_cases hs : un s
    · rcases hs with hs | hs
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hs
        refine ⟨i, β s, fun _ => ?_⟩
        have := (hSβγ s).2.2.1
        rw [hi] at this
        exact ⟨this, fun x hx => by rw [hx, zero_mul]⟩
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hs
        refine ⟨i, γ s, fun _ => ?_⟩
        refine ⟨?_, fun x hx => by rw [hx, mul_zero]⟩
        have := (hSβγ s).2.2.2
        rwa [hi] at this
    · exact ⟨i0, 0, fun h => absurd h hs⟩
  choose iu fu hfu using hun
  -- the cutting maps
  let Mi : ∀ i : Fin d, G i →ₗ[ZMod p] ({s : Fin r' // un s ∧ iu s = i} → ZMod p) :=
    fun i => LinearMap.pi fun s => slotLin (fu s.1) i
  let B : Box p G := fun i => yBox J₀ φ₀ i ⊓ LinearMap.ker (Mi i)
  have hBle : B ≤ yBox J₀ φ₀ := fun i => inf_le_left
  have hBvan : ∀ x, InBox B x → ∀ s, un s → β s x * γ s x = 0 := by
    intro x hx s hs
    refine (hfu s hs).2 x ?_
    have h1 : x (iu s) ∈ LinearMap.ker (Mi (iu s)) := (hx (iu s)).2
    have h2 := congrFun (LinearMap.mem_ker.1 h1) ⟨s, hs, rfl⟩
    simp only [Mi, LinearMap.pi_apply, Pi.zero_apply] at h2
    rw [slotLin_eq (hfu s hs).1] at h2
    exact h2
  have hcodim : (bcodimIn B (yBox J₀ φ₀) : ℝ) ≤ r := by
    have h1 : ∀ i, finrank (ZMod p) ↥(yBox J₀ φ₀ i) - finrank (ZMod p) ↥(B i ⊓ yBox J₀ φ₀ i) ≤
        Fintype.card {s : Fin r' // un s ∧ iu s = i} := by
      intro i
      have e : cdim (yBox J₀ φ₀ i) (B i) = cdim (yBox J₀ φ₀ i) (LinearMap.ker (Mi i)) :=
        cdim_inf_self' _ _
      have e2 := cdim_ker (yBox J₀ φ₀ i) (Mi i)
      have e3 : finrank (ZMod p) ↥((yBox J₀ φ₀ i).map (Mi i)) ≤
          finrank (ZMod p) ({s : Fin r' // un s ∧ iu s = i} → ZMod p) :=
        Submodule.finrank_le _
      rw [Module.finrank_fintype_fun_eq_card] at e3
      have : cdim (yBox J₀ φ₀ i) (B i) =
          finrank (ZMod p) ↥(yBox J₀ φ₀ i) - finrank (ZMod p) ↥(B i ⊓ yBox J₀ φ₀ i) := rfl
      omega
    have h2 : ∑ i : Fin d, Fintype.card {s : Fin r' // un s ∧ iu s = i} ≤ r' := by
      have h3 := Finset.card_eq_sum_card_fiberwise (f := iu) (s := Finset.univ.filter un)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have h4 : ∀ i, Fintype.card {s : Fin r' // un s ∧ iu s = i} =
          ((Finset.univ.filter un).filter (fun s => iu s = i)).card := by
        intro i
        rw [Fintype.card_subtype, Finset.filter_filter]
      simp only [h4]
      rw [← h3]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h5 : bcodimIn B (yBox J₀ φ₀) ≤ r := by
      calc bcodimIn B (yBox J₀ φ₀) ≤ ∑ i : Fin d, Fintype.card {s : Fin r' // un s ∧ iu s = i} :=
            Finset.sum_le_sum fun i _ => h1 i
        _ ≤ r' := h2
        _ ≤ r := hr'
    exact_mod_cast h5
  -- the moving supports
  let U : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p) := fun A =>
    Submodule.span (ZMod p) (Set.range fun s : {s : Fin r' // S s = A ∧ ¬ un s} => β s.1)
  have hU : ∀ A, IsBlock d A → (∀ u ∈ U A, IsFormOn p A u) ∧ (finrank (ZMod p) (U A) : ℝ) ≤ r := by
    intro A hA
    refine ⟨fun u hu => isFormOn_of_mem_span ?_ hu, ?_⟩
    · rintro _ ⟨s, rfl⟩
      have := (hSβγ s.1).2.2.1
      rwa [s.2.1] at this
    · have h1 := finrank_range_le_card (R := ZMod p)
        (fun s : {s : Fin r' // S s = A ∧ ¬ un s} => β s.1)
      have h2 : Fintype.card {s : Fin r' // S s = A ∧ ¬ un s} ≤ r' := by
        simpa using Fintype.card_subtype_le (fun s : Fin r' => S s = A ∧ ¬ un s)
      have : finrank (ZMod p) (U A) ≤ r := h1.trans (h2.trans hr')
      exact_mod_cast this
  let α : Finset (Finset (Fin d)) → (∀ i, G i) → ZMod p := fun P =>
    ∑ s ∈ (Finset.univ.filter fun s => ¬ un s).filter (fun s => ({S s} : Finset (Finset (Fin d))) = P),
      fun x => β s x * γ s x
  have hmaps : ∀ s ∈ Finset.univ.filter (fun s => ¬ un s),
      ({S s} : Finset (Finset (Fin d))) ∈ allTypes d := by
    intro s hs
    have hs' : ¬ un s := (Finset.mem_filter.1 hs).2
    rw [mem_allTypes]
    refine ⟨Finset.singleton_nonempty _, fun A hA => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hA
      rw [hA]; exact hblock s hs'
    · simp
  refine ⟨B, U, fun x => Th x - E0 x, α, hBle, hcodim, hU,
    (inIdealOn_univ_iff p J₀ φ₀ _).1 ⟨ψ, hψ, hid⟩, ?_, ?_⟩
  · intro P hP
    refine Submodule.sum_mem _ fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    have hs3 : ¬ un s := (Finset.mem_filter.1 hs1).2
    subst hs2
    refine Submodule.subset_span ⟨fun _ => β s, γ s, ?_, ?_, ?_⟩
    · intro A hA
      rw [Finset.mem_singleton] at hA
      subst hA
      exact Submodule.subset_span ⟨⟨s, rfl, hs3⟩, rfl⟩
    · have := (hSβγ s).2.2.2
      simpa [rest] using this
    · funext x; simp
  · intro x hx
    have e1 : ∑ P ∈ allTypes d, α P x = ∑ s ∈ Finset.univ.filter (fun s => ¬ un s), β s x * γ s x := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun s => ¬ un s))
        (t := allTypes d) (g := fun s => ({S s} : Finset (Finset (Fin d)))) hmaps
        (fun s => β s x * γ s x)
      rw [← this]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [α, Finset.sum_apply]
    have e2 : E0 x = ∑ s ∈ Finset.univ.filter (fun s => ¬ un s), β s x * γ s x := by
      rw [hE0 x, ← Finset.sum_filter_add_sum_filter_not Finset.univ un]
      rw [Finset.sum_eq_zero (fun s hs => hBvan x hx s (Finset.mem_filter.1 hs).2), zero_add]
    rw [e1, ← e2]; ring

end UInit

open Classical in
/-- **Level `0` of [U, Theorem 7.1]** at every arity. -/
theorem uInitStmt (p d : ℕ) [Fact p.Prime] : UInitStmt p d := by
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ L hs r
  have key : ∀ h, RelRankLE p J₀ φ₀ (T h) r → ∃ (B : Box p G)
      (U : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p))
      (F : (∀ i, G i) → ZMod p) (α : Finset (Finset (Fin d)) → (∀ i, G i) → ZMod p),
      B ≤ yBox J₀ φ₀ ∧ (bcodimIn B (yBox J₀ φ₀) : ℝ) ≤ r ∧
      (∀ A, IsBlock d A → (∀ u ∈ U A, IsFormOn p A u) ∧ (finrank (ZMod p) (U A) : ℝ) ≤ r) ∧
      InIdealOf p J₀ φ₀ F ∧ (∀ P ∈ allTypes d, α P ∈ movSpan p P U) ∧
      ∀ x, InBox B x → T h x = F x + 0 + ∑ P ∈ allTypes d, α P x :=
    fun h hh => uinit_row J₀ φ₀ (T h) r hh
  choose! Bf Uf Ff αf hBle hcod hUf hF hα hrow using key
  let S : UState T J₀ φ₀ L :=
    { m := m₀, J := J₀, φ := φ₀, hs := hs, hle := genLE_refl _
      live := allTypes d, cap := r, has := fun h => RelRankLE p J₀ φ₀ (T h) r
      B := Bf, U := Uf, F := Ff, E := fun _ _ => 0, α := αf, cost := fun _ => 0
      hB := fun h hh => ⟨hBle h hh, hcod h hh⟩
      hU := fun h hh A hA => hUf h hh A hA
      hF := fun h hh => hF h hh
      hE := fun h hh => (partitionRankLE_zero_iff _).2 (fun _ => rfl)
      hα := fun h hh P hP => hα h hh P hP
      row := fun h hh x hx => hrow h hh x hx }
  exact ⟨S, rfl, rfl, fun ω => rfl, fun h hh => ⟨hh, rfl⟩⟩

end RestrictedKAP.PIT.Gen
