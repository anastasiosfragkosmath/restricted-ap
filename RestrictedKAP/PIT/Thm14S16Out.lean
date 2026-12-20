module

public import RestrictedKAP.PIT.Thm14S16Tab

/-!
# Arity four, stage (S6): from the decoded dual output to a list of new factors

`Out4`: the output of the stages for one transcript (the arity-four analogue of `FinOut`):
a box `Yf ≤ yBox` (new unary factors), a list of new non-unary fixed factors, and for every good
label `h` a box `N h`, an error `E` of partition rank `≤ m h` and the identity
`T h = E + (old and new ideal)` on `N h ⊓ Yf`.
`out_list4`: this gives a list of new proper factors of length `cd yBox Yf + k` and relative
rank bounds `cd Yf (N h) + m h` (as `out_list` at arity three).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14S16
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (slotLin slotLin_eq slotLin_apply lin_of_form isFormOn_slot
  isFormOn_fix decomp exists_cutmap prOn_of_fintype inIdealOf_indexed cdim)
open RestrictedKAP.PIT.Thm14 (Bil Ten Tri van SlopeS SlopeT Low3)
open RestrictedKAP.PIT.RanSteps.Ledger (isFormOn_sum isFormOn_zero isFormOn_add isFormOn_smul
  isFormOn_mul)

section Out

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {Λ : Type} [AddCommGroup Λ]

/-- **The decoded output of the stages** for one transcript. -/
structure Out4 (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (T : Λ → (∀ i, G i) → ZMod p) where
  /-- the final box (its cutting functionals are the new unary factors) -/
  Yf : ∀ i, Submodule (ZMod p) (G i)
  hYf : ∀ i, Yf i ≤ yBox J₀ φ₀ i
  /-- the new non-unary fixed factors -/
  k : ℕ
  Jn : Fin k → Finset (Fin 4)
  φn : Fin k → (∀ i, G i) → ZMod p
  hn : ∀ q, (Jn q).Nonempty ∧ (Jn q)ᶜ.Nonempty ∧ IsFormOn p (Jn q) (φn q)
  /-- the sub-box of the label `h`, the number of its error products -/
  N : Λ → ∀ i, Submodule (ZMod p) (G i)
  m : Λ → ℕ
  good : Λ → Prop
  van : ∀ h, good h → ∃ (E : (∀ i, G i) → ZMod p) (ψo : Fin m₀ → (∀ i, G i) → ZMod p)
      (ψn : Fin k → (∀ i, G i) → ZMod p),
      CommonFactors.PartitionRankOnLE p Finset.univ E (m h) ∧ (∀ j, IsFormOn p (J₀ j)ᶜ (ψo j)) ∧
      (∀ q, IsFormOn p (Jn q)ᶜ (ψn q)) ∧
      ∀ x : ∀ i, G i, (∀ i, x i ∈ N h i) → (∀ i, x i ∈ Yf i) →
        T h x = E x + ∑ j, φ₀ j x * ψo j x + ∑ q, φn q x * ψn q x

/-- The total codimension of a box in a box. -/
def fcd (Y N : ∀ i : Fin 4, Submodule (ZMod p) (G i)) : ℕ := ∑ i, cdim (Y i) (N i)

theorem isFormOn_of_pr {E : (∀ i, G i) → ZMod p} {r : ℕ}
    (h : CommonFactors.PartitionRankOnLE p Finset.univ E r) : IsFormOn p Finset.univ E := by
  obtain ⟨r', -, S, β, γ, hS, hE⟩ := h
  have : E = fun x => ∑ j, β j x * γ j x := funext hE
  rw [this]
  refine isFormOn_sum _ (fun j x => β j x * γ j x) (fun j _ => ?_)
  have e : (S j ∪ (Finset.univ \ S j) : Finset (Fin 4)) = Finset.univ :=
    Finset.union_sdiff_of_subset (hS j).2.1.subset
  exact e ▸ isFormOn_mul Finset.disjoint_sdiff (hS j).2.2.1 (hS j).2.2.2

theorem isFormOn_prod_compl {S : Finset (Fin 4)} {f g : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) (hg : IsFormOn p Sᶜ g) : IsFormOn p Finset.univ (fun x => f x * g x) := by
  have e : S ∪ Sᶜ = (Finset.univ : Finset (Fin 4)) := Finset.union_compl _
  exact e ▸ isFormOn_mul disjoint_compl_right hf hg

theorem single_compl_nonempty4 : ∀ u : Fin 4, ({u}ᶜ : Finset (Fin 4)).Nonempty := by decide

theorem single_ssub_univ4 : ∀ u : Fin 4, ({u} : Finset (Fin 4)) ⊂ Finset.univ := by decide

theorem out_list4 (hP : ProperFactors p J₀ φ₀) {T : Λ → (∀ i, G i) → ZMod p}
    (hT : ∀ a, IsFormOn p Finset.univ (T a)) (O : Out4 J₀ φ₀ T) :
    ∃ (n : ℕ) (Jn : Fin n → Finset (Fin 4)) (φn : Fin n → (∀ i, G i) → ZMod p),
      n = fcd (yBox J₀ φ₀) O.Yf + O.k ∧ ProperFactors p Jn φn ∧
      ∀ h, O.good h →
        RelRankLE p (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) (fcd O.Yf (O.N h) + O.m h) := by
  classical
  choose c1 ν hc1 hν using fun u => exists_cutmap (yBox J₀ φ₀ u) (O.Yf u)
  let κ : Type := (Σ u : Fin 4, Fin (c1 u)) ⊕ Fin O.k
  let n : ℕ := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let Jκ : κ → Finset (Fin 4) := Sum.elim (fun q => {q.1}) O.Jn
  let φκ : κ → (∀ i, G i) → ZMod p := Sum.elim (fun q x => ν q.1 (x q.1) q.2) O.φn
  have hPκ : ∀ q, (Jκ q).Nonempty ∧ (Jκ q)ᶜ.Nonempty ∧ IsFormOn p (Jκ q) (φκ q) := by
    rintro (q | q)
    · refine ⟨Finset.singleton_nonempty _, single_compl_nonempty4 _, ?_⟩
      show IsFormOn p {q.1} (fun x => ν q.1 (x q.1) q.2)
      exact isFormOn_slot (p := p) q.1 ((LinearMap.proj q.2 : (Fin (c1 q.1) → ZMod p) →ₗ[ZMod p] ZMod p) ∘ₗ ν q.1)
    · exact O.hn q
  refine ⟨n, fun j => Jκ (e.symm j), fun j => φκ (e.symm j), ?_, fun j => hPκ _, fun h hg => ?_⟩
  · show Fintype.card ((Σ u : Fin 4, Fin (c1 u)) ⊕ Fin O.k) = _
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp [fcd, hc1]
  · have hJ1 : ∀ j, Fin.append J₀ (fun j => Jκ (e.symm j)) (Fin.castAdd n j) = J₀ j :=
      fun j => Fin.append_left _ _ j
    have hJ2 : ∀ q, Fin.append J₀ (fun j => Jκ (e.symm j)) (Fin.natAdd m₀ (e q)) = Jκ q :=
      fun q => by rw [Fin.append_right, Equiv.symm_apply_apply]
    have hφ1 : ∀ j, Fin.append φ₀ (fun j => φκ (e.symm j)) (Fin.castAdd n j) = φ₀ j :=
      fun j => Fin.append_left _ _ j
    have hφ2 : ∀ q, Fin.append φ₀ (fun j => φκ (e.symm j)) (Fin.natAdd m₀ (e q)) = φκ q :=
      fun q => by rw [Fin.append_right, Equiv.symm_apply_apply]
    obtain ⟨E, ψo, ψn, hE, hψo, hψn, hEq⟩ := O.van h hg
    choose c2 μ hc2 hμ using fun u => exists_cutmap (O.Yf u) (O.N h u)
    let ν' : ∀ u, G u →ₗ[ZMod p] (Fin (c1 u) ⊕ Fin (c2 u) → ZMod p) := fun u =>
      LinearMap.pi (Sum.elim (fun k => LinearMap.proj k ∘ₗ ν u) (fun k => LinearMap.proj k ∘ₗ μ u))
    set f : (∀ i, G i) → ZMod p := fun x =>
      T h x + (-1) * (E x + ∑ j, φ₀ j x * ψo j x + ∑ q, O.φn q x * ψn q x) with hf
    have hff : IsFormOn p Finset.univ f := by
      refine isFormOn_add (hT h) (isFormOn_smul _ (isFormOn_add (isFormOn_add
        (isFormOn_of_pr hE) ?_) ?_))
      · exact isFormOn_sum _ (fun j x => φ₀ j x * ψo j x) (fun j _ =>
          isFormOn_prod_compl (hP j).2.2 (hψo j))
      · exact isFormOn_sum _ (fun q x => O.φn q x * ψn q x) (fun q _ =>
          isFormOn_prod_compl (O.hn q).2.2 (hψn q))
    have hvan : ∀ x : ∀ i, G i, (∀ u ∈ (Finset.univ : Finset (Fin 4)),
        cutM J₀ φ₀ u (ν' u) (x u) = 0) → f x = 0 := by
      intro x hx
      have hb : ∀ u, x u ∈ O.Yf u ∧ x u ∈ O.N h u := by
        intro u
        obtain ⟨h2, h3⟩ := cutM_zero (hx u (Finset.mem_univ u))
        have h4 : ν u (x u) = 0 := by
          funext k
          exact congrFun h3 (Sum.inl k)
        have h5 : μ u (x u) = 0 := by
          funext k
          exact congrFun h3 (Sum.inr k)
        have h6 := hν u _ h2 h4
        exact ⟨h6, hμ u _ h6 h5⟩
      have := hEq x (fun u => (hb u).2) (fun u => (hb u).1)
      rw [hf]
      beta_reduce
      rw [this]
      ring
    obtain ⟨g, hgf, hfx⟩ := decomp (fun u => cutM J₀ φ₀ u (ν' u)) Finset.univ
      (Finset.Subset.refl _) f hff hvan
    obtain ⟨r1, hr1, S1, β1, γ1, hS1, hE1⟩ := hE
    refine ⟨fun x => E x + ∑ q : (Σ u : Fin 4, Fin (c2 u)),
      μ q.1 (x q.1) q.2 * g q.1 (Sum.inr (Sum.inr q.2)) x, ?_, ?_⟩
    · refine prOn_of_fintype (σ := Fin r1 ⊕ (Σ u : Fin 4, Fin (c2 u))) Finset.univ
        (Sum.elim S1 (fun q => {q.1})) (Sum.elim β1 (fun q x => μ q.1 (x q.1) q.2))
        (Sum.elim γ1 (fun q => g q.1 (Sum.inr (Sum.inr q.2)))) ?_ ?_ ?_
      · rintro (j | q)
        · exact hS1 j
        · refine ⟨Finset.singleton_nonempty _, single_ssub_univ4 _, ?_, hgf _ (Finset.mem_univ _) _⟩
          show IsFormOn p {q.1} (fun x => μ q.1 (x q.1) q.2)
          exact isFormOn_slot q.1 ((LinearMap.proj q.2 : (Fin (c2 q.1) → ZMod p) →ₗ[ZMod p] ZMod p) ∘ₗ μ q.1)
      · intro x
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hE1 x]
      · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
        simp only [Fintype.card_fin, hc2]
        simp only [fcd]
        omega
    · rw [inIdealOn_univ_iff]
      refine inIdealOf_indexed _ _
        (θ := (Fin 4 × Fin m₀) ⊕ (Fin m₀ ⊕ ((Σ u : Fin 4, Fin (c1 u)) ⊕ Fin O.k)))
        (Sum.elim (fun q => Fin.castAdd n q.2) (Sum.elim (fun j => Fin.castAdd n j)
          (Sum.elim (fun q => Fin.natAdd m₀ (e (Sum.inl q)))
            (fun q => Fin.natAdd m₀ (e (Sum.inr q))))))
        (Sum.elim (fun q x => if J₀ q.2 = {q.1} then g q.1 (Sum.inl q.2) x else 0)
          (Sum.elim (fun j x => ψo j x)
            (Sum.elim (fun q => g q.1 (Sum.inr (Sum.inl q.2)))
              (fun q x => ψn q x)))) ?_ ?_
      · rintro (⟨u, j⟩ | j | q | q)
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ1]
          by_cases hj : J₀ j = {u}
          · simp only [hj, if_true]
            rw [Finset.compl_eq_univ_sdiff]
            exact hgf u (Finset.mem_univ _) _
          · simp only [hj, if_false]
            exact isFormOn_zero _
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ1]
          exact hψo j
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ2]
          show IsFormOn p ({q.1}ᶜ) _
          rw [Finset.compl_eq_univ_sdiff]
          exact hgf q.1 (Finset.mem_univ _) _
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ2]
          exact hψn q
      · intro x
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hφ1, hφ2]
        have eA1 : ∑ u : Fin 4, ∑ j : Fin m₀, cutM J₀ φ₀ u (ν' u) (x u) (Sum.inl j) *
            g u (Sum.inl j) x =
            ∑ q : Fin 4 × Fin m₀, φ₀ q.2 x *
              (if J₀ q.2 = {q.1} then g q.1 (Sum.inl q.2) x else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [cutM_inl, unMap_apply hP]
          split_ifs <;> simp
        have eA3 : ∑ u : Fin 4, ∑ k : Fin (c1 u),
            cutM J₀ φ₀ u (ν' u) (x u) (Sum.inr (Sum.inl k)) * g u (Sum.inr (Sum.inl k)) x =
            ∑ q : (Σ u : Fin 4, Fin (c1 u)), φκ (Sum.inl q) x *
              g q.1 (Sum.inr (Sum.inl q.2)) x := by
          rw [Fintype.sum_sigma]
          rfl
        have eA5 : ∑ u : Fin 4, ∑ k : Fin (c2 u),
            cutM J₀ φ₀ u (ν' u) (x u) (Sum.inr (Sum.inr k)) * g u (Sum.inr (Sum.inr k)) x =
            ∑ q : (Σ u : Fin 4, Fin (c2 u)), μ q.1 (x q.1) q.2 *
              g q.1 (Sum.inr (Sum.inr q.2)) x := by
          rw [Fintype.sum_sigma]
          rfl
        have hfx' := hfx x
        have hTx : T h x = f x + (E x + ∑ j, φ₀ j x * ψo j x + ∑ q, O.φn q x * ψn q x) := by
          rw [hf]; ring
        rw [hTx, hfx']
        simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
        rw [eA1, eA3, eA5]
        have hφκ : ∀ q : Fin O.k, φκ (Sum.inr q) = O.φn q := fun q => rfl
        simp only [hφκ]
        ring

end Out

end RestrictedKAP.PIT.Thm14S16
