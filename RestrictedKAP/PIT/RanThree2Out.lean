module

public import RestrictedKAP.PIT.RanThree2Tab

/-!
# Arity three: from the decoded dual output to a list of new factors and relative rank bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse

section Out

variable {p : ℕ} [Fact p.Prime] {G : Fin 3 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 3)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

theorem sys_form {ι : Type} (S : Sys (ZMod p) G ι) (j : ι) : IsFormOn p {S.v j}ᶜ (S.φ j) :=
  isFormOn_of_lin (fun x y h => S.indep j x y (fun i hi => h i (by simpa using hi)))
    (fun i hi x => S.lin j i (by simpa using hi) x)

theorem phi_form {ι : Type} [Fintype ι] (S : Sys (ZMod p) G ι)
    (τ : ∀ u, G u →ₗ[ZMod p] (ι → ZMod p)) : IsFormOn p Finset.univ (S.Phi τ) := by
  refine Ledger.isFormOn_sum _ (fun j x => τ (S.v j) (x (S.v j)) j * S.φ j x) (fun j _ => ?_)
  have e : ({S.v j} ∪ {S.v j}ᶜ : Finset (Fin 3)) = Finset.univ := Finset.union_compl _
  exact e ▸ Ledger.isFormOn_mul disjoint_compl_right
    (isFormOn_slot (S.v j) (LinearMap.proj j ∘ₗ τ (S.v j))) (sys_form S j)

theorem single_ssub_univ : ∀ u : Fin 3, ({u} : Finset (Fin 3)) ⊂ Finset.univ := by decide

theorem single_compl_nonempty : ∀ u : Fin 3, ({u}ᶜ : Finset (Fin 3)).Nonempty := by decide

variable {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ] {T : Λ → (∀ i, G i) → ZMod p}
  {R₀ : ℕ}

theorem out_list (hP : ProperFactors p J₀ φ₀) (hT : ∀ a, IsFormOn p Finset.univ (T a))
    (𝔗 : Tab1 (sysOf hP) T (Y0 J₀ φ₀) R₀) (O : FinOut 𝔗) :
    ∃ (n : ℕ) (Jn : Fin n → Finset (Fin 3)) (φn : Fin n → (∀ i, G i) → ZMod p),
      n = cd (Y0 J₀ φ₀) O.Yf + 3 * R₀ ∧ ProperFactors p Jn φn ∧
      ∀ h, O.good h →
        RelRankLE p (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) (cd O.Yf (O.N h)) := by
  classical
  choose c1 ν hc1 hν using fun u => exists_cutmap (Y0 J₀ φ₀ u) (O.Yf u)
  let κ : Type := (Σ u : Fin 3, Fin (c1 u)) ⊕ (Fin 3 × Fin R₀)
  let n : ℕ := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let Jκ : κ → Finset (Fin 3) := Sum.elim (fun q => {q.1}) (fun q => {q.1}ᶜ)
  let φκ : κ → (∀ i, G i) → ZMod p :=
    Sum.elim (fun q x => ν q.1 (x q.1) q.2) (fun q => (𝔗.sys O.a).φ (Sum.inr q))
  have hPκ : ∀ q, (Jκ q).Nonempty ∧ (Jκ q)ᶜ.Nonempty ∧ IsFormOn p (Jκ q) (φκ q) := by
    rintro (q | q)
    · have h0 := isFormOn_slot (p := p) q.1 (LinearMap.proj q.2 ∘ₗ ν q.1)
      exact ⟨Finset.singleton_nonempty _, single_compl_nonempty _, h0⟩
    · refine ⟨single_compl_nonempty _, ?_, sys_form (𝔗.sys O.a) (Sum.inr q)⟩
      show (({q.1}ᶜ : Finset (Fin 3))ᶜ).Nonempty
      rw [compl_compl]
      exact Finset.singleton_nonempty _
  refine ⟨n, fun j => Jκ (e.symm j), fun j => φκ (e.symm j), ?_,
    fun j => hPκ _, fun h hg => ?_⟩
  · show Fintype.card ((Σ u : Fin 3, Fin (c1 u)) ⊕ (Fin 3 × Fin R₀)) = _
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod]
    simp [cd, hc1]
  · have hJ1 : ∀ j, Fin.append J₀ (fun j => Jκ (e.symm j)) (Fin.castAdd n j) = J₀ j :=
      fun j => Fin.append_left _ _ j
    have hJ2 : ∀ q, Fin.append J₀ (fun j => Jκ (e.symm j)) (Fin.natAdd m₀ (e q)) = Jκ q :=
      fun q => by rw [Fin.append_right, Equiv.symm_apply_apply]
    have hφ1 : ∀ j, Fin.append φ₀ (fun j => φκ (e.symm j)) (Fin.castAdd n j) = φ₀ j :=
      fun j => Fin.append_left _ _ j
    have hφ2 : ∀ q, Fin.append φ₀ (fun j => φκ (e.symm j)) (Fin.natAdd m₀ (e q)) = φκ q :=
      fun q => by rw [Fin.append_right, Equiv.symm_apply_apply]
    choose c2 μ hc2 hμ using fun u => exists_cutmap (O.Yf u) (O.N h u)
    let ν' : ∀ u, G u →ₗ[ZMod p] (Fin (c1 u) ⊕ Fin (c2 u) → ZMod p) := fun u =>
      LinearMap.pi (Sum.elim (fun k => LinearMap.proj k ∘ₗ ν u) (fun k => LinearMap.proj k ∘ₗ μ u))
    set f : (∀ i, G i) → ZMod p := fun x => T h x + (-1) * (𝔗.sys O.a).Phi (O.τ h) x with hf
    have hff : IsFormOn p Finset.univ f :=
      Ledger.isFormOn_add (hT h) (Ledger.isFormOn_smul _ (phi_form _ _))
    have hvan : ∀ x, (∀ u ∈ (Finset.univ : Finset (Fin 3)),
        cutMap J₀ φ₀ u (ν' u) (x u) = 0) → f x = 0 := by
      intro x hx
      have hb : ∀ u, x u ∈ O.Yf u ∧ x u ∈ O.N h u := by
        intro u
        obtain ⟨h2, h3⟩ := cutMap_zero (hx u (Finset.mem_univ u))
        have h4 : ν u (x u) = 0 := by
          funext k
          exact congrFun h3 (Sum.inl k)
        have h5 : μ u (x u) = 0 := by
          funext k
          exact congrFun h3 (Sum.inr k)
        have h6 := hν u _ h2 h4
        exact ⟨h6, hμ u _ h6 h5⟩
      have := O.van h hg x (fun u => (hb u).2) (fun u => (hb u).1)
      rw [hf]
      beta_reduce
      rw [this]
      ring
    obtain ⟨g, hgf, hfx⟩ := decomp (fun u => cutMap J₀ φ₀ u (ν' u)) Finset.univ
      (Finset.Subset.refl _) f hff hvan
    refine ⟨fun x => ∑ q : (Σ u : Fin 3, Fin (c2 u)),
      μ q.1 (x q.1) q.2 * g q.1 (Sum.inr (Sum.inr q.2)) x, ?_, ?_⟩
    · refine prOn_of_fintype (σ := Σ u : Fin 3, Fin (c2 u)) Finset.univ (fun q => {q.1})
        (fun q x => μ q.1 (x q.1) q.2) (fun q => g q.1 (Sum.inr (Sum.inr q.2))) (fun q => ?_)
        (fun x => rfl) ?_
      · exact ⟨Finset.singleton_nonempty _, single_ssub_univ _,
          isFormOn_slot q.1 (LinearMap.proj q.2 ∘ₗ μ q.1), hgf _ (Finset.mem_univ _) _⟩
      · rw [Fintype.card_sigma]
        simp [cd, hc2]
    · rw [inIdealOn_univ_iff]
      refine inIdealOf_indexed _ _
        (θ := (Fin 3 × Fin m₀) ⊕ (BIdx J₀ ⊕ ((Σ u : Fin 3, Fin (c1 u)) ⊕ (Fin 3 × Fin R₀))))
        (Sum.elim (fun q => Fin.castAdd n q.2) (Sum.elim (fun j => Fin.castAdd n j.1)
          (Sum.elim (fun q => Fin.natAdd m₀ (e (Sum.inl q)))
            (fun q => Fin.natAdd m₀ (e (Sum.inr q))))))
        (Sum.elim (fun q x => if J₀ q.2 = {q.1} then g q.1 (Sum.inl q.2) x else 0)
          (Sum.elim (fun j x => O.τ h (bv hP j.1) (x (bv hP j.1)) (Sum.inl j))
            (Sum.elim (fun q => g q.1 (Sum.inr (Sum.inl q.2)))
              (fun q x => O.τ h q.1 (x q.1) (Sum.inr q))))) ?_ ?_
      · rintro (⟨u, j⟩ | j | q | q)
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ1]
          by_cases hj : J₀ j = {u}
          · simp only [hj, if_true]
            rw [Finset.compl_eq_univ_sdiff]
            exact hgf u (Finset.mem_univ _) _
          · simp only [hj, if_false]
            exact Ledger.isFormOn_zero _
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ1]
          rw [J_eq hP j, compl_compl]
          exact isFormOn_slot (bv hP j.1) (LinearMap.proj (Sum.inl j) ∘ₗ O.τ h (bv hP j.1))
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ2]
          show IsFormOn p ({q.1}ᶜ) _
          rw [Finset.compl_eq_univ_sdiff]
          exact hgf q.1 (Finset.mem_univ _) _
        · simp only [Sum.elim_inl, Sum.elim_inr, hJ2]
          show IsFormOn p (({q.1}ᶜ : Finset (Fin 3))ᶜ) _
          rw [compl_compl]
          exact isFormOn_slot q.1 (LinearMap.proj (Sum.inr q) ∘ₗ O.τ h q.1)
      · intro x
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hφ1, hφ2]
        have hT' : T h x = f x + (𝔗.sys O.a).Phi (O.τ h) x := by
          rw [hf]
          ring
        have eP : (𝔗.sys O.a).Phi (O.τ h) x =
            ∑ j : BIdx J₀, φ₀ j.1 x * O.τ h (bv hP j.1) (x (bv hP j.1)) (Sum.inl j) +
            ∑ q : Fin 3 × Fin R₀, φκ (Sum.inr q) x * O.τ h q.1 (x q.1) (Sum.inr q) := by
          unfold Sys.Phi
          rw [Fintype.sum_sum_type]
          congr 1
          · exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
          · exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
        have eA1 : ∑ u : Fin 3, ∑ j : Fin m₀, cutMap J₀ φ₀ u (ν' u) (x u) (Sum.inl j) *
            g u (Sum.inl j) x =
            ∑ q : Fin 3 × Fin m₀, φ₀ q.2 x *
              (if J₀ q.2 = {q.1} then g q.1 (Sum.inl q.2) x else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [cutMap_inl, uMap_apply hP]
          split_ifs <;> simp
        have eA3 : ∑ u : Fin 3, ∑ k : Fin (c1 u),
            cutMap J₀ φ₀ u (ν' u) (x u) (Sum.inr (Sum.inl k)) * g u (Sum.inr (Sum.inl k)) x =
            ∑ q : (Σ u : Fin 3, Fin (c1 u)), φκ (Sum.inl q) x *
              g q.1 (Sum.inr (Sum.inl q.2)) x := by
          rw [Fintype.sum_sigma]
          rfl
        have eA5 : ∑ u : Fin 3, ∑ k : Fin (c2 u),
            cutMap J₀ φ₀ u (ν' u) (x u) (Sum.inr (Sum.inr k)) * g u (Sum.inr (Sum.inr k)) x =
            ∑ q : (Σ u : Fin 3, Fin (c2 u)), μ q.1 (x q.1) q.2 *
              g q.1 (Sum.inr (Sum.inr q.2)) x := by
          rw [Fintype.sum_sigma]
          rfl
        rw [hT', hfx x, eP]
        simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
        rw [eA1, eA3, eA5]
        ring

end Out

end RestrictedKAP.PIT.RanSteps.Three
