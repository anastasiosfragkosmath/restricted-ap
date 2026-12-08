module

public import RestrictedAPInverse.Extension.MainThmSys

/-!
# [MultilinearExtensions] Theorem 1.4: one extension step (Proposition `mainThmIndStep`, induction step,
`arXiv:1906.04807v1/main.tex` L574-L580)

`extension_step` is the inductive step `i-1 → i` of the claim in the proof of Proposition `mainThmIndStep`, in abstract form.
A multilinear map `ψ` on `Bprev ∩ {ρ = 0} ∩ {top forms = 0} ∩ {lower forms = 0}` (the top forms are forms on `S`, the lower
forms are forms on sets not containing `S`, `Bprev` does not depend on the `S`-coordinates) is extended, in the `S`-directions and
slice by slice, by `qr_extension` (existence and uniqueness of the extension `θ_x` with `θ_x(z_S) = 0`) to a map `ψ'` that is
multilinear on `Bnext ∩ {top forms = 0} ∩ {lower forms = 0}`, where `Bnext = Bprev ∩ {x : β_j(x_{I_j ∖ S}, z_{I_j ∩ S}) = 0}`
for the base point `z_S` of `exists_base_point`. Multilinearity in the directions of `S` is that of each `θ_x`; in the other
directions it is the uniqueness of the extension on the intersection of three slice varieties ([MultilinearExtensions] L579-L580),
applied to the slice system of the three points (`sliceSys` with `n = 3`; the quasirandomness threshold is for `N ≥ |top| + 3|lower|`
forms, an instance of the printed remark that the threshold with `(k, m)` implies the one with fewer forms and `m` replaced by a
multiple).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

section Step

variable (S : Finset ι) {κt κl : Type} [Fintype κt] [Fintype κl]
  (tf : κt → (∀ i, G i) → ZMod p) (lsupp : κl → Finset ι) (lf : κl → (∀ i, G i) → ZMod p)
  (ρ : (∀ i, G i) → ZMod p) (ψ : (∀ i, G i) → H)

theorem extension_step (hS : S.Nonempty) (hρ : IsFormOn p S ρ)
    (htf : ∀ k, IsFormOn p S (tf k)) (hlf : ∀ j, IsFormOn p (lsupp j) (lf j))
    (hl1 : ∀ j, (lsupp j).Nonempty) (hl2 : ∀ j, ¬ S ⊆ lsupp j) {τ : ℝ}
    (hQ : ∀ μ : κt → ZMod p, ‖bias p (fun w => ρ w + ∑ k, μ k * tf k w)‖ < τ) {N : ℕ}
    (hτ : τ ≤ Tq p (Fintype.card ι) N) (hN : Fintype.card κt + 3 * Fintype.card κl ≤ N)
    {Bprev : Set (∀ i, G i)} (hB : ∀ x x', (∀ i, i ∉ S → x i = x' i) → x ∈ Bprev → x' ∈ Bprev)
    (hψ : IsMultilinearOn {w | w ∈ Bprev ∧ ρ w = 0 ∧ (∀ k, tf k w = 0) ∧ ∀ j, lf j w = 0} ψ) :
    ∃ (z : ∀ i, G i) (ψ' : (∀ i, G i) → H),
      IsMultilinearOn {w | (w ∈ Bprev ∧ ∀ j, ¬ lsupp j ⊆ S → lf j (S.piecewise z w) = 0) ∧
        (∀ k, tf k w = 0) ∧ ∀ j, lf j w = 0} ψ' ∧
      ∀ w, (w ∈ Bprev ∧ ∀ j, ¬ lsupp j ⊆ S → lf j (S.piecewise z w) = 0) → (∀ k, tf k w = 0) →
        (∀ j, lf j w = 0) → ρ w = 0 → ψ' w = ψ w := by
  classical
  have hN1 : Fintype.card κt + Fintype.card κl ≤ N := by omega
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_base_point S tf lsupp lf hS hρ htf hlf hl1 hl2 hQ hτ hN1
  have : Nonempty S := hS.to_subtype
  have hlow : ∀ x, (∀ j, ¬ lsupp j ⊆ S → lf j (S.piecewise z x) = 0) →
      ∀ j, lf j (S.piecewise z x) = 0 := by
    intro x hx j
    by_cases hj : lsupp j ⊆ S
    · rw [← hz3 j hj]
      exact (hlf j).1 _ _ fun i hi => by rw [Finset.piecewise_eq_of_mem _ _ _ (hj hi)]
    · exact hx j hj
  have hzmem : ∀ x, (∀ j, ¬ lsupp j ⊆ S → lf j (S.piecewise z x) = 0) →
      S.restrict z ∈ ZSe S tf lf (sext S x) := by
    intro x hx
    refine ⟨fun k => ?_, fun j => ?_⟩
    · rw [form_sext_zero S (htf k)]; exact hz2 k
    · show lf j (sext S x (S.restrict z)) = 0
      rw [sext_restrict]; exact hlow x hx j
  have hz0 : sliceForm S 0 ρ (S.restrict z) ≠ 0 := by
    show ρ (sext S 0 (S.restrict z)) ≠ 0
    rw [form_sext_zero S hρ, hz1]; exact one_ne_zero
  have hexist : ∀ x ∈ Bprev, (∀ j, ¬ lsupp j ⊆ S → lf j (S.piecewise z x) = 0) →
      ∃ θ, GoodE S tf lf ρ ψ z (sext S x) θ := by
    intro x hxB hxl
    obtain ⟨θ, hθ1, hθ2, hθ3⟩ := qr_extension_gen (ι := S) (G := fun i : S => G i.1)
      (isFormOn_sliceForm_self S 0 hρ)
      (sliceSys_qr S tf lsupp lf 1 hS hρ htf hlf hl2 (fun _ => x) hQ hτ (by omega))
      (φ := fun y => ψ (sext S x y))
      (by
        simp only [zeroSet_sliceSys, ZSs_one]
        exact slice_multilinear S tf lf ρ ψ hρ htf hB hψ hxB)
      (z := S.restrict z)
      (by rw [zeroSet_sliceSys, ZSs_one]; exact hzmem x hxl) hz0 0
    rw [zeroSet_sliceSys, ZSs_one] at hθ1 hθ2
    exact ⟨θ, hθ1, fun y hy hρy => hθ2 y hy hρy, hθ3⟩
  refine ⟨z, fun w => Theta S tf lf ρ ψ z (sext S w) (S.restrict w), ?_, ?_⟩
  · intro j w a b h1 h2 h3
    by_cases hj : j ∈ S
    · have hsx : ∀ c : G j, sext S (Function.update w j c) = sext S w := fun c =>
        sext_eq_of_agree S (fun i hi => by rw [Function.update_of_ne (fun h => hi (by subst h; exact hj))])
      have hres : ∀ c : G j, S.restrict (Function.update w j c) =
          Function.update (S.restrict w) ⟨j, hj⟩ c := fun c => restrict_update_of_mem S w hj c
      have hg := Theta_spec S tf lf ρ ψ z (hexist _ h1.1.1 h1.1.2)
      rw [hsx] at hg
      have hm : ∀ c : G j, Function.update w j c ∈ {w | (w ∈ Bprev ∧ ∀ j, ¬ lsupp j ⊆ S →
          lf j (S.piecewise z w) = 0) ∧ (∀ k, tf k w = 0) ∧ ∀ j, lf j w = 0} →
          Function.update (S.restrict w) ⟨j, hj⟩ c ∈ ZSe S tf lf (sext S w) := by
        intro c hc
        rw [← hres c]
        exact restrict_mem_ZSe S tf lf htf
          (fun i hi => by rw [Function.update_of_ne (fun h => hi (by subst h; exact hj))]) hc.2.1 hc.2.2
      show Theta S tf lf ρ ψ z (sext S (Function.update w j a)) (S.restrict (Function.update w j a)) +
        Theta S tf lf ρ ψ z (sext S (Function.update w j b)) (S.restrict (Function.update w j b)) =
        Theta S tf lf ρ ψ z (sext S (Function.update w j (a + b)))
          (S.restrict (Function.update w j (a + b)))
      simp only [hsx, hres]
      exact hg.1 ⟨j, hj⟩ (S.restrict w) a b (hm a h1) (hm b h2) (hm (a + b) h3)
    · have hres : ∀ c : G j, S.restrict (Function.update w j c) = S.restrict w :=
        fun c => restrict_update_of_not_mem S w hj c
      have g1 := Theta_spec S tf lf ρ ψ z (hexist _ h1.1.1 h1.1.2)
      have g2 := Theta_spec S tf lf ρ ψ z (hexist _ h2.1.1 h2.1.2)
      have g3 := Theta_spec S tf lf ρ ψ z (hexist _ h3.1.1 h3.1.2)
      let xs3 : Fin 3 → ∀ i, G i :=
        ![Function.update w j a, Function.update w j b, Function.update w j (a + b)]
      have hsub : ∀ h : Fin 3, ZSs S tf lf 3 xs3 ⊆ ZSe S tf lf (sext S (xs3 h)) :=
        fun h y hy => ⟨hy.1, fun j' => hy.2 j' h⟩
      have hqr := sliceSys_qr S tf lsupp lf 3 hS hρ htf hlf hl2 xs3 hQ hτ hN
      have hzm : S.restrict z ∈ (sliceSys S tf lsupp lf 3 htf hlf xs3).zeroSet := by
        rw [zeroSet_sliceSys]
        refine ⟨fun k => (hzmem _ h1.1.2).1 k, fun j' h => ?_⟩
        fin_cases h
        · exact (hzmem _ h1.1.2).2 j'
        · exact (hzmem _ h2.1.2).2 j'
        · exact (hzmem _ h3.1.2).2 j'
      have hψ1 : IsMultilinearOn (sliceSys S tf lsupp lf 3 htf hlf xs3).zeroSet
          (fun y => Theta S tf lf ρ ψ z (sext S (Function.update w j a)) y +
            Theta S tf lf ρ ψ z (sext S (Function.update w j b)) y) := by
        rw [zeroSet_sliceSys]
        exact isMultilinearOn_add (g1.1.mono (hsub 0)) (g2.1.mono (hsub 1))
      have hψ2 : IsMultilinearOn (sliceSys S tf lsupp lf 3 htf hlf xs3).zeroSet
          (Theta S tf lf ρ ψ z (sext S (Function.update w j (a + b)))) := by
        rw [zeroSet_sliceSys]
        exact g3.1.mono (hsub 2)
      have e : ∀ (c : G j) (y : ∀ i : S, G i.1), sext S (Function.update w j c) y =
          Function.update (sext S w y) j c := fun c y => sext_update_of_notMem S w y hj c
      have U := qrExtension_unique (ι := S) (G := fun i : S => G i.1) (isFormOn_sliceForm_self S 0 hρ) hqr
        (φ := fun y => ψ (sext S (Function.update w j (a + b)) y))
        (ψ := fun y => Theta S tf lf ρ ψ z (sext S (Function.update w j a)) y +
            Theta S tf lf ρ ψ z (sext S (Function.update w j b)) y)
        (ψ' := Theta S tf lf ρ ψ z (sext S (Function.update w j (a + b))))
        (z := S.restrict z) (hz := hzm) (hz0 := hz0) (hψ := hψ1)
        (hψφ := by
          intro y hy hρy
          rw [zeroSet_sliceSys] at hy
          have hy1 := hsub 0 hy
          have hy2 := hsub 1 hy
          have hy3 := hsub 2 hy
          rw [g1.2.1 y hy1 hρy, g2.2.1 y hy2 hρy]
          have := hψ j (sext S w y) a b
            (by rw [← e]; exact sext_mem_Dprev S tf lf ρ hρ htf hB h1.1.1 hy1 hρy)
            (by rw [← e]; exact sext_mem_Dprev S tf lf ρ hρ htf hB h2.1.1 hy2 hρy)
            (by rw [← e]; exact sext_mem_Dprev S tf lf ρ hρ htf hB h3.1.1 hy3 hρy)
          simpa only [e] using this)
        (hψ' := hψ2)
        (hψ'φ := by
          intro y hy hρy
          rw [zeroSet_sliceSys] at hy
          exact g3.2.1 y (hsub 2 hy) hρy)
        (hzz := by simp only [g1.2.2, g2.2.2, g3.2.2, add_zero])
      rw [zeroSet_sliceSys] at U
      have hm1 : S.restrict w ∈ ZSe S tf lf (sext S (Function.update w j a)) := by
        have := restrict_mem_ZSe S tf lf htf (x := Function.update w j a) (w := Function.update w j a)
          (fun _ _ => rfl) h1.2.1 h1.2.2
        rwa [hres] at this
      have hm2 : S.restrict w ∈ ZSe S tf lf (sext S (Function.update w j b)) := by
        have := restrict_mem_ZSe S tf lf htf (x := Function.update w j b) (w := Function.update w j b)
          (fun _ _ => rfl) h2.2.1 h2.2.2
        rwa [hres] at this
      have hm3 : S.restrict w ∈ ZSe S tf lf (sext S (Function.update w j (a + b))) := by
        have := restrict_mem_ZSe S tf lf htf (x := Function.update w j (a + b))
          (w := Function.update w j (a + b)) (fun _ _ => rfl) h3.2.1 h3.2.2
        rwa [hres] at this
      have hy3 : S.restrict w ∈ ZSs S tf lf 3 xs3 := by
        refine ⟨hm1.1, fun j' h => ?_⟩
        fin_cases h
        · exact hm1.2 j'
        · exact hm2.2 j'
        · exact hm3.2 j'
      show Theta S tf lf ρ ψ z (sext S (Function.update w j a)) (S.restrict (Function.update w j a)) +
        Theta S tf lf ρ ψ z (sext S (Function.update w j b)) (S.restrict (Function.update w j b)) =
        Theta S tf lf ρ ψ z (sext S (Function.update w j (a + b)))
          (S.restrict (Function.update w j (a + b)))
      simp only [hres]
      exact U _ hy3
  · intro w hw1 hw2 hw3 hρw
    have hg := Theta_spec S tf lf ρ ψ z (hexist w hw1.1 hw1.2)
    have hmem := restrict_mem_ZSe S tf lf htf (x := w) (fun _ _ => rfl) hw2 hw3
    have hρ0 : sliceForm S 0 ρ (S.restrict w) = 0 := by
      show ρ (sext S 0 (S.restrict w)) = 0
      rw [form_sext_zero S hρ]; exact hρw
    have := hg.2.1 _ hmem hρ0
    rw [sext_self_restrict] at this
    exact this

end Step

end RestrictedAPInverse.Extension
