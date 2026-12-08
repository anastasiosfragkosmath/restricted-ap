module

public import RestrictedAPInverse.Mil26F.Phase1Step2RandomPair
public import Mathlib.Combinatorics.Pigeonhole

/-!
# [Mil26] Phase 1, Step 1.2: choosing the set `X'`

Choice of `X'` in `phase1step2prop` (arXiv:2609.33733v2/multihom2.tex L1298-L1301): `choose_xprime`.

For pairs `(P_a, π_a)_{a < ℓ}` with `P_a = ∏_i span(e_{a,i,1}, …, e_{a,i,r})` (a deviation from the source in
`Phase1Step2RandomPair`: products of spans of `r` vectors) and global multilinear maps `φ_x`, there are maps `ν_a`
(restrictions of the multilinear maps `π_a ∘ φ_{x₀}`, hence multilinear on `P_a`) such that
`X' = {x ∈ X : π_a ∘ φ_x|_{P_a} = ν_a for all a}` has `|X| ≤ p^{ℓ s r^k} |X'|`.

Deviation: the source counts "multilinear maps `μ_i : P_i → F_p^s`, `p^{s r^k}` of them, as linear maps on a tensor product
of dimension `r^k`". Here the count is by the injection `x ↦ (π_a ∘ φ_x (e_{a,1,j_1}, …, e_{a,k,j_k}))_{a,j}` into
`(F_p^s)^{ℓ r^k}` (`multilinear_eq_on_prod`: a multilinear map is determined on `P_a` by its values at the `r^k` points
`(e_{a,1,j_1}, …, e_{a,k,j_k})`, valid for spans of `r` vectors that need not be independent), followed by the pigeonhole
principle. The bound `p^{ℓ s r^k}` is the same.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Choose

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {r s : ℕ}

/-- A multilinear map on `G_{[k]}` is determined on `P = ∏ span(e_i)` by its values on the `r^k` points
`(e_{1,j_1}, …, e_{k,j_k})`. -/
lemma multilinear_eq_on_prod {W : Type} [AddCommGroup W] [Module (ZMod p) W] (e : ∀ i, Fin r → G i)
    (f f' : (∀ i, G i) → W) (hf : IsMultilinearOn Set.univ f) (hf' : IsMultilinearOn Set.univ f')
    (hagree : ∀ j : ι → Fin r, f (fun t => e t (j t)) = f' (fun t => e t (j t))) (y : ∀ i, G i)
    (hy : InProd (p := p) e y) : f y = f' y := by
  classical
  have key : ∀ S : Finset ι, ∀ y : ∀ i, G i, (∀ t ∈ S, y t ∈ Submodule.span (ZMod p) (Set.range (e t))) →
      (∀ t ∉ S, ∃ m, y t = e t m) → f y = f' y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y _ h2
      choose m hm using fun t => h2 t (Finset.notMem_empty t)
      have : y = fun t => e t (m t) := funext hm
      rw [this]; exact hagree m
    | insert a S ha ih =>
      intro y h1 h2
      let F : G a → W := fun u => f (Function.update y a u) - f' (Function.update y a u)
      have hadd : ∀ u v, F (u + v) = F u + F v := by
        intro u v
        have h1 := hf a y u v trivial trivial trivial
        have h2 := hf' a y u v trivial trivial trivial
        simp only [F]
        rw [← h1, ← h2]; abel
      let L : G a →ₗ[ZMod p] W := AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' F hadd)
      have hLe : ∀ m, L (e a m) = 0 := by
        intro m
        have := ih (Function.update y a (e a m))
          (fun t ht => by
            have hta : t ≠ a := fun h => ha (h ▸ ht)
            rw [Function.update_of_ne hta]; exact h1 t (Finset.mem_insert_of_mem ht))
          (fun t ht => by
            by_cases hta : t = a
            · subst hta; exact ⟨m, by simp⟩
            · rw [Function.update_of_ne hta]
              exact h2 t (by simp [hta, ht]))
        change F (e a m) = 0
        simp only [F]
        rw [this, sub_self]
      have hspan : Submodule.span (ZMod p) (Set.range (e a)) ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        exact hLe m
      have := hspan (h1 a (Finset.mem_insert_self _ _))
      have hF : F (y a) = 0 := this
      simp only [F, Function.update_eq_self] at hF
      exact sub_eq_zero.1 hF
  exact key Finset.univ y (fun t _ => hy t) (fun t ht => absurd (Finset.mem_univ t) ht)

open Classical in
/-- **The choice of `X'` in `phase1step2prop`** ([Mil26] L1298-L1301): given pairs `(P_a, π_a)_{a < ℓ}`,
`P_a = ∏ span(e_a)`, and global multilinear maps `φ_x : G_{[k]} → H` (`x ∈ X`), there are maps `ν_a` (restrictions of
multilinear maps, hence multilinear on `P_a`) such that `X' = {x ∈ X : π_a ∘ φ_x|_{P_a} = ν_a for all a}` has
`|X| ≤ p^{ℓ s r^k} |X'|`. -/
theorem choose_xprime {G₀ : Type} (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) {ℓ : ℕ} (e : Fin ℓ → ∀ i, Fin r → G i)
    (π : Fin ℓ → (H →+ (Fin s → ZMod p))) :
    ∃ ν : Fin ℓ → (∀ i, G i) → (Fin s → ZMod p), (∀ a, IsMultilinearOn Set.univ (ν a)) ∧
      X.card ≤ p ^ (ℓ * s * r ^ Fintype.card ι) *
        (X.filter fun x => ∀ a, ∀ y : ∀ i, G i, InProd (p := p) (e a) y → π a (φ x y) = ν a y).card := by
  by_cases hX : X.Nonempty
  · let key : G₀ → (Fin ℓ → (ι → Fin r) → (Fin s → ZMod p)) :=
      fun x a j => π a (φ x (fun t => e a t (j t)))
    have hcardK : Fintype.card (Fin ℓ → (ι → Fin r) → (Fin s → ZMod p)) =
        p ^ (ℓ * s * r ^ Fintype.card ι) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, ← pow_mul]
      ring_nf
    have hmap : ∀ x ∈ X, key x ∈ (Finset.univ : Finset (Fin ℓ → (ι → Fin r) → (Fin s → ZMod p))) :=
      fun _ _ => Finset.mem_univ _
    have hpos : (0 : ℝ) < ((p ^ (ℓ * s * r ^ Fintype.card ι) : ℕ) : ℝ) := by
      have : 0 < p := (Fact.out : p.Prime).pos
      positivity
    have hb : ((Finset.univ : Finset (Fin ℓ → (ι → Fin r) → (Fin s → ZMod p))).card) •
        ((X.card : ℝ) / (p ^ (ℓ * s * r ^ Fintype.card ι) : ℕ)) ≤ (X.card : ℝ) := by
      rw [Finset.card_univ, hcardK, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hpos.ne']
    obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap Finset.univ_nonempty hb
    set fib := X.filter fun x => key x = y with hfib
    have hfibpos : 0 < fib.card := by
      have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
      have : (0 : ℝ) < fib.card := lt_of_lt_of_le (div_pos hXpos hpos) hy
      exact_mod_cast this
    obtain ⟨x0, hx0⟩ := Finset.card_pos.1 hfibpos
    have hx0' : x0 ∈ X ∧ key x0 = y := by simpa [hfib] using hx0
    refine ⟨fun a z => π a (φ x0 z), fun a => ?_, ?_⟩
    · intro i z u v _ _ _
      have := hφ x0 hx0'.1 i z u v trivial trivial trivial
      simp only
      rw [← map_add, this]
    · have hsub : fib ⊆ X.filter fun x => ∀ a, ∀ z : ∀ i, G i, InProd (p := p) (e a) z →
          π a (φ x z) = π a (φ x0 z) := by
        intro x hx
        have hx' : x ∈ X ∧ key x = y := by simpa [hfib] using hx
        simp only [Finset.mem_filter]
        refine ⟨hx'.1, fun a z hz => ?_⟩
        refine multilinear_eq_on_prod (e a) (fun z => π a (φ x z)) (fun z => π a (φ x0 z)) ?_ ?_ ?_ z hz
        · intro i z u v _ _ _
          have := hφ x hx'.1 i z u v trivial trivial trivial
          simp only
          rw [← map_add, this]
        · intro i z u v _ _ _
          have := hφ x0 hx0'.1 i z u v trivial trivial trivial
          simp only
          rw [← map_add, this]
        · intro j
          exact congrFun (congrFun (hx'.2.trans hx0'.2.symm) a) j
      have hle := Finset.card_le_card hsub
      have hr : (X.card : ℝ) ≤ ((p ^ (ℓ * s * r ^ Fintype.card ι) : ℕ) : ℝ) * fib.card := by
        rw [div_le_iff₀ hpos] at hy
        linarith
      have hr' : X.card ≤ p ^ (ℓ * s * r ^ Fintype.card ι) * fib.card := by exact_mod_cast hr
      exact le_trans hr' (Nat.mul_le_mul_left _ hle)
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨fun _ _ => 0, fun a i z u v _ _ _ => by simp, by simp⟩

end Choose

end RestrictedAPInverse.Mil26F
