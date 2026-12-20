module

public import RestrictedKAP.PIT.GenCoreR1

/-!
# `CoreStmt`: the working list of [G, Theorem 8.2], Step 3

Reference: [G] = `thm14_general.tex`, proof of Theorem 8.2, Step 3 and (11).

Given a list `(Jl, gl, Sl)` (the cleaned system: surviving old forms and new forms, as global
forms), boxes `K ≤ Y` and cutting functionals `μ i` of `K i` in `Y i` (`exists_cut_exact`), the
*working list* on `Y` consists of the generators of `Sl` and of the unaries `μ i (·) t`:
index type `λ ⊕ Σ i, Fin (n i)`, supports `WJ`, forms `Wg`, active set `WS`.

* `wl_lift` : **[G, (11)]**: a form which on `K` lies in the ideal of a sublist `T` lies on `Y` in
  the ideal of `T` and the unaries.
* `wl_down` : an element of the ideal of the working list on `Y` is, on `K`, in the ideal of the
  non-unary part.
* `wl_slope` : **[G, Lemma 3.2(b)]** for the working list: its slopes on `Y` are those of
  `(Jl, gl, Sl)` on `K`.
* `wl_unInd` : the unaries of the working list are independent on `Y`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le)

section WL

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {lam : Type}

/-- Supports of the working list. -/
def WJ (Jl : lam → Finset ι) (n : ι → ℕ) : lam ⊕ (Σ i, Fin (n i)) → Finset ι :=
  Sum.elim Jl (fun q => {q.1})

/-- Forms of the working list. -/
def Wg (gl : lam → (∀ i, G i) → ZMod p) {n : ι → ℕ}
    (μ : ∀ i, G i →ₗ[ZMod p] (Fin (n i) → ZMod p)) :
    lam ⊕ (Σ i, Fin (n i)) → (∀ i, G i) → ZMod p :=
  Sum.elim gl (fun q x => μ q.1 (x q.1) q.2)

/-- Active generators of the working list: those of `T` and all unaries. -/
def WS (T : Finset lam) (n : ι → ℕ) : Finset (lam ⊕ (Σ i, Fin (n i))) :=
  T.disjSum Finset.univ

variable {Jl : lam → Finset ι} {gl : lam → (∀ i, G i) → ZMod p} {Sl T : Finset lam}
  {K Y : Bx p G} {n : ι → ℕ} {μ : ∀ i, G i →ₗ[ZMod p] (Fin (n i) → ZMod p)} {A : Finset ι}

theorem wg_form (hgl : ∀ k ∈ T, IsFormOn p (Jl k) (gl k)) :
    ∀ k ∈ WS T n, IsFormOn p (WJ Jl n k) (Wg gl μ k) := by
  rintro (k | q) hk
  · exact hgl k (Finset.inl_mem_disjSum.1 hk)
  · exact fo_slot q.1 ((LinearMap.proj q.2 : (Fin (n q.1) → ZMod p) →ₗ[ZMod p] ZMod p) ∘ₗ μ q.1)

/-- A combination of the unaries with forms on the other slots lies in the ideal of the working
list. -/
theorem wl_unary (γ : ∀ i, Fin (n i) → (∀ i, G i) → ZMod p)
    (hγ : ∀ i ∈ A, ∀ t, IsFormOn p (A \ {i}) (γ i t)) (Z : Bx p G) :
    (fun x => ∑ i ∈ A, ∑ t, μ i (x i) t * γ i t x) ∈ Idl (WJ Jl n) (Wg gl μ) (WS T n) A Z := by
  refine idl_of_finset (A.sigma fun i => (Finset.univ : Finset (Fin (n i)))) Sum.inr
    (fun q => γ q.1 q.2) (fun q hq => ?_) (fun x _ => ?_)
  · have hi : q.1 ∈ A := (Finset.mem_sigma.1 hq).1
    exact ⟨Finset.inr_mem_disjSum.2 (Finset.mem_univ _), Finset.singleton_subset_iff.2 hi,
      hγ q.1 hi q.2⟩
  · rw [Finset.sum_sigma]
    rfl

variable [∀ i, Fintype (G i)]

/-- **[G, (11)].**  A form on `A` which, on `K`, lies in the ideal of `T`, lies on `Y` in the
ideal of `T` and the unaries. -/
theorem wl_lift (hμY : ∀ i, ∀ y ∈ Y i, μ i y = 0 → y ∈ K i)
    (hgl : ∀ k ∈ T, IsFormOn p (Jl k) (gl k)) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p A f) (h : f ∈ Idl Jl gl T A K) :
    f ∈ Idl (WJ Jl n) (Wg gl μ) (WS T n) A Y := by
  classical
  obtain ⟨β, hβf, hβi, hβe⟩ := idl_form hgl h
  obtain ⟨γ, hγ, hfx⟩ := decomp_box μ Y (fo_sub hf hβf) (fun x hx => by
    have hK : OnS A K x := fun i hi => hμY i _ (hx i hi).1 (hx i hi).2
    rw [hβe x hK, sub_self])
  refine idl_congr (idl_add (idl_reindex (S' := WS T n) (J' := WJ Jl n) (g' := Wg gl μ) Sum.inl
    (fun k hk _ => ⟨Finset.inl_mem_disjSum.2 hk, rfl, rfl⟩) (fun _ => le_rfl) (hβi Y))
    (wl_unary γ hγ Y)) fun x hx => ?_
  have := hfx x hx
  beta_reduce at this ⊢
  rw [← this]; ring

variable [Fintype lam]

open Classical in
/-- An element of the ideal of a sublist `F` of the working list on `Y` is, on `K`, in the ideal
of the non-unary members of `F`. -/
theorem wl_down (hK : ∀ i, K i ≤ Y i) (hμK : ∀ i, ∀ y ∈ K i, μ i y = 0)
    {F : Finset (lam ⊕ (Σ i, Fin (n i)))} {β : (∀ i, G i) → ZMod p}
    (h : β ∈ Idl (WJ Jl n) (Wg gl μ) F A Y) :
    β ∈ Idl Jl gl (Finset.univ.filter fun k => Sum.inl k ∈ F) A K := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine idl_of_finset (Finset.univ.filter fun k => Sum.inl k ∈ F ∧ Jl k ⊆ A) id
    (fun k => ψ (Sum.inl k)) (fun k hk => ?_) (fun x hx => ?_)
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2, hψ (Sum.inl k) h1 h2⟩
  · rw [hα x (hx.mono (Finset.Subset.refl _) hK)]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => Sum.inl k) (fun k hk _ => ?_)
      (fun _ _ _ _ _ _ h => Sum.inl_injective h) (fun b hb hb0 => ?_) (fun _ _ _ => rfl)
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
      rcases b with k | q
      · exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, hb0, rfl⟩
      · exfalso
        apply hb0
        have hi : q.1 ∈ A := Finset.singleton_subset_iff.1 h2
        show μ q.1 (x q.1) q.2 * _ = 0
        rw [hμK q.1 _ (hx q.1 hi)]
        simp

/-- **[G, Lemma 3.2(b)]** for the working list: slope `≥ L` of `(Jl, gl, Sl)` on `K` at `A`,
`|A| ≥ 2`, gives slope `≥ L` of the working list on `Y`. -/
theorem wl_slope (hK : ∀ i, K i ≤ Y i) (hμK : ∀ i, ∀ y ∈ K i, μ i y = 0) (hA : 2 ≤ A.card)
    {L : ℝ} (hsl : Slope Jl gl Sl A K L) : Slope (WJ Jl n) (Wg gl μ) (WS Sl n) A Y L := by
  classical
  intro W hW hpos
  have hinr : ∀ c ∈ W, ∀ q, c (Sum.inr q) = 0 := by
    intro c hc q
    refine hW c hc _ ?_
    rintro ⟨-, h2⟩
    have h3 : ({q.1} : Finset ι) = A := h2
    rw [← h3] at hA
    simp at hA
  set ρ : ((lam ⊕ (Σ i, Fin (n i))) → ZMod p) →ₗ[ZMod p] (lam → ZMod p) :=
    LinearMap.funLeft (ZMod p) (ZMod p) Sum.inl with hρ
  have hρa : ∀ c k, ρ c k = c (Sum.inl k) := fun c k => rfl
  have hinj : Function.Injective (ρ.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    apply Subtype.ext
    funext k
    rcases k with k | q
    · have := congrFun hc k
      exact this
    · exact hinr c.1 c.2 q
  have hfr : finrank (ZMod p) ↥(W.map ρ) = finrank (ZMod p) ↥W := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinj
  obtain ⟨c', hc', hr⟩ := hsl (W.map ρ) (fun c' hc' k hk => by
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hc'
    rw [hρa]
    exact hW c hc _ fun h => hk ⟨Finset.inl_mem_disjSum.1 h.1, h.2⟩) (by rw [hfr]; exact hpos)
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hc'
  refine ⟨c, hc, fun r hrel => ?_⟩
  rw [← hfr]
  apply hr r
  obtain ⟨β, ε, hβ, hε, he⟩ := hrel
  refine ⟨β, ε, idl_mono (fun k hk _ => ?_) (fun _ => le_rfl) (wl_down hK hμK hβ), hε,
    fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hk).2
    exact Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.1 h1, h2⟩
  · rw [← he x (hx.mono (Finset.Subset.refl _) hK)]
    show _ = ∑ k ∈ Sl.disjSum Finset.univ, c k * Wg gl μ k x
    rw [Finset.sum_disjSum]
    have : ∑ q ∈ (Finset.univ : Finset (Σ i, Fin (n i))),
        c (Sum.inr q) * Wg gl μ (Sum.inr q) x = 0 :=
      Finset.sum_eq_zero fun q _ => by rw [hinr c hc q, zero_mul]
    rw [this, add_zero]
    rfl

/-- The unaries of the working list are independent on `Y`. -/
theorem wl_unInd (hsz : ∀ k ∈ Sl, 2 ≤ (Jl k).card)
    (hμs : ∀ i (v : Fin (n i) → ZMod p), ∃ y ∈ Y i, μ i y = v) :
    UnInd (WJ Jl n) (Wg gl μ) (WS Sl n) Y := by
  classical
  intro i c hc h0
  have hinl : ∀ k, c (Sum.inl k) = 0 := by
    intro k
    refine hc _ ?_
    rintro ⟨h1, h2⟩
    have := hsz k (Finset.inl_mem_disjSum.1 h1)
    have h3 : Jl k = {i} := h2
    rw [h3] at this
    simp at this
  have hne : ∀ q : Σ i, Fin (n i), q.1 ≠ i → c (Sum.inr q) = 0 := by
    intro q hq
    refine hc _ ?_
    rintro ⟨-, h2⟩
    have h3 : ({q.1} : Finset ι) = {i} := h2
    exact hq (Finset.singleton_injective h3)
  rintro (k | ⟨i', t⟩)
  · exact hinl k
  by_cases hi : i' = i
  swap
  · exact hne ⟨i', t⟩ hi
  subst hi
  obtain ⟨y, hy, hμy⟩ := hμs i' (Pi.single t 1)
  have hx : OnS {i'} Y (Function.update (0 : ∀ i, G i) i' y) := by
    intro i hi
    obtain rfl := Finset.mem_singleton.1 hi
    simpa using hy
  have h1 := h0 _ hx
  have h2 : ∑ k ∈ WS Sl n, c k * Wg gl μ k (Function.update (0 : ∀ i, G i) i' y) =
      c (Sum.inr ⟨i', t⟩) := by
    show ∑ k ∈ Sl.disjSum Finset.univ, _ = _
    rw [Finset.sum_disjSum]
    have e1 : ∑ k ∈ Sl, c (Sum.inl k) * Wg gl μ (Sum.inl k)
        (Function.update (0 : ∀ i, G i) i' y) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hinl k, zero_mul]
    rw [e1, zero_add, Finset.sum_eq_single (⟨i', t⟩ : Σ i, Fin (n i))]
    · show c _ * μ i' (Function.update (0 : ∀ i, G i) i' y i') t = _
      rw [Function.update_self, hμy]
      simp
    · rintro ⟨i'', t'⟩ - hq
      by_cases hi : i'' = i'
      · subst hi
        show c _ * μ i'' (Function.update (0 : ∀ i, G i) i'' y i'') t' = _
        rw [Function.update_self, hμy]
        have : t' ≠ t := fun h => hq (by rw [h])
        simp [this]
      · rw [hne ⟨i'', t'⟩ hi, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h2] at h1
  exact h1

end WL

end RestrictedKAP.PIT.Gen14
