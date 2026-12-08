module

public import RestrictedAPInverse.Mil26F.BiasedSystemMainOpt
public import RestrictedAPInverse.Mil26F.BiasedSystemMainML
public import RestrictedAPInverse.Mil26E.StrFmultTransport

/-!
# [Mil26] §6: application of the induction hypothesis in `biasedsystemmm`

Application of the induction hypothesis in `biasedsystemmm` ([Mil26] L1484-L1486): `biased_apply_induction`. Theorem 4 for `k` variables
is the explicit premise `GM.StrFmultStmt p k` (transported to the index type `Option {j // j ≠ i₀}` by `Mil26E.strOn_of_stmt`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Ind

lemma multilinPart_comb {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    {H : Type} [AddCommGroup H] (α β γ : (∀ i, G i) → H) (I : Finset ι) (w : ∀ i, G i) :
    multilinPart (fun v => α v + β v - γ v) I w = multilinPart α I w + multilinPart β I w - multilinPart γ I w := by
  unfold multilinPart
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

open Classical in
/-- **The application of the induction hypothesis in `biasedsystemmm`** ([Mil26] L1484-L1486). Theorem 4 for `k` variables is the premise `hIH`
(`GM.StrFmultStmt p k`), with constants `C, A`. Let `Y ⊆ X × G_{[k-1]}` with `|Y| ≥ δ |G_{[0,k-1]}|` on which the dot-product
map `A` (`dotOpt i₀ f`) is a Freiman multihomomorphism (`i₀` the distinguished coordinate `G_k`, `k = |ι|`). Then, with
`q = qpLower C A δ`, there are maps `M x : G_{[k-1]} → G_k^*` (`x ∈ G_0`), additive in each coordinate of `G_{[k-1]}` and
affine in `x` (`M(x + a) = M x + M a - M 0`), and a set `X' ⊆ X` with `|X'| ≥ (q/2)|G_0|` such that for each `x ∈ X'`,
`A(x, w) = M x w` for at least `(q/2)^{2^{k-1}} |G_{[k-1]}|` points `w`. Here `M x` is the multilinear part of the restriction
`Ψ(x, ·)` of the global multiaffine map `Ψ` given by Theorem 4 ("we may assume `Ψ` is multilinear in the coordinates `G_{[k-1]}`",
L1485-L1486). -/
theorem biased_apply_induction (p : ℕ) [Fact p.Prime] (k : ℕ) (hIH : GM.StrFmultStmt p k) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        (ι : Type) [DecidableEq ι] [Fintype ι] (G : ι → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (_ : Fintype.card ι = k) (i₀ : ι) (X : Finset G₀) (f : G₀ → (∀ i, G i) → ZMod p)
        (_ : ∀ x ∈ X, IsFormOn p Finset.univ (f x)) (δ : ℝ), 0 < δ →
        ∀ Y : Finset (G₀ × PP G i₀), (∀ y ∈ Y, y.1 ∈ X) →
          δ * ((Fintype.card G₀ : ℝ) * Fintype.card (PP G i₀)) ≤ Y.card →
          IsFreimanMultihom ((Y.map (optEquiv i₀ G₀ G).symm.toEmbedding : Finset (∀ o, GO i₀ G₀ G o)) :
            Set (∀ o, GO i₀ G₀ G o)) (dotOpt i₀ f) →
          ∃ M : G₀ → PP G i₀ → Module.Dual (ZMod p) (G i₀),
            (∀ (x : G₀) (w : PP G i₀) (j : {j : ι // j ≠ i₀}) (a b : G j.1),
              M x (Function.update w j (a + b)) = M x (Function.update w j a) + M x (Function.update w j b)) ∧
            (∀ (x a : G₀) (w : PP G i₀), M (x + a) w = M x w + M a w - M 0 w) ∧
            ∃ X' : Finset G₀, (∀ x ∈ X', x ∈ X) ∧
              qpLower C A δ / 2 * (Fintype.card G₀ : ℝ) ≤ X'.card ∧
              ∀ x ∈ X', (qpLower C A δ / 2) ^ 2 ^ (k - 1) * (Fintype.card (PP G i₀) : ℝ) ≤
                ((Finset.univ.filter fun w : PP G i₀ => dotMap i₀ f x w = M x w).card : ℝ) := by
  obtain ⟨C, A, hC, hA, hStr⟩ := Mil26E.strOn_of_stmt hIH
  refine ⟨C, A, hC, hA, ?_⟩
  intro G₀ _ _ _ ι _ _ G _ _ _ hι i₀ X f hf δ hδ Y hYX hYcard hFre
  let _ : Fintype (Module.Dual (ZMod p) (G i₀)) := dualFintype (G i₀)
  have hJ : Fintype.card {j : ι // j ≠ i₀} = k - 1 := by
    rw [← hι]; simp [Fintype.card_subtype_compl]
  have hk1 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  have hcardO : Fintype.card (Option {j : ι // j ≠ i₀}) = k := by
    rw [Fintype.card_option, hJ]; omega
  have hNO : Fintype.card (∀ o, GO i₀ G₀ G o) = Fintype.card G₀ * Fintype.card (PP G i₀) := by
    rw [Fintype.card_congr (optEquiv i₀ G₀ G), Fintype.card_prod]
  set S : Finset (∀ o, GO i₀ G₀ G o) := Y.map (optEquiv i₀ G₀ G).symm.toEmbedding with hS
  have hScard : δ * (Fintype.card (∀ o, GO i₀ G₀ G o) : ℝ) ≤ S.card := by
    rw [hS, Finset.card_map, hNO]; push_cast; exact hYcard
  obtain ⟨Φ, hΦ, hcnt⟩ := hStr (Option {j : ι // j ≠ i₀}) hcardO (GO i₀ G₀ G) (Module.Dual (ZMod p) (G i₀)) S δ hδ
    hScard (dotOpt i₀ f) hFre
  set q : ℝ := qpLower C A δ with hq
  have hqpos : 0 < q := qpLower_pos _ _ _
  -- the global map in the coordinates `(x, w)`
  set Ψ : G₀ → PP G i₀ → Module.Dual (ZMod p) (G i₀) := fun x w => Φ ((optEquiv i₀ G₀ G).symm (x, w)) with hΨ
  have hΨw : ∀ x, IsMultiaffine (G := fun j : {j : ι // j ≠ i₀} => G j.1) (Ψ x) := by
    intro x j w a b c
    simp only [hΨ]
    rw [optEquiv_symm_update_some i₀ x w j (a + b - c), optEquiv_symm_update_some i₀ x w j a,
      optEquiv_symm_update_some i₀ x w j b, optEquiv_symm_update_some i₀ x w j c]
    exact hΦ (some j) _ a b c
  have hΨx : ∀ x a w, Ψ (x + a) w = Ψ x w + Ψ a w - Ψ 0 w := by
    intro x a w
    have h := hΦ none ((optEquiv i₀ G₀ G).symm (0, w)) x a 0
    simp only [sub_zero] at h
    rw [← optEquiv_symm_update_none i₀ 0 0 w] at h
    simp only [hΨ]
    rw [optEquiv_symm_update_none i₀ 0 (x + a) w, optEquiv_symm_update_none i₀ 0 x w,
      optEquiv_symm_update_none i₀ 0 a w]
    exact h
  -- agreement set
  set Y' : Finset (G₀ × PP G i₀) := Y.filter fun y => dotMap i₀ f y.1 y.2 = Ψ y.1 y.2 with hY'
  have hY'card : q * ((Fintype.card G₀ : ℝ) * Fintype.card (PP G i₀)) ≤ Y'.card := by
    have h1 : ((S.filter fun u => dotOpt i₀ f u = Φ u).card : ℝ) ≤ Y'.card := by
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (optEquiv i₀ G₀ G) ?_ (optEquiv i₀ G₀ G).injective.injOn)
      intro u hu
      have hu' := Finset.mem_filter.1 hu
      have hmem : optEquiv i₀ G₀ G u ∈ Y := (mem_optSet i₀).1 hu'.1
      simp only [Finset.mem_coe, hY', Finset.mem_filter]
      refine ⟨hmem, ?_⟩
      have h2 : dotMap i₀ f (optEquiv i₀ G₀ G u).1 (optEquiv i₀ G₀ G u).2 = Φ u := hu'.2
      rw [h2, hΨ]
      simp
    have := le_trans hcnt h1
    rw [hNO] at this
    push_cast at this
    exact this
  have hq1 : q ≤ 1 := by
    have h1 : (Y'.card : ℝ) ≤ (Fintype.card G₀ : ℝ) * Fintype.card (PP G i₀) := by
      have : Y'.card ≤ Fintype.card (G₀ × PP G i₀) := Finset.card_le_univ _
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    have h2 : (0 : ℝ) < (Fintype.card G₀ : ℝ) * Fintype.card (PP G i₀) := by
      have a1 : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
      have a2 : (0 : ℝ) < Fintype.card (PP G i₀) := by exact_mod_cast Fintype.card_pos
      positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  have hpop := exists_popular_fst Y' q hqpos.le hq1 hY'card
  have hNP : (0 : ℝ) < Fintype.card (PP G i₀) := by exact_mod_cast Fintype.card_pos
  set X' : Finset G₀ := Finset.univ.filter fun x : G₀ =>
    q / 2 * (Fintype.card (PP G i₀) : ℝ) ≤ ((Y'.filter fun r => r.1 = x).card : ℝ) with hX'
  -- the fibre `{w | (x, w) ∈ Y'}`
  have hfib : ∀ x ∈ X', q / 2 * (Fintype.card (PP G i₀) : ℝ) ≤
      ((Finset.univ.filter fun w : PP G i₀ => (x, w) ∈ Y').card : ℝ) := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    refine le_trans hx' (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun r => r.2) ?_ ?_))
    · intro r hr
      have hr' := Finset.mem_filter.1 hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have : (x, r.2) = r := Prod.ext hr'.2.symm rfl
      rw [this]; exact hr'.1
    · intro r hr r' hr' h
      exact Prod.ext ((Finset.mem_filter.1 hr).2.trans (Finset.mem_filter.1 hr').2.symm) h
  have hXsub : ∀ x ∈ X', x ∈ X := by
    intro x hx
    have h1 := hfib x hx
    have h2 : (0 : ℝ) < ((Finset.univ.filter fun w : PP G i₀ => (x, w) ∈ Y').card : ℝ) :=
      lt_of_lt_of_le (by positivity) h1
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by exact_mod_cast h2)
    exact hYX _ (Finset.mem_filter.1 (Finset.mem_filter.1 hw).2).1
  refine ⟨fun x => multilinPart (Ψ x) Finset.univ, ?_, ?_, X', hXsub, ?_, ?_⟩
  · intro x w j a b
    exact multilinPart_add (hΨw x) (Finset.mem_univ j) w a b
  · intro x a w
    have : Ψ (x + a) = fun v => Ψ x v + Ψ a v - Ψ 0 v := funext (hΨx x a)
    show multilinPart (Ψ (x + a)) Finset.univ w = _
    rw [this]
    exact multilinPart_comb _ _ _ _ w
  · exact hpop
  · intro x hx
    have hxX := hXsub x hx
    have hagree := agree_multilinear (ι := {j : ι // j ≠ i₀}) (G := fun j => G j.1)
      (B := dotMap i₀ f x) (Ψ := Ψ x)
      (fun j w a b => dotMap_add_coord i₀ (hf x hxX) w j a b) (hΨw x)
      (Finset.univ.filter fun w : PP G i₀ => (x, w) ∈ Y')
      (fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).2).2) (q / 2) (by positivity) (hfib x hx)
    rw [hJ] at hagree
    exact hagree

end Ind

end RestrictedAPInverse.Mil26F
