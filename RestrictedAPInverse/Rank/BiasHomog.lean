module

public import RestrictedAPInverse.Rank.Basic
public import RestrictedAPInverse.Multilinear.Decomposition

/-!
# Lovett's lemma `biasHomog` ([LukaRank] L318-L324)

For a multiaffine form `α = ∑_{I ⊆ [k]} α_I` (multilinear parts `α_I`) the character sum satisfies
`|𝔼 ep(α)| ≤ 𝔼 ep(α_{[k]}) ∈ ℝ_{≥ 0}`.

The proof is the printed sketch, carried out one coordinate at a time (`sbias_update_le`): if `α'` ignores a coordinate
`j` and `β` is additive in it then `|𝔼 ep(α' + β)| ≤ 𝔼 ep(β)`, and the latter is the density of the `x` with
`β(x[j := ·]) ≡ 0`, a nonnegative real. Applying this to the coordinates of `[k]` in turn replaces `α` by
`∑_{I ⊇ K} α_I` for growing `K`, ending with `α_{[k]}`.

The statement is proved on a *slab* `slab J a` (points agreeing with `a` outside `J`, standing for `G_J`), because the
`nonzeroConn` induction applies it to sub-products; `biasHomog` is the case `J = univ`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The average `𝔼_{x ∈ G_J} e_p(f x)`, over the slab `slab J a` (the sub-product `G_J` with the other coordinates
fixed to `a`). For `J = univ` it is `bias p f` (`sbias_univ`). -/
def sbias (p : ℕ) (J : Finset ι) (a : ∀ i, G i) (f : (∀ i, G i) → ZMod p) : ℂ :=
  𝔼 x ∈ slab J a, ep p (f x)

lemma sbias_univ (a : ∀ i, G i) (f : (∀ i, G i) → ZMod p) : sbias p Finset.univ a f = bias p f := by
  simp [sbias, bias, slab_univ]

lemma sbias_eq_sum_div (J : Finset ι) (a : ∀ i, G i) (f : (∀ i, G i) → ZMod p) :
    sbias p J a f = (∑ x ∈ slab J a, ep p (f x)) / ((slab J a).card : ℂ) := by
  unfold sbias
  rw [Finset.expect_eq_sum_div_card]

omit [Fact p.Prime] in
lemma card_slab_pos (J : Finset ι) (a : ∀ i, G i) : 0 < (slab J a).card :=
  Finset.card_pos.2 (slab_nonempty J a)

/-- The coordinate sum of `e_p(α' + β)` over `slab J a`, with `j ∈ J`, `α'` ignoring `j`, `β` additive in `j`. -/
lemma sum_ep_slab_split {J : Finset ι} (a : ∀ i, G i) {j : ι} (hj : j ∈ J) (α' β : (∀ i, G i) → ZMod p)
    (hα' : ∀ x a, α' (Function.update x j a) = α' x)
    (hβ : ∀ x a b, β (Function.update x j (a + b)) = β (Function.update x j a) + β (Function.update x j b)) :
    ∑ x ∈ slab J a, ep p (α' x + β x) =
      ∑ x' ∈ slab (J.erase j) a, ep p (α' x') *
        (if ∀ t, β (Function.update x' j t) = 0 then (Fintype.card (G j) : ℂ) else 0) := by
  rw [sum_slab_split a hj (fun x => ep p (α' x + β x))]
  exact Finset.sum_congr rfl fun x' _ => sum_ep_update j α' β hα' hβ x'

/-- One coordinate step: `|𝔼 ep(α' + β)| ≤ 𝔼 ep(β) ∈ ℝ_{≥ 0}`. -/
lemma sbias_update_le {J : Finset ι} (a : ∀ i, G i) {j : ι} (hj : j ∈ J) (α' β : (∀ i, G i) → ZMod p)
    (hα' : ∀ x a, α' (Function.update x j a) = α' x)
    (hβ : ∀ x a b, β (Function.update x j (a + b)) = β (Function.update x j a) + β (Function.update x j b)) :
    ‖sbias p J a (fun x => α' x + β x)‖ ≤ (sbias p J a β).re ∧ (sbias p J a β).im = 0 ∧
      0 ≤ (sbias p J a β).re := by
  classical
  set c : ∀ x' : (∀ i, G i), ℝ := fun x' =>
    if ∀ t, β (Function.update x' j t) = 0 then (Fintype.card (G j) : ℝ) else 0 with hc
  have hc0 : ∀ x', 0 ≤ c x' := fun x' => by
    by_cases h : ∀ t, β (Function.update x' j t) = 0 <;> simp [hc, h]
  have hcC : ∀ x', ((if ∀ t, β (Function.update x' j t) = 0 then (Fintype.card (G j) : ℂ) else 0)) =
      (c x' : ℂ) := fun x' => by
    by_cases h : ∀ t, β (Function.update x' j t) = 0 <;> simp [hc, h]
  set N : ℝ := ((slab J a).card : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast card_slab_pos J a
  have hsum := sum_ep_slab_split a hj α' β hα' hβ
  have hsum0 := sum_ep_slab_split a hj (fun _ => 0) β (fun _ _ => rfl) hβ
  simp only [ep_zero, one_mul, zero_add] at hsum0
  simp only [hcC] at hsum hsum0
  have hre : (sbias p J a β) = ((∑ x' ∈ slab (J.erase j) a, c x') / N : ℝ) := by
    have : ∑ x ∈ slab J a, ep p (β x) = ((∑ x' ∈ slab (J.erase j) a, c x' : ℝ) : ℂ) := by
      rw [hsum0]; push_cast; rfl
    rw [sbias_eq_sum_div, this, Complex.ofReal_div, hN, Complex.ofReal_natCast]
  have hre' : (sbias p J a β).re = (∑ x' ∈ slab (J.erase j) a, c x') / N := by
    rw [hre]; simp
  have hnn : 0 ≤ (∑ x' ∈ slab (J.erase j) a, c x') / N :=
    div_nonneg (Finset.sum_nonneg fun x' _ => hc0 x') hNpos.le
  refine ⟨?_, by rw [hre]; simp, by rw [hre']; exact hnn⟩
  rw [hre']
  have hnorm : ‖(∑ x' ∈ slab (J.erase j) a, ep p (α' x') * (c x' : ℂ)) / ((slab J a).card : ℂ)‖ =
      ‖∑ x' ∈ slab (J.erase j) a, ep p (α' x') * (c x' : ℂ)‖ / N := by
    rw [norm_div]
    congr 1
    rw [hN]; simp
  have : sbias p J a (fun x => α' x + β x) =
      (∑ x' ∈ slab (J.erase j) a, ep p (α' x') * (c x' : ℂ)) / ((slab J a).card : ℂ) := by
    rw [sbias_eq_sum_div]; beta_reduce; rw [hsum]
  rw [this, hnorm]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun x' _ => ?_
  rw [norm_mul, norm_ep, one_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 x')]

lemma norm_eq_re_of_im_eq_zero {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) : ‖z‖ = z.re := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by simpa using hre)]
  simp

/-- **`biasHomog` on a slab.** The multilinear parts `α_I` (`I ⊆ J`) of a multiaffine form on `G_J`: for nonempty `J`,
`|𝔼 ep(∑_I α_I)| ≤ 𝔼 ep(α_J)`, and `𝔼 ep(α_J)` is a nonnegative real. -/
theorem sbias_le_top (J : Finset ι) (a : ∀ i, G i) (αI : Finset ι → (∀ i, G i) → ZMod p) (hJ : J.Nonempty)
    (hform : ∀ I ∈ J.powerset, IsFormOn p I (αI I)) :
    ‖sbias p J a (fun x => ∑ I ∈ J.powerset, αI I x)‖ ≤ (sbias p J a (αI J)).re ∧
      (sbias p J a (αI J)).im = 0 ∧ 0 ≤ (sbias p J a (αI J)).re := by
  classical
  -- the partial sums `α^K = ∑_{I ⊇ K} α_I`
  let αK : Finset ι → (∀ i, G i) → ZMod p := fun K x => ∑ I ∈ J.powerset.filter (fun I => K ⊆ I), αI I x
  have key : ∀ K : Finset ι, K ⊆ J →
      ‖sbias p J a (fun x => ∑ I ∈ J.powerset, αI I x)‖ ≤ ‖sbias p J a (αK K)‖ := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _
      have : αK ∅ = fun x => ∑ I ∈ J.powerset, αI I x := by
        funext x; simp [αK]
      rw [this]
    | insert j K hjK ih =>
      intro hsub
      have hjJ : j ∈ J := hsub (mem_insert_self j K)
      have hKJ : K ⊆ J := (subset_insert j K).trans hsub
      refine (ih hKJ).trans ?_
      -- split α^K = α' + α^{K ∪ {j}}
      let α' : (∀ i, G i) → ZMod p := fun x => ∑ I ∈ J.powerset.filter (fun I => K ⊆ I ∧ j ∉ I), αI I x
      have hsplit : αK K = fun x => α' x + αK (insert j K) x := by
        funext x
        simp only [αK, α']
        have : J.powerset.filter (fun I => K ⊆ I) =
            (J.powerset.filter (fun I => K ⊆ I ∧ j ∉ I)) ∪ (J.powerset.filter (fun I => insert j K ⊆ I)) := by
          ext I
          simp only [mem_filter, mem_union, mem_powerset, insert_subset_iff]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hj : j ∈ I
            · exact Or.inr ⟨h1, hj, h2⟩
            · exact Or.inl ⟨h1, h2, hj⟩
          · rintro (⟨h1, h2, _⟩ | ⟨h1, _, h3⟩)
            · exact ⟨h1, h2⟩
            · exact ⟨h1, h3⟩
        rw [this, Finset.sum_union]
        rw [Finset.disjoint_left]
        intro I h1 h2
        simp only [mem_filter, insert_subset_iff] at h1 h2
        exact h1.2.2 h2.2.1
      have hα' : ∀ x a, α' (Function.update x j a) = α' x := by
        intro x a'
        simp only [α']
        refine Finset.sum_congr rfl fun I hI => ?_
        simp only [mem_filter, mem_powerset] at hI
        exact isFormOn_update_notMem (hform I (mem_powerset.2 hI.1)) hI.2.2 x a'
      have hβ : ∀ x a b, αK (insert j K) (Function.update x j (a + b)) =
          αK (insert j K) (Function.update x j a) + αK (insert j K) (Function.update x j b) := by
        intro x a' b
        simp only [αK]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I hI => ?_
        simp only [mem_filter, mem_powerset, insert_subset_iff] at hI
        exact isFormOn_additive (hform I (mem_powerset.2 hI.1)) hI.2.1 x a' b
      have := (sbias_update_le a hjJ α' (αK (insert j K)) hα' hβ)
      rw [hsplit]
      have h2 := this.1
      rw [norm_eq_re_of_im_eq_zero this.2.1 this.2.2]
      exact h2
  obtain ⟨j₀, hj₀⟩ := hJ
  have hform' := hform J (mem_powerset.2 subset_rfl)
  have hα0 : ∀ x a, (fun _ : (∀ i, G i) => (0 : ZMod p)) (Function.update x j₀ a) =
      (fun _ : (∀ i, G i) => (0 : ZMod p)) x := fun _ _ => rfl
  have h0 := sbias_update_le a hj₀ (fun _ => 0) (αI J) hα0 (isFormOn_additive hform' hj₀)
  have hJK : αK J = αI J := by
    funext x
    have : J.powerset.filter (fun I => J ⊆ I) = {J} := by
      ext I
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Subset.antisymm h1 h2
      · rintro rfl; exact ⟨subset_rfl, subset_rfl⟩
    simp [αK, this]
  refine ⟨?_, h0.2.1, h0.2.2⟩
  have := key J subset_rfl
  rw [hJK] at this
  rw [norm_eq_re_of_im_eq_zero h0.2.1 h0.2.2] at this
  exact this

/-- **LukaRank.biasHomog** (Lovett; arXiv:1902.09830v2/main.tex L318-L319, proof sketch L321-L324). Let `α : G_{[k]} → F_p`
be a multiaffine form with multilinear parts `α_I` (`IsFormOn p I (α_I)`, `α = ∑_{I ⊆ [k]} α_I`; `I = ∅` is the
constant part, not necessarily zero). Then `|𝔼 ep(α)| ≤ 𝔼 ep(α_{[k]})` and the right side is a nonnegative real.
`ep` is the nontrivial character `χ`. The index type is nonempty (`k ≥ 1`; for `k = 0` the right side is the
complex number `ep(α_∅)`). The multiaffinity hypothesis follows from the decomposition and is kept as in the source. -/
theorem biasHomog [Nonempty ι] (α : (∀ i, G i) → ZMod p) (_hα : IsMultiaffine α)
    (αI : Finset ι → (∀ i, G i) → ZMod p) (hform : ∀ I, IsFormOn p I (αI I))
    (hdec : ∀ x, α x = ∑ I, αI I x) :
    ∃ b : ℝ, 0 ≤ b ∧ bias p (αI Finset.univ) = b ∧ ‖bias p α‖ ≤ b := by
  classical
  have h := sbias_le_top (Finset.univ : Finset ι) (0 : ∀ i, G i) αI Finset.univ_nonempty
    (fun I _ => hform I)
  rw [Finset.powerset_univ] at h
  have hα : α = fun x => ∑ I : Finset ι, αI I x := funext hdec
  rw [sbias_univ, sbias_univ] at h
  refine ⟨(bias p (αI Finset.univ)).re, h.2.2, ?_, by rw [hα]; exact h.1⟩
  exact Complex.ext (by simp) (by simpa using h.2.1)

/-- **LukaRank.biasHomog** for a bare multiaffine form (arXiv:1902.09830v2/main.tex L318-L319): the top multilinear part is the
explicit term `α_{[k]}(x) = ∑_{S ⊆ ι} (-1)^{|ι∖S|} α(x_S, 0_{S^c})` (`multilinPart α univ`), and
`|𝔼 ep(α)| ≤ 𝔼 ep(α_{[k]}) ∈ ℝ_{≥ 0}`. -/
theorem biasHomog_of_isMultiaffine [Nonempty ι] (α : (∀ i, G i) → ZMod p) (hα : IsMultiaffine α) :
    ∃ b : ℝ, 0 ≤ b ∧ bias p (multilinPart α Finset.univ) = b ∧ ‖bias p α‖ ≤ b :=
  biasHomog α hα (multilinPart α) (fun I => isFormOn_multilinPart hα I)
    (fun x => (sum_multilinPart α x).symm)

end RestrictedAPInverse.Rank
