module

public import RestrictedKAP.PIT.Thm14S5OutN

/-!
# (S5) at arity four, §5 and §6 of `Thm14S5.lean`: the output `Out4` and the assembly

* `yBox_le_of_genLE`, `cdim_yBox_le`: the box of the unaries of a list `𝔏'` which dominates `𝔏₀`
  and is dominated by `𝔏₀ ∪ 𝒩` has codimension at most the number of the unaries of `𝒩` in the
  box of `𝔏₀`.
* `exists_out4`: **the output** (§5).  From the terminal data of the stages for one transcript (a
  list `𝔏'` of proper factors dominating the strong list `𝔏₀`, a box `X_f ≤ yBox 𝔏'`, and for
  every good label `h` a box `N h` and the identity `T h = E + Φ` on `N h ⊓ X_f` with `E` of
  partition rank `≤ m h` and `Φ` in the ideal of `𝔏'`) an `Out4 J₀ φ₀ T` with `Yf = X_f`, the
  same `N`, `m`, `good`, and
  `fcd (yBox 𝔏₀) Yf + k ≤ 4 (wlen ω 𝔏' - wlen ω 𝔏₀) + fcd (yBox 𝔏') X_f` (Lemma N).
* `Fin4S`: the terminal state for one transcript, as a structure; `Fin4S.out`.
* `StageF p L₀ ω C_w C_x N₁`: the statement of the items 1-4 of §8 of `Thm14S5.lean` (the nine
  shifts, (S4), the ledger between the stages), with the decoder: a decoder from the transcript
  to terminal states, with weight `≤ wlen ω 𝔏₀ + C_w R₀`, `fcd (yBox 𝔏') X_f ≤ C_x R₀` and mean
  cost `≤ R₀ / 4`.  This is a *definition* (a named hypothesis), it is not proved.
* `stageS_of_stageF`: `StageF p L₀ ω C_w C_x N₁ → StageS p L₀ (4 C_w + C_x) N₁` for `ω ≥ 1`,
  `L₀ ≥ 12 ω²` (§6: the decoder of `StageS` is the decoder of `StageF` followed by
  `Fin4S.out`, which depends on the terminal state only).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Ledger (idl gens GenLE gen_mem idl_mono mul_mem_idl
  idl_le_of_genLE)
open RestrictedKAP.PIT.RanSteps.High (wlen)
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_anti cdim_inf_self' cdim_ker cdim_chain
  slotLin slotLin_eq)

section Box

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ m' : ℕ}
  {J₀ : Fin m₀ → Finset (Fin 4)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}
  {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

/-- The generators of a list on `{u}` vanish on the box of its unaries. -/
theorem unary_vanish (hP : ProperFactors p J₀ φ₀) {u : Fin 4} {x : ∀ i, G i}
    (hx : x u ∈ yBox J₀ φ₀ u) :
    ∀ g ∈ gens J₀ φ₀, g.1 ⊆ {u} → g.2 x = 0 := by
  rintro g ⟨j, rfl⟩ hg
  exact yBox_spec hP (((hP j).1.subset_singleton_iff).1 hg) hx

/-- A slot vector lies in the box of the unaries if the unaries of that slot vanish at a point
with that slot. -/
theorem mem_yBox_of (hP : ProperFactors p J₀ φ₀) {u : Fin 4} {x : ∀ i, G i}
    (h : ∀ j, J₀ j = {u} → φ₀ j x = 0) : x u ∈ yBox J₀ φ₀ u := by
  show unMap J₀ φ₀ u (x u) = 0
  funext j
  rw [unMap_apply hP u x j]
  split_ifs with hj
  · exact h j hj
  · rfl

/-- A list which dominates `𝔏₀` has a smaller box of unaries. -/
theorem yBox_le_of_genLE (hP₀ : ProperFactors p J₀ φ₀) (hP' : ProperFactors p J' φ')
    (hle : GenLE p (gens J₀ φ₀) (gens J' φ')) (u : Fin 4) :
    yBox J' φ' u ≤ yBox J₀ φ₀ u := by
  intro y hy
  have e : (Function.update (0 : ∀ i, G i) u y) u = y := Function.update_self _ _ _
  have hx : (Function.update (0 : ∀ i, G i) u y) u ∈ yBox J' φ' u := by rw [e]; exact hy
  rw [← e]
  refine mem_yBox_of hP₀ (fun j hj => ?_)
  have h1 : φ₀ j ∈ idl p (gens J' φ') (J₀ j) := hle (J₀ j, φ₀ j) ⟨j, rfl⟩
  rw [hj] at h1
  exact idl_vanish (unary_vanish hP' hx) h1

/-- If `𝔏'` is dominated by `𝔏₀ ∪ 𝒩`, the box of the unaries of `𝔏'` has codimension at most
the number of the unaries of `𝒩` (of that slot) in the box of the unaries of `𝔏₀`. -/
theorem cdim_yBox_le (hP₀ : ProperFactors p J₀ φ₀) (hP' : ProperFactors p J' φ')
    (𝒩 : Finset (Fin m'))
    (hN : GenLE p (gens J' φ') (gens J₀ φ₀ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m'))))
    (u : Fin 4) :
    cdim (yBox J₀ φ₀ u) (yBox J' φ' u) ≤ (𝒩.filter (fun k => J' k = {u})).card := by
  classical
  let μ : G u →ₗ[ZMod p] ({k // k ∈ 𝒩.filter (fun k => J' k = {u})} → ZMod p) :=
    LinearMap.pi fun k => slotLin (φ' k.1) u
  have hsub : yBox J₀ φ₀ u ⊓ LinearMap.ker μ ≤ yBox J' φ' u := by
    rintro y ⟨hy, hμ⟩
    have e : (Function.update (0 : ∀ i, G i) u y) u = y := Function.update_self _ _ _
    have hx : (Function.update (0 : ∀ i, G i) u y) u ∈ yBox J₀ φ₀ u := by rw [e]; exact hy
    rw [← e]
    refine mem_yBox_of hP' (fun k hk => ?_)
    have h1 : φ' k ∈ idl p _ (J' k) := hN (J' k, φ' k) ⟨k, rfl⟩
    rw [hk] at h1
    refine idl_vanish (fun g hg hgu => ?_) h1
    rcases hg with hg | ⟨k', hk', rfl⟩
    · exact unary_vanish hP₀ hx g hg hgu
    · have hk'u : J' k' = {u} := ((hP' k').1.subset_singleton_iff).1 hgu
      have h2 : slotLin (φ' k') u ((Function.update (0 : ∀ i, G i) u y) u) =
          φ' k' (Function.update (0 : ∀ i, G i) u y) :=
        slotLin_eq (hk'u ▸ (hP' k').2.2) _
      rw [e] at h2
      show φ' k' (Function.update (0 : ∀ i, G i) u y) = 0
      rw [← h2]
      have h3 : μ y = 0 := hμ
      exact congrFun h3 ⟨k', Finset.mem_filter.2 ⟨Finset.mem_coe.1 hk', hk'u⟩⟩
  have h1 := cdim_anti (yBox J₀ φ₀ u) hsub
  rw [cdim_inf_self', cdim_ker] at h1
  have h2 := Submodule.finrank_le ((yBox J₀ φ₀ u).map μ)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
  exact h1.trans h2

end Box

section Out

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ m' : ℕ}
  {J₀ : Fin m₀ → Finset (Fin 4)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}
  {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}
  {Λ : Type} [AddCommGroup Λ]

/-- **The output of the stages** (§5 of `Thm14S5.lean`).  `𝔏₀` strong at `L₀ ≥ 12 ω²`, `ω ≥ 1`;
`𝔏'` a list of proper factors which dominates `𝔏₀`; `X_f ≤ yBox 𝔏'`; for every good label `h`,
`T h = E + Φ` on `N h ⊓ X_f` with `E` of partition rank `≤ m h` and `Φ` in the ideal of `𝔏'`.
Then there is an `Out4 J₀ φ₀ T` with `Yf = X_f`, the same `N`, `m`, `good`, and
`fcd (yBox 𝔏₀) Yf + k ≤ 4 (wlen ω 𝔏' - wlen ω 𝔏₀) + fcd (yBox 𝔏') X_f`. -/
theorem exists_out4 {T : Λ → (∀ i, G i) → ZMod p} {L₀ ω : ℝ} (hω : 1 ≤ ω)
    (hL : 12 * ω ^ 2 ≤ L₀) (hs : StrongList p L₀ J₀ φ₀) (hP' : ProperFactors p J' φ')
    (hle : GenLE p (gens J₀ φ₀) (gens J' φ'))
    (Xf : ∀ i, Submodule (ZMod p) (G i)) (hXf : ∀ i, Xf i ≤ yBox J' φ' i)
    (N : Λ → ∀ i, Submodule (ZMod p) (G i)) (m : Λ → ℕ) (good : Λ → Prop)
    (hrow : ∀ h, good h → ∃ E Φ : (∀ i, G i) → ZMod p,
      CommonFactors.PartitionRankOnLE p Finset.univ E (m h) ∧ InIdealOf p J' φ' Φ ∧
      ∀ x : ∀ i, G i, (∀ i, x i ∈ N h i) → (∀ i, x i ∈ Xf i) → T h x = E x + Φ x) :
    ∃ O : Out4 J₀ φ₀ T, O.Yf = Xf ∧ O.N = N ∧ O.m = m ∧ O.good = good ∧
      ((fcd (yBox J₀ φ₀) O.Yf + O.k : ℕ) : ℝ) ≤
        4 * (wlen ω J' - wlen ω J₀) + (fcd (yBox J' φ') Xf : ℝ) := by
  classical
  have hP₀ := hs.1
  obtain ⟨𝒩, hcard, hN⟩ := lemmaN (W := wlen ω J' - wlen ω J₀) hω hL hs hP' hle (by linarith)
  let e : {k // k ∈ 𝒩} ≃ Fin 𝒩.card := 𝒩.equivFin
  let f : Fin m₀ ⊕ Fin 𝒩.card → Finset (Fin 4) × ((∀ i, G i) → ZMod p) :=
    Sum.elim (fun j => (J₀ j, φ₀ j)) (fun q => (J' (e.symm q).1, φ' (e.symm q).1))
  have hsub : gens J₀ φ₀ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m')) ⊆ Set.range f := by
    rintro g (⟨j, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨Sum.inl j, rfl⟩
    · refine ⟨Sum.inr (e ⟨k, Finset.mem_coe.1 hk⟩), ?_⟩
      show (J' (e.symm (e ⟨k, _⟩)).1, φ' (e.symm (e ⟨k, _⟩)).1) = _
      rw [Equiv.symm_apply_apply]
  have hvan : ∀ h, good h → ∃ (E : (∀ i, G i) → ZMod p) (ψo : Fin m₀ → (∀ i, G i) → ZMod p)
      (ψn : Fin 𝒩.card → (∀ i, G i) → ZMod p),
      CommonFactors.PartitionRankOnLE p Finset.univ E (m h) ∧
      (∀ j, IsFormOn p (J₀ j)ᶜ (ψo j)) ∧
      (∀ q, IsFormOn p (J' (e.symm q).1)ᶜ (ψn q)) ∧
      ∀ x : ∀ i, G i, (∀ i, x i ∈ N h i) → (∀ i, x i ∈ Xf i) →
        T h x = E x + ∑ j, φ₀ j x * ψo j x + ∑ q, φ' (e.symm q).1 x * ψn q x := by
    intro h hg
    obtain ⟨E, Φ, hE, ⟨ψ, hψ, hΦ⟩, heq⟩ := hrow h hg
    have hmem : Φ ∈ idl p (Set.range f) Finset.univ := by
      have e1 : Φ = ∑ k, fun x => φ' k x * ψ k x := by
        funext x
        rw [hΦ x, Finset.sum_apply]
      rw [e1]
      refine Submodule.sum_mem _ fun k _ => ?_
      refine idl_mono hsub _ (mul_mem_idl (Finset.subset_univ (J' k))
        (hN (J' k, φ' k) ⟨k, rfl⟩) ?_)
      rw [← Finset.compl_eq_univ_sdiff]
      exact hψ k
    obtain ⟨ψ', hψ', heq'⟩ := idl_indexed f hmem
    refine ⟨E, fun j => ψ' (Sum.inl j), fun q => ψ' (Sum.inr q), hE, fun j => ?_, fun q => ?_,
      fun x hxN hxY => ?_⟩
    · rw [Finset.compl_eq_univ_sdiff]
      exact hψ' (Sum.inl j)
    · rw [Finset.compl_eq_univ_sdiff]
      exact hψ' (Sum.inr q)
    · rw [heq x hxN hxY, heq' x, Fintype.sum_sum_type, add_assoc]
      rfl
  refine ⟨{ Yf := Xf
            hYf := fun i => (hXf i).trans (yBox_le_of_genLE hP₀ hP' hle i)
            k := 𝒩.card
            Jn := fun q => J' (e.symm q).1
            φn := fun q => φ' (e.symm q).1
            hn := fun q => hP' _
            N := N
            m := m
            good := good
            van := hvan }, rfl, rfl, rfl, rfl, ?_⟩
  show ((fcd (yBox J₀ φ₀) Xf + 𝒩.card : ℕ) : ℝ) ≤ _
  have h1 : ∀ u, cdim (yBox J₀ φ₀ u) (Xf u) ≤
      (𝒩.filter (fun k => J' k = {u})).card + cdim (yBox J' φ' u) (Xf u) := by
    intro u
    have h := cdim_chain (yBox J₀ φ₀ u) (yBox J' φ' u) (Xf u)
    rw [inf_eq_left.2 (hXf u)] at h
    have := cdim_yBox_le hP₀ hP' 𝒩 hN u
    omega
  have h2 : ∑ u : Fin 4, (𝒩.filter (fun k => J' k = {u})).card ≤ 𝒩.card := by
    rw [← Finset.card_biUnion (fun u _ u' _ huu => by
      show Disjoint (𝒩.filter _) (𝒩.filter _)
      rw [Finset.disjoint_left]
      intro k hk hk'
      exact huu (Finset.singleton_injective
        ((Finset.mem_filter.1 hk).2.symm.trans (Finset.mem_filter.1 hk').2)))]
    refine Finset.card_le_card (fun k hk => ?_)
    obtain ⟨u, -, hku⟩ := Finset.mem_biUnion.1 hk
    exact (Finset.mem_filter.1 hku).1
  have h3 : fcd (yBox J₀ φ₀) Xf ≤ 𝒩.card + fcd (yBox J' φ') Xf := by
    unfold fcd
    calc ∑ i, cdim (yBox J₀ φ₀ i) (Xf i)
        ≤ ∑ i, ((𝒩.filter (fun k => J' k = {i})).card + cdim (yBox J' φ' i) (Xf i)) :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = ∑ i : Fin 4, (𝒩.filter (fun k => J' k = {i})).card +
            ∑ i, cdim (yBox J' φ' i) (Xf i) := Finset.sum_add_distrib
      _ ≤ _ := Nat.add_le_add_right h2 _
  have h4 : ((fcd (yBox J₀ φ₀) Xf + 𝒩.card : ℕ) : ℝ) ≤
      2 * (𝒩.card : ℝ) + (fcd (yBox J' φ') Xf : ℝ) := by
    have : fcd (yBox J₀ φ₀) Xf + 𝒩.card ≤ 2 * 𝒩.card + fcd (yBox J' φ') Xf := by omega
    exact_mod_cast this
  linarith

/-- **The terminal state of the stages for one transcript** (§1, §5 of `Thm14S5.lean`, in the
language of lists): the final list `𝔏' = (J', φ')` of proper factors, which dominates `𝔏₀`; the
final fixed box `X_f ≤ yBox 𝔏'`; for every good label `h` the free box `N h`, the number `m h`
of the error products and the row identity `T h = E + Φ` on `N h ⊓ X_f`, with `E` of partition
rank `≤ m h` and `Φ` in the ideal of `𝔏'`. -/
structure Fin4S (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (T : Λ → (∀ i, G i) → ZMod p) where
  /-- the final list -/
  m' : ℕ
  J' : Fin m' → Finset (Fin 4)
  φ' : Fin m' → (∀ i, G i) → ZMod p
  hP : ProperFactors p J' φ'
  hle : GenLE p (gens J₀ φ₀) (gens J' φ')
  /-- the final fixed box -/
  Xf : ∀ i, Submodule (ZMod p) (G i)
  hXf : ∀ i, Xf i ≤ yBox J' φ' i
  /-- the rows -/
  N : Λ → ∀ i, Submodule (ZMod p) (G i)
  m : Λ → ℕ
  good : Λ → Prop
  row : ∀ h, good h → ∃ E Φ : (∀ i, G i) → ZMod p,
    CommonFactors.PartitionRankOnLE p Finset.univ E (m h) ∧ InIdealOf p J' φ' Φ ∧
    ∀ x : ∀ i, G i, (∀ i, x i ∈ N h i) → (∀ i, x i ∈ Xf i) → T h x = E x + Φ x

/-- The output of a terminal state (it depends on the terminal state only). -/
def Fin4S.out {T : Λ → (∀ i, G i) → ZMod p} (𝔉 : Fin4S J₀ φ₀ T) {L₀ ω : ℝ} (hω : 1 ≤ ω)
    (hL : 12 * ω ^ 2 ≤ L₀) (hs : StrongList p L₀ J₀ φ₀) : Out4 J₀ φ₀ T :=
  Classical.choose (exists_out4 hω hL hs 𝔉.hP 𝔉.hle 𝔉.Xf 𝔉.hXf 𝔉.N 𝔉.m 𝔉.good 𝔉.row)

theorem Fin4S.out_spec {T : Λ → (∀ i, G i) → ZMod p} (𝔉 : Fin4S J₀ φ₀ T) {L₀ ω : ℝ}
    (hω : 1 ≤ ω) (hL : 12 * ω ^ 2 ≤ L₀) (hs : StrongList p L₀ J₀ φ₀) :
    (𝔉.out hω hL hs).Yf = 𝔉.Xf ∧ (𝔉.out hω hL hs).N = 𝔉.N ∧ (𝔉.out hω hL hs).m = 𝔉.m ∧
      (𝔉.out hω hL hs).good = 𝔉.good ∧
      ((fcd (yBox J₀ φ₀) (𝔉.out hω hL hs).Yf + (𝔉.out hω hL hs).k : ℕ) : ℝ) ≤
        4 * (wlen ω 𝔉.J' - wlen ω J₀) + (fcd (yBox 𝔉.J' 𝔉.φ') 𝔉.Xf : ℝ) :=
  Classical.choose_spec (exists_out4 hω hL hs 𝔉.hP 𝔉.hle 𝔉.Xf 𝔉.hXf 𝔉.N 𝔉.m 𝔉.good 𝔉.row)

end Out

open Classical in
/-- **The statement of the stages up to the terminal state** (items 1-4 of §8 of `Thm14S5.lean`:
(S4), the nine shifts with their training tuples and anchors, the ledger between the stages),
with the decoder.  For a list which is strong at `L₀` and an initial table of relative rank `R₀`
there is a decoder from the transcripts `Fin N₁ → Λ` to terminal states such that, for every
subspace `𝒦` of labels with a row, there is a transcript in `𝒦` for which all labels of `𝒦`
are good, the weighted length of the final list is `≤ wlen ω 𝔏₀ + C_w R₀`, the final box has
codimension `≤ C_x R₀` in the box of the unaries of the final list, and the mean cost
(codimension of the free box plus the number of the error products) is `≤ R₀ / 4`.

This is a **definition**: the statement is not proved in this file. -/
def StageF (p : ℕ) [Fact p.Prime] (L₀ ω Cw Cx : ℝ) (N₁ : ℕ) : Prop :=
  3 ≤ p → ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L₀ J₀ φ₀ →
      ∀ (R₀ : ℕ) (𝔗 : Tab4 J₀ φ₀ T R₀),
        ∃ dec : (Fin N₁ → Λ) → Fin4S J₀ φ₀ T,
          ∀ 𝒦 : Submodule (ZMod p) Λ, (∀ h ∈ 𝒦, 𝔗.has h) →
            ∃ t : Fin N₁ → Λ, (∀ i, t i ∈ 𝒦) ∧ (∀ h ∈ 𝒦, (dec t).good h) ∧
              wlen ω (dec t).J' ≤ wlen ω J₀ + Cw * R₀ ∧
              (fcd (yBox (dec t).J' (dec t).φ') (dec t).Xf : ℝ) ≤ Cx * R₀ ∧
              ∑ h : 𝒦, ((fcd (dec t).Xf ((dec t).N h) + (dec t).m h : ℕ) : ℝ) ≤
                Fintype.card 𝒦 * ((R₀ : ℝ) / 4)

open Classical in
/-- **The assembly** (§5, §6 of `Thm14S5.lean`): the stages up to the terminal state, with
`ω ≥ 1` and `L₀ ≥ 12 ω²`, give the stage statement `StageS` with `C₁ = 4 C_w + C_x` and the
same number of transcript labels.  The decoder is the decoder of the terminal states followed by
`Fin4S.out`. -/
theorem stageS_of_stageF (p : ℕ) [Fact p.Prime] {L₀ ω Cw Cx : ℝ} {N₁ : ℕ} (hω : 1 ≤ ω)
    (hL : 12 * ω ^ 2 ≤ L₀) (h : StageF p L₀ ω Cw Cx N₁) :
    StageS p L₀ (4 * Cw + Cx) N₁ := by
  intro hp G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs R₀ 𝔗
  obtain ⟨dec, hdec⟩ := h hp G Λ T hT m₀ J₀ φ₀ hs R₀ 𝔗
  refine ⟨fun t => (dec t).out hω hL hs, fun 𝒦 h𝒦 => ?_⟩
  obtain ⟨t, ht, hgood, hw, hx, hmean⟩ := hdec 𝒦 h𝒦
  obtain ⟨e1, e2, e3, e4, hc⟩ := (dec t).out_spec hω hL hs
  refine ⟨t, ht, fun h hh => ?_, ?_, ?_⟩
  · show ((dec t).out hω hL hs).good h
    rw [e4]
    exact hgood h hh
  · refine hc.trans ?_
    linarith
  · show ∑ h : 𝒦, ((fcd ((dec t).out hω hL hs).Yf (((dec t).out hω hL hs).N h) +
      ((dec t).out hω hL hs).m h : ℕ) : ℝ) ≤ _
    rw [e1, e2, e3]
    exact hmean

/-- **Summary**: the stages up to the terminal state give the mean raw halving at arity four. -/
theorem meanStmtFour_of_stageF (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) {L₀ ω Cw Cx : ℝ} {N₁ : ℕ}
    (hω : 1 ≤ ω) (hL : 12 * ω ^ 2 ≤ L₀) (h : StageF p L₀ ω Cw Cx N₁) :
    RanSteps.Cross.MeanStmtFour p :=
  meanStmtFour_of_stageS p hp (stageS_of_stageF p hω hL h)

end RestrictedKAP.PIT.Thm14.S5
