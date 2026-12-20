module

public import RestrictedKAP.PIT.GenUOut

/-!
# `HOutStmt p d` for every `d ≥ 2` ([H, §7], output)

At level `d` the pattern `S = ∅` is the only one needed: on the free box `N_h` the label is
`T_h = F_h + E_h`.  The form `D = T_h - F_h - E_h` vanishes on `N_h`; the box of the unaries of the
list `𝔏₀ ∪ 𝒩 ∪ ζ` lies in the fixed box `X_0`, where `ζ` are the linear forms cutting `X_0` out of
`Y(𝔏)`, so `box_relrank` bounds the relative rank of `D` by `∑ codim(N_h ≤ X_0)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox yBox_spec unMap unMap_apply box_relrank)
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_mono_left isFormOn_slot)
open RestrictedKAP.PIT.Thm14.S5 (idl_vanish)

section HOut

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ m' : ℕ}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}
  {J' : Fin m' → Finset (Fin d)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

theorem gUnaryVanish (hP : ProperFactors p J₀ φ₀) {u : Fin d} {x : ∀ i, G i}
    (hx : x u ∈ yBox J₀ φ₀ u) : ∀ g ∈ gens J₀ φ₀, g.1 ⊆ {u} → g.2 x = 0 := by
  rintro g ⟨j, rfl⟩ hg
  exact yBox_spec hP (((hP j).1.subset_singleton_iff).1 hg) hx

theorem gMemYBoxOf (hP : ProperFactors p J₀ φ₀) {u : Fin d} {x : ∀ i, G i}
    (h : ∀ j, J₀ j = {u} → φ₀ j x = 0) : x u ∈ yBox J₀ φ₀ u := by
  show unMap J₀ φ₀ u (x u) = 0
  funext j
  rw [unMap_apply hP u x j]
  split_ifs with hj
  · exact h j hj
  · rfl

/-- A list which dominates `𝔏₀` has a smaller box of unaries. -/
theorem gYBoxLe (hP₀ : ProperFactors p J₀ φ₀) (hP' : ProperFactors p J' φ')
    (hle : GenLE p (gens J₀ φ₀) (gens J' φ')) (u : Fin d) :
    yBox J' φ' u ≤ yBox J₀ φ₀ u := by
  intro y hy
  have e : (Function.update (0 : ∀ i, G i) u y) u = y := Function.update_self _ _ _
  have hx : (Function.update (0 : ∀ i, G i) u y) u ∈ yBox J' φ' u := by rw [e]; exact hy
  rw [← e]
  refine gMemYBoxOf hP₀ (fun j hj => ?_)
  have h1 : φ₀ j ∈ idl p (gens J' φ') (J₀ j) := hle (J₀ j, φ₀ j) ⟨j, rfl⟩
  rw [hj] at h1
  exact idl_vanish (gUnaryVanish hP' hx) h1

end HOut

theorem hOutStmt (p d : ℕ) [Fact p.Prime] : HOutStmt p d := by
  classical
  intro hd L₀ L ω W hω hL G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs S hlev hw
  have hfd : ∀ i, FiniteDimensional (ZMod p) (G i) := fun i => Module.Finite.of_finite
  obtain ⟨𝒩, hcard, hle⟩ := lemmaNStmt p d G m₀ J₀ φ₀ S.m S.J S.φ L₀ ω W hω hL hs S.hs.1 S.hle hw
  -- the cutting forms of the fixed box
  have hcut : ∀ i : Fin d, ∃ ℓ : Fin (cdim (yBox S.J S.φ i) (S.X0 i)) → G i →ₗ[ZMod p] ZMod p,
      ∀ x ∈ yBox S.J S.φ i, (∀ k, ℓ k x = 0) → x ∈ S.X0 i := fun i =>
    RestrictedKAP.PIT.Thm14.UH4.exists_cut_forms _ _ le_rfl
  choose ℓ hℓ using hcut
  let c : Fin d → ℕ := fun i => cdim (yBox S.J S.φ i) (S.X0 i)
  let Jκ : (↥𝒩 ⊕ Σ i : Fin d, Fin (c i)) → Finset (Fin d) :=
    Sum.elim (fun k => S.J k.1) (fun q => {q.1})
  let φκ : (↥𝒩 ⊕ Σ i : Fin d, Fin (c i)) → (∀ i, G i) → ZMod p :=
    Sum.elim (fun k => S.φ k.1) (fun q x => ℓ q.1 q.2 (x q.1))
  let e : Fin (Fintype.card (↥𝒩 ⊕ Σ i : Fin d, Fin (c i))) ≃ (↥𝒩 ⊕ Σ i : Fin d, Fin (c i)) :=
    (Fintype.equivFin _).symm
  let Jn := fun i => Jκ (e i)
  let φn := fun i => φκ (e i)
  have hcn : ∀ i : Fin d, ({i} : Finset (Fin d))ᶜ.Nonempty := by
    intro i
    rw [← Finset.compl_ne_univ_iff_nonempty, compl_compl]
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  have hnP : ProperFactors p Jn φn := by
    intro j
    rcases hj : e j with k | q
    · have := S.hs.1 k.1
      simpa [Jn, φn, Jκ, φκ, hj] using this
    · simp only [Jn, φn, Jκ, φκ, hj, Sum.elim_inr]
      exact ⟨Finset.singleton_nonempty _, hcn _, isFormOn_slot q.1 (ℓ q.1 q.2)⟩
  have hP' := properFactors_append hs.1 hnP
  have hle2 : GenLE p (gens S.J S.φ) (gens (Fin.append J₀ Jn) (Fin.append φ₀ φn)) := by
    refine genLE_trans hle ?_
    rintro g (⟨j, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact gen_mem (S := gens (Fin.append J₀ Jn) (Fin.append φ₀ φn)) (g := (J₀ j, φ₀ j))
        ⟨Fin.castAdd _ j, by simp [Fin.append_left]⟩
    · refine gen_mem (S := gens (Fin.append J₀ Jn) (Fin.append φ₀ φn)) (g := (S.J k, S.φ k))
        ⟨Fin.natAdd m₀ (e.symm (Sum.inl ⟨k, hk⟩)), ?_⟩
      simp [Fin.append_right, Jn, φn, Jκ, φκ]
  -- the box of the unaries of the new list lies in `X0`
  have hyX : ∀ i, yBox (Fin.append J₀ Jn) (Fin.append φ₀ φn) i ≤ S.X0 i := by
    intro i y hy
    have h1 : y ∈ yBox S.J S.φ i := gYBoxLe S.hs.1 hP' hle2 i hy
    refine hℓ i y h1 (fun k => ?_)
    have hj : (Fin.append J₀ Jn) (Fin.natAdd m₀ (e.symm (Sum.inr ⟨i, k⟩))) = {i} := by
      simp [Fin.append_right, Jn, Jκ]
    have := yBox_spec hP' hj (x := Function.update 0 i y) (by simpa using hy)
    simpa [Fin.append_right, φn, φκ] using this
  have hsub : ∀ j, (Fin.append J₀ Jn) j ⊂ Finset.univ := by
    intro j
    rw [Finset.ssubset_univ_iff]
    intro h
    have := (hP' j).2.1
    rw [h] at this
    simp at this
  refine ⟨Fintype.card (↥𝒩 ⊕ Σ i : Fin d, Fin (c i)), Jn, φn, hnP, ?_, fun h hh => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_coe, Fintype.card_fin]
    have : S.fcost = ∑ i, c i := rfl
    push_cast
    rw [this]
    push_cast
    linarith
  · have hPat : Pat S.lev (∅ : Finset (Fin d)) := fun i hi => by
      have := i.2; omega
    have hrow := S.row h hh ∅ hPat
    have hFform := isFormOn_univ_of_inIdealOf S.hs.1 (S.hF h hh ∅ hPat)
    have hEform := isFormOn_univ_of_partitionRankLE (S.hE h hh ∅ hPat)
    have hD : IsFormOn p Finset.univ (fun x => T h x - S.F h ∅ x - S.E h ∅ x) := by
      have := isFormOn_add (isFormOn_add (hT.2 h) (isFormOn_smul (-1) hFform))
        (isFormOn_smul (-1) hEform)
      convert this using 1
      funext x; simp; ring
    have hcard2 : 2 ≤ (Finset.univ : Finset (Fin d)).card := by simpa using hd
    obtain ⟨E'', hE'', hI''⟩ := box_relrank hP' hcard2 hD (S.N h) (fun x hx => by
      have := hrow x (fun i => (hx i (Finset.mem_univ i)).2) (fun i hi => absurd hi (by simp))
      simp only [this]; ring)
    have hfilt : (Finset.univ.filter fun j => (Fin.append J₀ Jn) j ⊂ Finset.univ) = Finset.univ :=
      Finset.filter_true_of_mem (fun j _ => hsub j)
    rw [hfilt] at hI''
    have hI3 := (inIdealOn_univ_iff p _ _ _).1 hI''
    -- the rank
    have hr : ∑ i ∈ Finset.univ, cdim (yBox (Fin.append J₀ Jn) (Fin.append φ₀ φn) i) (S.N h i) ≤
        bcodimIn (S.N h) S.X0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := cdim_mono_left (hyX i) (S.N h i)
      have h2 : cdim (S.X0 i) (S.N h i) =
          finrank (ZMod p) ↥(S.X0 i) - finrank (ZMod p) ↥(S.N h i ⊓ S.X0 i) := rfl
      exact h1
    refine ⟨fun x => S.E h ∅ x + E'' x, ?_, ?_⟩
    · have h1 : PartitionRankLE p (S.E h ∅) (S.mm h) := S.hE h hh ∅ hPat
      have h2 : PartitionRankLE p E'' _ := (CommonFactors.partitionRankOnLE_univ_iff _ _ _).1 hE''
      have h3 := RestrictedAPInverse.GM.partitionRankLE_add h1 h2
      refine (CommonFactors.partitionRankOnLE_univ_iff _ _ _).2 (h3.mono ?_)
      have := hr
      unfold HState.rcost
      omega
    · refine (inIdealOn_univ_iff p _ _ _).2 ?_
      have := inIdealOf_add (inIdealOf_of_genLE hle2 (S.hF h hh ∅ hPat)) hI3
      convert this using 1
      funext x
      simp only
      ring

end RestrictedKAP.PIT.Gen
