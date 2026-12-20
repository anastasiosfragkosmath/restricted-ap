module

public import RestrictedKAP.PIT.GenCoreCommon

/-!
# `CoreStmt`: the reinsertion bound `R'(d, h)` (statement) and auxiliary lemmas

References: [G] = `thm14_general.tex`, [R] = `thm14_reinsertion.tex`.

* `exists_cut_exact` : cutting functionals of a subspace `K ≤ Y`, `codim(K ≤ Y)` of them, with
  kernel exactly `K` in `Y` and independent on `Y`.
* `UnInd J g S Y` : the unaries of the active list `S` are independent on the box `Y`.
* `RPrime p ι h L b` : **the reinsertion bound `R'(d, h)`** ([G, Definition 8.1] in its revised
  form = [R, Definition 2.1]), in the language of `GenThm14Elem.lean`, with threshold `L` and
  constant `b`.  The hypothesis "the top marked degree is exactly `h`" is replaced by "the marked
  degrees are `≤ h`" (if there is no marked generator of degree `h` the conclusion is empty).
  The products `γ_a Γ_a` are indexed by an arbitrary finite type `θ` (`q = |θ|`).
* `MAt.mono`, `MAt.mono_m` : monotonicity of `M_m(d, h)` in the constants and in `m`.
* `sig_le` : `σ(B) ≤ 2^d / ϑ`.
* `trk_exists` : every tuple of forms on a nonempty `I^c` has finite tuple rank.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le)

section Cut

variable {F E : Type} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Cutting functionals of `K ≤ Y`: `codim(K ≤ Y)` functionals vanishing on `K`, with kernel
exactly `K` in `Y`, and jointly surjective on `Y` (i.e. independent on `Y`). -/
theorem exists_cut_exact (Y K : Submodule F E) (hK : K ≤ Y) :
    ∃ (n : ℕ) (μ : E →ₗ[F] (Fin n → F)), n = cdim Y K ∧ (∀ y ∈ K, μ y = 0) ∧
      (∀ y ∈ Y, μ y = 0 → y ∈ K) ∧ ∀ v : Fin n → F, ∃ y ∈ Y, μ y = v := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Y
  set A' := K ⊔ C with hA'
  set μ : E →ₗ[F] (Fin (finrank F (E ⧸ A')) → F) :=
    (Module.finBasis F (E ⧸ A')).equivFun.toLinearMap ∘ₗ A'.mkQ with hμ
  have hμ0 : ∀ y, μ y = 0 ↔ y ∈ A' := by
    intro y
    rw [hμ, LinearMap.comp_apply]
    constructor
    · intro h
      have h0 : A'.mkQ y = 0 := by
        apply (Module.finBasis F (E ⧸ A')).equivFun.injective
        simpa using h
      simpa using h0
    · intro h
      have h0 : A'.mkQ y = 0 := by simpa using h
      rw [h0]
      simp
  refine ⟨finrank F (E ⧸ A'), μ,
    ?_, fun y hy => (hμ0 y).2 (Submodule.mem_sup_left hy), fun y hy h => ?_, fun v => ?_⟩
  · have h1 := Submodule.finrank_quotient_add_finrank A'
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq K C
    have h3 : K ⊓ C = ⊥ := by
      rw [eq_bot_iff, ← hC.inf_eq_bot]
      exact inf_le_inf_right _ hK
    have h4 := Submodule.finrank_add_eq_of_isCompl hC
    rw [h3, finrank_bot, ← hA'] at h2
    unfold cdim
    rw [inf_eq_left.2 hK]
    omega
  · obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 ((hμ0 y).1 h)
    have hcY : c ∈ Y := by
      have := Y.sub_mem hy (hK ha)
      simpa using this
    have hc0 : c = 0 := by
      have : c ∈ Y ⊓ C := ⟨hcY, hc⟩
      rw [hC.inf_eq_bot] at this
      simpa using this
    rw [hc0, add_zero]
    exact ha
  · obtain ⟨e, he⟩ := A'.mkQ_surjective ((Module.finBasis F (E ⧸ A')).equivFun.symm v)
    have htop : e ∈ Y ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.1 htop
    refine ⟨y, hy, ?_⟩
    have hc0 : A'.mkQ c = 0 := by
      have : c ∈ A' := Submodule.mem_sup_right hc
      simpa using this
    rw [map_add, hc0, add_zero] at he
    rw [hμ, LinearMap.comp_apply, he]
    exact (Module.finBasis F (E ⧸ A')).equivFun.apply_symm_apply v

end Cut

section Defs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}

/-- **Independent unaries** on the box `Y`: in every slot `i`, the unary generators of the active
list `S` are linearly independent as functionals on `Y i`. -/
def UnInd (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (Y : Bx p G) : Prop :=
  ∀ (i : ι) (c : κ → ZMod p), (∀ k, ¬ (k ∈ S ∧ J k = {i}) → c k = 0) →
    (∀ x, OnS {i} Y x → ∑ k ∈ S, c k * g k x = 0) → ∀ k, c k = 0

end Defs

/-- **The reinsertion bound `R'(d, h)`** ([G, Definition 8.1] revised, [R, Definition 2.1]) on the
slots `ι`, with threshold `L` and constant `b`.

`𝔅 = (J, g, S)` is a proper list on the box `Y` with independent unaries and slopes `≥ L` on `Y`;
the marked degrees (slot `j`) are `≤ h`; `H` = the marked generators of degree `h`; `Os` a set of
scalar generators; `𝔅^m` the marked generators of degree `< h`.  Given `P_k ∈ (𝔅)_{J_k^c}`
(`k ∈ H`), and `γ_a ∈ (𝔅 ∖ H)_{A_a}`, `Γ_a` forms on `A_a^c` (`a : θ`), with
`∑_{k ∈ H} g_k P_k - ∑_a γ_a Γ_a ∈ (Bq)_{[d]}` on `Y`, `Bq ⊆ Os ∪ 𝔅^m`, each tuple `(P_k)_{J_k = I}` is an
element of `𝒢_I ⊗ (Os)_{I^c}` plus `r I` tuple products, `∑_I r I ≤ b |θ|`. -/
def RPrime (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (h : ℕ) (L b : ℝ) :
    Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (Y : Bx p G) (j : ι) (Os Bq : Finset κ) (P : κ → (∀ i, G i) → ZMod p)
    (θ : Type) [Fintype θ] (A : θ → Finset ι) (γ Γ : θ → (∀ i, G i) → ZMod p),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
    UnInd J g S Y → (∀ A, 2 ≤ A.card → Slope J g S A Y L) →
    (∀ k ∈ S, j ∈ J k → (J k).card ≤ h) →
    (∀ k ∈ Os, k ∈ S ∧ j ∉ J k) →
    (∀ k ∈ Bq, k ∈ S ∧ (k ∈ Os ∨ (j ∈ J k ∧ (J k).card < h))) →
    (∀ k ∈ S, j ∈ J k → (J k).card = h →
      IsFormOn p (J k)ᶜ (P k) ∧ P k ∈ Idl J g S (J k)ᶜ Y) →
    (∀ a, (A a).Nonempty ∧ A a ≠ Finset.univ ∧ IsFormOn p (A a) (γ a) ∧
      γ a ∈ Idl J g (S.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) (A a) Y ∧
      IsFormOn p (A a)ᶜ (Γ a)) →
    (fun x => ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * P k x -
        ∑ a, γ a x * Γ a x) ∈
      Idl J g Bq Finset.univ Y →
    ∃ r : Finset ι → ℕ,
      (∀ I, j ∈ I → I.card = h → TrkLE J g Os I Y (S.filter fun k => J k = I) P (r I)) ∧
      ((∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, r I : ℕ) : ℝ) ≤
        b * Fintype.card θ

section Mono

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sig_le {κ : Type} (J : κ → Finset ι) (S : Finset κ) {Lsl : Finset ι → ℝ} {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hL : ∀ A, ϑ ≤ Lsl A) : sig J S Lsl ≤ 2 ^ Fintype.card ι / ϑ := by
  unfold sig
  have h1 : ∀ A ∈ (S.image J).filter (fun A => 2 ≤ A.card), 1 / Lsl A ≤ 1 / ϑ :=
    fun A _ => one_div_le_one_div_of_le hϑ (hL A)
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  have h3 : (((S.image J).filter (fun A => 2 ≤ A.card)).card : ℝ) ≤ 2 ^ Fintype.card ι := by
    have := Finset.card_le_univ ((S.image J).filter (fun A => 2 ≤ A.card))
    rw [Fintype.card_finset] at this
    exact_mod_cast this
  rw [nsmul_eq_mul] at h2
  refine h2.trans ?_
  have e : (2 : ℝ) ^ Fintype.card ι / ϑ = 2 ^ Fintype.card ι * (1 / ϑ) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

theorem MAt.mono {m h : ℕ} {C C' ϑ ϑ' : ℝ} (hM : MAt p ι m h C ϑ) (hC : C ≤ C')
    (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ ϑ') : MAt p ι m h C' ϑ' := by
  intro G _ _ _ κ _ J g S U Y Lsl j a E w hg hsz hL hsl hYU hmark ha hE hrel
  obtain ⟨r, hr, hN⟩ := hM G κ J g S U Y Lsl j a E w hg hsz (fun A => hϑ.trans (hL A)) hsl hYU
    hmark ha hE hrel
  refine ⟨r, hr, hN.trans (mul_le_mul_of_nonneg_right hC ?_)⟩
  have hσ : 0 ≤ sig J S Lsl := sig_nonneg J S fun A => hϑ0.trans (hϑ.trans (hL A))
  have : (0 : ℝ) ≤ ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  nlinarith [mul_nonneg this hσ]

theorem MAt.mono_m {m m' h : ℕ} {C ϑ : ℝ} (hM : MAt p ι m' h C ϑ) (hm : m ≤ m') :
    MAt p ι m h C ϑ := by
  intro G _ _ _ κ _ J g S U Y Lsl j a E w hg hsz hL hsl hYU hmark ha hE hrel
  exact hM G κ J g S U Y Lsl j a E w hg (fun k hk => ⟨(hsz k hk).1, (hsz k hk).2.trans hm⟩) hL
    hsl hYU hmark ha hE hrel

end Mono

section TrkEx

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type} [DecidableEq κ]
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ} {I : Finset ι}
  {Y : Bx p G} {T : Finset κ} {P : κ → (∀ i, G i) → ZMod p}

/-- Every tuple of forms on a nonempty `I^c` is a sum of `|T|` tuple products. -/
theorem trk_exists (hI : (Iᶜ : Finset ι).Nonempty) (hP : ∀ k ∈ T, IsFormOn p Iᶜ (P k)) :
    TrkLE J g S I Y T P T.card := by
  refine trk_of_fintype (σ := ↥T) (fun _ => Iᶜ) (fun s k _ => if k = s.1 then 1 else 0)
    (fun s => P s.1) (fun _ _ => 0) (fun s => ⟨hI, Finset.Subset.refl _, fun k => ?_, hP s.1 s.2⟩)
    (fun k _ => idl_zero) (fun k hk x _ => ?_) (by simp)
  · exact fo_congr (Finset.sdiff_self _).symm (fo_const _)
  · rw [zero_add, Finset.sum_eq_single (⟨k, hk⟩ : ↥T)]
    · simp
    · intro s _ hs
      have : k ≠ s.1 := fun h => hs (Subtype.ext h.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

end TrkEx

end RestrictedKAP.PIT.Gen14
