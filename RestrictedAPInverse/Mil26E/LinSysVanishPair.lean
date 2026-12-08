module

public import RestrictedAPInverse.Mil26E.LinSysVanishFam

/-!
# [Mil26] §3: pairs of tuples of slices

Step `apply-restriction-and-vanishing` of `lin-sys-vanishing` (arXiv:2609.33733v2/multihom2.tex L1014-L1019):

* `pair_count`: the pairs `(a_{[ℓ]}, b_{[ℓ]}) ∈ 𝒯²` that are not bad ("for all but ... pairs", L1015) are at least
  `(c'²/2) |A|^{2ℓ}` in number (the printed `½ c'² |G_0|^{2ℓ}`);
* `pair_vanish`: for a good pair, `vanishingmmmaps` (as `vanishing_fam`) gives `φ = 0` on the intersection variety
  (L1017-L1019), the two tuples of `ρ`'s being `α₁`, `α₂`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

/-- The pairs `(τ, τ') ∈ 𝒯²` of tuples that are not bad: at least `(cp²/2) |A|^{2|J|}` of them. -/
lemma pair_count {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A] (𝒯 : Finset (J → A))
    (cp : ℝ) (hcp : 0 ≤ cp) (h𝒯 : cp * (Fintype.card (J → A) : ℝ) ≤ 𝒯.card)
    (badS : Finset (J ⊕ J → A)) (hb : (badS.card : ℝ) ≤ cp ^ 2 / 2 * (Fintype.card (J ⊕ J → A) : ℝ)) :
    ∃ P : Finset (J ⊕ J → A), cp ^ 2 / 2 * (Fintype.card (J ⊕ J → A) : ℝ) ≤ P.card ∧
      ∀ a ∈ P, (fun j => a (Sum.inl j)) ∈ 𝒯 ∧ (fun j => a (Sum.inr j)) ∈ 𝒯 ∧ a ∉ badS := by
  classical
  set pairS : Finset (J ⊕ J → A) := Finset.univ.filter fun a : J ⊕ J → A =>
    (fun j => a (Sum.inl j)) ∈ 𝒯 ∧ (fun j => a (Sum.inr j)) ∈ 𝒯 with hpairS
  have hpair : pairS.card = 𝒯.card * 𝒯.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun a _ => ((fun j => a (Sum.inl j)), (fun j => a (Sum.inr j)))) ?_ ?_ ?_
    · intro a ha
      simpa [hpairS] using ha
    · intro a _ b _ hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      funext k
      cases k with
      | inl j => exact congrFun h1 j
      | inr j => exact congrFun h2 j
    · rintro ⟨τ, τ'⟩ hτ
      refine ⟨Sum.elim τ τ', ?_, ?_⟩
      · simpa [hpairS] using Finset.mem_product.1 hτ
      · simp
  have hcardK : (Fintype.card (J ⊕ J → A) : ℝ) = (Fintype.card (J → A) : ℝ) * Fintype.card (J → A) := by
    simp only [Fintype.card_fun, Fintype.card_sum]
    push_cast
    ring
  have hKpos : (0 : ℝ) < Fintype.card (J → A) := by exact_mod_cast Fintype.card_pos
  refine ⟨pairS.filter fun a => a ∉ badS, ?_, ?_⟩
  · have h1 : (pairS.card : ℝ) ≤ (pairS.filter fun a => a ∉ badS).card + badS.card := by
      have hsub : pairS ⊆ (pairS.filter fun a => a ∉ badS) ∪ badS := by
        intro a ha
        by_cases hb : a ∈ badS
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, hb⟩)
      have : pairS.card ≤ (pairS.filter fun a => a ∉ badS).card + badS.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast this
    have h4 : (cp * Fintype.card (J → A)) * (cp * Fintype.card (J → A)) ≤ (𝒯.card : ℝ) * 𝒯.card :=
      mul_self_le_mul_self (by positivity) h𝒯
    have h6 : (pairS.card : ℝ) = 𝒯.card * 𝒯.card := by exact_mod_cast hpair
    rw [hcardK] at hb ⊢
    nlinarith
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 h1).2
    exact ⟨h3, h4, h2⟩

/-- The application of `vanishing_fam` to a pair of tuples of slices (the last step of
step `apply-restriction-and-vanishing` of `lin-sys-vanishing`, [Mil26] L1017-L1019). -/
theorem pair_vanish (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ Cv : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset ι), I.Nonempty →
      ∀ {A J T E F : Type} [AddCommGroup A] [Fintype A] [Fintype J] [DecidableEq J] [Fintype T] [Fintype E]
        [Fintype F]
      (ρ : T → A → (∀ i, G i) → ZMod p), (∀ t a, IsFormOn p I (ρ t a)) →
      ∀ (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset ι), (∀ c a, IsFormOn p (Te c) (e c a)) →
      ∀ (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset ι), (∀ f, IsFormOn p (Th f) (h f)) →
      (∀ c, (Te c).Nonempty) → (∀ f, (Th f).Nonempty) →
      ∀ (a : J ⊕ J → A) (u : ℝ),
      u ≤ ((p : ℝ) ^ (Cv * (Fintype.card (J × T) + Fintype.card (J × T) +
        Fintype.card (F ⊕ ((J ⊕ J) × E)))))⁻¹ →
      (∀ ν : J ⊕ J → T → ZMod p, ν ≠ 0 → ∀ (ε : J ⊕ J → E → ZMod p) (δ : F → ZMod p),
        ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ < u) →
      ∀ φ : (∀ i, G i) → H,
      IsMultilinearOn {x | (∀ f, h f x = 0) ∧ ∀ k c, e c (a k) x = 0} φ →
      (∀ x, (∀ f, h f x = 0) → (∀ k c, e c (a k) x = 0) → (∀ j t, ρ t (a (Sum.inl j)) x = 0) → φ x = 0) →
      (∀ x, (∀ f, h f x = 0) → (∀ k c, e c (a k) x = 0) → (∀ j t, ρ t (a (Sum.inr j)) x = 0) → φ x = 0) →
      ∀ x, (∀ f, h f x = 0) → (∀ k c, e c (a k) x = 0) → φ x = 0 := by
  obtain ⟨Cv, hCv⟩ := vanishing_fam ι
  refine ⟨Cv, ?_⟩
  intro p _ G _ _ _ H _ _ I hI A J T E F _ _ _ _ _ _ _ ρ hρ e Te he h Th hh hTe hTh a u hthr hgood φ hφ hv1 hv2 x hxh hxe
  classical
  let bc : F ⊕ ((J ⊕ J) × E) → (∀ i, G i) → ZMod p := Sum.elim h (fun ke x => e ke.2 (a ke.1) x)
  let bs : F ⊕ ((J ⊕ J) × E) → Finset ι := Sum.elim Th (fun ke => Te ke.2)
  have hset : ∀ x, (∀ k, bc k x = 0) ↔ (∀ f, h f x = 0) ∧ ∀ k c, e c (a k) x = 0 := by
    intro x
    simp [bc, Sum.forall, Prod.forall]
  have hφ' : IsMultilinearOn {x | ∀ k, bc k x = 0} φ := by
    have : {x | ∀ k, bc k x = 0} = {x | (∀ f, h f x = 0) ∧ ∀ k c, e c (a k) x = 0} := by
      ext y; exact hset y
    rw [this]; exact hφ
  have key := hCv p G H I hI (κ₁ := J × T) (κ₂ := J × T) (κβ := F ⊕ ((J ⊕ J) × E))
    (fun jt x => ρ jt.2 (a (Sum.inl jt.1)) x) (fun jt x => ρ jt.2 (a (Sum.inr jt.1)) x)
    (fun jt => hρ _ _) (fun jt => hρ _ _) bs bc
    (by rintro (f | ⟨k, c⟩); exacts [hh f, he c (a k)])
    (by rintro (f | ⟨k, c⟩); exacts [hTh f, hTe c]) u hthr ?_ φ hφ' ?_ ?_ x ((hset x).2 ⟨hxh, hxe⟩)
  · exact key
  · intro ν hν δ
    set ν' : J ⊕ J → T → ZMod p := Sum.elim (fun j t => ν (Sum.inl (j, t))) (fun j t => ν (Sum.inr (j, t)))
      with hν'
    have hν'0 : ν' ≠ 0 := by
      intro h0
      apply hν
      funext k
      rcases k with ⟨j, t⟩ | ⟨j, t⟩
      · have := congrFun (congrFun h0 (Sum.inl j)) t
        simpa [hν'] using this
      · have := congrFun (congrFun h0 (Sum.inr j)) t
        simpa [hν'] using this
    have := hgood ν' hν'0 (fun k c => δ (Sum.inr (k, c))) (fun f => δ (Sum.inl f))
    convert this using 2
    refine Finset.expect_congr rfl fun y _ => ?_
    congr 1
    simp only [tphase, bc, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, hν']
    ring
  · intro y hy1 hy2
    exact hv1 y ((hset y).1 hy1).1 ((hset y).1 hy1).2 (fun j t => by simpa using hy2 (j, t))
  · intro y hy1 hy2
    exact hv2 y ((hset y).1 hy1).1 ((hset y).1 hy1).2 (fun j t => by simpa using hy2 (j, t))

end RestrictedAPInverse.Mil26E
