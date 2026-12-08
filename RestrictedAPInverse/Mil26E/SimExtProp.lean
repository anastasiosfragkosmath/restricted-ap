module

public import RestrictedAPInverse.Mil26E.SimExtGlueMain

/-!
# [Mil26] §4: the single-step proposition

Proposition `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L879-L929): `simext_singlestep`.

* `qr_of_pair` closes a gap in the source: the quasirandomness of `α` with respect to `(β, γ)` (input of the claim on good slices
  and of `trivialextensionsverydense`-type arguments) is not among the printed hypotheses, which are quasirandomness for
  pairs of slices `(β_z, γ_z, β_z', γ_z')` in the directions `d ∈ I^c`. For `d ∈ I^c` it follows (with `2η`): for all but
  `η|G_d|` values `z` there is `z'` with `α` `η`-quasirandom with respect to the pair `(z, z')`, in particular (take the
  coefficients of the second slice to be zero) with respect to the slice at `z`, and the average over `z` of the
  slice averages is the full average.
* `simext_singlestep` = `glue_main` + `qr_of_pair` + the union of the domains `U_1 ∪ U_2` (`isMultilinearOn_union`,
  `isTripleClosed_form_zero`).

Printed statement versus the formal one: see the docstring of `simext_singlestep`. In particular `I^c ≠ ∅` is assumed: for
`I = [k]` the hypothesis is vacuous and the printed conclusion is false. Uniqueness fails for `k = 1`: `G_1 = F_p^2`,
`V = G` (`β` the zero form), `α = x₁`, `U = {x₁ = 0}` (`γ = x₁`), `φ = ψ = 0`; both `Θ = 0` and `Θ = x₁` are linear on `G`
and agree with `φ` and `ψ` where required. Existence fails for `k = 2`, `p = 3` (an exotic bilinear-on-`U` map). (The map `f(x₁, x₂) = x₁` on the axes would not work: it
is not multilinear there, since the triple `(1,0), (1,0), (1,0)` in direction 2 forces `f(1,0) = 0`.)
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section QrPair

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical

/-- Reindexing of the full product by the base point `a_d = 0` and the `d`-coordinate (for any additive monoid). -/
lemma sum_base_coord_gen {M : Type*} [AddCommMonoid M] (d : ι) (f : (∀ i, G i) → M) :
    ∑ a ∈ univ.filter (fun a : ∀ i, G i => a d = 0), ∑ c : G d, f (Function.update a d c) = ∑ x, f x := by
  let e : (∀ i, G i) ≃ {a : ∀ i, G i // a d = 0} × G d :=
    { toFun := fun x => (⟨Function.update x d 0, by simp⟩, x d)
      invFun := fun y => Function.update y.1.1 d y.2
      left_inv := fun x => by simp
      right_inv := fun y => by
        obtain ⟨⟨a, ha⟩, c⟩ := y
        refine Prod.ext (Subtype.ext ?_) ?_
        · show Function.update (Function.update a d c) d 0 = a
          rw [Function.update_idem, ← ha, Function.update_eq_self]
        · show Function.update a d c d = c
          simp }
  symm
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  exact (Finset.sum_subtype (univ.filter (fun a : ∀ i, G i => a d = 0)) (p := fun a : ∀ i, G i => a d = 0) (by simp)
    (fun a => ∑ c : G d, f (Function.update a d c))).symm ▸ rfl

/-- **Global quasirandomness from the pair hypothesis** (the passage from the hypothesis of
`simext-singlestepprop` to the input of `claim_good_slices`, a step the source does not prove): if `d ∉ I` and `α` is
`η`-quasirandom with respect to the pair of slices `(B_a, B_b)` for all but `η|G_d|²` pairs, then `α` is `2η`-quasirandom with
respect to `B`. (`η < 1`.) -/
theorem qr_of_pair {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {s : ℕ}
    (B : MixedLinearMap p G s) {d : ι} (hd : d ∉ I) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hbad : ((univ.filter fun ab : G d × G d => ¬ IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2)).card : ℝ) ≤
      η * (Fintype.card (G d) : ℝ) ^ 2) : IsQuasirandomWrt p (2 * η) α B := by
  intro μ
  set g : ℝ := (Fintype.card (G d) : ℝ) with hg
  have hg0 : 0 < g := by rw [hg]; exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set Bd : Finset (∀ i, G i) := univ.filter (fun a : ∀ i, G i => a d = 0) with hBd
  set F : (∀ i, G i) → ℂ := fun x => ep p (α x + ∑ j, μ j * B.comp j x) with hF
  have hFn : ∀ x, ‖F x‖ = 1 := fun x => norm_ep p _
  have hαd : ∀ x t, α (Function.update x d t) = α x := fun x t => hα.1 _ _ fun i hi => by
    have : i ≠ d := fun h => hd (h ▸ hi)
    simp [Function.update_of_ne this]
  set St : G d → ℂ := fun t => ∑ x, F (Function.update x d t) with hSt
  have hSt1 : ∀ t, St t = (Fintype.card (G d) : ℂ) * ∑ a ∈ Bd, F (Function.update a d t) := by
    intro t
    simp only [hSt]
    rw [← sum_base_coord_gen d (fun x => F (Function.update x d t)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Function.update_idem, Finset.sum_const, nsmul_eq_mul]
  have hsum : ∑ t, St t = (Fintype.card (G d) : ℂ) * ∑ x, F x := by
    rw [Finset.sum_congr rfl (fun t _ => hSt1 t), ← Finset.mul_sum, Finset.sum_comm, sum_base_coord_gen d F]
  have hStn : ∀ t, ‖St t‖ ≤ N := by
    intro t
    calc ‖St t‖ ≤ ∑ x, ‖F (Function.update x d t)‖ := norm_sum_le _ _
      _ = N := by simp [hFn, hN]
  set goodT : Finset (G d) := univ.filter fun t => ∃ b, IsQuasirandomWrt p η α (pairMap B d t b) with hgoodT
  set badT : Finset (G d) := univ.filter fun t => ¬ ∃ b, IsQuasirandomWrt p η α (pairMap B d t b) with hbadT
  have hpw : ∀ (t : G d) (x : ∀ i, G i), ({d} : Finset ι).piecewise (Function.update (0 : ∀ i, G i) d t) x =
      Function.update x d t := by
    intro t x
    funext i
    by_cases hi : i = d
    · subst hi; simp [Finset.piecewise]
    · simp [Finset.piecewise, hi]
  have hgood : ∀ t ∈ goodT, ‖St t‖ < η * N := by
    intro t ht
    obtain ⟨b, hb⟩ := (Finset.mem_filter.1 ht).2
    have h1 := hb (Fin.append μ (0 : Fin s → ZMod p))
    have h2 : ∀ x, ep p (α x + ∑ j, (Fin.append μ (0 : Fin s → ZMod p) : Fin (s + s) → ZMod p) j *
        (pairMap B d t b).comp j x) = F (Function.update x d t) := by
      intro x
      simp only [hF, hαd]
      congr 2
      rw [Fin.sum_univ_add]
      have e1 : ∀ i : Fin s, (Fin.append μ (0 : Fin s → ZMod p)) (Fin.natAdd s i) = 0 :=
        fun i => Fin.append_right _ _ _
      simp only [e1, zero_mul, Finset.sum_const_zero, add_zero]
      simp [pairMap, MixedLinearMap.append, MixedLinearMap.slice, hpw]
    simp only [h2] at h1
    rw [Fintype.expect_eq_sum_div_card, norm_div] at h1
    have hN' : ‖(Fintype.card (∀ i, G i) : ℂ)‖ = N := by simp [hN]
    rw [hN', div_lt_iff₀ hN0] at h1
    exact h1
  have hbadcard : (badT.card : ℝ) ≤ η * g := by
    have hsub : badT ×ˢ (univ : Finset (G d)) ⊆
        univ.filter fun ab : G d × G d => ¬ IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2) := by
      intro ab hab
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, hbadT] at hab ⊢
      exact fun h => hab ⟨ab.2, h⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ] at h1
    have h2 : (badT.card : ℝ) * g ≤ η * g ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at this
      rw [hg]; nlinarith
    have : (badT.card : ℝ) * g ≤ (η * g) * g := by nlinarith
    exact le_of_mul_le_mul_right this hg0
  have hgoodcard : (goodT.card : ℝ) + badT.card = g := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (G d)))
      (fun t => ∃ b, IsQuasirandomWrt p η α (pairMap B d t b))
    rw [Finset.card_univ] at this
    rw [hg]; exact_mod_cast this
  have hgoodne : goodT.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < goodT.card := by nlinarith
    exact_mod_cast this
  have hFsum : ‖∑ x, F x‖ * g < 2 * η * g * N := by
    have h1 : ‖∑ t, St t‖ ≤ ∑ t, ‖St t‖ := norm_sum_le _ _
    have h2 : ∑ t, ‖St t‖ = ∑ t ∈ goodT, ‖St t‖ + ∑ t ∈ badT, ‖St t‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (G d))) (f := fun t => ‖St t‖)
        (p := fun t => ∃ b, IsQuasirandomWrt p η α (pairMap B d t b))]
    have h3 : ∑ t ∈ goodT, ‖St t‖ < ∑ t ∈ goodT, η * N :=
      Finset.sum_lt_sum_of_nonempty hgoodne hgood
    have h4 : ∑ t ∈ badT, ‖St t‖ ≤ ∑ t ∈ badT, N := Finset.sum_le_sum fun t _ => hStn t
    rw [Finset.sum_const, nsmul_eq_mul] at h3 h4
    have h5 : ‖∑ t, St t‖ = g * ‖∑ x, F x‖ := by
      rw [hsum, norm_mul]; simp [hg]
    have h6 : (goodT.card : ℝ) * (η * N) ≤ g * (η * N) := by
      have : (goodT.card : ℝ) ≤ g := by linarith [(Nat.cast_nonneg badT.card : (0 : ℝ) ≤ badT.card)]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h7 : (badT.card : ℝ) * N ≤ η * g * N := mul_le_mul_of_nonneg_right hbadcard hN0.le
    nlinarith
  have hexp : ‖𝔼 x, F x‖ = ‖∑ x, F x‖ / N := by
    rw [Fintype.expect_eq_sum_div_card, norm_div]
    simp [hN]
  show ‖𝔼 x, F x‖ < 2 * η
  rw [hexp, div_lt_iff₀ hN0]
  have : ‖∑ x, F x‖ * g < (2 * η * N) * g := by nlinarith
  exact lt_of_mul_lt_mul_right this hg0.le

/-- `{α = 0}` is closed under additive triples. -/
lemma isTripleClosed_form_zero {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) :
    IsTripleClosed {x : ∀ i, G i | α x = 0} := by
  intro i x a b
  by_cases hi : i ∈ I
  · have h := hα.2 i hi x a b
    refine ⟨fun ha hb => ?_, fun ha hab => ?_, fun hb hab => ?_⟩
    · show α _ = 0
      rw [h]; exact (by rw [show α (Function.update x i a) = 0 from ha, show α (Function.update x i b) = 0 from hb]; simp)
    · have ha' : α (Function.update x i a) = 0 := ha
      have hab' : α (Function.update x i (a + b)) = 0 := hab
      show α _ = 0
      rw [h, ha'] at hab'
      simpa using hab'
    · have hb' : α (Function.update x i b) = 0 := hb
      have hab' : α (Function.update x i (a + b)) = 0 := hab
      show α _ = 0
      rw [h, hb'] at hab'
      simpa using hab'
  · have hc : ∀ c : G i, α (Function.update x i c) = α x := fun c => hα.1 _ _ fun j hj => by
      have : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update_of_ne this]
    refine ⟨fun ha hb => ?_, fun ha hab => ?_, fun hb hab => ?_⟩
    · show α _ = 0
      rw [hc]; have : α (Function.update x i a) = 0 := ha; rwa [hc] at this
    · show α _ = 0
      rw [hc]; have : α (Function.update x i a) = 0 := ha; rwa [hc] at this
    · show α _ = 0
      rw [hc]; have : α (Function.update x i b) = 0 := hb; rwa [hc] at this

lemma isTripleClosed_inter {S T : Set (∀ i, G i)} (hS : IsTripleClosed S) (hT : IsTripleClosed T) :
    IsTripleClosed (S ∩ T) := by
  intro i x a b
  obtain ⟨s1, s2, s3⟩ := hS i x a b
  obtain ⟨t1, t2, t3⟩ := hT i x a b
  exact ⟨fun ha hb => ⟨s1 ha.1 hb.1, t1 ha.2 hb.2⟩, fun ha hab => ⟨s2 ha.1 hab.1, t2 ha.2 hab.2⟩,
    fun hb hab => ⟨s3 hb.1 hab.1, t3 hb.2 hab.2⟩⟩

end QrPair

section SingleStep

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical

/-- **`simext-singlestepprop`** ([Mil26] L879-L929), Simultaneous extension, single step. `Dom = V ∩ ({α = 0} ∪ U^{(I^c)} ×
G_I)` is the extension domain `V ∩ (∩_{J_i ⊆ I^c} {α γ_i = 0} × G_{I^c ∖ J_i})` (`α γ_i = 0` iff `α = 0` or `γ_i = 0`). The
unique multilinear `Θ` on `Dom` agrees with `φ` on `V ∩ {α = 0}` and with `ψ` on `V ∩ U`.

Deviations from the printed statement: (1) `I^c ≠ ∅` is assumed (`hIc`): for `I = [k]` the printed hypothesis is vacuous and the
conclusion is false (see the module docstring); (2) `η ≤ p^{-C(r+1)}` (the printed statement has this form); (3) the constant `C`
depends on `k` only and precedes `p`; (4) `β, γ` are homogeneous with `r` components each. -/
theorem simext_singlestep (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)), Iᶜ.Nonempty → ∀ (α : (∀ i, G i) → ZMod p), IsFormOn p I α → ∀ (r : ℕ)
      (β γ : MixedLinearMap p G r), β.IsHomogeneous → γ.IsHomogeneous → ∀ η : ℝ, 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ →
      (∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p η α (pairMap (β.append γ) d ab.1 ab.2)).card : ℝ) ≤
          η * (Fintype.card (G d) : ℝ) ^ 2) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ → IsMultilinearOn γ.zeroSet ψ →
      (∀ x ∈ β.zeroSet, α x = 0 → x ∈ γ.zeroSet → φ x = ψ x) →
      ∃ Θ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ ({x | α x = 0} ∪ γ.subZeroSet Iᶜ)) Θ ∧
        (∀ x ∈ β.zeroSet, α x = 0 → Θ x = φ x) ∧ (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Θ x = ψ x) ∧
        ∀ Θ' : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ ({x | α x = 0} ∪ γ.subZeroSet Iᶜ)) Θ' →
          (∀ x ∈ β.zeroSet, α x = 0 → Θ' x = φ x) → (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Θ' x = ψ x) →
          ∀ x ∈ β.zeroSet ∩ ({x | α x = 0} ∪ γ.subZeroSet Iᶜ), Θ' x = Θ x := by
  obtain ⟨C0, hmain⟩ := glue_main k hk
  refine ⟨C0 + 1, ?_⟩
  intro p _ G _ _ _ H _ _ I hIc α hα r β γ hβh hγh η hη0 hηC hpair φ ψ hφ hψ hagree
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hη1 : η ≤ 1 / 2 := by
    refine hηC.trans ?_
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ ((C0 + 1) * (r + 1)) := pow_le_pow_right₀ hp1 (by nlinarith [Nat.zero_le (C0 * r)])
  have hη2 : 2 * η ≤ ((p : ℝ) ^ (C0 * (r + 1)))⁻¹ := by
    have h1 : 2 * η ≤ p * η := by nlinarith
    have h2 : (p : ℝ) * ((p : ℝ) ^ ((C0 + 1) * (r + 1)))⁻¹ ≤ ((p : ℝ) ^ (C0 * (r + 1)))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      rw [← pow_succ']
      exact pow_le_pow_right₀ hp1 (by nlinarith [Nat.zero_le (C0 * r)])
    calc 2 * η ≤ p * η := h1
      _ ≤ (p : ℝ) * ((p : ℝ) ^ ((C0 + 1) * (r + 1)))⁻¹ := mul_le_mul_of_nonneg_left hηC (by positivity)
      _ ≤ _ := h2
  obtain ⟨d₀, hd₀⟩ := hIc
  have hd₀' : d₀ ∉ I := by simpa using hd₀
  have hqr := qr_of_pair hα (β.append γ) hd₀' hη0 (by linarith) (hpair d₀ hd₀')
  have hpair' : ∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p (2 * η) α (pairMap (β.append γ) d ab.1 ab.2)).card : ℝ) ≤
        (2 * η) * (Fintype.card (G d) : ℝ) ^ 2 := by
    intro d hd
    have hsub : (univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p (2 * η) α (pairMap (β.append γ) d ab.1 ab.2)) ⊆
        univ.filter fun ab : G d × G d => ¬ IsQuasirandomWrt p η α (pairMap (β.append γ) d ab.1 ab.2) := by
      intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact fun h => hab fun μ => lt_trans (h μ) (by linarith)
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
    have h2 := hpair d hd
    have h3 : 0 ≤ η * (Fintype.card (G d) : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨Φ, hΦm, hP1, hP2, hP3⟩ := hmain p G H I α hα r β γ hβh hγh (2 * η) (by linarith) hη2 hqr hpair' φ ψ hφ hψ
    hagree
  -- the glued map
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (∀ i, G i) → H, Θ = fun x => if x ∈ β.zeroSet ∧ α x = 0 then φ x else Φ x := ⟨_, rfl⟩
  have hΘ2 : ∀ x ∈ β.zeroSet, α x = 0 → Θ x = φ x := fun x hx hx0 => by
    rw [hΘ]; simp [hx, hx0]
  have hΘ1 : ∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, Θ x = Φ x := by
    intro x hx
    by_cases hx0 : α x = 0
    · rw [hΘ2 x hx.1 hx0, hP1 x hx hx0]
    · rw [hΘ]; simp [hx0]
  have hdom : β.zeroSet ∩ ({x | α x = 0} ∪ γ.subZeroSet Iᶜ) =
      (β.zeroSet ∩ {x | α x = 0}) ∪ (β.zeroSet ∩ γ.subZeroSet Iᶜ) := Set.inter_union_distrib_left _ _ _
  have hT2 : IsTripleClosed (β.zeroSet ∩ {x | α x = 0}) :=
    isTripleClosed_inter (isTripleClosed_zeroSet β) (isTripleClosed_form_zero hα)
  have hT1 : IsTripleClosed (β.zeroSet ∩ γ.subZeroSet Iᶜ) := by
    rw [← zeroSet_W β γ I]; exact isTripleClosed_zeroSet _
  refine ⟨Θ, ?_, hΘ2, ?_, ?_⟩
  · rw [hdom]
    refine isMultilinearOn_union hT2 hT1 ?_ ?_
    · intro i x a b ha hb hab
      rw [hΘ2 _ ha.1 ha.2, hΘ2 _ hb.1 hb.2, hΘ2 _ hab.1 hab.2]
      exact hφ i x a b ha hb hab
    · intro i x a b ha hb hab
      rw [hΘ1 _ ha, hΘ1 _ hb, hΘ1 _ hab]
      exact hΦm i x a b ha hb hab
  · intro x hx
    by_cases hx0 : α x = 0
    · rw [hΘ2 x hx.1 hx0]; exact hagree x hx.1 hx0 hx.2
    · have hxs : x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ := ⟨hx.1, fun j _ => hx.2 j⟩
      rw [hΘ1 x hxs]; exact hP2 x hx
  · intro Θ' hΘ'm hΘ'φ hΘ'ψ x hx
    rw [hdom] at hΘ'm hx
    rcases hx with hx | hx
    · rw [hΘ'φ x hx.1 hx.2, hΘ2 x hx.1 hx.2]
    · have := hP3 Θ' (isMultilinearOn_mono Set.subset_union_right hΘ'm) (fun y hy hy0 => hΘ'φ y hy.1 hy0) hΘ'ψ x hx
      rw [this, hΘ1 x hx]

end SingleStep

end RestrictedAPInverse.Mil26E
