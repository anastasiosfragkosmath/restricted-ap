module

public import RestrictedAPInverse.Mil26E.AlmostMultilinear

/-!
# [Mil26] §4: `almost-multilinear-maps` with the per-base-point count taken inside the slice

Reading adopted for `Mil26E.almost_multilinear_maps`: per good base point `a`, at least `(1 - ε)|G_d|²`
pairs `(x, y) ∈ G_d²` give a respected triple inside `A`. For a variety `V = {β = 0}` this is unsatisfiable whenever
the slice `V_a ⊆ G_d` is a proper subgroup (then at most `|V_a|² ≤ |G_d|²/p` pairs can give a triple inside `A ⊆ V`,
while `(1 - ε)|G_d|² > |G_d|²/p`); it can hold for most base points only if `V_a = G_d` for most `a ∈ V^{([k]∖{d})}`, which
fails for every variety with a component that depends on `d` and on another coordinate non-degenerately (for example
`V = {x_1 · x_2 = 0}`, `d = 2`). The consumer, the step `gluing-and-global-extension` of `simext-singlestepprop`, has a general
`V`; so it needs the count taken inside `V_a`, which is what the printed statement says (L831: "respects all but at most
`ε|G_d|²` additive triples in `A_a`", and `V_a` is closed under additive triples): `almost_multilinear_maps_weak`
(in `SimExtAlmostMain`), the version in which a base point is good if at most `ε|G_d|²` pairs `(x, y) ∈ V_a²` do not
give a respected triple. The proof is that of `almost_multilinear_maps`: here `slice_core_weak` is `slice_core` with the
weaker count, and `slice_choice_weak` is `slice_choice` with it.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section SliceCoreWeak

variable {T : Type*} [AddCommGroup T] [Fintype T] [DecidableEq T]

open Classical in
/-- `slice_core` with the count taken inside the subgroup: `U ≤ T` a subgroup with `|T| ≤ M |U|`, `R` a relation on `T`
contained in `U`, with at least `|U|² - ε|T|²` related pairs. -/
lemma slice_core_weak (U : AddSubgroup T) (M ε : ℝ) (hε : 0 < ε) (hM : (Fintype.card T : ℝ) ≤ M * Nat.card U)
    (hεM : ε * M ^ 2 < 1 / 64) (R : T → T → Prop)
    (hRU : ∀ x y, R x y → x ∈ U ∧ y ∈ U ∧ x + y ∈ U)
    (hcount : (Nat.card U : ℝ) ^ 2 - ε * (Fintype.card T : ℝ) ^ 2 ≤ (univ.filter fun q : T × T => R q.1 q.2).card) :
    ∃ S : Finset T, (∀ s ∈ S, s ∈ U ∧ ∃ y, R s y) ∧
      (1 - Real.sqrt (ε * M ^ 2)) * (Nat.card U : ℝ) ≤ S.card ∧
      ∀ (H : Type) [AddCommGroup H] (φ : T → H), (∀ x y, R x y → φ x + φ y = φ (x + y)) →
        ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S → φ s + φ t = φ (s + t) := by
  have hε' : 0 < ε * M ^ 2 := by
    rcases eq_or_ne M 0 with h | h
    · exfalso
      have hN : (0 : ℝ) < Fintype.card T := by
        have : 0 < Fintype.card T := Fintype.card_pos
        exact_mod_cast this
      rw [h] at hM; simp at hM
    · positivity
  set ε' := ε * M ^ 2 with hε'def
  let P' : Finset (U × U) := univ.filter fun q => R q.1.1 q.2.1
  have hcardU : (Nat.card U : ℝ) = (Fintype.card U : ℝ) := by rw [Nat.card_eq_fintype_card]
  have hP'card : ((univ.filter fun q : T × T => R q.1 q.2).card : ℝ) = P'.card := by
    have : (univ.filter fun q : T × T => R q.1 q.2).card = P'.card := by
      refine Finset.card_bij (fun q hq => ?_) ?_ ?_ ?_
      · have := (Finset.mem_filter.1 hq).2
        exact (⟨q.1, (hRU _ _ this).1⟩, ⟨q.2, (hRU _ _ this).2.1⟩)
      · intro q hq
        simpa [P'] using (Finset.mem_filter.1 hq).2
      · intro a ha b hb h
        have := congrArg (fun z : U × U => ((z.1 : T), (z.2 : T))) h
        simpa using this
      · intro b hb
        have hb' : R b.1.1 b.2.1 := by simpa [P'] using hb
        exact ⟨(b.1.1, b.2.1), by simpa using hb', rfl⟩
    exact_mod_cast this
  have hTU : (Fintype.card U : ℝ) ≤ Fintype.card T := by
    exact_mod_cast (Fintype.card_subtype_le (fun x : T => x ∈ U))
  have hcardT : (Fintype.card T : ℝ) ^ 2 ≤ M ^ 2 * (Fintype.card U : ℝ) ^ 2 := by
    rw [← hcardU] at hTU ⊢
    have h0 : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
    nlinarith
  have hP' : (1 - ε') * (Fintype.card U : ℝ) ^ 2 ≤ P'.card := by
    rw [← hP'card]
    rw [hcardU] at hcount
    have : ε * (Fintype.card T : ℝ) ^ 2 ≤ ε * (M ^ 2 * (Fintype.card U : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hcardT hε.le
    nlinarith
  have hρ8 : Real.sqrt ε' < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  have hS := card_goodRows P' ε' hε' hP'
  set S' := goodRows P' (Real.sqrt ε') with hS'
  refine ⟨S'.image (fun x : U => (x : T)), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨x.2, ?_⟩
    have hsub := goodRows_subset P' (univ.filter fun x : U => ∃ y : U, (x, y) ∈ P') (Real.sqrt ε')
      (by linarith) (fun q hq => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q.2, hq⟩) hx
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hsub).2
    exact ⟨y.1, by simpa [P'] using hy⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hcardU]
    exact hS
  · intro H _ φ hφ s hs t ht hst
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨z, hz, hzxy⟩ := Finset.mem_image.1 hst
    have hφ' : ∀ q ∈ P', (fun u : U => φ u) q.1 + (fun u : U => φ u) q.2 =
        (fun u : U => φ u) (q.1 + q.2) := by
      intro q hq
      have := hφ q.1.1 q.2.1 (by simpa [P'] using hq)
      simpa using this
    obtain ⟨α, hα, _⟩ := exists_unique_additive P' (Real.sqrt ε') (Real.sqrt_nonneg _) hρ8 hS
      (fun u : U => φ u) hφ'
    have hz' : z = x + y := Subtype.val_injective (by simpa using hzxy)
    have := hα x hx
    have := hα y hy
    have := hα z hz
    simp only at *
    have e : α z = α x + α y := by rw [hz']; exact map_add α x y
    rw [hα x hx, hα y hy, hα z hz] at e
    simpa [hz'] using e.symm

end SliceCoreWeak

section SliceChoiceWeak

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

open Classical in
/-- `slice_choice` with the count taken inside the slice `V_a`: at most `ε|G_d|²` pairs `(x, y)` of the slice `V_a²` fail to
give a respected triple. -/
lemma slice_choice_weak (β : MixedLinearMap p G r) (d : ι) (a : ∀ i, G i) (ε : ℝ) (hε : 0 < ε)
    (hεM : ε * ((p : ℝ) ^ r) ^ 2 < 1 / 64) (A : Finset (∀ i, G i)) (hA : ∀ x ∈ A, x ∈ β.zeroSet)
    (R : (d : ι) → (∀ i, G i) → G d → G d → Prop)
    (hR : ∀ d a x y, R d a x y → Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧
      Function.update a d (x + y) ∈ A)
    (had : a d = 0) (ha : a ∈ β.subZeroSet {d}ᶜ)
    (hgood : ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ β.zeroSet ∧
        Function.update a d q.2 ∈ β.zeroSet ∧ ¬ R d a q.1 q.2).card : ℝ) ≤ ε * (Fintype.card (G d) : ℝ) ^ 2) :
    ∃ S : Finset (G d), (∀ s ∈ S, Function.update a d s ∈ A) ∧
      (∀ s ∈ S, Function.update a d s ∈ β.zeroSet) ∧
      (1 - Real.sqrt (ε * ((p : ℝ) ^ r) ^ 2)) * ((fibV β.zeroSet d a).card : ℝ) ≤ S.card ∧
      ∀ (H : Type) [AddCommGroup H] (φ : (∀ i, G i) → H),
        (∀ x y, R d a x y → φ (Function.update a d x) + φ (Function.update a d y) =
          φ (Function.update a d (x + y))) →
        ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S →
          φ (Function.update a d s) + φ (Function.update a d t) = φ (Function.update a d (s + t)) := by
  have hker : ∀ t, t ∈ (fibSliceHom β d a).ker ↔ Function.update a d t ∈ β.zeroSet :=
    mem_ker_fibSliceHom β d a ha
  have hRU : ∀ x y, R d a x y → x ∈ (fibSliceHom β d a).ker ∧ y ∈ (fibSliceHom β d a).ker ∧
      x + y ∈ (fibSliceHom β d a).ker := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := hR d a x y h
    exact ⟨(hker x).2 (hA _ h1), (hker y).2 (hA _ h2), (hker _).2 (hA _ h3)⟩
  set Kf : Finset (G d) := Finset.univ.filter fun t => t ∈ (fibSliceHom β d a).ker with hKf
  have hKfc : (Kf.card : ℝ) = (Nat.card (fibSliceHom β d a).ker : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Kf ×ˢ Kf) (fun q : G d × G d => R d a q.1 q.2)
  have e1 : (Kf ×ˢ Kf).filter (fun q : G d × G d => R d a q.1 q.2) =
      Finset.univ.filter fun q : G d × G d => R d a q.1 q.2 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, hKf, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    exact ⟨(hRU _ _ h).1, (hRU _ _ h).2.1⟩
  have e2 : (Kf ×ˢ Kf).filter (fun q : G d × G d => ¬ R d a q.1 q.2) =
      Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ β.zeroSet ∧
        Function.update a d q.2 ∈ β.zeroSet ∧ ¬ R d a q.1 q.2 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, hKf, Finset.mem_univ, true_and, hker]
    tauto
  rw [e1, e2, Finset.card_product] at hsplit
  have hsplit' : ((Kf.card : ℝ)) * Kf.card = ((Finset.univ.filter fun q : G d × G d => R d a q.1 q.2).card : ℝ) +
      ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ β.zeroSet ∧
        Function.update a d q.2 ∈ β.zeroSet ∧ ¬ R d a q.1 q.2).card : ℝ) := by
    rw [← Nat.cast_mul, ← hsplit, Nat.cast_add]
  obtain ⟨S, hS1, hS2, hS3⟩ := slice_core_weak (fibSliceHom β d a).ker ((p : ℝ) ^ r) ε hε
    (card_le_card_ker β d a) hεM (fun x y => R d a x y) hRU (by
      rw [← hKfc]; nlinarith)
  refine ⟨S, fun s hs => (hR d a s _ (hS1 s hs).2.choose_spec).1, fun s hs => (hker s).1 (hS1 s hs).1, ?_, ?_⟩
  · rw [← card_ker_eq_card_fib β d a had ha]; exact hS2
  · intro H _ φ hφ s hs t ht hst
    exact hS3 H (fun u => φ (Function.update a d u)) hφ s hs t ht hst

end SliceChoiceWeak

end RestrictedAPInverse.Mil26E
