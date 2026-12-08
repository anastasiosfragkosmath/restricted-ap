module

public import RestrictedAPInverse.Mil26F.DisplaysPET
public import RestrictedAPInverse.Mil26E.BasicExt

/-!
# [Mil26] §8: passing to a global multiaffine map
Part of combining the equalities in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2013-L2019): "By Theorem
`basicextensionstheory`, at the cost of passing to a slightly smaller multilinear variety inside `U^{(4)}`, we may without loss of
generality assume that `Ψ` is a global multiaffine map."

`global_multiaffine`: for a homogeneous variety `{β = 0} ⊆ G_{[0,k]}` and `Ψ` affine in direction `0` and multilinear in the
directions `[k]` on it, `Ψ^{lin}(a, y) = Ψ(a, y) - Ψ(0, y)` is multilinear on `{β = 0}` (as `(a, y) ∈ {β = 0}` implies
`(0, y) ∈ {β = 0}`), and `Ψ(0, ·)` is multilinear on the slice `tailSlice β 0`; `basicextensionstheory` at arities `k + 1` and `k`
gives global multilinear `Φ₁, Φ₂` agreeing with these on homogeneous varieties `γ₁`, `γ₂`, and `Ψ' = Φ₁ + Φ₂ ∘ tail` agrees with
`Ψ` on `{γ₁ = 0} ∩ {γ₂ ∘ tail = 0}` (`liftTail`).

Deviation (representation): "affine in direction `G_0`" is the additive-quadruple form `AffineDir0`, the form in which the proof of
`phase4mainres` (L1975-L1980) establishes it; "multilinear in the directions `G_{[k]}`" is `IsMultilinearOnCoords {i | i ≠ 0}`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

namespace CombineGlobal

section Lift

variable {p k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] {s : ℕ}

/-- A mixed-linear map on the tail coordinates `G_{[k]}`, seen as a mixed-linear map on `G_{[0,k]}` (not involving `G_0`). -/
def liftTail (γ : MixedLinearMap p (fun i : Fin k => G i.succ) s) : MixedLinearMap p G s where
  supp j := (γ.supp j).map (Fin.succEmb k)
  comp j x := γ.comp j (Fin.tail x)
  isFormOn j := by
    refine ⟨fun x y hxy => (γ.isFormOn j).1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
    · exact hxy i.succ (Finset.mem_map.2 ⟨i, hi, rfl⟩)
    · obtain ⟨i', hi', hii⟩ := Finset.mem_map.1 hi
      have hii' : i = i'.succ := hii.symm
      subst hii'
      show γ.comp j (Fin.tail (Function.update x i'.succ (a + b))) =
        γ.comp j (Fin.tail (Function.update x i'.succ a)) + γ.comp j (Fin.tail (Function.update x i'.succ b))
      simp only [Fin.tail_update_succ]
      exact (γ.isFormOn j).2 i' hi' (Fin.tail x) a b

lemma mem_liftTail_zeroSet (γ : MixedLinearMap p (fun i : Fin k => G i.succ) s) (x : ∀ i, G i) :
    x ∈ (liftTail γ : MixedLinearMap p G s).zeroSet ↔ Fin.tail x ∈ γ.zeroSet := Iff.rfl

lemma liftTail_isHomogeneous {γ : MixedLinearMap p (fun i : Fin k => G i.succ) s} (h : γ.IsHomogeneous) :
    (liftTail γ : MixedLinearMap p G s).IsHomogeneous := by
  intro j
  obtain ⟨i, hi⟩ := h j
  exact ⟨i.succ, Finset.mem_map.2 ⟨i, hi, rfl⟩⟩

end Lift

section Aux

lemma isMultiaffine_of_multilinear {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*}
    [AddCommGroup H] {f : (∀ i, G i) → H} (hf : IsMultilinearOn Set.univ f) : IsMultiaffine f := by
  intro d x a b c
  have h1 := hf d x (a + b - c) c trivial trivial trivial
  have h2 := hf d x a b trivial trivial trivial
  rw [sub_add_cancel] at h1
  rw [← h2] at h1
  rw [eq_sub_iff_add_eq]
  exact h1

lemma rpow_mono_aux {x D D' : ℝ} (hx : x = 0 ∨ 1 ≤ x) (h : D ≤ D') (hD : 0 < D) : x ^ D ≤ x ^ D' := by
  rcases hx with rfl | hx
  · rw [Real.zero_rpow hD.ne', Real.zero_rpow (by linarith : D' ≠ 0)]
  · exact Real.rpow_le_rpow_of_exponent_le hx h

lemma homog_append {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {r s : ℕ}
    {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} (hβ : β.IsHomogeneous) (hγ : γ.IsHomogeneous) :
    (β.append γ).IsHomogeneous := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

variable {p k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H] {r : ℕ}

lemma update_zero_eq_cons (x : ∀ i, G i) : Function.update x 0 (0 : G 0) = Fin.cons 0 (Fin.tail x) := by
  conv_lhs => rw [← Fin.cons_self_tail x]
  rw [Fin.update_cons_zero]

lemma zero_update_mem {β : MixedLinearMap p G r} {x : ∀ i, G i} (hx : x ∈ β.zeroSet) :
    Function.update x 0 (0 : G 0) ∈ β.zeroSet := by
  intro j
  by_cases h0 : (0 : Fin (k + 1)) ∈ β.supp j
  · exact (β.isFormOn j).map_update_zero h0 x
  · rw [← hx j]
    refine (β.isFormOn j).1 _ _ fun i hi => ?_
    have : i ≠ 0 := fun h => h0 (h ▸ hi)
    exact Function.update_of_ne this _ _

lemma cons_zero_zero_mem {β : MixedLinearMap p G r} (hβ : β.IsHomogeneous) :
    (Fin.cons (0 : G 0) 0 : ∀ i, G i) ∈ β.subZeroSet ({0} : Finset (Fin (k + 1))) := by
  have : (Fin.cons (0 : G 0) 0 : ∀ i, G i) = 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [this]
  exact MixedLinearMap.zeroSet_subset_subZeroSet β _ (MixedLinearMap.zero_mem_zeroSet hβ)

/-- Direction `0`: `Ψ` is affine on the variety (the additive quadruple form). -/
def AffineDir0 (S : Set (∀ i, G i)) (Ψ : (∀ i, G i) → H) : Prop :=
  ∀ (x : ∀ i, G i) (a₁ a₂ a₃ a₄ : G 0), a₁ + a₂ = a₃ + a₄ →
    Function.update x 0 a₁ ∈ S → Function.update x 0 a₂ ∈ S → Function.update x 0 a₃ ∈ S →
    Function.update x 0 a₄ ∈ S →
      Ψ (Function.update x 0 a₁) + Ψ (Function.update x 0 a₂) =
        Ψ (Function.update x 0 a₃) + Ψ (Function.update x 0 a₄)

lemma multilinear_sub_zero {β : MixedLinearMap p G r} {Ψ : (∀ i, G i) → H} (h0 : AffineDir0 β.zeroSet Ψ)
    (hm : IsMultilinearOnCoords {i | i ≠ 0} β.zeroSet Ψ) :
    IsMultilinearOn β.zeroSet (fun x => Ψ x - Ψ (Function.update x 0 (0 : G 0))) := by
  intro i x a b ha hb hab
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_idem]
    have := h0 x a b (a + b) 0 (by abel) ha hb hab (by simpa using zero_update_mem ha)
    rw [sub_add_sub_comm, this]
    abel
  · have hm' := hm i hi x a b ha hb hab
    have hc : ∀ c : G i, Function.update (Function.update x i c) 0 (0 : G 0) =
        Function.update (Function.update x 0 (0 : G 0)) i c := fun c =>
      Function.update_comm hi _ _ _
    have hm'' := hm i hi (Function.update x 0 0) a b
      (by rw [← hc]; exact zero_update_mem ha) (by rw [← hc]; exact zero_update_mem hb)
      (by rw [← hc]; exact zero_update_mem hab)
    beta_reduce
    rw [hc, hc, hc]
    rw [sub_add_sub_comm, hm', hm'']

lemma multilinear_cons_zero {β : MixedLinearMap p G r} (hβ : β.IsHomogeneous) {Ψ : (∀ i, G i) → H}
    (hm : IsMultilinearOnCoords {i | i ≠ 0} β.zeroSet Ψ) :
    IsMultilinearOn (tailSlice (k := k) β 0).zeroSet (fun w => Ψ (Fin.cons 0 w)) := by
  intro i w a b ha hb hab
  have hz := cons_zero_zero_mem hβ
  rw [mem_tailSlice_zeroSet_iff β 0 hz] at ha hb hab
  simp only [Fin.cons_update] at ha hb hab ⊢
  exact hm i.succ (Fin.succ_ne_zero i) _ a b ha hb hab

end Aux

section Main

/-- **Global multiaffine replacement** ([Mil26] L2018-L2019, "we may without loss of generality assume that `Ψ` is a global
multiaffine map"). Let `{β = 0} ⊆ G_{[0,k]}` be a homogeneous variety of codimension `r` and `Ψ` affine in direction `0` and
multilinear in the directions `[k]` on it. Then there are a global multiaffine `Ψ'` and a homogeneous variety
`{γ = 0} ⊆ {β = 0}` of codimension at most `C (2r)^D`, `C, D > 0` depending on `k` only, on which `Ψ' = Ψ`. -/
theorem global_multiaffine (k : ℕ) (hk : 1 ≤ k) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous → ∀ Ψ : (∀ i, G i) → H,
        AffineDir0 β.zeroSet Ψ → IsMultilinearOnCoords {i | i ≠ 0} β.zeroSet Ψ →
          ∃ Ψ' : (∀ i, G i) → H, IsMultiaffine Ψ' ∧
            ∃ (r' : ℕ) (γ : MixedLinearMap p G r'), γ.IsHomogeneous ∧ (r' : ℝ) ≤ C * (2 * (r : ℝ)) ^ D ∧
              γ.zeroSet ⊆ {x | x ∈ β.zeroSet ∧ Ψ' x = Ψ x} := by
  obtain ⟨C₁, D₁, hC₁, hD₁, H₁⟩ := Mil26E.basicextensionstheory (k + 1)
  obtain ⟨C₂, D₂, hC₂, hD₂, H₂⟩ := Mil26E.basicextensionstheory k
  refine ⟨C₁ + C₂, max D₁ D₂, by positivity, lt_max_of_lt_left hD₁, ?_⟩
  intro p _ G _ _ _ H _ _ r β hβ Ψ h0 hm
  obtain ⟨Φ₁, hΦ₁, r₁, γ₁, hγ₁h, hr₁, hγ₁⟩ := H₁ p G H r β hβ _ (multilinear_sub_zero h0 hm)
  obtain ⟨Φ₂, hΦ₂, r₂, γ₂, hγ₂h, hr₂, hγ₂⟩ := H₂ p (fun i : Fin k => G i.succ) H r (tailSlice β 0)
    (tailSlice_isHomogeneous hk β 0) _ (multilinear_cons_zero hβ hm)
  refine ⟨fun x => Φ₁ x + Φ₂ (Fin.tail x), ?_, r₁ + r₂, γ₁.append (liftTail γ₂),
    homog_append hγ₁h (liftTail_isHomogeneous hγ₂h), ?_, ?_⟩
  · intro d x a b c
    rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨i, rfl⟩
    · have e : ∀ z : G 0, Fin.tail (Function.update x 0 z) = Fin.tail x := fun z => Fin.tail_update_zero _ _
      simp only [e]
      rw [isMultiaffine_of_multilinear hΦ₁ 0 x a b c]
      abel
    · have e : ∀ z : G i.succ, Fin.tail (Function.update x i.succ z) = Function.update (Fin.tail x) i z :=
        fun z => Fin.tail_update_succ _ _ _
      simp only [e]
      rw [isMultiaffine_of_multilinear hΦ₁ i.succ x a b c, isMultiaffine_of_multilinear hΦ₂ i (Fin.tail x) a b c]
      abel
  · have h1 : (r₁ : ℝ) + r₂ ≤ (C₁ + C₂) * (2 * (r : ℝ)) ^ (max D₁ D₂) := by
      have hx : (2 * (r : ℝ)) = 0 ∨ 1 ≤ 2 * (r : ℝ) := by
        rcases Nat.eq_zero_or_pos r with h | h
        · left; simp [h]
        · right; have : (1 : ℝ) ≤ r := by exact_mod_cast h
          linarith
      have m1 := rpow_mono_aux hx (le_max_left D₁ D₂) hD₁
      have m2 := rpow_mono_aux hx (le_max_right D₁ D₂) hD₂
      nlinarith [mul_le_mul_of_nonneg_left m1 hC₁.le, mul_le_mul_of_nonneg_left m2 hC₂.le]
    exact_mod_cast h1
  · intro x hx
    rw [MixedLinearMap.zeroSet_append] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hxβ, e1⟩ := hγ₁ hx1
    obtain ⟨-, e2⟩ := hγ₂ hx2
    refine ⟨hxβ, ?_⟩
    show Φ₁ x + Φ₂ (Fin.tail x) = Ψ x
    rw [update_zero_eq_cons] at e1
    rw [e1, e2]
    abel

end Main

end CombineGlobal

end RestrictedAPInverse.Mil26F
