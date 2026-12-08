module

public import RestrictedAPInverse.Mil26E.ConnLayers3

/-!
# [Mil26] §3: the formula of bounded length along a layer path

Claim `claim-formula-length` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1183-L1189):
`claim_formula_length`, from the connected-layers lemma (`connAux_connC`, which works with an active set `I` of coordinates
inside the ambient index type, so no transport to a sub-product is needed) and `exists_formula_of_near`: a path
`x = z_0, …, z_n = y` in the layer gives `θ(x) = ∑_s θ(d_s) + θ(y)` with `d_s = z_s[i_s ↦ (z_s)_{i_s} - (z_{s+1})_{i_s}]`
(multilinearity in the coordinate `i_s`, for points of the slice variety `{M = 0}`), the `d_s` lying in
`{M = 0} ∩ {ρ = 0}` (the set `D_x` of the source).

The list of points is chosen before the map `θ`, as the formula of the source must be independent of the map. The map is
assumed to depend on the coordinates of `I` only (`θ'_{x_{I^c}}` of the source is a map on `G_I`); a path move in a
coordinate outside `I` does not change the value.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Formula

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]

lemma update_eq_of_agree {z y : ∀ i, G i} {i : ι} (hag : ∀ j, j ≠ i → z j = y j) :
    Function.update z i (y i) = y := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, hag j hj]

/-- If two points agree off `i`, a form on `K ∋ i` takes at `z[i ↦ z_i - y_i]` the value `f z - f y`. -/
lemma form_sub_update {K : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p K f) {i : ι} (hi : i ∈ K)
    {z y : ∀ i, G i} (hag : ∀ j, j ≠ i → z j = y j) :
    f (Function.update z i (z i - y i)) = f z - f y := by
  have h := hf.2 i hi z (z i - y i) (y i)
  rw [sub_add_cancel, Function.update_eq_self, update_eq_of_agree hag] at h
  linear_combination -h

/-- The difference point `z[i ↦ z_i - y_i]` of two points of a mixed-linear variety that agree off `i` is in the
variety. -/
lemma zeroSet_sub_update {s : ℕ} (M : MixedLinearMap p G s) {z y : ∀ i, G i} (hz : z ∈ M.zeroSet)
    (hy : y ∈ M.zeroSet) {i : ι} (hag : ∀ j, j ≠ i → z j = y j) :
    Function.update z i (z i - y i) ∈ M.zeroSet := by
  intro j
  by_cases hi : i ∈ M.supp j
  · rw [form_sub_update (M.isFormOn j) hi hag, hz j, hy j, sub_zero]
  · rw [(M.isFormOn j).1 _ z fun k hk => Function.update_of_ne (fun h => hi (by rw [← h]; exact hk)) _ _]
    exact hz j

/-- A path in a layer gives a formula: if `y` is reached from `x` by `n` coordinate moves inside the layer
`{ρ = μ} ∩ {M = 0}`, there is a list of at most `n` points of `{M = 0} ∩ {ρ = 0}` (differences of consecutive points),
independent of the map, with `θ x = ∑ θ(d) + θ y` for every `θ` depending only on the coordinates of `I` and
multilinear on `{M = 0}` in them. -/
theorem exists_formula_of_near {I : Finset ι} {s t' : ℕ} (M : MixedLinearMap p G s)
    (ρ : Fin t' → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) (μ : Fin t' → ZMod p) :
    ∀ (n : ℕ) (x y : ∀ i, G i), Rank.NearIn (connLayer ρ M μ) n x y →
      ∃ L : List (∀ i, G i), L.length ≤ n ∧ (∀ d ∈ L, d ∈ M.zeroSet ∧ ∀ l, ρ l d = 0) ∧
        ∀ θ : (∀ i, G i) → H, (∀ a b : ∀ i, G i, (∀ i ∈ I, a i = b i) → θ a = θ b) →
          IsMultilinearOnCoords (I : Set ι) M.zeroSet θ → θ x = (L.map θ).sum + θ y := by
  intro n
  induction n with
  | zero =>
    intro x y h
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], le_rfl, by simp, fun θ _ _ => by simp⟩
  | succ n ih =>
    intro x y ⟨z, hxz, hz, hy, hstep⟩
    obtain ⟨L, hL, hLm, hLθ⟩ := ih x z hxz
    rcases hstep with rfl | ⟨i, hi⟩
    · exact ⟨L, by omega, hLm, hLθ⟩
    · by_cases hiI : i ∈ I
      · refine ⟨(Function.update z i (z i - y i)) :: L, by simp; omega, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · refine ⟨zeroSet_sub_update M hz.2 hy.2 hi, fun l => ?_⟩
            rw [form_sub_update (hρ l) hiI hi, hz.1 l, hy.1 l, sub_self]
          · exact hLm d hd
        · intro θ hdep hθ
          have h1 := hLθ θ hdep hθ
          have hb : Function.update z i (y i) ∈ M.zeroSet := by
            rw [update_eq_of_agree hi]; exact hy.2
          have hab : Function.update z i (z i - y i + y i) ∈ M.zeroSet := by
            rw [sub_add_cancel, Function.update_eq_self]; exact hz.2
          have h2 := hθ i hiI z (z i - y i) (y i) (zeroSet_sub_update M hz.2 hy.2 hi) hb hab
          rw [update_eq_of_agree hi, sub_add_cancel, Function.update_eq_self] at h2
          rw [List.map_cons, List.sum_cons, h1, ← h2]
          abel
      · refine ⟨L, by omega, hLm, fun θ hdep hθ => ?_⟩
        have h1 := hLθ θ hdep hθ
        have : θ z = θ y := hdep z y fun k hk => hi k (fun h => hiI (h ▸ hk))
        rw [h1, this]

/-- **`nonvanishing-or-variety-dichotomy` (`claim-formula-length`)** ([Mil26] L1183-L1189) for one slice. Let `M` be the
(sliced) mixed-linear map of the slice variety `V_{x_{I^c}} ∩ {β = 0}` (supports in `I`, constant components vanishing),
`ρ` forms on `I` that are `η`-quasirandom with respect to `M`, with `η ≤ p^{-C(t'+s+1)}` (`C = connC |I|`, the constant
of the connected-layers lemma, depending on `|I|` only), and `e` a point of `{M = 0}` with the same value of `ρ` as `y` and
the same coordinates outside `I` (the point `e'` of the source). Then there are at most `(|I|+2)^2 ≤ (k+2)^2` points
`d` of `{M = 0} ∩ {ρ = 0}` (the differences of consecutive points of a path from `y` to `e` in the layer, independent of
the map) with `θ(y) = ∑ θ(d)` for every `θ` that depends on the coordinates of `I` only, is multilinear on `{M = 0}`
in them and vanishes at `e`. -/
theorem claim_formula_length {I : Finset ι} {s t' : ℕ} (M : MixedLinearMap p G s) (hM : ∀ j, M.supp j ⊆ I)
    (hMc : ∀ j, M.supp j = ∅ → ∀ x, M.comp j x = 0) (ρ : Fin t' → (∀ i, G i) → ZMod p)
    (hρ : ∀ l, IsFormOn p I (ρ l)) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ ((p : ℝ) ^ (connC I.card * (t' + s + 1)))⁻¹) (hqr : IsQuasirandomMapWrt p η ρ M)
    {y e : ∀ i, G i} (hy : y ∈ M.zeroSet) (he : e ∈ M.zeroSet) (hρe : ∀ l, ρ l y = ρ l e)
    (hag : ∀ i ∉ I, y i = e i) :
    ∃ L : List (∀ i, G i), L.length ≤ (I.card + 2) ^ 2 ∧ (∀ d ∈ L, d ∈ M.zeroSet ∧ ∀ l, ρ l d = 0) ∧
      ∀ θ : (∀ i, G i) → H, (∀ a b : ∀ i, G i, (∀ i ∈ I, a i = b i) → θ a = θ b) →
        IsMultilinearOnCoords (I : Set ι) M.zeroSet θ → θ e = 0 → θ y = (L.map θ).sum := by
  obtain ⟨-, hnear⟩ := connAux_connC p G I.card I rfl t' s ρ M hρ hM hMc η hη0 hη hqr (fun l => ρ l y)
  have hn := hnear y ⟨fun l => rfl, hy⟩ e ⟨fun l => (hρe l).symm, he⟩ hag
  obtain ⟨L, hL, hLm, hLθ⟩ := exists_formula_of_near (H := H) M ρ hρ (fun l => ρ l y) _ y e hn
  exact ⟨L, hL, hLm, fun θ hdep hθ he0 => by rw [hLθ θ hdep hθ, he0, add_zero]⟩

end Formula

end RestrictedAPInverse.Mil26E
