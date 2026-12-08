module

public import RestrictedAPInverse.Mil26E.VanishQrSub
public import RestrictedAPInverse.Mil26E.ConnLayers3

/-!
# [Mil26] §3: vanishing MM-maps, vanishing on a good slice

Source passage (arXiv:2609.33733v2/multihom2.tex L868):

* `vanishingmmmaps`, vanishing on slices:`vanishing_on_slices`, with `vanishing_core` (the argument for data supported
  on a coordinate set `I`: connected layers for the points `a^{(t)}`, then `qr_unique_sub` once for each component of
  `α₁`, freeing one component at a time) and the arithmetic `eta_le_thr` (the threshold of
  `Mil26.eq.qrConditionForExtensions` is below `p^{-vsC k (R+1)}`).

The slice stays on the original index type, with the sliced coordinates irrelevant. The constant
components of the slice vanish because `y ∈ V^{(I^c)}`; this is the invariant used in place of homogeneity.
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Core

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- The constant of `vanishing_core` for `k` active coordinates: it dominates the constant of the connected layers
lemma (`connC k`) and what is needed to be below the threshold of `eq.qrConditionForExtensions`. -/
def vsC (k : ℕ) : ℕ := connC k + (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3) + 2 * k ^ 2

lemma connC_le_vsC (k : ℕ) : connC k ≤ vsC k := by unfold vsC; omega

lemma append_comp_left {r s : ℕ} (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s) (i : Fin r) (x : ∀ i, G i) :
    (β.append γ).comp (Fin.castAdd s i) x = β.comp i x := by
  simp [MixedLinearMap.append]

lemma append_comp_right {r s : ℕ} (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s) (j : Fin s)
    (x : ∀ i, G i) : (β.append γ).comp (Fin.natAdd r j) x = γ.comp j x := by
  simp [MixedLinearMap.append]

lemma sum_append_comp {r s : ℕ} (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s) (μ : Fin (r + s) → ZMod p)
    (x : ∀ i, G i) : ∑ i, μ i * (β.append γ).comp i x =
      ∑ i : Fin r, μ (Fin.castAdd s i) * β.comp i x + ∑ j : Fin s, μ (Fin.natAdd r j) * γ.comp j x := by
  rw [Fin.sum_univ_add]
  simp only [append_comp_left, append_comp_right]

/-- The elementary consequence of quasirandomness of the pair `(α₁, α₂)`: a combination with a nonzero coefficient
vector is small. -/
lemma qr_comb {r₁ r₂ s : ℕ} {A₁ : Fin r₁ → (∀ i, G i) → ZMod p} {A₂ : Fin r₂ → (∀ i, G i) → ZMod p}
    {B : MixedLinearMap p G s} {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η (Fin.append A₁ A₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) B)
    (c : Fin r₁ → ZMod p) (c₂ : Fin r₂ → ZMod p) (hc : c ≠ 0 ∨ c₂ ≠ 0) (ν : Fin s → ZMod p) :
    ‖𝔼 x, ep p (∑ l, c l * A₁ l x + ∑ l, c₂ l * A₂ l x + ∑ j, ν j * B.comp j x)‖ < η := by
  have hne : (Fin.append c c₂ : Fin (r₁ + r₂) → ZMod p) ≠ 0 := by
    intro h
    rcases hc with hc | hc
    · apply hc
      funext l
      have := congrFun h (Fin.castAdd r₂ l)
      simpa using this
    · apply hc
      funext l
      have := congrFun h (Fin.natAdd r₁ l)
      simpa using this
  have h := hqr _ hne ν
  have e : ∀ x, ∑ l, (Fin.append c c₂ : Fin (r₁ + r₂) → ZMod p) l *
      (Fin.append A₁ A₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l x =
      ∑ l, c l * A₁ l x + ∑ l, c₂ l * A₂ l x := by
    intro x
    rw [Fin.sum_univ_add]
    simp
  simpa only [e] using h

/-- Arithmetic of the constant: `η ≤ p^{-vsC k (R+1)}` is below the threshold `qrExtThreshold p k m` of
`Mil26.eq.qrConditionForExtensions` for `m ≤ R`, `k ≥ 1`. -/
lemma eta_le_thr {k m R : ℕ} (hk : 1 ≤ k) (hmR : m ≤ R) {η : ℝ}
    (hη : η ≤ ((p : ℝ) ^ (vsC k * (R + 1)))⁻¹) : η ≤ qrExtThreshold p k m := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  refine hη.trans ?_
  unfold qrExtThreshold
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set e : ℕ := (2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3) with he
  have h1 : 2 * k ^ 2 < 2 ^ (2 * k ^ 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * k ^ 2) ≤ p ^ (2 * k ^ 2) := Nat.pow_le_pow_left hp _
  have h3 : e + 2 * k ^ 2 ≤ vsC k * (R + 1) := by
    have : (2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3) ≤ (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3) * (R + 1) := by
      calc (2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)
          = (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3) * (m + 1) := by ring
        _ ≤ (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3) * (R + 1) := by
          apply Nat.mul_le_mul_left; omega
    unfold vsC
    nlinarith [Nat.zero_le (connC k * (R + 1)), Nat.zero_le (2 * k ^ 2 * R)]
  have h4 : (2 * k ^ 2) * p ^ e ≤ p ^ (vsC k * (R + 1)) := by
    calc (2 * k ^ 2) * p ^ e ≤ p ^ (2 * k ^ 2) * p ^ e := Nat.mul_le_mul_right _ (h1.le.trans h2)
      _ = p ^ (e + 2 * k ^ 2) := by rw [← pow_add]; ring_nf
      _ ≤ p ^ (vsC k * (R + 1)) := Nat.pow_le_pow_right (by omega) h3
  have h5 : (2 * (k : ℝ) ^ 2) * (p : ℝ) ^ e ≤ (p : ℝ) ^ (vsC k * (R + 1)) := by exact_mod_cast h4
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := by positivity
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
  rw [one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
  linarith

lemma inv_pow_anti {a b : ℕ} (hab : a ≤ b) {η : ℝ} (hη : η ≤ ((p : ℝ) ^ b)⁻¹) : η ≤ ((p : ℝ) ^ a)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine hη.trans ?_
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le hab)

/-- **Core of `vanishingmmmaps` (`vanishing-on-slices`)** ([Mil26] L868), for data supported on a set `I ≠ ∅` of
coordinates: `(A₁, A₂)` (forms on `I`) `η`-quasirandom with respect to `B` (supports in `I`, constant components
vanish), `ψ` multilinear on `{B = 0}` in the coordinates of `I`, vanishing on `{B = 0} ∩ {A₁ = 0}` and on
`{B = 0} ∩ {A₂ = 0}`; then `ψ = 0` on `{B = 0}`. Proof: the connected layers lemma gives points `a^{(t)}` of
`{B = 0} ∩ {A₂ = 0}` with `A₁(a^{(t)}) = e_t`, and `qr_unique_sub` is applied once for each `t`, one component of
`A₁` at a time. -/
theorem vanishing_core (I : Finset ι) (hI : I.Nonempty) {r₁ r₂ s : ℕ}
    {A₁ : Fin r₁ → (∀ i, G i) → ZMod p} {A₂ : Fin r₂ → (∀ i, G i) → ZMod p}
    (hA₁ : ∀ l, IsFormOn p I (A₁ l)) (hA₂ : ∀ l, IsFormOn p I (A₂ l))
    (B : MixedLinearMap p G s) (hB : ∀ j, B.supp j ⊆ I) (hBc : ∀ j, B.supp j = ∅ → ∀ x, B.comp j x = 0)
    {η : ℝ} (hη : η ≤ ((p : ℝ) ^ (vsC I.card * (r₁ + r₂ + s + 1)))⁻¹)
    (hqr : IsQuasirandomMapWrt p η (Fin.append A₁ A₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) B)
    (ψ : (∀ i, G i) → H) (hψd : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ x = ψ y)
    (hψ : IsMultilinearOnCoords (↑I : Set ι) B.zeroSet ψ)
    (h1 : ∀ x ∈ B.zeroSet, (∀ l, A₁ l x = 0) → ψ x = 0)
    (h2 : ∀ x ∈ B.zeroSet, (∀ l, A₂ l x = 0) → ψ x = 0) :
    ∀ x ∈ B.zeroSet, ψ x = 0 := by
  classical
  have hk : 1 ≤ I.card := Finset.card_pos.2 hI
  let αA : MixedLinearMap p G r₂ := ⟨fun _ => I, A₂, hA₂⟩
  -- the points `a^{(t)}`
  have hpt : ∀ t : Fin r₁, ∃ a, a ∈ B.zeroSet ∧ (∀ l, A₂ l a = 0) ∧ ∀ j, A₁ j a = if j = t then 1 else 0 := by
    intro t
    have hη0 : 0 < η := by
      have hne : (Pi.single t 1 : Fin r₁ → ZMod p) ≠ 0 := by
        intro h
        have := congrFun h t
        simp at this
      exact lt_of_le_of_lt (norm_nonneg _) (qr_comb hqr (Pi.single t 1) 0 (Or.inl hne) 0)
    have hηC : η ≤ ((p : ℝ) ^ (connC I.card * (r₁ + (s + r₂) + 1)))⁻¹ := by
      refine inv_pow_anti ?_ hη
      have := connC_le_vsC I.card
      nlinarith
    have hqr' : IsQuasirandomMapWrt p η A₁ (B.append αA) := by
      intro μ hμ ν
      have := qr_comb hqr μ (fun j => ν (Fin.natAdd s j)) (Or.inl hμ) (fun j => ν (Fin.castAdd r₂ j))
      have e : ∀ x, ∑ j, ν j * (B.append αA).comp j x =
          ∑ j : Fin r₂, ν (Fin.natAdd s j) * A₂ j x + ∑ j : Fin s, ν (Fin.castAdd r₂ j) * B.comp j x := by
        intro x
        rw [sum_append_comp]
        rw [add_comm]
      simp only [e]
      convert this using 4
      ring
    have hsupp : ∀ j, (B.append αA).supp j ⊆ I := by
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa [MixedLinearMap.append] using hB j
      · simp [MixedLinearMap.append, αA]
    have hcon : ∀ j, (B.append αA).supp j = ∅ → ∀ x, (B.append αA).comp j x = 0 := by
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro h x
        simp only [MixedLinearMap.append, Fin.append_left] at h ⊢
        exact hBc j h x
      · intro h
        exfalso
        simp [MixedLinearMap.append, αA] at h
        exact hI.ne_empty h
    obtain ⟨⟨a, ha⟩, -⟩ := connAux_connC p G I.card I rfl r₁ (s + r₂) A₁ (B.append αA) hA₁ hsupp hcon η hη0 hηC
      hqr' (Pi.single t 1)
    refine ⟨a, ?_, ?_, ?_⟩
    · have := ha.2
      rw [MixedLinearMap.zeroSet_append] at this
      exact this.1
    · have := ha.2
      rw [MixedLinearMap.zeroSet_append] at this
      exact this.2
    · intro j
      have := ha.1 j
      rw [this]
      by_cases hj : j = t
      · subst hj; simp
      · simp [hj]
  -- induction on the number of freed components
  have key : ∀ t : ℕ, t ≤ r₁ → ∀ x ∈ B.zeroSet, (∀ j : Fin r₁, t ≤ j.val → A₁ j x = 0) → ψ x = 0 := by
    intro t
    induction t with
    | zero => intro _ x hx hxj; exact h1 x hx fun l => hxj l (Nat.zero_le _)
    | succ t ih =>
      intro ht x hx hxj
      have ht' : t < r₁ := ht
      set tt : Fin r₁ := ⟨t, ht'⟩ with htt
      let Ac : MixedLinearMap p G r₁ :=
        ⟨fun _ => I, fun j x => (if tt < j then (1 : ZMod p) else 0) * A₁ j x,
          fun j => isFormOn_const_mul (hA₁ j) _⟩
      let M : MixedLinearMap p G (s + r₁) := B.append Ac
      have hMsupp : ∀ j, M.supp j ⊆ I := by
        intro j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa [M, MixedLinearMap.append] using hB j
        · simp [M, MixedLinearMap.append, Ac]
      have hMz : ∀ y, y ∈ M.zeroSet ↔ y ∈ B.zeroSet ∧ ∀ j : Fin r₁, tt < j → A₁ j y = 0 := by
        intro y
        simp only [M, MixedLinearMap.zeroSet_append, Set.mem_inter_iff]
        refine and_congr Iff.rfl ⟨fun h j hj => ?_, fun h j => ?_⟩
        · have := h j
          simpa [Ac, hj] using this
        · by_cases hj : tt < j
          · simp [Ac, hj, h j hj]
          · simp [Ac, hj]
      have hqrM : ∀ μ : Fin (s + r₁) → ZMod p,
          ‖𝔼 y, ep p (A₁ tt y + ∑ i, μ i * M.comp i y)‖ < qrExtThreshold p I.card (s + r₁) := by
        intro μ
        refine lt_of_lt_of_le ?_ (eta_le_thr hk (m := s + r₁) (R := r₁ + r₂ + s) (by omega) hη)
        set c : Fin r₁ → ZMod p :=
          fun j => (if j = tt then 1 else 0) + μ (Fin.natAdd s j) * (if tt < j then 1 else 0) with hc
        have hcne : c ≠ 0 := by
          intro h
          have := congrFun h tt
          simp [hc] at this
        have := qr_comb hqr c 0 (Or.inl hcne) (fun j => μ (Fin.castAdd r₁ j))
        have e : ∀ y : ∀ i, G i, A₁ tt y + ∑ i, μ i * M.comp i y =
            ∑ l, c l * A₁ l y + ∑ l, (0 : Fin r₂ → ZMod p) l * A₂ l y + ∑ j, μ (Fin.castAdd r₁ j) * B.comp j y := by
          intro y
          rw [sum_append_comp]
          simp only [hc, Ac, add_mul, Finset.sum_add_distrib]
          have e1 : ∑ j : Fin r₁, (if j = tt then (1 : ZMod p) else 0) * A₁ j y = A₁ tt y := by
            simp [ite_mul]
          have e2 : ∑ j : Fin r₁, μ (Fin.natAdd s j) * ((if tt < j then (1 : ZMod p) else 0) * A₁ j y) =
              ∑ j : Fin r₁, μ (Fin.natAdd s j) * (if tt < j then 1 else 0) * A₁ j y := by
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [e1, e2]
          have e0 : ∑ l : Fin r₂, (0 : Fin r₂ → ZMod p) l * A₂ l y = 0 := by simp
          rw [e0]
          ring
        simpa only [e] using this
      have hMd : ∀ y ∈ M.zeroSet, y ∈ B.zeroSet := fun y hy => ((hMz y).1 hy).1
      have hu := qr_unique_sub I (hA₁ tt) M hMsupp hqrM (ψ := ψ) (ψ' := fun _ => (0 : H)) hψd
        (fun _ _ _ => rfl) (fun i hi y a b h1 h2 h3 => hψ i hi y a b (hMd _ h1) (hMd _ h2) (hMd _ h3))
        (fun i hi y a b _ _ _ => by simp) (by
          intro y hy hy0
          refine ih ht'.le y ((hMz y).1 hy).1 fun j hj => ?_
          by_cases hjt : j = tt
          · rw [hjt]; exact hy0
          · have : tt < j := by
              rw [Fin.lt_def]; have : (j : ℕ) ≠ t := fun h => hjt (Fin.ext h)
              simp [htt]; omega
            exact ((hMz y).1 hy).2 j this)
        (z := (hpt tt).choose) (by
          obtain ⟨ha1, ha2, ha3⟩ := (hpt tt).choose_spec
          rw [hMz]
          refine ⟨ha1, fun j hj => ?_⟩
          rw [ha3 j]
          have : j ≠ tt := ne_of_gt hj
          simp [this]) (by
          obtain ⟨ha1, ha2, ha3⟩ := (hpt tt).choose_spec
          rw [ha3 tt]; simp) (by
          obtain ⟨ha1, ha2, ha3⟩ := (hpt tt).choose_spec
          exact h2 _ ha1 ha2)
      refine hu x ?_
      rw [hMz]
      refine ⟨hx, fun j hj => hxj j ?_⟩
      have : (tt : ℕ) < j := hj
      simp [htt] at this
      omega
  intro x hx
  exact key r₁ le_rfl x hx fun j hj => absurd j.2 (by omega)

/-- The constant of `vanishing_on_slices` for an index type `ι`: the sum of `vsC m` over `m ≤ |ι|` (`≥ vsC |I|` for every
`I ⊆ ι`). -/
def vsCall (ι : Type) [Fintype ι] : ℕ := ∑ m ∈ Finset.range (Fintype.card ι + 1), vsC m

lemma vsC_le_vsCall {I : Finset ι} : vsC I.card ≤ vsCall ι :=
  Finset.single_le_sum (f := vsC) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ I)))

open Classical in
/-- **`vanishingmmmaps` (`vanishing-on-slices`)** ([Mil26] L868). `V = {β = 0} ⊆ G_{[k]}`, `∅ ≠ I ⊆ [k]`,
`α₁ : G_I → F_p^{r₁}`, `α₂ : G_I → F_p^{r₂}` multilinear (forms on `I`), `φ` multilinear on `V`; `y` a point of
`V^{(I^c)}` (the constant components of `β` vanish at `y`, i.e. the slice `V_{y_{I^c}}` is non-empty) such that
`(α₁, α₂)` is `η`-quasirandom with respect to the slice `β_{y_{I^c}}` (`β.slice Iᶜ y`; in the source `η^{1/4}` of the
global parameter, which is what `quasirandom_slices` provides), `η ≤ p^{-C(r₁+r₂+s+1)}`. If the slice map
`x ↦ φ(y_{I^c}, x_I)` vanishes on `V_y ∩ Q₁` and `V_y ∩ Q₂` (`Q_j = {α_j = 0}`), then it vanishes on `V_y`.

Representation: the slice at `y_{I^c}` is `x ↦ φ(Iᶜ.piecewise y x)` on full points `x` (it depends on `x_I` only),
as in `quasirandom_slices`. The constant `C` depends on the index type (that is, on `k = |ι|`) only, and is chosen before
`p`, the spaces and the maps. The carriers are `Type` because `qr_extension_fintype` is. -/
theorem vanishing_on_slices (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] (I : Finset ι), I.Nonempty →
      ∀ (r₁ r₂ s : ℕ) (α₁ : Fin r₁ → (∀ i, G i) → ZMod p) (α₂ : Fin r₂ → (∀ i, G i) → ZMod p),
      (∀ l, IsFormOn p I (α₁ l)) → (∀ l, IsFormOn p I (α₂ l)) → ∀ (β : MixedLinearMap p G s)
      (φ : (∀ i, G i) → H), IsMultilinearOn β.zeroSet φ → ∀ y : ∀ i, G i, y ∈ β.subZeroSet Iᶜ →
      ∀ η : ℝ, η ≤ ((p : ℝ) ^ (C * (r₁ + r₂ + s + 1)))⁻¹ →
      IsQuasirandomMapWrt p η
        (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise y w))
        (β.slice Iᶜ y) →
      (∀ x, Iᶜ.piecewise y x ∈ β.zeroSet → (∀ l, α₁ l x = 0) → φ (Iᶜ.piecewise y x) = 0) →
      (∀ x, Iᶜ.piecewise y x ∈ β.zeroSet → (∀ l, α₂ l x = 0) → φ (Iᶜ.piecewise y x) = 0) →
      ∀ x, Iᶜ.piecewise y x ∈ β.zeroSet → φ (Iᶜ.piecewise y x) = 0 := by
  refine ⟨vsCall ι, fun p _ G _ _ _ H _ _ I hI r₁ r₂ s α₁ α₂ hα₁ hα₂ β φ hφ y hy η hη hqr h1 h2 x hx => ?_⟩
  have hpw : ∀ w w' : ∀ i, G i, (∀ i ∈ I, w i = w' i) → Iᶜ.piecewise y w = Iᶜ.piecewise y w' := by
    intro w w' h
    funext i
    by_cases hi : i ∈ I
    · simp [Finset.piecewise, hi, h i hi]
    · simp [Finset.piecewise, hi]
  set B := β.slice Iᶜ y with hB
  let A₁ : Fin r₁ → (∀ i, G i) → ZMod p := fun l w => α₁ l (Iᶜ.piecewise y w)
  let A₂ : Fin r₂ → (∀ i, G i) → ZMod p := fun l w => α₂ l (Iᶜ.piecewise y w)
  have hform : ∀ {r : ℕ} {α : Fin r → (∀ i, G i) → ZMod p}, (∀ l, IsFormOn p I (α l)) →
      ∀ l, IsFormOn p I (fun w => α l (Iᶜ.piecewise y w)) := by
    intro r α hα l
    refine ⟨fun w w' h => by show α l (Iᶜ.piecewise y w) = α l (Iᶜ.piecewise y w'); rw [hpw w w' h],
      fun i hi w a b => ?_⟩
    have hiI : i ∉ Iᶜ := by simpa using hi
    have e : ∀ v, Iᶜ.piecewise y (Function.update w i v) = Function.update (Iᶜ.piecewise y w) i v :=
      fun v => (Finset.update_piecewise_of_notMem Iᶜ y w hiI v).symm
    show α l (Iᶜ.piecewise y (Function.update w i (a + b))) =
      α l (Iᶜ.piecewise y (Function.update w i a)) + α l (Iᶜ.piecewise y (Function.update w i b))
    rw [e, e, e]
    exact (hα l).2 i hi _ a b
  have hA₁ := hform hα₁
  have hA₂ := hform hα₂
  have hAeq : (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise y w)) =
      (Fin.append A₁ A₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) := by
    funext l w
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [A₁, A₂]
  rw [hAeq] at hqr
  have hBsupp : ∀ j, B.supp j ⊆ I := by
    intro j i hi
    have := (Finset.mem_sdiff.1 hi).2
    simpa using this
  have hBc : ∀ j, B.supp j = ∅ → ∀ w, B.comp j w = 0 := by
    intro j hj w
    have hsub : β.supp j ⊆ Iᶜ := by
      intro i hi
      by_contra hni
      have : i ∈ β.supp j \ Iᶜ := Finset.mem_sdiff.2 ⟨hi, hni⟩
      have h' : (β.slice Iᶜ y).supp j = β.supp j \ Iᶜ := rfl
      rw [hB, h'] at hj
      rw [hj] at this
      exact Finset.notMem_empty _ this
    have e : β.comp j (Iᶜ.piecewise y w) = β.comp j y :=
      (β.isFormOn j).1 _ _ fun i hi => by simp [Finset.piecewise, hsub hi]
    show β.comp j (Iᶜ.piecewise y w) = 0
    rw [e]
    exact hy j hsub
  have hη' : η ≤ ((p : ℝ) ^ (vsC I.card * (r₁ + r₂ + s + 1)))⁻¹ :=
    inv_pow_anti (Nat.mul_le_mul_right _ vsC_le_vsCall) hη
  have hψ : IsMultilinearOnCoords (↑I : Set ι) B.zeroSet (fun w => φ (Iᶜ.piecewise y w)) := by
    have := IsMultilinearOn.slice hφ Iᶜ y
    have e : {i | i ∉ Iᶜ} = (↑I : Set ι) := by ext i; simp
    rwa [e] at this
  have hmain := vanishing_core I hI hA₁ hA₂ B hBsupp hBc hη' hqr (fun w => φ (Iᶜ.piecewise y w))
    (fun w w' h => by simp only [hpw w w' h]) hψ
    (fun w hw hw0 => h1 w hw (fun l => by
      have := hw0 l
      rw [← (hα₁ l).1 (Iᶜ.piecewise y w) w (fun i hi => by simp [Finset.piecewise, hi])]
      exact this))
    (fun w hw hw0 => h2 w hw (fun l => by
      have := hw0 l
      rw [← (hα₂ l).1 (Iᶜ.piecewise y w) w (fun i hi => by simp [Finset.piecewise, hi])]
      exact this))
  exact hmain x hx

end Core

end RestrictedAPInverse.Mil26E
