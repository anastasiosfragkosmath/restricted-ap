module

public import RestrictedAP.LocalCube.FaceIdentity

/-!
# Subgroup comparison (the "Consequently" clause of Lemma 3.2)

Step 3 of the proof of Lemma 3.2 (source lines 665-690): the Fourier multiplier of the uniform
law on a coordinate subgroup `{h : supp h ⊆ S}` is the indicator of its annihilator
`{ξ : ξ_i = 0 for i ∈ S}`, so enlarging the subgroup lowers the multiplier, and replacing all
direction laws `Unif(H_ℓ)` by `Unif(H)`, `H ⊆ H_ℓ`, can only increase `𝒬`.  We also record the
iterated form of the comparison (all `s` slots replaced).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

lemma sum_unifSub_mul (S : Finset (Fin n)) (φ : (Fin n → ZMod p) → ℂ) :
    ∑ g, ((unifSub p S g : ℝ) : ℂ) * φ g =
      ((p : ℂ) ^ S.card)⁻¹ * ∑ u : S → ZMod p, φ (faceExt p S u 0) := by
  have h := sum_unifSub p S 1 (fun h => φ (h 0))
  have e1 : ∑ h : Fin 1 → (Fin n → ZMod p), (∏ j, ((unifSub p S (h j) : ℝ) : ℂ)) * φ (h 0) =
      ∑ g, ((unifSub p S g : ℝ) : ℂ) * φ g :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ (fun h => by simp)
  have e2 : ∑ k : Fin 1 → (S → ZMod p), φ ((fun j => faceExt p S (k j) 0) 0) =
      ∑ u : S → ZMod p, φ (faceExt p S u 0) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ (fun h => by simp)
  rw [e1, e2, pow_one] at h
  exact h

lemma sum_unifSub_eq_one (S : Finset (Fin n)) : ∑ g, ((unifSub p S g : ℝ) : ℂ) = 1 := by
  have h := sum_unifSub_mul p S (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [h, card_fun_sub p S]
  have hp : ((p : ℂ) ^ S.card) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  push_cast
  field_simp

/-- The Fourier multiplier of the uniform law on `{h : supp h ⊆ S}` is the indicator of the
annihilator `{ξ : ∀ i ∈ S, ξ i = 0}` (source lines 665-672). -/
theorem dirFourier_unifSub (S : Finset (Fin n)) (ξ : Fin n → ZMod p) :
    dirFourier p (unifSub p S) ξ = if ∀ i ∈ S, ξ i = 0 then 1 else 0 := by
  classical
  split_ifs with hξ
  · have : ∀ h, ((unifSub p S h : ℝ) : ℂ) * ep p (-(ξ ⬝ᵥ h)) = ((unifSub p S h : ℝ) : ℂ) := by
      intro h
      by_cases hh : ∀ i, i ∉ S → h i = 0
      · have : ξ ⬝ᵥ h = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ S
          · simp [hξ i hi]
          · simp [hh i hi]
        rw [this, neg_zero, ep_zero, mul_one]
      · simp [unifSub, hh]
    unfold dirFourier
    simp_rw [this]
    exact sum_unifSub_eq_one p S
  · push Not at hξ
    obtain ⟨i0, hi0, hne⟩ := hξ
    set e : Fin n → ZMod p := Pi.single i0 1 with he
    have hw : ∀ h, unifSub p S (h + e) = unifSub p S h := by
      intro h
      unfold unifSub
      have : (∀ i, i ∉ S → (h + e) i = 0) ↔ (∀ i, i ∉ S → h i = 0) := by
        refine forall_congr' fun i => imp_congr_right fun hi => ?_
        have : e i = 0 := by
          have : i ≠ i0 := fun hh => hi (hh ▸ hi0)
          simp [he, this]
        simp [this]
      simp only [this]
    have hshift : dirFourier p (unifSub p S) ξ =
        ep p (-(ξ i0)) * dirFourier p (unifSub p S) ξ := by
      unfold dirFourier
      calc ∑ h, ((unifSub p S h : ℝ) : ℂ) * ep p (-(ξ ⬝ᵥ h))
          = ∑ h, ((unifSub p S (h + e) : ℝ) : ℂ) * ep p (-(ξ ⬝ᵥ (h + e))) :=
            (Fintype.sum_equiv (Equiv.addRight e)
              (fun h => ((unifSub p S (h + e) : ℝ) : ℂ) * ep p (-(ξ ⬝ᵥ (h + e)))) _
              (fun h => rfl)).symm
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [hw, dotProduct_add, he, dotProduct_single, mul_one, neg_add, ep_add]
            ring
    have h1 : (1 - ep p (-(ξ i0))) * dirFourier p (unifSub p S) ξ = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2).symm
        (ep_ne_one p (neg_ne_zero.2 hne))
    · exact h2

/-- The multiplier of `Unif(H)` is real. -/
theorem dirFourier_unifSub_im (S : Finset (Fin n)) (ξ : Fin n → ZMod p) :
    (dirFourier p (unifSub p S) ξ).im = 0 := by
  rw [dirFourier_unifSub]; split_ifs <;> simp

/-- Enlarging the coordinate subgroup lowers the multiplier: for `S ⊆ S'`,
`η̂_{Unif(H')} ≤ η̂_{Unif(H)}` pointwise. -/
theorem dirFourier_unifSub_le {S S' : Finset (Fin n)} (hS : S ⊆ S') (ξ : Fin n → ZMod p) :
    (dirFourier p (unifSub p S') ξ).re ≤ (dirFourier p (unifSub p S) ξ).re := by
  rw [dirFourier_unifSub, dirFourier_unifSub]
  have hmono : (∀ i ∈ S', ξ i = 0) → ∀ i ∈ S, ξ i = 0 := fun h i hi => h i (hS hi)
  split_ifs with a b b
  · exact le_rfl
  · exact absurd (hmono a) b
  · simp
  · exact le_rfl

/-- **Iterated directional comparison.**  If in every slot `i` the multipliers satisfy
`η̂_i ≤ η̂'_i` (real) and all weights are nonnegative, then replacing all `s` laws `η_i` by `η'_i`
increases the real quantity `𝒬`. -/
theorem localCubeForm_le_of_forall (s : ℕ) (hs : 0 < s) (f : (Fin n → ZMod p) → ℂ)
    (η η' : Fin s → (Fin n → ZMod p) → ℝ)
    (hη : ∀ i h, 0 ≤ η i h) (hη' : ∀ i h, 0 ≤ η' i h)
    (hre : ∀ i ξ, (dirFourier p (η i) ξ).im = 0) (hre' : ∀ i ξ, (dirFourier p (η' i) ξ).im = 0)
    (hle : ∀ i ξ, (dirFourier p (η i) ξ).re ≤ (dirFourier p (η' i) ξ).re) :
    (localCubeForm p s f η).im = 0 ∧ (localCubeForm p s f η').im = 0 ∧
      (localCubeForm p s f η).re ≤ (localCubeForm p s f η').re := by
  classical
  let ζ : ℕ → Fin s → (Fin n → ZMod p) → ℝ := fun k i => if i.val < k then η' i else η i
  have hζ : ∀ k i h, 0 ≤ ζ k i h := by
    intro k i h; simp only [ζ]; split_ifs
    · exact hη' i h
    · exact hη i h
  have hzero : ζ 0 = η := by funext i; simp [ζ]
  have hfull : ζ s = η' := by funext i; simp [ζ, i.2]
  have step : ∀ k (hk : k < s),
      ζ (k + 1) = Function.update (ζ k) ⟨k, hk⟩ (η' ⟨k, hk⟩) ∧
      ζ k = Function.update (ζ k) ⟨k, hk⟩ (η ⟨k, hk⟩) := by
    intro k hk
    constructor <;> funext i <;> by_cases hi : i = ⟨k, hk⟩
    · subst hi; simp [ζ]
    · have : i.val ≠ k := fun h => hi (Fin.ext h)
      simp only [ζ, Function.update_of_ne hi]
      congr 1
      simp only [eq_iff_iff]; omega
    · subst hi; simp [ζ]
    · simp [Function.update_of_ne hi]
  have im0 : (localCubeForm p s f (ζ 0)).im = 0 := by
    obtain ⟨s1, s2⟩ := step 0 hs
    have := localCubeForm_update_le p s f (ζ 0) ⟨0, hs⟩
      (fun i _ h => hζ 0 i h) (η ⟨0, hs⟩) (η' ⟨0, hs⟩) (hre _) (hre' _) (hle _)
    rw [← s2] at this
    exact this.1
  have main : ∀ k, k ≤ s → (localCubeForm p s f (ζ k)).im = 0 ∧
      (localCubeForm p s f (ζ 0)).re ≤ (localCubeForm p s f (ζ k)).re := by
    intro k
    induction k with
    | zero => intro _; exact ⟨im0, le_rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k < s := hk
      obtain ⟨ih1, ih2⟩ := ih hk'.le
      obtain ⟨s1, s2⟩ := step k hk'
      have := localCubeForm_update_le p s f (ζ k) ⟨k, hk'⟩
        (fun i _ h => hζ k i h) (η ⟨k, hk'⟩) (η' ⟨k, hk'⟩)
        (hre _) (hre' _) (hle _)
      rw [← s2] at this
      rw [← s1] at this
      exact ⟨this.2.1, ih2.trans this.2.2⟩
  obtain ⟨m1, m2⟩ := main s le_rfl
  rw [hzero] at m2
  rw [hfull] at m1 m2
  exact ⟨hzero ▸ im0, m1, m2⟩

/-- **Lemma 3.2, "Consequently" clause** (source lines 645-655, eq. `common-subgroup-comparison`),
for coordinate subgroups `H = {supp ⊆ S} ⊆ H_ℓ = {supp ⊆ S_ℓ}`: replacing every direction law
`Unif(H_ℓ)` by `Unif(H)` can only increase the (real) form `𝒬`. -/
theorem localCubeForm_unifSub_le (s : ℕ) (hs : 0 < s) (f : (Fin n → ZMod p) → ℂ) (S : Finset (Fin n))
    (Sl : Fin s → Finset (Fin n)) (hS : ∀ ℓ, S ⊆ Sl ℓ) :
    (localCubeForm p s f (fun ℓ => unifSub p (Sl ℓ))).im = 0 ∧
      (localCubeForm p s f (fun _ => unifSub p S)).im = 0 ∧
      (localCubeForm p s f (fun ℓ => unifSub p (Sl ℓ))).re ≤
        (localCubeForm p s f (fun _ => unifSub p S)).re := by
  have hnn : ∀ (T : Finset (Fin n)) (h : Fin n → ZMod p), 0 ≤ unifSub p T h := by
    intro T h; unfold unifSub; split_ifs
    · positivity
    · exact le_rfl
  exact localCubeForm_le_of_forall p s hs f _ _ (fun i => hnn _) (fun i => hnn _)
    (fun i => dirFourier_unifSub_im p _) (fun i => dirFourier_unifSub_im p _)
    (fun i => dirFourier_unifSub_le p (hS i))

end RestrictedAP
