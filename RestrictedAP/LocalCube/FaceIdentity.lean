module

public import RestrictedAP.LocalCube.Directional
public import RestrictedAP.Frozen.FaceRestrict
public import RestrictedAP.Frozen.GowersNorm

/-!
# Face identity (Lemma 3.3)

Lemma 3.3 (`lem:face-identity`, lines 692-710 of the source): if every direction law is the
uniform law on the coordinate subgroup `𝔽_p^S = {h : supp h ⊆ S}`, then
`𝒬(f; Unif, …, Unif) = 𝔼_{z ∈ 𝔽_p^{S̄}} ‖f_{S,z}‖_{U^s}^{2^s}`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

/-- The uniform law on the coordinate subgroup `{h : supp h ⊆ S}` of `𝔽_p^n`, as a weight
function: `p^{-|S|}` on the subgroup and `0` elsewhere. -/
noncomputable def unifSub (S : Finset (Fin n)) (h : Fin n → ZMod p) : ℝ :=
  if ∀ i, i ∉ S → h i = 0 then ((p : ℝ) ^ S.card)⁻¹ else 0

/-- Extension by `u` on `S` and `z` on the complement. -/
def faceExt (S : Finset (Fin n)) (u : S → ZMod p) (z : (Sᶜ : Finset (Fin n)) → ZMod p) :
    Fin n → ZMod p :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩

omit [Fact p.Prime] in
lemma faceRestrict_eq (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p)
    (f : (Fin n → ZMod p) → ℂ) (u : S → ZMod p) :
    faceRestrict S z f u = f (faceExt p S u z) := rfl

/-- The splitting of `𝔽_p^n` into the `S`-part and the `S̄`-part. -/
def faceEquiv (S : Finset (Fin n)) :
    (S → ZMod p) × ((Sᶜ : Finset (Fin n)) → ZMod p) ≃ (Fin n → ZMod p) where
  toFun q := faceExt p S q.1 q.2
  invFun x := (fun i => x i, fun i => x i)
  left_inv q := by
    ext i
    · simp [faceExt, i.2]
    · simp [faceExt, Finset.mem_compl.mp i.2]
  right_inv x := by
    ext i
    simp only [faceExt]
    split_ifs <;> rfl

lemma faceExt_add_sum (S : Finset (Fin n)) (s : ℕ) (u : S → ZMod p)
    (z : (Sᶜ : Finset (Fin n)) → ZMod p) (k : Fin s → (S → ZMod p)) (ω : Fin s → Fin 2) :
    faceExt p S u z + ∑ j, (ω j : ℕ) • faceExt p S (k j) 0 =
      faceExt p S (u + ∑ j, (ω j : ℕ) • k j) z := by
  ext i
  by_cases hi : i ∈ S
  · simp [faceExt, hi, Finset.sum_apply]
  · simp [faceExt, hi, Finset.sum_apply]

lemma cubeProd_faceExt (S : Finset (Fin n)) (s : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (z : (Sᶜ : Finset (Fin n)) → ZMod p) (k : Fin s → (S → ZMod p)) (u : S → ZMod p) :
    cubeProd s f (fun j => faceExt p S (k j) 0) (faceExt p S u z) =
      cubeProd s (faceRestrict S z f) k u := by
  unfold cubeProd
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [faceExt_add_sum, faceRestrict_eq]

lemma card_fun_sub (S : Finset (Fin n)) : Fintype.card (S → ZMod p) = p ^ S.card := by
  simp [ZMod.card]

lemma sum_unifSub (S : Finset (Fin n)) (s : ℕ) (F : (Fin s → (Fin n → ZMod p)) → ℂ) :
    ∑ h : Fin s → (Fin n → ZMod p), (∏ j, ((unifSub p S (h j) : ℝ) : ℂ)) * F h =
      (((p : ℂ) ^ S.card)⁻¹) ^ s * ∑ k : Fin s → (S → ZMod p), F (fun j => faceExt p S (k j) 0) := by
  classical
  have hsupp : ∀ u : S → ZMod p, ∀ i, i ∉ S → faceExt p S u 0 i = 0 := by
    intro u i hi; simp [faceExt, hi]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_of_injOn (fun k j => faceExt p S (k j) 0) ?_ (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro k₁ _ k₂ _ h
    funext j
    have := congrFun h j
    funext i
    have := congrFun this i.1
    simpa [faceExt, i.2] using this
  · intro h _ hh
    by_contra hne
    apply hh
    have hall : ∀ j, ∀ i, i ∉ S → h j i = 0 := by
      intro j
      by_contra hj
      apply hne
      have : unifSub p S (h j) = 0 := by simp only [unifSub, hj, ite_false]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [this])]
      simp
    refine ⟨fun j i => h j i, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    funext j i
    by_cases hi : i ∈ S
    · simp [faceExt, hi]
    · simp [faceExt, hi, hall j i hi]
  · intro k _
    have : ∀ j, ((unifSub p S (faceExt p S (k j) 0) : ℝ) : ℂ) = ((p : ℂ) ^ S.card)⁻¹ := by
      intro j
      have hk := hsupp (k j)
      have h3 : unifSub p S (faceExt p S (k j) 0) = ((p : ℝ) ^ S.card)⁻¹ := by
        unfold unifSub
        split_ifs
        rfl
      rw [h3]; push_cast; rfl
    simp [this]

/-- **Lemma 3.3 (face identity)** (source lines 692-710): with every direction law the uniform
law on the coordinate subgroup `{h : supp h ⊆ S}`, `𝒬` is the average over `z ∈ 𝔽_p^{S̄}` of the
cube average `‖f_{S,z}‖_{U^s}^{2^s}` of the restriction (as the frozen `gowersCubeAvg`).
Valid for every `s` and every face, including `S = ∅`. -/
theorem localCubeForm_unifSub (S : Finset (Fin n)) (s : ℕ) (f : (Fin n → ZMod p) → ℂ) :
    localCubeForm p s f (fun _ => unifSub p S) =
      𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gowersCubeAvg s (faceRestrict S z f) := by
  classical
  have hN : (Fintype.card (S → ZMod p) : ℂ) = (p : ℂ) ^ S.card := by
    rw [card_fun_sub]; push_cast; rfl
  have hcard : (Fintype.card (Fin s → (S → ZMod p)) : ℂ) = ((p : ℂ) ^ S.card) ^ s := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hN]
  have hp : ((p : ℂ) ^ S.card) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  unfold localCubeForm
  rw [← Fintype.expect_equiv (faceEquiv p S) (fun q => _) _ (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [gowersCubeAvg]
  refine Finset.expect_congr rfl fun u _ => ?_
  have h1 := sum_unifSub p S s (fun h => cubeProd s f h (faceEquiv p S (u, z)))
  have h2 : faceEquiv p S (u, z) = faceExt p S u z := rfl
  rw [h2] at h1
  change ∑ h : Fin s → (Fin n → ZMod p), (∏ j, ((unifSub p S (h j) : ℝ) : ℂ)) *
    cubeProd s f h (faceExt p S u z) = _
  rw [h1]
  simp_rw [cubeProd_faceExt]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hcard, inv_pow, div_eq_inv_mul]
  rfl

/-- **Lemma 3.3 (face identity), norm form.** For `s ≥ 1`,
`𝒬(f; Unif(𝔽_p^S), …) = 𝔼_z ‖f_{S,z}‖_{U^s(𝔽_p^S)}^{2^s}`, the right side real. -/
theorem localCubeForm_unifSub_gowersNorm (S : Finset (Fin n)) (s : ℕ) (hs : 1 ≤ s)
    (f : (Fin n → ZMod p) → ℂ) :
    localCubeForm p s f (fun _ => unifSub p S) =
      ((𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gowersNorm s (faceRestrict S z f) ^ 2 ^ s : ℝ) : ℂ) := by
  rw [localCubeForm_unifSub, Complex.ofReal_expect]
  exact Finset.expect_congr rfl fun z _ => (gowersCubeAvg_eq_ofReal s hs _).2

end RestrictedAP
