module

public import RestrictedAPInverse.Extension.Unique

/-!
# [MultilinearExtensions] Theorem 3.1: the extension map `φ^{ext}` and its scalar homogeneity
A *good path* for `x` (`GoodPath`, [MultilinearExtensions] L9, L19) is a sequence `z = q⁰, …, q^s = (λ_1 x_1, …, λ_k x_k)`
of points of `B` with `ρ(q^t) = ρ(z)`, consecutive points agreeing outside the coordinate `d t`, `λ_i ≠ 0` and
`s ≤ 𝐬 = (2k+1)(2^k-1)+1` (`pathBound`). The map `φ^{ext}` is `φ` on `B⁰` and, for `ρ x ≠ 0`,
`(ρ(x)/ρ(z)) (∑_t φ(q^{t+1} ⊖ q^t) + h₀)` (display `phiDef`, written for general `ρ(z) ≠ 0` instead of normalising
`ρ(z) = 1`); `PathIndep` is the statement that this does not depend on the path (well-definedness, proved separately).

Differences from the print: steps may be repeated points (consecutive points agree outside the coordinate `d t`; in the
print they differ in exactly one coordinate). This only enlarges the class of paths used in the definition and in the
proofs of the multilinearity cases, so it is harmless, and `layerPath` provides strict paths.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]

/-- The path-length bound `𝐬 = (2k+1)(2^k-1) + 1` of [MultilinearExtensions] L19 (`k = |ι|`). -/
def pathBound (ι : Type*) [Fintype ι] : ℕ := (2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1) + 1

/-- A good path for `x` ([MultilinearExtensions] L9, L19). -/
structure GoodPath (ρ : (∀ i, G i) → ZMod p) {m : ℕ} (β : MixedLinearMap p G m) (z x : ∀ i, G i) (S : ℕ) where
  s : ℕ
  q : ℕ → ∀ i, G i
  d : ℕ → ι
  lam : ι → ZMod p
  hs : s ≤ S
  hq0 : q 0 = z
  hlam : ∀ i, lam i ≠ 0
  hqs : q s = fun i => lam i • x i
  hstep : ∀ t < s, ∀ j, j ≠ d t → q (t + 1) j = q t j
  hB : ∀ t ≤ s, q t ∈ β.zeroSet ∧ ρ (q t) = ρ z

/-- The path sum `∑_{t < s} φ(q^{t+1} ⊖ q^t)`. -/
def GoodPath.sum {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {z x : ∀ i, G i} {S : ℕ}
    (φ : (∀ i, G i) → H) (P : GoodPath ρ β z x S) : H :=
  ∑ t ∈ Finset.range P.s, φ (stepVec P.q P.d t)

/-- Path independence of the path sum (the well-definedness part of Theorem 3.1). -/
def PathIndep (ρ : (∀ i, G i) → ZMod p) {m : ℕ} (β : MixedLinearMap p G m) (φ : (∀ i, G i) → H)
    (z : ∀ i, G i) (S : ℕ) : Prop :=
  ∀ (x : ∀ i, G i) (P P' : GoodPath ρ β z x S), P.sum φ = P'.sum φ

open Classical in
/-- **Definition of the extension** ([MultilinearExtensions] display `phiDef`,
L18-L21): `φ^{ext} = φ` on `B⁰`, and `φ^{ext}(x) = (ρ(x)/ρ(z)) (∑_t φ(q^{t+1} ⊖ q^t) + h₀)` along a chosen good path
(`ρ(z)` is not normalised to `1`; the value `0` is taken, irrelevantly, if there is no good path). -/
def extMap (ρ : (∀ i, G i) → ZMod p) {m : ℕ} (β : MixedLinearMap p G m) (φ : (∀ i, G i) → H) (z : ∀ i, G i)
    (h₀ : H) (S : ℕ) (x : ∀ i, G i) : H :=
  if ρ x = 0 then φ x
  else if h : Nonempty (GoodPath ρ β z x S) then (ρ x / ρ z) • ((Classical.choice h).sum φ + h₀) else 0

variable {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H} {z x : ∀ i, G i}
  {h₀ : H} {S : ℕ}

lemma zeroSet_scale (hx : x ∈ β.zeroSet) (lam : ι → ZMod p) : (fun i => lam i • x i) ∈ β.zeroSet := by
  intro j
  rw [isFormOn_map_scale (β.isFormOn j), hx j, mul_zero]

/-- A good path satisfies `(∏ λ_i) ρ(x) = ρ(z)`. -/
lemma GoodPath.prod_mul (hρ : IsFormOn p Finset.univ ρ) {x : ∀ i, G i} (P : GoodPath ρ β z x S) :
    (∏ i, P.lam i) * ρ x = ρ z := by
  have h := (P.hB P.s le_rfl).2
  rw [P.hqs, isFormOn_map_scale hρ] at h
  exact h

lemma GoodPath.ne_zero (hρ : IsFormOn p Finset.univ ρ) (hz0 : ρ z ≠ 0) {x : ∀ i, G i} (P : GoodPath ρ β z x S) :
    ρ x ≠ 0 := by
  intro h
  have := P.prod_mul hρ
  rw [h, mul_zero] at this
  exact hz0 this.symm

lemma extMap_of_B0 (hx : ρ x = 0) : extMap ρ β φ z h₀ S x = φ x := by
  simp [extMap, hx]

/-- The value of `φ^{ext}` along any good path, given path independence. -/
lemma extMap_of_path (hind : PathIndep ρ β φ z S) {x : ∀ i, G i} (hx : ρ x ≠ 0) (P : GoodPath ρ β z x S) :
    extMap ρ β φ z h₀ S x = (ρ x / ρ z) • (P.sum φ + h₀) := by
  classical
  have hne : Nonempty (GoodPath ρ β z x S) := ⟨P⟩
  unfold extMap
  rw [if_neg hx, dif_pos hne, hind x (Classical.choice hne) P]

/-- Existence of good paths with room to append one point (`s + 1 ≤ 𝐬`), from `layerPath`. -/
lemma exists_goodPath [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β)
    (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) {x : ∀ i, G i} (hx : x ∈ β.zeroSet) (hx0 : ρ x ≠ 0) :
    ∃ P : GoodPath ρ β z x (pathBound ι), P.s + 1 ≤ pathBound ι := by
  obtain ⟨s, q, d, lam, hs, hq0, hlam, hqs, hstep, hρq, hβq⟩ := layerPath ρ hρ β.supp β.comp β.isFormOn
    (fun lam => hbias_of_qr hqr lam) z x hz0 hx0 (fun j => hz j) (fun j => hx j)
  refine ⟨⟨s, q, d, lam, ?_, hq0, hlam, hqs, fun t ht => (hstep t ht).1, fun t ht =>
    ⟨fun j => hβq t ht j, hρq t ht⟩⟩, ?_⟩
  · unfold pathBound; omega
  · show s + 1 ≤ pathBound ι
    unfold pathBound; omega

/-- A diagonal rescaling of one coordinate `x ↦ (x_1, …, c x_i, …, x_k)` keeps a good path good. -/
def GoodPath.rescale (P : GoodPath ρ β z x S) (i : ι) {c : ZMod p} (hc : c ≠ 0) :
    GoodPath ρ β z (Function.update x i (c • x i)) S where
  s := P.s
  q := P.q
  d := P.d
  lam := Function.update P.lam i (P.lam i / c)
  hs := P.hs
  hq0 := P.hq0
  hlam := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact div_ne_zero (P.hlam j) hc
    · rw [Function.update_of_ne hj]; exact P.hlam j
  hqs := by
    rw [P.hqs]
    funext j
    by_cases hj : j = i
    · subst hj; simp [smul_smul, div_mul_cancel₀ _ hc]
    · simp [Function.update_of_ne hj]
  hstep := P.hstep
  hB := P.hB

lemma GoodPath.rescale_sum (P : GoodPath ρ β z x S) (i : ι) {c : ZMod p} (hc : c ≠ 0) :
    (P.rescale i hc).sum φ = P.sum φ := rfl

/-- **Scalar homogeneity** ([MultilinearExtensions] Claim, L178-L185): `φ^{ext}` respects
scalar multiplication in one coordinate. -/
theorem extMap_update_smul [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β)
    (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) (hφ : IsMultilinearOn (B0 ρ β) φ)
    (hind : PathIndep ρ β φ z (pathBound ι)) {x : ∀ i, G i} (hx : x ∈ β.zeroSet) (i : ι) (c : ZMod p) :
    extMap ρ β φ z h₀ (pathBound ι) (Function.update x i (c • x i)) =
      c • extMap ρ β φ z h₀ (pathBound ι) x := by
  have hρx' : ρ (Function.update x i (c • x i)) = c * ρ x := by
    rw [hρ.map_update_smul (Finset.mem_univ i) x c (x i), Function.update_eq_self]
  have hx' : Function.update x i (c • x i) ∈ β.zeroSet := zeroSet_update_smul hx i c
  by_cases hx0 : ρ x = 0
  · have hxB : x ∈ B0 ρ β := ⟨hx, hx0⟩
    have h1 : ρ (Function.update x i (c • x i)) = 0 := by rw [hρx', hx0, mul_zero]
    rw [extMap_of_B0 h1, extMap_of_B0 hx0]
    exact isMultilinearOn_map_update_smul hφ (B0_closed hρ β) hxB i c
  · by_cases hc : c = 0
    · subst hc
      have h1 : ρ (Function.update x i ((0 : ZMod p) • x i)) = 0 := by rw [hρx', zero_mul]
      rw [extMap_of_B0 h1, zero_smul]
      have hB0 : Function.update x i ((0 : ZMod p) • x i) ∈ B0 ρ β := ⟨hx', h1⟩
      have h0 := hφ i (Function.update x i ((0 : ZMod p) • x i)) 0 0
        (by simpa using hB0) (by simpa using hB0) (by simpa using hB0)
      simp only [add_zero, Function.update_idem] at h0
      have h2 : φ (Function.update x i 0) + φ (Function.update x i 0) = φ (Function.update x i 0) + 0 := by
        rw [add_zero]; exact h0
      simpa using add_left_cancel h2
    · obtain ⟨P, -⟩ := exists_goodPath hρ hqr hz hz0 hx hx0
      have hne : ρ (Function.update x i (c • x i)) ≠ 0 := by rw [hρx']; exact mul_ne_zero hc hx0
      rw [extMap_of_path hind hne (P.rescale i hc), extMap_of_path hind hx0 P, hρx', P.rescale_sum i hc,
        smul_smul, mul_div_assoc]

end RestrictedAPInverse.Extension
