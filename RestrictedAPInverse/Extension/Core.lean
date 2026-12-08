module

public import RestrictedAPInverse.Extension.LayerPath

/-!
# [MultilinearExtensions] §3: the domain `B ⊇ B⁰`, steps of a path, and uniqueness
`B = β.zeroSet` (the variety of the mixed-linear map `β`) and `B⁰ = {x ∈ B : ρ x = 0}`. A map that is multilinear on a
set `S` (`IsMultilinearOn S`, [Mil26] L447) that is closed under rescaling a coordinate is homogeneous
(`isMultilinearOn_map_update_smul`). `B` and `B⁰` are closed under rescaling a coordinate and under taking the
difference of two points that agree outside one coordinate (the point `x ⊖ y` of [MultilinearExtensions] L328).

`stepVec q d t = q^{t+1} ⊖ q^t`, the point `(q^{t+1}_{[k] ∖ d}, q^{t+1}_d - q^t_d)`.

`hbias_of_qr` derives the hypothesis of `layerPath` from the quasirandomness condition `eq.qrCondition` (the printed
condition `(2k²+k+1)(m+1)2^{2k+3}` is much larger than the exponent `4(k+1)(m+1)` needed there).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]

/-- `B⁰ = {x ∈ B : ρ x = 0}` ([MultilinearExtensions] Theorem 3.1). -/
def B0 (ρ : (∀ i, G i) → ZMod p) {m : ℕ} (β : MixedLinearMap p G m) : Set (∀ i, G i) :=
  {x | x ∈ β.zeroSet ∧ ρ x = 0}

lemma isFormOn_update_sub {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I)
    (x : ∀ i, G i) (a b : G i) :
    f (Function.update x i (a - b)) = f (Function.update x i a) - f (Function.update x i b) := by
  have h := hf.2 i hi x (a - b) b
  rw [sub_add_cancel] at h
  linear_combination -h

lemma zeroSet_update_smul {m : ℕ} {β : MixedLinearMap p G m} {x : ∀ i, G i} (hx : x ∈ β.zeroSet) (i : ι)
    (c : ZMod p) : Function.update x i (c • x i) ∈ β.zeroSet := by
  intro j
  by_cases hi : i ∈ β.supp j
  · rw [(β.isFormOn j).map_update_smul hi x c (x i), Function.update_eq_self, hx j, mul_zero]
  · rw [isFormOn_update_notMem (β.isFormOn j) hi]; exact hx j

lemma zeroSet_update_sub {m : ℕ} {β : MixedLinearMap p G m} {x y : ∀ i, G i} (hx : x ∈ β.zeroSet)
    (hy : y ∈ β.zeroSet) {i : ι} (hxy : ∀ j, j ≠ i → x j = y j) :
    Function.update x i (x i - y i) ∈ β.zeroSet := by
  intro j
  have hye : y = Function.update x i (y i) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk, hxy k hk]
  by_cases hi : i ∈ β.supp j
  · have h1 := isFormOn_update_sub (β.isFormOn j) hi x (x i) (y i)
    rw [Function.update_eq_self] at h1
    rw [h1, hx j]
    have h2 : β.comp j y = 0 := hy j
    rw [hye] at h2
    rw [h2, sub_zero]
  · rw [isFormOn_update_notMem (β.isFormOn j) hi]; exact hx j

lemma B0_update_smul {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ}
    {β : MixedLinearMap p G m} {x : ∀ i, G i} (hx : x ∈ B0 ρ β) (i : ι) (c : ZMod p) :
    Function.update x i (c • x i) ∈ B0 ρ β := by
  refine ⟨zeroSet_update_smul hx.1 i c, ?_⟩
  rw [hρ.map_update_smul (Finset.mem_univ i) x c (x i), Function.update_eq_self, hx.2, mul_zero]

lemma B0_update_sub {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ}
    {β : MixedLinearMap p G m} {x y : ∀ i, G i} (hx : x ∈ B0 ρ β) (hy : y ∈ B0 ρ β) {i : ι}
    (hxy : ∀ j, j ≠ i → x j = y j) : Function.update x i (x i - y i) ∈ B0 ρ β := by
  refine ⟨zeroSet_update_sub hx.1 hy.1 hxy, ?_⟩
  have hye : y = Function.update x i (y i) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk, hxy k hk]
  have h1 := isFormOn_update_sub hρ (Finset.mem_univ i) x (x i) (y i)
  rw [Function.update_eq_self] at h1
  have h2 : ρ y = 0 := hy.2
  rw [hye] at h2
  rw [h1, hx.2, h2, sub_zero]

/-- A map multilinear on a set that is closed under rescaling a coordinate is homogeneous in that coordinate. -/
lemma isMultilinearOn_map_update_smul {S : Set (∀ i, G i)} {f : (∀ i, G i) → H} (hf : IsMultilinearOn S f)
    (hS : ∀ x ∈ S, ∀ (i : ι) (c : ZMod p), Function.update x i (c • x i) ∈ S) {x : ∀ i, G i} (hx : x ∈ S)
    (i : ι) (c : ZMod p) : f (Function.update x i (c • x i)) = c • f x := by
  have hn : ∀ n : ℕ, f (Function.update x i ((n : ZMod p) • x i)) = (n : ZMod p) • f x := by
    intro n
    induction n with
    | zero =>
      have h0 := hf i x 0 0 (by simpa using hS x hx i 0) (by simpa using hS x hx i 0)
        (by simpa using hS x hx i 0)
      simp only [add_zero] at h0
      have : f (Function.update x i 0) = 0 := by
        have h1 : f (Function.update x i 0) + f (Function.update x i 0) =
            f (Function.update x i 0) + 0 := by rw [add_zero]; exact h0
        exact add_left_cancel h1
      simpa using this
    | succ n ih =>
      have e : Function.update x i (x i) = x := Function.update_eq_self i x
      have h1 := hf i x ((n : ZMod p) • x i) (x i) (hS x hx i n) (by rw [e]; exact hx)
        (by
          have := hS x hx i ((n : ZMod p) + 1)
          rwa [add_smul, one_smul] at this)
      rw [e] at h1
      push_cast
      rw [add_smul, one_smul, ← h1, ih, add_smul, one_smul]
  have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
  have := hn c.val
  rwa [hc] at this

lemma B0_closed {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ}
    (β : MixedLinearMap p G m) : ∀ x ∈ B0 ρ β, ∀ (i : ι) (c : ZMod p), Function.update x i (c • x i) ∈ B0 ρ β :=
  fun _ hx i c => B0_update_smul hρ hx i c

lemma zeroSet_closed {m : ℕ} (β : MixedLinearMap p G m) :
    ∀ x ∈ β.zeroSet, ∀ (i : ι) (c : ZMod p), Function.update x i (c • x i) ∈ β.zeroSet :=
  fun _ hx i c => zeroSet_update_smul hx i c

/-- A map multilinear on `B = {β = 0}` (a set closed under rescaling a coordinate), evaluated at a diagonal rescaling
of a point of `B`: `ψ(λ_1 x_1, …, λ_k x_k) = (∏ λ_i) ψ(x)`. -/
lemma isMultilinearOn_map_scale {S : Set (∀ i, G i)} {ψ : (∀ i, G i) → H}
    (hS : ∀ x ∈ S, ∀ (i : ι) (c : ZMod p), Function.update x i (c • x i) ∈ S)
    (hψ : IsMultilinearOn S ψ) {x : ∀ i, G i} (hx : x ∈ S) (lam : ι → ZMod p) :
    ψ (fun i => lam i • x i) = (∏ i, lam i) • ψ x := by
  classical
  have key : ∀ T : Finset ι, ψ (fun i => if i ∈ T then lam i • x i else x i) = (∏ i ∈ T, lam i) • ψ x ∧
      (fun i => if i ∈ T then lam i • x i else x i) ∈ S := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hx
    | insert j T hj ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have e : (fun i => if i ∈ insert j T then lam i • x i else x i) =
          Function.update (fun i => if i ∈ T then lam i • x i else x i) j (lam j • x j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij, hij]
      have e2 : (if j ∈ T then lam j • x j else x j) = x j := by simp [hj]
      have h3 := hS _ ih2 j (lam j)
      simp only [e2] at h3
      refine ⟨?_, by rw [e]; exact h3⟩
      rw [e]
      have h4 := isMultilinearOn_map_update_smul hψ hS ih2 j (lam j)
      simp only [e2] at h4
      rw [h4, ih1, Finset.prod_insert hj, smul_smul]
  have := (key Finset.univ).1
  simpa using this

/-- The point `q^{t+1} ⊖ q^t` ([MultilinearExtensions] L328): `q^{t+1}` with its `d t`-coordinate replaced by
`q^{t+1}_{d t} - q^t_{d t}`. -/
def stepVec (q : ℕ → ∀ i, G i) (d : ℕ → ι) (t : ℕ) : ∀ i, G i :=
  Function.update (q (t + 1)) (d t) (q (t + 1) (d t) - q t (d t))

lemma q_succ_eq {q : ℕ → ∀ i, G i} {d : ℕ → ι} {t : ℕ} (h : ∀ j, j ≠ d t → q (t + 1) j = q t j) :
    q (t + 1) = Function.update (q t) (d t) (q (t + 1) (d t)) := by
  funext k
  by_cases hk : k = d t
  · subst hk; simp
  · rw [Function.update_of_ne hk, h k hk]

lemma stepVec_eq {q : ℕ → ∀ i, G i} {d : ℕ → ι} {t : ℕ} (h : ∀ j, j ≠ d t → q (t + 1) j = q t j) :
    stepVec q d t = Function.update (q t) (d t) (q (t + 1) (d t) - q t (d t)) := by
  unfold stepVec
  funext k
  by_cases hk : k = d t
  · subst hk; simp
  · rw [Function.update_of_ne hk, Function.update_of_ne hk, h k hk]

/-- Telescoping along a path: a multilinear `ψ` on `B` satisfies `ψ(q^{t+1}) = ψ(q^t) + ψ(q^{t+1} ⊖ q^t)`, and the
step lies in `B⁰`. -/
lemma psi_step {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ} {β : MixedLinearMap p G m}
    {ψ : (∀ i, G i) → H} (hψ : IsMultilinearOn β.zeroSet ψ) {q : ℕ → ∀ i, G i} {d : ℕ → ι} {t : ℕ}
    (h : ∀ j, j ≠ d t → q (t + 1) j = q t j) (h1 : q t ∈ β.zeroSet) (h2 : q (t + 1) ∈ β.zeroSet)
    (hρq : ρ (q t) = ρ (q (t + 1))) :
    stepVec q d t ∈ B0 ρ β ∧ ψ (q (t + 1)) = ψ (q t) + ψ (stepVec q d t) := by
  have hv : stepVec q d t ∈ β.zeroSet := by
    have := zeroSet_update_sub h2 h1 h
    exact this
  have hvρ : ρ (stepVec q d t) = 0 := by
    unfold stepVec
    rw [isFormOn_update_sub hρ (Finset.mem_univ _)]
    have e1 : Function.update (q (t + 1)) (d t) (q (t + 1) (d t)) = q (t + 1) := Function.update_eq_self _ _
    have e2 : Function.update (q (t + 1)) (d t) (q t (d t)) = q t := by
      rw [q_succ_eq h]
      simp
    rw [e1, e2, hρq, sub_self]
  refine ⟨⟨hv, hvρ⟩, ?_⟩
  have hadd := hψ (d t) (q t) (q t (d t)) (q (t + 1) (d t) - q t (d t))
    (by simpa using h1) (by rw [← stepVec_eq h]; exact hv) (by
      rw [add_sub_cancel, ← q_succ_eq h]; exact h2)
  rw [Function.update_eq_self] at hadd
  rw [add_sub_cancel, ← q_succ_eq h, ← stepVec_eq h] at hadd
  rw [← hadd, add_comm]

end RestrictedAPInverse.Extension
