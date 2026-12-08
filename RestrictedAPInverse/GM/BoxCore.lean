module

public import RestrictedAPInverse.GM.BoxExpansion
public import RestrictedAPInverse.GM.BoxNorm
public import RestrictedAPInverse.GM.Basic
public import RestrictedAPInverse.GM.PassClaim

/-!
# [GM] §12.3: the passage from a correlation to a box norm (shared core)

Both the discarding of lower-order parts ([GM] L4264-L4268) and the passage to a box norm in `symmArgumentCor`
([GM] L4240-L4242) apply `unifBound2` to the auxiliary function
`f̃_x(a_{[r]}) = f(x - a_1 - ⋯ - a_r) ω^{ψ(-a_{[r]})}` (the phase of `f̃_x` is `ψ(-a)`, not the printed `ψ(a)`).

* `GM.boxNormPow_eq_ofReal` — for a nonempty index type `boxNormPow f` is the nonnegative real `‖f‖_□^{2^k}`.
* `GM.psi_neg_pow` — for `ψ` additive in each coordinate, `ψ(-a) = (-1)^r ψ(a)`.
* `GM.mderIter_eq_prod_finset` — `d_{a_1}⋯d_{a_r} f(x) = ∏_{I ⊆ [r]} Conj^{|I|} f(x - ∑_{i ∈ I} a_i)` (the display of
  [GM] L4264-L4265 and the reindexing, which the source leaves unwritten).
* `GM.norm_corr_le_boxNorm` — for each `x`, `|𝔼_a d_a f(x) ω^{ψ(a)} ∏_t h_t(a)| ≤ ‖f̃_x‖_□` for any finite family of
  1-bounded functions `h_t` with `h_t` independent of a coordinate `c(t)` (each factor is assigned to a coordinate it does
  not depend on, as `unifBound2` requires; the factors `f(x - ∑_I a)`, `I ≠ [r]`, are assigned to a coordinate outside `I`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section boxnonneg

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- For a nonempty index type, `boxNormPow f` is the nonnegative real number `‖f‖_□^{2^k}` (one Cauchy–Schwarz
splitting `Lam_G1` in a coordinate exhibits it as an average of squares). -/
lemma boxNormPow_eq_ofReal [Nonempty ι] (f : (∀ i, X i) → ℂ) :
    boxNormPow f = ((boxNorm f ^ (2 ^ Fintype.card ι) : ℝ) : ℂ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := Lam_G1 i (fun _ => f)
  have h0 : 0 ≤ 𝔼 x, 𝔼 y, ‖Mavg i (fun J => (fun _ => f) (insert i J)) x y‖ ^ 2 :=
    Finset.expect_nonneg fun x _ => Finset.expect_nonneg fun y _ => sq_nonneg _
  have h' : boxNormPow f = ((𝔼 x, 𝔼 y, ‖Mavg i (fun J => (fun _ => f) (insert i J)) x y‖ ^ 2 : ℝ) : ℂ) := h
  have h1 := boxNorm_pow_eq f
  rw [h', Complex.norm_of_nonneg h0] at h1
  rw [h1, h']

end boxnonneg

section phase

variable (p : ℕ) {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

omit [Fintype ι] in
lemma psi_update_neg (ψ : (∀ i, G i) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    (i : ι) (x : ∀ i, G i) (v : G i) :
    ψ (Function.update x i (-v)) = - ψ (Function.update x i v) := by
  have h0 : ψ (Function.update x i 0) = 0 := by
    have := hψ i x 0 0
    rw [add_zero] at this
    have h2 : ψ (Function.update x i 0) + ψ (Function.update x i 0) = ψ (Function.update x i 0) + 0 := by
      rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  have := hψ i x v (-v)
  rw [add_neg_cancel, h0] at this
  exact eq_neg_of_add_eq_zero_right this.symm

/-- A form `ψ` additive in each coordinate of `∏_{i ∈ ι} G_i` satisfies `ψ(-a) = (-1)^{|ι|} ψ(a)`. -/
lemma psi_neg_pow (ψ : (∀ i, G i) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    (a : ∀ i, G i) : ψ (-a) = ((-1 : ℤ) ^ Fintype.card ι) • ψ a := by
  have key : ∀ s : Finset ι, ψ (fun i => if i ∈ s then -a i else a i) = ((-1 : ℤ) ^ s.card) • ψ a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have e : (fun i => if i ∈ insert j s then -a i else a i) =
          Function.update (fun i => if i ∈ s then -a i else a i) j (-a j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [e, psi_update_neg p ψ hψ]
      have e2 : Function.update (fun i => if i ∈ s then -a i else a i) j (a j) =
          (fun i => if i ∈ s then -a i else a i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [Function.update_of_ne hij]
      rw [e2, ih, Finset.card_insert_of_notMem hj, pow_succ]
      simp
  have := key Finset.univ
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at this
  exact this

end phase

section core

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- `d_{a_1}⋯d_{a_r} f(x) = ∏_{I ⊆ [r]} Conj^{|I|} f(x - ∑_{i ∈ I} a_i)`. -/
lemma mderIter_eq_prod_finset (r : ℕ) (a : Fin r → 𝔾) (f : 𝔾 → ℂ) (x : 𝔾) :
    mderIter r a f x = ∏ I : Finset (Fin r), (starRingEnd ℂ)^[I.card] (f (x - ∑ i ∈ I, a i)) := by
  rw [mderIter_eq_cubeProd]
  show cubeProd r f (fun i => -a i) x = _
  rw [← cubeF_eq]
  refine Finset.prod_congr rfl fun I _ => ?_
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **The `unifBound2` passage** ([GM] L4240-L4242, L4264-L4267, with corrected phase): `f` is
1-bounded, `ψ` additive in each of the `r` coordinates, `(h_t)_{t ∈ T}` is a finite family of 1-bounded functions on
`G^r`, `h_t` not depending on the coordinate `c(t)`. Then for every `x`,
`|𝔼_a d_{a_1}⋯d_{a_r} f(x) ω^{ψ(a)} ∏_t h_t(a)| ≤ ‖f̃_x‖_{□^r}`, `f̃_x(a) = f(x - a_1 - ⋯ - a_r) ω^{ψ(-a)}`. -/
theorem norm_corr_le_boxNorm {r : ℕ} (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ψ : (Fin r → 𝔾) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    {T : Type} [Fintype T] (c : T → Fin r) (h : T → (Fin r → 𝔾) → ℂ) (hh : ∀ t a, ‖h t a‖ ≤ 1)
    (hind : ∀ t a v, h t (Function.update a (c t) v) = h t a) (x : 𝔾) :
    ‖𝔼 a : Fin r → 𝔾, mderIter r a f x * ep p (ψ a) * ∏ t, h t a‖ ≤
      boxNorm (fun a : Fin r → 𝔾 => f (x - ∑ i, a i) * ep p (ψ (-a))) := by
  classical
  -- the extra factors, indexed by `T ⊕ {I // I ≠ univ}`
  have hex : ∀ I : {I : Finset (Fin r) // I ≠ Finset.univ}, ∃ i, i ∉ I.1 := fun I => by
    by_contra hcon
    exact I.2 (Finset.eq_univ_iff_forall.2 fun i => by_contra fun hi => hcon ⟨i, hi⟩)
  choose cI hcI using hex
  let c' : T ⊕ {I : Finset (Fin r) // I ≠ Finset.univ} → Fin r := Sum.elim c cI
  let h' : T ⊕ {I : Finset (Fin r) // I ≠ Finset.univ} → (Fin r → 𝔾) → ℂ :=
    Sum.elim h (fun I a => (starRingEnd ℂ)^[I.1.card] (f (x - ∑ i ∈ I.1, a i)))
  let g : Fin r → (Fin r → 𝔾) → ℂ := fun i a => ∏ t' ∈ Finset.univ.filter (fun t' => c' t' = i), h' t' a
  have hh' : ∀ t' a, ‖h' t' a‖ ≤ 1 := by
    intro t' a
    rcases t' with t | I
    · exact hh t a
    · simp only [h', Sum.elim_inr, norm_iterate_conj]
      exact hf _
  have hg : ∀ i a, ‖g i a‖ ≤ 1 := by
    intro i a
    simp only [g]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t' _ => hh' t' a
  have hgind : ∀ i a v, g i (Function.update a i v) = g i a := by
    intro i a v
    simp only [g]
    refine Finset.prod_congr rfl fun t' ht' => ?_
    have hc : c' t' = i := (Finset.mem_filter.1 ht').2
    rcases t' with t | I
    · have : c t = i := hc
      simp only [h', Sum.elim_inl]
      rw [← this]
      exact hind t a v
    · have : cI I = i := hc
      simp only [h', Sum.elim_inr]
      congr 3
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := by
        rintro rfl
        exact hcI I (this ▸ hj)
      exact Function.update_of_ne hji _ _
  have hprod : ∀ a, ∏ i, g i a = ∏ t', h' t' a := by
    intro a
    exact Finset.prod_fiberwise Finset.univ c' (fun t' => h' t' a)
  have hmd : ∀ a : Fin r → 𝔾, mderIter r a f x = (starRingEnd ℂ)^[r] (f (x - ∑ i, a i)) *
      ∏ I : {I : Finset (Fin r) // I ≠ Finset.univ}, (starRingEnd ℂ)^[I.1.card] (f (x - ∑ i ∈ I.1, a i)) := by
    intro a
    rw [mderIter_eq_prod_finset,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Finset.univ : Finset (Fin r)))]
    congr 1
    · simp
    · exact Finset.prod_subtype (Finset.univ.erase Finset.univ) (fun I => by simp)
        (fun I => (starRingEnd ℂ)^[I.card] (f (x - ∑ i ∈ I, a i)))
  let F : (Fin r → 𝔾) → ℂ := fun a => (starRingEnd ℂ)^[r] (f (x - ∑ i, a i)) * ep p (ψ a)
  have hF : ∀ a, ‖F a‖ ≤ 1 := by
    intro a
    simp only [F, norm_mul, norm_iterate_conj, norm_ep, mul_one]
    exact hf _
  have hLHS : ∀ a : Fin r → 𝔾, mderIter r a f x * ep p (ψ a) * ∏ t, h t a = F a * ∏ i, g i a := by
    intro a
    rw [hprod a, Fintype.prod_sum_type, hmd a]
    simp only [h', Sum.elim_inl, Sum.elim_inr, F]
    ring
  have hFeq : F = fun a => (starRingEnd ℂ)^[r] (f (x - ∑ i, a i) * ep p (ψ (-a))) := by
    funext a
    simp only [F]
    rw [iterate_conj_mul, conj_iterate_ep, psi_neg_pow p ψ hψ, Fintype.card_fin, ← mul_smul]
    congr 3
    rw [← mul_pow]
    simp
  have hbox : boxNorm F = boxNorm (fun a : Fin r → 𝔾 => f (x - ∑ i, a i) * ep p (ψ (-a))) := by
    unfold boxNorm
    rw [hFeq, norm_boxNormPow_iterate]
  rw [← hbox]
  simp only [hLHS]
  exact unifBound2 F hF g hg hgind

end core

end GM
end RestrictedAPInverse
