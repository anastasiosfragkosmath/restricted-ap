module

public import RestrictedAPInverse.GM.BoxNorm
public import RestrictedAPInverse.GM.Basic
public import RestrictedAPInverse.GM.PassClaim
public import RestrictedAPInverse.Fourier.Basic

/-!
# [GM] §12.3: the box-norm expansion (corrected sign)

The box-norm expansion claim of [GM] (L4266-L4268) states
`𝔼_x ‖f̃_x‖_{□^{k-1}}^{2^{k-1}} = 𝔼_{x,a_{[k-1]}} d_{a_1}⋯d_{a_{k-1}} f(x) ω^{ψ(a_{[k-1]})}` for
`f̃_x(a) = f(x - a_1 - ⋯ - a_{k-1}) ω^{ψ(a)}` and a multilinear form `ψ`.

**The printed identity is false when `k - 1` is odd** (with `d_a f(x) = f(x) conj f(x - a)`, L4128, and the box norm of
L4135). Counterexample for `k - 1 = 1`, `ψ ≠ 0`: the left side is `|𝔼_a f(x - a) ω^{ψ(a)}|²` averaged over `x`, i.e.
`|𝔼_y f(y) ω^{-ψ(y)}|²`, while the right side is `|𝔼_y f(y) ω^{ψ(y)}|²`; for `f = ω^{ψ}` and `p` odd the first is `1` and the second `0`.
The correct identity has `ω^{ψ(-a)}` on the right (`= ω^{(-1)^{k-1} ψ(a)}`), which is the printed one for `k - 1` even. The sign
is immaterial for the later use (`|·|` of a correlation, with `ψ` and `-ψ` both forms), but the Lean statement must be
corrected. `boxNormPow_expansion_corrected` proves the corrected identity, with `r = k - 1` and `ψ` additive in each
coordinate (the box norm is `boxNormPow`). It is **not** the printed identity and is a deviation from the source.

Ingredients: the cube product over `Finset`s equals the `Fin 2`-indexed `cubeProd` (`cubeF_eq`), the inclusion–exclusion
identity for multilinear maps (`sum_powerset_piecewise`) and a change of variables.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section expansion

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {r : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

lemma prod_finset_eq_prod_fin2 {M : Type*} [CommMonoid M] (g : Finset (Fin r) → M) :
    ∏ I : Finset (Fin r), g I = ∏ ω : Fin r → Fin 2, g (Finset.univ.filter fun i => ω i = 1) := by
  refine Finset.prod_nbij' (fun I => fun i => if i ∈ I then (1 : Fin 2) else 0)
    (fun ω => Finset.univ.filter fun i => ω i = 1) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro I _
    ext i
    by_cases hi : i ∈ I <;> simp [hi]
  · intro ω _
    funext i
    by_cases hi : ω i = 1
    · simp [hi]
    · have : ω i = 0 := by
        have := (ω i).2
        omega
      simp [hi, this]
  · intro I _
    congr 1
    ext i
    by_cases hi : i ∈ I <;> simp [hi]

lemma cubeF_eq (f : 𝔾 → ℂ) (h : Fin r → 𝔾) (x : 𝔾) :
    ∏ I : Finset (Fin r), (starRingEnd ℂ)^[I.card] (f (x + ∑ i ∈ I, h i)) = cubeProd r f h x := by
  rw [prod_finset_eq_prod_fin2]
  unfold cubeProd
  refine Finset.prod_congr rfl fun ω _ => ?_
  have h1 : (Finset.univ.filter fun i => ω i = 1).card = ∑ j, (ω j : ℕ) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ω j = 0 ∨ ω j = 1 := by
      have := (ω j).2
      omega
    rcases this with h0 | h0 <;> simp [h0]
  have h2 : ∑ i ∈ (Finset.univ.filter fun i => ω i = 1), h i = ∑ j, (ω j : ℕ) • h j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ω j = 0 ∨ ω j = 1 := by
      have := (ω j).2
      omega
    rcases this with h0 | h0 <;> simp [h0]
  rw [h1, h2]

end expansion

section mult

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- Inclusion–exclusion for multilinear maps: `∑_{I ⊆ J} (-1)^{|I|} ψ(I.pw u v) = ψ(J.pw (v - u) v)`. -/
lemma sum_powerset_piecewise (ψ : (∀ i, G i) → H)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    (J : Finset ι) (u v : ∀ i, G i) :
    ∑ I ∈ J.powerset, ((-1 : ℤ) ^ I.card) • ψ (I.piecewise u v) = ψ (J.piecewise (v - u) v) := by
  induction J using Finset.induction_on generalizing v with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.sum_powerset_insert hj]
    set v' : ∀ i, G i := Function.update v j (v j - u j) with hv'
    have e1 : ∀ K ∈ J.powerset, ((-1 : ℤ) ^ K.card) • ψ (K.piecewise u v) +
        ((-1 : ℤ) ^ (insert j K).card) • ψ ((insert j K).piecewise u v) =
        ((-1 : ℤ) ^ K.card) • ψ (K.piecewise u v') := by
      intro K hK
      have hjK : j ∉ K := fun h => hj (Finset.mem_powerset.1 hK h)
      rw [Finset.card_insert_of_notMem hjK, Finset.piecewise_insert]
      have hw1 : K.piecewise u v = Function.update (K.piecewise u v) j (v j) := by
        conv_lhs => rw [← Function.update_eq_self j (K.piecewise u v)]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hjK]
      have hw2 : K.piecewise u v' = Function.update (K.piecewise u v) j (v j - u j) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp [Finset.piecewise_eq_of_notMem _ _ _ hjK, hv']
        · by_cases hiK : i ∈ K
          · simp [Finset.piecewise_eq_of_mem _ _ _ hiK, Function.update_of_ne hi]
          · simp [Finset.piecewise_eq_of_notMem _ _ _ hiK, hv', Function.update_of_ne hi]
      rw [hw2]
      have hadd := hψ j (K.piecewise u v) (v j - u j) (u j)
      rw [sub_add_cancel] at hadd
      have h1 : ψ (K.piecewise u v) = ψ (Function.update (K.piecewise u v) j (v j)) := congrArg ψ hw1
      rw [h1, hadd, pow_succ]
      simp only [mul_neg, mul_one, neg_smul, smul_add]
      abel
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e1, ih v']
    congr 1
    funext i
    by_cases hi : i = j
    · subst hi
      simp [hv', hj]
    · by_cases hiJ : i ∈ J
      · simp [Finset.piecewise_eq_of_mem _ _ _ hiJ, hv', Function.update_of_ne hi, hi]
      · simp [Finset.piecewise_eq_of_notMem _ _ _ hiJ, hv', Function.update_of_ne hi, hi]

end mult

section expansion2

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {r : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

lemma conj_iterate_ep (n : ℕ) (t : ZMod p) :
    (starRingEnd ℂ)^[n] (ep p t) = ep p (((-1 : ℤ) ^ n) • t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, conj_ep, pow_succ]
    congr 1
    simp [mul_smul, neg_smul]

lemma prod_ep {α : Type*} (s : Finset α) (t : α → ZMod p) :
    ∏ a ∈ s, ep p (t a) = ep p (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ep_add]

lemma sum_piecewise_eq (I : Finset (Fin r)) (u v : Fin r → 𝔾) :
    ∑ i, I.piecewise u v i = ∑ i, v i - ∑ i ∈ I, (v i - u i) := by
  have : ∀ i, I.piecewise u v i = v i - (if i ∈ I then v i - u i else 0) := by
    intro i
    by_cases hi : i ∈ I <;> simp [hi, Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- **Box-norm expansion, corrected sign** (deviation from the printed claim,
[GM] L4266-L4268, see the module docstring): for `ψ` additive in each coordinate of `G^r` and
`f̃_x(a) = f(x - a_1 - ⋯ - a_r) ω^{ψ(a)}`,
`𝔼_x ‖f̃_x‖_{□^r}^{2^r} (as boxNormPow) = 𝔼_{a_{[r]}} 𝔼_x d_{a_1}⋯d_{a_r} f(x) ω^{ψ(-a)}`; the printed `ω^{ψ(a)}` on the right
is the case `r` even. -/
theorem boxNormPow_expansion_corrected (ψ : (Fin r → 𝔾) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    (f : 𝔾 → ℂ) :
    𝔼 x : 𝔾, boxNormPow (fun a : Fin r → 𝔾 => f (x - ∑ i, a i) * ep p (ψ a)) =
      𝔼 a : Fin r → 𝔾, 𝔼 x : 𝔾, mderIter r a f x * ep p (ψ (-a)) := by
  -- the inner box average
  have hin : ∀ x : 𝔾, boxNormPow (fun a : Fin r → 𝔾 => f (x - ∑ i, a i) * ep p (ψ a)) =
      𝔼 u : Fin r → 𝔾, 𝔼 v : Fin r → 𝔾,
        cubeProd r f (v - u) (x - ∑ i, v i) * ep p (ψ (v - u)) := by
    intro x
    unfold boxNormPow
    refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun v _ => ?_
    simp only [iterate_conj_mul]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [← cubeF_eq]
      refine Finset.prod_congr rfl fun I _ => ?_
      congr 2
      rw [sum_piecewise_eq]
      have : ∀ i, (v - u) i = v i - u i := fun i => rfl
      simp only [this]
      abel
    · simp only [conj_iterate_ep, prod_ep]
      congr 1
      have h := sum_powerset_piecewise ψ hψ Finset.univ u v
      rw [Finset.powerset_univ] at h
      simpa [Finset.piecewise_univ] using h
  simp only [hin]
  set H : 𝔾 → (Fin r → 𝔾) → ℂ := fun y a => cubeProd r f a y * ep p (ψ a) with hH
  have step1 : ∀ u v : Fin r → 𝔾, (𝔼 x : 𝔾, cubeProd r f (v - u) (x - ∑ i, v i) * ep p (ψ (v - u))) =
      𝔼 y : 𝔾, H y (v - u) := by
    intro u v
    exact Fintype.expect_equiv (Equiv.subRight (∑ i, v i)) _ _ (fun x => rfl)
  have step2 : (𝔼 x : 𝔾, 𝔼 u : Fin r → 𝔾, 𝔼 v : Fin r → 𝔾,
      cubeProd r f (v - u) (x - ∑ i, v i) * ep p (ψ (v - u))) = 𝔼 a : Fin r → 𝔾, 𝔼 y : 𝔾, H y a := by
    rw [Finset.expect_comm]
    have e1 : ∀ u : Fin r → 𝔾, (𝔼 x : 𝔾, 𝔼 v : Fin r → 𝔾,
        cubeProd r f (v - u) (x - ∑ i, v i) * ep p (ψ (v - u))) =
        𝔼 a : Fin r → 𝔾, 𝔼 y : 𝔾, H y a := by
      intro u
      rw [Finset.expect_comm]
      simp only [step1 u]
      exact Fintype.expect_equiv (Equiv.subRight u) _ _ (fun v => rfl)
    simp only [e1]
    simp
  rw [step2]
  -- change `a ↦ -a` and identify `mderIter`
  have hm : ∀ a : Fin r → 𝔾, (𝔼 x : 𝔾, mderIter r a f x * ep p (ψ (-a))) = 𝔼 y : 𝔾, H y (-a) := by
    intro a
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [mderIter_eq_cubeProd]
    rfl
  simp only [hm]
  exact (Fintype.expect_equiv (Equiv.neg (Fin r → 𝔾)) (fun a => 𝔼 y : 𝔾, H y (-a))
    (fun a => 𝔼 y : 𝔾, H y a) (fun a => rfl)).symm

end expansion2

end GM
end RestrictedAPInverse
