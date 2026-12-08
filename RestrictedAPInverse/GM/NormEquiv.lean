module

public import RestrictedAPInverse.GM.Basic
public import RestrictedAPInverse.GM.Bridges

/-!
# [GM]/[Mil26]: the two conventions for the `U^k` norm agree

Comparison of the two conventions (`arXiv:2609.33733v2/multihom2.tex` L256-L259 against
`arXiv:2002.11667v4/quantitative-Uk.tex` L282-L284); the sources do not prove their equivalence, which is proved here.

* `GM.mil26Der a f` — the [Mil26] multiplicative derivative `∂_a f(x) = f(x + a) conj f(x)` (L257);
  `GM.mil26DerIter k a f` is `∂_{a_1} ⋯ ∂_{a_k} f`.
* `GM.mil26DerIter_eq` — `∂_{a_1} ⋯ ∂_{a_k} f(x) = Conj^k (∏_ε Conj^{|ε|} f(x + ε·a))`.
* `GM.mil26_gm_cubeAvg` — `𝔼_{x,a} ∂_{a_1} ⋯ ∂_{a_k} f(x) = 𝔼_{x,a} ∏_ε Conj^{|ε|} f(x - ε·a)` (the [GM] average
  `gmCubeAvg`), for every `k ≥ 0`; the [Mil26] average `|G|^{-k-1} ∑_{x,a}` is the expectation over `(x, a)`.
* `GM.mil26_norm_eq_gm_norm` — the two norms `‖·‖^{2^{-k}}` of the averages agree, and equal the frozen `gowersNorm`.

Proof: the cube product is the `k`-fold iterated derivative up to `Conj^k` (induction on `k` with `cubeProd_cons`); for
`k ≥ 1` the average is a nonnegative real, which `Conj^k` fixes; `a ↦ -a` gives the [GM] form (`gmCubeAvg_eq_gowersCubeAvg`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section

variable {G : Type*} [AddCommGroup G]

/-- [Mil26] L257: the discrete multiplicative derivative `∂_a f(x) = f(x + a) conj f(x)`. -/
def mil26Der (a : G) (f : G → ℂ) : G → ℂ := fun x => f (x + a) * conj (f x)

/-- `∂_{a_1} ⋯ ∂_{a_k} f` ([Mil26] L257-L259). -/
def mil26DerIter : (k : ℕ) → (Fin k → G) → (G → ℂ) → (G → ℂ)
  | 0, _, f => f
  | k + 1, a, f => mil26Der (a 0) (mil26DerIter k (Fin.tail a) f)

lemma conj_iterate_mul (n : ℕ) (z w : ℂ) :
    (starRingEnd ℂ)^[n] (z * w) = (starRingEnd ℂ)^[n] z * (starRingEnd ℂ)^[n] w := by
  induction n generalizing z w with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_mul, ih]

/-- `∂_{a_1} ⋯ ∂_{a_k} f(x) = Conj^k ∏_ε Conj^{|ε|} f(x + ε·a)`. -/
lemma mil26DerIter_eq (k : ℕ) (a : Fin k → G) (f : G → ℂ) (x : G) :
    mil26DerIter k a f x = (starRingEnd ℂ)^[k] (cubeProd k f a x) := by
  induction k generalizing f x with
  | zero => simp [mil26DerIter, cubeProd]
  | succ k ih =>
    have hc : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    rw [hc, cubeProd_cons]
    simp only [mil26DerIter, mil26Der, Fin.tail_cons, Fin.cons_zero]
    rw [ih, ih, conj_iterate_mul, Function.iterate_succ_apply', Function.iterate_succ_apply]
    simp only [Complex.conj_conj]
    ring

lemma conj_iterate_expect {J : Type*} [Fintype J] (n : ℕ) (g : J → ℂ) :
    (starRingEnd ℂ)^[n] (𝔼 j, g j) = 𝔼 j, (starRingEnd ℂ)^[n] (g j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_expect]; simp [Function.iterate_succ_apply']

lemma conj_iterate_ofReal (n : ℕ) (r : ℝ) : (starRingEnd ℂ)^[n] (r : ℂ) = r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Complex.conj_ofReal]

/-- **Equivalence of the two norm conventions** ([Mil26] L256-L259 against [GM] L282-L284): the [Mil26] average
`𝔼_{x,a_{[k]}} ∂_{a_1}⋯∂_{a_k} f(x)` (`∂_a f(x) = f(x + a) conj f(x)`) equals the [GM] average `gmCubeAvg k f =
𝔼_{x,a} ∏_ε Conj^{|ε|} f(x - ε·a)`, for every finite abelian group `G`, `f : G → ℂ` and `k`. -/
theorem mil26_gm_cubeAvg [Fintype G] (k : ℕ) (f : G → ℂ) :
    (𝔼 x : G, 𝔼 a : Fin k → G, mil26DerIter k a f x) = gmCubeAvg k f := by
  rw [gmCubeAvg_eq_gowersCubeAvg, gowersCubeAvg_eq_expect_cubeProd]
  simp only [mil26DerIter_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · obtain ⟨-, h1⟩ := gowersCubeAvg_eq_ofReal k hk f
    have h2 : (𝔼 x : G, 𝔼 a : Fin k → G, cubeProd k f a x) = ((gowersNorm k f ^ 2 ^ k : ℝ) : ℂ) := h1
    simp only [← conj_iterate_expect]
    rw [h2, conj_iterate_ofReal]

/-- The norms agree: `‖𝔼_{x,a} ∂_{a_1}⋯∂_{a_k} f(x)‖^{2^{-k}} = ‖f‖_{U^k}` (the frozen `gowersNorm`, which is the [GM]
norm by `gmNorm_eq_gowersNorm`). -/
theorem mil26_norm_eq_gm_norm [Fintype G] (k : ℕ) (f : G → ℂ) :
    ‖𝔼 x : G, 𝔼 a : Fin k → G, mil26DerIter k a f x‖ ^ ((1 : ℝ) / 2 ^ k) = gowersNorm k f := by
  rw [mil26_gm_cubeAvg, gmNorm_eq_gowersNorm]

end

end GM
end RestrictedAPInverse
