module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Basic.GowersNorm
public import RestrictedAPInverse.Toolbox.GowersRecursion
public import RestrictedAPInverse.GM.Bridges

/-!
# [GM] §12.3: multiplicative derivatives and the uniformity norms

* `GM.mder` — the multiplicative derivative ([GM] L4128): `d_a f(x) = f(x) conj f(x - a)`;
  `GM.mderIter m a f` is `d_{a_1} ⋯ d_{a_m} f` (the derivatives commute, `mder_comm`).
* `GM.gmCubeAvg` — the uniformity norms ([GM] L282-L284): `‖f‖_{U^k}^{2^k} = 𝔼_{x,a_1..a_k}
  ∏_{ε ∈ {0,1}^k} Conj^{|ε|} f(x - ∑ ε_i a_i)`. It agrees with the frozen `gowersCubeAvg` (the substitution `a ↦ -a`,
  `gmCubeAvg_eq_gowersCubeAvg`), so the frozen `gowersNorm` is the [GM] norm (`gmNorm_eq_gowersNorm`); no second norm
  is introduced.
* `GM.base_case` — the base case of the inverse theorem.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section deriv

variable {G : Type*} [AddCommGroup G]

/-- **`GM.def-multiplicative-derivative`** ([GM] L4128): the multiplicative derivative
`d_a f (x) = f(x) conj f(x - a)`. -/
def mder (a : G) (f : G → ℂ) : G → ℂ := fun x => f x * conj (f (x - a))

/-- `d_{a_1} ⋯ d_{a_m} f` ([GM] L4182 notation `d_{a_{[m]}}`), `d_{a_1}` being applied last. -/
def mderIter : (m : ℕ) → (Fin m → G) → (G → ℂ) → (G → ℂ)
  | 0, _, f => f
  | m + 1, a, f => mder (a 0) (mderIter m (Fin.tail a) f)

lemma mder_comm (a b : G) (f : G → ℂ) : mder a (mder b f) = mder b (mder a f) := by
  funext x
  simp only [mder, map_mul, Complex.conj_conj]
  rw [show x - a - b = x - b - a by abel]
  ring

lemma mder_mderIter_comm (m : ℕ) (a : Fin m → G) (b : G) (f : G → ℂ) :
    mder b (mderIter m a f) = mderIter m a (mder b f) := by
  induction m generalizing b f with
  | zero => rfl
  | succ m ih =>
    simp only [mderIter]
    rw [mder_comm, ih]

lemma mderIter_succ' (m : ℕ) (a : Fin (m + 1) → G) (f : G → ℂ) :
    mderIter (m + 1) a f = mderIter m (Fin.tail a) (mder (a 0) f) := by
  simp only [mderIter]
  rw [mder_mderIter_comm]

/-- The derivative `d_{a_1} ⋯ d_{a_m} f(x)` is the cube product `∏_ε Conj^{|ε|} f(x - ∑ ε_i a_i)`. -/
lemma mderIter_eq_cubeProd (m : ℕ) (a : Fin m → G) (f : G → ℂ) :
    mderIter m a f = fun x => cubeProd m f (fun i => -a i) x := by
  induction m generalizing f with
  | zero => funext x; simp [mderIter, cubeProd]
  | succ m ih =>
    funext x
    rw [mderIter_succ', ih]
    have e : (fun i : Fin (m + 1) => -a i) = Fin.cons (-a 0) (fun i : Fin m => -Fin.tail a i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    rw [e, ← cubeProd_mul_conj_shift]
    have hm : mder (a 0) f = fun y => f y * conj (f (y + -a 0)) := by
      funext y
      simp [mder, sub_eq_add_neg]
    simp only [hm]

end deriv

section norm

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **`GM.uniformity-norms`** ([GM] L282-L284): the defining average of `‖f‖_{U^k}^{2^k}`,
`𝔼_{x,a_1..a_k} ∏_{ε ∈ {0,1}^k} Conj^{|ε|} f(x - ∑ ε_i a_i)`. -/
def gmCubeAvg (k : ℕ) (f : G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 a : Fin k → G, ∏ ε : Fin k → Fin 2,
    (starRingEnd ℂ)^[∑ i, (ε i : ℕ)] (f (x - ∑ i, (ε i : ℕ) • a i))

/-- The [GM] cube average is the frozen `gowersCubeAvg` (substitute `a ↦ -a`). -/
theorem gmCubeAvg_eq_gowersCubeAvg (k : ℕ) (f : G → ℂ) : gmCubeAvg k f = gowersCubeAvg k f := by
  unfold gmCubeAvg gowersCubeAvg
  refine Finset.expect_congr rfl fun x _ => ?_
  refine (Fintype.expect_equiv (Equiv.neg (Fin k → G)) _ _ fun a => ?_)
  refine Finset.prod_congr rfl fun ε _ => ?_
  simp [sub_eq_add_neg]

/-- The [GM] norm `‖f‖_{U^k} = ‖𝔼 ∏ …‖^{1/2^k}` is the frozen `gowersNorm`. -/
theorem gmNorm_eq_gowersNorm (k : ℕ) (f : G → ℂ) :
    ‖gmCubeAvg k f‖ ^ ((1 : ℝ) / 2 ^ k) = gowersNorm k f := by
  rw [gmCubeAvg_eq_gowersCubeAvg]; rfl

/-- `‖f‖_{U^k}^{2^k} = 𝔼_a 𝔼_x d_{a_1} ⋯ d_{a_k} f(x)`. -/
theorem gowersCubeAvg_eq_expect_mderIter (k : ℕ) (f : G → ℂ) :
    gowersCubeAvg k f = 𝔼 a : Fin k → G, 𝔼 x : G, mderIter k a f x := by
  rw [gowersCubeAvg_eq_expect_cubeProd, Finset.expect_comm]
  refine (Fintype.expect_equiv (Equiv.neg (Fin k → G)) _ _ fun a => ?_)
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [mderIter_eq_cubeProd]
  simp

end norm

/-- **Base case of `UkInverseTheorem`** ([GM] L4247, "by induction on `k`"; base case `k = 1`): for
`f : 𝔽_pⁿ → 𝔻` with `‖f‖_{U^1} ≥ δ` the constant polynomial `0` (degree `≤ 0`) has `|𝔼 f e_p(0)| = ‖f‖_{U^1} ≥ δ`. -/
theorem base_case (p : ℕ) [Fact p.Prime] (_hp : 1 ≤ p) (n : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (_hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : δ ≤ gowersNorm 1 f) :
    ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ 1 - 1 ∧
      δ ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ := by
  refine ⟨0, by simp, ?_⟩
  rw [← gowersNorm_one_eq] at *
  simpa [ep_zero, gowersNorm_one_eq] using hδ

end GM
end RestrictedAPInverse
