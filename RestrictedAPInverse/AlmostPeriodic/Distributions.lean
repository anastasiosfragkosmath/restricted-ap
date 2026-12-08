module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Binomial and hypergeometric laws
Local notation for the two finite laws used by the L^p almost-periodicity argument of Croot--Sisask
(`arXiv:1003.2978v2/prob-almost-periods.tex`, Appendix A, L718-L777):

* `binomPMF n p j`: `P(Y = j) = C(n,j) p^j (1-p)^(n-j)` for `Y` binomial with parameters `n`, `p`;
* `hyperPMF N M k j`: `P(X = j) = C(M,j) C(N-M,k-j) / C(N,k)` for `X` hypergeometric with parameters `N`, `M`, `k`
  (L329-L332, L718-L722); it is `0` for `j > k`, so that it is a probability mass function on all of `ℕ` when `M ≤ N`,
  `k ≤ N`;
* `binomExpect`, `hyperExpect`: the expectation `E f(Y)`, `E f(X)` as the finite sum over the support;
* `binomProb`: `P(Y ∈ {x | P x})`.

Nothing here is a statement of the source; these are the definitions the statements of the package are written in.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.AlmostPeriodic

open Finset

/-- (Local definition; [CrootSisask] Appendix A, L734-L739.) The binomial probability mass function
`P(Y = j) = C(n,j) p^j (1-p)^(n-j)`, `Y` binomial with parameters `n` and `p`; `0` for `j > n`. -/
def binomPMF (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- (Local definition.) `E f(Y)` for `Y` binomial with parameters `n` and `p`. -/
def binomExpect (n : ℕ) (p : ℝ) (f : ℝ → ℝ) : ℝ := ∑ j ∈ range (n + 1), binomPMF n p j * f j

open Classical in
/-- (Local definition.) `P(Y ∈ {x | P x})` for `Y` binomial with parameters `n` and `p`. -/
def binomProb (n : ℕ) (p : ℝ) (P : ℝ → Prop) : ℝ := binomExpect n p (fun x => if P x then 1 else 0)

/-- (Local definition; [CrootSisask] L329-L332, L718-L722.) The hypergeometric probability mass function
`P(X = j) = C(M,j) C(N-M,k-j) / C(N,k)` (`j ≤ k`), `X` the number of marked objects when `k` objects are drawn without
replacement from `N` objects of which `M` are marked; `0` for `j > k`. -/
def hyperPMF (N M k j : ℕ) : ℝ :=
  if j ≤ k then (M.choose j : ℝ) * ((N - M).choose (k - j) : ℝ) / (N.choose k : ℝ) else 0

/-- (Local definition.) `E f(X)` for `X` hypergeometric with parameters `N`, `M`, `k`. -/
def hyperExpect (N M k : ℕ) (f : ℝ → ℝ) : ℝ := ∑ j ∈ range (k + 1), hyperPMF N M k j * f j

end RestrictedAPInverse.AlmostPeriodic
