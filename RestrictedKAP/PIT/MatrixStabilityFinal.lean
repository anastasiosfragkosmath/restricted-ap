module

public import RestrictedKAP.PIT.AppBSteps

/-!
# `matrix_stability`, proved

`matrix_stability` (formerly a `sorry` in `External.lean`) follows from Corollary B.6 in the form
`AppBSteps.appB_6_proof` (all ten step lemmas are proved), through the table dictionary of
`MatrixStability.lean` (copied here with `appB_6` replaced by `appB_6_proof`).
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT

open MvPolynomial

/-- **Corollary B.6, table form** (copy of `appB_6_tables` using the proved `appB_6_proof`). -/
theorem appB_6_tables_final (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (U : Fin l → Type) [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
          [∀ i, Fintype (U i)] [DecidableEq (Fin l)] (r c : ℕ)
          (M : G → MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p))),
          ∃ L : G →ₗ[ZMod p]
              MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)),
            (𝔼 a : G, 𝔼 u : (∀ i, U i), ((M a u - L a u).rank : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, 𝔼 u : (∀ i, U i),
                ((M a u + M b u - M (a + b) u).rank : ℝ) := by
  classical
  obtain ⟨C, hC, h⟩ := AppBSteps.appB_6_proof l
  refine ⟨C, hC, ?_⟩
  intro p _ hp G _ _ _ U _ _ _ hdec r c M
  obtain rfl : hdec = instDecidableEqFin l := Subsingleton.elim _ _
  have : ∀ i, Module.Finite (ZMod p) (U i) := fun i => Module.Finite.of_finite
  let nn : Fin l → ℕ := fun i => Module.finrank (ZMod p) (U i)
  let bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i) :=
    fun i => Module.finBasis (ZMod p) (U i)
  obtain ⟨T, hTm, h1, h2⟩ := h p hp nn G r c (fun g => tabPoly bas (M g))
    (fun g a b => tabPoly_isBlockMultilinear bas (M g) a b)
  let L : G →ₗ[ZMod p]
      MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)) :=
    { toFun := fun g => mlOfPoly bas (T g) (hTm g)
      map_add' := by
        intro g g'
        ext u : 1
        simp only [mlOfPoly_apply, map_add, evalMat_add, add_apply]
      map_smul' := by
        intro s g
        ext u : 1
        ext a b
        simp [mlOfPoly_apply, evalMat] }
  refine ⟨L, ?_⟩
  have hbij : Function.Bijective (uOf bas) :=
    ⟨fun x y hxy => by simpa [xOf_uOf] using congrArg (xOf bas) hxy,
     fun u => ⟨xOf bas u, uOf_xOf bas u⟩⟩
  have hL : ∀ g x, L g (uOf bas x) = evalMat x (T g) := by
    intro g x
    show mlOfPoly bas (T g) (hTm g) (uOf bas x) = _
    rw [mlOfPoly_apply, xOf_uOf]
  have e1 : (𝔼 a : G, 𝔼 u : (∀ i, U i), ((M a u - L a u).rank : ℝ)) =
      𝔼 h : G, 𝔼 x : BlockVars nn → ZMod p,
        ((evalMat x (tabPoly bas (M h) - T h)).rank : ℝ) := by
    refine Finset.expect_congr rfl fun a _ => ?_
    symm
    refine Fintype.expect_bijective (uOf bas) hbij _ _ fun x => ?_
    rw [evalMat_sub, evalMat_tabPoly, hL]
  have e2 : (𝔼 a : G, 𝔼 b : G, 𝔼 u : (∀ i, U i),
      ((M a u + M b u - M (a + b) u).rank : ℝ)) =
      𝔼 a : G, 𝔼 b : G, 𝔼 x : BlockVars nn → ZMod p,
        ((evalMat x (addDefect (fun g => tabPoly bas (M g)) a b)).rank : ℝ) := by
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
    symm
    refine Fintype.expect_bijective (uOf bas) hbij _ _ fun x => ?_
    simp only [addDefect, evalMat_sub, evalMat_add, evalMat_tabPoly]
  rw [e1, e2]
  exact h2

/-- **Matrix stability** ([PIT26, §1.2 and Appendices A–B]). Let `M(a; u₁, …, u_l)` be a matrix
over `𝔽_p`, arbitrary in `a ∈ G` and multilinear in the side variables `u`. Then there is a table
`L`, linear in `a` and multilinear in `u`, with
`𝔼_{a,u} rank(M(a;u) - L(a;u)) ≤ C_{p,l} 𝔼_{a,b,u} rank(M(a;u) + M(b;u) - M(a+b;u))`.
Used in [PIT26] with `p ≥ 5` and `0 ≤ l ≤ s - 4`. Proved, no `sorry`. -/
theorem matrix_stability (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
        (U : Fin l → Type) [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
        [∀ i, Fintype (U i)] [DecidableEq (Fin l)] (r c : ℕ)
        (M : G → MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p))),
        ∃ L : G →ₗ[ZMod p] MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)),
          (𝔼 a : G, 𝔼 u : (∀ i, U i), ((M a u - L a u).rank : ℝ)) ≤
            C * 𝔼 a : G, 𝔼 b : G, 𝔼 u : (∀ i, U i),
              ((M a u + M b u - M (a + b) u).rank : ℝ) := by
  obtain ⟨C, hC, h⟩ := appB_6_tables_final l
  exact ⟨C, hC, fun G _ _ _ U _ _ _ _ r c M => h p hp G U r c M⟩

end RestrictedKAP.PIT
