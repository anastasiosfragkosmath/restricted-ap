module

public import RestrictedKAP.PIT.ScalarInduction
public import RestrictedKAP.PIT.External
public import RestrictedKAP.PIT.Interpolation
public import RestrictedKAP.PIT.UnaryChart
public import RestrictedKAP.PIT.RAssertionBridge
public import RestrictedKAP.PIT.CommonFactors
public import RestrictedKAP.PIT.CommonFactorsProofs

/-!
# Proposition 6.1 reduced to step lemmas ([PIT26, §6.1], `pit26.txt` lines 1203-1295)

Shared definitions and helpers for Proposition 6.1. The five step statements are recorded as
comments below; each is proved in its own file (`AffineStepChart`, `AffineStepCells`,
`AffineStepTail`, `AffineStepMulti`, `AffineStepFix`), and `AffineFitFinal.affine_fit_final`
assembles them, together with `chen_ye`.

Conventions.  `j = d + 1`; the physical slots are `V : Fin (d+1) → Type`; the first `d` slots are
the "raw" slots `U = ⊗_{i<d} V_i` and the last slot is `W = V (Fin.last d)`.  A `(d+1)`-linear
form is evaluated at `Fin.snoc u w`.  A quadruple is a triple `(a, b, c)` standing for
`(a, b, c, a + b - c)`.

* `chart_exists`  (S0, paragraph 1)  : the chart `ψ` of §5 (`simultaneous_interpolation` and
  `unary_chart`) in an abstract interface.
* `cells_exist`   (S1, paragraph 2)  : cells at a fixed probe (U², Hölder, graph PFR, greedy).
* `tail_integration` (S2, paragraphs 3-4) : random chart, three-point tests, tail integration.
* `multilinearize` (S3, paragraph 5) : mean-matrix stability slot by slot.
* `fix_h0` (S4, paragraph 6)         : Cauchy-Schwarz classification, Jensen, fixing `h₀`.
* The threshold + Chen-Ye + restoring `T_h` (S5, last paragraph) is carried out in
  `affine_fit_proof` itself.
-/

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace RestrictedKAP.PIT.AffineSteps

open RestrictedKAP.PIT
open Classical

/-- The (ordinary) rank of a linear map, `dim range`. -/
abbrev lrank {p : ℕ} {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (f : X →ₗ[ZMod p] Y) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range f)

/-- `lab` is a *cell system* for the set `Q` of quadruples and the label map `M : G → Y`, with
total reference mass `N`, size parameter `B` and constant `Cc`: the first label `q.1` of every
`q ∈ Q` satisfies `M q.1 = lab q q.1` (the affine map `lab q` is the label of the cell of `q`; two
quadruples are in the same cell iff they have the same `lab`), and for all `t ≥ 0` the quadruples
lying in cells of mass `< p^{-t} N` number at most `p^{Cc B - t / Cc} N`. -/
def HasCells (p : ℕ) {G Y : Type*} [AddCommGroup G] [Module (ZMod p) G] [AddCommGroup Y]
    [Module (ZMod p) Y] (Q : Finset (G × G × G)) (M : G → Y) (N B Cc : ℝ)
    (lab : G × G × G → (G →ᵃ[ZMod p] Y)) : Prop :=
  (∀ q ∈ Q, M q.1 = lab q q.1) ∧
    ∀ t : ℝ, 0 ≤ t →
      ((Q.filter fun q => ((Q.filter fun q' => lab q' = lab q).card : ℝ) < (p : ℝ) ^ (-t) * N).card
        : ℝ) ≤ (p : ℝ) ^ (Cc * B - t / Cc) * N

/-  **S0 (paragraph 1, lines 1213-1227): the chart.**
For every quadruple `q = (a,b,c)` of the family `E` whose defect `D_q T = T_a + T_b - T_c - T_{a+b-c}`
has partition rank at most `r`, take in each of the at most `r` partition products the factor
omitting the last slot `W`; this is a form on a nonempty `I ⊆ [d]`.  Applying the chart of §5
(`simultaneous_interpolation` with `l = d`, whose hypotheses `R_q`, `2 ≤ q ≤ d`, come from
`common_physical_factors_ran`, `CommonFactorsRan.rAssertion` and `Bridge.rAssertion_bridge`; for
`d = 1` use `Unary.unary_chart`) to these equation lists gives a law `ψd q` of linear maps
`ψ : X → X` on `X = ⊗_{i<d} V_i` (resp. `X = V_0`), `tp u = ⊗ u`, such that
* `Φ h : X →ₗ W*` is the linearization of `T_h` (`Φ h (tp u) w = T_h (u, w)`);
* the chart is exact on the defect: `D_q T (ψ (tp u), ·) = 0` (this is the "defining partial
  contraction identity": the partition decomposition of `D_q T` expresses it as a sum of products
  of the killed factor and a multilinear form in the remaining raw slots and `w`; expand the latter
  into pure products of functionals);
* `pr (T_h - T_h ∘ (ψ, 1)) ≤ Cpd * r` for every `h` (property 2 of Proposition 5.1; the passage from
  `ExtraPartitionRankLE` to `PartitionRankLE` of the `(d+1)`-form is just adding `last` to the
  support of `β_s` and noting `γ_s` lives on the complement);
* joint domination for `m = 1` and `m = 3` raw points (property 3), with exponent
  `Cm m * (1 + r) ≤ D0 * (1 + r)`.
`D0 = max (Cpd, Cm 1, Cm 3)`, which depends on `p, d` only.
Proved as `Chart.chart_exists_proof` in `AffineStepChart.lean`. -/

/-  **S1 (paragraph 2, lines 1228-1252): the cell lemma.**
Let `Q` be a set of additive quadruples `(a,b,c,a+b-c)` in `H` on which the label map
`M : G → Y` is exactly additive (`M a + M b = M c + M d`, i.e. the exact linear relations of the
paper at a fixed probe `v`, `M h = T_h(v, ·)`), `N` a reference mass with `p^{-B}|G|³ ≤ N ≤ |G|³`
(`N = |E|`, `B ≥ log_p(1/α)`) and `|Q| ≤ N`.  Run the greedy partition: at each stage pick the
affine map `A : G → Y` capturing the largest number of remaining quadruples (counted by their
first label `a` with `M a = A a`, ties broken by a fixed order), remove them, repeat; `lab q` is
the map of the stage at which `q` is removed.  Distinct stages have distinct maps (a later stage
cannot capture anything the earlier map captures), so cells = fibres of `lab`, and the masses are
non-increasing along the stages.  If `a` is the remaining mass relative to `N` and `a₀ = aN/|G|³ ≥
a p^{-B}` the ambient density of the remainder, keep the first labels incident to `≥ (a₀/2)|G|²`
remaining quadruples (they carry `≥ a₀|G|³/2` of them); for characters `χ ∈ Y^*` put
`g_{D,χ}(h) = 1_D(h) χ(M h)`; orthogonality in `χ` and Fourier expansion with Hölder
(`‖g_{H,χ}‖_{U²} ≤ 1`) give `a₀/2 ≤ (E_χ ‖g_{S,χ}‖_{U²}⁴)^{1/4}`, and `E_χ ‖g_{S,χ}‖_{U²}⁴` is
the density of exact quadruples with all four labels in `S`, hence `≥ (a₀/2)⁴`.  Graph PFR
(`graph_pfr`) yields an affine map agreeing with `M` on `≫ a₀^{O(1)}|G|` labels of `S`, each
incident to `≥ (a₀/2)|G|²` remaining quadruples, so the first cell has mass
`b ≥ p^{-C B} a^C` (relative to `N`; `B ≥ 1` absorbs `c_p`).  If the first cell of mass `< p^{-t}N`
is reached when the remainder is `a`, then `a < p^{C B - t/C}`, and all later cells (which are the
only cells of mass `< p^{-t}N`, by monotonicity) lie in the remainder.
Proved as `Cells.cells_exist_proof` in `AffineStepCells.lean`. -/

/-  **S2 (paragraphs 3-4, lines 1253-1271): random chart, three-point tests, tail integration.**
Abstract interface of the chart: `X` a finite `𝔽_p`-space, `tp : ∏ V_i → X` multilinear (the
pure tensor map), `Φ h : X →ₗ W*` the linearization of `T_h` (so `F_h(u,·) = Φ h (ψ (tp u))` is
multilinear in the raw point `u`), `ψd q` the law of the chart for the quadruple `q ∈ E`.
Hypotheses: `E ⊆` quadruples in `H` with `|E| ≥ p^{-B}|G|³`; the chart is exact on the defect
(`hkill`); joint domination for tuples of `m = 1` and `m = 3` raw points with exponent `D`
(`hdom`); and the cell systems of S1 at every probe `v ∈ X` for the quadruples
`Q_v = {q ∈ E : D_q (v, ·) = 0}` (`hcells`; these are fixed before any chart is drawn).
Conclusion: there are a chart outcome `(q0, ψ0)` in the support and a table `C(u) : G ⊕ 𝔽_p → W*`
(the linearization of the affine map of the cell of `q0` at `v = ψ0 (tp u)`) such that
`g(u) = |G|⁻¹ |{h ∈ H : F_h(u,·) = C(u)(h,1)}| > 0` and
`E_u[-log_p g(u)] + Σ_i E_{test i} rank(C(u) + C(u') - C(u'')) ≤ K2 (B + D)`, where test `i` takes
`u` uniform, `x` uniform in the `i`-th slot, `u' = u[i := x]`, `u'' = u[i := u_i + x]`.
Why true: for a tuple `(v_1,..,v_l)` of probes, `l ∈ {1,3}`, let `b*` be the relative (to `|E|`) mass
of the intersection of the cells of `q0`.  Each label `a'` of a quadruple in the intersection has
`F_{a'}(u_s,·) = C(u_s)(a',1)` at every position, so `g(u_1) ≥ α b* ≥ p^{-B} b*` and, by
multilinearity of `F_{a'}`, `D_i C` vanishes on `≥ p^{-B} b* |G|` vectors `(a',1)`, whence
`rank D_i C ≤ 1 + B + log_p(1/b*)`.  Under the reference law (independent `q`, probes distributed
as `σ`) the event `b* < p^{-z}` and admission has probability `≤ l p^{C B - t'/C} + p^{l t' - z}`
(light marginal cell, resp. at most `p^{l t'}` heavy cell patterns each of mass `< p^{-z}`), so by
joint domination the actual tail is `≤ min{1, p^D (l p^{CB - z/(2lC)} + p^{-z/2})}`; integrating
in `z` gives `E[-log_p b*] = O(B + D)`; average over the single random `(q, ψ)` (same marginal in
all `d + 1` experiments) and fix one outcome.
Proved as `Tail.tail_integration_proof` in `AffineStepTail.lean`. -/

/-  **S3 (paragraph 5, lines 1272-1280): mean matrix stability, slot by slot.**
For an arbitrary table `C` of linear maps (matrices) in `d` raw variables there is a multilinear
table `A` with `E_u rank(C u - A u) ≤ K1 Σ_i E_{test i} rank(C u + C u' - C u'')`.
Why true: put `M₀ = C`; for `i = 1..d` apply `matrix_stability` (with `l = i - 1`) in slot `i`
with the already linearized slots `< i` as side variables (`M_{i-1}` is multilinear in them) and
the slots `> i` fixed (the stability inequality is applied for each value of the later variables
and averaged), obtaining `M_i`, linear in slots `≤ i`, with
`E rank(M_{i-1} - M_i) ≤ C_{p,i} E rank(D_i M_{i-1})`.  Since `D_i M_{i-1} = D_i M₀ - D_i(M₀ - M_{i-1})`
and `rank D_i N ≤ rank N(u) + rank N(u') + rank N(u'')` with each of the three vertices having the uniform
marginal, `E rank D_i M_{i-1} ≤ E rank D_i M₀ + 3 Σ_{k<i} E rank(M_{k-1} - M_k)`; induct.  Finally
`rank(C - A) ≤ Σ_i rank(M_{i-1} - M_i)` pointwise.  (Choose bases of `X`, `Y` to pass to matrices.)
Proved as `Multi.multilinearize_proof` in `AffineStepMulti.lean`. -/

/-  **S4 (paragraph 6, lines 1281-1291): Cauchy-Schwarz classification and fixing `h₀`.**
`F_h` are `(d+1)`-linear forms, `C(u) : G ⊕ 𝔽_p → W*` a table, `A` a multilinear table, and
`g(u) = |G|⁻¹ |{h ∈ H : F_h(u,·) = C(u)(h,1)}| > 0`.  Suppose
`E_u[rank(C(u) - A(u)) + log_p(1/g(u))] ≤ K`.  Fix `u`; classify the labels `h` of the defining set
`S(u)` by the value of `(C(u) - A(u))(h,1) ∈ range`; two independent uniform labels lie in the same
class with probability `≥ g(u)² p^{-rank(C(u)-A(u))}` (Cauchy-Schwarz, the range has `p^{rank}`
elements), and then `F_h(u,·) - F_{h0}(u,·) = C(u)((h-h0,0)) = A(u)((h-h0,0))` since
`C(u) - A(u)` kills `(h-h0, 0)`.  Averaging in `u` and Jensen
(`E_u p^{-(2 log(1/g) + rank)} ≥ p^{-2K}`), then fixing `h₀` by averaging in `h₀`, gives an affine
field `P(h) = F_{h₀} + A(·)(h-h₀, 0)` with
`E_h 1_H(h) Pr_u[(F_h - P(h))(u,·) = 0] ≥ p^{-2K}`, and
`Pr_u[(F_h - P h)(u,·) = 0] = bias(F_h - P h)` by averaging over `w ∈ W` (orthogonality of `e_p`
for the linear functional `(F_h - P h)(u,·)`).
Proved as `Fix.fix_h0_proof` in `AffineStepFix.lean`. -/


/-! ### Bookkeeping for the assembly -/

section Helpers

/-- A `(d+1)`-linear form from a table multilinear in the first `d` slots and linear in the last. -/
theorem isFormOn_snoc {p : ℕ} [Fact p.Prime] {d : ℕ} (V : Fin (d + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    (N : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc)
      (V (Fin.last d) →ₗ[ZMod p] ZMod p)) :
    RestrictedAPInverse.IsFormOn p Finset.univ
      (fun x : (∀ i, V i) => N (Fin.init x) (x (Fin.last d))) := by
  refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ _)
    rw [this]
  · induction i using Fin.lastCases with
    | last => simp [Fin.init_update_last, map_add]
    | cast k =>
      have hne : (Fin.last d) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
      simp only [Fin.init_update_castSucc, Function.update_of_ne hne]
      rw [N.map_update_add (Fin.init x) k a b, LinearMap.add_apply]


theorem isFormOn_sub {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    {α β : (∀ i, G i) → ZMod p} (hα : RestrictedAPInverse.IsFormOn p Finset.univ α)
    (hβ : RestrictedAPInverse.IsFormOn p Finset.univ β) :
    RestrictedAPInverse.IsFormOn p Finset.univ (fun x => α x - β x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · show α x - β x = α y - β y
    rw [hα.1 x y h, hβ.1 x y h]
  show α _ - β _ = (α _ - β _) + (α _ - β _)
  rw [hα.2 i hi x a b, hβ.2 i hi x a b]
  ring

theorem defectDensity_eq (p : ℕ) {G : Type} [AddCommGroup G] [Fintype G] {j : ℕ}
    {V : Fin j → Type} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)] (H : Finset G)
    (T : G → (∀ i, V i) → ZMod p) (r : ℕ) :
    defectDensity p H T r =
      ((Finset.univ.filter fun q : G × G × G => q.1 ∈ H ∧ q.2.1 ∈ H ∧ q.2.2 ∈ H ∧
        q.1 + q.2.1 - q.2.2 ∈ H ∧ prank p (defectForm T q.1 q.2.1 q.2.2) ≤ r).card : ℝ) /
        (Fintype.card G : ℝ) ^ 3 := by
  unfold defectDensity
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_div]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [div_div, div_div]
  congr 1
  ring

theorem bias_re_le_one {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (α : (∀ i, G i) → ZMod p) : (RestrictedAPInverse.bias p α).re ≤ 1 := by
  refine (Complex.re_le_norm _).trans ?_
  unfold RestrictedAPInverse.bias
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  have h1 : ∀ x, ‖RestrictedAPInverse.ep p (α x)‖ = 1 := fun x => RestrictedAP.norm_ep p (α x)
  simp [h1]

end Helpers

end RestrictedKAP.PIT.AffineSteps
