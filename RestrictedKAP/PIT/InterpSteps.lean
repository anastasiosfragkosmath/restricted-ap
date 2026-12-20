module

public import RestrictedKAP.PIT.InterpDefs
public import RestrictedKAP.PIT.InterpEasyA
public import RestrictedKAP.PIT.InterpEasyB
public import RestrictedKAP.PIT.InterpCapture

/-!
# Proposition 5.1 reduced to step lemmas ([PIT26, §5], `docs/pit26.txt` lines 1060-1200)

The proof of `simultaneous_interpolation` builds a random *square-free jet chart*.

**Objects.**  `V = ∏ᵢ Vᵢ`.  An *anchor* `a ∈ V` and, for every `J ⊆ [d]`, a *public list*
`lam J : Fin M → V` of `M` vectors.  The jet is `y = a + ∑_{J ≠ ∅} t_J v_J` (`t_j² = 0`), where
`v_J(x_J) = [|J| = 1]·ι x_j + ∑_s c_{J,s}(x_J) · lam J s` with `c_{J,s}` a form on `J`
(`jetVec`).  The chart is `ψ(⊗ xᵢ) = [t_{[d]}] ⊗ᵢ y⁽ⁱ⁾ = ∑_{allocations β} ⊗ᵢ (v_{βᵢ})⁽ⁱ⁾`
(`chartImg`), where an allocation `β : [d] → Finset [d]` partitions `[d]` into the blocks `βᵢ`
(`Alloc`).  An equation `E` of support `I` is killed iff all jet coefficients `[t_J]E(y)` vanish,
`[t_J]E(y) = ∑_{β ∈ Alloc I J} E((v_{βᵢ})ᵢ)` (`JetEq`).

**Steps** (each proved in `InterpEasyA`, `InterpEasyB`, `InterpCapture`; here only re-exported).

* `anchors_density`  (L1060-1066, "common zeros have density `≥ p^{-r}`").
* `jet_existence`    (L1066-1131: construction of `S₀ ⊆ … ⊆ S_{d-1}`, retained anchors, jets with
  corrections in spans of lists spanning the images of the differentials).
* `span_prob`        (L1132-1137: `M ≥ b+3` random vectors span the image of the differential).
* `chart_of_jet`     (L1138-1140: `ψ` is a well defined linear map, multilinear in the `xᵢ`).
* `kills_of_jet`     (L1141-1143: the partial contraction is `[t_{[d]}]E(y) ⊗ …= 0`).
* `distortion_step`  (L1144-1146: expansion of the corrections costs `M` partition products).
* `domination_step`  (L1147-1166: the reference sampler).
-/

@[expose] public noncomputable section

open scoped BigOperators TensorProduct ENNReal

namespace RestrictedKAP.PIT.InterpSteps

open RestrictedKAP.PIT RestrictedAPInverse

section Steps

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

/-- **Step 1 (L1060-1066): density of the initial anchors.**  The common zeros of `n` forms on
nonempty supports have density at least `p^{-n}` in `V = ∏ Vᵢ`.  Proof: induct on the equations;
for the new equation pick `i` in its support; every fibre over `x_{-i}` of the previous zero set is
a subspace of `Vᵢ` (each earlier equation is linear in `xᵢ` or does not involve it), and
intersecting with the kernel of the new linear functional of `xᵢ` keeps at least a `1/p`
proportion; all fibres contain `0`, so are nonempty. -/
theorem anchors_density [∀ i, Fintype (V i)] (L : FormList p V) :
    ((p : ℝ) ^ L.m)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) := by
  apply EasyA.anchors_density_proof

/-- **Step 2 (L1066-1131): jets through retained anchors (analytic core).**  Assume `R_q`,
`2 ≤ q ≤ l ≤ d < p`.  There is `CA = CA(p,d)` such that for every list `L` of at most `r` forms
on supports of size `≤ l` whose zero set has density `≥ p^{-r}`, there are a set `A` of anchors
inside the zero set of density `≥ p^{-CA(1+r)}` and subspaces `K a J ⊆ V` (the kernel of the
differential at `a` of the space `S_{d-|J|}`) of codimension `≤ CA(1+r)` such that:
for every anchor `a ∈ A` and every family of lists `lam J` with `span (lam J) + K a J = V`
(`J ≠ ∅`), there are correction coefficients `c J s`, forms on `J` (multilinear in the raw
variables `x_J`), for which the jet `a + ∑ t_J v_J` kills `L` at every order.

Content: the `S_i` construction (L1066-1121: `R_q` applied to the conditional law of
`K_q(a)`, Chen-Ye for the partition rank of top polars, Cauchy-Schwarz `μ_Q^{2^{q-1}} ≤ b(T_Q)`,
division by `q!`, retaining the values `d_j` at cost `p^{#D}`), the elementary identity
`Q(y)-Q(a) = ∑ (D_j(y)-d_j)(M_{Qj}(y)-M_{Qj}(a)) + A_Q(y)-A_Q(a)`, and the inductive solution of
the jet equations (L1121-1131): at order `k` the discrepancy vanishes on the kernel of the
differential of `S_{d-k}`, so the equation `dQ_a(v_J) = -disc_J(Q)` is solvable, with solution
set a coset of `K a J`, which meets `span (lam J)`; a linear section makes `v_J` multilinear in
`x_J`.  For `|J| = 1` the solution set is `K a J` itself and one projects the raw `x_j`.
This is the only analytic step; it uses `R_q`, Theorem 1.3/Chen-Ye (black boxes).  It is large
(it needs a formalization of polynomial spaces and square-free jets) and should be split further
when proved. -/
theorem jet_existence (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d l : ℕ) (hl : 2 ≤ l) (hld : l ≤ d)
    (hdp : d < p) (hR : ∀ q, 2 ≤ q → q ≤ l → RAssertion p q) :
    ∃ CA : ℕ, ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (L : FormList p V) (r : ℕ), L.m ≤ r → (∀ k, (L.supp k).card ≤ l) →
      ((p : ℝ) ^ r)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) →
      ∃ (A : Finset (∀ i, V i))
        (K : (∀ i, V i) → Finset (Fin d) → Submodule (ZMod p) (∀ i, V i)),
        ((p : ℝ) ^ (CA * (1 + r)))⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ (A.card : ℝ) ∧
        (∀ a ∈ A, ∀ J, Module.finrank (ZMod p) ((∀ i, V i) ⧸ K a J) ≤ CA * (1 + r)) ∧
        ∀ a ∈ A, ∀ (M : ℕ) (lam : Finset (Fin d) → Fin M → ∀ i, V i),
          (∀ J : Finset (Fin d), J.Nonempty →
            Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K a J = ⊤) →
          ∃ c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p,
            (∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) ∧ JetEq L a lam c := by
  apply Capture.jet_existence_proof <;> assumption

/-- **Step 3 (L1132-1137): random public lists span.**  If `K J ⊆ W` has codimension `≤ b` and
`M ≥ b + d + 3`, then at least half of all families of lists `lam : Finset [d] → Fin M → W`
satisfy `span (lam J) + K J = W` for all nonempty `J`.  Proof: for a fixed `J` the list fails iff
all `M` vectors are annihilated by some nonzero functional on `W/K J`; there are `< p^b` such
functionals, each annihilating a uniform list with probability `p^{-M}`; the union bound over
the `< 2^d` sets `J` gives failure probability `≤ 2^d p^{b-M} ≤ p^{-3} < 1/2`. -/
theorem span_prob (d b M : ℕ) (hM : b + d + 3 ≤ M) {W : Type} [AddCommGroup W]
    [Module (ZMod p) W] [Fintype W] (K : Finset (Fin d) → Submodule (ZMod p) W)
    (hK : ∀ J, Module.finrank (ZMod p) (W ⧸ K J) ≤ b) :
    (Fintype.card (Finset (Fin d) → Fin M → W) : ℝ) ≤
      2 * ((Finset.univ.filter fun lam : Finset (Fin d) → Fin M → W =>
        ∀ J : Finset (Fin d), J.Nonempty →
          Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K J = ⊤).card : ℝ) := by
  classical
  apply EasyA.span_prob_proof <;> assumption

/-- **Step 4 (L1138-1140): the chart is a linear map.**  If each `c J s` is a form on `J`,
then `x ↦ ∑_β ⊗ᵢ (v_{βᵢ})⁽ⁱ⁾` is multilinear in `(xᵢ)` (the blocks `βᵢ` are disjoint with union
`[d]`, so each `xⱼ` enters exactly one tensor factor, linearly), hence induces a linear
`ψ : U → U` with `ψ (⊗ x) = chartImg …`. -/
theorem chart_of_jet {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
    (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) :
    ∃ ψ : TensorU p V →ₗ[ZMod p] TensorU p V, ∀ x : ∀ i, V i,
      ψ (PiTensorProduct.tprod (ZMod p) x) = chartImg a lam (fun J s => c J s x) x := by
  apply EasyA.chart_of_jet_proof; assumption

/-- **Step 5 (L1141-1143): the chart kills the equations.**  For `E = L.form k` on `I`, a
rank-one test functional `M x = E(x_I) ∏_{i∉I} ℓᵢ(xᵢ)` gives
`M(ψ ⊗x) = ∑_{J'} (∑_{β ∈ Alloc I J'} E(…)) (∑_{β' ∈ Alloc Iᶜ J'ᶜ} ∏ ℓᵢ(…)) = 0`, by the
bijection `Alloc [d] [d] ≃ ⨆_{J'} Alloc I J' × Alloc Iᶜ J'ᶜ` and `JetEq`; extend from pure
tensors by linearity (`PiTensorProduct.induction_on`). -/
theorem kills_of_jet {M : ℕ} (L : FormList p V) (a : ∀ i, V i)
    (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p) (hjet : JetEq L a lam c)
    (ψ : TensorU p V →ₗ[ZMod p] TensorU p V)
    (hψ : ∀ x : ∀ i, V i,
      ψ (PiTensorProduct.tprod (ZMod p) x) = chartImg a lam (fun J s => c J s x) x) :
    KillsEquations L ψ := by
  apply EasyA.kills_of_jet_proof <;> assumption

/-- **Step 6 (L1143-1146): distortion.**  Every allocation `β` other than the identity one
contains a correction factor (an empty block forces another block of size `≥ 2`; a permutation
`≠ id` has `x_j` placed in a component `i ≠ j`, whose `i`-th coordinate vanishes), and the
identity allocation `⊗ᵢ(xᵢ + corrᵢ) - ⊗ xᵢ` telescopes into `≤ d` terms with a correction.  Expanding
one correction `∑_{s<M} c_{J,s}(x_J) · lam J s` gives `M` partition products
`β_s(x_{Jᶜ}, w) γ_s(x_J)` with `γ_s = c_{J,s}` on `J ≠ ∅` and `β_s` carrying the rest of the
term (`T` evaluated at the remaining factors, additive in `w`; the other blocks are disjoint from
`J`).  Total at most `2^{d²}·d·M` products. -/
theorem distortion_step {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
    (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s))
    (ψ : TensorU p V →ₗ[ZMod p] TensorU p V)
    (hψ : ∀ x : ∀ i, V i,
      ψ (PiTensorProduct.tprod (ZMod p) x) = chartImg a lam (fun J s => c J s x) x)
    (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (T : MultilinearMap (RingHom.id (ZMod p)) V (W →ₗ[ZMod p] ZMod p)) :
    ∃ r' : ℕ, r' ≤ 2 ^ (d * d) * d * M ∧
      ExtraPartitionRankLE p (fun x w => T x w - composeChart T ψ x w) r' := by
  apply EasyB.distortion_step_proof <;> assumption

/-- **Step 7 (L1147-1166): joint domination by the reference sampler.**  Let `Ω = V × lists`.
Let `Good ⊆ Ω` have density `≥ p^{-B'}` and let `ψ ω` be linear maps which, for `ω ∈ Good`,
act on pure tensors as `chartImg` with arbitrary correction coefficients `c ω J s x`.  Then the
law of the images of `m` raw queries drawn from `ρ`, with `ω` uniform on `Good`, is dominated by
`p^{B' + M m 2^d} σ`, where `σ` (independent of `Good, ψ, c`) draws the raw tuple from `ρ`,
`ω ∈ Ω` uniformly, and for each query and each `J` an independent uniform coefficient vector
`u_{t,J} ∈ 𝔽_p^M`, and outputs `(chartImg ω.1 ω.2 u_t x_t)_t`.  Indeed `1/|Good| ≤ p^{B'}/|Ω|`
and for `ω ∈ Good` the actual coefficient vectors `c ω J · (x_t)` are hit with probability
`p^{-M m 2^d}` (at most `m 2^d` independent positions, `p^{-M}` each, also for coinciding
queries). -/
theorem domination_step [∀ i, Fintype (V i)] (M m : ℕ)
    (ρ : PMF (Fin m → ∀ i, V i)) :
    ∃ σ : PMF (Fin m → TensorU p V), ∀ (B' : ℕ)
      (Good : Finset ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)))
      (hne : Good.Nonempty),
      ((p : ℝ) ^ B')⁻¹ * (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ)
        ≤ (Good.card : ℝ) →
      ∀ (ψ : ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) →
          (TensorU p V →ₗ[ZMod p] TensorU p V))
        (c : ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) →
          Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p),
      (∀ ω ∈ Good, ∀ x : ∀ i, V i,
        ψ ω (PiTensorProduct.tprod (ZMod p) x) = chartImg ω.1 ω.2 (fun J s => c ω J s x) x) →
      ∀ y : Fin m → TensorU p V,
        (ρ.bind fun x => (unifOn Good hne).bind fun ω =>
            PMF.pure fun t => ψ ω (PiTensorProduct.tprod (ZMod p) (x t))) y ≤
          (p : ℝ≥0∞) ^ (B' + M * m * 2 ^ d) * σ y := by
  apply EasyB.domination_step_proof

end Steps

/-! ## Assembly -/

section Assembly

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

/-- **Proposition 5.1 from the step lemmas.** -/
theorem simultaneous_interpolation_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d l : ℕ)
    (hl : 2 ≤ l) (hld : l ≤ d) (hdp : d < p)
    (hR : ∀ q, 2 ≤ q → q ≤ l → RAssertion p q) :
    ∃ (Cd Cpd : ℕ) (Cm : ℕ → ℕ),
      ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
        [∀ i, Fintype (V i)] (ε : Type) (eqs : ε → FormList p V) (r : ℕ),
        (∀ e, (eqs e).m ≤ r ∧ ∀ k, ((eqs e).supp k).card ≤ l) →
        ∃ ψd : ε → PMF (TensorU p V →ₗ[ZMod p] TensorU p V),
          (∀ e, ∀ ψ ∈ (ψd e).support, KillsEquations (eqs e) ψ ∧ PureSumBound Cd ψ) ∧
          (∀ e, ∀ ψ ∈ (ψd e).support,
            ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Finite W]
              (T : MultilinearMap (RingHom.id (ZMod p)) V (W →ₗ[ZMod p] ZMod p)),
              ∃ r' : ℕ, (r' : ℝ) ≤ Cpd * r ∧
                ExtraPartitionRankLE p (fun x w => T x w - composeChart T ψ x w) r') ∧
          (∀ (m : ℕ) (ρ : PMF (Fin m → ∀ i, V i)),
            ∃ σ : PMF (Fin m → TensorU p V), ∀ (e : ε) (y : Fin m → TensorU p V),
              (ρ.bind fun x => (ψd e).bind fun ψ => PMF.pure fun s => ψ (PiTensorProduct.tprod (ZMod p) (x s))) y ≤
                (p : ℝ≥0∞) ^ (Cm m * (1 + r)) * σ y) := by
  classical
  obtain ⟨CA, hCA⟩ := jet_existence p hp d l hl hld hdp hR
  refine ⟨2 ^ (d * d), 2 * 2 ^ (d * d) * d * (CA + d + 3),
    fun m => (CA + 1) + (CA + d + 3) * m * 2 ^ d, ?_⟩
  intro V _ _ _ ε eqs r hE
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hr : r = 0
  · -- the identity chart
    subst hr
    refine ⟨fun _ => PMF.pure LinearMap.id, ?_, ?_, ?_⟩
    · intro e ψ hψ
      have hψ' : ψ = LinearMap.id := by simpa using hψ
      subst hψ'
      have hm : (eqs e).m = 0 := by have := (hE e).1; omega
      refine ⟨?_, ?_⟩
      · intro k; exact absurd k.2 (by omega)
      · intro x
        exact ⟨1, Nat.one_le_two_pow, fun _ => x, by simp⟩
    · intro e ψ hψ W _ _ _ T
      have hψ' : ψ = LinearMap.id := by simpa using hψ
      subst hψ'
      refine ⟨0, by simp, ?_⟩
      refine ⟨0, le_rfl, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, ?_, ?_⟩
      · intro s; exact s.elim0
      · intro x w
        simp [composeChart]
    · intro m ρ
      refine ⟨ρ.bind fun x => PMF.pure fun s => PiTensorProduct.tprod (ZMod p) (x s), fun e y => ?_⟩
      have : (ρ.bind fun x => (PMF.pure (LinearMap.id : TensorU p V →ₗ[ZMod p] TensorU p V)).bind
          fun ψ => PMF.pure fun s => ψ (PiTensorProduct.tprod (ZMod p) (x s))) =
          ρ.bind fun x => PMF.pure fun s => PiTensorProduct.tprod (ZMod p) (x s) := by
        simp only [PMF.pure_bind]
        rfl
      rw [this]
      exact le_mul_of_one_le_left zero_le (one_le_pow₀ hp1)
  · -- the jet chart
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    set b := CA * (1 + r) with hb
    set M := b + d + 3 with hM
    have hex : ∀ e, ∃ (A : Finset (∀ i, V i))
        (K : (∀ i, V i) → Finset (Fin d) → Submodule (ZMod p) (∀ i, V i)),
        ((p : ℝ) ^ b)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ (A.card : ℝ) ∧
        (∀ a ∈ A, ∀ J, Module.finrank (ZMod p) ((∀ i, V i) ⧸ K a J) ≤ b) ∧
        ∀ a ∈ A, ∀ (M : ℕ) (lam : Finset (Fin d) → Fin M → ∀ i, V i),
          (∀ J : Finset (Fin d), J.Nonempty →
            Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K a J = ⊤) →
          ∃ c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p,
            (∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) ∧
              JetEq (eqs e) a lam c := by
      intro e
      refine hCA V (eqs e) r (hE e).1 (hE e).2 ?_
      refine le_trans ?_ (anchors_density (eqs e))
      have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((p : ℝ) ^ r)⁻¹ ≤ ((p : ℝ) ^ (eqs e).m)⁻¹ :=
        inv_anti₀ (pow_pos hpos _) (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (hE e).1)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    choose A K hAd hAc hAj using hex
    let Ω := (∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)
    let Good : ε → Finset Ω := fun e => Finset.univ.filter fun ω =>
      ω.1 ∈ A e ∧ ∀ J : Finset (Fin d), J.Nonempty →
        Submodule.span (ZMod p) (Set.range (ω.2 J)) ⊔ K e ω.1 J = ⊤
    have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    -- density of the good set
    have hdens : ∀ e, ((p : ℝ) ^ (b + 1))⁻¹ * (Fintype.card Ω : ℝ) ≤ ((Good e).card : ℝ) := by
      intro e
      have hlam : ∀ a ∈ A e, (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ) ≤
          2 * ((Finset.univ.filter fun lam : Finset (Fin d) → Fin M → ∀ i, V i =>
            ∀ J : Finset (Fin d), J.Nonempty →
              Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K e a J = ⊤).card : ℝ) :=
        fun a ha => span_prob d b M le_rfl (K e a) (hAc e a ha)
      have hcard : ((Good e).card : ℝ) = ∑ a ∈ A e,
          ((Finset.univ.filter fun lam : Finset (Fin d) → Fin M → ∀ i, V i =>
            ∀ J : Finset (Fin d), J.Nonempty →
              Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K e a J = ⊤).card : ℝ) := by
        have hN : (Good e).card = ∑ a ∈ A e,
            (Finset.univ.filter fun lam : Finset (Fin d) → Fin M → ∀ i, V i =>
              ∀ J : Finset (Fin d), J.Nonempty →
                Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K e a J = ⊤).card := by
          simp only [Good, Finset.card_filter]
          rw [Fintype.sum_prod_type]
          have : ∀ a : (∀ i, V i), (∑ lam : Finset (Fin d) → Fin M → ∀ i, V i,
              if (a ∈ A e ∧ ∀ J : Finset (Fin d), J.Nonempty →
                Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K e a J = ⊤) then 1 else 0) =
              if a ∈ A e then (∑ lam : Finset (Fin d) → Fin M → ∀ i, V i,
              if (∀ J : Finset (Fin d), J.Nonempty →
                Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K e a J = ⊤) then 1 else 0) else 0 := by
            intro a
            by_cases ha : a ∈ A e <;> simp [ha]
          simp only [this]
          rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast hN
      have h2 : ((A e).card : ℝ) * (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ) ≤
          2 * ((Good e).card : ℝ) := by
        rw [hcard, Finset.mul_sum]
        have := Finset.sum_le_sum (s := A e) hlam
        rwa [Finset.sum_const, nsmul_eq_mul] at this
      have hΩ : (Fintype.card Ω : ℝ) =
          (Fintype.card (∀ i, V i) : ℝ) * (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ) := by
        simp [Ω, Fintype.card_prod]
      rw [hΩ]
      have hX : (0 : ℝ) ≤ (Fintype.card (∀ i, V i) : ℝ) *
          (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ) := by positivity
      have hinv : ((p : ℝ) ^ (b + 1))⁻¹ ≤ ((p : ℝ) ^ b)⁻¹ * 2⁻¹ := by
        rw [pow_succ, mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hp2R) (by positivity)
      have hA := hAd e
      have hL : (0 : ℝ) ≤ (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ) := by positivity
      calc ((p : ℝ) ^ (b + 1))⁻¹ * ((Fintype.card (∀ i, V i) : ℝ) *
            (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ))
          ≤ (((p : ℝ) ^ b)⁻¹ * 2⁻¹) * ((Fintype.card (∀ i, V i) : ℝ) *
            (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv hX
        _ = (1 / 2) * (((p : ℝ) ^ b)⁻¹ * (Fintype.card (∀ i, V i) : ℝ)) *
            (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ) := by ring
        _ ≤ (1 / 2) * ((A e).card : ℝ) *
            (Fintype.card (Finset (Fin d) → Fin M → ∀ i, V i) : ℝ) := by
            gcongr
        _ ≤ ((Good e).card : ℝ) := by linarith
    have hne : ∀ e, (Good e).Nonempty := by
      intro e
      rw [← Finset.card_pos]
      have h0 : (0 : ℝ) < ((p : ℝ) ^ (b + 1))⁻¹ * (Fintype.card Ω : ℝ) := by
        have : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨(0, fun _ _ => 0)⟩
        positivity
      exact_mod_cast lt_of_lt_of_le h0 (hdens e)
    have hchoice : ∀ e (ω : Ω), ∃ (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
        (ψ : TensorU p V →ₗ[ZMod p] TensorU p V),
        (∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) ∧
        (∀ x : ∀ i, V i, ψ (PiTensorProduct.tprod (ZMod p) x) =
          chartImg ω.1 ω.2 (fun J s => c J s x) x) ∧
        (ω ∈ Good e → JetEq (eqs e) ω.1 ω.2 c) := by
      intro e ω
      by_cases hω : ω ∈ Good e
      · have hω' := (Finset.mem_filter.mp hω).2
        obtain ⟨c, hc, hj⟩ := hAj e ω.1 hω'.1 M ω.2 hω'.2
        obtain ⟨ψ, hψ⟩ := chart_of_jet ω.1 ω.2 c hc
        exact ⟨c, ψ, hc, hψ, fun _ => hj⟩
      · obtain ⟨ψ, hψ⟩ := chart_of_jet ω.1 ω.2 (fun _ _ _ => (0 : ZMod p))
          (fun _ _ _ => isFormOn_zero _)
        exact ⟨fun _ _ _ => 0, ψ, fun _ _ _ => isFormOn_zero _, hψ, fun h => absurd h hω⟩
    choose c ψ hc hψ hjet using hchoice
    refine ⟨fun e => (unifOn (Good e) (hne e)).bind fun ω => PMF.pure (ψ e ω), ?_, ?_, ?_⟩
    · intro e ψ' hψ'
      rw [PMF.mem_support_bind_iff] at hψ'
      obtain ⟨ω, hω, hω'⟩ := hψ'
      rw [PMF.mem_support_pure_iff] at hω'
      subst hω'
      have hωG := (mem_support_unifOn _ _ _).mp hω
      exact ⟨kills_of_jet (eqs e) ω.1 ω.2 (c e ω) (hjet e ω hωG) (ψ e ω) (hψ e ω),
        pureSum_of_chart ω.1 ω.2 (c e ω) (ψ e ω) (hψ e ω)⟩
    · intro e ψ' hψ' W _ _ _ T
      rw [PMF.mem_support_bind_iff] at hψ'
      obtain ⟨ω, hω, hω'⟩ := hψ'
      rw [PMF.mem_support_pure_iff] at hω'
      subst hω'
      obtain ⟨r', hr', hrk⟩ := distortion_step ω.1 ω.2 (c e ω) (hc e ω) (ψ e ω) (hψ e ω) W T
      refine ⟨r', ?_, hrk⟩
      have hMle : M ≤ (CA + d + 3) * (2 * r) := by
        simp only [hM, hb]; nlinarith
      have : r' ≤ 2 * 2 ^ (d * d) * d * (CA + d + 3) * r := by
        calc r' ≤ 2 ^ (d * d) * d * M := hr'
          _ ≤ 2 ^ (d * d) * d * ((CA + d + 3) * (2 * r)) := Nat.mul_le_mul_left _ hMle
          _ = 2 * 2 ^ (d * d) * d * (CA + d + 3) * r := by ring
      exact_mod_cast this
    · intro m ρ
      obtain ⟨σ, hσ⟩ := domination_step (p := p) (V := V) M m ρ
      refine ⟨σ, fun e y => ?_⟩
      have key := hσ (b + 1) (Good e) (hne e) (hdens e) (ψ e) (c e) (fun ω _ x => hψ e ω x) y
      have hbind : (ρ.bind fun x => ((unifOn (Good e) (hne e)).bind fun ω => PMF.pure (ψ e ω)).bind
          fun ψ' => PMF.pure fun s => ψ' (PiTensorProduct.tprod (ZMod p) (x s))) =
          (ρ.bind fun x => (unifOn (Good e) (hne e)).bind fun ω =>
            PMF.pure fun t => ψ e ω (PiTensorProduct.tprod (ZMod p) (x t))) := by
        congr 1
        funext x
        rw [PMF.bind_bind]
        congr 1
        funext ω
        rw [PMF.pure_bind]
      rw [hbind]
      refine key.trans (mul_le_mul_left (pow_le_pow_right₀ hp1 ?_) _)
      simp only [hM, hb]
      have h1 : CA * (1 + r) + 1 ≤ (CA + 1) * (1 + r) := by nlinarith
      have h2 : (CA * (1 + r) + d + 3) * m * 2 ^ d ≤ (CA + d + 3) * m * 2 ^ d * (1 + r) := by
        have : CA * (1 + r) + d + 3 ≤ (CA + d + 3) * (1 + r) := by nlinarith
        calc (CA * (1 + r) + d + 3) * m * 2 ^ d ≤ ((CA + d + 3) * (1 + r)) * m * 2 ^ d := by gcongr
          _ = _ := by ring
      calc CA * (1 + r) + 1 + (CA * (1 + r) + d + 3) * m * 2 ^ d
          ≤ (CA + 1) * (1 + r) + (CA + d + 3) * m * 2 ^ d * (1 + r) := Nat.add_le_add h1 h2
        _ = ((CA + 1) + (CA + d + 3) * m * 2 ^ d) * (1 + r) := by ring


end Assembly

end RestrictedKAP.PIT.InterpSteps

namespace RestrictedKAP.PIT

open scoped BigOperators TensorProduct ENNReal
open RestrictedAP RestrictedAPInverse

/-- **[PIT26, Proposition 5.1] (Simultaneous interpolation).**  Assume `R_q` for `2 ≤ q ≤ l`
(`2 ≤ l ≤ d < p`).  There are constants `Cd`, `Cpd` and `Cm m` (depending only on `p, d`, and `m`)
such that for all finite `𝔽_p`-spaces `V₁, …, V_d`, every index set `ε`, every family of
equation lists `eqs e` (each of at most `r` forms on nonempty supports `I ⊆ [d]` with
`|I| ≤ l`; supports `= [d]` allowed when `l = d`), there is a family `ψd e` of distributions of
linear maps `U → U` (`U = ⨂ Vᵢ`) such that for every `e` and every `ψ` in the support of `ψd e`:

1. `ψ` kills every equation (`KillsEquations`) and sends pure tensors to sums of at most `Cd`
   pure tensors (`PureSumBound`);
2. for every finite extra space `W` and every `T`, `pr(T - T ∘ (ψ, 1_W)) ≤ Cpd * r`
   (`ExtraPartitionRankLE`);

and, moreover,

3. for every `m` and every joint law `ρ` of `m` pure inputs (independent of `e` and of the chart
   randomness) there is a probability law `σ` on `U^m`, not depending on `e`, with
   `Pr[(ψ x₁, …, ψ x_m) = y | e] ≤ p^{Cm m (1 + r)} σ(y)` for all `e` and `y`.
   (`law` below is the conditional law of the tuple of images given `e`.) -/
theorem simultaneous_interpolation (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d l : ℕ)
    (hl : 2 ≤ l) (hld : l ≤ d) (hdp : d < p)
    (hR : ∀ q, 2 ≤ q → q ≤ l → RAssertion p q) :
    ∃ (Cd Cpd : ℕ) (Cm : ℕ → ℕ),
      ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
        [∀ i, Fintype (V i)] (ε : Type) (eqs : ε → FormList p V) (r : ℕ),
        (∀ e, (eqs e).m ≤ r ∧ ∀ k, ((eqs e).supp k).card ≤ l) →
        ∃ ψd : ε → PMF (TensorU p V →ₗ[ZMod p] TensorU p V),
          (∀ e, ∀ ψ ∈ (ψd e).support, KillsEquations (eqs e) ψ ∧ PureSumBound Cd ψ) ∧
          (∀ e, ∀ ψ ∈ (ψd e).support,
            ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Finite W]
              (T : MultilinearMap (RingHom.id (ZMod p)) V (W →ₗ[ZMod p] ZMod p)),
              ∃ r' : ℕ, (r' : ℝ) ≤ Cpd * r ∧
                ExtraPartitionRankLE p (fun x w => T x w - composeChart T ψ x w) r') ∧
          (∀ (m : ℕ) (ρ : PMF (Fin m → ∀ i, V i)),
            ∃ σ : PMF (Fin m → TensorU p V), ∀ (e : ε) (y : Fin m → TensorU p V),
              (ρ.bind fun x => (ψd e).bind fun ψ => PMF.pure fun s => ψ (PiTensorProduct.tprod (ZMod p) (x s))) y ≤
                (p : ℝ≥0∞) ^ (Cm m * (1 + r)) * σ y) :=
  InterpSteps.simultaneous_interpolation_proof p hp d l hl hld hdp hR

end RestrictedKAP.PIT
