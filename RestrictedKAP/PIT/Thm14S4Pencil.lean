module

public import RestrictedKAP.PIT.Thm14BDefs

/-!
# (S4), linear-algebra core: the pencil lemma

`rkOn G P' Q'` is the rank of the bilinear form `G` on `P' × Q'`.

**Pencil lemma** (`pencil_bound`).  Let `A`, `B` be bilinear forms over a finite field with `q`
elements such that `s A + B` has rank `≤ r` on `P' × Q'` for every scalar `s`.  Let `P_L ≤ P'`,
`Q_R ≤ Q'` be contained in the left and right kernels of `A` on `P' × Q'`.  Then

  `q (rk A + rk B|_{P_L × Q_R}) ≤ q r + rk A`,   i.e.   `rk B|_{P_L × Q_R} ≤ r - (1 - 1/q) rk A`.

This replaces the "generic rank / multiplicity of minors" argument of [PIT26, §4.1] (bounded-plane
argument); it uses only the `q` affine points `s A + B` of the pencil, not the point `A`.

Proof.  Let `ρ = rk A`, `k = rk B|_{P_L × Q_R}`; choose `e_i ∈ P'`, `f_j ∈ Q'` with
`A(e_i, f_j) = δ_ij` (`i, j < ρ`) and `x_i ∈ P_L`, `y_j ∈ Q_R` with `B(x_i, y_j) = δ_ij`
(`exists_delta`).  Replace `e_i` by `e_i - ∑_l B(e_i, y_l) x_l` and `f_j` by
`f_j - ∑_l B(x_l, f_j) y_l`: then still `A(e_i, f_j) = δ_ij`, and `B(e_i, y_j) = B(x_i, f_j) = 0`.
In the families `(e, x)`, `(f, y)` the Gram matrix of `s A + B` is `diag(s + Z, 1_k)` with
`Z_ij = B(e_i, f_j)`; its rank is `≤ r` (`gram_le`), so `dim ker (Z + s) ≥ ρ + k - r`.  The
eigenspaces of `Z` for the `q` eigenvalues `-s` are independent, so `q (ρ + k - r) ≤ ρ`.  ∎
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S4
open Module

section Rank

variable {F : Type} [Field F] {P Q : Type} [AddCommGroup P] [Module F P] [FiniteDimensional F P]
  [AddCommGroup Q] [Module F Q] [FiniteDimensional F Q]

/-- The rank of the bilinear form `G` on `P' × Q'`. -/
def rkOn (G : P →ₗ[F] Q →ₗ[F] F) (P' : Submodule F P) (Q' : Submodule F Q) : ℕ :=
  finrank F (LinearMap.range (G.domRestrict₁₂ P' Q'))

theorem finrank_range_comp3_le {U V W X : Type} [AddCommGroup U] [Module F U] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W] [AddCommGroup X]
    [Module F X] (f : V →ₗ[F] W) (a : U →ₗ[F] V) (b : W →ₗ[F] X) :
    finrank F (LinearMap.range (b ∘ₗ f ∘ₗ a)) ≤ finrank F (LinearMap.range f) := by
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range a f))

theorem rkOn_mono (G : P →ₗ[F] Q →ₗ[F] F) {P' P'' : Submodule F P} {Q' Q'' : Submodule F Q}
    (hP : P'' ≤ P') (hQ : Q'' ≤ Q') : rkOn G P'' Q'' ≤ rkOn G P' Q' := by
  have e : G.domRestrict₁₂ P'' Q'' = (Submodule.inclusion hQ).dualMap ∘ₗ
      G.domRestrict₁₂ P' Q' ∘ₗ Submodule.inclusion hP :=
    LinearMap.ext fun x => LinearMap.ext fun y => rfl
  unfold rkOn
  rw [e]
  exact finrank_range_comp3_le _ _ _

/-- A form vanishing on `P' × Q'` has rank `0` there. -/
theorem rkOn_eq_zero {G : P →ₗ[F] Q →ₗ[F] F} {P' : Submodule F P} {Q' : Submodule F Q}
    (h : ∀ x ∈ P', ∀ y ∈ Q', G x y = 0) : rkOn G P' Q' = 0 := by
  have e : G.domRestrict₁₂ P' Q' = 0 :=
    LinearMap.ext fun x => LinearMap.ext fun y => h x x.2 y y.2
  unfold rkOn
  rw [e, LinearMap.range_zero, finrank_bot]

/-- Two forms that agree on `P' × Q'` have the same rank there. -/
theorem rkOn_congr {G G' : P →ₗ[F] Q →ₗ[F] F} {P' : Submodule F P} {Q' : Submodule F Q}
    (h : ∀ x ∈ P', ∀ y ∈ Q', G x y = G' x y) : rkOn G P' Q' = rkOn G' P' Q' := by
  have e : G.domRestrict₁₂ P' Q' = G'.domRestrict₁₂ P' Q' :=
    LinearMap.ext fun x => LinearMap.ext fun y => h x x.2 y y.2
  unfold rkOn
  rw [e]

/-- The Gram map of `G` with respect to a linear family in `P'` and a family in `Q'` has rank at
most the rank of `G` on `P' × Q'`. -/
theorem gram_le (G : P →ₗ[F] Q →ₗ[F] F) (P' : Submodule F P) (Q' : Submodule F Q) {U : Type}
    [AddCommGroup U] [Module F U] {κ : Type} [Fintype κ] (X : U →ₗ[F] P) (hX : ∀ u, X u ∈ P')
    (y : κ → Q) (hy : ∀ j, y j ∈ Q') :
    finrank F (LinearMap.range
      (LinearMap.pi (fun j => (G.flip (y j)) ∘ₗ X) : U →ₗ[F] (κ → F))) ≤ rkOn G P' Q' := by
  have e : (LinearMap.pi (fun j => (G.flip (y j)) ∘ₗ X) : U →ₗ[F] (κ → F)) =
      (LinearMap.pi fun j => LinearMap.applyₗ (⟨y j, hy j⟩ : Q')) ∘ₗ
        G.domRestrict₁₂ P' Q' ∘ₗ X.codRestrict P' hX :=
    LinearMap.ext fun u => funext fun j => rfl
  rw [e]
  exact finrank_range_comp3_le _ _ _

/-- **Normal form**: a form of rank `k` on `P' × Q'` has families `x_i ∈ P'`, `y_j ∈ Q'`
(`i, j < k`) with `G(x_i, y_j) = δ_ij`. -/
theorem exists_delta_aux (G : P →ₗ[F] Q →ₗ[F] F) (P' : Submodule F P) (Q' : Submodule F Q) :
    ∃ (x : Fin (finrank F (LinearMap.range (G.domRestrict₁₂ P' Q'))) → P)
      (y : Fin (finrank F (LinearMap.range (G.domRestrict₁₂ P' Q'))) → Q), (∀ i, x i ∈ P') ∧
      (∀ j, y j ∈ Q') ∧ ∀ i j, G (x i) (y j) = if i = j then 1 else 0 := by
  classical
  let g := G.domRestrict₁₂ P' Q'
  let b := Module.finBasis F (LinearMap.range g)
  have hb : ∀ i, ∃ x : P', g x = (b i : Q' →ₗ[F] F) := fun i => (b i).2
  choose xs hxs using hb
  let v : Fin (finrank F (LinearMap.range g)) → Module.Dual F Q' :=
    fun i => (b i : Q' →ₗ[F] F)
  have hli : LinearIndependent F v :=
    b.linearIndependent.map' (LinearMap.range g).subtype (Submodule.ker_subtype _)
  have hinj := hli.fintypeLinearCombination_injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination F v)
    (LinearMap.ker_eq_bot.2 hinj)
  let ys : Fin (finrank F (LinearMap.range g)) → Q' := fun j =>
    (Module.evalEquiv F Q').symm
      ((LinearMap.proj j : (Fin (finrank F (LinearMap.range g)) → F) →ₗ[F] F) ∘ₗ π)
  refine ⟨fun i => (xs i : P), fun j => (ys j : Q), fun i => (xs i).2, fun j => (ys j).2,
    fun i j => ?_⟩
  have h1 : G (xs i) (ys j) = v i (ys j) := by
    have := congrArg (fun φ : Q' →ₗ[F] F => φ (ys j)) (hxs i)
    exact this
  rw [h1]
  have h2 : v i (ys j) =
      ((LinearMap.proj j : (Fin (finrank F (LinearMap.range g)) → F) →ₗ[F] F) ∘ₗ π) (v i) :=
    Module.apply_evalEquiv_symm_apply F Q' _ _
  rw [h2]
  have h3 : π (v i) = Pi.single i (1 : F) := by
    have := congrArg (fun φ => φ (Pi.single i (1 : F))) hπ
    simpa [Fintype.linearCombination_apply_single] using this
  simp only [LinearMap.comp_apply, h3, LinearMap.proj_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem exists_delta (G : P →ₗ[F] Q →ₗ[F] F) (P' : Submodule F P) (Q' : Submodule F Q) :
    ∃ (x : Fin (rkOn G P' Q') → P) (y : Fin (rkOn G P' Q') → Q), (∀ i, x i ∈ P') ∧
      (∀ j, y j ∈ Q') ∧ ∀ i j, G (x i) (y j) = if i = j then 1 else 0 :=
  exists_delta_aux G P' Q'

/-- A form that is a sum of `s` products on `P' × Q'` has rank `≤ s` there. -/
theorem rkOn_le_of_decomp {G : P →ₗ[F] Q →ₗ[F] F} {P' : Submodule F P} {Q' : Submodule F Q}
    {s : ℕ} (α : Fin s → P →ₗ[F] F) (β : Fin s → Q →ₗ[F] F)
    (h : ∀ x ∈ P', ∀ y ∈ Q', G x y = ∑ i, α i x * β i y) : rkOn G P' Q' ≤ s := by
  let A : P' →ₗ[F] (Fin s → F) := LinearMap.pi fun i => (α i) ∘ₗ P'.subtype
  let B : (Fin s → F) →ₗ[F] (Q' →ₗ[F] F) :=
    Fintype.linearCombination F (fun i => (β i) ∘ₗ Q'.subtype)
  have e : G.domRestrict₁₂ P' Q' = B ∘ₗ A := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have := h x x.2 y y.2
    simp only [B, A, LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.pi_apply, Submodule.subtype_apply, smul_eq_mul]
    exact this
  unfold rkOn
  rw [e]
  have h1 := Submodule.finrank_mono (LinearMap.range_comp_le_range A B)
  have h2 := LinearMap.finrank_range_le B
  rw [Module.finrank_fin_fun] at h2
  exact h1.trans h2

theorem exists_decomp_aux (G : P →ₗ[F] Q →ₗ[F] F) (P' : Submodule F P) (Q' : Submodule F Q) :
    ∃ (α : Fin (finrank F (LinearMap.range (G.domRestrict₁₂ P' Q'))) → P →ₗ[F] F)
      (β : Fin (finrank F (LinearMap.range (G.domRestrict₁₂ P' Q'))) → Q →ₗ[F] F),
      ∀ x ∈ P', ∀ y ∈ Q', G x y = ∑ i, α i x * β i y := by
  classical
  let g := G.domRestrict₁₂ P' Q'
  let b := Module.finBasis F (LinearMap.range g)
  have hα : ∀ i, ∃ a : P →ₗ[F] F, a ∘ₗ P'.subtype = (b.coord i) ∘ₗ g.rangeRestrict :=
    fun i => LinearMap.exists_extend _
  have hβ : ∀ i, ∃ c : Q →ₗ[F] F, c ∘ₗ Q'.subtype = (b i : Q' →ₗ[F] F) :=
    fun i => LinearMap.exists_extend _
  choose α hα using hα
  choose β hβ using hβ
  refine ⟨α, β, fun x hx y hy => ?_⟩
  have h1 := b.sum_repr (g.rangeRestrict ⟨x, hx⟩)
  have h2 : g ⟨x, hx⟩ = ∑ i, b.repr (g.rangeRestrict ⟨x, hx⟩) i • (b i : Q' →ₗ[F] F) := by
    have := congrArg (Subtype.val) h1
    rw [Submodule.coe_sum] at this
    exact this.symm
  have h3 : G x y = g ⟨x, hx⟩ ⟨y, hy⟩ := rfl
  rw [h3, h2, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : α i x = b.repr (g.rangeRestrict ⟨x, hx⟩) i := by
    have := congrArg (fun φ : P' →ₗ[F] F => φ ⟨x, hx⟩) (hα i)
    exact this
  have e2 : β i y = (b i : Q' →ₗ[F] F) ⟨y, hy⟩ := by
    have := congrArg (fun φ : Q' →ₗ[F] F => φ ⟨y, hy⟩) (hβ i)
    exact this
  rw [e1, e2]
  rfl

/-- **Rank decomposition**: on `P' × Q'` the form `G` is a sum of `rkOn G P' Q'` products of
linear forms (defined on the whole spaces). -/
theorem exists_decomp (G : P →ₗ[F] Q →ₗ[F] F) (P' : Submodule F P) (Q' : Submodule F Q) :
    ∃ (α : Fin (rkOn G P' Q') → P →ₗ[F] F) (β : Fin (rkOn G P' Q') → Q →ₗ[F] F),
      ∀ x ∈ P', ∀ y ∈ Q', G x y = ∑ i, α i x * β i y :=
  exists_decomp_aux G P' Q'

/-- The dimensions of an independent family of subspaces add up to the dimension of the sum. -/
theorem sum_finrank_of_supIndep {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ι : Type} [DecidableEq ι] (f : ι → Submodule F V) (s : Finset ι) (h : s.SupIndep f) :
    ∑ i ∈ s, finrank F (f i) = finrank F (s.sup f : Submodule F V) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, ih (h.subset (Finset.subset_insert _ _))]
    have hd : Disjoint (f a) (s.sup f) :=
      h (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) ha
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (f a) (s.sup f)
    rw [disjoint_iff.1 hd, finrank_bot, add_zero] at h1
    exact h1.symm

/-- The dimensions of the eigenspaces of an endomorphism add up to at most the dimension. -/
theorem sum_eigenspace_le [Fintype F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ζ : Module.End F V) :
    ∑ μ : F, finrank F (ζ.eigenspace μ) ≤ finrank F V := by
  classical
  have h := (iSupIndep_iff_supIndep_univ).1 ζ.eigenspaces_iSupIndep
  rw [sum_finrank_of_supIndep _ _ h]
  exact Submodule.finrank_le _

/-- **The pencil lemma.**  See the file docstring. -/
theorem pencil_bound [Fintype F] (A B : P →ₗ[F] Q →ₗ[F] F) (P' PL : Submodule F P)
    (Q' QR : Submodule F Q) (r : ℕ) (h : ∀ s : F, rkOn (s • A + B) P' Q' ≤ r) (hPL : PL ≤ P')
    (hQR : QR ≤ Q') (hL : ∀ x ∈ PL, ∀ y ∈ Q', A x y = 0) (hR : ∀ x ∈ P', ∀ y ∈ QR, A x y = 0) :
    Fintype.card F * (rkOn A P' Q' + rkOn B PL QR) ≤ Fintype.card F * r + rkOn A P' Q' := by
  classical
  obtain ⟨e, f, he, hf, hef⟩ := exists_delta A P' Q'
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_delta B PL QR
  generalize rkOn A P' Q' = ρ at e f he hf hef ⊢
  generalize rkOn B PL QR = k at x y hx hy hxy ⊢
  obtain ⟨e', he'd⟩ : ∃ e' : Fin ρ → P, ∀ i, e' i = e i - ∑ l, B (e i) (y l) • x l :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨f', hf'd⟩ : ∃ f' : Fin ρ → Q, ∀ j, f' j = f j - ∑ l, B (x l) (f j) • y l :=
    ⟨_, fun _ => rfl⟩
  have he' : ∀ i, e' i ∈ P' := fun i => by
    rw [he'd]
    exact sub_mem (he i) (sum_mem fun l _ => Submodule.smul_mem _ _ (hPL (hx l)))
  have hf' : ∀ j, f' j ∈ Q' := fun j => by
    rw [hf'd]
    exact sub_mem (hf j) (sum_mem fun l _ => Submodule.smul_mem _ _ (hQR (hy l)))
  have a2 : ∀ i j, A (e' i) (y j) = 0 := fun i j => hR _ (he' i) _ (hy j)
  have a3 : ∀ i j, A (x i) (f' j) = 0 := fun i j => hL _ (hx i) _ (hf' j)
  have a4 : ∀ i j, A (x i) (y j) = 0 := fun i j => hL _ (hx i) _ (hQR (hy j))
  have a1 : ∀ i j, A (e' i) (f' j) = if i = j then 1 else 0 := by
    intro i j
    have z2 : ∀ l, A (e i) (y l) = 0 := fun l => hR _ (he i) _ (hy l)
    rw [he'd, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, a3, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [hf'd, map_sub, map_sum]
    simp only [map_smul, z2, smul_zero, Finset.sum_const_zero, sub_zero, hef]
  have b2 : ∀ i j, B (e' i) (y j) = 0 := by
    intro i j
    rw [he'd, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hxy, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have b3 : ∀ i j, B (x i) (f' j) = 0 := by
    intro i j
    rw [hf'd, map_sub, map_sum]
    simp only [map_smul, hxy, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
  let ζ : Module.End F (Fin ρ → F) :=
    LinearMap.pi fun j => ∑ i, B (e' i) (f' j) • (LinearMap.proj i : (Fin ρ → F) →ₗ[F] F)
  have hζ : ∀ (c : Fin ρ → F) (j : Fin ρ), ζ c j = ∑ i, c i * B (e' i) (f' j) := by
    intro c j
    simp only [ζ, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have key : ∀ s : F, ρ + k ≤ r + finrank F (ζ.eigenspace (-s)) := by
    intro s
    let Ψ : (Fin ρ → F) × (Fin k → F) →ₗ[F] P :=
      (Fintype.linearCombination F e').coprod (Fintype.linearCombination F x)
    have hΨ : ∀ u, Ψ u ∈ P' := fun u => by
      simp only [Ψ, LinearMap.coprod_apply, Fintype.linearCombination_apply]
      exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (he' i))
        (sum_mem fun i _ => Submodule.smul_mem _ _ (hPL (hx i)))
    have hN : ∀ (u : (Fin ρ → F) × (Fin k → F)) (q : Q), (s • A + B) (Ψ u) q =
        ∑ i, u.1 i * (s * A (e' i) q + B (e' i) q) + ∑ i, u.2 i * (s * A (x i) q + B (x i) q) := by
      intro u q
      simp only [Ψ, LinearMap.coprod_apply, Fintype.linearCombination_apply, map_add, map_sum,
        map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    let T : (Fin ρ → F) × (Fin k → F) →ₗ[F] (Fin ρ ⊕ Fin k → F) :=
      LinearMap.pi fun j => ((s • A + B).flip (Sum.elim f' y j)) ∘ₗ Ψ
    have hT : finrank F (LinearMap.range T) ≤ r :=
      (gram_le (s • A + B) P' Q' Ψ hΨ (Sum.elim f' y)
        (by rintro (j | j); exacts [hf' j, hQR (hy j)])).trans (h s)
    have hTl : ∀ u (j : Fin ρ), T u (Sum.inl j) = s * u.1 j + ζ u.1 j := by
      intro u j
      show (s • A + B) (Ψ u) (f' j) = _
      rw [hN, hζ]
      simp only [a1, a3, b3, mul_zero, add_zero, Finset.sum_const_zero, mul_add, mul_ite,
        mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hTr : ∀ u (j : Fin k), T u (Sum.inr j) = u.2 j := by
      intro u j
      show (s • A + B) (Ψ u) (y j) = _
      rw [hN]
      simp only [a2, a4, b2, hxy, mul_zero, add_zero, zero_add, Finset.sum_const_zero, mul_ite,
        mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    have hmem : ∀ u : LinearMap.ker T, (u : (Fin ρ → F) × (Fin k → F)).1 ∈ ζ.eigenspace (-s) := by
      intro u
      rw [Module.End.mem_eigenspace_iff]
      funext j
      have h0 : T u (Sum.inl j) = 0 := by
        rw [LinearMap.mem_ker.1 u.2]; rfl
      rw [hTl] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination h0
    let φ : LinearMap.ker T →ₗ[F] ζ.eigenspace (-s) :=
      ((LinearMap.fst F _ _) ∘ₗ (LinearMap.ker T).subtype).codRestrict _ hmem
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h1 : (u : (Fin ρ → F) × (Fin k → F)).1 = 0 := congrArg Subtype.val hu
      have h2 : (u : (Fin ρ → F) × (Fin k → F)).2 = 0 := by
        funext j
        have h0 : T u (Sum.inr j) = 0 := by
          rw [LinearMap.mem_ker.1 u.2]; rfl
        rw [hTr] at h0
        exact h0
      exact Subtype.ext (Prod.ext h1 h2)
    have h3 := LinearMap.finrank_le_finrank_of_injective hφ
    omega
  have hsum : ∑ s : F, finrank F (ζ.eigenspace (-s)) ≤ ρ := by
    have h1 := sum_eigenspace_le ζ
    rw [Module.finrank_fin_fun] at h1
    rwa [← Equiv.sum_comp (Equiv.neg F) (fun μ => finrank F (ζ.eigenspace μ))] at h1
  have h2 : ∑ _s : F, (ρ + k) ≤ ∑ s : F, (r + finrank F (ζ.eigenspace (-s))) :=
    Finset.sum_le_sum fun s _ => key s
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib] at h2
  omega

end Rank

end RestrictedKAP.PIT.Thm14.S4
