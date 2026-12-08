module

public import RestrictedAPInverse.Mil26F.Phase3IiiCS

/-!
# [Mil26] §7, `mlbogregularization` (iii): the condition and the per-tuple step

* `piVar`: the intersection `∩_{i ∈ [n]} V_i` of `n` mixed-linear maps as one mixed-linear map (`n * s` components);
* `MLBogData.GoodTuple`, `MLBogData.CondIII`: condition **(iii)** of `mlbogregularization` ([Mil26] L1531-L1534), literally:
  for each `d ∈ {1, …, D}` (the printed range `d ∈ [2 D₀` is read as `{1..D₀}`), all but `η |G₀|^{6d-1}` of
  the tuples `(a_i, x_i, y_i)_{i ∈ [2d]}` with `Σ (-1)^i a_i = 0` and all the points `x_i + a_i, x_i, y_i + a_i, y_i` in `X`
  are good: every combination `Σ_i μ^{(i)}·α_{x_i+a_i} + μ'^{(i)}·α_{x_i} + ν^{(i)}·α_{y_i+a_i} + ν'^{(i)}·α_{y_i}` with some
  coefficient vector outside the corresponding `Λ` is `η`-quasirandom with respect to `∩_i D_{a_i,x_i} ∩ D_{a_i,y_i}`
  (the order of the points is `(x+a, x, y+a, y)`, the roles are indexed by `Fin (2d) × Fin 4`);
* `posSum`, `MLBogData.phiPat`: the phase `φ^π_ρ(v; w)` of a role of a pattern: `μ·α_v` plus the
  combinations `Σ_l c_l γ_{A_v[l]}`, `Σ_l e_l θ_{B_v[l]}(v, ·)` with coefficients indexed by the position `l < r` (so the
  pattern count does not involve `m`) of the forms whose coordinate set contains `I`;
* `MLBogData.realize_tuple`: the part of a linear combination of the components of `∩_i D_{a_i,x_i} ∩ D_{a_i,y_i}` on the
  components whose coordinate set contains `I` is a sum over the roles of per-point positional combinations (every
  defining form depends on a single point);
* `MLBogData.per_tuple`: for a tuple at which a combination is not `η`-quasirandom, some pattern `(cc, ee)` has
  `η^{2^{|I|}} ≤ 𝔼_t ‖bias N_t‖` (Gowers-Cauchy-Schwarz removal, `gcs_removal_avg`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E

section PiVar

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- The intersection `∩_{i ∈ [n]} V_i` of `n` mixed-linear maps with `s` components each, as one mixed-linear map with
`n * s` components (`finProdFinEquiv`). -/
def piVar {n s : ℕ} (β : Fin n → MixedLinearMap p G s) : MixedLinearMap p G (n * s) where
  supp j := (β (finProdFinEquiv.symm j).1).supp (finProdFinEquiv.symm j).2
  comp j := (β (finProdFinEquiv.symm j).1).comp (finProdFinEquiv.symm j).2
  isFormOn j := (β (finProdFinEquiv.symm j).1).isFormOn (finProdFinEquiv.symm j).2

lemma fsum_piVar (I : Finset ι) {n s : ℕ} (β : Fin n → MixedLinearMap p G s) (c : Fin (n * s) → ZMod p)
    (w : ∀ i, G i) :
    fsum I (piVar β) c w = ∑ i, fsum I (β i) (fun j => c (finProdFinEquiv (i, j))) w := by
  unfold fsum
  rw [← Fintype.sum_equiv finProdFinEquiv (fun x : Fin n × Fin s =>
    if I ⊆ (piVar β).supp (finProdFinEquiv x) then c (finProdFinEquiv x) * (piVar β).comp (finProdFinEquiv x) w
      else 0) _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [piVar, Equiv.symm_apply_apply]

end PiVar

section Pos

variable {p : ℕ} {m r : ℕ}

/-- The combination `∑_l cc_l f_{A[l]}` with positional coefficients: `A[l]` is the `l`-th element of `A` in a fixed
enumeration (`Finset.equivFin`), `l < |A|` (the "coefficient vectors `c, e ∈ F_p^r`"). -/
def posSum (A : Finset (Fin m)) (cc : Fin r → ZMod p) (f : Fin m → ZMod p) : ZMod p :=
  ∑ j : Fin r, if h : j.val < A.card then cc j * f ((A.equivFin.symm ⟨j.val, h⟩).1) else 0

lemma exists_posSum (A : Finset (Fin m)) (hA : A.card ≤ r) (c : Fin m → ZMod p) :
    ∃ cc : Fin r → ZMod p, ∀ f : Fin m → ZMod p, ∑ i ∈ A, c i * f i = posSum A cc f := by
  classical
  let ℓ : Fin A.card ≃ A := A.equivFin.symm
  refine ⟨fun j => if h : j.val < A.card then c (ℓ ⟨j.val, h⟩).1 else 0, fun f => ?_⟩
  set g : ℕ → ZMod p := fun j =>
    if h : j < A.card then c (ℓ ⟨j, h⟩).1 * f (ℓ ⟨j, h⟩).1 else 0 with hg
  have h1 : posSum (r := r) A (fun j => if h : j.val < A.card then c (ℓ ⟨j.val, h⟩).1 else 0) f =
      ∑ j : Fin r, g j.val := by
    unfold posSum
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val < A.card <;> simp [hg, h, ℓ]
  rw [h1, Fin.sum_univ_eq_sum_range g r]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hA) (fun j _ hj => by
    have : ¬ j < A.card := by simpa using hj
    simp [hg, this])]
  rw [← Fin.sum_univ_eq_sum_range g A.card]
  have h2 : ∑ j : Fin A.card, g j.val = ∑ j : Fin A.card, c (ℓ j).1 * f (ℓ j).1 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hg, j.2]
  rw [h2, Fintype.sum_equiv ℓ _ (fun a : A => c a.1 * f a.1) (fun _ => rfl)]
  exact (Finset.sum_coe_sort A (fun i => c i * f i)).symm

lemma addOnI_posSum {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {I : Finset ι}
    (A : Finset (Fin m)) (cc : Fin r → ZMod p) {F : Fin m → (∀ i, G i) → ZMod p}
    (hF : ∀ i, AddOnI I (F i)) : AddOnI I (fun w => posSum A cc (fun i => F i w)) := by
  unfold posSum
  refine AddOnI.sum Finset.univ _ fun j _ => ?_
  by_cases h : j.val < A.card
  · simpa only [h, ↓reduceDIte] using (hF _).const_mul (cc j)
  · simpa only [h, ↓reduceDIte] using (AddOnI.zero (I := I))

end Pos

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  (d : MLBogData p k m r G₀ G)

/-- The phase `φ^π_ρ(v; w) = μ^ρ·α_v(w) + Σ_l c^ρ_l γ_{A_v[l]}(w) [J ⊇ I] + Σ_l e^ρ_l θ_{B_v[l]}(v, w) [J ⊇ I]` of a role
with the pattern `(μ, c, e)`. -/
def phiPat (μ cc ee : Fin r → ZMod p) (v : G₀) (w : ∀ i, G i) : ZMod p :=
  comb (d.α v) μ w + posSum (d.A v) cc (fun i => if d.I ⊆ d.Jγ i then d.γ i w else 0) +
    posSum (d.B v) ee (fun i => if d.I ⊆ d.Iθ i then d.θ i v w else 0)

variable {d}

lemma addOnI_phiPat (μ cc ee : Fin r → ZMod p) (v : G₀) : AddOnI d.I (fun w => d.phiPat μ cc ee v w) := by
  unfold phiPat
  refine AddOnI.add (AddOnI.add (addOnI_comb v μ) ?_) ?_
  · refine addOnI_posSum (d.A v) cc (F := fun i w => if d.I ⊆ d.Jγ i then d.γ i w else 0) fun i => ?_
    by_cases h : d.I ⊆ d.Jγ i
    · simpa only [h, ↓reduceIte] using AddOnI.of_isFormOn h (d.γ_form i)
    · simpa only [h, ↓reduceIte] using (AddOnI.zero (I := d.I))
  · refine addOnI_posSum (d.B v) ee (F := fun i w => if d.I ⊆ d.Iθ i then d.θ i v w else 0) fun i => ?_
    by_cases h : d.I ⊆ d.Iθ i
    · simpa only [h, ↓reduceIte] using AddOnI.of_isFormOn h (d.θ_form i v)
    · simpa only [h, ↓reduceIte] using (AddOnI.zero (I := d.I))

variable (d)

/-- The class of the functions `∑_{s} (fsum C_{x_s} (c^γ_s) + fsum L_{x_s} (c^θ_s))`. -/
def ClsP (xs : Fin 4 → G₀) (F : (∀ i, G i) → ZMod p) : Prop :=
  ∃ cγ cθ : Fin 4 → Fin m → ZMod p, ∀ w, F w = ∑ s,
    (fsum d.I (d.Cvar (xs s)) (cγ s) w + fsum d.I (d.Lvar (xs s)) (cθ s) w)

variable {d}

lemma ClsP.add {xs : Fin 4 → G₀} {F F' : (∀ i, G i) → ZMod p} (hF : d.ClsP xs F) (hF' : d.ClsP xs F') :
    d.ClsP xs (fun w => F w + F' w) := by
  obtain ⟨c1, c2, h⟩ := hF
  obtain ⟨c1', c2', h'⟩ := hF'
  refine ⟨c1 + c1', c2 + c2', fun w => ?_⟩
  simp only [h w, h' w, Pi.add_apply, fsum_add_coef, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

lemma ClsP.leafC {xs : Fin 4 → G₀} (s : Fin 4) (c : Fin m → ZMod p) :
    d.ClsP xs (fun w => fsum d.I (d.Cvar (xs s)) c w) := by
  refine ⟨fun s' => if s' = s then c else 0, 0, fun w => ?_⟩
  rw [Finset.sum_eq_single s]
  · simp [fsum_zero_coef]
  · intro s' _ hs'
    simp [hs', fsum_zero_coef]
  · simp

lemma ClsP.leafL {xs : Fin 4 → G₀} (s : Fin 4) (c : Fin m → ZMod p) :
    d.ClsP xs (fun w => fsum d.I (d.Lvar (xs s)) c w) := by
  refine ⟨0, fun s' => if s' = s then c else 0, fun w => ?_⟩
  rw [Finset.sum_eq_single s]
  · simp [fsum_zero_coef]
  · intro s' _ hs'
    simp [hs', fsum_zero_coef]
  · simp

variable (d)

lemma clsP_dpair (t : G₀ × G₀ × G₀) (c : Fin ((DN m r + DN m r)) → ZMod p) :
    d.ClsP (iiiXs t) (fun w => fsum d.I (d.Dpair t.1 t.2.1 t.2.2) c w) := by
  simp only [Dpair, Dvar, fsum_append, fsum_V', add_zero]
  exact ClsP.add (ClsP.add (ClsP.add (ClsP.leafC 0 _) (ClsP.leafC 1 _)) (ClsP.add (ClsP.leafL 0 _) (ClsP.leafL 1 _)))
    (ClsP.add (ClsP.add (ClsP.leafC 2 _) (ClsP.leafC 3 _)) (ClsP.add (ClsP.leafL 2 _) (ClsP.leafL 3 _)))

end MLBogData

section Tuple

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [Fintype G₀] [∀ i, Fintype (G i)]

open Classical in
/-- The conclusion of condition (iii) for the tuple `q = (a_i, x_i, y_i)_{i ∈ [n]}` ([Mil26] L1531-L1534): for all coefficient
vectors `μ^{(i)}, μ'^{(i)}, ν^{(i)}, ν'^{(i)}` (indexed by the roles `(i, kind)`), not all inside the corresponding `Λ`,
the combination `Σ_i μ^{(i)}·α_{x_i+a_i} + μ'^{(i)}·α_{x_i} + ν^{(i)}·α_{y_i+a_i} + ν'^{(i)}·α_{y_i}` is `η`-quasirandom with
respect to `∩_i D_{a_i,x_i} ∩ D_{a_i,y_i}`. -/
def MLBogData.GoodTuple (d : MLBogData p k m r G₀ G) (η : ℝ) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) {n : ℕ}
    (q : Fin n → G₀ × G₀ × G₀) : Prop :=
  ∀ μ : Fin n × Fin 4 → Fin r → ZMod p, (∃ ρ, μ ρ ∉ Λ (rolePt q ρ)) →
    IsQuasirandomWrt p η (fun w => ∑ ρ, comb (d.α (rolePt q ρ)) (μ ρ) w)
      (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2)

open Classical in
/-- **Condition (iii) of `mlbogregularization`** ([Mil26] L1531-L1534, with `d ∈ {1, …, D}`, `D = D₀`, the order
`(x+a, x, y+a, y)` of the points, and the sign `(-1)^i` in the constraint): for each `d ∈ [1, D]`, all but at most
`η |G₀|^{6d-1}` of the tuples `(a_i, x_i, y_i)_{i ∈ [2d]}` with `Σ (-1)^i a_i = 0` and all the points `x_i + a_i, x_i,
y_i + a_i, y_i` in `X` are good (`GoodTuple`). -/
def MLBogData.CondIII (d : MLBogData p k m r G₀ G) (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p))
    (η : ℝ) (D : ℕ) : Prop :=
  ∀ dd : ℕ, 1 ≤ dd → dd ≤ D →
    (((Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧ ¬ d.GoodTuple η Λ q).card : ℝ) ≤
      η * (Fintype.card G₀ : ℝ) ^ (6 * dd - 1)

namespace MLBogData

variable {d : MLBogData p k m r G₀ G}

lemma realize_tuple {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (c : Fin (n * (DN m r + DN m r)) → ZMod p) :
    ∃ cc ee : Fin n × Fin 4 → Fin r → ZMod p, ∀ w,
      fsum d.I (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2) c w =
        ∑ ρ : Fin n × Fin 4,
          (posSum (d.A (rolePt q ρ)) (cc ρ) (fun i => if d.I ⊆ d.Jγ i then d.γ i w else 0) +
            posSum (d.B (rolePt q ρ)) (ee ρ) (fun i => if d.I ⊆ d.Iθ i then d.θ i (rolePt q ρ) w else 0)) := by
  have hC : ∀ (v : G₀) (c' : Fin m → ZMod p), ∃ cc : Fin r → ZMod p, ∀ w,
      fsum d.I (d.Cvar v) c' w = posSum (d.A v) cc (fun i => if d.I ⊆ d.Jγ i then d.γ i w else 0) := by
    intro v c'
    obtain ⟨cc, h⟩ := exists_posSum (d.A v) (d.A_card v) c'
    exact ⟨cc, fun w => by rw [Cvar, fsum_pad]; exact h _⟩
  have hL : ∀ (v : G₀) (c' : Fin m → ZMod p), ∃ cc : Fin r → ZMod p, ∀ w,
      fsum d.I (d.Lvar v) c' w = posSum (d.B v) cc (fun i => if d.I ⊆ d.Iθ i then d.θ i v w else 0) := by
    intro v c'
    obtain ⟨cc, h⟩ := exists_posSum (d.B v) (d.B_card v) c'
    exact ⟨cc, fun w => by rw [Lvar, fsum_pad]; exact h _⟩
  choose CC hCC using hC
  choose LL hLL using hL
  have hi : ∀ i : Fin n, ∃ cγ cθ : Fin 4 → Fin m → ZMod p, ∀ w,
      fsum d.I (d.Dpair (q i).1 (q i).2.1 (q i).2.2) (fun j => c (finProdFinEquiv (i, j))) w =
        ∑ s, (fsum d.I (d.Cvar (iiiXs (q i) s)) (cγ s) w + fsum d.I (d.Lvar (iiiXs (q i) s)) (cθ s) w) :=
    fun i => clsP_dpair d (q i) _
  choose Cg Ct hCt using hi
  refine ⟨fun ρ => CC (rolePt q ρ) (Cg ρ.1 ρ.2), fun ρ => LL (rolePt q ρ) (Ct ρ.1 ρ.2), fun w => ?_⟩
  rw [fsum_piVar, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hCt i w]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrArg₂ (· + ·) (hCC (iiiXs (q i) s) (Cg i s) w) (hLL (iiiXs (q i) s) (Ct i s) w)

lemma isFormOn_sliceUniv {I : Finset (Fin k)} {F : (∀ i, G i) → ZMod p} (hF : AddOnI I F) (t : ∀ i, G i) :
    IsFormOn p (Finset.univ : Finset I) (fun u : ∀ i : I, G i => F (sliceI I t u)) := by
  refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ _)
    rw [this]
  · simp only [sliceI_update]
    exact hF i i.2 _ a b

/-- **The per-tuple step of the (iii) case** ([Mil26] L1561-L1563): if the combination with the
coefficients `μ` is not `η`-quasirandom with respect to `∩_i D_{a_i,x_i} ∩ D_{a_i,y_i}`, then for some pattern
`(cc, ee)` (the coefficients of the surviving forms `γ_{A_v[l]}`, `θ_{B_v[l]}`) the form `N = Σ_ρ φ^π_ρ(v_ρ; ·)` satisfies
`η^{2^{|I|}} ≤ 𝔼_t ‖bias N_t‖` (Gowers-Cauchy-Schwarz removal of the forms missing a coordinate of `I`). -/
theorem per_tuple (η : ℝ) (hη : 0 ≤ η) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (μ : Fin n × Fin 4 → Fin r → ZMod p)
    (hbad : ¬ IsQuasirandomWrt p η (fun w => ∑ ρ, comb (d.α (rolePt q ρ)) (μ ρ) w)
      (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2)) :
    ∃ cc ee : Fin n × Fin 4 → Fin r → ZMod p, η ^ 2 ^ d.I.card ≤ 𝔼 t : ∀ i, G i,
      ‖bias p (fun u : ∀ i : d.I, G i =>
        ∑ ρ, d.phiPat (μ ρ) (cc ρ) (ee ρ) (rolePt q ρ) (sliceI d.I t u))‖ := by
  unfold IsQuasirandomWrt at hbad
  push Not at hbad
  obtain ⟨c, hc⟩ := hbad
  obtain ⟨cc, ee, hreal⟩ := realize_tuple (d := d) q c
  obtain ⟨R, j, hj, hR, hrs⟩ := rsum_decomp d.I (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2) c
  set f : (∀ i, G i) → ZMod p := fun w => (∑ ρ, comb (d.α (rolePt q ρ)) (μ ρ) w) +
    ∑ l, c l * (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2).comp l w with hf
  have hfN : ∀ w, f w = (∑ ρ, d.phiPat (μ ρ) (cc ρ) (ee ρ) (rolePt q ρ) w) + ∑ l ∈ Finset.univ, R l w := by
    intro w
    simp only [hf, sum_eq_fsum_add_rsum d.I, hreal w, hrs w, phiPat, Finset.sum_add_distrib]
    ring
  have hN : AddOnI d.I (fun w => ∑ ρ, d.phiPat (μ ρ) (cc ρ) (ee ρ) (rolePt q ρ) w) :=
    AddOnI.sum _ _ fun ρ _ => addOnI_phiPat _ _ _ _
  refine ⟨cc, ee, ?_⟩
  refine gcs_removal_avg d.I (fun w => ∑ ρ, d.phiPat (μ ρ) (cc ρ) (ee ρ) (rolePt q ρ) w) hN Finset.univ R j hj hR
    f hfN η hη ?_
  exact hc.trans (norm_expect_le_expect_slice d.I f)

end MLBogData

end Tuple

end RestrictedAPInverse.Mil26F
