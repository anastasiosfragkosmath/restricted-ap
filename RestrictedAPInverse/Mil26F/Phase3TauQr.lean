module

public import RestrictedAPInverse.Mil26F.Phase3TauTup
public import RestrictedAPInverse.Mil26E.SimExtPairSlices

/-!
# [Mil26] the `τ` extension and agreement claims: quasirandomness of the `qr`-parts

The quasirandomness transfer of [Mil26] L1586-L1590 and L1609: if a combination of the forms `α_v` with a coefficient vector
outside `Λ_v` is `η`-quasirandom with respect to the `D`-varieties (condition (ii) or (iii) of `mlbogregularization`), then the map
formed by the `qr`-forms `α^{qr}_{v,j} = μ_{v,j}·α_v` is `η`-quasirandom with respect to `D ∩ R` (the printed remark "a combination
with a component outside `Λ` stays outside after adding `str`-parts").

* `famP F P`: the subfamily of `F : A → forms` on `{σ // P σ}`, indexed by `Fin` (to apply the extension theorems);
  `isQuasirandomMapWrt_famP`: `η`-quasirandomness of the map `(famP F P, famP F ¬P)` from that of all nonzero combinations of `F`;
* `MLBogData.Fall`: the family of all `qr`-forms `α^{qr}_{ρ,j}` of the roles `ρ ∈ [n] × [4]` of a tuple `q` (the points
  `x_i + a_i, x_i, y_i + a_i, y_i`), indexed by the sigma type over the roles;
* `MLBogData.LamRole`, `LamRole4`: forms `∑_ρ c_ρ·α_{v_ρ}` with `c_ρ ∈ Λ_{v_ρ}`;
* `linFn_Dtil`, `linFn_DtilTup`, `linFn_pair_Dtil`: a combination of the components of `D̃` (of `∩_i D̃_i`, of its slice pair) is
  a combination of those of `D` plus a `LamRole` form (the `R`-components are forms in `Λ`);
* `isQR_Fall`: the quasirandomness of every nonzero combination of `Fall` with respect to `W`, from the quasirandomness of all
  role forms with a coefficient outside `Λ` with respect to the `D`-variety.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Gen

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- The subfamily of `F` on `{σ // P σ}`, indexed by `Fin`. -/
def famP {A : Type} [Fintype A] (F : A → (∀ i, G i) → ZMod p) (P : A → Prop) [DecidablePred P] :
    Fin (Fintype.card {σ // P σ}) → (∀ i, G i) → ZMod p :=
  fun l => F ((Fintype.equivFin {σ // P σ}).symm l).1

lemma famP_zero_iff {A : Type} [Fintype A] (F : A → (∀ i, G i) → ZMod p) (P : A → Prop) [DecidablePred P]
    (w : ∀ i, G i) :
    (∀ l, famP F P l w = 0) ↔ ∀ σ, P σ → F σ w = 0 := by
  constructor
  · intro h σ hσ
    have := h ((Fintype.equivFin {σ // P σ}) ⟨σ, hσ⟩)
    simpa [famP] using this
  · intro h l
    exact h _ ((Fintype.equivFin {σ // P σ}).symm l).2

lemma isQuasirandomMapWrt_famP {A : Type} [Fintype A] (F : A → (∀ i, G i) → ZMod p) (P : A → Prop)
    [DecidablePred P] {N : ℕ}
    (W : MixedLinearMap p G N) (η : ℝ)
    (h : ∀ u : A → ZMod p, u ≠ 0 → IsQuasirandomWrt p η (fun w => ∑ σ, u σ * F σ w) W) :
    IsQuasirandomMapWrt p η (Fin.append (famP F P) (famP F (fun σ => ¬ P σ))) W := by
  intro u hu
  set e₁ := Fintype.equivFin {σ // P σ} with he₁
  set e₂ := Fintype.equivFin {σ // ¬ P σ} with he₂
  let u' : A → ZMod p := fun σ =>
    if hσ : P σ then u (Fin.castAdd _ (e₁ ⟨σ, hσ⟩)) else u (Fin.natAdd _ (e₂ ⟨σ, hσ⟩))
  have hP : ∀ σ : {σ // P σ}, u' σ.1 = u (Fin.castAdd _ (e₁ σ)) := fun σ => by simp [u', σ.2]
  have hN : ∀ σ : {σ // ¬ P σ}, u' σ.1 = u (Fin.natAdd _ (e₂ σ)) := fun σ => by simp [u', σ.2]
  have hne : u' ≠ 0 := by
    intro hz
    apply hu
    funext l
    refine Fin.addCases (fun l₁ => ?_) (fun l₂ => ?_) l
    · have := congrFun hz (e₁.symm l₁).1
      rw [hP (e₁.symm l₁), Equiv.apply_symm_apply] at this
      exact this
    · have := congrFun hz (e₂.symm l₂).1
      rw [hN (e₂.symm l₂), Equiv.apply_symm_apply] at this
      exact this
  have hsum : ∀ x, ∑ l, u l * (Fin.append (famP F P) (famP F (fun σ => ¬ P σ)) : _ → (∀ i, G i) → ZMod p) l x =
      ∑ σ, u' σ * F σ x := by
    intro x
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← Fintype.sum_subtype_add_sum_subtype P (fun σ => u' σ * F σ x)]
    congr 1
    · refine (Equiv.sum_comp e₁ (fun l₁ => u (Fin.castAdd _ l₁) * famP F P l₁ x)).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      show u (Fin.castAdd _ (e₁ σ)) * F (e₁.symm (e₁ σ)).1 x = _
      rw [Equiv.symm_apply_apply, hP σ]
    · refine (Equiv.sum_comp e₂ (fun l₂ => u (Fin.natAdd _ l₂) * famP F (fun σ => ¬ P σ) l₂ x)).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      show u (Fin.natAdd _ (e₂ σ)) * F (e₂.symm (e₂ σ)).1 x = _
      rw [Equiv.symm_apply_apply, hN σ]
  have := h u' hne
  simpa only [hsum] using this

end Gen

section Roles

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma comb_add {ι : Type*} {G' : ι → Type*} {s : ℕ} (α : Fin s → (∀ i, G' i) → ZMod p) (κ κ' : Fin s → ZMod p)
    (x : ∀ i, G' i) : comb α (κ + κ') x = comb α κ x + comb α κ' x := by
  simp [comb, combLin, add_mul, Finset.sum_add_distrib]

lemma comb_zero {ι : Type*} {G' : ι → Type*} {s : ℕ} (α : Fin s → (∀ i, G' i) → ZMod p) (x : ∀ i, G' i) :
    comb α 0 x = 0 := by
  simp [comb, combLin]

lemma comb_sum_smul {ι : Type*} {G' : ι → Type*} {s : ℕ} (α : Fin s → (∀ i, G' i) → ZMod p) {J : Type*} [Fintype J]
    (c : J → ZMod p) (v : J → Fin s → ZMod p) (x : ∀ i, G' i) :
    comb α (∑ j, c j • v j) x = ∑ j, c j * comb α (v j) x := by
  simp only [comb, combLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

namespace MLBogData

variable (d : MLBogData p k m r G₀ G) {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p))

/-- Forms `∑_ρ c_ρ·α_{v_ρ}` over the roles of a tuple with `c_ρ ∈ Λ_{v_ρ}`. -/
def LamRole {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (g : (∀ i, G i) → ZMod p) : Prop :=
  ∃ c : Fin n × Fin 4 → Fin r → ZMod p, (∀ ρ, c ρ ∈ lamSpan lam (rolePt q ρ)) ∧
    ∀ w, g w = ∑ ρ, comb (d.α (rolePt q ρ)) (c ρ) w

/-- The same for the four roles of one triple. -/
def LamRole4 (t : G₀ × G₀ × G₀) (g : (∀ i, G i) → ZMod p) : Prop :=
  ∃ c : Fin 4 → Fin r → ZMod p, (∀ ρ, c ρ ∈ lamSpan lam (iiiXs t ρ)) ∧
    ∀ w, g w = ∑ ρ : Fin 4, comb (d.α (iiiXs t ρ)) (c ρ) w

variable {d lam}

lemma LamRole4.add {t : G₀ × G₀ × G₀} {g g' : (∀ i, G i) → ZMod p} (h : d.LamRole4 lam t g)
    (h' : d.LamRole4 lam t g') : d.LamRole4 lam t (fun w => g w + g' w) := by
  obtain ⟨c, hc, hg⟩ := h
  obtain ⟨c', hc', hg'⟩ := h'
  refine ⟨c + c', fun ρ => add_mem (hc ρ) (hc' ρ), fun w => ?_⟩
  simp only [hg w, hg' w, Pi.add_apply, comb_add, Finset.sum_add_distrib]

lemma LamRole.of_four {n : ℕ} {q : Fin n → G₀ × G₀ × G₀} {gi : Fin n → (∀ i, G i) → ZMod p}
    (h : ∀ i, d.LamRole4 lam (q i) (gi i)) : d.LamRole lam q (fun w => ∑ i, gi i w) := by
  choose c hc hg using h
  refine ⟨fun ρ => c ρ.1 ρ.2, fun ρ => hc ρ.1 ρ.2, fun w => ?_⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hg i w

lemma linFn_combVar {v : G₀} {g : (∀ i, G i) → ZMod p} (h : LinFn (d.combVar v (lam v)) g) :
    ∃ c ∈ lamSpan lam v, ∀ w, g w = comb (d.α v) c w := by
  obtain ⟨wt, hw⟩ := h
  refine ⟨∑ i, wt i • lam v i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun y => ?_⟩
  rw [comb_sum_smul, hw y]
  rfl

lemma linFn_Rvar {a x : G₀} {g : (∀ i, G i) → ZMod p} (h : LinFn (d.Rvar lam a x) g) :
    ∃ c₁ ∈ lamSpan lam (x + a), ∃ c₂ ∈ lamSpan lam x, ∀ w, g w = comb (d.α (x + a)) c₁ w + comb (d.α x) c₂ w := by
  obtain ⟨g₁, g₂, h₁, h₂, h12⟩ := linFn_append h
  obtain ⟨c₁, hc₁, hg₁⟩ := linFn_combVar h₁
  obtain ⟨c₂, hc₂, hg₂⟩ := linFn_combVar h₂
  exact ⟨c₁, hc₁, c₂, hc₂, fun w => by rw [h12 w, hg₁ w, hg₂ w]⟩

lemma LamRole4.of_R_left {a x y : G₀} {g : (∀ i, G i) → ZMod p} (h : LinFn (d.Rvar lam a x) g) :
    d.LamRole4 lam (a, x, y) g := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hg⟩ := linFn_Rvar h
  refine ⟨![c₁, c₂, 0, 0], fun ρ => ?_, fun w => ?_⟩
  · fin_cases ρ <;> simp [iiiXs, hc₁, hc₂]
  · simp [Fin.sum_univ_four, iiiXs, hg w, comb_zero]

lemma LamRole4.of_R_right {a x y : G₀} {g : (∀ i, G i) → ZMod p} (h : LinFn (d.Rvar lam a y) g) :
    d.LamRole4 lam (a, x, y) g := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hg⟩ := linFn_Rvar h
  refine ⟨![0, 0, c₁, c₂], fun ρ => ?_, fun w => ?_⟩
  · fin_cases ρ <;> simp [iiiXs, hc₁, hc₂]
  · simp [Fin.sum_univ_four, iiiXs, hg w, comb_zero]

/-- A combination of the components of `D̃_{a,x,y}` is a combination of those of `D_{a,x} ∩ D_{a,y}` plus a form of `Λ`-roles. -/
lemma linFn_Dtil {a x y : G₀} {g : (∀ i, G i) → ZMod p} (h : LinFn (d.Dtil lam a x y) g) :
    ∃ gD gR : (∀ i, G i) → ZMod p, LinFn (d.Dpair a x y) gD ∧ d.LamRole4 lam (a, x, y) gR ∧
      ∀ w, g w = gD w + gR w := by
  obtain ⟨gD, g', hD, hg', h1⟩ := linFn_append h
  obtain ⟨g₁, g₂, h₁, h₂, h2⟩ := linFn_append hg'
  exact ⟨gD, fun w => g₁ w + g₂ w, hD, (LamRole4.of_R_left h₁).add (LamRole4.of_R_right h₂),
    fun w => by rw [h1 w, h2 w]⟩

lemma linFn_Rtup {n : ℕ} {q : Fin n → G₀ × G₀ × G₀} {g : (∀ i, G i) → ZMod p} (h : LinFn (d.Rtup lam q) g) :
    d.LamRole lam q g := by
  obtain ⟨wt, hw⟩ := h
  set e := Fintype.equivFin (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ))) with he
  refine ⟨fun ρ => ∑ j, wt (e ⟨ρ, j⟩) • lam (rolePt q ρ) j, fun ρ =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), fun y => ?_⟩
  rw [hw y]
  refine (Equiv.sum_comp e (fun l => wt l * (d.Rtup lam q).comp l y)).symm.trans ?_
  have hc : ∀ σ : (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ))),
      (d.Rtup lam q).comp (e σ) y = d.alphaStr lam (rolePt q σ.1) σ.2 y := by
    intro σ
    change d.alphaStr lam (rolePt q (e.symm (e σ)).1) (e.symm (e σ)).2 y = _
    rw [Equiv.symm_apply_apply]
  simp only [hc]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [comb_sum_smul]
  rfl

/-- The tuple form: a combination of the components of `∩_i D̃_{a_i,x_i,y_i}`. -/
lemma linFn_DtilTup {n : ℕ} {q : Fin n → G₀ × G₀ × G₀} {g : (∀ i, G i) → ZMod p} (h : LinFn (d.DtilTup lam q) g) :
    ∃ gD gR : (∀ i, G i) → ZMod p,
      LinFn (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2) gD ∧ d.LamRole lam q gR ∧
        ∀ w, g w = gD w + gR w := by
  obtain ⟨gD, gR, hD, hR, hsum⟩ := linFn_append h
  exact ⟨gD, gR, hD, linFn_Rtup hR, hsum⟩

lemma Rvar_supp (a x : G₀) (j : Fin (s (x + a) + s x)) : (d.Rvar lam a x).supp j = d.I := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [Rvar, MixedLinearMap.append, combVar]

lemma linFn_slice_Rvar {a x : G₀} {κ : Fin k} (hκ : κ ∉ d.I) (pt : ∀ i, G i) {g : (∀ i, G i) → ZMod p}
    (h : LinFn ((d.Rvar lam a x).slice {κ} pt) g) : LinFn (d.Rvar lam a x) g := by
  refine LinFn.of_comp id (fun l y => ?_) h
  show (d.Rvar lam a x).comp l (({κ} : Finset (Fin k)).piecewise pt y) = (d.Rvar lam a x).comp l y
  refine ((d.Rvar lam a x).isFormOn l).1 _ _ fun i hi => ?_
  rw [Rvar_supp] at hi
  have hik : i ∉ ({κ} : Finset (Fin k)) := by
    intro h'
    rw [Finset.mem_singleton] at h'
    exact hκ (h' ▸ hi)
  exact Finset.piecewise_eq_of_notMem _ _ _ hik

lemma linFn_slice_append {N M : ℕ} {A : MixedLinearMap p G N} {B : MixedLinearMap p G M} (J : Finset (Fin k))
    (pt : ∀ i, G i) {g : (∀ i, G i) → ZMod p} (h : LinFn ((A.append B).slice J pt) g) :
    ∃ g₁ g₂ : (∀ i, G i) → ZMod p, LinFn (A.slice J pt) g₁ ∧ LinFn (B.slice J pt) g₂ ∧ ∀ y, g y = g₁ y + g₂ y := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun y => ∑ j, w (Fin.castAdd M j) * (A.slice J pt).comp j y,
    fun y => ∑ j, w (Fin.natAdd N j) * (B.slice J pt).comp j y,
    ⟨fun j => w (Fin.castAdd M j), fun y => rfl⟩, ⟨fun j => w (Fin.natAdd N j), fun y => rfl⟩, fun y => ?_⟩
  rw [hw y, Fin.sum_univ_add]
  simp [MixedLinearMap.append, MixedLinearMap.slice]

lemma linFn_slice_Dtil {a x y : G₀} {κ : Fin k} (hκ : κ ∉ d.I) (pt : ∀ i, G i) {g : (∀ i, G i) → ZMod p}
    (h : LinFn ((d.Dtil lam a x y).slice {κ} pt) g) :
    ∃ gD gR : (∀ i, G i) → ZMod p, LinFn ((d.Dpair a x y).slice {κ} pt) gD ∧ d.LamRole4 lam (a, x, y) gR ∧
      ∀ w, g w = gD w + gR w := by
  obtain ⟨gD, g', hD, hg', h1⟩ := linFn_slice_append {κ} pt h
  obtain ⟨g₁, g₂, h₁, h₂, h2⟩ := linFn_slice_append {κ} pt hg'
  exact ⟨gD, fun w => g₁ w + g₂ w, hD,
    (LamRole4.of_R_left (linFn_slice_Rvar hκ pt h₁)).add (LamRole4.of_R_right (linFn_slice_Rvar hκ pt h₂)),
    fun w => by rw [h1 w, h2 w]⟩

/-- The slice-pair form: for `κ ∉ I` a combination of the components of the pair of slices of `D̃_{a,x,y}` is a combination
of those of `Dslice` plus a form of `Λ`-roles. -/
lemma linFn_pair_Dtil {a x y : G₀} {κ : Fin k} (hκ : κ ∉ d.I) (z z' : G κ) {g : (∀ i, G i) → ZMod p}
    (h : LinFn (pairMap (d.Dtil lam a x y) κ z z') g) :
    ∃ gD gR : (∀ i, G i) → ZMod p, LinFn (d.Dslice a x y κ z z') gD ∧ d.LamRole4 lam (a, x, y) gR ∧
      ∀ w, g w = gD w + gR w := by
  obtain ⟨g₁, g₂, h₁, h₂, h12⟩ := linFn_append h
  obtain ⟨gD₁, gR₁, hD₁, hR₁, hs₁⟩ := linFn_slice_Dtil hκ _ h₁
  obtain ⟨gD₂, gR₂, hD₂, hR₂, hs₂⟩ := linFn_slice_Dtil hκ _ h₂
  refine ⟨fun w => gD₁ w + gD₂ w, fun w => gR₁ w + gR₂ w, LinFn.of_append hD₁ hD₂, hR₁.add hR₂, fun w => ?_⟩
  rw [h12 w, hs₁ w, hs₂ w]
  ring

/-! ### The `qr`-family -/

variable (d)

/-- **The family of all `qr`-forms of the roles of `q`**: `α^{qr}_{v_ρ, j} = μ_{v_ρ,j}·α_{v_ρ}` for `ρ ∈ [n] × [4]`,
`j < t_{v_ρ}`. -/
def Fall (sp : QrSplit lam) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) :
    (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) → (∀ i, G i) → ZMod p :=
  fun σ => d.alphaQr sp.mu (rolePt q σ.1) σ.2

lemma sum_Fall_eq (sp : QrSplit lam) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀)
    (u : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) → ZMod p) (w : ∀ i, G i) :
    ∑ σ, u σ * d.Fall sp q σ w =
      ∑ ρ, comb (d.α (rolePt q ρ)) (∑ j, u ⟨ρ, j⟩ • sp.mu (rolePt q ρ) j) w := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [comb_sum_smul]
  rfl

lemma exists_notMem_of_Fall (sp : QrSplit lam) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀)
    (u : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) → ZMod p) (hu : u ≠ 0) {g₀ : (∀ i, G i) → ZMod p}
    (hg : d.LamRole lam q g₀) :
    ∃ c' : Fin n × Fin 4 → Fin r → ZMod p, (∃ ρ, c' ρ ∉ lamSpan lam (rolePt q ρ)) ∧
      ∀ w, ∑ σ, u σ * d.Fall sp q σ w + g₀ w = ∑ ρ, comb (d.α (rolePt q ρ)) (c' ρ) w := by
  obtain ⟨c, hc, hg⟩ := hg
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.1 hu
  refine ⟨fun ρ => c ρ + ∑ j, u ⟨ρ, j⟩ • sp.mu (rolePt q ρ) j, ⟨σ₀.1, ?_⟩, fun w => ?_⟩
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 (hc σ₀.1)
    have hb : (fun j => u ⟨σ₀.1, j⟩) ≠ 0 := by
      intro h0
      exact hσ₀ (by simpa using congrFun h0 σ₀.2)
    have := not_mem_lamSpan sp.bs sp.hl sp.hm (rolePt q σ₀.1) a (fun j => u ⟨σ₀.1, j⟩) hb
    show c σ₀.1 + ∑ j, u ⟨σ₀.1, j⟩ • sp.mu (rolePt q σ₀.1) j ∉ lamSpan lam (rolePt q σ₀.1)
    rw [← ha]
    exact this
  · rw [sum_Fall_eq, hg w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [comb_add]
    ring

/-- **The quasirandomness transfer** ([Mil26] L1586-L1590, L1609): if every role form with a coefficient outside `Λ` is
`η`-quasirandom with respect to `Dbase`, and every combination of the components of `W` is a combination of those of `Dbase`
plus a `Λ`-role form, then every nonzero combination of the `qr`-forms is `η`-quasirandom with respect to `W`. -/
theorem isQR_Fall (sp : QrSplit lam) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) {N N₂ : ℕ} (W : MixedLinearMap p G N)
    (Dbase : MixedLinearMap p G N₂) (η : ℝ)
    (hG : ∀ c : Fin n × Fin 4 → Fin r → ZMod p, (∃ ρ, c ρ ∉ lamSpan lam (rolePt q ρ)) →
      IsQuasirandomWrt p η (fun w => ∑ ρ, comb (d.α (rolePt q ρ)) (c ρ) w) Dbase)
    (hW : ∀ g, LinFn W g → ∃ gD gR : (∀ i, G i) → ZMod p, LinFn Dbase gD ∧ d.LamRole lam q gR ∧
      ∀ w, g w = gD w + gR w)
    (u : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) → ZMod p) (hu : u ≠ 0) :
    IsQuasirandomWrt p η (fun w => ∑ σ, u σ * d.Fall sp q σ w) W := by
  rw [isQuasirandomWrt_iff_linFn]
  intro g hg
  obtain ⟨gD, gR, hD, hR, hsum⟩ := hW g hg
  obtain ⟨c', hc', heq⟩ := exists_notMem_of_Fall d sp q u hu hR
  have := (isQuasirandomWrt_iff_linFn _ _ _).1 (hG c' hc') gD hD
  have key : ∀ x, ∑ σ, u σ * d.Fall sp q σ x + g x =
      ∑ ρ, comb (d.α (rolePt q ρ)) (c' ρ) x + gD x := fun x => by
    rw [hsum x]
    linear_combination heq x
  simpa only [key] using this

end MLBogData

end Roles

end RestrictedAPInverse.Mil26F
