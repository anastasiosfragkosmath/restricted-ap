module

public import RestrictedAPInverse.Mil26F.Phase3Comb

/-!
# [Mil26] The biased structure claim, the (ii) case: the per-pair step

The first part of the proof of the failure of condition (ii) of `mlbogregularization` (arXiv:2609.33733v2/multihom2.tex
L1547-L1559): for a fixed `(a, x, y)`, a direction `κ ∉ I` and a pair `(z_κ, z'_κ)` at which `M = μ·α_{x+a} + μ'·α_x +
ν·α_{y+a} + ν'·α_y` fails to be `η`-quasirandom with respect to the slices of `D_{a,x} ∩ D_{a,y}`, there are the
linear combinations `θ̃, γ̃, ψ` of the forms defining the slices, and (Gowers-Cauchy-Schwarz) the form
`N = M + T_a + T'_x + T''_y + Γ` made of `M` and of the parts `θ̃'`, `γ̃'` of `θ̃`, `γ̃` depending on all variables of
`I` satisfies `η^{2^{|I|}} ≤ 𝔼_{t_{[k]∖I}} ‖bias N_t‖`.

* `AddOnI`: additivity in every coordinate of `I` (the hypothesis on `N` in `gcs_removal_avg`);
* `MLBogData.pw`: the point with the coordinate `κ` replaced by `z_κ`;
* `MLBogData.gaR`, `thR`: a combination of at most `r` of the forms `γ_i` (resp. `θ_i(v, ·)`) kept only if `I ⊆ J_i`
  (resp. `I ⊆ I_i`), given by an enumeration (`Enum`) of `((m + 1) p)^r` possibilities;
* `Dat`: the enumerations for the `2 · 4` slots (level `z, z'` times slot `x+a, x, y+a, y`) for `γ` and `θ`:
  `((m + 1) p)^{16 r}` possibilities (the "at most `(pm)^{O(r)}` choices of `θ̃'`, `γ̃'`" of L1555-L1556);
* `Gf`, `Tf`, `Tf'`, `Tf''`, `Nform`: the forms `Γ`, `T_a`, `T'_x`, `T''_y`, `N`. The `θ_i(x + a) = θ_i(x) + θ_i(a)`
  (additivity of `θ` in `x`) gives the shape `T_a + T'_x + T''_y`;
* `Cls`, `cls_dslice`, `Cls.realize`: the combination of components of the slices of `D_{a,x} ∩ D_{a,y}` restricted to
  the components whose coordinate set contains `I` is of this shape;
* `MLBogData.per_pair`: the per-pair statement.

Only norms of biases are used.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E RestrictedAPInverse.Extension

section AddOn

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- `F` is additive in every coordinate of `I`. -/
def AddOnI (I : Finset ι) (F : (∀ i, G i) → ZMod p) : Prop :=
  ∀ i ∈ I, ∀ (x : ∀ i, G i) (a b : G i),
    F (Function.update x i (a + b)) = F (Function.update x i a) + F (Function.update x i b)

variable {I : Finset ι} {f g : (∀ i, G i) → ZMod p}

lemma AddOnI.zero : AddOnI (p := p) (G := G) I (fun _ => 0) := fun _ _ _ _ _ => by simp

lemma AddOnI.add (hf : AddOnI I f) (hg : AddOnI I g) : AddOnI I (fun w => f w + g w) := by
  intro i hi x a b
  simp only [hf i hi, hg i hi]
  ring

lemma AddOnI.const_mul (hf : AddOnI I f) (c : ZMod p) : AddOnI I (fun w => c * f w) := by
  intro i hi x a b
  simp only [hf i hi]
  ring

lemma AddOnI.sum {κ : Type*} (s : Finset κ) (F : κ → (∀ i, G i) → ZMod p) (h : ∀ l ∈ s, AddOnI I (F l)) :
    AddOnI I (fun w => ∑ l ∈ s, F l w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (AddOnI.zero (I := I))
  | insert l s hl ih =>
    have := AddOnI.add (h l (Finset.mem_insert_self l s)) (ih fun l' hl' => h l' (Finset.mem_insert_of_mem hl'))
    simpa [Finset.sum_insert hl] using this

lemma AddOnI.of_isFormOn {J : Finset ι} (hIJ : I ⊆ J) (hf : IsFormOn p J f) : AddOnI I f :=
  fun i hi x a b => hf.2 i (hIJ hi) x a b

lemma addOnI_enumSum {m r : ℕ} (e : Enum p m r) {g : Fin m → (∀ i, G i) → ZMod p}
    (hg : ∀ i, AddOnI I (g i)) : AddOnI I (fun w => enumSum e (fun i => g i w)) := by
  unfold enumSum
  refine AddOnI.sum Finset.univ _ fun j _ => ?_
  cases hj : (e j).1 with
  | none => simpa only [Option.elim_none] using (AddOnI.zero (I := I))
  | some i => simpa only [Option.elim_some] using (hg i).const_mul (e j).2

end AddOn

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  (d : MLBogData p k m r G₀ G)

/-- The point `w` with the coordinate `κ` replaced by `z`. -/
def pw (κ : Fin k) (z : G κ) (w : ∀ i, G i) : ∀ i, G i := ({κ} : Finset (Fin k)).piecewise (ptAt κ z) w

lemma pw_update {κ i : Fin k} (h : i ≠ κ) (z : G κ) (w : ∀ i, G i) (c : G i) :
    pw κ z (Function.update w i c) = Function.update (pw κ z w) i c := by
  unfold pw
  rw [← Finset.update_piecewise_of_notMem {κ} (ptAt κ z) w (by simpa using h)]

lemma _root_.RestrictedAPInverse.Mil26F.AddOnI.pw {I : Finset (Fin k)} {F : (∀ i, G i) → ZMod p}
    (hF : AddOnI I F) {κ : Fin k} (hκ : κ ∉ I) (z : G κ) : AddOnI I (fun w => F (pw κ z w)) := by
  intro i hi x a b
  have : i ≠ κ := fun h => hκ (h ▸ hi)
  simp only [pw_update this]
  exact hF i hi _ a b

/-- The realization of an enumerated `γ`-combination, with the forms `γ_i` with `I ⊆ J_i` kept. -/
def gaR (e : Enum p m r) (w : ∀ i, G i) : ZMod p :=
  enumSum e (fun i => if d.I ⊆ d.Jγ i then d.γ i w else 0)

/-- The realization of an enumerated `θ`-combination at `v ∈ G₀`, with the forms `θ_i` with `I ⊆ I_i` kept. -/
def thR (e : Enum p m r) (v : G₀) (w : ∀ i, G i) : ZMod p :=
  enumSum e (fun i => if d.I ⊆ d.Iθ i then d.θ i v w else 0)

lemma thR_add (e : Enum p m r) (v v' : G₀) (w : ∀ i, G i) : d.thR e (v + v') w = d.thR e v w + d.thR e v' w := by
  unfold thR
  rw [← enumSum_add]
  congr 1
  funext i
  by_cases h : d.I ⊆ d.Iθ i <;> simp [h, d.θ_add]

lemma addOnI_gaR (e : Enum p m r) : AddOnI d.I (fun w => d.gaR e w) := by
  unfold gaR
  refine addOnI_enumSum e fun i => ?_
  by_cases h : d.I ⊆ d.Jγ i
  · simpa only [h, ↓reduceIte] using AddOnI.of_isFormOn h (d.γ_form i)
  · simpa only [h, ↓reduceIte] using (AddOnI.zero (I := d.I))

lemma addOnI_thR (e : Enum p m r) (v : G₀) : AddOnI d.I (fun w => d.thR e v w) := by
  unfold thR
  refine addOnI_enumSum e fun i => ?_
  by_cases h : d.I ⊆ d.Iθ i
  · simpa only [h, ↓reduceIte] using AddOnI.of_isFormOn h (d.θ_form i v)
  · simpa only [h, ↓reduceIte] using (AddOnI.zero (I := d.I))

/-- A `(𝒟 ∖ {I})`-dependent variety has no component whose coordinate set contains `I` (`I` is maximal in `𝒟`), so it
contributes nothing to `fsum`. -/
lemma fsum_V' (x : G₀) (c : Fin r → ZMod p) (w : ∀ i, G i) : fsum d.I (d.V' x) c w = 0 := by
  refine fsum_eq_zero_of _ _ _ fun l hl => ?_
  have h := d.V'_dep x l
  rw [Finset.mem_erase] at h
  exact h.1 (d.I_max _ h.2 hl)

lemma exists_leafC (x : G₀) (c : Fin m → ZMod p) :
    ∃ e : Enum p m r, ∀ w, fsum d.I (d.Cvar x) c w = d.gaR e w := by
  obtain ⟨e, he⟩ := exists_enum (d.A x) (d.A_card x) c
  refine ⟨e, fun w => ?_⟩
  unfold Cvar
  rw [fsum_pad]
  exact he (fun i => if d.I ⊆ d.Jγ i then d.γ i w else 0)

lemma exists_leafL (x : G₀) (c : Fin m → ZMod p) :
    ∃ e : Enum p m r, ∀ w, fsum d.I (d.Lvar x) c w = d.thR e x w := by
  obtain ⟨e, he⟩ := exists_enum (d.B x) (d.B_card x) c
  refine ⟨e, fun w => ?_⟩
  unfold Lvar
  rw [fsum_pad]
  exact he (fun i => if d.I ⊆ d.Iθ i then d.θ i x w else 0)

/-- The four points `x + a, x, y + a, y` of the quadruple. -/
def xs (a x y : G₀) : Fin 4 → G₀ := ![x + a, x, y + a, y]

lemma fsum_zero_coef {n : ℕ} (β : MixedLinearMap p G n) (w : ∀ i, G i) :
    fsum d.I β (0 : Fin n → ZMod p) w = 0 := by
  simp [fsum]

/-- The class of the functions `∑_{u,s} (fsum C_{x_s} (c^γ_{u,s}) + fsum L_{x_s} (c^θ_{u,s}))` evaluated at the points
`w` with the coordinate `κ` replaced by `zz u` (the combination of `θ̃'`, `γ̃'` of [Mil26] L1554). -/
def Cls (κ : Fin k) (zz : Fin 2 → G κ) (xs : Fin 4 → G₀) (F : (∀ i, G i) → ZMod p) : Prop :=
  ∃ cγ cθ : Fin 2 → Fin 4 → Fin m → ZMod p, ∀ w, F w = ∑ u, ∑ s,
    (fsum d.I (d.Cvar (xs s)) (cγ u s) (pw κ (zz u) w) + fsum d.I (d.Lvar (xs s)) (cθ u s) (pw κ (zz u) w))

variable {d}

lemma Cls.add {κ : Fin k} {zz : Fin 2 → G κ} {xs : Fin 4 → G₀} {F F' : (∀ i, G i) → ZMod p}
    (hF : d.Cls κ zz xs F) (hF' : d.Cls κ zz xs F') : d.Cls κ zz xs (fun w => F w + F' w) := by
  obtain ⟨c1, c2, h⟩ := hF
  obtain ⟨c1', c2', h'⟩ := hF'
  refine ⟨c1 + c1', c2 + c2', fun w => ?_⟩
  simp only [h w, h' w, Pi.add_apply, fsum_add_coef, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  ring

lemma Cls.zero {κ : Fin k} {zz : Fin 2 → G κ} {xs : Fin 4 → G₀} : d.Cls κ zz xs (fun _ => 0) :=
  ⟨0, 0, fun w => by simp [fsum_zero_coef]⟩

lemma Cls.leafC {κ : Fin k} {zz : Fin 2 → G κ} {xs : Fin 4 → G₀} (u : Fin 2) (s : Fin 4) (c : Fin m → ZMod p) :
    d.Cls κ zz xs (fun w => fsum d.I (d.Cvar (xs s)) c (pw κ (zz u) w)) := by
  refine ⟨fun u' s' => if u' = u ∧ s' = s then c else 0, 0, fun w => ?_⟩
  rw [Finset.sum_eq_single u, Finset.sum_eq_single s]
  · simp [fsum_zero_coef]
  · intro s' _ hs'
    simp [hs', fsum_zero_coef]
  · simp
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp [hu', fsum_zero_coef]
  · simp

lemma Cls.leafL {κ : Fin k} {zz : Fin 2 → G κ} {xs : Fin 4 → G₀} (u : Fin 2) (s : Fin 4) (c : Fin m → ZMod p) :
    d.Cls κ zz xs (fun w => fsum d.I (d.Lvar (xs s)) c (pw κ (zz u) w)) := by
  refine ⟨0, fun u' s' => if u' = u ∧ s' = s then c else 0, fun w => ?_⟩
  rw [Finset.sum_eq_single u, Finset.sum_eq_single s]
  · simp [fsum_zero_coef]
  · intro s' _ hs'
    simp [hs', fsum_zero_coef]
  · simp
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp [hu', fsum_zero_coef]
  · simp

variable (d)

/-- The part of a linear combination of the components of the slices of `D_{a,x} ∩ D_{a,y}` on the components whose
coordinate set contains `I` is of the class `Cls` (the components of `V'` do not contribute: `fsum_V'`). -/
lemma cls_dslice (a x y : G₀) (κ : Fin k) (hκ : κ ∉ d.I) (z z' : G κ)
    (c : Fin ((DN m r + DN m r) + (DN m r + DN m r)) → ZMod p) :
    d.Cls κ ![z, z'] (xs a x y) (fun w => fsum d.I (d.Dslice a x y κ z z') c w) := by
  simp only [Dslice, Dpair, Dvar, fsum_append, fsum_slice d.I _ κ hκ, fsum_V', add_zero]
  exact Cls.add (Cls.add (Cls.add (Cls.add (Cls.leafC 0 0 _) (Cls.leafC 0 1 _))
    (Cls.add (Cls.leafL 0 0 _) (Cls.leafL 0 1 _))) (Cls.add (Cls.add (Cls.leafC 0 2 _) (Cls.leafC 0 3 _))
    (Cls.add (Cls.leafL 0 2 _) (Cls.leafL 0 3 _)))) (Cls.add (Cls.add (Cls.add (Cls.leafC 1 0 _)
    (Cls.leafC 1 1 _)) (Cls.add (Cls.leafL 1 0 _) (Cls.leafL 1 1 _))) (Cls.add (Cls.add (Cls.leafC 1 2 _)
    (Cls.leafC 1 3 _)) (Cls.add (Cls.leafL 1 2 _) (Cls.leafL 1 3 _))))

/-- The data of an enumeration for each of the `2 · 4` pairs (level `u ∈ {z, z'}`, slot `s ∈ {x+a, x, y+a, y}`), for the
`γ`-terms and for the `θ`-terms: `((m + 1) p)^{16 r}` possibilities. -/
abbrev _root_.RestrictedAPInverse.Mil26F.Dat (p m r : ℕ) :=
  (Fin 2 → Fin 4 → Enum p m r) × (Fin 2 → Fin 4 → Enum p m r)

lemma card_dat (p m r : ℕ) [NeZero p] : Fintype.card (Dat p m r) = ((m + 1) * p) ^ (16 * r) := by
  have h : Fintype.card (Fin 2 → Fin 4 → Enum p m r) = (((m + 1) * p) ^ r) ^ (4 * 2) := by
    rw [Fintype.card_fun, Fintype.card_fun, card_enum]
    simp only [Fintype.card_fin, ← pow_mul, mul_assoc]
  rw [Fintype.card_prod, h, ← pow_add, ← pow_mul]
  ring_nf

variable {d}

/-- The form `Γ` (independent of `(a, x, y)`) of [Mil26] L1556-L1559. -/
def Gf (dat : Dat p m r) (κ : Fin k) (zz : Fin 2 → G κ) (w : ∀ i, G i) : ZMod p :=
  ∑ u, ∑ s, d.gaR (dat.1 u s) (pw κ (zz u) w)

/-- The form `T_a` of [Mil26] L1556-L1559 (the `θ̃'`-terms of the slots `x + a` and `y + a`, at `θ_i(x + a) = θ_i(x) +
θ_i(a)`). -/
def Tf (dat : Dat p m r) (κ : Fin k) (zz : Fin 2 → G κ) (a : G₀) (w : ∀ i, G i) : ZMod p :=
  ∑ u, (d.thR (dat.2 u 0) a (pw κ (zz u) w) + d.thR (dat.2 u 2) a (pw κ (zz u) w))

/-- The form `T'_x` (the `θ̃'`-terms of the slots `x + a` and `x`). -/
def Tf' (dat : Dat p m r) (κ : Fin k) (zz : Fin 2 → G κ) (x : G₀) (w : ∀ i, G i) : ZMod p :=
  ∑ u, (d.thR (dat.2 u 0) x (pw κ (zz u) w) + d.thR (dat.2 u 1) x (pw κ (zz u) w))

/-- The form `T''_y` (the `θ̃'`-terms of the slots `y + a` and `y`). -/
def Tf'' (dat : Dat p m r) (κ : Fin k) (zz : Fin 2 → G κ) (y : G₀) (w : ∀ i, G i) : ZMod p :=
  ∑ u, (d.thR (dat.2 u 2) y (pw κ (zz u) w) + d.thR (dat.2 u 3) y (pw κ (zz u) w))

/-- The form `N = M + T_a + T'_x + T''_y + Γ` of the proof ([Mil26] L1556-L1559). -/
def Nform (d : MLBogData p k m r G₀ G) (μ μ' ν ν' : Fin r → ZMod p) (dat : Dat p m r) (κ : Fin k)
    (zz : Fin 2 → G κ) (a x y : G₀) (w : ∀ i, G i) : ZMod p :=
  d.Mform μ μ' ν ν' a x y w + Tf (d := d) dat κ zz a w + Tf' (d := d) dat κ zz x w +
    Tf'' (d := d) dat κ zz y w + Gf (d := d) dat κ zz w

lemma Tf_add (dat : Dat p m r) (κ : Fin k) (zz : Fin 2 → G κ) (a a' : G₀) (w : ∀ i, G i) :
    Tf (d := d) dat κ zz (a + a') w = Tf (d := d) dat κ zz a w + Tf (d := d) dat κ zz a' w := by
  simp only [Tf, thR_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

lemma Tf'_add (dat : Dat p m r) (κ : Fin k) (zz : Fin 2 → G κ) (a a' : G₀) (w : ∀ i, G i) :
    Tf' (d := d) dat κ zz (a + a') w = Tf' (d := d) dat κ zz a w + Tf' (d := d) dat κ zz a' w := by
  simp only [Tf', thR_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

lemma Tf''_add (dat : Dat p m r) (κ : Fin k) (zz : Fin 2 → G κ) (a a' : G₀) (w : ∀ i, G i) :
    Tf'' (d := d) dat κ zz (a + a') w = Tf'' (d := d) dat κ zz a w + Tf'' (d := d) dat κ zz a' w := by
  simp only [Tf'', thR_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

lemma addOnI_Gf (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ) :
    AddOnI d.I (fun w => Gf (d := d) dat κ zz w) :=
  AddOnI.sum _ _ fun u _ => AddOnI.sum _ _ fun _ _ => (addOnI_gaR d _).pw hκ (zz u)

lemma addOnI_Tf (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ) (a : G₀) :
    AddOnI d.I (fun w => Tf (d := d) dat κ zz a w) :=
  AddOnI.sum _ _ fun u _ => AddOnI.add ((addOnI_thR d _ _).pw hκ (zz u)) ((addOnI_thR d _ _).pw hκ (zz u))

lemma addOnI_Tf' (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ) (a : G₀) :
    AddOnI d.I (fun w => Tf' (d := d) dat κ zz a w) :=
  AddOnI.sum _ _ fun u _ => AddOnI.add ((addOnI_thR d _ _).pw hκ (zz u)) ((addOnI_thR d _ _).pw hκ (zz u))

lemma addOnI_Tf'' (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ) (a : G₀) :
    AddOnI d.I (fun w => Tf'' (d := d) dat κ zz a w) :=
  AddOnI.sum _ _ fun u _ => AddOnI.add ((addOnI_thR d _ _).pw hκ (zz u)) ((addOnI_thR d _ _).pw hκ (zz u))

lemma addOnI_comb (x : G₀) (μ : Fin r → ZMod p) : AddOnI d.I (comb (d.α x) μ) := by
  have : comb (d.α x) μ = fun w => ∑ l ∈ Finset.univ, μ l * d.α x l w := by
    funext w
    simp [comb, combLin]
  rw [this]
  exact AddOnI.sum _ _ fun l _ => (AddOnI.of_isFormOn subset_rfl (d.α_form x l)).const_mul _

lemma addOnI_Mform (μ μ' ν ν' : Fin r → ZMod p) (a x y : G₀) : AddOnI d.I (d.Mform μ μ' ν ν' a x y) := by
  unfold Mform
  exact AddOnI.add (AddOnI.add (AddOnI.add (addOnI_comb _ _) (addOnI_comb _ _)) (addOnI_comb _ _)) (addOnI_comb _ _)

lemma addOnI_Nform (μ μ' ν ν' : Fin r → ZMod p) (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I)
    (zz : Fin 2 → G κ) (a x y : G₀) : AddOnI d.I (fun w => Nform d μ μ' ν ν' dat κ zz a x y w) :=
  AddOnI.add (AddOnI.add (AddOnI.add (AddOnI.add (addOnI_Mform μ μ' ν ν' a x y) (addOnI_Tf dat hκ zz a))
    (addOnI_Tf' dat hκ zz x)) (addOnI_Tf'' dat hκ zz y)) (addOnI_Gf dat hκ zz)

/-- Realization: a function of the class `Cls` is `T_a + T'_x + T''_y + Γ` for some data. -/
lemma Cls.realize {κ : Fin k} {zz : Fin 2 → G κ} (a x y : G₀) {F : (∀ i, G i) → ZMod p}
    (hF : d.Cls κ zz (xs a x y) F) :
    ∃ dat : Dat p m r, ∀ w, F w = Tf (d := d) dat κ zz a w + Tf' (d := d) dat κ zz x w +
      Tf'' (d := d) dat κ zz y w + Gf (d := d) dat κ zz w := by
  obtain ⟨cγ, cθ, h⟩ := hF
  choose EC hEC using d.exists_leafC
  choose EL hEL using d.exists_leafL
  refine ⟨(fun u s => EC (xs a x y s) (cγ u s), fun u s => EL (xs a x y s) (cθ u s)), fun w => ?_⟩
  rw [h w]
  simp only [hEC, hEL, Tf, Tf', Tf'', Gf, xs, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, thR_add]
  ring

section Pair

variable [∀ i, Fintype (G i)]

/-- **The per-pair step of the (ii) case** ([Mil26] L1547-L1556): if `M = μ·α_{x+a} + μ'·α_x + ν·α_{y+a} + ν'·α_y` is not
`η`-quasirandom with respect to the slices `(D_{a,x} ∩ D_{a,y})_{z} ∩ (D_{a,x} ∩ D_{a,y})_{z'}` in the direction
`κ ∉ I`, then, for some enumeration data `dat` (at most `((m+1)p)^{16 r}` of them), the form
`N = M + T_a + T'_x + T''_y + Γ` (`θ̃'`, `γ̃'` and `M`) satisfies `η^{2^{|I|}} ≤ 𝔼_t ‖bias N_t‖` (Gowers-Cauchy-Schwarz
removal of the parts of `θ̃`, `γ̃`, `ψ` missing a coordinate of `I`, `gcs_removal_avg`). -/
theorem per_pair (η : ℝ) (hη : 0 ≤ η) (a x y : G₀) (κ : Fin k) (hκ : κ ∉ d.I) (z z' : G κ)
    (μ μ' ν ν' : Fin r → ZMod p)
    (hbad : ¬ IsQuasirandomWrt p η (d.Mform μ μ' ν ν' a x y) (d.Dslice a x y κ z z')) :
    ∃ dat : Dat p m r, η ^ 2 ^ d.I.card ≤ 𝔼 t : ∀ i, G i,
      ‖bias p (fun u : ∀ i : d.I, G i => Nform d μ μ' ν ν' dat κ ![z, z'] a x y (sliceI d.I t u))‖ := by
  unfold IsQuasirandomWrt at hbad
  push Not at hbad
  obtain ⟨c, hc⟩ := hbad
  obtain ⟨dat, hdat⟩ := Cls.realize a x y (cls_dslice d a x y κ hκ z z' c)
  obtain ⟨R, j, hj, hR, hrs⟩ := rsum_decomp d.I (d.Dslice a x y κ z z') c
  set f : (∀ i, G i) → ZMod p := fun w =>
    d.Mform μ μ' ν ν' a x y w + ∑ l, c l * (d.Dslice a x y κ z z').comp l w with hf
  have hfN : ∀ w, f w = Nform d μ μ' ν ν' dat κ ![z, z'] a x y w + ∑ l ∈ Finset.univ, R l w := by
    intro w
    simp only [hf, sum_eq_fsum_add_rsum d.I, hdat w, hrs w, Nform]
    ring
  refine ⟨dat, ?_⟩
  refine gcs_removal_avg d.I (fun w => Nform d μ μ' ν ν' dat κ ![z, z'] a x y w)
    (addOnI_Nform μ μ' ν ν' dat hκ _ a x y) Finset.univ R j hj hR f hfN η hη ?_
  exact hc.trans (norm_expect_le_expect_slice d.I f)

end Pair

end MLBogData

end RestrictedAPInverse.Mil26F
