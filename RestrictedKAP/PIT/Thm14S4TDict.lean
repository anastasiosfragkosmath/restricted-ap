module

public import RestrictedKAP.PIT.Thm14S2
public import RestrictedKAP.PIT.Thm14S4Compress

/-!
# (S4), the tensor dictionary: the `BoxSys` of tensor boxes and the compression of one cut

This file instantiates the abstract compression `Thm14.S4.compression_decomp` for a balanced cut
`AB | CD` of four slots (no `sorry`).

* `P = A ⊗ B`, `Q = C ⊗ D`; a bilinear form `q` on `A × B` is the functional `lf q` on `A ⊗ B`,
  a 4-linear form `T` is the bilinear form `bil4 T` on `P × Q`.
* `tsys Y : BoxSys`: boxes are four-slot boxes `N` (`Box4`), `PB N = N₁ ⊗ N₂` (`tspan`),
  `QB N = N₃ ⊗ N₄`, `cost N = cd4 Y N` (the codimension of `N ∩ Y` in `Y`).
* `annT 𝒟 ≤ A ⊗ B`: the annihilator of a space `𝒟` of bilinear forms.
* `decomp_of_vanish` (the dictionary, step 2 of the docstring of `Thm14S4.lean`): a bilinear form
  on `P × Q` vanishing on `(PB N ∩ ann 𝒟) × (QB N ∩ ann 𝒟')` is, on `N`,
  an element of `𝒟 ⊗ W_{CD} + W_{AB} ⊗ 𝒟'`.
* `cut_compress`: **the compression of one cut in tensor language.**  A table of cut components
  `C_h = ∑_{i < R} A_h^i ⊗ B_h^i` whose triangles are, on boxes of cost `≤ t`, in
  `𝒬 ⊗ W_{CD} + W_{AB} ⊗ 𝒬'`; then after `n` anchors `l ⊆ K` every `C_h` (`h ∈ K`) is, on a box
  of cost `≤ budget p t n`, a sum of `k ≤ r` products plus an element of
  `(𝒬 + span A_a) ⊗ W_{CD} + W_{AB} ⊗ (𝒬' + span B_a)` (`a ∈ l`), `(2p - 1)^n r ≤ p^n R`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators TensorProduct

namespace RestrictedKAP.PIT.Thm14.S4T
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three
  RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4

section Dict

variable {F : Type} [Field F]
  {A B C D : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup D] [Module F D] [FiniteDimensional F D]

/-- The functional on `A ⊗ B` of a bilinear form (linear in the form). -/
def lf : Bil F A B →ₗ[F] (A ⊗[F] B →ₗ[F] F) where
  toFun q := TensorProduct.lift q
  map_add' q q' := TensorProduct.ext' fun a b => by simp
  map_smul' r q := TensorProduct.ext' fun a b => by simp

@[simp] theorem lf_tmul (q : Bil F A B) (a : A) (b : B) : lf q (a ⊗ₜ[F] b) = q a b := by
  simp [lf]

/-- The bilinear form of a functional on `A ⊗ B` (linear in the functional). -/
def cur : (A ⊗[F] B →ₗ[F] F) →ₗ[F] Bil F A B where
  toFun φ := (TensorProduct.mk F A B).compr₂ φ
  map_add' φ φ' := by ext a b; simp
  map_smul' r φ := by ext a b; simp

@[simp] theorem cur_apply (φ : A ⊗[F] B →ₗ[F] F) (a : A) (b : B) : cur φ a b = φ (a ⊗ₜ[F] b) := by
  simp [cur]

@[simp] theorem lf_cur (φ : A ⊗[F] B →ₗ[F] F) : lf (cur φ) = φ :=
  TensorProduct.ext' fun a b => by simp

@[simp] theorem cur_lf (q : Bil F A B) : cur (lf q) = q := by
  ext a b; simp

/-- The tensor box `N₁ ⊗ N₂ ≤ A ⊗ B`. -/
def tspan (N1 : Submodule F A) (N2 : Submodule F B) : Submodule F (A ⊗[F] B) :=
  Submodule.span F {z | ∃ a ∈ N1, ∃ b ∈ N2, z = a ⊗ₜ[F] b}

theorem tmul_mem_tspan {N1 : Submodule F A} {N2 : Submodule F B} {a : A} {b : B} (ha : a ∈ N1)
    (hb : b ∈ N2) : a ⊗ₜ[F] b ∈ tspan N1 N2 :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem tspan_mono {N1 K1 : Submodule F A} {N2 K2 : Submodule F B} (h1 : N1 ≤ K1) (h2 : N2 ≤ K2) :
    tspan N1 N2 ≤ tspan K1 K2 :=
  Submodule.span_mono fun z ⟨a, ha, b, hb, e⟩ => ⟨a, h1 ha, b, h2 hb, e⟩

/-- The annihilator in `A ⊗ B` of a space of bilinear forms. -/
def annT (𝒟 : Submodule F (Bil F A B)) : Submodule F (A ⊗[F] B) where
  carrier := {x | ∀ q ∈ 𝒟, lf q x = 0}
  add_mem' := fun {x y} hx hy q hq => by simp [hx q hq, hy q hq]
  zero_mem' := fun q _ => by simp
  smul_mem' := fun r x hx q hq => by simp [hx q hq]

theorem mem_annT {𝒟 : Submodule F (Bil F A B)} {x : A ⊗[F] B} :
    x ∈ annT 𝒟 ↔ ∀ q ∈ 𝒟, lf q x = 0 := Iff.rfl

theorem annT_anti {𝒟 𝒟' : Submodule F (Bil F A B)} (h : 𝒟 ≤ 𝒟') : annT 𝒟' ≤ annT 𝒟 :=
  fun x hx q hq => hx q (h hq)

/-- A bilinear form on `P × Q` vanishing on the pure tensors of a box vanishes on the tensor
box. -/
theorem vanish_tspan (G : A ⊗[F] B →ₗ[F] C ⊗[F] D →ₗ[F] F) {N1 : Submodule F A}
    {N2 : Submodule F B} {N3 : Submodule F C} {N4 : Submodule F D}
    (h : ∀ a ∈ N1, ∀ b ∈ N2, ∀ c ∈ N3, ∀ d ∈ N4, G (a ⊗ₜ[F] b) (c ⊗ₜ[F] d) = 0) :
    ∀ x ∈ tspan N1 N2, ∀ y ∈ tspan N3 N4, G x y = 0 := by
  intro x hx y hy
  have h1 : tspan N1 N2 ≤ LinearMap.ker (G.flip y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h2 : tspan N3 N4 ≤ LinearMap.ker (G (a ⊗ₜ[F] b)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, d, hd, rfl⟩
      exact LinearMap.mem_ker.2 (h a ha b hb c hc d hd)
    have := LinearMap.mem_ker.1 (h2 hy)
    exact LinearMap.mem_ker.2 (by simpa using this)
  have := LinearMap.mem_ker.1 (h1 hx)
  simpa using this

/-- The bilinear form on `(A ⊗ B) × (C ⊗ D)` of a 4-linear form. -/
def bil4 (T : Ten F A B C D) : A ⊗[F] B →ₗ[F] C ⊗[F] D →ₗ[F] F :=
  TensorProduct.lift (T.compr₂ lf)

@[simp] theorem bil4_tmul (T : Ten F A B C D) (a : A) (b : B) (c : C) (d : D) :
    bil4 T (a ⊗ₜ[F] b) (c ⊗ₜ[F] d) = T a b c d := by
  simp [bil4]

theorem bil4_tmul_left (T : Ten F A B C D) (a : A) (b : B) :
    bil4 T (a ⊗ₜ[F] b) = lf (T a b) :=
  TensorProduct.ext' fun c d => by simp

theorem bil4_tr_tmul_right (τ : Ten F C D A B) (c : C) (d : D) :
    (bil4 (tr τ)).flip (c ⊗ₜ[F] d) = lf (τ c d) :=
  TensorProduct.ext' fun a b => by simp

/-- `𝒬 ⊗ W_{CD}` vanishes on `ann 𝒬 × Q`. -/
theorem bil4_tr_ann {𝒬 : Submodule F (Bil F A B)} (τ : Ten F C D A B) (hτ : ∀ c d, τ c d ∈ 𝒬)
    {x : A ⊗[F] B} (hx : x ∈ annT 𝒬) (y : C ⊗[F] D) : bil4 (tr τ) x y = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul c d =>
    have := LinearMap.congr_fun (bil4_tr_tmul_right τ c d) x
    rw [LinearMap.flip_apply] at this
    rw [this]
    exact hx _ (hτ c d)
  | add y y' h h' => rw [map_add, h, h', add_zero]

/-- `W_{AB} ⊗ 𝒬'` vanishes on `P × ann 𝒬'`. -/
theorem bil4_ann {𝒬' : Submodule F (Bil F C D)} (σ : Ten F A B C D) (hσ : ∀ a b, σ a b ∈ 𝒬')
    (x : A ⊗[F] B) {y : C ⊗[F] D} (hy : y ∈ annT 𝒬') : bil4 σ x y = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [bil4_tmul_left]
    exact hy _ (hσ a b)
  | add x x' h h' => rw [map_add, LinearMap.add_apply, h, h', add_zero]

/-- The system of tensor boxes of a cut `AB | CD`: boxes are four-slot boxes, the cost is the
codimension in `Y`. -/
def tsys (Y : Box4 F A B C D) : BoxSys F (A ⊗[F] B) (C ⊗[F] D) where
  β := Box4 F A B C D
  PB N := tspan N.s1 N.s2
  QB N := tspan N.s3 N.s4
  cost N := cd4 Y N
  top := Y
  cost_top := cd4_self Y
  inf M N := ⟨M.s1 ⊓ N.s1, M.s2 ⊓ N.s2, M.s3 ⊓ N.s3, M.s4 ⊓ N.s4⟩
  inf_P M N := le_inf (tspan_mono inf_le_left inf_le_left) (tspan_mono inf_le_right inf_le_right)
  inf_Q M N := le_inf (tspan_mono inf_le_left inf_le_left) (tspan_mono inf_le_right inf_le_right)
  cost_inf M N := by
    have h1 := cdim_inf_le Y.s1 M.s1 N.s1
    have h2 := cdim_inf_le Y.s2 M.s2 N.s2
    have h3 := cdim_inf_le Y.s3 M.s3 N.s3
    have h4 := cdim_inf_le Y.s4 M.s4 N.s4
    show cdim Y.s1 (M.s1 ⊓ N.s1) + cdim Y.s2 (M.s2 ⊓ N.s2) + cdim Y.s3 (M.s3 ⊓ N.s3) +
      cdim Y.s4 (M.s4 ⊓ N.s4) ≤ cd4 Y M + cd4 Y N
    unfold cd4
    omega

/-- **Duality**: a functional on `A ⊗ B` vanishing on `(N₁ ⊗ N₂) ∩ ann 𝒟` is in
`𝒟 + (forms vanishing on N₁ × N₂)`. -/
theorem cur_mem_of_vanish (𝒟 : Submodule F (Bil F A B)) (N1 : Submodule F A)
    (N2 : Submodule F B) (φ : A ⊗[F] B →ₗ[F] F)
    (h : ∀ x ∈ tspan N1 N2 ⊓ annT 𝒟, φ x = 0) : cur φ ∈ 𝒟 ⊔ van N1 N2 := by
  set Φ : Subspace F (Module.Dual F (A ⊗[F] B)) := 𝒟.map lf with hΦ
  have e : annT 𝒟 = Φ.dualCoannihilator := by
    ext x
    rw [Submodule.mem_dualCoannihilator, mem_annT]
    constructor
    · rintro hx _ ⟨q, hq, rfl⟩
      exact hx q hq
    · intro hx q hq
      exact hx _ (Submodule.mem_map_of_mem hq)
  have hφ : φ ∈ (tspan N1 N2 ⊓ Φ.dualCoannihilator).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    exact h w (by rwa [e])
  rw [Subspace.dualAnnihilator_inf_eq, Subspace.dualCoannihilator_dualAnnihilator_eq] at hφ
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hφ
  obtain ⟨d, hd, rfl⟩ := hv
  rw [map_add, cur_lf, add_comm]
  refine Submodule.add_mem _ (Submodule.mem_sup_left hd) (Submodule.mem_sup_right ?_)
  intro a ha b hb
  rw [cur_apply]
  exact (Submodule.mem_dualAnnihilator u).1 hu _ (tmul_mem_tspan ha hb)

/-- A linear splitting of `D + V` along `D`. -/
theorem exists_split {E : Type} [AddCommGroup E] [Module F E] (D V : Submodule F E) :
    ∃ f : E →ₗ[F] E, (∀ q, f q ∈ D) ∧ ∀ q ∈ D ⊔ V, q - f q ∈ V := by
  obtain ⟨r, hr⟩ := exists_pinv (V.mkQ ∘ₗ D.subtype)
  refine ⟨D.subtype ∘ₗ r ∘ₗ V.mkQ, fun q => (r (V.mkQ q)).2, fun q hq => ?_⟩
  obtain ⟨d, hd, v, hv, rfl⟩ := Submodule.mem_sup.1 hq
  have h1 : V.mkQ (d + v) = (V.mkQ ∘ₗ D.subtype) ⟨d, hd⟩ := by
    simp [(Submodule.Quotient.mk_eq_zero V).2 hv]
  have h2 := hr ⟨d, hd⟩
  refine (Submodule.Quotient.mk_eq_zero V).1 ?_
  show V.mkQ (d + v - (D.subtype ∘ₗ r ∘ₗ V.mkQ) (d + v)) = 0
  rw [map_sub]
  simp only [LinearMap.comp_apply] at h1 h2 ⊢
  rw [h1, h2, sub_self]

/-- A linear projection onto a subspace. -/
theorem exists_proj' {E : Type} [AddCommGroup E] [Module F E] (V : Submodule F E) :
    ∃ π : E →ₗ[F] E, (∀ x, π x ∈ V) ∧ ∀ x ∈ V, π x = x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective V.subtype (Submodule.ker_subtype V)
  refine ⟨V.subtype ∘ₗ g, fun x => (g x).2, fun x hx => ?_⟩
  have := congrArg (fun f => (f ⟨x, hx⟩ : E)) hg
  simpa using this

/-- **The dictionary**: a bilinear form on `(A ⊗ B) × (C ⊗ D)` vanishing on
`((N₁ ⊗ N₂) ∩ ann 𝒟) × ((N₃ ⊗ N₄) ∩ ann 𝒟')` is, on the box `N`, an element of
`𝒟 ⊗ W_{CD} + W_{AB} ⊗ 𝒟'`. -/
theorem decomp_of_vanish (Δ : A ⊗[F] B →ₗ[F] C ⊗[F] D →ₗ[F] F) (N1 : Submodule F A)
    (N2 : Submodule F B) (N3 : Submodule F C) (N4 : Submodule F D)
    (𝒟 : Submodule F (Bil F A B)) (𝒟' : Submodule F (Bil F C D))
    (h : ∀ x ∈ tspan N1 N2 ⊓ annT 𝒟, ∀ y ∈ tspan N3 N4 ⊓ annT 𝒟', Δ x y = 0) :
    ∃ (τ : Ten F C D A B) (σ : Ten F A B C D), (∀ c d, τ c d ∈ 𝒟) ∧ (∀ a b, σ a b ∈ 𝒟') ∧
      ∀ a ∈ N1, ∀ b ∈ N2, ∀ c ∈ N3, ∀ d ∈ N4,
        Δ (a ⊗ₜ[F] b) (c ⊗ₜ[F] d) = τ c d a b + σ a b c d := by
  obtain ⟨π, hπ, hπ'⟩ := exists_proj' (tspan N1 N2 ⊓ annT 𝒟)
  obtain ⟨ϖ, hϖ, hϖ'⟩ := exists_proj' (tspan N3 N4 ⊓ annT 𝒟')
  obtain ⟨f, hf, hf'⟩ := exists_split 𝒟 (van N1 N2)
  obtain ⟨g, hg, hg'⟩ := exists_split 𝒟' (van N3 N4)
  let G1 : A ⊗[F] B →ₗ[F] C ⊗[F] D →ₗ[F] F := Δ ∘ₗ (LinearMap.id - π)
  let G2 : A ⊗[F] B →ₗ[F] C ⊗[F] D →ₗ[F] F := (Δ ∘ₗ π).compl₂ (LinearMap.id - ϖ)
  have hG1 : ∀ y, cur (G1.flip y) ∈ 𝒟 ⊔ van N1 N2 := fun y =>
    cur_mem_of_vanish 𝒟 N1 N2 _ fun x hx => by
      simp [G1, hπ' x hx]
  have hG2 : ∀ x, cur (G2 x) ∈ 𝒟' ⊔ van N3 N4 := fun x =>
    cur_mem_of_vanish 𝒟' N3 N4 _ fun y hy => by
      simp [G2, hϖ' y hy]
  refine ⟨(TensorProduct.mk F C D).compr₂ (f ∘ₗ cur ∘ₗ G1.flip),
    (TensorProduct.mk F A B).compr₂ (g ∘ₗ cur ∘ₗ G2), fun c d => hf _, fun a b => hg _,
    fun a ha b hb c hc d hd => ?_⟩
  have e1 := hf' _ (hG1 (c ⊗ₜ[F] d)) a ha b hb
  have e2 := hg' _ (hG2 (a ⊗ₜ[F] b)) c hc d hd
  have e3 := h _ (hπ (a ⊗ₜ[F] b)) _ (hϖ (c ⊗ₜ[F] d))
  simp only [LinearMap.sub_apply, cur_apply, LinearMap.flip_apply, G1, G2, LinearMap.comp_apply,
    LinearMap.id_apply, LinearMap.compl₂_apply, map_sub] at e1 e2
  simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply]
  linear_combination e1 + e2 + e3

end Dict

/-! ### The compression of one cut -/

section Cut

variable {p : ℕ} [Fact p.Prime]
  {A B C D : Type} [AddCommGroup A] [Module (ZMod p) A] [FiniteDimensional (ZMod p) A]
  [AddCommGroup B] [Module (ZMod p) B] [FiniteDimensional (ZMod p) B]
  [AddCommGroup C] [Module (ZMod p) C] [FiniteDimensional (ZMod p) C]
  [AddCommGroup D] [Module (ZMod p) D] [FiniteDimensional (ZMod p) D]
  {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]

/-- The fixed space after adjoining the supports of the anchors of a list:
`𝒬 + span {A_a^i : a ∈ l}`. -/
def Dsp {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] {Λ : Type} {R : ℕ}
    (𝒬 : Submodule F E) (Af : Λ → Fin R → E) (l : List Λ) : Submodule F E :=
  𝒬 ⊔ Submodule.span F {q | ∃ a ∈ l, ∃ i, q = Af a i}

theorem Dsp_le {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] {Λ : Type} {R : ℕ}
    (𝒬 : Submodule F E) (Af : Λ → Fin R → E) (l : List Λ) : 𝒬 ≤ Dsp 𝒬 Af l := le_sup_left

/-- The dimension of the fixed space grows by at most `R` per anchor. -/
theorem finrank_span_anch {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {Λ : Type} {R : ℕ} (Af : Λ → Fin R → E) (l : List Λ) :
    finrank F (Submodule.span F {q | ∃ a ∈ l, ∃ i, q = Af a i}) ≤ l.length * R := by
  classical
  let v : Fin l.length × Fin R → E := fun x => Af (l.get x.1) x.2
  have hs : {q | ∃ a ∈ l, ∃ i, q = Af a i} = Set.range v := by
    ext q
    constructor
    · rintro ⟨a, ha, i, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
      exact ⟨(j, i), rfl⟩
    · rintro ⟨⟨j, i⟩, rfl⟩
      exact ⟨l.get j, List.get_mem l j, i, rfl⟩
  rw [hs]
  have := finrank_range_le_card (R := F) v
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  exact this

theorem annT_Dsp_le_anch {R : ℕ} (𝒬 : Submodule (ZMod p) (Bil (ZMod p) A B))
    (Af : Λ → Fin R → Bil (ZMod p) A B) (l : List Λ) :
    annT (Dsp 𝒬 Af l) ≤
      anch (annT 𝒬) (fun a => annT (Submodule.span (ZMod p) (Set.range (Af a)))) l := by
  induction l with
  | nil => exact annT_anti le_sup_left
  | cons a l ih =>
    refine le_inf ((annT_anti ?_).trans ih) (annT_anti ?_)
    · refine sup_le_sup_left (Submodule.span_mono ?_) _
      rintro q ⟨b, hb, i, e⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, i, e⟩
    · refine le_sup_of_le_right (Submodule.span_mono ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨a, List.mem_cons_self, i, rfl⟩

/-- **(S4), the compression of one cut `AB | CD`, tensor language.**  Let
`C_h = ∑_{i < R} A_h^i ⊗ B_h^i` be a table of cut components such that for `h, a ∈ K` the
triangle `C_{h+a} - C_h - C_a` is, on a box of cost `≤ t` (codimension in `Y`), an element of
`𝒬 ⊗ W_{CD} + W_{AB} ⊗ 𝒬'`.  Then for every `n` there are `n` anchors `l` in `K` and `r` with
`(2p - 1)^n r ≤ p^n R` such that every `C_h` (`h ∈ K`) is, on a box of cost `≤ budget p t n`,
a sum of `k ≤ r` products plus an element of
`(𝒬 + span A_l) ⊗ W_{CD} + W_{AB} ⊗ (𝒬' + span B_l)`. -/
theorem cut_compress (Y : Box4 (ZMod p) A B C D) (𝒬 : Submodule (ZMod p) (Bil (ZMod p) A B))
    (𝒬' : Submodule (ZMod p) (Bil (ZMod p) C D)) (K : Submodule (ZMod p) Λ) {R : ℕ}
    (Af : Λ → Fin R → Bil (ZMod p) A B) (Bf : Λ → Fin R → Bil (ZMod p) C D) (t : ℕ)
    (htri : ∀ h ∈ K, ∀ a ∈ K, ∃ N : Box4 (ZMod p) A B C D, cd4 Y N ≤ t ∧
      ∃ (τ : Ten (ZMod p) C D A B) (σ : Ten (ZMod p) A B C D), (∀ c d, τ c d ∈ 𝒬) ∧
        (∀ a b, σ a b ∈ 𝒬') ∧ ∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
          ∑ i, Af (h + a) i x1 x2 * Bf (h + a) i x3 x4 =
            ∑ i, Af h i x1 x2 * Bf h i x3 x4 + ∑ i, Af a i x1 x2 * Bf a i x3 x4 +
              τ x3 x4 x1 x2 + σ x1 x2 x3 x4) (n : ℕ) :
    ∃ l : List Λ, l.length = n ∧ (∀ a ∈ l, a ∈ K) ∧ ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R ∧
      ∀ h ∈ K, ∃ N : Box4 (ZMod p) A B C D, cd4 Y N ≤ budget p t n ∧ ∃ k : ℕ, k ≤ r ∧
        ∃ (A' : Fin k → Bil (ZMod p) A B) (B' : Fin k → Bil (ZMod p) C D)
          (τ : Ten (ZMod p) C D A B) (σ : Ten (ZMod p) A B C D),
          (∀ c d, τ c d ∈ Dsp 𝒬 Af l) ∧ (∀ a b, σ a b ∈ Dsp 𝒬' Bf l) ∧
          ∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
            ∑ i, Af h i x1 x2 * Bf h i x3 x4 =
              ∑ j, A' j x1 x2 * B' j x3 x4 + τ x3 x4 x1 x2 + σ x1 x2 x3 x4 := by
  classical
  let G : Λ → A ⊗[ZMod p] B →ₗ[ZMod p] C ⊗[ZMod p] D →ₗ[ZMod p] ZMod p := fun h =>
    ∑ i, (lf (Af h i)).smulRight (lf (Bf h i))
  have hG : ∀ h x y, G h x y = ∑ i, lf (Af h i) x * lf (Bf h i) y := fun h x y => by
    simp [G, LinearMap.sum_apply]
  obtain ⟨l, hl, hlK, r, hr, hrob⟩ := compression_decomp (tsys Y) G K (annT 𝒬) (annT 𝒬')
    (fun a => annT (Submodule.span (ZMod p) (Set.range (Af a))))
    (fun a => annT (Submodule.span (ZMod p) (Set.range (Bf a)))) t
    (fun a x hx y => by
      rw [hG]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hx _ (Submodule.subset_span ⟨i, rfl⟩), zero_mul])
    (fun a x y hy => by
      rw [hG]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hy _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero])
    (fun h hh a ha => by
      obtain ⟨N, hN, τ, σ, hτ, hσ, hrel⟩ := htri h hh a ha
      refine ⟨N, hN, fun x hx y hy => ?_⟩
      have hv := vanish_tspan (G (h + a) - G h - G a - bil4 (tr τ) - bil4 σ)
        (N1 := N.s1) (N2 := N.s2) (N3 := N.s3) (N4 := N.s4)
        (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
          have := hrel x1 h1 x2 h2 x3 h3 x4 h4
          simp only [LinearMap.sub_apply, hG, lf_tmul, bil4_tmul, tr_apply]
          linear_combination this) x hx.1 y hy.1
      have z1 := bil4_tr_ann τ hτ hx.2 y
      have z2 := bil4_ann σ hσ x hy.2
      simp only [LinearMap.sub_apply] at hv
      linear_combination hv + z1 + z2)
    (R := R) (fun h hh => ⟨fun i => lf (Af h i), fun i => lf (Bf h i), fun x y => hG h x y⟩) n
  refine ⟨l, hl, hlK, r, hr, fun h hh => ?_⟩
  obtain ⟨N, hN, k, hk, α, β, hd⟩ := hrob h hh
  obtain ⟨τ, σ, hτ, hσ, hdec⟩ := decomp_of_vanish (G h - ∑ j, (α j).smulRight (β j))
    N.s1 N.s2 N.s3 N.s4 (Dsp 𝒬 Af l) (Dsp 𝒬' Bf l) (fun x hx y hy => by
      have := hd x ⟨hx.1, annT_Dsp_le_anch 𝒬 Af l hx.2⟩ y ⟨hy.1, annT_Dsp_le_anch 𝒬' Bf l hy.2⟩
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [this, sub_self])
  refine ⟨N, hN, k, hk, fun j => cur (α j), fun j => cur (β j), τ, σ, hτ, hσ,
    fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_⟩
  have := hdec x1 h1 x2 h2 x3 h3 x4 h4
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, hG, lf_tmul] at this
  simp only [cur_apply]
  linear_combination this

end Cut

end RestrictedKAP.PIT.Thm14.S4T
