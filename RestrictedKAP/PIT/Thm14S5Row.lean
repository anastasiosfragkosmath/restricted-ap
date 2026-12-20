module

public import RestrictedKAP.PIT.Thm14S5

/-!
# (S5) at arity four: rows in the tensor language, and the algebra of binary-binary errors

Tensor-level vocabulary of §1 of `Thm14S5.lean`:

* `phi c θ`: the element `∑ Φτ^{st} + ∑ Φθ_v` of the fixed ideal with coefficients `c : Coef4`,
  `θ : Tern4`;  `CoefIn Φ c`, `triC`, `triT` (the coefficients of a triangle).
* `BB E k₂ k₃ k₄`: the 4-linear function `E` is a sum of `≤ k₂`, `≤ k₃`, `≤ k₄` binary-binary
  products on the cuts `12|34`, `13|24`, `14|23`; closed under sums, negation, composition with
  an endomorphism of the slot `1` (`BB.add`, `BB.neg`, `BB.comp1`), contains the families of
  products (`BB.cut2`, …).
* `Holds T c θ E N K X₀ 𝒰`: the row identity (ROW): `T = phi c θ + E` at the points of
  `N ⊓ X₀` whose `K`-pattern is in `𝒰`.
* `exists_expand`: a coefficient tensor with values in a space of dimension `≤ n` is a sum of
  `n` products;  `exists_shift0`: the shift endomorphism, vanishing on the kernel of `h`;
  `cdim_sup_le`: the cost of the splitting of the shifted slot inside a sub-box.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section LA

variable {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- **Shift endomorphism vanishing on `A`**: `M` maps into `B`, `x - M x ∈ A` on `A ⊔ B`, and
`M = 0` on `A`. -/
theorem exists_shift0 (A B : Submodule F E) :
    ∃ M : E →ₗ[F] E, (∀ x, M x ∈ B) ∧ (∀ x ∈ A ⊔ B, x - M x ∈ A) ∧ ∀ x ∈ A, M x = 0 := by
  obtain ⟨M, hM1, hM2⟩ := exists_shift A B
  obtain ⟨π, hπ1, hπ2⟩ : ∃ π : E →ₗ[F] E, (∀ x, π x ∈ A) ∧ ∀ x ∈ A, π x = x := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.subtype (Submodule.ker_subtype A)
    refine ⟨A.subtype ∘ₗ g, fun x => (g x).2, fun x hx => ?_⟩
    have := congrArg (fun f => (f ⟨x, hx⟩ : E)) hg
    simpa using this
  refine ⟨M ∘ₗ (LinearMap.id - π), fun x => hM1 _, fun x hx => ?_, fun x hx => ?_⟩
  · have hy : x - π x ∈ A ⊔ B := Submodule.sub_mem _ hx (Submodule.mem_sup_left (hπ1 x))
    have h := hM2 _ hy
    have e : x - (M ∘ₗ (LinearMap.id - π)) x = (x - π x - M (x - π x)) + π x := by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      abel
    rw [e]
    exact Submodule.add_mem _ h (hπ1 x)
  · simp [hπ2 x hx]

/-- The splitting `(A ⊓ V) ⊔ (B ⊓ V)` inside a subspace `V ≤ V₀` costs at most the splitting
inside `V₀` plus the codimension of `V`. -/
theorem cdim_sup_le (V₀ V A B : Submodule F E) (hV : V ≤ V₀) :
    cdim V ((A ⊓ V) ⊔ (B ⊓ V)) ≤ cdim V₀ ((A ⊓ V₀) ⊔ (B ⊓ V₀)) + cdim V₀ V := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ V) (B ⊓ V)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ V₀) (B ⊓ V₀)
  have h3 : finrank F ↥((A ⊓ V) ⊓ (B ⊓ V)) ≤ finrank F ↥((A ⊓ V₀) ⊓ (B ⊓ V₀)) :=
    Submodule.finrank_mono (inf_le_inf (inf_le_inf_left _ hV) (inf_le_inf_left _ hV))
  have a1 := cdim_add V A
  have a2 := cdim_add V B
  have a3 := cdim_add V₀ A
  have a4 := cdim_add V₀ B
  have m1 := cdim_mono_left hV A
  have m2 := cdim_mono_left hV B
  have a5 := cdim_add V₀ V
  rw [inf_eq_left.2 hV] at a5
  have e1 : ((A ⊓ V) ⊔ (B ⊓ V)) ⊓ V = (A ⊓ V) ⊔ (B ⊓ V) :=
    inf_eq_left.2 (sup_le inf_le_right inf_le_right)
  have e2 : ((A ⊓ V₀) ⊔ (B ⊓ V₀)) ⊓ V₀ = (A ⊓ V₀) ⊔ (B ⊓ V₀) :=
    inf_eq_left.2 (sup_le inf_le_right inf_le_right)
  have b1 := cdim_add V ((A ⊓ V) ⊔ (B ⊓ V))
  have b2 := cdim_add V₀ ((A ⊓ V₀) ⊔ (B ⊓ V₀))
  rw [e1] at b1
  rw [e2] at b2
  omega

end LA

section Expand

variable {F : Type} [Field F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [AddCommGroup P] [Module F P]

/-- A coefficient tensor with values in a space `D` of dimension `≤ n` is a sum of `n` products
`ψ_j(c, p) q_j(a, b)`. -/
theorem exists_expand (D : Submodule F (Bil F A B)) (n : ℕ) (hn : finrank F D ≤ n)
    (ρ : Ten F C P A B) (hρ : ∀ c p, ρ c p ∈ D) :
    ∃ (q : Fin n → Bil F A B) (ψ : Fin n → Bil F C P),
      ∀ c p a b, ρ c p a b = ∑ j, q j a b * ψ j c p := by
  classical
  let bs := Module.finBasis F D
  let s : (Fin n → F) →ₗ[F] D :=
    bs.equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft F F (Fin.castLE hn)
  have hs : Function.Surjective s := bs.equivFun.symm.surjective.comp
    (LinearMap.funLeft_surjective_of_injective F F _ (Fin.castLE_injective hn))
  obtain ⟨j, hj⟩ := LinearMap.exists_rightInverse_of_surjective s (LinearMap.range_eq_top.2 hs)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective D.subtype (Submodule.ker_subtype D)
  let e : (Fin n → F) →ₗ[F] Bil F A B := D.subtype ∘ₗ s
  let ℓ : Bil F A B →ₗ[F] (Fin n → F) := j ∘ₗ g
  have hel : ∀ v ∈ D, e (ℓ v) = v := by
    intro v hv
    have h1 : g v = ⟨v, hv⟩ := congrArg (fun f => f ⟨v, hv⟩) hg
    have h2 : s (j (g v)) = g v := congrArg (fun f => f (g v)) hj
    show ((s (j (g v)) : D) : Bil F A B) = v
    rw [h2, h1]
  refine ⟨fun k => e (fun i => if k = i then 1 else 0),
    fun k => ρ.compr₂ (LinearMap.proj k ∘ₗ ℓ), fun c p a b => ?_⟩
  have h := hel _ (hρ c p)
  rw [LinearMap.pi_apply_eq_sum_univ e (ℓ (ρ c p))] at h
  have h' := congrArg (fun f : Bil F A B => f a b) h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h'
  rw [← h']
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [LinearMap.compr₂_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply]
  ring

end Expand

section Rows

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The element of the fixed ideal with coefficients `c`, `θ`. -/
def phi (c : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (x1 : X1) (x2 : X2) (x3 : X3)
    (x4 : X4) : F :=
  (c.τ2 x3 x4 x1 x2 + c.σ34 x1 x2 x3 x4) + (c.τ3 x2 x4 x1 x3 + c.σ24 x1 x3 x2 x4) +
      (c.τ4 x2 x3 x1 x4 + c.σ23 x1 x4 x2 x3) +
    (θ.θ1 x1 x2 x3 x4 + θ.θ2 x2 x1 x3 x4 + θ.θ3 x3 x1 x2 x4 + θ.θ4 x4 x1 x2 x3)

/-- The coefficient tensors take their values in the binary spaces of the fixed list. -/
def CoefIn (Φ : Fixed4 F X1 X2 X3 X4) (c : Coef4 F X1 X2 X3 X4) : Prop :=
  (∀ a b, c.τ2 a b ∈ Φ.𝒬12) ∧ (∀ a b, c.τ3 a b ∈ Φ.𝒬13) ∧ (∀ a b, c.τ4 a b ∈ Φ.𝒬14) ∧
  (∀ a b, c.σ23 a b ∈ Φ.𝒬23) ∧ (∀ a b, c.σ24 a b ∈ Φ.𝒬24) ∧ (∀ a b, c.σ34 a b ∈ Φ.𝒬34)

/-- The coefficients of the triangle `h + a - b`. -/
def triC (ch ca cb : Coef4 F X1 X2 X3 X4) : Coef4 F X1 X2 X3 X4 :=
  ⟨ch.τ2 + ca.τ2 - cb.τ2, ch.τ3 + ca.τ3 - cb.τ3, ch.τ4 + ca.τ4 - cb.τ4,
    ch.σ23 + ca.σ23 - cb.σ23, ch.σ24 + ca.σ24 - cb.σ24, ch.σ34 + ca.σ34 - cb.σ34⟩

/-- The ternary coefficients of the triangle `h + a - b`. -/
def triT (θh θa θb : Tern4 F X1 X2 X3 X4) : Tern4 F X1 X2 X3 X4 :=
  ⟨θh.θ1 + θa.θ1 - θb.θ1, θh.θ2 + θa.θ2 - θb.θ2, θh.θ3 + θa.θ3 - θb.θ3,
    θh.θ4 + θa.θ4 - θb.θ4⟩

theorem phi_tri (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4) (x1 : X1)
    (x2 : X2) (x3 : X3) (x4 : X4) :
    phi (triC ch ca cb) (triT θh θa θb) x1 x2 x3 x4 =
      phi ch θh x1 x2 x3 x4 + phi ca θa x1 x2 x3 x4 - phi cb θb x1 x2 x3 x4 := by
  simp only [phi, triC, triT, LinearMap.add_apply, LinearMap.sub_apply]
  ring

theorem phi_sub1 (c : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (x1 z : X1) (x2 : X2)
    (x3 : X3) (x4 : X4) :
    phi c θ (x1 - z) x2 x3 x4 = phi c θ x1 x2 x3 x4 - phi c θ z x2 x3 x4 := by
  simp only [phi, map_sub, LinearMap.sub_apply]
  ring

/-- **Binary-binary errors**: `E` is a sum of at most `k₂`, `k₃`, `k₄` products on the cuts
`12|34`, `13|24`, `14|23`. -/
def BB (E : X1 → X2 → X3 → X4 → F) (k2 k3 k4 : ℕ) : Prop :=
  ∃ (I2 I3 I4 : Type) (_ : Fintype I2) (_ : Fintype I3) (_ : Fintype I4)
    (A2 : I2 → Bil F X1 X2) (B2 : I2 → Bil F X3 X4) (A3 : I3 → Bil F X1 X3)
    (B3 : I3 → Bil F X2 X4) (A4 : I4 → Bil F X1 X4) (B4 : I4 → Bil F X2 X3),
    Fintype.card I2 ≤ k2 ∧ Fintype.card I3 ≤ k3 ∧ Fintype.card I4 ≤ k4 ∧
    ∀ x1 x2 x3 x4, E x1 x2 x3 x4 = ∑ e, A2 e x1 x2 * B2 e x3 x4 +
      ∑ e, A3 e x1 x3 * B3 e x2 x4 + ∑ e, A4 e x1 x4 * B4 e x2 x3

theorem BB.mono {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 l2 l3 l4 : ℕ} (h : BB E k2 k3 k4)
    (h2 : k2 ≤ l2) (h3 : k3 ≤ l3) (h4 : k4 ≤ l4) : BB E l2 l3 l4 := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  exact ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2.trans h2, c3.trans h3, c4.trans h4, e⟩

theorem BB.add {E E' : X1 → X2 → X3 → X4 → F} {k2 k3 k4 l2 l3 l4 : ℕ} (h : BB E k2 k3 k4)
    (h' : BB E' l2 l3 l4) :
    BB (fun x1 x2 x3 x4 => E x1 x2 x3 x4 + E' x1 x2 x3 x4) (k2 + l2) (k3 + l3) (k4 + l4) := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  obtain ⟨I2', I3', I4', f2', f3', f4', A2', B2', A3', B3', A4', B4', c2', c3', c4', e'⟩ := h'
  refine ⟨I2 ⊕ I2', I3 ⊕ I3', I4 ⊕ I4', inferInstance, inferInstance, inferInstance,
    Sum.elim A2 A2', Sum.elim B2 B2', Sum.elim A3 A3', Sum.elim B3 B3', Sum.elim A4 A4',
    Sum.elim B4 B4', ?_, ?_, ?_, fun x1 x2 x3 x4 => ?_⟩
  · rw [Fintype.card_sum]; omega
  · rw [Fintype.card_sum]; omega
  · rw [Fintype.card_sum]; omega
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [e, e']
    ring

theorem BB.neg {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4) :
    BB (fun x1 x2 x3 x4 => -E x1 x2 x3 x4) k2 k3 k4 := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  refine ⟨I2, I3, I4, f2, f3, f4, fun i => -A2 i, B2, fun i => -A3 i, B3, fun i => -A4 i, B4,
    c2, c3, c4, fun x1 x2 x3 x4 => ?_⟩
  simp only [LinearMap.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [e]
  ring

theorem BB.sub {E E' : X1 → X2 → X3 → X4 → F} {k2 k3 k4 l2 l3 l4 : ℕ} (h : BB E k2 k3 k4)
    (h' : BB E' l2 l3 l4) :
    BB (fun x1 x2 x3 x4 => E x1 x2 x3 x4 - E' x1 x2 x3 x4) (k2 + l2) (k3 + l3) (k4 + l4) := by
  have := h.add h'.neg
  simpa only [sub_eq_add_neg] using this

/-- Composition with an endomorphism of the slot `1`. -/
theorem BB.comp1 {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4)
    (M : X1 →ₗ[F] X1) : BB (fun x1 x2 x3 x4 => E (M x1) x2 x3 x4) k2 k3 k4 := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  exact ⟨I2, I3, I4, f2, f3, f4, fun i => (A2 i).comp M, B2, fun i => (A3 i).comp M, B3,
    fun i => (A4 i).comp M, B4, c2, c3, c4, fun x1 x2 x3 x4 => by
      simp only [LinearMap.comp_apply]; exact e (M x1) x2 x3 x4⟩

theorem BB.sub1 {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4) (x1 z : X1)
    (x2 : X2) (x3 : X3) (x4 : X4) :
    E (x1 - z) x2 x3 x4 = E x1 x2 x3 x4 - E z x2 x3 x4 := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  rw [e, e, e]
  simp only [map_sub, LinearMap.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem BB.cut2 {n : ℕ} (A : Fin n → Bil F X1 X2) (B : Fin n → Bil F X3 X4) :
    BB (fun x1 x2 x3 x4 => ∑ j, A j x1 x2 * B j x3 x4) n 0 0 :=
  ⟨Fin n, Empty, Empty, inferInstance, inferInstance, inferInstance, A, B, fun e => e.elim,
    fun e => e.elim, fun e => e.elim, fun e => e.elim, by simp, by simp, by simp,
    fun x1 x2 x3 x4 => by simp⟩

theorem BB.cut3 {n : ℕ} (A : Fin n → Bil F X1 X3) (B : Fin n → Bil F X2 X4) :
    BB (fun x1 x2 x3 x4 => ∑ j, A j x1 x3 * B j x2 x4) 0 n 0 :=
  ⟨Empty, Fin n, Empty, inferInstance, inferInstance, inferInstance, fun e => e.elim,
    fun e => e.elim, A, B, fun e => e.elim, fun e => e.elim, by simp, by simp, by simp,
    fun x1 x2 x3 x4 => by simp⟩

theorem BB.cut4 {n : ℕ} (A : Fin n → Bil F X1 X4) (B : Fin n → Bil F X2 X3) :
    BB (fun x1 x2 x3 x4 => ∑ j, A j x1 x4 * B j x2 x3) 0 0 n :=
  ⟨Empty, Empty, Fin n, inferInstance, inferInstance, inferInstance, fun e => e.elim,
    fun e => e.elim, fun e => e.elim, fun e => e.elim, A, B, by simp, by simp, by simp,
    fun x1 x2 x3 x4 => by simp⟩

/-- **The row identity** (ROW): `T = phi c θ + E` at the points of `N ⊓ X₀` whose `K`-pattern
belongs to the family `𝒰`. -/
def Holds (T : Ten F X1 X2 X3 X4) (c : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4)
    (E : X1 → X2 → X3 → X4 → F) (N K X₀ : Box4 F X1 X2 X3 X4)
    (𝒰 : Prop → Prop → Prop → Prop → Prop) : Prop :=
  ∀ x1 ∈ N.s1 ⊓ X₀.s1, ∀ x2 ∈ N.s2 ⊓ X₀.s2, ∀ x3 ∈ N.s3 ⊓ X₀.s3, ∀ x4 ∈ N.s4 ⊓ X₀.s4,
    𝒰 (x1 ∈ K.s1) (x2 ∈ K.s2) (x3 ∈ K.s3) (x4 ∈ K.s4) →
      T x1 x2 x3 x4 = phi c θ x1 x2 x3 x4 + E x1 x2 x3 x4

/-- A family of patterns is monotone. -/
def Mono4 (𝒰 : Prop → Prop → Prop → Prop → Prop) : Prop :=
  ∀ a b c d a' b' c' d' : Prop, (a → a') → (b → b') → (c → c') → (d → d') →
    𝒰 a b c d → 𝒰 a' b' c' d'

/-- **The shift identity at the slot `1`, tensor form** (§2 of `Thm14S5.lean`; types 2 and 3):
if the rows of `h`, `a`, `b = h + a` hold with a monotone family `𝒰 ⊇ Pat3`, the slots `2, 3, 4`
of `x` are in the three free boxes and in the kernel box of `a`, the slot `1` splits as
`x₁ = (x₁ - z) + z` with `x₁ - z ∈ K_h`, `z ∈ K_b` (both in the three free boxes), and the
pattern of `x` with respect to `K_h ⊓ K_b`, with the slot `1` added, is in `𝒰`, then
`T_h(x) = Φ_h(x) + E_h(x) - Φ^Δ(z, ·) - E^Δ(z, ·)`. -/
theorem shift_id1 {𝒰 : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (Th Ta Tb : Ten F X1 X2 X3 X4) (hadd : Tb = Th + Ta)
    (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4)
    (Eh Ea Eb : X1 → X2 → X3 → X4 → F) {kh2 kh3 kh4 : ℕ} (hEh : BB Eh kh2 kh3 kh4)
    (Nh Na Nb Kh Ka Kb X₀ : Box4 F X1 X2 X3 X4)
    (rh : Holds Th ch θh Eh Nh Kh X₀ 𝒰) (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰)
    (rb : Holds Tb cb θb Eb Nb Kb X₀ 𝒰)
    (x1 z : X1) (x2 : X2) (x3 : X3) (x4 : X4)
    (hy : x1 - z ∈ Kh.s1 ⊓ (Nh.s1 ⊓ X₀.s1))
    (hz : z ∈ Kb.s1 ⊓ (Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1))
    (h2 : x2 ∈ (Nh.s2 ⊓ Na.s2 ⊓ Nb.s2 ⊓ X₀.s2) ⊓ Ka.s2)
    (h3' : x3 ∈ (Nh.s3 ⊓ Na.s3 ⊓ Nb.s3 ⊓ X₀.s3) ⊓ Ka.s3)
    (h4 : x4 ∈ (Nh.s4 ⊓ Na.s4 ⊓ Nb.s4 ⊓ X₀.s4) ⊓ Ka.s4)
    (hP : 𝒰 True (x2 ∈ Kh.s2 ⊓ Kb.s2) (x3 ∈ Kh.s3 ⊓ Kb.s3) (x4 ∈ Kh.s4 ⊓ Kb.s4)) :
    Th x1 x2 x3 x4 = phi ch θh x1 x2 x3 x4 + Eh x1 x2 x3 x4 -
      (phi (triC ch ca cb) (triT θh θa θb) z x2 x3 x4 +
        (Eh z x2 x3 x4 + Ea z x2 x3 x4 - Eb z x2 x3 x4)) := by
  have e1 := rh (x1 - z) ⟨hy.2.1, hy.2.2⟩ x2 ⟨h2.1.1.1.1, h2.1.2⟩ x3 ⟨h3'.1.1.1.1, h3'.1.2⟩
    x4 ⟨h4.1.1.1.1, h4.1.2⟩
    (hmono _ _ _ _ _ _ _ _ (fun _ => hy.1) (fun h => h.1) (fun h => h.1) (fun h => h.1) hP)
  have e2 := rb z ⟨hz.2.1.2, hz.2.2⟩ x2 ⟨h2.1.1.2, h2.1.2⟩ x3 ⟨h3'.1.1.2, h3'.1.2⟩
    x4 ⟨h4.1.1.2, h4.1.2⟩
    (hmono _ _ _ _ _ _ _ _ (fun _ => hz.1) (fun h => h.2) (fun h => h.2) (fun h => h.2) hP)
  have e3 := ra z ⟨hz.2.1.1.2, hz.2.2⟩ x2 ⟨h2.1.1.1.2, h2.1.2⟩ x3 ⟨h3'.1.1.1.2, h3'.1.2⟩
    x4 ⟨h4.1.1.1.2, h4.1.2⟩
    (h3 _ _ _ _ (Or.inl ⟨h2.2, h3'.2, h4.2⟩))
  have e4 : Tb z x2 x3 x4 = Th z x2 x3 x4 + Ta z x2 x3 x4 := by
    rw [hadd]; simp only [LinearMap.add_apply]
  have e5 : Th x1 x2 x3 x4 = Th (x1 - z) x2 x3 x4 + Th z x2 x3 x4 := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [phi_tri, e5, e1, phi_sub1, hEh.sub1]
  linear_combination e2 - e3 - e4

end Rows

end RestrictedKAP.PIT.Thm14.S5
