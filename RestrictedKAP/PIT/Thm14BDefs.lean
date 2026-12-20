module

public import RestrictedKAP.PIT.Thm14
public import RestrictedKAP.PIT.RanThree2Reg

/-!
# (B2) at arity four: definitions and the three-slot calculus

Language: bilinear forms `Bil F A B` on two slots, coefficient tensors `Ten F C P A B`
(bilinear maps of the slots `C, P` into the forms on `A, B`), `van N₁ N₂` (forms vanishing on a
box), *common-box* slopes `Slope` (modulo the forms vanishing on the box) and `SlopeS` (strict).
See `Thm14B.lean` for the statement and the proof plan of (B2).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

/-- Bilinear forms on two slots. -/
abbrev Bil (F : Type) [Field F] (A B : Type) [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] : Type := A →ₗ[F] B →ₗ[F] F

/-- Coefficient tensors: bilinear maps of the slots `C, P` into the bilinear forms on `A, B`. -/
abbrev Ten (F : Type) [Field F] (C P A B : Type) [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] [AddCommGroup C] [Module F C] [AddCommGroup P] [Module F P] : Type :=
  C →ₗ[F] P →ₗ[F] A →ₗ[F] B →ₗ[F] F

section Basics

variable {F : Type} [Field F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- The forms vanishing on the box `N₁ × N₂`. -/
def van (N1 : Submodule F A) (N2 : Submodule F B) : Submodule F (Bil F A B) where
  carrier := {q | ∀ a ∈ N1, ∀ b ∈ N2, q a b = 0}
  add_mem' := fun {q q'} h h' a ha b hb => by
    simp [h a ha b hb, h' a ha b hb]
  zero_mem' := fun a _ b _ => rfl
  smul_mem' := fun r q h a ha b hb => by simp [h a ha b hb]

theorem mem_van {N1 : Submodule F A} {N2 : Submodule F B} {q : Bil F A B} :
    q ∈ van N1 N2 ↔ ∀ a ∈ N1, ∀ b ∈ N2, q a b = 0 := Iff.rfl

theorem van_anti {N1 K1 : Submodule F A} {N2 K2 : Submodule F B} (h1 : N1 ≤ K1) (h2 : N2 ≤ K2) :
    van K1 K2 ≤ van N1 N2 := fun q hq a ha b hb => hq a (h1 ha) b (h2 hb)

/-- The transpose of a coefficient tensor. -/
def tr (T : Ten F C P A B) : Ten F A B C P :=
  LinearMap.mk₂ F (fun a b => LinearMap.mk₂ F (fun c p => T c p a b)
      (fun c c' p => by simp) (fun r c p => by simp) (fun c p p' => by simp)
      (fun r c p => by simp))
    (fun a a' b => by ext c p; simp) (fun r a b => by ext c p; simp)
    (fun a b b' => by ext c p; simp) (fun r a b => by ext c p; simp)

@[simp] theorem tr_apply (T : Ten F C P A B) (a : A) (b : B) (c : C) (p : P) :
    tr T a b c p = T c p a b := rfl

/-- **Slope `L` on the box `K₁ × K₂`, modulo the forms vanishing on the box** (common-box form):
a space of forms of `𝒬` vanishing on a sub-box of codimension `n` has dimension `≤ n / L` modulo
the forms vanishing on `K₁ × K₂`. -/
def Slope (K1 : Submodule F A) (K2 : Submodule F B) (L : ℕ) (𝒬 : Submodule F (Bil F A B)) :
    Prop :=
  ∀ T : Submodule F (Bil F A B), T ≤ 𝒬 → ∀ (N1 : Submodule F A) (N2 : Submodule F B),
    N1 ≤ K1 → N2 ≤ K2 → T ≤ van N1 N2 →
      L * cdim (E := Bil F A B) T (van K1 K2) ≤ cdim K1 N1 + cdim K2 N2

/-- **Strict slope `L` on the box `Y₁ × Y₂`** (common-box form): a space of forms of `𝒬`
vanishing on a sub-box of codimension `n` has dimension `≤ n / L`. -/
def SlopeS (Y1 : Submodule F A) (Y2 : Submodule F B) (L : ℕ) (𝒬 : Submodule F (Bil F A B)) :
    Prop :=
  ∀ T : Submodule F (Bil F A B), T ≤ 𝒬 → ∀ (N1 : Submodule F A) (N2 : Submodule F B),
    N1 ≤ Y1 → N2 ≤ Y2 → T ≤ van N1 N2 →
      L * finrank F T ≤ cdim Y1 N1 + cdim Y2 N2

/-- The slope of [PIT26] (every nonzero subspace contains a form of rank `> L t`, i.e. a form not
vanishing on any sub-box of codimension `≤ L t`) implies the strict common-box slope. -/
theorem slopeS_of_elem {Y1 : Submodule F A} {Y2 : Submodule F B} {L : ℕ}
    {𝒬 : Submodule F (Bil F A B)}
    (h : ∀ T : Submodule F (Bil F A B), T ≤ 𝒬 → 0 < finrank F T → ∃ q ∈ T,
      ∀ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ Y1 → N2 ≤ Y2 → q ∈ van N1 N2 →
        L * finrank F T < cdim Y1 N1 + cdim Y2 N2) : SlopeS Y1 Y2 L 𝒬 := by
  intro T hT N1 N2 h1 h2 hv
  rcases Nat.eq_zero_or_pos (finrank F T) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨q, hq, hN⟩ := h T hT hpos
    exact (hN N1 N2 h1 h2 (hv hq)).le

theorem Slope.mono {K1 : Submodule F A} {K2 : Submodule F B} {L : ℕ}
    {𝒬 𝒬' : Submodule F (Bil F A B)} (h : Slope K1 K2 L 𝒬) (hle : 𝒬' ≤ 𝒬) :
    Slope K1 K2 L 𝒬' := fun T hT => h T (hT.trans hle)

end Basics

/-! ### Codimension calculus -/

section Cdim

variable {F : Type} [Field F] {E M : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup M] [Module F M] [FiniteDimensional F M]

theorem cdim_map_eq (V : Submodule F E) (c : E →ₗ[F] M) (W : Submodule F M) :
    cdim (V.map c) W = cdim V (W.comap c) := by
  have h1 := cdim_ker V (W.mkQ ∘ₗ c)
  have h2 := cdim_ker (V.map c) W.mkQ
  rw [Submodule.ker_mkQ] at h2
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comp] at h1
  rw [h1, h2]

theorem cdim_chain' (V : Submodule F E) {V' A : Submodule F E} (h : A ≤ V') :
    cdim V A ≤ cdim V V' + cdim V' A := by
  have := cdim_chain V V' A
  rwa [inf_eq_left.2 h] at this

theorem cdim_eq_sub {V A : Submodule F E} (h : A ≤ V) :
    cdim V A + finrank F A = finrank F V := by
  have := cdim_add V A
  rwa [inf_eq_left.2 h] at this

theorem cdim_self (V : Submodule F E) : cdim V V = 0 := cdim_of_le le_rfl

/-- A subspace of small codimension killing a subspace `N` of "functionals". -/
theorem exists_ker_sub (N : Submodule F M) (f : M →ₗ[F] E →ₗ[F] F) :
    ∃ Z : Submodule F E, (∀ V : Submodule F E, cdim V Z ≤ finrank F N) ∧
      ∀ c ∈ Z, ∀ n ∈ N, f n c = 0 := by
  refine ⟨LinearMap.ker ((f.domRestrict N).flip), fun V => ?_, fun c hc n hn => ?_⟩
  · rw [cdim_ker]
    have h1 := Submodule.finrank_le (V.map (f.domRestrict N).flip)
    have h2 : finrank F (Module.Dual F N) = finrank F N := Subspace.dual_finrank_eq
    exact h1.trans h2.le
  · have := LinearMap.congr_fun (LinearMap.mem_ker.1 hc) ⟨n, hn⟩
    simpa using this

/-- Coordinates on a subspace: a spanning family `Q` of `D` and functionals `φ` on the ambient
space with `q = ∑ φ_a(q) Q_a` on `D`. -/
theorem exists_coords_sub (D : Submodule F M) :
    ∃ (Q : Fin (finrank F D) → M) (φ : Fin (finrank F D) → M →ₗ[F] F), (∀ a, Q a ∈ D) ∧
      ∀ q ∈ D, q = ∑ a, φ a q • Q a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective D.subtype (Submodule.ker_subtype D)
  let b := Module.finBasis F D
  refine ⟨fun a => (b a : M), fun a => (b.coord a) ∘ₗ g, fun a => (b a).2, fun q hq => ?_⟩
  have hgq : g q = ⟨q, hq⟩ := by
    have := congrArg (fun f => f ⟨q, hq⟩) hg
    simpa using this
  have h1 := b.sum_repr ⟨q, hq⟩
  have h2 : ((∑ i, b.repr ⟨q, hq⟩ i • b i : D) : M) = q := congrArg Subtype.val h1
  simp only [LinearMap.comp_apply, hgq, Module.Basis.coord_apply]
  refine h2.symm.trans ?_
  rw [Submodule.coe_sum]
  rfl

/-- Rank of `t` through the rank of `t + m` modulo `W`. -/
theorem cdim_ker_le_of_add (K : Submodule F E) (t m : E →ₗ[F] M) (𝒰 W D : Submodule F M)
    (hm : ∀ c, m c ∈ D) (htm : ∀ c ∈ K, (t + m) c ∈ 𝒰) :
    cdim K (LinearMap.ker t) ≤ cdim K (W.comap (t + m)) + finrank F ↥(𝒰 ⊓ W) + finrank F D := by
  rw [cdim_ker]
  have h1 : K.map t ≤ K.map (t + m) ⊔ D := by
    rintro _ ⟨c, hc, rfl⟩
    have : t c = (t + m) c - m c := by simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hc))
      (Submodule.mem_sup_right (hm c))
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (K.map (t + m)) D
  have h4 := cdim_add (K.map (t + m)) W
  rw [cdim_map_eq] at h4
  have h5 : finrank F ↥(W ⊓ K.map (t + m)) ≤ finrank F ↥(𝒰 ⊓ W) := by
    apply Submodule.finrank_mono
    rintro x ⟨hxW, c, hc, rfl⟩
    exact ⟨htm c hc, hxW⟩
  omega

end Cdim

/-! ### Lemma Z on three slots -/

section LemmaZ

variable {F : Type} [Field F]
  {A B C : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]

/-- Lemma Z, one pair: if `c a` vanishes on `Z_B × Z_C` for all `a ∈ N_A`, the rank of `c` on
`N_A` modulo the forms vanishing on `K_B × K_C` is bounded through the slope. -/
theorem pair_bound' {KB : Submodule F B} {KC : Submodule F C} {L : ℕ}
    {𝒬 : Submodule F (Bil F B C)} (hs : Slope KB KC L 𝒬) (c : A →ₗ[F] Bil F B C)
    (NA : Submodule F A) (hc : ∀ a ∈ NA, c a ∈ 𝒬) (ZB : Submodule F B) (ZC : Submodule F C)
    (hZB : ZB ≤ KB) (hZC : ZC ≤ KC) (hv : ∀ a ∈ NA, ∀ b ∈ ZB, ∀ x ∈ ZC, c a b x = 0) :
    L * cdim NA ((van KB KC).comap c) ≤ cdim KB ZB + cdim KC ZC := by
  have h := hs (NA.map c) (by rintro _ ⟨a, ha, rfl⟩; exact hc a ha) ZB ZC hZB hZC
    (by rintro _ ⟨a, ha, rfl⟩; exact fun b hb x hx => hv a ha b hb x hx)
  rwa [cdim_map_eq] at h

/-- **Lemma Z with slice errors, three slots** (the tool of Steps 1 and 2).  Label spaces of slope
`L ≥ 5` (modulo vanishing forms) on the box `K`; if the element with coefficient maps `c₁, c₂, c₃`
vanishes on a sub-box `N` of `K`, the ranks of the coefficient maps on `K`, modulo forms vanishing
on `K`, add up to at most twice the codimension of `N`. -/
theorem syz3 {K1 : Submodule F A} {K2 : Submodule F B} {K3 : Submodule F C} {L : ℕ} (hL : 5 ≤ L)
    {𝒬12 : Submodule F (Bil F A B)} {𝒬13 : Submodule F (Bil F A C)}
    {𝒬23 : Submodule F (Bil F B C)} (hs12 : Slope K1 K2 L 𝒬12) (hs13 : Slope K1 K3 L 𝒬13)
    (hs23 : Slope K2 K3 L 𝒬23) (c3 : C →ₗ[F] Bil F A B) (c2 : B →ₗ[F] Bil F A C)
    (c1 : A →ₗ[F] Bil F B C) (h3 : ∀ x ∈ K3, c3 x ∈ 𝒬12) (h2 : ∀ x ∈ K2, c2 x ∈ 𝒬13)
    (h1 : ∀ x ∈ K1, c1 x ∈ 𝒬23) (N1 : Submodule F A) (N2 : Submodule F B) (N3 : Submodule F C)
    (hN1 : N1 ≤ K1) (hN2 : N2 ≤ K2) (hN3 : N3 ≤ K3)
    (hrel : ∀ x1 ∈ N1, ∀ x2 ∈ N2, ∀ x3 ∈ N3, c3 x3 x1 x2 + c2 x2 x1 x3 + c1 x1 x2 x3 = 0) :
    cdim K1 ((van K2 K3).comap c1) + cdim K2 ((van K1 K3).comap c2) +
      cdim K3 ((van K1 K2).comap c3) ≤ 2 * (cdim K1 N1 + cdim K2 N2 + cdim K3 N3) := by
  set Z1 : Submodule F A := (van K2 K3).comap c1 ⊓ N1 with hZ1
  set Z2 : Submodule F B := (van K1 K3).comap c2 ⊓ N2 with hZ2
  set Z3 : Submodule F C := (van K1 K2).comap c3 ⊓ N3 with hZ3
  have e1 : ∀ x1 ∈ Z1, ∀ x2 ∈ K2, ∀ x3 ∈ K3, c1 x1 x2 x3 = 0 := fun x1 hx1 x2 hx2 x3 hx3 =>
    (mem_van.1 (Submodule.mem_comap.1 hx1.1)) x2 hx2 x3 hx3
  have e2 : ∀ x2 ∈ Z2, ∀ x1 ∈ K1, ∀ x3 ∈ K3, c2 x2 x1 x3 = 0 := fun x2 hx2 x1 hx1 x3 hx3 =>
    (mem_van.1 (Submodule.mem_comap.1 hx2.1)) x1 hx1 x3 hx3
  have e3 : ∀ x3 ∈ Z3, ∀ x1 ∈ K1, ∀ x2 ∈ K2, c3 x3 x1 x2 = 0 := fun x3 hx3 x1 hx1 x2 hx2 =>
    (mem_van.1 (Submodule.mem_comap.1 hx3.1)) x1 hx1 x2 hx2
  have b1 := pair_bound' hs23 c1 N1 (fun a ha => h1 a (hN1 ha)) Z2 Z3 (inf_le_right.trans hN2)
    (inf_le_right.trans hN3) (fun x1 hx1 x2 hx2 x3 hx3 => by
      have := hrel x1 hx1 x2 hx2.2 x3 hx3.2
      rw [e3 x3 hx3 x1 (hN1 hx1) x2 (hN2 hx2.2), e2 x2 hx2 x1 (hN1 hx1) x3 (hN3 hx3.2)] at this
      simpa using this)
  have b2 := pair_bound' hs13 c2 N2 (fun a ha => h2 a (hN2 ha)) Z1 Z3 (inf_le_right.trans hN1)
    (inf_le_right.trans hN3) (fun x2 hx2 x1 hx1 x3 hx3 => by
      have := hrel x1 hx1.2 x2 hx2 x3 hx3.2
      rw [e3 x3 hx3 x1 (hN1 hx1.2) x2 (hN2 hx2), e1 x1 hx1 x2 (hN2 hx2) x3 (hN3 hx3.2)] at this
      simpa using this)
  have b3 := pair_bound' hs12 c3 N3 (fun a ha => h3 a (hN3 ha)) Z1 Z2 (inf_le_right.trans hN1)
    (inf_le_right.trans hN2) (fun x3 hx3 x1 hx1 x2 hx2 => by
      have := hrel x1 hx1.2 x2 hx2.2 x3 hx3
      rw [e2 x2 hx2 x1 (hN1 hx1.2) x3 (hN3 hx3), e1 x1 hx1 x2 (hN2 hx2.2) x3 (hN3 hx3)] at this
      simpa using this)
  have a1 : cdim K1 Z1 ≤ cdim K1 N1 + cdim N1 ((van K2 K3).comap c1) := cdim_chain K1 N1 _
  have a2 : cdim K2 Z2 ≤ cdim K2 N2 + cdim N2 ((van K1 K3).comap c2) := cdim_chain K2 N2 _
  have a3 : cdim K3 Z3 ≤ cdim K3 N3 + cdim N3 ((van K1 K2).comap c3) := cdim_chain K3 N3 _
  have d1 : cdim K1 ((van K2 K3).comap c1) ≤ cdim K1 Z1 := cdim_anti K1 inf_le_left
  have d2 : cdim K2 ((van K1 K3).comap c2) ≤ cdim K2 Z2 := cdim_anti K2 inf_le_left
  have d3 : cdim K3 ((van K1 K2).comap c3) ≤ cdim K3 Z3 := cdim_anti K3 inf_le_left
  have m1 := Nat.mul_le_mul_right (cdim N1 ((van K2 K3).comap c1)) hL
  have m2 := Nat.mul_le_mul_right (cdim N2 ((van K1 K3).comap c2)) hL
  have m3 := Nat.mul_le_mul_right (cdim N3 ((van K1 K2).comap c3)) hL
  omega

/-- **The three-slot step (Step 2 of (B2), abstract form).**  A relation on the box `K` between
three coefficient maps `t₁, t₂, s` (corrected by maps `m₁, m₂` of small rank) that holds on a
sub-box of codimension `≤ n` bounds the ranks of `t₁, t₂, s` on `K`. -/
theorem three_slot {KA : Submodule F A} {KB : Submodule F B} {KC : Submodule F C} {L : ℕ}
    (hL : 5 ≤ L) {𝒰AB : Submodule F (Bil F A B)} {𝒰AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} (hsAB : Slope KA KB L 𝒰AB) (hsAC : Slope KA KC L 𝒰AC)
    (hsBC : Slope KB KC L 𝒬BC) (t1 : C →ₗ[F] Bil F A B) (t2 : B →ₗ[F] Bil F A C)
    (s : A →ₗ[F] Bil F B C) (ht1 : ∀ c, t1 c ∈ 𝒰AB) (ht2 : ∀ b, t2 b ∈ 𝒰AC)
    (hs : ∀ a, s a ∈ 𝒬BC) (m1 : C →ₗ[F] Bil F A B) (m2 : B →ₗ[F] Bil F A C)
    (D1 : Submodule F (Bil F A B)) (D2 : Submodule F (Bil F A C)) (hD1 : D1 ≤ 𝒰AB)
    (hD2 : D2 ≤ 𝒰AC) (hm1 : ∀ c, m1 c ∈ D1) (hm2 : ∀ b, m2 b ∈ D2) (NA : Submodule F A)
    (NB : Submodule F B) (NC : Submodule F C)
    (hrel : ∀ a ∈ NA ⊓ KA, ∀ b ∈ NB ⊓ KB, ∀ c ∈ NC ⊓ KC,
      (t1 c + m1 c) a b + (t2 b + m2 b) a c + s a b c = 0)
    (n z1 z2 z3 : ℕ) (hn : cdim KA NA + cdim KB NB + cdim KC NC ≤ n)
    (hz1 : finrank F ↥(𝒰AB ⊓ van KA KB) ≤ z1) (hz2 : finrank F ↥(𝒰AC ⊓ van KA KC) ≤ z2)
    (hz3 : finrank F ↥(𝒬BC ⊓ van KB KC) ≤ z3) :
    cdim KC (LinearMap.ker t1) ≤ 2 * n + finrank F D1 + z1 ∧
      cdim KB (LinearMap.ker t2) ≤ 2 * n + finrank F D2 + z2 ∧
      cdim KA (LinearMap.ker s) ≤ 2 * n + z3 := by
  have key := syz3 hL hsAB hsAC hsBC (t1 + m1) (t2 + m2) s
    (fun x _ => by rw [LinearMap.add_apply]; exact add_mem (ht1 x) (hD1 (hm1 x)))
    (fun x _ => by rw [LinearMap.add_apply]; exact add_mem (ht2 x) (hD2 (hm2 x)))
    (fun x _ => hs x)
    (NA ⊓ KA) (NB ⊓ KB) (NC ⊓ KC) inf_le_right inf_le_right inf_le_right
    (fun a ha b hb c hc => hrel a ha b hb c hc)
  rw [cdim_inf_self, cdim_inf_self, cdim_inf_self] at key
  have r1 := cdim_ker_le_of_add (M := Bil F A B) KC t1 m1 𝒰AB (van KA KB) D1 hm1
    (fun x _ => by rw [LinearMap.add_apply]; exact add_mem (ht1 x) (hD1 (hm1 x)))
  have r2 := cdim_ker_le_of_add (M := Bil F A C) KB t2 m2 𝒰AC (van KA KC) D2 hm2
    (fun x _ => by rw [LinearMap.add_apply]; exact add_mem (ht2 x) (hD2 (hm2 x)))
  have r3 := cdim_ker_le_of_add (M := Bil F B C) KA s 0 𝒬BC (van KB KC) ⊥ (fun c => by simp)
    (fun x _ => by simpa using hs x)
  rw [add_zero, finrank_bot] at r3
  refine ⟨?_, ?_, ?_⟩ <;> omega

end LemmaZ

end RestrictedKAP.PIT.Thm14
