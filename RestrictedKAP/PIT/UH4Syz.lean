module

public import RestrictedKAP.PIT.Thm14S2

/-!
# `SyzStmt p 4 2`: the syzygy bound of order two at arity four

This is [U] (`halving_UH.tex`) Theorem 3.1 at `d = 4`, `m = 2`, in the tensor language of
`Thm14B*.lean` (`Setup`, `Ten`, `Bil`, `Box4`, `cd4`).  No `sorry`.

## Statement (`SyzStmtFourTwo`, `syz_four_two`)

Fixed data: a `Setup` (boxes `X ≤ Y`, six spaces `𝒬^{st}` of strict slope `L` on `Y`, `w`
binary-binary error products), four ternary spaces `𝒯_v` of relative slope `L`, and a *marking*
(`Mark`): in every `𝒬^{st}` two subspaces `𝒬^{st}_s` (surviving) and `𝒬^{st}_q` (quotiented) with
`𝒬_s ⊓ 𝒬_q = ⊥`.  At `d = 4` the patterns of order two are the three cuts `1t|uv`; they have no
unused slots, so there is no Koszul ambiguity in the conclusion, and a ternary generator belongs to
no pattern of order two, so all ternary generators count as quotiented.

Let `K^{1t|uv} ∈ 𝒬^{1t}_s ⊗ 𝒬^{uv}_s` (the coefficient tensors of the products of two surviving
generators), `τ^{st} ∈ 𝒬^{st}_q ⊗ W_{uv}` and `θ_v : X_v → 𝒯_v` (the `(B_q)`-part) with

`∑_t ΦK^{1t|uv} + ∑ Φτ^{st} + ∑_v Φθ_v = ∑_e A_e B_e` on `X`.

Then every `K^{1t|uv}` has rank `r` (dimension of the row space) with `L r ≤ C (L w + c)`,
`c = codim(X ≤ Y)`, i.e. `r ≤ C (w + c / L)`; `C = 110770570550875`, `L ≥ 866602`.

(Error products of a linear form and a ternary form are not part of `Setup`; such a product
vanishes on the kernel of its linear factor, so it is paid for by `c`.)

## Proof

`bounded_presentation` (S2) (which is proved from `b3_four`, `b2_four` and `koszul_rank`) is
applied to the syzygy with first-order tensors `τ^{1t} + K^{1t|uv}`, `τ^{uv}`.  On a sub-box `M`,
`τ + K = τ' + tr κ` and `σ = σ' - κ` with `τ', σ'` valued in spaces `D, D'` of dimension `≤ n` and
`κ` Koszul.  Contract with a functional `φ` on the forms on `{1,t}` which vanishes on `𝒬^{1t}_q`
and on the forms vanishing on `M` (`contr`): `φ(K) ∈ 𝒬^{uv}_s` equals
`φ(τ') + φ(tr κ)` on `M`, and `φ(tr κ)` is a combination of values `κ(a, b)`, `(a, b) ∈ M`, hence
lies in `D' + 𝒬^{uv}_q`.  As `𝒬_s ∩ 𝒬_q = 0`, the space of these `φ(K)` has dimension
`≤ 2n + ζ^{uv}`, and it has codimension `≤ ζ^{1t}` in the column space of `K`; here
`ζ^{st} = dim (𝒬^{st} ∩ {forms vanishing on M}) ≤ codim(M ≤ Y) / L` by the slope.

## Comparison with [U]

* [U] Theorem 3.1 is stated on a box of codimension `0` with slopes on that box; here the relation
  holds on `X ≤ Y` and the slopes are on `Y`, which costs `c / L` ([U] Remark 3.2(d), which [U]
  leaves as a sketch, is the case proved here for `d = 4`, `m = 2`).
* The derivation uses `bounded_presentation` in its Koszul form (with the tensors `κ`), not only
  `bounded_presentation_sum`: the sum form forgets the relation between the given coefficient
  tensors and the bounded ones, which is what the rank bound needs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Contr

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- Contraction of a coefficient tensor with a functional on the forms on `A, B`. -/
def contr (K : Ten F C P A B) : Module.Dual F (Bil F A B) →ₗ[F] Bil F C P where
  toFun φ := K.compr₂ φ
  map_add' φ ψ := by ext c p; simp [LinearMap.compr₂_apply]
  map_smul' r φ := by ext c p; simp [LinearMap.compr₂_apply]

@[simp] theorem contr_apply (K : Ten F C P A B) (φ : Module.Dual F (Bil F A B)) (c : C) (p : P) :
    contr K φ c p = φ (K c p) := rfl

/-- The evaluation of a form at a point. -/
def evf (a : A) (b : B) : Module.Dual F (Bil F A B) :=
  (LinearMap.applyₗ b) ∘ₗ (LinearMap.applyₗ a)

@[simp] theorem evf_apply (a : A) (b : B) (q : Bil F A B) : evf a b q = q a b := rfl

theorem contr_evf (K : Ten F C P A B) (a : A) (b : B) : contr K (evf a b) = tr K a b := rfl

/-- A functional vanishing on the forms which vanish on `N₁ × N₂` is a combination of evaluations
at points of `N₁ × N₂`. -/
theorem dualAnnihilator_van_le (N1 : Submodule F A) (N2 : Submodule F B) :
    (van N1 N2).dualAnnihilator ≤
      Submodule.span F {φ | ∃ a ∈ N1, ∃ b ∈ N2, φ = evf a b} := by
  set Sp : Submodule F (Module.Dual F (Bil F A B)) :=
    Submodule.span F {φ | ∃ a ∈ N1, ∃ b ∈ N2, φ = evf a b} with hSp
  have h1 : Sp.dualCoannihilator ≤ van N1 N2 := by
    intro q hq a ha b hb
    have := (Submodule.mem_dualCoannihilator q).1 hq (evf a b)
      (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
    simpa using this
  have h2 := Submodule.dualAnnihilator_anti h1
  rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at h2

/-- The contraction with a functional supported on `N₁ × N₂` lies in every space containing the
values of `tr K` at the points of `N₁ × N₂`. -/
theorem contr_mem (K : Ten F C P A B) {N1 : Submodule F A} {N2 : Submodule F B}
    {W : Submodule F (Bil F C P)} (hK : ∀ a ∈ N1, ∀ b ∈ N2, tr K a b ∈ W)
    {φ : Module.Dual F (Bil F A B)} (hφ : φ ∈ (van N1 N2).dualAnnihilator) : contr K φ ∈ W := by
  have h1 : Submodule.span F {φ | ∃ a ∈ N1, ∃ b ∈ N2, φ = evf a b} ≤ W.comap (contr K) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    show contr K (evf a b) ∈ W
    rw [contr_evf]
    exact hK a ha b hb
  exact h1 (dualAnnihilator_van_le N1 N2 hφ)

theorem contr_mem_all (K : Ten F C P A B) {W : Submodule F (Bil F C P)}
    (hK : ∀ a b, tr K a b ∈ W) (φ : Module.Dual F (Bil F A B)) : contr K φ ∈ W := by
  refine contr_mem (N1 := ⊤) (N2 := ⊤) K (fun a _ b _ => hK a b) ?_
  rw [Submodule.mem_dualAnnihilator]
  intro q hq
  have : q = 0 := by
    ext a b
    exact hq a Submodule.mem_top b Submodule.mem_top
  simp [this]

/-- The contractions of a tensor with values in `D` form a space of dimension `≤ dim D`. -/
theorem finrank_range_contr_le (K : Ten F C P A B) {D : Submodule F (Bil F A B)}
    (hK : ∀ c p, K c p ∈ D) : finrank F (LinearMap.range (contr K)) ≤ finrank F D := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (contr K)
  have h2 : D.dualAnnihilator ≤ LinearMap.ker (contr K) := by
    intro φ hφ
    rw [LinearMap.mem_ker]
    ext c p
    exact (Submodule.mem_dualAnnihilator φ).1 hφ _ (hK c p)
  have h3 := Submodule.finrank_mono h2
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  have h5 : finrank F (Module.Dual F (Bil F A B)) = finrank F (Bil F A B) :=
    Subspace.dual_finrank_eq
  omega

/-- The rank of `K` through the contractions with the functionals vanishing on `G`. -/
theorem finrank_rowSp_le_contr (K : Ten F C P A B) (G : Submodule F (Bil F A B)) :
    finrank F (rowSp K) ≤
      finrank F ↥(G.dualAnnihilator.map (contr K)) + finrank F ↥(rowSp K ⊓ G) := by
  have h1 := cdim_ker G.dualAnnihilator (contr K)
  have h2 := cdim_add G.dualAnnihilator (LinearMap.ker (contr K))
  have h3 : LinearMap.ker (contr K) ⊓ G.dualAnnihilator ≤ (rowSp K ⊔ G).dualAnnihilator := by
    rw [Submodule.dualAnnihilator_sup_eq]
    refine inf_le_inf_right _ fun φ hφ => ?_
    rw [Submodule.mem_dualAnnihilator]
    have hle : rowSp K ≤ LinearMap.ker φ := by
      rw [rowSp, Submodule.span_le]
      rintro _ ⟨cp, rfl⟩
      have := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.1 hφ) cp.1) cp.2
      simpa using this
    exact fun q hq => LinearMap.mem_ker.1 (hle hq)
  have h4 := Submodule.finrank_mono h3
  have h5 := Subspace.finrank_add_finrank_dualAnnihilator_eq (rowSp K ⊔ G)
  have h6 := Subspace.finrank_add_finrank_dualAnnihilator_eq G
  have h7 := Submodule.finrank_sup_add_finrank_inf_eq (rowSp K) G
  omega

end Contr

section Lin

variable {F : Type} [Field F] [Fintype F] {M : Type} [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- If `S ∩ Q = 0`, then `dim (S ∩ (Q + V)) ≤ dim ((S + Q) ∩ V)`. -/
theorem finrank_inf_sup_le_of_disjoint {S Q V : Submodule F M} (h : S ⊓ Q = ⊥) :
    finrank F ↥(S ⊓ (Q ⊔ V)) ≤ finrank F ↥((S ⊔ Q) ⊓ V) := by
  have h1 : S ⊓ (Q ⊔ V) ≤ Q ⊔ (S ⊔ Q) ⊓ V := by
    rintro x ⟨hxS, hxQV⟩
    obtain ⟨q, hq, v, hv, rfl⟩ := Submodule.mem_sup.1 hxQV
    refine Submodule.add_mem _ (Submodule.mem_sup_left hq) (Submodule.mem_sup_right ⟨?_, hv⟩)
    have : v = (q + v) - q := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hxS) (Submodule.mem_sup_right hq)
  have h2 := finrank_le_of_le_sup h1
  have h3 : S ⊓ (Q ⊔ V) ⊓ Q = ⊥ := by
    rw [eq_bot_iff, ← h]
    exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
  rw [h3, finrank_bot] at h2
  omega

end Lin

section Cut

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- **The rank of the surviving Koszul tensor of one cut.**  If on a box `M`:
`τ + K = τ' + tr κ` and `σ = σ' - κ` with `K ∈ 𝒬_s ⊗ 𝒬'_s`, `τ ∈ 𝒬_q ⊗ W`, `σ ∈ 𝒬'_q ⊗ W'`,
`τ', σ'` valued in `D, D'`, and `𝒬_s ∩ 𝒬_q = 0 = 𝒬'_s ∩ 𝒬'_q`, then
`rank K ≤ dim D + dim D' + ζ + ζ'`, where `ζ, ζ'` are the dimensions of the spaces of forms of
`𝒬_s + 𝒬_q`, `𝒬'_s + 𝒬'_q` vanishing on `M`. -/
theorem syz_cut_core {Qs Qq : Submodule F (Bil F A B)} {Qs' Qq' : Submodule F (Bil F C P)}
    (hd : Qs ⊓ Qq = ⊥) (hd' : Qs' ⊓ Qq' = ⊥)
    (K : Ten F C P A B) (hK : ∀ c p, K c p ∈ Qs) (hK' : ∀ a b, tr K a b ∈ Qs')
    (τ τ' : Ten F C P A B) (σ σ' κ : Ten F A B C P)
    (hτ : ∀ c p, τ c p ∈ Qq) (hσ : ∀ a b, σ a b ∈ Qq')
    {D : Submodule F (Bil F A B)} {D' : Submodule F (Bil F C P)}
    (hτ' : ∀ c p, τ' c p ∈ D) (hσ' : ∀ a b, σ' a b ∈ D')
    (M1 : Submodule F A) (M2 : Submodule F B) (M3 : Submodule F C) (M4 : Submodule F P)
    (e : ∀ c ∈ M3, ∀ p ∈ M4, τ c p + K c p = τ' c p + tr κ c p)
    (f : ∀ a ∈ M1, ∀ b ∈ M2, σ a b = σ' a b - κ a b) :
    finrank F (rowSp K) ≤ finrank F D + finrank F D' +
      finrank F ↥((Qs ⊔ Qq) ⊓ van M1 M2) + finrank F ↥((Qs' ⊔ Qq') ⊓ van M3 M4) := by
  set G : Submodule F (Bil F A B) := Qq ⊔ van M1 M2 with hG
  have h0 := finrank_rowSp_le_contr K G
  have hR : rowSp K ≤ Qs := rowSp_le hK
  have hRG : finrank F ↥(rowSp K ⊓ G) ≤ finrank F ↥((Qs ⊔ Qq) ⊓ van M1 M2) :=
    (Submodule.finrank_mono (inf_le_inf_right _ hR)).trans (finrank_inf_sup_le_of_disjoint hd)
  set Rg : Submodule F (Bil F C P) := LinearMap.range (contr τ') with hRg
  have hU : G.dualAnnihilator.map (contr K) ≤ Qs' ⊓ ((Qq' ⊔ van M3 M4) ⊔ (Rg ⊔ D')) := by
    rintro _ ⟨φ, hφ, rfl⟩
    have hφq : φ ∈ Qq.dualAnnihilator := Submodule.dualAnnihilator_anti le_sup_left hφ
    have hφv : φ ∈ (van M1 M2).dualAnnihilator := Submodule.dualAnnihilator_anti le_sup_right hφ
    refine ⟨contr_mem_all K hK' φ, ?_⟩
    have hκ : contr (tr κ) φ ∈ Qq' ⊔ D' := by
      refine contr_mem (tr κ) (fun a ha b hb => ?_) hφv
      show κ a b ∈ Qq' ⊔ D'
      have : κ a b = σ' a b - σ a b := by rw [f a ha b hb]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (hσ' a b))
        (Submodule.mem_sup_left (hσ a b))
    have hv : contr K φ - contr τ' φ - contr (tr κ) φ ∈ van M3 M4 := by
      intro c hc p hp
      have h1 : K c p = τ' c p + tr κ c p - τ c p := by
        rw [← e c hc p hp]; abel
      have h2 : φ (τ c p) = 0 := (Submodule.mem_dualAnnihilator φ).1 hφq _ (hτ c p)
      simp only [LinearMap.sub_apply, contr_apply, h1, map_sub, map_add, h2]
      ring
    have hsum : contr K φ = (contr K φ - contr τ' φ - contr (tr κ) φ) + contr τ' φ +
        contr (tr κ) φ := by abel
    rw [hsum]
    have hle1 : van M3 M4 ≤ (Qq' ⊔ van M3 M4) ⊔ (Rg ⊔ D') :=
      le_sup_right.trans le_sup_left
    have hle2 : Rg ≤ (Qq' ⊔ van M3 M4) ⊔ (Rg ⊔ D') := le_sup_left.trans le_sup_right
    have hle3 : Qq' ⊔ D' ≤ (Qq' ⊔ van M3 M4) ⊔ (Rg ⊔ D') :=
      sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)
    exact Submodule.add_mem _ (Submodule.add_mem _ (hle1 hv) (hle2 ⟨φ, rfl⟩)) (hle3 hκ)
  have h1 := Submodule.finrank_mono hU
  have h2 := finrank_sup_inf_le (Qq' ⊔ van M3 M4) (Rg ⊔ D') Qs'
  have h2' : finrank F ↥(Qs' ⊓ ((Qq' ⊔ van M3 M4) ⊔ (Rg ⊔ D'))) =
      finrank F ↥(((Qq' ⊔ van M3 M4) ⊔ (Rg ⊔ D')) ⊓ Qs') := by rw [inf_comm]
  have h3 : finrank F ↥((Qq' ⊔ van M3 M4) ⊓ Qs') ≤ finrank F ↥((Qs' ⊔ Qq') ⊓ van M3 M4) := by
    rw [inf_comm]
    exact finrank_inf_sup_le_of_disjoint hd'
  have h4 := Submodule.finrank_add_le_finrank_add_finrank Rg D'
  have h5 : finrank F Rg ≤ finrank F D := finrank_range_contr_le τ' hτ'
  omega

end Cut

section Main

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type}

/-- **A marking** of the six binary label spaces ([U, §3.1] at `d = 4`): in every `𝒬^{st}` a
space `s` of *surviving* and a space `q` of *quotiented* labels with `s ∩ q = 0`.  (In [U] also
`s + q = 𝒬^{st}`; this is not needed.) -/
structure Mark (S : Setup F X1 X2 X3 X4 E2 E3 E4) where
  s12 : Submodule F (Bil F X1 X2)
  q12 : Submodule F (Bil F X1 X2)
  s13 : Submodule F (Bil F X1 X3)
  q13 : Submodule F (Bil F X1 X3)
  s14 : Submodule F (Bil F X1 X4)
  q14 : Submodule F (Bil F X1 X4)
  s23 : Submodule F (Bil F X2 X3)
  q23 : Submodule F (Bil F X2 X3)
  s24 : Submodule F (Bil F X2 X4)
  q24 : Submodule F (Bil F X2 X4)
  s34 : Submodule F (Bil F X3 X4)
  q34 : Submodule F (Bil F X3 X4)
  hs12 : s12 ≤ S.𝒬12
  hq12 : q12 ≤ S.𝒬12
  hs13 : s13 ≤ S.𝒬13
  hq13 : q13 ≤ S.𝒬13
  hs14 : s14 ≤ S.𝒬14
  hq14 : q14 ≤ S.𝒬14
  hs23 : s23 ≤ S.𝒬23
  hq23 : q23 ≤ S.𝒬23
  hs24 : s24 ≤ S.𝒬24
  hq24 : q24 ≤ S.𝒬24
  hs34 : s34 ≤ S.𝒬34
  hq34 : q34 ≤ S.𝒬34
  d12 : s12 ⊓ q12 = ⊥
  d13 : s13 ⊓ q13 = ⊥
  d14 : s14 ⊓ q14 = ⊥
  d23 : s23 ⊓ q23 = ⊥
  d24 : s24 ⊓ q24 = ⊥
  d34 : s34 ⊓ q34 = ⊥

theorem syz_arith {L n r d d' z z' a b c w : ℕ} (hL : 1 ≤ L) (hr : r ≤ d + d' + z + z')
    (hd : d ≤ n) (hd' : d' ≤ n) (hz : L * z ≤ a) (hz' : L * z' ≤ b) (hab : a + b ≤ c + n)
    (hn : L * n ≤ 36923523516958 * (L * w + c)) :
    L * r ≤ 110770570550875 * (L * w + c) := by
  have h1 := Nat.mul_le_mul_left L hr
  have h2 := Nat.mul_le_mul_left L hd
  have h3 := Nat.mul_le_mul_left L hd'
  have h4 : n ≤ L * n := Nat.le_mul_of_pos_left _ hL
  have e : L * (d + d' + z + z') = L * d + L * d' + L * z + L * z' := by ring
  rw [e] at h1
  generalize L * w = W at *
  generalize L * n = N at *
  generalize L * d = Dd at *
  generalize L * d' = Dd' at *
  generalize L * z = Z at *
  generalize L * z' = Z' at *
  generalize L * r = R at *
  omega

variable [Fintype E2] [Fintype E3] [Fintype E4]

/-- **[U] Theorem 3.1 at `d = 4`, `m = 2`** (syzygy bound of order two; see the file docstring).
The coefficient tensors `K^{1t|uv} ∈ 𝒬^{1t}_s ⊗ 𝒬^{uv}_s` of the products of two surviving
generators, in a relation on `X` modulo the quotiented generators (binary: `τ, σ`; ternary: `θ`)
with `w` error products, have rank `≤ C (w + c / L)`. -/
theorem syz_four_two (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L) (m : Mark S)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (K2 : Ten F X3 X4 X1 X2) (K3 : Ten F X2 X4 X1 X3) (K4 : Ten F X2 X3 X1 X4)
    (hK2 : ∀ c p, K2 c p ∈ m.s12) (hK3 : ∀ c p, K3 c p ∈ m.s13) (hK4 : ∀ c p, K4 c p ∈ m.s14)
    (hK2' : ∀ a b, tr K2 a b ∈ m.s34) (hK3' : ∀ a b, tr K3 a b ∈ m.s24)
    (hK4' : ∀ a b, tr K4 a b ∈ m.s23)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (hτ2 : ∀ c p, τ2 c p ∈ m.q12) (hτ3 : ∀ c p, τ3 c p ∈ m.q13) (hτ4 : ∀ c p, τ4 c p ∈ m.q14)
    (hσ23 : ∀ a b, σ23 a b ∈ m.q23) (hσ24 : ∀ a b, σ24 a b ∈ m.q24)
    (hσ34 : ∀ a b, σ34 a b ∈ m.q34)
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (hθ1 : ∀ x, θ1 x ∈ 𝒯1) (hθ2 : ∀ x, θ2 x ∈ 𝒯2) (hθ3 : ∀ x, θ3 x ∈ 𝒯3)
    (hθ4 : ∀ x, θ4 x ∈ 𝒯4)
    (hrel : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      (K2 x3 x4 x1 x2 + K3 x2 x4 x1 x3 + K4 x2 x3 x1 x4) +
        ((τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
          (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3)) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) =
      ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
        ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3) :
    S.L * finrank F (rowSp K2) ≤ 110770570550875 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) ∧
      S.L * finrank F (rowSp K3) ≤ 110770570550875 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) ∧
      S.L * finrank F (rowSp K4) ≤ 110770570550875 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) := by
  have hsyz : S.IsSyzR (τ2 + K2) (τ3 + K3) (τ4 + K4) σ23 σ24 σ34 (fun x1 x2 x3 x4 =>
      θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) := by
    refine ⟨fun c p => ?_, fun c p => ?_, fun c p => ?_, fun a b => m.hq23 (hσ23 a b),
      fun a b => m.hq24 (hσ24 a b), fun a b => m.hq34 (hσ34 a b),
      fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_⟩
    · exact add_mem (m.hq12 (hτ2 c p)) (m.hs12 (hK2 c p))
    · exact add_mem (m.hq13 (hτ3 c p)) (m.hs13 (hK3 c p))
    · exact add_mem (m.hq14 (hτ4 c p)) (m.hs14 (hK4 c p))
    · have := hrel x1 h1 x2 h2 x3 h3 x4 h4
      simp only [LinearMap.add_apply]
      linear_combination this
  obtain ⟨n, M, D12, D13, D14, D23, D24, D34, τ2', τ3', τ4', σ23', σ24', σ34', κ2, κ3, κ4,
    ⟨hMX, hcd⟩, -, -, ⟨f12, f13, f14, f23, f24, f34⟩, ⟨v2, v3, v4, v23, v24, v34⟩, -,
    ⟨e2, g2, e3, g3, e4, g4⟩, hn⟩ :=
    bounded_presentation hF S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 (τ2 + K2) (τ3 + K3) (τ4 + K4)
      σ23 σ24 σ34 θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4 hsyz
  have hMY : M.le S.Y := Box4.le_trans hMX S.hXY
  have hcYM : cd4 S.Y M ≤ cd4 S.Y S.X + n := (cd4_chain (K := S.Y) hMX).trans (by omega)
  have hcdef : cd4 S.Y M = cdim S.Y.s1 M.s1 + cdim S.Y.s2 M.s2 + cdim S.Y.s3 M.s3 +
      cdim S.Y.s4 M.s4 := rfl
  have hL1 : 1 ≤ S.L := by omega
  have z12 := (Nat.mul_le_mul_left S.L (Submodule.finrank_mono
    (inf_le_inf_right (van M.s1 M.s2) (sup_le m.hs12 m.hq12)))).trans
    (zeta_le S.h12 hMY.1 hMY.2.1)
  have z13 := (Nat.mul_le_mul_left S.L (Submodule.finrank_mono
    (inf_le_inf_right (van M.s1 M.s3) (sup_le m.hs13 m.hq13)))).trans
    (zeta_le S.h13 hMY.1 hMY.2.2.1)
  have z14 := (Nat.mul_le_mul_left S.L (Submodule.finrank_mono
    (inf_le_inf_right (van M.s1 M.s4) (sup_le m.hs14 m.hq14)))).trans
    (zeta_le S.h14 hMY.1 hMY.2.2.2)
  have z23 := (Nat.mul_le_mul_left S.L (Submodule.finrank_mono
    (inf_le_inf_right (van M.s2 M.s3) (sup_le m.hs23 m.hq23)))).trans
    (zeta_le S.h23 hMY.2.1 hMY.2.2.1)
  have z24 := (Nat.mul_le_mul_left S.L (Submodule.finrank_mono
    (inf_le_inf_right (van M.s2 M.s4) (sup_le m.hs24 m.hq24)))).trans
    (zeta_le S.h24 hMY.2.1 hMY.2.2.2)
  have z34 := (Nat.mul_le_mul_left S.L (Submodule.finrank_mono
    (inf_le_inf_right (van M.s3 M.s4) (sup_le m.hs34 m.hq34)))).trans
    (zeta_le S.h34 hMY.2.2.1 hMY.2.2.2)
  have r2 := syz_cut_core m.d12 m.d34 K2 hK2 hK2' τ2 τ2' σ34 σ34' κ2 hτ2 hσ34 v2 v34
    M.s1 M.s2 M.s3 M.s4 (fun c hc p hp => e2 c hc p hp) g2
  have r3 := syz_cut_core m.d13 m.d24 K3 hK3 hK3' τ3 τ3' σ24 σ24' κ3 hτ3 hσ24 v3 v24
    M.s1 M.s3 M.s2 M.s4 (fun c hc p hp => e3 c hc p hp) g3
  have r4 := syz_cut_core m.d14 m.d23 K4 hK4 hK4' τ4 τ4' σ23 σ23' κ4 hτ4 hσ23 v4 v23
    M.s1 M.s4 M.s2 M.s3 (fun c hc p hp => e4 c hc p hp) g4
  exact ⟨syz_arith hL1 r2 f12 f34 z12 z34 (by omega) hn,
    syz_arith hL1 r3 f13 f24 z13 z24 (by omega) hn,
    syz_arith hL1 r4 f14 f23 z14 z23 (by omega) hn⟩

/-- **`SyzStmt p 4 2`** ([U] Theorem 3.1 at `d = 4`, `m = 2`) as a statement about the field `F`
with constants `L₀`, `C`. -/
def SyzStmtFourTwo (F : Type) [Field F] [Fintype F] (L₀ C : ℕ) : Prop :=
  ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
    [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
    [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
    [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
    (E2 E3 E4 : Type) [Fintype E2] [Fintype E3] [Fintype E4]
    (S : Setup F X1 X2 X3 X4 E2 E3 E4), L₀ ≤ S.L → ∀ (m : Mark S)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3)),
    SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1 →
    SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2 →
    SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3 →
    SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4 →
    ∀ (K2 : Ten F X3 X4 X1 X2) (K3 : Ten F X2 X4 X1 X3) (K4 : Ten F X2 X3 X1 X4),
    (∀ c p, K2 c p ∈ m.s12) → (∀ c p, K3 c p ∈ m.s13) → (∀ c p, K4 c p ∈ m.s14) →
    (∀ a b, tr K2 a b ∈ m.s34) → (∀ a b, tr K3 a b ∈ m.s24) → (∀ a b, tr K4 a b ∈ m.s23) →
    ∀ (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
      (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4),
    (∀ c p, τ2 c p ∈ m.q12) → (∀ c p, τ3 c p ∈ m.q13) → (∀ c p, τ4 c p ∈ m.q14) →
    (∀ a b, σ23 a b ∈ m.q23) → (∀ a b, σ24 a b ∈ m.q24) → (∀ a b, σ34 a b ∈ m.q34) →
    ∀ (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
      (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3),
    (∀ x, θ1 x ∈ 𝒯1) → (∀ x, θ2 x ∈ 𝒯2) → (∀ x, θ3 x ∈ 𝒯3) → (∀ x, θ4 x ∈ 𝒯4) →
    (∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      (K2 x3 x4 x1 x2 + K3 x2 x4 x1 x3 + K4 x2 x3 x1 x4) +
        ((τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
          (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3)) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) =
      ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
        ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3) →
    S.L * finrank F (rowSp K2) ≤
        C * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) ∧
      S.L * finrank F (rowSp K3) ≤
        C * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) ∧
      S.L * finrank F (rowSp K4) ≤
        C * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X)

/-- **`SyzStmt p 4 2`** for every finite field with at least three elements. -/
theorem syzStmt_four_two {F : Type} [Field F] [Fintype F] (hF : 3 ≤ Fintype.card F) :
    SyzStmtFourTwo F 866602 110770570550875 := by
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ E2 E3 E4 _ _ _ S hL m 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4
    K2 K3 K4 hK2 hK3 hK4 hK2' hK3' hK4' τ2 τ3 τ4 σ23 σ24 σ34 hτ2 hτ3 hτ4 hσ23 hσ24 hσ34
    θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4 hrel
  exact syz_four_two hF S hL m 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 K2 K3 K4 hK2 hK3 hK4 hK2' hK3' hK4'
    τ2 τ3 τ4 σ23 σ24 σ34 hτ2 hτ3 hτ4 hσ23 hσ24 hσ34 θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4 hrel

end Main

end RestrictedKAP.PIT.Thm14
