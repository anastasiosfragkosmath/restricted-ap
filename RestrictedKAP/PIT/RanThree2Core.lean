module

public import RestrictedKAP.PIT.RanThree

/-!
# Arity three, dual ("vanishing on boxes") form: the linear-algebra core

Everything is phrased through vanishing on products of subspaces ("boxes"):
slice rank `≤ r` is vanishing on a box of codimension `≤ r`, a support `U` in a slot is vanishing
when that slot lies in `K = ker U`, the unary ideal is vanishing on the box `Y = ker Z`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module

/-! ### Relative codimension -/

section Cdim

variable {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {E' : Type*} [AddCommGroup E'] [Module F E']

/-- The codimension of `A ⊓ V` in `V`. -/
def cdim (V A : Submodule F E) : ℕ := finrank F V - finrank F ↥(A ⊓ V)

theorem cdim_add (V A : Submodule F E) : cdim V A + finrank F ↥(A ⊓ V) = finrank F V := by
  have := Submodule.finrank_mono (inf_le_right : A ⊓ V ≤ V)
  unfold cdim; omega

theorem cdim_inf_le (V A B : Submodule F E) : cdim V (A ⊓ B) ≤ cdim V A + cdim V B := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ V) (B ⊓ V)
  have h2 : (A ⊓ V) ⊓ (B ⊓ V) = (A ⊓ B) ⊓ V := by
    ext x; simp only [Submodule.mem_inf]; tauto
  have h3 : finrank F ↥((A ⊓ V) ⊔ (B ⊓ V)) ≤ finrank F V :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
  rw [h2] at h1
  have := cdim_add V A
  have := cdim_add V B
  have := cdim_add V (A ⊓ B)
  omega

theorem cdim_mono_left {V V' : Submodule F E} (h : V' ≤ V) (A : Submodule F E) :
    cdim V' A ≤ cdim V A := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ V) V'
  have h2 : (A ⊓ V) ⊓ V' = A ⊓ V' := by rw [inf_assoc, inf_eq_right.2 h]
  have h3 : finrank F ↥((A ⊓ V) ⊔ V') ≤ finrank F V :=
    Submodule.finrank_mono (sup_le inf_le_right h)
  rw [h2] at h1
  have := cdim_add V A
  have := cdim_add V' A
  omega

theorem cdim_anti (V : Submodule F E) {A B : Submodule F E} (h : A ≤ B) :
    cdim V B ≤ cdim V A := by
  have h1 : finrank F ↥(A ⊓ V) ≤ finrank F ↥(B ⊓ V) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  unfold cdim; omega

theorem cdim_le_finrank (V A : Submodule F E) : cdim V A ≤ finrank F V := Nat.sub_le _ _

theorem cdim_top (V : Submodule F E) : cdim V ⊤ = 0 := by
  unfold cdim; rw [top_inf_eq]; omega

theorem cdim_of_le {V A : Submodule F E} (h : V ≤ A) : cdim V A = 0 := by
  unfold cdim; rw [inf_eq_right.2 h]; omega

theorem cdim_inf_self (V A : Submodule F E) : cdim V (A ⊓ V) = cdim V A := by
  unfold cdim; rw [inf_assoc, inf_idem]

theorem cdim_inf_self' (V A : Submodule F E) : cdim V (V ⊓ A) = cdim V A := by
  rw [inf_comm, cdim_inf_self]

/-- Chain rule: `codim_V (A ⊓ V') ≤ codim_V V' + codim_{V'} A`. -/
theorem cdim_chain (V V' A : Submodule F E) : cdim V (A ⊓ V') ≤ cdim V V' + cdim V' A := by
  have h1 : cdim V (A ⊓ V') ≤ cdim V (A ⊓ V' ⊓ V) := by rw [cdim_inf_self]
  have h2 : finrank F ↥(A ⊓ V' ⊓ V) + cdim (V' ⊓ V) A = finrank F ↥(V' ⊓ V) := by
    have := cdim_add (V' ⊓ V) A
    rw [← inf_assoc] at this
    omega
  have h3 := cdim_mono_left (inf_le_left : V' ⊓ V ≤ V') A
  have h4 := cdim_add V V'
  have h5 := cdim_add V (A ⊓ V')
  omega

theorem cdim_ker (V : Submodule F E) (ℓ : E →ₗ[F] E') :
    cdim V (LinearMap.ker ℓ) = finrank F ↥(V.map ℓ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (ℓ ∘ₗ V.subtype)
  have h2 : LinearMap.range (ℓ ∘ₗ V.subtype) = V.map ℓ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h3 : finrank F ↥(LinearMap.ker (ℓ ∘ₗ V.subtype)) = finrank F ↥(LinearMap.ker ℓ ⊓ V) := by
    rw [LinearMap.ker_comp, ← Submodule.finrank_map_subtype_eq V, Submodule.map_comap_subtype,
      inf_comm]
  rw [h2, h3] at h1
  have := cdim_add V (LinearMap.ker ℓ)
  omega

theorem cdim_inf_ker (V B : Submodule F E) (ℓ : E →ₗ[F] E') :
    cdim V (B ⊓ LinearMap.ker ℓ) ≤ cdim V B + finrank F ↥((B ⊓ V).map ℓ) := by
  have h1 := cdim_ker (B ⊓ V) ℓ
  have h2 := cdim_add (B ⊓ V) (LinearMap.ker ℓ)
  have h3 := cdim_add V (B ⊓ LinearMap.ker ℓ)
  have h4 := cdim_add V B
  have e : B ⊓ LinearMap.ker ℓ ⊓ V = LinearMap.ker ℓ ⊓ (B ⊓ V) := by
    rw [inf_comm B, inf_assoc]
  rw [e] at h3
  omega

theorem cdim_comap {V V' : Submodule F E} (M : E →ₗ[F] E) (hM : ∀ x ∈ V, M x ∈ V')
    (A : Submodule F E) : cdim V (A.comap M) ≤ cdim V' A := by
  set ℓ : E →ₗ[F] E ⧸ (A ⊓ V') := (A ⊓ V').mkQ ∘ₗ M with hℓ
  have h1 : LinearMap.ker ℓ ≤ A.comap M := by
    intro x hx
    rw [hℓ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    exact hx.1
  have h2 := cdim_anti V h1
  rw [cdim_ker] at h2
  have h3 : V.map ℓ ≤ V'.map (A ⊓ V').mkQ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨M x, hM x hx, rfl⟩
  have h4 := cdim_ker V' (A ⊓ V').mkQ
  rw [Submodule.ker_mkQ, cdim_inf_self] at h4
  have h5 := Submodule.finrank_mono h3
  omega

/-- Training identity: adjoining `B` to the kernel lowers the codimension of `A` by the
codimension of `A ⊔ B` (inside `V`). -/
theorem cdim_sub (V A B : Submodule F E) :
    cdim V A = cdim (V ⊓ B) A + cdim V ((A ⊓ V) ⊔ (B ⊓ V)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ V) (B ⊓ V)
  have h2 : ((A ⊓ V) ⊔ (B ⊓ V)) ⊓ V = (A ⊓ V) ⊔ (B ⊓ V) :=
    inf_eq_left.2 (sup_le inf_le_right inf_le_right)
  have h3 : (A ⊓ V) ⊓ (B ⊓ V) = A ⊓ (V ⊓ B) := by
    rw [inf_comm B V, ← inf_assoc, inf_assoc A V V, inf_idem, inf_assoc]
  have h4 := cdim_add V A
  have h5 := cdim_add (V ⊓ B) A
  have h6 := cdim_add V ((A ⊓ V) ⊔ (B ⊓ V))
  have h7 : finrank F ↥(V ⊓ B) = finrank F ↥(B ⊓ V) := by rw [inf_comm]
  rw [h2] at h6
  rw [h3] at h1
  omega

/-- A subspace of small codimension on which `ℓ` vanishes inside `S`. -/
theorem exists_ker_on (ℓ : E →ₗ[F] E') (S : Submodule F E) :
    ∃ N : Submodule F E, (∀ x ∈ N, x ∈ S → ℓ x = 0) ∧
      ∀ V : Submodule F E, cdim V N ≤ finrank F ↥(S.map ℓ) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective S.subtype (Submodule.ker_subtype S)
  have hg' : ∀ x : S, g x = x := fun x => by
    have := congrArg (fun f => f x) hg
    simpa using this
  refine ⟨LinearMap.ker (ℓ ∘ₗ S.subtype ∘ₗ g), fun x hx hS => ?_, fun V => ?_⟩
  · have h1 : ℓ (S.subtype (g x)) = 0 := hx
    have h2 := hg' ⟨x, hS⟩
    rw [h2] at h1
    exact h1
  · rw [cdim_ker]
    apply Submodule.finrank_mono
    rintro _ ⟨x, -, rfl⟩
    exact ⟨g x, (g x).2, rfl⟩

/-- **Shift endomorphism** (dual form of the shift removal): `M` maps into `B` and
`x - M x ∈ A` on `A ⊔ B`. -/
theorem exists_shift (A B : Submodule F E) :
    ∃ M : E →ₗ[F] E, (∀ x, M x ∈ B) ∧ ∀ x ∈ A ⊔ B, x - M x ∈ A := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (A ⊓ B)
  set C : Submodule F E := C₀ ⊓ A with hC
  have hsup : C ⊔ (A ⊓ B) = A := by
    rw [hC, sup_comm, ← sup_inf_assoc_of_le C₀ (inf_le_left : A ⊓ B ≤ A), hC₀.sup_eq_top,
      top_inf_eq]
  have hinf : C ⊓ (A ⊓ B) = ⊥ := by
    rw [hC, inf_assoc, inf_comm A (A ⊓ B), inf_assoc, inf_comm B A, ← inf_assoc A A, inf_idem,
      inf_comm C₀, hC₀.inf_eq_bot]
  have hdisj : Disjoint C B := by
    rw [disjoint_iff, eq_bot_iff, ← hinf]
    exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  obtain ⟨D, hCD, hcompl⟩ := hdisj.exists_isCompl
  -- `D ⊕ B = E`; `M` is the projection onto `B` along `D`
  have hc : IsCompl B D := hcompl.symm
  refine ⟨B.subtype ∘ₗ Submodule.projectionOnto B D hc, fun x => ?_, fun x hx => ?_⟩
  · exact (Submodule.projectionOnto B D hc x).2
  · have hAB : A ⊔ B = C ⊔ B := by
      rw [← hsup, sup_assoc, sup_eq_right.2 (inf_le_right : A ⊓ B ≤ B)]
    rw [hAB] at hx
    obtain ⟨c, hc', b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have h1 : Submodule.projectionOnto B D hc c = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff hc).2 (hCD hc')
    have h2 : Submodule.projectionOnto B D hc b = ⟨b, hb⟩ :=
      Submodule.projectionOnto_apply_left hc ⟨b, hb⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, map_add, h1, h2,
      Submodule.subtype_apply]
    simpa using (inf_le_right : C ≤ A) hc'

end Cdim

/-! ### Generic training and averaging -/

/-- **Training, generic potential form**: `Φ s i ≥ 0` is a potential of sample `i` after training
on the set `s`; starting from `s₀` with `Φ s₀ i ≤ R`, at most `⌈1/β⌉` further training samples
make the mean drop of the potential under one more sample at most `β R`. -/
theorem training_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Finset ι → ι → ℕ) (R : ℕ)
    (s₀ : Finset ι) (h₀ : ∀ i, Φ s₀ i ≤ R) (β : ℝ) (hβ : 0 < β) :
    ∃ s : Finset ι, s₀ ⊆ s ∧ s.card ≤ s₀.card + ⌈1 / β⌉₊ ∧
      ∑ i, ∑ j, ((Φ s i : ℝ) - Φ (insert j s) i) ≤ β * R * (Fintype.card ι : ℝ) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : ∀ n : ℕ, ∀ s : Finset ι,
      ∑ i, (Φ s i : ℝ) ≤ n * (β * R * N) →
      ∃ s' : Finset ι, s ⊆ s' ∧ s'.card ≤ s.card + n ∧
        ∑ i, ∑ j, ((Φ s' i : ℝ) - Φ (insert j s') i) ≤ β * R * N ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      refine ⟨s, subset_rfl, le_rfl, ?_⟩
      have h0 : ∀ i, (Φ s i : ℝ) = 0 := by
        have hs' : ∑ i, (Φ s i : ℝ) ≤ 0 := by simpa using hs
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.cast_nonneg _)).1
          (le_antisymm hs' (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _))
        exact fun i => this i (Finset.mem_univ i)
      have : ∑ i, ∑ j, ((Φ s i : ℝ) - Φ (insert j s) i) ≤ 0 :=
        Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => by
          rw [h0 i]
          have : (0 : ℝ) ≤ Φ (insert j s) i := Nat.cast_nonneg _
          linarith
      have h2 : 0 ≤ β * R * N ^ 2 := by positivity
      linarith
    | succ n ih =>
      intro s hs
      by_cases hgood : ∑ i, ∑ j, ((Φ s i : ℝ) - Φ (insert j s) i) ≤ β * R * N ^ 2
      · exact ⟨s, subset_rfl, by omega, hgood⟩
      · obtain ⟨j, hj⟩ : ∃ j, β * R * N < ∑ i, ((Φ s i : ℝ) - Φ (insert j s) i) := by
          by_contra hno
          push Not at hno
          apply hgood
          rw [Finset.sum_comm]
          calc ∑ j, ∑ i, ((Φ s i : ℝ) - Φ (insert j s) i)
              ≤ ∑ _j : ι, β * R * N := Finset.sum_le_sum fun j _ => hno j
            _ = β * R * N ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
              ring
        rw [Finset.sum_sub_distrib] at hj
        obtain ⟨s', hss, hc, hs'⟩ := ih (insert j s) (by
          push_cast at hs
          linarith)
        refine ⟨s', (Finset.subset_insert j s).trans hss, ?_, hs'⟩
        have := Finset.card_insert_le j s
        omega
  obtain ⟨s', hss, hc, hs'⟩ := key ⌈1 / β⌉₊ s₀ (by
    have h1 : ∑ i, (Φ s₀ i : ℝ) ≤ ∑ _i : ι, (R : ℝ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast h₀ i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN] at h1
    have h2 : 1 / β ≤ (⌈1 / β⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : 1 ≤ (⌈1 / β⌉₊ : ℝ) * β := by
      rw [div_le_iff₀ hβ] at h2
      exact h2
    have h4 : 0 ≤ (R : ℝ) * N := mul_nonneg hR0 hN0
    nlinarith)
  exact ⟨s', hss, hc, hs'⟩

theorem exists_le_avg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ)
    (h : ∑ i, f i ≤ Fintype.card ι * c) : ∃ i, f i ≤ c := by
  by_contra hno
  push Not at hno
  have h2 : ∑ _i : ι, c < ∑ i, f i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hno i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

/-! ### Boxes, binary systems, slope -/

section Box

variable {F : Type*} [Field F] {G : Fin 3 → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]
  [∀ i, FiniteDimensional F (G i)]

/-- A product of subspaces. -/
abbrev Box (F : Type*) [Field F] (G : Fin 3 → Type*) [∀ i, AddCommGroup (G i)]
    [∀ i, Module F (G i)] := ∀ i, Submodule F (G i)

def InBox (N : Box F G) (x : ∀ i, G i) : Prop := ∀ i, x i ∈ N i

/-- Total codimension of the box `N ⊓ Y` in the box `Y`. -/
def cd (Y N : Box F G) : ℕ := ∑ i, cdim (Y i) (N i)

theorem cd_inf_le (Y N N' : Box F G) : cd Y (fun i => N i ⊓ N' i) ≤ cd Y N + cd Y N' := by
  unfold cd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => cdim_inf_le _ _ _

theorem cd_mono_left {Y Y' : Box F G} (h : ∀ i, Y' i ≤ Y i) (N : Box F G) : cd Y' N ≤ cd Y N :=
  Finset.sum_le_sum fun i _ => cdim_mono_left (h i) _

theorem cd_anti (Y : Box F G) {N N' : Box F G} (h : ∀ i, N i ≤ N' i) : cd Y N' ≤ cd Y N :=
  Finset.sum_le_sum fun i _ => cdim_anti _ (h i)

/-- A list of fixed binary forms: `φ j` is a bilinear form in the two slots other than `v j`. -/
structure Sys (F : Type*) [Field F] (G : Fin 3 → Type*) [∀ i, AddCommGroup (G i)]
    [∀ i, Module F (G i)] (ι : Type*) where
  v : ι → Fin 3
  φ : ι → (∀ i, G i) → F
  indep : ∀ j x y, (∀ i, i ≠ v j → x i = y i) → φ j x = φ j y
  lin : ∀ j i, i ≠ v j → ∀ x, IsLinearMap F (fun y => φ j (Function.update x i y))

variable {ι : Type*} [Fintype ι]

/-- The form of a label. -/
def Sys.Qf (S : Sys F G ι) (c : ι → F) : (∀ i, G i) → F := fun x => ∑ j, c j * S.φ j x

/-- The element of the binary ideal with coefficient maps `τ`. -/
def Sys.Phi (S : Sys F G ι) (τ : ∀ u, G u →ₗ[F] (ι → F)) : (∀ i, G i) → F :=
  fun x => ∑ j, τ (S.v j) (x (S.v j)) j * S.φ j x

/-- Labels of the pair complementary to the slot `u`. -/
def Sys.supp (S : Sys F G ι) (u : Fin 3) : Submodule F (ι → F) where
  carrier := {c | ∀ j, S.v j ≠ u → c j = 0}
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun j _ => rfl
  smul_mem' := fun c x hx j hj => by simp [hx j hj]

theorem Sys.mem_supp (S : Sys F G ι) (u : Fin 3) (c : ι → F) :
    c ∈ S.supp u ↔ ∀ j, S.v j ≠ u → c j = 0 := Iff.rfl

/-- **Slope `L` on the box `Y`** of the label spaces `𝒬 u`: every `t`-dimensional subspace
(`t > 0`) contains a label whose form does not vanish on any sub-box of `Y` of codimension
`≤ L t`. -/
def Sys.Slope (S : Sys F G ι) (𝒬 : Fin 3 → Submodule F (ι → F)) (Y : Box F G) (L : ℝ) :
    Prop :=
  ∀ u, ∀ W : Submodule F (ι → F), W ≤ 𝒬 u → 0 < finrank F W →
    ∃ c ∈ W, ∀ N : Box F G, (∀ x, InBox N x → InBox Y x → S.Qf c x = 0) →
      L * finrank F W < cd Y N

/-- **Lemma Z / Lemma R, one pair** (dual form).  If `Φτ` vanishes whenever slot `u` is in `C` and
the other two slots are in `B ⊓ Y ⊓ ker τ`, then the rank of `τ u` on `C` is bounded through the
slope. -/
theorem Sys.pair_bound (S : Sys F G ι) {𝒬 : Fin 3 → Submodule F (ι → F)}
    (h𝒬 : ∀ u, 𝒬 u ≤ S.supp u) {Y : Box F G} {L : ℝ} (hs : S.Slope 𝒬 Y L)
    (τ : ∀ u, G u →ₗ[F] (ι → F)) (hτ : ∀ u y, τ u y ∈ 𝒬 u) (u : Fin 3)
    (C : Submodule F (G u)) (B : Box F G)
    (hv : ∀ x, x u ∈ C → (∀ j, j ≠ u → x j ∈ B j ∧ x j ∈ Y j ∧ τ j (x j) = 0) → S.Phi τ x = 0) :
    L * finrank F ↥(C.map (τ u)) ≤ ∑ j, if j = u then (0 : ℝ) else
      ((cdim (Y j) (B j) : ℝ) + finrank F ↥((B j ⊓ Y j).map (τ j))) := by
  classical
  rcases Nat.eq_zero_or_pos (finrank F ↥(C.map (τ u))) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  · obtain ⟨c, hc, hN⟩ := hs u (C.map (τ u)) (by rintro _ ⟨y, -, rfl⟩; exact hτ u y) hpos
    obtain ⟨x₀, hx₀, rfl⟩ := hc
    have key := hN (fun j => if j = u then ⊤ else B j ⊓ LinearMap.ker (τ j)) (fun x hxN hxY => by
      have hxj : ∀ j, j ≠ u → x j ∈ B j ∧ τ j (x j) = 0 := fun j hj => by
        have := hxN j
        simp only [hj, ite_false] at this
        exact ⟨this.1, LinearMap.mem_ker.1 this.2⟩
      have h1 := hv (Function.update x u x₀) (by simpa using hx₀) (fun j hj => by
        rw [Function.update_of_ne hj]
        exact ⟨(hxj j hj).1, hxY j, (hxj j hj).2⟩)
      unfold Sys.Qf
      rw [← h1]
      unfold Sys.Phi
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : S.v j = u
      · subst hj
        have e : S.φ j (Function.update x (S.v j) x₀) = S.φ j x :=
          S.indep j _ _ (fun i hi => by rw [Function.update_of_ne hi])
        rw [e, Function.update_self]
      · have hc0 : τ u x₀ j = 0 := (S.mem_supp u _).1 (h𝒬 u (hτ u x₀)) j hj
        have h2 : τ (S.v j) (Function.update x u x₀ (S.v j)) = 0 := by
          rw [Function.update_of_ne hj]
          exact (hxj _ hj).2
        rw [hc0, h2]
        simp)
    refine key.le.trans ?_
    unfold cd
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = u
    · subst hj
      simp [cdim_top]
    · simp only [hj, ite_false]
      exact_mod_cast cdim_inf_ker _ _ _

/-- **Lemma R for `|S| ≥ 2`** (dual form): an element `Φτ` of the binary ideal which vanishes on
`N ⊓ Y` whenever two slots lie in `K` vanishes on a sub-box `N'` of `N`, with
`L (codim N' - codim N) ≤ 6 (codim_{Y_r} Y + codim_Y N + codim_Y K)`. -/
theorem Sys.lemmaR2 (S : Sys F G ι) {𝒬 : Fin 3 → Submodule F (ι → F)}
    (h𝒬 : ∀ u, 𝒬 u ≤ S.supp u) {Yr : Box F G} {L : ℝ} (hs : S.Slope 𝒬 Yr L) (hL : 5 ≤ L)
    (τ : ∀ u, G u →ₗ[F] (ι → F)) (hτ : ∀ u y, τ u y ∈ 𝒬 u) (Y N K : Box F G)
    (hY : ∀ i, Y i ≤ Yr i)
    (hv : ∀ x, InBox N x → InBox Y x → (∃ i j, i ≠ j ∧ x i ∈ K i ∧ x j ∈ K j) →
      S.Phi τ x = 0) :
    ∃ N' : Box F G, (∀ i, N' i ≤ N i) ∧ (∀ x, InBox N' x → S.Phi τ x = 0) ∧
      L * ((cd Y N' : ℝ) - cd Y N) ≤ 6 * ((cd Yr Y : ℝ) + cd Y N + cd Y K) := by
  classical
  set B : Box F G := fun j => N j ⊓ Y j ⊓ K j with hB
  have hBm : ∀ j, (finrank F ↥((B j ⊓ Yr j).map (τ j)) : ℝ) ≤ finrank F ↥((B j).map (τ j)) :=
    fun j => by exact_mod_cast Submodule.finrank_mono (Submodule.map_mono inf_le_left)
  have hmem : ∀ x : ∀ i, G i, ∀ j, x j ∈ B j → x j ∈ N j ∧ x j ∈ Y j ∧ x j ∈ K j :=
    fun x j h => ⟨h.1.1, h.1.2, h.2⟩
  have h1 : ∀ u, L * finrank F ↥((B u).map (τ u)) ≤ ∑ j, if j = u then (0 : ℝ) else
      ((cdim (Yr j) (B j) : ℝ) + finrank F ↥((B j ⊓ Yr j).map (τ j))) := fun u =>
    S.pair_bound h𝒬 hs τ hτ u (B u) B (fun x hxu hx => by
      have hall : ∀ j, x j ∈ B j := fun j => by
        by_cases hj : j = u
        · subst hj; exact hxu
        · exact (hx j hj).1
      exact hv x (fun j => (hmem x j (hall j)).1) (fun j => (hmem x j (hall j)).2.1)
        ⟨0, 1, by decide, (hmem x 0 (hall 0)).2.2, (hmem x 1 (hall 1)).2.2⟩)
  have h2 : ∀ u, L * finrank F ↥((N u ⊓ Y u).map (τ u)) ≤ ∑ j, if j = u then (0 : ℝ) else
      ((cdim (Yr j) (B j) : ℝ) + finrank F ↥((B j ⊓ Yr j).map (τ j))) := fun u =>
    S.pair_bound h𝒬 hs τ hτ u (N u ⊓ Y u) B (fun x hxu hx => by
      have hN : InBox N x := fun j => by
        by_cases hj : j = u
        · subst hj; exact hxu.1
        · exact (hmem x j (hx j hj).1).1
      have hYx : InBox Y x := fun j => by
        by_cases hj : j = u
        · subst hj; exact hxu.2
        · exact (hmem x j (hx j hj).1).2.1
      have hK : ∀ j, j ≠ u → x j ∈ K j := fun j hj => (hmem x j (hx j hj).1).2.2
      refine hv x hN hYx ?_
      fin_cases u
      · exact ⟨1, 2, by decide, hK 1 (by decide), hK 2 (by decide)⟩
      · exact ⟨0, 2, by decide, hK 0 (by decide), hK 2 (by decide)⟩
      · exact ⟨0, 1, by decide, hK 0 (by decide), hK 1 (by decide)⟩)
  have hc : ∀ j, (cdim (Yr j) (B j) : ℝ) ≤ cdim (Yr j) (Y j) + cdim (Y j) (N j) +
      cdim (Y j) (K j) := fun j => by
    have e : B j = (N j ⊓ K j) ⊓ Y j := by
      rw [hB]; ext x; simp only [Submodule.mem_inf]; tauto
    have h3 := cdim_chain (Yr j) (Y j) (N j ⊓ K j)
    have h4 := cdim_inf_le (Y j) (N j) (K j)
    rw [e]
    exact_mod_cast (by omega : cdim (Yr j) (N j ⊓ K j ⊓ Y j) ≤
      cdim (Yr j) (Y j) + cdim (Y j) (N j) + cdim (Y j) (K j))
  refine ⟨fun u => N u ⊓ LinearMap.ker (τ u), fun i => inf_le_left, fun x hx => ?_, ?_⟩
  · unfold Sys.Phi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : τ (S.v j) (x (S.v j)) = 0 := LinearMap.mem_ker.1 (hx (S.v j)).2
    rw [this]
    simp
  · have hν : ∀ u, (cdim (Y u) (N u ⊓ LinearMap.ker (τ u)) : ℝ) ≤ cdim (Y u) (N u) +
        finrank F ↥((N u ⊓ Y u).map (τ u)) := fun u => by exact_mod_cast cdim_inf_ker _ _ _
    have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
    have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
    have m0 := hBm 0; have m1 := hBm 1; have m2 := hBm 2
    have c0 := hc 0; have c1 := hc 1; have c2 := hc 2
    have n0 := hν 0; have n1 := hν 1; have n2 := hν 2
    simp only [Fin.sum_univ_three, Fin.isValue, ite_true,
      show ((1 : Fin 3) = 0) = False from by simp, show ((2 : Fin 3) = 0) = False from by simp,
      show ((0 : Fin 3) = 1) = False from by simp, show ((2 : Fin 3) = 1) = False from by simp,
      show ((0 : Fin 3) = 2) = False from by simp, show ((1 : Fin 3) = 2) = False from by simp,
      ite_false, zero_add, add_zero] at a0 a1 a2 b0 b1 b2
    unfold cd
    simp only [Fin.sum_univ_three]
    push_cast
    set ρ0 : ℝ := (finrank F ↥((B 0).map (τ 0)) : ℝ)
    set ρ1 : ℝ := (finrank F ↥((B 1).map (τ 1)) : ℝ)
    set ρ2 : ℝ := (finrank F ↥((B 2).map (τ 2)) : ℝ)
    have hρ0 : 0 ≤ ρ0 := Nat.cast_nonneg _
    have hρ1 : 0 ≤ ρ1 := Nat.cast_nonneg _
    have hρ2 : 0 ≤ ρ2 := Nat.cast_nonneg _
    have hρ : 3 * (ρ0 + ρ1 + ρ2) ≤ 2 * ((cdim (Yr 0) (B 0) : ℝ) + cdim (Yr 1) (B 1) +
        cdim (Yr 2) (B 2)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ L - 5) (by linarith : 0 ≤ ρ0 + ρ1 + ρ2)
      nlinarith
    have hL0 : (0 : ℝ) ≤ L := by linarith
    have hd : L * (((cdim (Y 0) (N 0 ⊓ LinearMap.ker (τ 0)) : ℝ) +
        cdim (Y 1) (N 1 ⊓ LinearMap.ker (τ 1)) + cdim (Y 2) (N 2 ⊓ LinearMap.ker (τ 2))) -
        ((cdim (Y 0) (N 0) : ℝ) + cdim (Y 1) (N 1) + cdim (Y 2) (N 2))) ≤
        L * ((finrank F ↥((N 0 ⊓ Y 0).map (τ 0)) : ℝ) + finrank F ↥((N 1 ⊓ Y 1).map (τ 1)) +
          finrank F ↥((N 2 ⊓ Y 2).map (τ 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0
    linarith

end Box

end RestrictedKAP.PIT.RanSteps.Three
