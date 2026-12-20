module

public import RestrictedKAP.PIT.Interpolation
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Probability.ProbabilityMassFunction.Monad
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace RestrictedKAP.PIT.Unary

lemma fibre_bound {Θ G : Type*} [AddCommGroup Θ] [Finite Θ] [AddCommGroup G] [Finite G]
    (Φ : Θ →+ G) (z : G) (Q B : Set G)
    (hQ : ∀ q ∈ Q, ∃ a b, a ∈ Φ.range ∧ b ∈ B ∧ q = a + b) :
    Nat.card {θ // Φ θ = z} * Nat.card Q ≤ Nat.card B * Nat.card Θ := by
  have h1 : Nat.card {θ // Φ θ = z} ≤ Nat.card Φ.ker := by
    by_cases hne : ∃ θ0, Φ θ0 = z
    · obtain ⟨θ0, h0⟩ := hne
      refine Nat.card_le_card_of_injective (fun θ => ⟨θ.1 - θ0, ?_⟩) ?_
      · simp [AddMonoidHom.mem_ker, θ.2, h0]
      · intro a b hab
        have := congrArg Subtype.val hab
        simpa [Subtype.ext_iff] using this
    · push Not at hne
      have : IsEmpty {θ // Φ θ = z} := ⟨fun θ => hne θ.1 θ.2⟩
      simp
  have h2 : Nat.card Q ≤ Nat.card Φ.range * Nat.card B := by
    classical
    choose! a b ha hb hab using hQ
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective
      (fun q => ((⟨a q.1, ha q.1 q.2⟩ : Φ.range), (⟨b q.1, hb q.1 q.2⟩ : B))) ?_
    intro q q' h
    have e1 := congrArg (fun t => (t.1 : G)) h
    have e2 := congrArg (fun t => (t.2 : G)) h
    simp only at e1 e2
    exact Subtype.ext (by rw [hab q.1 q.2, hab q'.1 q'.2, e1, e2])
  have h3 := AddSubgroup.card_ker_mul_card_range Φ
  calc Nat.card {θ // Φ θ = z} * Nat.card Q
      ≤ Nat.card Φ.ker * (Nat.card Φ.range * Nat.card B) := Nat.mul_le_mul h1 h2
    _ = (Nat.card Φ.ker * Nat.card Φ.range) * Nat.card B := by ring
    _ = Nat.card B * Nat.card Θ := by rw [h3]; ring


section Alg

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

lemma sum_extend {k r : ℕ} (ι : Fin k → Fin r) (hι : Function.Injective ι) (g : Fin k → F)
    (v : Fin r → V) :
    ∑ j : Fin r, (Function.extend ι g 0) j • v j = ∑ j' : Fin k, g j' • v (ι j') := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨ι, hι⟩))]
  · rw [Finset.sum_map]
    simp [hι.extend_apply]
  · intro j _ hj
    have : ¬ ∃ a, ι a = j := by
      rintro ⟨a, rfl⟩
      exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ a))
    rw [Function.extend_apply' _ _ _ this]
    simp

variable (K E : Submodule F V) (h : IsCompl K E)

/-- the projection onto `K` along `E`, as a map `V → V` -/
def pK : V →ₗ[F] V := K.subtype ∘ₗ K.projectionOnto E h

/-- the projection onto `E` along `K` -/
def pE : V →ₗ[F] E := E.projectionOnto K h.symm

lemma pK_add_pE (x : V) : pK K E h x + (pE K E h x : V) = x :=
  Submodule.projection_add_projection_eq_self h x

lemma pK_mem (x : V) : pK K E h x ∈ K := (K.projectionOnto E h x).2

/-- the chart attached to `θ : E → K` -/
def psi (θ : E →ₗ[F] K) : V →ₗ[F] V := pK K E h + K.subtype ∘ₗ θ ∘ₗ pE K E h

lemma psi_mem (θ : E →ₗ[F] K) (x : V) : psi K E h θ x ∈ K := by
  simp only [psi, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  exact K.add_mem (pK_mem K E h x) (θ _).2

lemma sub_psi (θ : E →ₗ[F] K) (x : V) :
    x - psi K E h θ x = (pE K E h x : V) - θ (pE K E h x) := by
  simp only [psi, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  have hx := pK_add_pE K E h x
  generalize pK K E h x = a at *
  generalize ((pE K E h) x : V) = b at *
  rw [← hx]; abel

/-- the set of `m`-tuples in the image of the coefficient matrix `c` -/
def Qc {m r : ℕ} (c : Fin m → Fin r → F) : Set (Fin m → V) :=
  {S | ∃ u : Fin r → V, ∀ i, S i = ∑ j, c i j • u j}

variable [Fintype F] [Finite V]

instance finite_hom : Finite (E →ₗ[F] K) := by
  have : Module.Finite F E := Module.Finite.of_finite
  let b := Module.finBasis F E
  exact Finite.of_injective (fun θ : E →ₗ[F] K => fun j => θ (b j))
    (fun θ θ' h => b.ext fun j => congrFun h j)

lemma core (r : ℕ) (hk : Module.finrank F E ≤ r) (m : ℕ) (x : Fin m → V) :
    ∃ c : Fin m → Fin r → F,
      (∀ θ : E →ₗ[F] K, (fun i => x i - psi K E h θ (x i)) ∈ Qc (V := V) c) ∧
      ∀ z : Fin m → V,
        Nat.card {θ : E →ₗ[F] K // ∀ i, psi K E h θ (x i) = z i} * Nat.card (Qc (V := V) c) ≤
          Fintype.card F ^ (m * r) * Nat.card (E →ₗ[F] K) := by
  classical
  have : Module.Finite F E := Module.Finite.of_finite
  let b := Module.finBasis F E
  let ι : Fin (Module.finrank F E) → Fin r := Fin.castLE hk
  have hι : Function.Injective ι := Fin.castLE_injective hk
  refine ⟨fun i => Function.extend ι (fun j' => b.repr (pE K E h (x i)) j') 0, ?_, ?_⟩
  · intro θ
    refine ⟨Function.extend ι (fun j' => (b j' : V) - (θ (b j') : V)) 0, fun i => ?_⟩
    rw [sum_extend ι hι]
    simp only [hι.extend_apply]
    rw [sub_psi]
    have h1 := b.sum_repr (pE K E h (x i))
    generalize pE K E h (x i) = e at *
    have key : (e : V) - θ e =
        ((∑ j, b.repr e j • b j : E) : V) - θ (∑ j, b.repr e j • b j) := by rw [h1]
    rw [key]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_sub_distrib,
      smul_sub]
  · intro z
    let Φ : (E →ₗ[F] K) →+ (Fin m → V) :=
      AddMonoidHom.mk' (fun θ i => (θ (pE K E h (x i)) : V)) (by intro a b; ext i; simp)
    let B : Set (Fin m → V) := {S | ∀ i, S i ∈ E}
    have hB : Nat.card B ≤ Fintype.card F ^ (m * r) := by
      have h1 : Nat.card B ≤ Nat.card (Fin m → E) :=
        Nat.card_le_card_of_injective (fun S i => ⟨S.1 i, S.2 i⟩)
          (fun S S' hS => Subtype.ext (funext fun i => congrArg (fun t => (t i : V)) hS))
      have hE : Nat.card E = Fintype.card F ^ Module.finrank F E := by
        rw [Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card (α := F)]
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, hE,
        ← pow_mul] at h1
      refine h1.trans (Nat.pow_le_pow_right Fintype.card_pos ?_)
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
    have hz : Nat.card {θ : E →ₗ[F] K // ∀ i, psi K E h θ (x i) = z i} =
        Nat.card {θ // Φ θ = fun i => z i - pK K E h (x i)} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun θ => ?_)
      simp only [funext_iff, Φ, AddMonoidHom.mk'_apply, psi, LinearMap.add_apply,
        LinearMap.comp_apply, Submodule.subtype_apply]
      refine forall_congr' fun i => ?_
      rw [eq_sub_iff_add_eq', eq_comm]
    rw [hz]
    refine le_trans (fibre_bound Φ _ (Qc (V := V) _) B ?_) (Nat.mul_le_mul_right _ hB)
    rintro q ⟨u, hu⟩
    let θ : E →ₗ[F] K := b.constr F (fun j' => (⟨pK K E h (u (ι j')), pK_mem K E h _⟩ : K))
    refine ⟨Φ θ, fun i => ∑ j, (fun i => Function.extend ι (fun j' => b.repr (pE K E h (x i)) j') 0) i j • (pE K E h (u j) : V), ⟨θ, rfl⟩, ?_, ?_⟩
    · intro i
      exact Submodule.sum_mem _ fun j _ => E.smul_mem _ (pE K E h (u j)).2
    · funext i
      have hΦ : (Φ θ) i = ∑ j, Function.extend ι (fun j' => b.repr (pE K E h (x i)) j') 0 j •
          pK K E h (u j) := by
        rw [sum_extend ι hι (fun j' => b.repr (pE K E h (x i)) j') (fun j => pK K E h (u j))]
        simp only [Φ, AddMonoidHom.mk'_apply]
        have h1 := b.sum_repr (pE K E h (x i))
        generalize pE K E h (x i) = e at *
        have key : ((θ e : K) : V) = ((θ (∑ j, b.repr e j • b j) : K) : V) := by rw [h1]
        rw [key]
        simp [θ, map_sum, map_smul, Module.Basis.constr_basis]
      show q i = (Φ θ) i + _
      rw [hu i, hΦ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_add, pK_add_pE]


lemma sub_psi_sum {k : ℕ} (b : Module.Basis (Fin k) F E) (θ : E →ₗ[F] K) (x : V) :
    x - psi K E h θ x = ∑ j, b.repr (pE K E h x) j • ((b j : V) - (θ (b j) : V)) := by
  rw [sub_psi]
  have h1 := b.sum_repr (pE K E h x)
  generalize pE K E h x = e at *
  have key : (e : V) - θ e =
      ((∑ j, b.repr e j • b j : E) : V) - θ (∑ j, b.repr e j • b j) := by rw [h1]
  rw [key]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_sub_distrib,
    smul_sub]

end Alg

section PMFpart

/-- The uniform PMF on a finite nonempty type. -/
def unif (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  ⟨fun _ => (Fintype.card α : ℝ≥0∞)⁻¹, by
    have h1 : (∑ _a : α, (Fintype.card α : ℝ≥0∞)⁻¹) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)
    rw [← h1]
    exact hasSum_fintype _⟩

lemma unif_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    unif α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

/-- The random chart: `ψ = pK + θ ∘ pE` with `θ : E → K` uniform. -/
def chart (K E : Submodule (ZMod p) V) (h : IsCompl K E) : PMF (V →ₗ[ZMod p] V) :=
  letI : Fintype (E →ₗ[ZMod p] K) := Fintype.ofFinite _
  (unif (E →ₗ[ZMod p] K)).bind fun θ => PMF.pure (psi K E h θ)

lemma mem_support_chart (K E : Submodule (ZMod p) V) (h : IsCompl K E)
    (ψ : V →ₗ[ZMod p] V) : ψ ∈ (chart K E h).support ↔ ∃ θ, psi K E h θ = ψ := by
  classical
  unfold chart
  letI : Fintype (E →ₗ[ZMod p] K) := Fintype.ofFinite _
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine exists_congr fun θ => ?_
  simp only [PMF.mem_support_iff, unif_apply]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · intro h; exact ⟨by simp [Fintype.card_ne_zero], h.symm⟩

/-- The component of the reference law `σ`. -/
def sigmaComp {m r : ℕ} (c : Fin m → Fin r → ZMod p) (x : Fin m → V) : PMF (Fin m → V) :=
  letI : Fintype (Qc (V := V) c) := Fintype.ofFinite _
  haveI : Nonempty (Qc (V := V) c) := ⟨⟨0, ⟨0, by simp⟩⟩⟩
  (unif (Qc (V := V) c)).bind fun q => PMF.pure (x - q.1)

lemma sigmaComp_ge {m r : ℕ} (c : Fin m → Fin r → ZMod p) (x Y : Fin m → V)
    (hY : x - Y ∈ Qc (V := V) c) :
    ((Nat.card (Qc (V := V) c) : ℝ≥0∞))⁻¹ ≤ sigmaComp c x Y := by
  classical
  unfold sigmaComp
  letI : Fintype (Qc (V := V) c) := Fintype.ofFinite _
  rw [PMF.bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum (⟨x - Y, hY⟩ : Qc (V := V) c))
  simp [unif_apply, PMF.pure_apply, Nat.card_eq_fintype_card]


lemma chart_real (K E : Submodule (ZMod p) V) (h : IsCompl K E) (r : ℕ)
    (hk : Module.finrank (ZMod p) E ≤ r) (m : ℕ) (x : Fin m → V) :
    ∃ c : Fin m → Fin r → ZMod p, ∀ Y : Fin m → V,
      ((chart K E h).bind fun ψ => PMF.pure fun s => ψ (x s)) Y ≤
        (p : ℝ≥0∞) ^ (m * r) * sigmaComp c x Y := by
  classical
  obtain ⟨c, h1, h2⟩ := core K E h r hk m x
  refine ⟨c, fun Y => ?_⟩
  letI : Fintype (E →ₗ[ZMod p] K) := Fintype.ofFinite _
  unfold chart
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [unif_apply, PMF.pure_apply]
  by_cases hY : x - Y ∈ Qc (V := V) c
  · have hfib : Nat.card {θ : E →ₗ[ZMod p] K // ∀ i, psi K E h θ (x i) = Y i} =
        (Finset.univ.filter fun θ : E →ₗ[ZMod p] K => Y = fun s => psi K E h θ (x s)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext θ
      simp [funext_iff, eq_comm]
    have hmul := h2 Y
    rw [hfib] at hmul
    simp only [ZMod.card] at hmul
    rw [← Finset.mul_sum]
    have hQ := sigmaComp_ge c x Y hY
    refine le_trans ?_ (mul_le_mul' le_rfl hQ)
    set fib := (Finset.univ.filter fun θ : E →ₗ[ZMod p] K => Y = fun s => psi K E h θ (x s)).card
    set Θ := Nat.card (E →ₗ[ZMod p] K) with hΘ
    set q := Nat.card (Qc (V := V) c) with hq
    have hΘpos : 0 < Θ := Nat.card_pos
    have hqpos : 0 < q := by
      haveI : Nonempty (Qc (V := V) c) := ⟨⟨x - Y, hY⟩⟩
      exact Nat.card_pos
    have hmul' : (fib : ℝ≥0∞) * q ≤ (p : ℝ≥0∞) ^ (m * r) * Θ := by exact_mod_cast hmul
    have ht1 : (Θ : ℝ≥0∞) * (Θ : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hΘpos.ne') (by simp)
    have hq1 : (q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hqpos.ne') (by simp)
    refine le_trans (le_of_eq (?_ : _ = (Θ : ℝ≥0∞)⁻¹ * fib)) ?_
    · rw [← Nat.card_eq_fintype_card]
      congr 1
      simp only [fib]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun θ _ => ?_
      split_ifs <;> simp
    calc (Θ : ℝ≥0∞)⁻¹ * fib = (fib * q) * ((Θ : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
          calc (Θ : ℝ≥0∞)⁻¹ * fib = (Θ : ℝ≥0∞)⁻¹ * fib * (q * (q : ℝ≥0∞)⁻¹) := by rw [hq1, mul_one]
            _ = _ := by ring
      _ ≤ ((p : ℝ≥0∞) ^ (m * r) * Θ) * ((Θ : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by gcongr
      _ = (p : ℝ≥0∞) ^ (m * r) * (q : ℝ≥0∞)⁻¹ * (Θ * (Θ : ℝ≥0∞)⁻¹) := by ring
      _ = _ := by rw [ht1, mul_one]
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    intro θ _
    rw [if_neg, mul_zero]
    rintro rfl
    exact absurd (h1 θ) hY


lemma dom (r m : ℕ) (ρ : PMF (Fin m → V)) :
    ∃ σ : PMF (Fin m → V), ∀ (K E : Submodule (ZMod p) V) (h : IsCompl K E),
      Module.finrank (ZMod p) E ≤ r → ∀ Y : Fin m → V,
        (ρ.bind fun x => (chart K E h).bind fun ψ => PMF.pure fun s => ψ (x s)) Y ≤
          (p : ℝ≥0∞) ^ (2 * (m * r)) * σ Y := by
  classical
  refine ⟨(unif (Fin m → Fin r → ZMod p)).bind fun c => ρ.bind fun x => sigmaComp c x, ?_⟩
  intro K E h hk Y
  set C := Fin m → Fin r → ZMod p with hC
  choose cx hcx using fun x => chart_real K E h r hk m x
  have hN : (Fintype.card C : ℝ≥0∞) = (p : ℝ≥0∞) ^ (m * r) := by
    have : Fintype.card C = p ^ (m * r) := by
      simp [hC, Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm]
    rw [this]; push_cast; rfl
  have hσ : ((unif C).bind fun c => ρ.bind fun x => sigmaComp c x) Y =
      ∑' x, ρ x * ∑' c, unif C c * sigmaComp c x Y := by
    simp only [PMF.bind_apply]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => tsum_congr fun c => by ring
  rw [hσ, PMF.bind_apply]
  have hP : (p : ℝ≥0∞) ^ (2 * (m * r)) = (p : ℝ≥0∞) ^ (m * r) * (Fintype.card C : ℝ≥0∞) := by
    rw [hN, ← pow_add]; ring_nf
  rw [hP, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hNpos : (Fintype.card C : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)
  have h1 : sigmaComp (cx x) x Y ≤
      (Fintype.card C : ℝ≥0∞) * ∑' c, unif C c * sigmaComp c x Y := by
    calc sigmaComp (cx x) x Y
        = (Fintype.card C : ℝ≥0∞) * (unif C (cx x) * sigmaComp (cx x) x Y) := by
          rw [unif_apply, ← mul_assoc, hNpos, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun c => unif C c * sigmaComp c x Y) (cx x))
  calc ρ x * ((chart K E h).bind fun ψ => PMF.pure fun s => ψ (x s)) Y
      ≤ ρ x * ((p : ℝ≥0∞) ^ (m * r) * sigmaComp (cx x) x Y) :=
        mul_le_mul' le_rfl (hcx x Y)
    _ ≤ ρ x * ((p : ℝ≥0∞) ^ (m * r) * ((Fintype.card C : ℝ≥0∞) *
          ∑' c, unif C c * sigmaComp c x Y)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl h1)
    _ = _ := by ring


lemma exists_data {n : ℕ} (f : Fin n → V →ₗ[ZMod p] ZMod p) :
    ∃ (K E : Submodule (ZMod p) V) (_ : IsCompl K E), (∀ k, ∀ x ∈ K, f k x = 0) ∧
      Module.finrank (ZMod p) E ≤ n := by
  classical
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let Fm : V →ₗ[ZMod p] (Fin n → ZMod p) := LinearMap.pi f
  obtain ⟨E, h⟩ := Submodule.exists_isCompl (LinearMap.ker Fm)
  refine ⟨LinearMap.ker Fm, E, h, fun k x hx => ?_, ?_⟩
  · exact congrFun (LinearMap.mem_ker.mp hx) k
  · have h1 := Submodule.finrank_add_eq_of_isCompl h
    have h2 := LinearMap.finrank_range_add_finrank_ker Fm
    have h3 : Module.finrank (ZMod p) (LinearMap.range Fm) ≤ n := by
      have := Submodule.finrank_le (LinearMap.range Fm)
      simpa using this
    omega


/-- the extra-partition-rank clause of the unary chart (`d = 1`). -/
lemma chart_rank (K E : Submodule (ZMod p) V) (h : IsCompl K E) (θ : E →ₗ[ZMod p] K)
    {W : Type} [AddCommGroup W] [Module (ZMod p) W] (T : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p))
    (r : ℕ) (hk : Module.finrank (ZMod p) E ≤ r) :
    ExtraPartitionRankLE p (V := fun _ : Fin 1 => V)
      (fun x w => T (x 0) w - T (psi K E h θ (x 0)) w) r := by
  classical
  have : Module.Finite (ZMod p) E := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) E
  refine ⟨Module.finrank (ZMod p) E, hk, fun _ => ∅,
    fun s x w => T ((b s : V) - (θ (b s) : V)) w, fun s x => b.repr (pE K E h (x 0)) s,
    fun s => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · intro w
    exact ⟨fun _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  · intro x w w'
    simp only [map_sub, LinearMap.sub_apply, map_add]
  · refine ⟨fun x y hxy => ?_, fun i _ x a a' => ?_⟩
    · show b.repr (pE K E h (x 0)) s = b.repr (pE K E h (y 0)) s
      rw [hxy 0 (by simp)]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      simp
  · intro x w
    have := sub_psi_sum K E h b θ (x 0)
    show T (x 0) w - T (psi K E h θ (x 0)) w = _
    rw [← LinearMap.sub_apply, ← map_sub, this]
    simp [map_sum, mul_comm]

end PMFpart

/-- **Unary chart** (`d = 1`, `l = 1` case of [PIT26, Prop. 5.1], with no `R_q` hypothesis). -/
theorem unary_chart (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ (Cpd : ℕ) (Cm : ℕ → ℕ),
      ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (ε : Type) (n : ε → ℕ)
        (f : ∀ e, Fin (n e) → V →ₗ[ZMod p] ZMod p) (r : ℕ), (∀ e, n e ≤ r) →
        ∃ ψd : ε → PMF (V →ₗ[ZMod p] V),
          (∀ e, ∀ ψ ∈ (ψd e).support, ∀ k x, f e k (ψ x) = 0) ∧
          (∀ e, ∀ ψ ∈ (ψd e).support,
            ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Finite W]
              (T : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)),
              ∃ r' : ℕ, (r' : ℝ) ≤ Cpd * r ∧
                ExtraPartitionRankLE p (V := fun _ : Fin 1 => V)
                  (fun x w => T (x 0) w - T (ψ (x 0)) w) r') ∧
          (∀ (m : ℕ) (ρ : PMF (Fin m → V)),
            ∃ σ : PMF (Fin m → V), ∀ (e : ε) (y : Fin m → V),
              (ρ.bind fun x => (ψd e).bind fun ψ => PMF.pure fun s => ψ (x s)) y ≤
                (p : ℝ≥0∞) ^ (Cm m * (1 + r)) * σ y) := by
  refine ⟨1, fun m => 2 * m, ?_⟩
  intro V _ _ _ ε n f r hn
  choose K E h hK hE using fun e => exists_data (f e)
  refine ⟨fun e => chart (K e) (E e) (h e), ?_, ?_, ?_⟩
  · intro e ψ hψ k x
    obtain ⟨θ, rfl⟩ := (mem_support_chart _ _ _ _).mp hψ
    exact hK e k _ (psi_mem _ _ _ θ x)
  · intro e ψ hψ W _ _ _ T
    obtain ⟨θ, rfl⟩ := (mem_support_chart _ _ _ _).mp hψ
    exact ⟨r, by simp, chart_rank _ _ _ θ T r ((hE e).trans (hn e))⟩
  · intro m ρ
    obtain ⟨σ, hσ⟩ := dom (p := p) (V := V) r m ρ
    refine ⟨σ, fun e Y => (hσ (K e) (E e) (h e) ((hE e).trans (hn e)) Y).trans ?_⟩
    refine mul_le_mul' (pow_le_pow_right₀ ?_ ?_) le_rfl
    · exact_mod_cast (Fact.out : p.Prime).one_lt.le
    · nlinarith [Nat.zero_le (m * r), Nat.zero_le m]

end RestrictedKAP.PIT.Unary
