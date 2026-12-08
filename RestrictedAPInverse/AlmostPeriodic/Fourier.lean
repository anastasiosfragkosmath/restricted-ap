module

public import RestrictedAPInverse.Multilinear.Character
public import RestrictedAPInverse.AlmostPeriodic.Counting

/-!
# Fourier analysis on a finite `F_p`-vector space
[SchSis] definition of the Fourier transform (`arXiv:1408.2568v1/main.tex` L534-L545), instance: the finite abelian group `G` is an
abstract finite `F_p`-vector space (`p` prime) and the dual group `Ĝ` is realised as
`Module.Dual (ZMod p) G`, the character attached to `ξ` being `x ↦ ep p (ξ x)` (`ep` is the
frozen `e_p(t) = exp(2πi t/p)`).  For `f : G → ℝ` the Fourier transform is
`f̂(ξ) = ∑_x f(x) conj(ep p (ξ x))` (`fourierR`), and we prove exactly the three identities the route needs:

* Fourier inversion `f(x) = 𝔼_ξ f̂(ξ) e_p(ξ x)` (`fourierR_inversion`);
* Parseval `∑_x |f(x)|² = 𝔼_ξ |f̂(ξ)|²` (`parseval_fourierR`);
* the convolution identity `(f*g)^ = f̂ ĝ` (`fourierR_convFn`).

The statement of these three identities is "orthogonality of characters, summed over the dual";
`sum_ep_dual` is that orthogonality (it uses `expect_ep_addMonoidHom`, package 0) together with `|Ĝ| = |G|`
(`card_dual`).
-/

@[expose] public noncomputable section

open Finset
open scoped ComplexConjugate

namespace RestrictedAPInverse.AlmostPeriodic

section fourier

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]

instance instFiniteDual : Finite (Module.Dual (ZMod p) G) :=
  Finite.of_injective (fun φ : Module.Dual (ZMod p) G => (φ : G → ZMod p)) DFunLike.coe_injective

instance instFintypeDual : Fintype (Module.Dual (ZMod p) G) := Fintype.ofFinite _

/-- `|Ĝ| = |G|` for the dual of a finite `F_p`-vector space. -/
lemma card_dual : Fintype.card (Module.Dual (ZMod p) G) = Fintype.card G := by
  have e : G ≃ₗ[ZMod p] Module.Dual (ZMod p) G :=
    (Module.Free.chooseBasis (ZMod p) G).toDualEquiv
  exact (Fintype.card_congr e.toEquiv).symm

/-- Orthogonality of characters, summed over the dual group:
`∑_ξ e_p(ξ x) = |G|` if `x = 0` and `0` otherwise. -/
lemma sum_ep_dual (x : G) :
    ∑ ξ : Module.Dual (ZMod p) G, ep p (ξ x) = if x = 0 then (Fintype.card G : ℂ) else 0 := by
  classical
  let ℓ : Module.Dual (ZMod p) G →+ ZMod p :=
    { toFun := fun ξ => ξ x
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have h := expect_ep_addMonoidHom (p := p) ℓ
  have hℓ : ℓ = 0 ↔ x = 0 := by
    constructor
    · intro hl
      rw [← Module.forall_dual_apply_eq_zero_iff (ZMod p) x]
      intro φ
      exact congrArg (fun f : Module.Dual (ZMod p) G →+ ZMod p => f φ) hl
    · rintro rfl
      ext φ
      simp [ℓ]
  have hcard : (Fintype.card (Module.Dual (ZMod p) G) : ℂ) ≠ 0 := by
    rw [card_dual]; exact_mod_cast Fintype.card_ne_zero
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h
  have h' : ∑ ξ : Module.Dual (ZMod p) G, ep p (ξ x) =
      (if ℓ = 0 then (1 : ℂ) else 0) * (Fintype.card (Module.Dual (ZMod p) G) : ℂ) := by
    rw [← h]; field_simp; rfl
  rw [h', card_dual]
  simp only [hℓ]
  split_ifs <;> simp

/-- The Fourier transform of a real function on `G`: `f̂(ξ) = ∑_x f(x) conj(e_p(ξ x))`. -/
def fourierR (f : G → ℝ) (ξ : Module.Dual (ZMod p) G) : ℂ :=
  ∑ x, (f x : ℂ) * conj (ep p (ξ x))

lemma fourierR_def (f : G → ℝ) (ξ : Module.Dual (ZMod p) G) :
    fourierR f ξ = ∑ x, (f x : ℂ) * conj (ep p (ξ x)) := rfl

lemma ep_mul_conj_ep (a b : ZMod p) : ep p a * conj (ep p b) = ep p (a - b) := by
  rw [conj_ep, ← ep_add, sub_eq_add_neg]

/-- **Fourier inversion** (`SchSis.def-fourier-transform`, first identity): `f(x) = 𝔼_ξ f̂(ξ) e_p(ξ x)`. -/
theorem fourierR_inversion (f : G → ℝ) (x : G) :
    (f x : ℂ) = (∑ ξ : Module.Dual (ZMod p) G, fourierR f ξ * ep p (ξ x)) / (Fintype.card G : ℂ) := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_div_iff hcard]
  have h1 : ∑ ξ : Module.Dual (ZMod p) G, fourierR f ξ * ep p (ξ x) =
      ∑ y, (f y : ℂ) * ∑ ξ : Module.Dual (ZMod p) G, ep p (ξ (x - y)) := by
    simp_rw [fourierR_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [map_sub, ← ep_mul_conj_ep]
    ring
  rw [h1]
  simp_rw [sum_ep_dual, sub_eq_zero]
  simp [mul_comm]

/-- **Parseval** (`SchSis.def-fourier-transform`, second identity):
`∑_x |f(x)|² = 𝔼_ξ |f̂(ξ)|²`. -/
theorem parseval_fourierR (f : G → ℝ) :
    ((∑ ξ : Module.Dual (ZMod p) G, ‖fourierR f ξ‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card G : ℂ) * ((∑ x, (f x) ^ 2 : ℝ) : ℂ) := by
  classical
  have h1 : ∀ ξ : Module.Dual (ZMod p) G, ((‖fourierR f ξ‖ ^ 2 : ℝ) : ℂ) =
      fourierR f ξ * conj (fourierR f ξ) := fun ξ => by
    rw [Complex.mul_conj']; norm_cast
  simp_rw [Complex.ofReal_sum, h1]
  have h2 : ∀ ξ : Module.Dual (ZMod p) G, fourierR f ξ * conj (fourierR f ξ) =
      ∑ y, ∑ z, (f y : ℂ) * (f z : ℂ) * ep p (ξ (z - y)) := fun ξ => by
    simp_rw [fourierR_def, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [map_sub, ← ep_mul_conj_ep]
    ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ y, ∑ ξ : Module.Dual (ZMod p) G, ∑ z, (f y : ℂ) * (f z : ℂ) * ep p (ξ (z - y)) =
      (Fintype.card G : ℂ) * (f y : ℂ) * (f y : ℂ) := fun y => by
    rw [Finset.sum_comm]
    have : ∀ z, ∑ ξ : Module.Dual (ZMod p) G, (f y : ℂ) * (f z : ℂ) * ep p (ξ (z - y)) =
        (f y : ℂ) * (f z : ℂ) * (if z = y then (Fintype.card G : ℂ) else 0) := fun z => by
      rw [← Finset.mul_sum, sum_ep_dual]
      simp only [sub_eq_zero]
    simp_rw [this]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  simp_rw [h3]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **Convolution identity** (`SchSis.def-fourier-transform`, third identity): `(f*g)^ = f̂ ĝ`, for the
convolution `f * g (x) = ∑_y f(y) g(x - y)` (`convFn`). -/
theorem fourierR_convFn (f g : G → ℝ) (ξ : Module.Dual (ZMod p) G) :
    fourierR (convFn f g) ξ = fourierR f ξ * fourierR g ξ := by
  classical
  unfold fourierR convFn
  simp_rw [Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  -- ∑_x f y * g (x - y) * conj ep (ξ x) = ∑_w f y conj ep(ξ y) g w conj ep (ξ w)
  rw [← Equiv.sum_comp (Equiv.addRight y)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, map_add, ep_add, map_mul, Complex.ofReal_mul]
  ring

/-- Trivial bound `|1̂_A(ξ)| ≤ |A|`. -/
lemma norm_fourierR_indicatorFn_le (A : Finset G) (ξ : Module.Dual (ZMod p) G) :
    ‖fourierR (indicatorFn A) ξ‖ ≤ A.card := by
  unfold fourierR
  calc ‖∑ x, ((indicatorFn A x : ℝ) : ℂ) * conj (ep p (ξ x))‖
      ≤ ∑ x, ‖((indicatorFn A x : ℝ) : ℂ) * conj (ep p (ξ x))‖ := norm_sum_le _ _
    _ = ∑ x, indicatorFn A x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, Complex.norm_conj, norm_ep, mul_one, Complex.norm_real]
        unfold indicatorFn; split_ifs <;> simp
    _ = A.card := by
        have := indicatorFn_mul_sum A (fun _ => (1 : ℝ))
        simpa using this

/-- Parseval for an indicator: `𝔼_ξ |1̂_A(ξ)|² = |A|`. -/
lemma sum_norm_sq_fourierR_indicatorFn (A : Finset G) :
    ∑ ξ : Module.Dual (ZMod p) G, ‖fourierR (indicatorFn A) ξ‖ ^ 2 = Fintype.card G * A.card := by
  have h := parseval_fourierR (p := p) (indicatorFn A)
  have hs : ∑ x, (indicatorFn A x) ^ 2 = A.card := by
    have := indicatorFn_mul_sum A (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold indicatorFn; split_ifs <;> simp
  rw [hs] at h
  exact_mod_cast h

end fourier

end RestrictedAPInverse.AlmostPeriodic
