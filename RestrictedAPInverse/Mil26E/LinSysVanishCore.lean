module

public import RestrictedAPInverse.Mil26E.QuasiRest
public import RestrictedAPInverse.Extension.MainThmSlice
public import RestrictedAPInverse.Extension.Prelim
public import RestrictedAPInverse.Multilinear.Character
public import RestrictedAPInverse.Rank.Basic

/-!
# [Mil26] §3: analytic core of `lin-sys-vanishing`

Source passages (arXiv:2609.33733v2/multihom2.tex L1010-L1021) that the source does not argue in detail:

* `lin-sys-vanishing`, `apply-restriction-and-vanishing`, quasirandomness of the `2ℓ`-tuple of slices
  (L1014-L1016, the passage "by Lemma `quasirandomrest`", not argued in the source): `tuple_cs` and `tuple_bad_count`.
  The argument is the Cauchy-Schwarz step of `quasirandomrest` run on the parameter tuple `a ∈ A^J`: one differencing in a
  coordinate `i₀ ∈ I` of the support of the `ρ`'s (`expect_diff_sq`), after which the average over the parameters
  factorises over `j ∈ J` into indicators `1[G_j(·, x) ≡ 0]` of additive maps (`expect_ep_addMonoidHom`), and one
  nonzero factor is the single-parameter quasirandomness hypothesis;
* `lin-sys-vanishing`, `remove-biased-part`, reduction of "`σ` fails `η`-quasirandomness with respect to the other
  forms" to the bias of `σ` itself (point (a), not proved in the source): `dom_x`, Lovett's lemma
  (`MLExt.norm_bias_le_of_forms`) for forms on a coordinate set `I` plus forms on sets not containing `I`, and
  `bias_form_nonneg`, the bias of a form on a nonempty coordinate set is a nonnegative real.

Namespace `RestrictedAPInverse.Mil26E`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section Diff

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma sum_form_update_sub {κ : Type*} (s : Finset κ) (c : κ → ZMod p) (F : κ → (∀ i, G i) → ZMod p)
    (S : κ → Finset ι) (hF : ∀ k, IsFormOn p (S k) (F k)) (i₀ : ι) (x : ∀ i, G i) (t t' : G i₀) :
    ∑ k ∈ s, c k * F k (Function.update x i₀ t) - ∑ k ∈ s, c k * F k (Function.update x i₀ t') =
      ∑ k ∈ s, (if i₀ ∈ S k then c k else 0) * F k (Function.update x i₀ (t - t')) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, form_update_sub (hF k) i₀ x t t']
  split_ifs <;> simp

/-- Cauchy-Schwarz and one differencing step in the coordinate `i₀`: if `Φ` changes by a function `Φ'` of the
difference when `i₀` changes, then `‖𝔼 e(Φ)‖² ≤ Re 𝔼 e(Φ')`. -/
lemma expect_diff_sq {Φ Φ' : (∀ i, G i) → ZMod p} (i₀ : ι)
    (hd : ∀ (x : ∀ i, G i) (t t' : G i₀), Φ (Function.update x i₀ t) - Φ (Function.update x i₀ t') =
      Φ' (Function.update x i₀ (t - t'))) :
    ‖𝔼 x, ep p (Φ x)‖ ^ 2 ≤ (𝔼 x, ep p (Φ' x)).re := by
  set g : (∀ i, G i) → ℂ := fun w => 𝔼 t : G i₀, ep p (Φ (Function.update w i₀ t)) with hg
  have h1 : 𝔼 x, ep p (Φ x) = 𝔼 w, g w := (expect_expect_update i₀ (fun x => ep p (Φ x))).symm
  have h2 : ∀ w, ((‖g w‖ ^ 2 : ℝ) : ℂ) = 𝔼 s : G i₀, ep p (Φ' (Function.update w i₀ s)) := by
    intro w
    have e1 : (((‖g w‖ ^ 2 : ℝ)) : ℂ) = g w * conj (g w) := by
      rw [Complex.mul_conj']; push_cast; ring
    have e2 : conj (g w) = 𝔼 t' : G i₀, ep p (-Φ (Function.update w i₀ t')) := by
      rw [hg]
      simp only
      rw [map_expect]
      refine Finset.expect_congr rfl fun t' _ => ?_
      exact conj_ep p _
    rw [e1, e2, hg]
    simp only
    rw [Finset.expect_mul_expect]
    have h3 : ∀ t t' : G i₀, ep p (Φ (Function.update w i₀ t)) * ep p (-Φ (Function.update w i₀ t')) =
        ep p (Φ' (Function.update w i₀ (t - t'))) := by
      intro t t'
      rw [← ep_add, ← hd w t t']
      congr 1; ring
    simp_rw [h3]
    rw [Finset.expect_comm]
    have h4 : ∀ t' : G i₀, 𝔼 t : G i₀, ep p (Φ' (Function.update w i₀ (t - t'))) =
        𝔼 s : G i₀, ep p (Φ' (Function.update w i₀ s)) := fun t' =>
      Fintype.expect_equiv (Equiv.subRight t') _ _ (fun t => rfl)
    simp_rw [h4]
    simp
  have h5 : ‖𝔼 w, g w‖ ^ 2 ≤ 𝔼 w, ‖g w‖ ^ 2 := by
    calc ‖𝔼 w, g w‖ ^ 2 ≤ (𝔼 w, ‖g w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2
      _ = (𝔼 w, ‖g w‖ * 1) ^ 2 := by simp
      _ ≤ (𝔼 w, ‖g w‖ ^ 2) * 𝔼 w : ∀ i, G i, (1 : ℝ) ^ 2 := Finset.expect_mul_sq_le_sq_mul_sq _ _ _
      _ = 𝔼 w, ‖g w‖ ^ 2 := by simp
  have h6 : (𝔼 x, ep p (Φ' x)) = ((𝔼 w, ‖g w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← expect_expect_update i₀ (fun x => ep p (Φ' x))]
    push_cast
    refine Finset.expect_congr rfl fun w _ => ?_
    have := (h2 w).symm
    push_cast at this
    exact this
  rw [h6, Complex.ofReal_re, h1]
  exact h5

end Diff

section BiasForm

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The line map `t ↦ f (w with coordinate `i` replaced by `t`)` of a form is additive. -/
def lineAdd {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I)
    (w : ∀ i, G i) : G i →+ ZMod p :=
  AddMonoidHom.mk' (fun t => f (Function.update w i t)) (fun a b => hf.2 i hi w a b)

open Classical in
/-- The bias of a form on a nonempty coordinate set is a nonnegative real. -/
lemma bias_form_nonneg {I : Finset ι} (hI : I.Nonempty) {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    ∃ b : ℝ, 0 ≤ b ∧ 𝔼 x, ep p (f x) = b := by
  obtain ⟨i, hi⟩ := hI
  refine ⟨𝔼 w : ∀ i, G i, (if lineAdd hf hi w = 0 then (1 : ℝ) else 0),
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
  rw [← expect_expect_update i (fun x => ep p (f x))]
  push_cast
  refine Finset.expect_congr rfl fun w _ => ?_
  have h' : 𝔼 t : G i, ep p (f (Function.update w i t)) =
      if lineAdd hf hi w = 0 then 1 else 0 := expect_ep_addMonoidHom (lineAdd hf hi w)
  rw [h']
  split_ifs <;> simp

/-- An average of a function depending only on the coordinates in `S` is the average over the `S`-product. -/
lemma expect_slice (S : Finset ι) (w : ∀ i, G i) (H : (∀ i, G i) → ℂ)
    (hH : ∀ x y : ∀ i, G i, (∀ i ∈ S, x i = y i) → H x = H y) :
    𝔼 y, H y = 𝔼 q : (∀ i : S, G i.1), H (sext S w q) := by
  classical
  have h1 : ∀ y, H y = H (sext S w (S.restrict y)) := fun y =>
    hH _ _ (fun i hi => by rw [sext_restrict, Finset.piecewise_eq_of_mem _ _ _ hi])
  have h2 : 𝔼 y, H y = 𝔼 y, H (sext S w (S.restrict y)) := Finset.expect_congr rfl fun y _ => h1 y
  rw [h2]
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) G
  rw [Fintype.expect_equiv e (fun y => H (sext S w (S.restrict y))) (fun q => H (sext S w q.1))
    (fun y => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp [Finset.expect_const]

/-- Lovett's domination (`mlBias`) for a form on `I` plus forms on coordinate sets not containing `I`: the bias of the sum
is at most the bias of the top form. -/
lemma dom_x {I : Finset ι} (hI : I.Nonempty) {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    {C : Type} [Fintype C] (T : C → Finset ι) (hT : ∀ c, ¬ I ⊆ T c) (g : C → (∀ i, G i) → ZMod p)
    (hg : ∀ c, IsFormOn p (T c) (g c)) (ε : C → ZMod p) :
    ‖𝔼 x, ep p (f x + ∑ c, ε c * g c x)‖ ≤ ‖𝔼 x, ep p (f x)‖ := by
  classical
  set F : (∀ i, G i) → ℂ := fun x => ep p (f x + ∑ c, ε c * g c x) with hF
  have e1 : 𝔼 x, F x = 𝔼 w : ∀ i, G i, 𝔼 y : ∀ i, G i, F (I.piecewise y w) := by
    rw [Finset.expect_comm]
    exact (expect_expect_piecewise I F).symm
  have e2 : ∀ w : ∀ i, G i, ‖𝔼 y : ∀ i, G i, F (I.piecewise y w)‖ ≤ ‖𝔼 x, ep p (f x)‖ := by
    intro w
    have hH : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) →
        F (I.piecewise x w) = F (I.piecewise y w) := by
      intro x y h
      have hxy : I.piecewise x w = I.piecewise y w := by
        funext i
        by_cases hi : i ∈ I
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi, Finset.piecewise_eq_of_mem _ _ _ hi, h i hi]
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi]
      rw [hxy]
    rw [expect_slice I w (fun y => F (I.piecewise y w)) hH]
    have : Nonempty I := hI.to_subtype
    have hform : IsFormOn (ι := I) (G := fun i : I => G i.1) p Finset.univ (sliceForm I w f) :=
      by
        have h := isFormOn_sliceForm I w hf
        have e : I.subtype (· ∈ I) = Finset.univ := by ext i; simp
        rwa [e] at h
    have hT' : ∀ c, (T c).subtype (· ∈ I) ≠ Finset.univ := by
      intro c hc
      obtain ⟨i, hiI, hiT⟩ := Finset.not_subset.1 (hT c)
      have : (⟨i, hiI⟩ : I) ∈ (T c).subtype (· ∈ I) := by rw [hc]; exact Finset.mem_univ _
      exact hiT (Finset.mem_subtype.1 this)
    have hFc : ∀ c, IsFormOn (ι := I) (G := fun i : I => G i.1) p ((T c).subtype (· ∈ I))
        (fun q => ε c * sliceForm I w (g c) q) :=
      fun c => isFormOn_const_mul (isFormOn_sliceForm I w (hg c)) (ε c)
    have key := norm_bias_le_of_forms (ι := I) (G := fun i : I => G i.1) (sliceForm I w f) hform
      (fun c => (T c).subtype (· ∈ I)) hT' (fun c q => ε c * sliceForm I w (g c) q) hFc
    have hb : bias p f = bias (ι := I) (G := fun i : I => G i.1) p (sliceForm I w f) :=
      bias_sliceForm I w hf
    rw [← hb] at key
    refine le_trans (le_of_eq ?_) key
    congr 1
    refine Finset.expect_congr rfl fun q _ => ?_
    simp only [hF, sliceForm]
    have e3 : I.piecewise (sext I w q) w = sext I w q := by
      funext i
      by_cases hi : i ∈ I
      · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
      · simp [Finset.piecewise_eq_of_notMem _ _ _ hi, sext_of_notMem I w q hi]
    rw [e3]
  rw [e1]
  calc ‖𝔼 w : ∀ i, G i, 𝔼 y : ∀ i, G i, F (I.piecewise y w)‖
      ≤ 𝔼 w : ∀ i, G i, ‖𝔼 y : ∀ i, G i, F (I.piecewise y w)‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 w : ∀ i, G i, ‖𝔼 x, ep p (f x)‖ := Finset.expect_le_expect fun w _ => e2 w
    _ = ‖𝔼 x, ep p (f x)‖ := by simp

end BiasForm

section TupleCS

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {A : Type} [AddCommGroup A] [Fintype A]
  {J T E F : Type} [Fintype J] [DecidableEq J] [Fintype T] [Fintype E] [Fintype F]

lemma ep_sum_aux {κ : Type*} (s : Finset κ) (f : κ → ZMod p) :
    ep p (∑ k ∈ s, f k) = ∏ k ∈ s, ep p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, ep_add, ih]

lemma expect_pi_prod {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (f : J → A → ℂ) :
    𝔼 a : J → A, ∏ j, f j (a j) = ∏ j, 𝔼 a : A, f j a := by
  classical
  have h1 : ∑ a : J → A, ∏ j, f j (a j) = ∏ j, ∑ a : A, f j a := by
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  have h2 : ((Finset.univ : Finset (J → A)).card : ℂ) = ∏ j : J, ((Finset.univ : Finset A).card : ℂ) := by
    simp [Finset.card_univ]
  simp only [Finset.expect_eq_sum_div_card]
  rw [h1, h2, Finset.prod_div_distrib]

/-- The phase of a tuple: `∑_{j,t} ν_{j,t} ρ_t(a_j, x) + ∑_{j,c} ε_{j,c} e_c(a_j, x) + ∑_f δ_f h_f(x)`. -/
def tphase (ρ : T → A → (∀ i, G i) → ZMod p) (e : E → A → (∀ i, G i) → ZMod p)
    (h : F → (∀ i, G i) → ZMod p) (ν : J → T → ZMod p) (ε : J → E → ZMod p) (δ : F → ZMod p)
    (a : J → A) (x : ∀ i, G i) : ZMod p :=
  ∑ jt : J × T, ν jt.1 jt.2 * ρ jt.2 (a jt.1) x + ∑ jc : J × E, ε jc.1 jc.2 * e jc.2 (a jc.1) x +
    ∑ f, δ f * h f x

/-- **Quasirandomness of tuples of slices** (the passage from `quasirandomrest` to the `2ℓ`-tuple of
[Mil26] L1014-L1016, not argued in the source): if the forms `ρ_t(a, ·)` on `I ∋ i₀` are additive in the parameter `a`, and
`𝔼_{a,x} e(∑ ν_t ρ_t + ∑ ε_c e_c)` is `< η` for all `ν ≠ 0`, then for every nonzero coefficient system the
average over tuples `a` of the squared bias of the tuple phase is `< η`. -/
theorem tuple_cs {I : Finset ι} (hI : I.Nonempty)
    (ρ : T → A → (∀ i, G i) → ZMod p) (hρ : ∀ t a, IsFormOn p I (ρ t a))
    (hρa : ∀ t x (a b : A), ρ t (a + b) x = ρ t a x + ρ t b x)
    (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset ι) (he : ∀ c a, IsFormOn p (Te c) (e c a))
    (hea : ∀ c x (a b : A), e c (a + b) x = e c a x + e c b x)
    (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset ι) (hh : ∀ f, IsFormOn p (Th f) (h f))
    (η : ℝ)
    (hq : ∀ ν : T → ZMod p, ν ≠ 0 → ∀ ε : E → ZMod p,
      ‖𝔼 a : A, 𝔼 x, ep p (∑ t, ν t * ρ t a x + ∑ c, ε c * e c a x)‖ < η)
    (ν : J → T → ZMod p) (hν : ν ≠ 0) (ε : J → E → ZMod p) (δ : F → ZMod p) :
    𝔼 a : J → A, ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ ^ 2 < η := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ν j₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hν (funext hcon)
  set ε' : J → E → ZMod p := fun j c => if i₀ ∈ Te c then ε j c else 0 with hε'
  set δ' : F → ZMod p := fun f => if i₀ ∈ Th f then δ f else 0 with hδ'
  -- step 1: differencing
  have hd : ∀ (a : J → A) (x : ∀ i, G i) (t t' : G i₀),
      tphase ρ e h ν ε δ a (Function.update x i₀ t) - tphase ρ e h ν ε δ a (Function.update x i₀ t') =
        tphase ρ e h ν ε' δ' a (Function.update x i₀ (t - t')) := by
    intro a x t t'
    have e1 := sum_form_update_sub (Finset.univ : Finset (J × T)) (fun jt => ν jt.1 jt.2)
      (fun jt => ρ jt.2 (a jt.1)) (fun _ => I) (fun jt => hρ jt.2 (a jt.1)) i₀ x t t'
    have e2 := sum_form_update_sub (Finset.univ : Finset (J × E)) (fun jc => ε jc.1 jc.2)
      (fun jc => e jc.2 (a jc.1)) (fun jc => Te jc.2) (fun jc => he jc.2 (a jc.1)) i₀ x t t'
    have e3 := sum_form_update_sub (Finset.univ : Finset F) δ h Th hh i₀ x t t'
    simp only [hi₀, ite_true] at e1
    unfold tphase
    rw [show ∀ (A1 A2 B1 B2 C1 C2 : ZMod p), A1 + B1 + C1 - (A2 + B2 + C2) =
        (A1 - A2) + (B1 - B2) + (C1 - C2) from fun _ _ _ _ _ _ => by ring, e1, e2, e3]
  have step1 : ∀ a : J → A, ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ ^ 2 ≤
      (𝔼 x, ep p (tphase ρ e h ν ε' δ' a x)).re := fun a => expect_diff_sq i₀ (hd a)
  -- step 2: average over the parameters
  set Gj : J → A → (∀ i, G i) → ZMod p := fun j a x =>
    ∑ t, ν j t * ρ t a x + ∑ c, ε' j c * e c a x with hGj
  have hGadd : ∀ j x (a b : A), Gj j (a + b) x = Gj j a x + Gj j b x := by
    intro j x a b
    simp only [hGj, hρa, hea, mul_add, Finset.sum_add_distrib]
    ring
  set εj : J → (∀ i, G i) → ℂ := fun j x => 𝔼 a : A, ep p (Gj j a x) with hεj
  have hεj01 : ∀ j x, εj j x = 0 ∨ εj j x = 1 := by
    intro j x
    let hom : A →+ ZMod p := AddMonoidHom.mk' (fun a => Gj j a x) (fun a b => hGadd j x a b)
    have := expect_ep_addMonoidHom hom
    have h' : εj j x = if hom = 0 then 1 else 0 := this
    rw [h']
    split_ifs
    · right; rfl
    · left; rfl
  have hfac : ∀ (a : J → A) (x : ∀ i, G i), ep p (tphase ρ e h ν ε' δ' a x) =
      ep p (∑ f, δ' f * h f x) * ∏ j, ep p (Gj j (a j) x) := by
    intro a x
    have : tphase ρ e h ν ε' δ' a x = ∑ f, δ' f * h f x + ∑ j, Gj j (a j) x := by
      unfold tphase
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [hGj, Finset.sum_add_distrib]
      ring
    rw [this, ep_add]
    congr 1
    exact ep_sum_aux _ _
  have hswap : 𝔼 a : J → A, 𝔼 x, ep p (tphase ρ e h ν ε' δ' a x) =
      𝔼 x, ep p (∑ f, δ' f * h f x) * ∏ j, εj j x := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp_rw [hfac, ← Finset.mul_expect]
    rw [expect_pi_prod (fun j a => ep p (Gj j a x))]
  -- step 3: the product of indicators is dominated by one factor
  have hone : ∀ j x, ‖εj j x‖ ≤ 1 := by
    intro j x
    rcases hεj01 j x with h0 | h0 <;> simp [h0]
  have hprod : ∀ x, ‖∏ j, εj j x‖ ≤ ‖εj j₀ x‖ := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun j => εj j x) (Finset.mem_univ j₀), norm_mul]
    have : ‖∏ j ∈ Finset.univ.erase j₀, εj j x‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hone j x)
    calc ‖εj j₀ x‖ * ‖∏ j ∈ Finset.univ.erase j₀, εj j x‖ ≤ ‖εj j₀ x‖ * 1 :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = ‖εj j₀ x‖ := mul_one _
  have hreal : ∀ x, εj j₀ x = ((‖εj j₀ x‖ : ℝ) : ℂ) := by
    intro x
    rcases hεj01 j₀ x with h0 | h0 <;> simp [h0]
  have hE : 𝔼 x, ‖εj j₀ x‖ < η := by
    have h1 : 𝔼 x, εj j₀ x = ((𝔼 x, ‖εj j₀ x‖ : ℝ) : ℂ) := by
      push_cast
      exact Finset.expect_congr rfl fun x _ => hreal x
    have h2 : 𝔼 x, εj j₀ x = 𝔼 a : A, 𝔼 x, ep p (Gj j₀ a x) := by
      simp only [hεj]
      exact Finset.expect_comm _ _ _
    have h3 := hq (ν j₀) hj₀ (ε' j₀)
    have h4 : ‖𝔼 x, εj j₀ x‖ = 𝔼 x, ‖εj j₀ x‖ := by
      rw [h1, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.expect_nonneg fun x _ => norm_nonneg _
    rw [← h4, h2]
    exact h3
  have hmain : (𝔼 a : J → A, 𝔼 x, ep p (tphase ρ e h ν ε' δ' a x)).re ≤ 𝔼 x, ‖εj j₀ x‖ := by
    rw [hswap]
    calc (𝔼 x, ep p (∑ f, δ' f * h f x) * ∏ j, εj j x).re ≤ ‖𝔼 x, ep p (∑ f, δ' f * h f x) * ∏ j, εj j x‖ :=
          Complex.re_le_norm _
      _ ≤ 𝔼 x, ‖ep p (∑ f, δ' f * h f x) * ∏ j, εj j x‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 x, ‖εj j₀ x‖ := by
          refine Finset.expect_le_expect fun x _ => ?_
          rw [norm_mul, norm_ep, one_mul]
          exact hprod x
  calc 𝔼 a : J → A, ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ ^ 2
      ≤ 𝔼 a : J → A, (𝔼 x, ep p (tphase ρ e h ν ε' δ' a x)).re :=
        Finset.expect_le_expect fun a _ => step1 a
    _ = (𝔼 a : J → A, 𝔼 x, ep p (tphase ρ e h ν ε' δ' a x)).re := by rw [Complex.re_expect]
    _ ≤ 𝔼 x, ‖εj j₀ x‖ := hmain
    _ < η := hE

/-- Markov: the number of `a` with `q ≤ g a` is at most `(η / q²) |α|` when `𝔼 g² < η`. -/
lemma card_filter_sq_le {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) (η q : ℝ) (hq : 0 < q)
    (hg : 𝔼 a, g a ^ 2 < η) :
    ((Finset.univ.filter fun a => q ≤ g a).card : ℝ) ≤ η / q ^ 2 * Fintype.card α := by
  classical
  have hq2 : 0 < q ^ 2 := by positivity
  have h1 : ((Finset.univ.filter fun a => q ≤ g a).card : ℝ) * q ^ 2 ≤ ∑ a, g a ^ 2 := by
    calc ((Finset.univ.filter fun a => q ≤ g a).card : ℝ) * q ^ 2
        = ∑ _a ∈ Finset.univ.filter fun a => q ≤ g a, q ^ 2 := by simp [Finset.sum_const]
      _ ≤ ∑ a ∈ Finset.univ.filter fun a => q ≤ g a, g a ^ 2 :=
          Finset.sum_le_sum fun a ha => by
            have := (Finset.mem_filter.1 ha).2
            nlinarith
      _ ≤ ∑ a, g a ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h2 : ∑ a, g a ^ 2 ≤ η * Fintype.card α := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_lt_iff₀ hcard] at hg
    exact hg.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hq2]
  nlinarith

open Classical in
/-- The number of tuples `a` for which some nonzero coefficient system gives a phase of bias `≥ q` is at most
`p^{|J||T| + |J||E| + |F|} (η / q²) |A|^{|J|}`. -/
theorem tuple_bad_count {I : Finset ι} (hI : I.Nonempty)
    (ρ : T → A → (∀ i, G i) → ZMod p) (hρ : ∀ t a, IsFormOn p I (ρ t a))
    (hρa : ∀ t x (a b : A), ρ t (a + b) x = ρ t a x + ρ t b x)
    (e : E → A → (∀ i, G i) → ZMod p) (Te : E → Finset ι) (he : ∀ c a, IsFormOn p (Te c) (e c a))
    (hea : ∀ c x (a b : A), e c (a + b) x = e c a x + e c b x)
    (h : F → (∀ i, G i) → ZMod p) (Th : F → Finset ι) (hh : ∀ f, IsFormOn p (Th f) (h f))
    (η : ℝ) (hη : 0 ≤ η)
    (hq : ∀ ν : T → ZMod p, ν ≠ 0 → ∀ ε : E → ZMod p,
      ‖𝔼 a : A, 𝔼 x, ep p (∑ t, ν t * ρ t a x + ∑ c, ε c * e c a x)‖ < η)
    (q : ℝ) (hq0 : 0 < q) :
    ((Finset.univ.filter fun a : J → A => ∃ ν : J → T → ZMod p, ν ≠ 0 ∧ ∃ (ε : J → E → ZMod p) (δ : F → ZMod p),
        q ≤ ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖).card : ℝ) ≤
      (p : ℝ) ^ (Fintype.card J * Fintype.card T + Fintype.card J * Fintype.card E + Fintype.card F) *
        (η / q ^ 2) * Fintype.card (J → A) := by
  set K := (J → T → ZMod p) × (J → E → ZMod p) × (F → ZMod p) with hK
  set bad : Finset (J → A) := Finset.univ.filter fun a : J → A => ∃ ν : J → T → ZMod p, ν ≠ 0 ∧
    ∃ (ε : J → E → ZMod p) (δ : F → ZMod p), q ≤ ‖𝔼 x, ep p (tphase ρ e h ν ε δ a x)‖ with hbad
  set Kf : Finset K := Finset.univ.filter fun k => k.1 ≠ 0 with hKf
  have hsub : bad ⊆ Kf.biUnion fun k => Finset.univ.filter fun a : J → A =>
      q ≤ ‖𝔼 x, ep p (tphase ρ e h k.1 k.2.1 k.2.2 a x)‖ := by
    intro a ha
    obtain ⟨ν, hν, ε, δ, hle⟩ := (Finset.mem_filter.1 ha).2
    exact Finset.mem_biUnion.2 ⟨(ν, ε, δ), Finset.mem_filter.2 ⟨Finset.mem_univ _, hν⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩⟩
  have hper : ∀ k ∈ Kf, ((Finset.univ.filter fun a : J → A =>
      q ≤ ‖𝔼 x, ep p (tphase ρ e h k.1 k.2.1 k.2.2 a x)‖).card : ℝ) ≤ η / q ^ 2 * Fintype.card (J → A) := by
    intro k hk
    have hk1 : k.1 ≠ 0 := (Finset.mem_filter.1 hk).2
    exact card_filter_sq_le (fun a : J → A => ‖𝔼 x, ep p (tphase ρ e h k.1 k.2.1 k.2.2 a x)‖) η q hq0
      (tuple_cs hI ρ hρ hρa e Te he hea h Th hh η hq k.1 hk1 k.2.1 k.2.2)
  have hKcard : (Kf.card : ℝ) ≤ (p : ℝ) ^ (Fintype.card J * Fintype.card T + Fintype.card J * Fintype.card E +
      Fintype.card F) := by
    have h1 : Kf.card ≤ Fintype.card K := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : Fintype.card K = p ^ (Fintype.card J * Fintype.card T + Fintype.card J * Fintype.card E +
        Fintype.card F) := by
      simp only [hK, Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm (Fintype.card T), mul_comm (Fintype.card E)]
      ring_nf
    have : (Kf.card : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast h1
    rw [h2] at this
    exact_mod_cast this
  calc (bad.card : ℝ) ≤ ((Kf.biUnion fun k => Finset.univ.filter fun a : J → A =>
        q ≤ ‖𝔼 x, ep p (tphase ρ e h k.1 k.2.1 k.2.2 a x)‖).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Kf, ((Finset.univ.filter fun a : J → A =>
        q ≤ ‖𝔼 x, ep p (tphase ρ e h k.1 k.2.1 k.2.2 a x)‖).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Kf, η / q ^ 2 * Fintype.card (J → A) := Finset.sum_le_sum hper
    _ = (Kf.card : ℝ) * (η / q ^ 2 * Fintype.card (J → A)) := by simp [Finset.sum_const]
    _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right hKcard ?_
        positivity

end TupleCS

end RestrictedAPInverse.Mil26E
