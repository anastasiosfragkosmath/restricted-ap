module

public import RestrictedKAP.PIT.ChenYeSteps

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedKAP.PIT.ChenYe.Small

open RestrictedAPInverse Finset
open scoped BigOperators Classical

/-! ### Forms over a general finite field -/

section General

variable (E : Type*) [Field E] {ι : Type*} [DecidableEq ι] {H : ι → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]

/-- `E`-valued form on the coordinates `I`. -/
def IsFormOnE (I : Finset ι) (f : (∀ i, H i) → E) : Prop :=
  (∀ x y : ∀ i, H i, (∀ i ∈ I, x i = y i) → f x = f y) ∧
  (∀ i ∈ I, ∀ (x : ∀ j, H j) (a b : H i),
      f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)) ∧
  (∀ i ∈ I, ∀ (x : ∀ j, H j) (c : E) (a : H i),
      f (Function.update x i (c • a)) = c * f (Function.update x i a))

/-- Partition rank over `E`. -/
def PRLE [Fintype ι] (T : (∀ i, H i) → E) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (_ : r' ≤ r) (I : Fin r' → Finset ι) (β γ : Fin r' → (∀ i, H i) → E),
    (∀ j, (I j).Nonempty ∧ (I j)ᶜ.Nonempty ∧ IsFormOnE E (I j) (β j) ∧
      IsFormOnE E (I j)ᶜ (γ j)) ∧ ∀ x, T x = ∑ j, β j x * γ j x

end General


/-! ### Lemma 8.2 (partition rank descends along scalar extension) -/

section Descent

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
  [FiniteDimensional (ZMod p) E] {ι : Type*} [DecidableEq ι] [Fintype ι]
  {G H : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]

/-- Moshkovitz-Zhu Lemma 8.2: if `T_E` (an `E`-form extending the `F_p`-form `T` along additive
maps `φ_i : G_i → H_i`) has partition rank `≤ r` over `E`, then `T` has partition rank
`≤ [E : F_p] * r` over `F_p`. -/
theorem prank_descent (φ : ∀ i, G i →+ H i) (T : (∀ i, G i) → ZMod p) (Te : (∀ i, H i) → E)
    (hcomp : ∀ x, Te (fun i => φ i (x i)) = algebraMap (ZMod p) E (T x)) (r : ℕ)
    (hr : PRLE E Te r) :
    PartitionRankLE p T (Module.finrank (ZMod p) E * r) := by
  classical
  obtain ⟨r', hr', I, β, γ, hI, he⟩ := hr
  set n := Module.finrank (ZMod p) E with hn
  let b := Module.finBasis (ZMod p) E
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (ZMod p) E) (by
      rw [LinearMap.ker_eq_bot]; exact (algebraMap (ZMod p) E).injective)
  have hπ' : ∀ t : ZMod p, π (algebraMap (ZMod p) E t) = t := fun t => by
    have := congrArg (fun f => f t) (LinearMap.ext_iff.1 hπ |> fun h => funext h)
    simpa using this
  let ψ : (∀ i, G i) → (∀ i, H i) := fun x i => φ i (x i)
  have hψ_dep : ∀ (I : Finset ι) x y, (∀ i ∈ I, x i = y i) → ∀ i ∈ I, ψ x i = ψ y i := by
    intro I x y h i hi; simp [ψ, h i hi]
  have hψ_upd : ∀ (x : ∀ i, G i) i (a : G i), ψ (Function.update x i a) =
      Function.update (ψ x) i (φ i a) := by
    intro x i a; funext j
    by_cases hj : j = i
    · subst hj; simp [ψ]
    · simp [ψ, hj]
  -- coordinates of `β` and `γ'`
  have hβ : ∀ j (a : Fin n), IsFormOn p (I j) (fun x => b.repr (β j (ψ x)) a) := by
    intro j a
    obtain ⟨h1, h2, -⟩ := (hI j).2.2.1
    refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
    · beta_reduce; rw [h1 (ψ x) (ψ y) (hψ_dep _ x y hxy)]
    · beta_reduce; rw [hψ_upd, hψ_upd, hψ_upd, map_add, h2 i hi, map_add]; rfl
  have hγ : ∀ j (a : Fin n), IsFormOn p (I j)ᶜ (fun x => π (b a * γ j (ψ x))) := by
    intro j a
    obtain ⟨h1, h2, -⟩ := (hI j).2.2.2
    refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
    · beta_reduce; rw [h1 (ψ x) (ψ y) (hψ_dep _ x y hxy)]
    · beta_reduce; rw [hψ_upd, hψ_upd, hψ_upd, map_add, h2 i hi, mul_add, map_add]
  let e : Fin r' × Fin n ≃ Fin (r' * n) := finProdFinEquiv
  refine ⟨r' * n, ?_, fun c => I (e.symm c).1,
    fun c x => b.repr (β (e.symm c).1 (ψ x)) (e.symm c).2,
    fun c x => π (b (e.symm c).2 * γ (e.symm c).1 (ψ x)), ?_, ?_⟩
  · calc r' * n ≤ r * n := Nat.mul_le_mul_right _ hr'
      _ = n * r := Nat.mul_comm _ _
  · intro c
    exact ⟨(hI _).1, (hI _).2.1, hβ _ _, hγ _ _⟩
  · intro x
    have h1 : T x = π (∑ j, β j (ψ x) * γ j (ψ x)) := by
      rw [← he, show ψ x = fun i => φ i (x i) from rfl, hcomp, hπ']
    rw [h1, map_sum]
    rw [Equiv.sum_comp e.symm (fun q : Fin r' × Fin n =>
      b.repr (β q.1 (ψ x)) q.2 * π (b q.2 * γ q.1 (ψ x))), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← b.sum_repr (β j (ψ x)), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (b.repr (β j (ψ x)) a • b a) * γ j (ψ x) = b.repr (β j (ψ x)) a • (b a * γ j (ψ x))
      from by rw [smul_mul_assoc], map_smul, smul_eq_mul]

end Descent


/-! ### Sidorenko-type inequality -/

lemma jensen_pow {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (m : ℕ) :
    (𝔼 a, f a) ^ m ≤ 𝔼 a, f a ^ m := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset α)
    (fun _ => (Fintype.card α : ℝ)⁻¹) f (fun _ _ => by positivity)
    (by simp [Finset.sum_const, hc.ne']) (fun a _ => hf a) m
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
  rw [div_eq_inv_mul, div_eq_inv_mul]
  rw [← Finset.mul_sum] at this
  rw [← Finset.mul_sum] at this
  exact this

lemma expect_pi_prod {A : Type*} [Fintype A] [Nonempty A] (k : ℕ) (g : A → ℝ) :
    𝔼 W : Fin k → A, ∏ b, g (W b) = (𝔼 a, g a) ^ k := by
  classical
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset A)) (fun _ a => g a)
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  simp [div_pow]


/-- Sidorenko-type inequality for the complete `n`-partite `k`-blowup. -/
theorem blowup (k : ℕ) : ∀ (n : ℕ) (V : Fin n → Type) [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
    (K : (∀ j, V j) → ℝ), (∀ x, 0 ≤ K x) →
      (𝔼 x, K x) ^ (k ^ n) ≤ 𝔼 X : (∀ j, Fin k → V j), ∏ c : Fin n → Fin k, K (fun j => X j (c j)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ K hK
    simp
    exact le_of_eq (congrArg K (Subsingleton.elim _ _))
  | succ n ih =>
    intro V _ _ K hK
    classical
    -- pointwise product identity
    have key : ∀ (W : Fin k → V 0) (X' : ∀ j : Fin n, Fin k → V j.succ),
        ∏ c : Fin (n+1) → Fin k, K (fun j => (Fin.cons W X' : ∀ j, Fin k → V j) j (c j)) =
        ∏ b : Fin k, ∏ c' : Fin n → Fin k, K (Fin.cons (W b) (fun j => X' j (c' j))) := by
      intro W X'
      rw [← Fintype.prod_equiv (Fin.consEquiv fun _ : Fin (n+1) => Fin k) _ _ (fun _ => rfl),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun c' _ => ?_
      congr 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.consEquiv]
    set L : (∀ j : Fin n, Fin k → V j.succ) → ℝ := fun X' =>
      𝔼 w : V 0, ∏ c' : Fin n → Fin k, K (Fin.cons w (fun j => X' j (c' j))) with hL
    have hLnn : ∀ X', 0 ≤ L X' := fun X' =>
      Finset.expect_nonneg fun w _ => Finset.prod_nonneg fun c _ => hK _
    have h1 : (𝔼 X : (∀ j, Fin k → V j), ∏ c : Fin (n+1) → Fin k, K (fun j => X j (c j))) =
        𝔼 X' : (∀ j : Fin n, Fin k → V j.succ), L X' ^ k := by
      rw [← Fintype.expect_equiv (Fin.consEquiv fun j : Fin (n+1) => Fin k → V j) _ _
        (fun _ => rfl)]
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
      refine Finset.expect_congr rfl fun X' _ => ?_
      have : ∀ W : Fin k → V 0, ∏ c : Fin (n+1) → Fin k,
          K (fun j => (Fin.consEquiv (fun j : Fin (n+1) => Fin k → V j) (W, X')) j (c j)) =
          ∏ b : Fin k, (∏ c' : Fin n → Fin k, K (Fin.cons (W b) (fun j => X' j (c' j)))) :=
        fun W => key W X'
      simp only [this]
      rw [expect_pi_prod k (fun w => ∏ c' : Fin n → Fin k, K (Fin.cons w (fun j => X' j (c' j))))]
    have h2 : (𝔼 x, K x) ^ (k ^ n) ≤ 𝔼 X', L X' := by
      calc (𝔼 x, K x) ^ (k ^ n)
          = (𝔼 w : V 0, 𝔼 y : (∀ j : Fin n, V j.succ), K (Fin.cons w y)) ^ (k ^ n) := by
            have e := Finset.expect_product (Finset.univ : Finset (V 0))
              (Finset.univ : Finset (∀ j : Fin n, V j.succ)) (fun q => K (Fin.cons q.1 q.2))
            rw [Finset.univ_product_univ] at e
            rw [← e]
            congr 1
            exact (Fintype.expect_equiv (Fin.consEquiv V) _ _ (fun x => rfl)).symm
        _ ≤ 𝔼 w : V 0, (𝔼 y : (∀ j : Fin n, V j.succ), K (Fin.cons w y)) ^ (k ^ n) :=
            jensen_pow _ (fun w => Finset.expect_nonneg fun y _ => hK _) _
        _ ≤ 𝔼 w : V 0, 𝔼 X' : (∀ j : Fin n, Fin k → V j.succ),
              ∏ c' : Fin n → Fin k, K (Fin.cons w (fun j => X' j (c' j))) :=
            Finset.expect_le_expect fun w _ =>
              ih (fun j => V j.succ) (fun y => K (Fin.cons w y)) (fun y => hK _)
        _ = 𝔼 X', L X' := Finset.expect_comm _ _ _
    rw [h1, pow_succ]
    calc (𝔼 x, K x) ^ (k ^ n * k) = ((𝔼 x, K x) ^ (k ^ n)) ^ k := by rw [pow_mul]
      _ ≤ (𝔼 X', L X') ^ k :=
          pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg fun x _ => hK x) _) h2 _
      _ ≤ 𝔼 X', L X' ^ k := jensen_pow _ hLnn _



/-! ### Orthogonality and the kernel formula for the bias -/

section Kernel

theorem sum_char_linear {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (ψ : K → ℂ) (h0 : ψ 0 = 1) (hadd : ∀ s t, ψ (s + t) = ψ s * ψ t) (hnt : ∃ t, ψ t ≠ 1)
    (ℓ : V →ₗ[K] K) :
    ∑ v, ψ (ℓ v) = if ℓ = 0 then (Fintype.card V : ℂ) else 0 := by
  by_cases h : ℓ = 0
  · simp [h, h0]
  · simp only [h, ↓reduceIte]
    obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
      by_contra hc; push Not at hc; exact h (LinearMap.ext hc)
    obtain ⟨t0, ht0⟩ := hnt
    set v0 : V := (t0 / ℓ w) • w with hv0
    have hl : ℓ v0 = t0 := by simp [hv0, hw]
    have hS : ∑ v, ψ (ℓ v) = ψ t0 * ∑ v, ψ (ℓ v) := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addRight v0) (fun v => ψ (ℓ v))]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [hadd, hl, mul_comm]
    have : (1 - ψ t0) * ∑ v, ψ (ℓ v) = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (sub_eq_zero.1 h1).symm ht0
    · exact h1

theorem bias_eq_kernel {K : Type*} [Field K] (ψ : K → ℂ) (h0 : ψ 0 = 1)
    (hadd : ∀ s t, ψ (s + t) = ψ s * ψ t) (hnt : ∃ t, ψ t ≠ 1) {n : ℕ} {H : Fin (n + 1) → Type}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Fintype (H i)]
    (m : MultilinearMap (RingHom.id K) H K) :
    (𝔼 x, ψ (m x)) =
      ((𝔼 y : (∀ j : Fin n, H j.succ),
        if (∀ w : H 0, m (Fin.cons w y) = 0) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  classical
  have e := Finset.expect_product (Finset.univ : Finset (H 0))
    (Finset.univ : Finset (∀ j : Fin n, H j.succ)) (fun q => ψ (m (Fin.cons q.1 q.2)))
  rw [Finset.univ_product_univ] at e
  rw [← Fintype.expect_equiv (Fin.consEquiv H) (fun q => ψ (m (Fin.cons q.1 q.2))) _
    (fun x => rfl), e, Finset.expect_comm, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  let ℓ : H 0 →ₗ[K] K := m.toLinearMap (Fin.cons 0 y) 0
  have hℓ : ∀ w, ℓ w = m (Fin.cons w y) := fun w => by
    simp [ℓ, MultilinearMap.toLinearMap_apply, Fin.update_cons_zero]
  have hc : (Fintype.card (H 0) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := sum_char_linear ψ h0 hadd hnt ℓ
  simp only [hℓ] at this
  rw [Finset.expect_eq_sum_div_card, this, Finset.card_univ]
  have : (ℓ = 0) ↔ ∀ w : H 0, m (Fin.cons w y) = 0 := by
    constructor
    · intro h w; rw [← hℓ, h]; rfl
    · intro h; ext w; rw [hℓ, h]; rfl
  by_cases hh : ∀ w : H 0, m (Fin.cons w y) = 0
  · simp [this.2 hh, hh, hc]
  · simp [hh, show ¬ ℓ = 0 from fun h => hh (this.1 h)]

end Kernel


/-! ### Bias and analytic rank over a finite extension -/

section Ext

variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Algebra (ZMod p) E]

/-- The additive character `e_p ∘ Tr_{E/F_p}` of `E`. -/
def psiE (t : E) : ℂ := ep p (Algebra.trace (ZMod p) E t)

/-- Bias of an `E`-valued function. -/
def biasE {ι : Type*} {H : ι → Type*} [Fintype (∀ i, H i)] (T : (∀ i, H i) → E) : ℂ :=
  𝔼 x, psiE p E (T x)

/-- Analytic rank over `E` (`-log_{|E|}` of the bias). -/
def arankE [Fintype E] {ι : Type*} {H : ι → Type*} [Fintype (∀ i, H i)]
    (T : (∀ i, H i) → E) : ℝ :=
  -Real.logb (Fintype.card E) (biasE p E T).re

variable {p E}

theorem psiE_zero : psiE p E 0 = 1 := by simp [psiE, ep_zero]

theorem psiE_add (s t : E) : psiE p E (s + t) = psiE p E s * psiE p E t := by
  simp [psiE, ep_add]

theorem psiE_nontrivial [Fintype E] : ∃ t, psiE p E t ≠ 1 := by
  obtain ⟨t, ht⟩ := Algebra.trace_surjective (ZMod p) E 1
  exact ⟨t, by rw [psiE, ht]; exact ep_ne_one p one_ne_zero⟩

end Ext


section Compare

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
  [FiniteDimensional (ZMod p) E] [Fintype E]

theorem expect_comp_surj {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (Φ : A →+ B) (hΦ : Function.Surjective Φ) (f : B → ℝ) :
    𝔼 a, f (Φ a) = 𝔼 b, f b := by
  have hc : ∀ b, (Finset.univ.filter fun a => Φ a = b).card =
      (Finset.univ.filter fun a => Φ a = 0).card := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range Φ (hΦ b) ⟨0, map_zero Φ⟩
  set c := (Finset.univ.filter fun a => Φ a = 0).card with hcdef
  have h1 : ∀ g : B → ℝ, ∑ a, g (Φ a) = c * ∑ b, g b := by
    intro g
    rw [← Finset.sum_fiberwise Finset.univ Φ (fun a => g (Φ a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2] :
      ∀ a ∈ Finset.univ.filter (fun a => Φ a = b), g (Φ a) = g b)]
    simp [hc b]
  have h2 := h1 (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h2
    have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    linarith
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, h1, h2]
  field_simp

theorem vanish_grid {ι : Type*} [DecidableEq ι] [Fintype ι] {G H : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module E (H i)] (φ : ∀ i, G i →+ H i)
    (m : MultilinearMap (RingHom.id (ZMod p)) G (ZMod p))
    (me : MultilinearMap (RingHom.id E) H E)
    (hcomp : ∀ x, me (fun i => φ i (x i)) = algebraMap (ZMod p) E (m x))
    {d : ℕ} (b : Fin d → E) (Y : ∀ i, Fin d → G i)
    (h : ∀ c : ι → Fin d, m (fun i => Y i (c i)) = 0) :
    me (fun i => ∑ a, b a • φ i (Y i a)) = 0 := by
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [MultilinearMap.map_smul_univ, hcomp, h c]
  simp



/-- Core of Moshkovitz-Zhu Lemma 8.1: the bias over `E` of the extension `T_E` is at least the
`[E : F_p]^(a-1)`-th power of the bias of `T` over `F_p` (`a = n + 1` variables). -/
theorem bias_extension {n : ℕ} {G H : Fin (n + 1) → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)] [∀ i, Fintype (H i)]
    (φ : ∀ i, G i →+ H i) (m : MultilinearMap (RingHom.id (ZMod p)) G (ZMod p))
    (me : MultilinearMap (RingHom.id E) H E)
    (hcomp : ∀ x, me (fun i => φ i (x i)) = algebraMap (ZMod p) E (m x))
    {d : ℕ} (b : Fin d → E)
    (hspan : ∀ i (y : H i), ∃ x : Fin d → G i, y = ∑ a, b a • φ i (x a)) :
    ((𝔼 x, ep p (m x)).re) ^ (d ^ n) ≤ (biasE p E me).re := by
  have hF := bias_eq_kernel (ep p) (ep_zero p) (ep_add p) ⟨1, ep_ne_one p one_ne_zero⟩ m
  have hE := bias_eq_kernel (psiE p E) psiE_zero psiE_add psiE_nontrivial me
  set KF : (∀ j : Fin n, G j.succ) → ℝ := fun y =>
    if (∀ w : G 0, m (Fin.cons w y) = 0) then (1 : ℝ) else 0 with hKF
  set KE : (∀ j : Fin n, H j.succ) → ℝ := fun y =>
    if (∀ w : H 0, me (Fin.cons w y) = 0) then (1 : ℝ) else 0 with hKE
  have e1 : (𝔼 x, ep p (m x)).re = 𝔼 y, KF y := by rw [hF, Complex.ofReal_re]; convert rfl
  have e2 : (biasE p E me).re = 𝔼 y, KE y := by
    show (𝔼 x, psiE p E (me x)).re = _
    rw [hE, Complex.ofReal_re]
  rw [e1, e2]
  have hKF0 : ∀ y, 0 ≤ KF y := fun y => by simp only [hKF]; split_ifs <;> norm_num
  have h3 := blowup d n (fun j => G j.succ) KF hKF0
  -- the pushforward map
  let Φ : (∀ j : Fin n, Fin d → G j.succ) →+ (∀ j : Fin n, H j.succ) :=
    { toFun := fun X j => ∑ a, b a • φ j.succ (X j a)
      map_zero' := by funext j; simp
      map_add' := fun X Y => by funext j; simp [smul_add, Finset.sum_add_distrib] }
  have hΦ : Function.Surjective Φ := by
    intro y
    choose x hx using fun j : Fin n => hspan j.succ (y j)
    exact ⟨x, funext fun j => (hx j).symm⟩
  have h5 := expect_comp_surj Φ hΦ KE
  have h6 : ∀ X : (∀ j : Fin n, Fin d → G j.succ),
      ∏ c : Fin n → Fin d, KF (fun j => X j (c j)) ≤ KE (Φ X) := by
    intro X
    by_cases hall : ∀ c : Fin n → Fin d, (∀ w : G 0, m (Fin.cons w (fun j => X j (c j))) = 0)
    · have hcond : ∀ v : H 0, me (Fin.cons v (Φ X)) = 0 := by
        intro v
        obtain ⟨w, hw⟩ := hspan 0 v
        have hy : (Fin.cons v (Φ X) : ∀ i, H i) =
            fun i => ∑ a, b a • φ i ((Fin.cons w X : ∀ i, Fin d → G i) i a) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hw
          · simp [Φ]
        rw [hy]
        refine vanish_grid φ m me hcomp b _ fun c => ?_
        have := hall (fun j => c j.succ) (w (c 0))
        convert this using 2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      have : KE (Φ X) = 1 := by simp [hKE, hcond]
      rw [this]
      exact Finset.prod_le_one₀ (fun c _ => hKF0 _) fun c _ => by
        simp only [hKF]; split_ifs <;> norm_num
    · push Not at hall
      obtain ⟨c, w, hw⟩ := hall
      have : KF (fun j => X j (c j)) = 0 := by
        have hn : ¬ ∀ w : G 0, m (Fin.cons w fun j => X j (c j)) = 0 := by push Not; exact ⟨w, hw⟩
        simp [hKF, hn]
      rw [Finset.prod_eq_zero (Finset.mem_univ c) this]
      simp only [hKE]; split_ifs <;> norm_num
  calc (𝔼 y, KF y) ^ (d ^ n) ≤ _ := h3
    _ ≤ 𝔼 X : (∀ j : Fin n, Fin d → G j.succ), KE (Φ X) :=
        Finset.expect_le_expect fun X _ => h6 X
    _ = 𝔼 y, KE y := h5



/-- Moshkovitz-Zhu Lemma 8.1: `ar_E(T_E) ≤ [E:F_p]^(a-2) · ar_{F_p}(T)` for `a = n + 1 ≥ 2`
variables. -/
theorem arank_extension {n : ℕ} (hn : 1 ≤ n) {G H : Fin (n + 1) → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)] [∀ i, Fintype (H i)]
    (φ : ∀ i, G i →+ H i) (m : MultilinearMap (RingHom.id (ZMod p)) G (ZMod p))
    (me : MultilinearMap (RingHom.id E) H E)
    (hcomp : ∀ x, me (fun i => φ i (x i)) = algebraMap (ZMod p) E (m x))
    (hspan : ∀ i (y : H i), ∃ x : Fin (Module.finrank (ZMod p) E) → G i,
      y = ∑ a, Module.finBasis (ZMod p) E a • φ i (x a)) :
    arankE p E me ≤ ((Module.finrank (ZMod p) E : ℝ) ^ n / Module.finrank (ZMod p) E) *
      arank p (⇑m) := by
  set d := Module.finrank (ZMod p) E with hd
  have hdpos : 0 < d := Module.finrank_pos
  have h1 := bias_extension φ m me hcomp (Module.finBasis (ZMod p) E) hspan
  set β := (𝔼 x, ep p (m x)).re with hβ
  have hFp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hFp.one_lt
  -- positivity of `β`
  have hβpos : 0 < β := by
    have hF := bias_eq_kernel (ep p) (ep_zero p) (ep_add p) ⟨1, ep_ne_one p one_ne_zero⟩ m
    have : β = 𝔼 y : (∀ j : Fin n, G j.succ),
        (if (∀ w : G 0, m (Fin.cons w y) = 0) then (1 : ℝ) else 0) := by
      rw [hβ, hF, Complex.ofReal_re]; convert rfl
    rw [this, Finset.expect_eq_sum_div_card]
    refine div_pos ?_ (by exact_mod_cast Finset.card_pos.2 Finset.univ_nonempty)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y : (∀ j : Fin n, G j.succ) =>
      (if (∀ w : G 0, m (Fin.cons w y) = 0) then (1 : ℝ) else 0)) (fun y _ => by
        split_ifs <;> norm_num) (Finset.mem_univ (0 : ∀ j : Fin n, G j.succ)))
    have : ∀ w : G 0, m (Fin.cons w (0 : ∀ j : Fin n, G j.succ)) = 0 := fun w => by
      refine m.map_coord_zero (Fin.succ ⟨0, hn⟩) ?_
      rw [Fin.cons_succ]; rfl
    simp [this]
  have hcard : (Fintype.card E : ℝ) = (p : ℝ) ^ d := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
    rw [ZMod.card] at this
    exact_mod_cast this
  have hlogE : Real.log (Fintype.card E) = d * Real.log p := by
    rw [hcard, Real.log_pow]
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hβD : 0 < β ^ (d ^ n) := pow_pos hβpos _
  have hE1 : (1 : ℝ) < Fintype.card E := by
    rw [hcard]; exact one_lt_pow₀ hp1 hdpos.ne'
  have h2 : Real.logb (Fintype.card E) (β ^ (d ^ n)) ≤ Real.logb (Fintype.card E) (biasE p E me).re :=
    Real.logb_le_logb_of_le hE1 hβD h1
  have h3 : arankE p E me ≤ -Real.logb (Fintype.card E) (β ^ (d ^ n)) := by
    unfold arankE; linarith
  refine h3.trans (le_of_eq ?_)
  have hbias : arank p (⇑m) = -Real.logb p β := rfl
  rw [hbias, Real.logb, Real.logb, Real.log_pow, hlogE]
  push_cast
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  field_simp

end Compare


/-! ### Concrete scalar extension -/

section Concrete

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra (ZMod p) E]
  [FiniteDimensional (ZMod p) E] [Fintype E]

theorem exists_extension {n : ℕ} {G : Fin (n + 1) → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (m : MultilinearMap (RingHom.id (ZMod p)) G (ZMod p)) :
    ∃ (H : Fin (n + 1) → Type) (_ : ∀ i, AddCommGroup (H i)) (_ : ∀ i, Module E (H i))
      (_ : ∀ i, Fintype (H i)) (φ : ∀ i, G i →+ H i)
      (me : MultilinearMap (RingHom.id E) H E),
      (∀ x, me (fun i => φ i (x i)) = algebraMap (ZMod p) E (m x)) ∧
      (∀ i (y : H i), ∃ x : Fin (Module.finrank (ZMod p) E) → G i,
        y = ∑ a, Module.finBasis (ZMod p) E a • φ i (x a)) := by
  classical
  have : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  let B : Fin (n + 1) → Type := fun i => Module.Free.ChooseBasisIndex (ZMod p) (G i)
  let bs : ∀ i, Module.Basis (B i) (ZMod p) (G i) := fun i => Module.Free.chooseBasis (ZMod p) (G i)
  let φ : ∀ i, G i →+ (B i → E) := fun i =>
    (LinearMap.pi fun β => (Algebra.linearMap (ZMod p) E).comp ((bs i).coord β)).toAddMonoidHom
  have hφ : ∀ i g β, φ i g β = algebraMap (ZMod p) E ((bs i).repr g β) := fun i g β => rfl
  let term : (∀ i, B i) → MultilinearMap (RingHom.id E) (fun i => B i → E) E := fun j =>
    algebraMap (ZMod p) E (m (fun i => bs i (j i))) •
      (MultilinearMap.mkPiAlgebra E (Fin (n + 1)) E).compLinearMap (fun i => LinearMap.proj (j i))
  let me : MultilinearMap (RingHom.id E) (fun i => B i → E) E := ∑ j, term j
  have hme : ∀ y, me y = ∑ j : ∀ i, B i,
      algebraMap (ZMod p) E (m (fun i => bs i (j i))) * ∏ i, y i (j i) := by
    intro y
    simp [me, term, Algebra.smul_def]
  refine ⟨fun i => B i → E, inferInstance, inferInstance, inferInstance, φ, me, ?_, ?_⟩
  · intro x
    rw [hme]
    have h := m.map_sum (fun i β => (bs i).repr (x i) β • bs i β)
    rw [show (fun i => ∑ β, (bs i).repr (x i) β • bs i β) = x from
      funext fun i => (bs i).sum_repr (x i)] at h
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp only [hφ, map_mul, map_prod, RingHom.id_apply, Algebra.smul_def, Algebra.algebraMap_self]
    rw [mul_comm]
  · intro i y
    let bE := Module.finBasis (ZMod p) E
    refine ⟨fun a => ∑ β, bE.repr (y β) a • bs i β, ?_⟩
    funext β
    simp only [map_sum, hφ, Finset.sum_apply, Pi.smul_apply]
    have h1 : ∀ (c : B i → ZMod p), ∑ x_1, algebraMap (ZMod p) E (((bs i).repr (c x_1 • bs i x_1)) β) =
        algebraMap (ZMod p) E (c β) := by
      intro c
      simp [Finsupp.single_apply, apply_ite]
    simp only [h1 (fun x_1 => bE.repr (y x_1) _), Algebra.smul_def]
    conv_lhs => rw [← bE.sum_repr (y β)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl



end Concrete

/-! ### The large-field input and the derivation of `small_field` -/

/-- **The large-field Chen-Ye theorem over arbitrary finite fields** (`d = a` variables): there
are `C, Q` such that for every finite field `E` of characteristic `p` with `|E| ≥ Q` and every
`E`-multilinear form `T` on `E`-vector spaces `H_0, ..., H_{a-1}`, `pr_E T ≤ C * ar_E T`, with
`ar_E` computed with the character `e_p ∘ Tr_{E/F_p}` and normalised by `-log_{|E|}`.
This is Theorem 1.1 of the paper for `q ≥ Q`; it is NOT derivable from `partial_approx`, which is
stated (and whose underlying Milicevic theorem is available) only for the prime fields `ZMod p`. -/
def LargeFieldStmt (a : ℕ) : Prop :=
  ∃ (C : ℝ) (Q : ℕ), 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E],
      Q ≤ Fintype.card E → ∀ (H : Fin a → Type) [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]
        [∀ i, Fintype (H i)] (T : MultilinearMap (RingHom.id E) H E),
        ∃ r : ℕ, (r : ℝ) ≤ C * arankE p E (⇑T) ∧ PRLE E (⇑T) r

theorem small_field_of (a : ℕ) (ha : 3 ≤ a) (Q : ℕ) (h : LargeFieldStmt a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p < Q → ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p),
        IsFormOn p Finset.univ T →
          ∃ r : ℕ, (r : ℝ) ≤ C * arank p T ∧ PartitionRankLE p T r := by
  obtain ⟨C0, Q0, hC0, hL⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set k := max Q0 1 with hk
  have hk0 : k ≠ 0 := by omega
  refine ⟨C0 * (k : ℝ) ^ n, by positivity, ?_⟩
  intro p _ _ G _ _ _ T hT
  have : NeZero p := inferInstance
  let m : MultilinearMap (RingHom.id (ZMod p)) G (ZMod p) :=
    { toFun := T
      map_update_add' := @fun inst x i a b => by
        obtain rfl : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
        exact hT.2 i (Finset.mem_univ i) x a b
      map_update_smul' := @fun inst x i c a => by
        obtain rfl : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
        exact hT.map_update_smul (Finset.mem_univ i) x c a }
  have hm : ⇑m = T := rfl
  -- the field extension
  let E := GaloisField p k
  have : Fintype E := Fintype.ofFinite E
  have hfr : Module.finrank (ZMod p) E = k := GaloisField.finrank p hk0
  have hcard : Fintype.card E = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk0
  have hQ : Q0 ≤ Fintype.card E := by
    rw [hcard]
    calc Q0 ≤ k := le_max_left _ _
      _ ≤ 2 ^ k := (Nat.lt_two_pow_self).le
      _ ≤ p ^ k := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le k
  obtain ⟨H, i1, i2, i3, φ, me, hcomp, hspan⟩ := exists_extension (E := E) m
  obtain ⟨r, hr, hpr⟩ := hL p E hQ H me
  have har := arank_extension (E := E) hn φ m me hcomp hspan
  rw [hfr] at har
  have hdesc := prank_descent φ T ⇑me hcomp r hpr
  rw [hfr] at hdesc
  refine ⟨k * r, ?_, hdesc⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  calc ((k * r : ℕ) : ℝ) = k * (r : ℝ) := by push_cast; ring
    _ ≤ k * (C0 * arankE p E ⇑me) := by gcongr
    _ ≤ k * (C0 * (((k : ℝ) ^ n / k) * arank p (⇑m))) := by gcongr
    _ = C0 * (k : ℝ) ^ n * arank p T := by rw [hm]; field_simp


end RestrictedKAP.PIT.ChenYe.Small
