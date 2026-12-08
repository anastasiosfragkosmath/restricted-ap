module

public import RestrictedAPInverse.Rank.TypeTransport
public import RestrictedAPInverse.Rank.BiasHomog
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Strong applied to `G_{I_0} × H` (used in the step of the down-set proposition)

[LukaRank] L548-L553: for a multilinear map `Ψ : G_{I_0} → H = F_p^d` with `𝔼_{x, h} χ(Ψ(x) · h) ≥ ν`, Theorem Strong is
applied to the multilinear form `(x_{I_0}, h) ↦ Ψ(x_{I_0}) · h` on `G_{I_0} × H`. Here `H = F_p^d` (`Fin d → ZMod p`) with the
standard dot product, the product is indexed by `Option ↥I_0` (`none` is the coordinate `H`), and `strongWith_on_type`
applies. The output is `Ψ(x) = ∑_t b_t(x_{J_t}) Λ_t(x_{I_0 ∖ J_t})`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

lemma expect_prod_univ {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    𝔼 q : α × β, f q = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

section Ext

variable (p : ℕ) {ι : Type} [DecidableEq ι] (G : ι → Type) (I0 : Finset ι) (d : ℕ)

/-- The family `G_{I_0}` together with the coordinate `H = F_p^d` (`none`). -/
@[reducible] def ExtG : Option I0 → Type
  | none => Fin d → ZMod p
  | some i => G i

variable [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Fact p.Prime]

instance instExtGAddCommGroup (o : Option I0) : AddCommGroup (ExtG p G I0 d o) :=
  match o with
  | none => inferInstanceAs (AddCommGroup (Fin d → ZMod p))
  | some i => inferInstanceAs (AddCommGroup (G i))

instance instExtGModule (o : Option I0) : Module (ZMod p) (ExtG p G I0 d o) :=
  match o with
  | none => inferInstanceAs (Module (ZMod p) (Fin d → ZMod p))
  | some i => inferInstanceAs (Module (ZMod p) (G i))

instance instExtGFintype (o : Option I0) : Fintype (ExtG p G I0 d o) :=
  match o with
  | none => inferInstanceAs (Fintype (Fin d → ZMod p))
  | some i => inferInstanceAs (Fintype (G i))

/-- The point `(y, h)` of the product `G_{I_0} × H`. -/
def extPt (y : ∀ i : I0, G i) (h : Fin d → ZMod p) : ∀ o, ExtG p G I0 d o :=
  fun o => match o with
  | none => h
  | some i => y i

omit [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Fact p.Prime] in
lemma extPt_none (y : ∀ i : I0, G i) (h : Fin d → ZMod p) : extPt p G I0 d y h none = h := rfl

omit [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] [Fact p.Prime] in
lemma extPt_some (y : ∀ i : I0, G i) (h : Fin d → ZMod p) (i : I0) : extPt p G I0 d y h (some i) = y i := rfl

/-- `G_{I_0} × H` as the product over `Option ↥I_0`. -/
def extEquiv : ((Fin d → ZMod p) × (∀ i : I0, G i)) ≃ ∀ o, ExtG p G I0 d o where
  toFun q := extPt p G I0 d q.2 q.1
  invFun z := (z none, fun i => z (some i))
  left_inv _ := rfl
  right_inv z := by
    funext o
    cases o <;> rfl

end Ext

/-- The average over `G_ι` of a function depending only on the coordinates of `I0` equals the average over `G_{I0}`. -/
lemma expect_extendByZero {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] (I0 : Finset ι) (f : (∀ i, G i) → ℂ)
    (hf : ∀ x y : ∀ i, G i, (∀ i ∈ I0, x i = y i) → f x = f y) :
    𝔼 y : (∀ i : I0, G i), f (extendByZero I0 y) = 𝔼 x : (∀ i, G i), f x := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ I0) G
  rw [Fintype.expect_equiv e (fun x : (∀ i, G i) => f x) (fun q => f (e.symm q))
    (fun x => by rw [Equiv.symm_apply_apply])]
  rw [expect_prod_univ]
  have : ∀ (a : ∀ i : {i // i ∈ I0}, G i) (b : ∀ i : {i // ¬ i ∈ I0}, G i),
      f (e.symm (a, b)) = f (extendByZero I0 a) := by
    intro a b
    refine hf _ _ fun i hi => ?_
    simp [e, extendByZero, hi, Equiv.piEquivPiSubtypeProd]
  simp only [this]
  simp only [Fintype.expect_const]

section Apply

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- `𝔼_h bias (x ↦ h · Ψ x)` ([LukaRank] L548: `𝔼_{x, h} χ(Ψ(x) · h)`). -/
def topBias (p : ℕ) [Fact p.Prime] {d : ℕ} (Ψ : (∀ i, G i) → Fin d → ZMod p) : ℝ :=
  (𝔼 h : Fin d → ZMod p, bias p (fun x => ∑ c, h c * Ψ x c)).re

variable (I0 : Finset ι) {d : ℕ}

lemma ext_upd_none (z : ∀ o, ExtG p G I0 d o) (v : Fin d → ZMod p) :
    (fun i : I0 => (Function.update z none v) (some i)) = fun i => z (some i) :=
  funext fun i => Function.update_of_ne (Option.some_ne_none i) _ _

lemma ext_upd_some (z : ∀ o, ExtG p G I0 d o) (i0 : I0) (v : G i0) :
    (fun i : I0 => (Function.update z (some i0) v) (some i)) = Function.update (fun i => z (some i)) i0 v := by
  funext i
  by_cases h : i = i0
  · subst h; simp
  · rw [Function.update_of_ne h]
    exact Function.update_of_ne (fun h' => h (Option.some.inj h')) _ _

/-- The form `(x_{I_0}, h) ↦ Ψ(x_{I_0}) · h` on `G_{I_0} × H`. -/
def extForm (Ψ : (∀ i, G i) → Fin d → ZMod p) (z : ∀ o, ExtG p G I0 d o) : ZMod p :=
  ∑ c, z none c * Ψ (extendByZero I0 fun i => z (some i)) c

lemma isFormOn_extForm (Ψ : (∀ i, G i) → Fin d → ZMod p) (hΨ : ∀ c, IsFormOn p I0 (fun x => Ψ x c)) :
    IsFormOn p Finset.univ (extForm I0 Ψ) := by
  refine ⟨fun x y h => ?_, fun o _ z a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  · cases o with
    | none =>
      unfold extForm
      simp only [ext_upd_none]
      show ∑ c, (a + b) c * _ = ∑ c, a c * _ + ∑ c, b c * _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [add_mul]
    | some i0 =>
      unfold extForm
      simp only [ext_upd_some, extendByZero_update]
      have hn : ∀ v : G i0, (Function.update z (some i0) v) none = z none := fun v =>
        Function.update_of_ne (Option.some_ne_none i0).symm _ _
      simp only [hn]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_add]
      congr 1
      exact (hΨ c).2 i0 i0.2 _ a b

lemma bias_extForm (Ψ : (∀ i, G i) → Fin d → ZMod p) (hΨ : ∀ c, IsFormOn p I0 (fun x => Ψ x c)) :
    bias p (extForm I0 Ψ) = 𝔼 h : Fin d → ZMod p, bias p (fun x => ∑ c, h c * Ψ x c) := by
  unfold bias
  rw [← Fintype.expect_equiv (extEquiv p G I0 d) (fun q => ep p (extForm I0 Ψ (extEquiv p G I0 d q)))
    (fun z => ep p (extForm I0 Ψ z)) (fun _ => rfl), expect_prod_univ]
  refine Finset.expect_congr rfl fun h _ => ?_
  have := expect_extendByZero I0 (fun x : (∀ i, G i) => ep p (∑ c, h c * Ψ x c)) (fun x y hxy => by
    have : ∀ c, Ψ x c = Ψ y c := fun c => (hΨ c).1 x y hxy
    simp only [this])
  rw [← this]
  rfl

lemma re_bias_extForm (Ψ : (∀ i, G i) → Fin d → ZMod p) (hΨ : ∀ c, IsFormOn p I0 (fun x => Ψ x c)) :
    (bias p (extForm I0 Ψ)).re = topBias p Ψ := by
  rw [bias_extForm I0 Ψ hΨ]; rfl

lemma restrict_ext_upd_mem (x : ∀ i, G i) (h : Fin d → ZMod p) {i : ι} (hi : i ∈ I0) (v : G i) :
    extPt p G I0 d (I0.restrict (Function.update x i v)) h =
      Function.update (extPt p G I0 d (I0.restrict x) h) (some ⟨i, hi⟩) v := by
  funext o
  cases o with
  | none => exact (Function.update_of_ne (Option.some_ne_none _).symm _ _).symm
  | some j =>
    rw [restrict_update_of_mem I0 x hi v]
    by_cases hj : j = ⟨i, hi⟩
    · subst hj; simp [extPt]
    · rw [Function.update_of_ne (fun h' => hj (Option.some.inj h')), extPt_some, extPt_some,
        Function.update_of_ne hj]

/-- **Strong applied to `G_{I_0} × H`** ([LukaRank] L548-L553). If `Strong(j+1)` holds with constants `C, D`, `|I_0| = j`,
`Ψ : G_ι → F_p^d` has components forms on `I_0` and `𝔼_{x,h} χ(Ψ(x)·h) ≥ ν`, then
`Ψ(x) = ∑_{t<r} b_t(x_{J_t}) Λ_t(x_{I_0∖J_t})` with `∅ ≠ J_t ⊆ I_0`, `r ≤ C log_p(p/ν)^D`. -/
theorem strong_apply_columns {j : ℕ} {C D : ℝ} (hS : StrongWith j C D) (hI0 : I0.card = j)
    (Ψ : (∀ i, G i) → Fin d → ZMod p) (hΨ : ∀ c, IsFormOn p I0 (fun x => Ψ x c)) {ν : ℝ} (hν : 0 < ν)
    (hνb : ν ≤ topBias p Ψ) :
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / ν) ^ D ∧
      ∃ (J : Fin r → Finset ι) (b : Fin r → (∀ i, G i) → ZMod p) (Λ : Fin r → (∀ i, G i) → Fin d → ZMod p),
        (∀ t, (J t).Nonempty ∧ J t ⊆ I0 ∧ IsFormOn p (J t) (b t) ∧
          ∀ c, IsFormOn p (I0 \ J t) (fun x => Λ t x c)) ∧
        ∀ x c, Ψ x c = ∑ t, b t x * Λ t x c := by
  have hcard : Fintype.card (Option I0) = j + 1 := by simp [hI0]
  obtain ⟨r, hr, I', β', γ', hI, hconc⟩ := strongWith_on_type hS hcard none (ExtG p G I0 d) (extForm I0 Ψ)
    (isFormOn_extForm I0 Ψ hΨ) hν (by rw [re_bias_extForm I0 Ψ hΨ]; exact hνb)
  let J : Fin r → Finset ι := fun t =>
    (I0.attach.filter (fun i => some i ∈ I' t)).map (Function.Embedding.subtype _)
  have hJ : ∀ t i, i ∈ J t ↔ ∃ h : i ∈ I0, some ⟨i, h⟩ ∈ I' t := by
    intro t i
    simp [J]
  let b : Fin r → (∀ i, G i) → ZMod p := fun t x => β' t (extPt p G I0 d (I0.restrict x) 0)
  let Λ : Fin r → (∀ i, G i) → Fin d → ZMod p := fun t x c =>
    γ' t (extPt p G I0 d (I0.restrict x) (Pi.single c 1))
  refine ⟨r, hr, J, b, Λ, fun t => ⟨?_, ?_, ⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩⟩, fun x c => ?_⟩
  · obtain ⟨o, ho⟩ := (hI t).1
    cases o with
    | none => exact absurd ho (hI t).2.1
    | some i => exact ⟨i.1, (hJ t i.1).2 ⟨i.2, ho⟩⟩
  · intro i hi
    exact ((hJ t i).1 hi).1
  · intro x y hxy
    refine (hI t).2.2.1.1 _ _ fun o ho => ?_
    cases o with
    | none => exact absurd ho (hI t).2.1
    | some i =>
      show x i = y i
      exact hxy i.1 ((hJ t i.1).2 ⟨i.2, ho⟩)
  · intro i hi x u v
    obtain ⟨hiI, hiJ⟩ := (hJ t i).1 hi
    show β' t (extPt p G I0 d (I0.restrict (Function.update x i (u + v))) 0) =
      β' t (extPt p G I0 d (I0.restrict (Function.update x i u)) 0) +
      β' t (extPt p G I0 d (I0.restrict (Function.update x i v)) 0)
    rw [restrict_ext_upd_mem I0 x 0 hiI, restrict_ext_upd_mem I0 x 0 hiI, restrict_ext_upd_mem I0 x 0 hiI]
    exact (hI t).2.2.1.2 (some ⟨i, hiI⟩) hiJ _ u v
  · intro x y hxy
    refine (hI t).2.2.2.1 _ _ fun o ho => ?_
    cases o with
    | none => rfl
    | some i =>
      show x i = y i
      refine hxy i.1 ?_
      simp only [Finset.mem_sdiff]
      exact ⟨i.2, fun hJi => (Finset.mem_compl.1 ho) (((hJ t i.1).1 hJi).2)⟩
  · intro i hi x u v
    have hiI : i ∈ I0 := (Finset.mem_sdiff.1 hi).1
    have hiJ : some (⟨i, hiI⟩ : I0) ∈ (I' t)ᶜ := by
      rw [Finset.mem_compl]
      exact fun h => (Finset.mem_sdiff.1 hi).2 ((hJ t i).2 ⟨hiI, h⟩)
    show γ' t (extPt p G I0 d (I0.restrict (Function.update x i (u + v))) _) =
      γ' t (extPt p G I0 d (I0.restrict (Function.update x i u)) _) +
      γ' t (extPt p G I0 d (I0.restrict (Function.update x i v)) _)
    rw [restrict_ext_upd_mem I0 x _ hiI, restrict_ext_upd_mem I0 x _ hiI, restrict_ext_upd_mem I0 x _ hiI]
    exact (hI t).2.2.2.2 (some ⟨i, hiI⟩) hiJ _ u v
  · have h1 := hconc (extPt p G I0 d (I0.restrict x) (Pi.single c 1))
    have h2 : extForm I0 Ψ (extPt p G I0 d (I0.restrict x) (Pi.single c 1)) = Ψ x c := by
      unfold extForm
      have hx : Ψ (extendByZero I0 (I0.restrict x)) = Ψ x := by
        funext c'
        exact (hΨ c').1 _ _ fun i hi => by simp [extendByZero, hi]
      simp only [extPt_none, extPt_some]
      show ∑ c', (Pi.single c 1 : Fin d → ZMod p) c' * Ψ (extendByZero I0 (I0.restrict x)) c' = Ψ x c
      rw [hx]
      simp [Pi.single_apply]
    rw [← h2, h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    refine (hI t).2.2.1.1 _ _ fun o ho => ?_
    cases o with
    | none => exact absurd ho (hI t).2.1
    | some i => rfl

end Apply

end RestrictedAPInverse.Rank
