module

public import RestrictedAPInverse.Mil26E.LinSysVanishSys
public import RestrictedAPInverse.Mil26E.ARankPRank

/-!
# [Mil26] §3: the `G_0`-independent variety of a biased combination

Step `remove-biased-part` of `lin-sys-vanishing` (arXiv:2609.33733v2/multihom2.tex L1020-L1021), two points the source does not prove (a), (b):

* `ExtG`, `bigForm`: the form `σ(a, x)` on `G_0 × G_I`, additive in `a`, as a form on the product indexed by `Option I`
  (`none` is the coordinate `0`), with full support: this is the form to which `arankprank` applies (the printed text applies
  it to `σ` itself, which is a form on `{0} ∪ I`);
* `coordinate_free_sys`: if `‖𝔼_{a,x} e(σ(a, x))‖ ≥ η > 0` then `σ(a, ·)` vanishes for every `a` on a multilinear variety
  `Z ⊆ G_I` of codimension `≤ C (log (2/η))^A` (`arankprank_coordinate_free` for `bigForm σ` with distinguished coordinate
  `none`; the components of `Z` do not involve `G_0`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

/-- The spaces of the product `G_0 × G_I`, indexed by `Option I` (`none` is the coordinate `0`). -/
def ExtG (A : Type) {ι : Type} (G : ι → Type) (I : Finset ι) : Option I → Type
  | none => A
  | some i => G i.1

section ExtInst

variable (p : ℕ) (A : Type) {ι : Type} (G : ι → Type) (I : Finset ι)

instance ExtG.instAddCommGroup [AddCommGroup A] [∀ i, AddCommGroup (G i)] :
    ∀ o, AddCommGroup (ExtG A G I o)
  | none => inferInstanceAs (AddCommGroup A)
  | some i => inferInstanceAs (AddCommGroup (G i.1))

instance ExtG.instModule [AddCommGroup A] [∀ i, AddCommGroup (G i)] [Module (ZMod p) A]
    [∀ i, Module (ZMod p) (G i)] :
    ∀ o, Module (ZMod p) (ExtG A G I o)
  | none => inferInstanceAs (Module (ZMod p) A)
  | some i => inferInstanceAs (Module (ZMod p) (G i.1))

instance ExtG.instFintype [Fintype A] [∀ i, Fintype (G i)] : ∀ o, Fintype (ExtG A G I o)
  | none => inferInstanceAs (Fintype A)
  | some i => inferInstanceAs (Fintype (G i.1))

end ExtInst

section CF

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (I : Finset ι)

/-- The form `σ(a, x)` on `G_0 × G_I` as a function on the product indexed by `Option I`. -/
def bigForm (σ : A → (∀ i, G i) → ZMod p) (q : ∀ o, ExtG A G I o) : ZMod p :=
  σ (q none) (sext I (0 : ∀ i, G i) (fun i : I => q (some i)))

lemma bigForm_update_none (σ : A → (∀ i, G i) → ZMod p) (q : ∀ o, ExtG A G I o) (c : ExtG A G I none) :
    bigForm I σ (Function.update q none c) = σ (c : A) (sext I (0 : ∀ i, G i) (fun i : I => q (some i))) := by
  have h0 : (Function.update q none c) none = c := Function.update_self _ _ _
  have h1 : (fun i : I => (Function.update q none c) (some i)) = fun i : I => q (some i) := by
    funext i
    exact Function.update_of_ne (by simp) _ _
  unfold bigForm
  rw [h0, h1]

lemma bigForm_update_some (σ : A → (∀ i, G i) → ZMod p) (q : ∀ o, ExtG A G I o) (i : I)
    (c : ExtG A G I (some i)) :
    bigForm I σ (Function.update q (some i) c) =
      σ (q none) (Function.update (sext I (0 : ∀ i, G i) (fun i : I => q (some i))) i.1 (c : G i.1)) := by
  have hA : (Function.update q (some i) c) none = q none := Function.update_of_ne (by simp) c q
  have hB : (fun j : I => (Function.update q (some i) c) (some j)) =
      Function.update (fun j : I => q (some j)) i c := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => hj (Option.some.inj h)), Function.update_of_ne hj]
  unfold bigForm
  rw [hA, hB]
  have := sext_update_of_mem I (0 : ∀ i, G i) (fun j : I => q (some j)) i.2 (c : G i.1)
  exact congrArg (σ (q none)) this

lemma isFormOn_bigForm (σ : A → (∀ i, G i) → ZMod p) (hσ : ∀ a, IsFormOn p I (σ a))
    (hadd : ∀ x (a b : A), σ (a + b) x = σ a x + σ b x) :
    IsFormOn p Finset.univ (bigForm I σ) := by
  refine ⟨fun x y h => ?_, fun o _ q a b => ?_⟩
  · have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  · cases o with
    | none =>
      rw [bigForm_update_none, bigForm_update_none, bigForm_update_none]
      exact hadd _ _ _
    | some i =>
      rw [bigForm_update_some, bigForm_update_some, bigForm_update_some]
      exact (hσ (q none)).2 i.1 i.2 _ a b

lemma expect_bigForm (σ : A → (∀ i, G i) → ZMod p) (hσ : ∀ a, IsFormOn p I (σ a)) :
    𝔼 q : (∀ o, ExtG A G I o), ep p (bigForm I σ q) = 𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (σ a x) := by
  classical
  let e : (∀ o, ExtG A G I o) ≃ ExtG A G I none × ∀ i : I, ExtG A G I (some i) := Equiv.piOptionEquivProd
  have h1 : 𝔼 q : (∀ o, ExtG A G I o), ep p (bigForm I σ q) =
      𝔼 z : ExtG A G I none × ∀ i : I, ExtG A G I (some i), ep p (σ z.1 (sext I (0 : ∀ i, G i) z.2)) := by
    refine Fintype.expect_equiv e _ _ (fun q => ?_)
    rfl
  rw [h1, expect_prod_univ (fun (a : ExtG A G I none) (y : ∀ i : I, ExtG A G I (some i)) =>
    ep p (σ a (sext I (0 : ∀ i, G i) y)))]
  refine Finset.expect_congr rfl fun a _ => ?_
  have := bias_sliceForm I (0 : ∀ i, G i) (hσ a)
  unfold bias at this
  exact this.symm

/-- The point of `G_0 × G_I` with `G_0`-part `a` and `G_I`-part the restriction of `x`. -/
def ptX (a : A) (x : ∀ i, G i) : ∀ o, ExtG A G I o
  | none => a
  | some i => x i.1

lemma ptX_update (a : A) (x : ∀ i, G i) {j : ι} (hj : j ∈ I) (c : G j) :
    ptX I a (Function.update x j c) =
      Function.update (ptX I a x) (some ⟨j, hj⟩) (show ExtG A G I (some ⟨j, hj⟩) from c) := by
  funext o
  cases o with
  | none =>
    exact (Function.update_of_ne (Option.some_ne_none (⟨j, hj⟩ : I)).symm
      (show ExtG A G I (some ⟨j, hj⟩) from c) (ptX I a x)).symm
  | some i =>
    by_cases hij : i = ⟨j, hj⟩
    · subst hij
      exact (Function.update_self j c x).trans
        (Function.update_self (some (⟨j, hj⟩ : I)) (show ExtG A G I (some ⟨j, hj⟩) from c) (ptX I a x)).symm
    · have hne : i.1 ≠ j := fun h => hij (Subtype.ext h)
      exact (Function.update_of_ne hne c x).trans
        (Function.update_of_ne (fun h => hij (Option.some.inj h))
          (show ExtG A G I (some ⟨j, hj⟩) from c) (ptX I a x)).symm

/-- The coordinate set `{i : ι | some i ∈ s}` of a coordinate set of the `Option I`-product. -/
def toSupp (s : Finset (Option I)) : Finset ι := s.eraseNone.map (Function.Embedding.subtype _)

lemma mem_toSupp {s : Finset (Option I)} {j : ι} : j ∈ toSupp I s ↔ ∃ h : j ∈ I, some (⟨j, h⟩ : I) ∈ s := by
  unfold toSupp
  simp only [Finset.mem_map, Finset.mem_eraseNone, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, hi⟩
  · rintro ⟨h, hs⟩
    exact ⟨⟨j, h⟩, hs, rfl⟩

/-- **`lin-sys-vanishing`, `remove-biased-part`** ([Mil26] L1020-L1021, point (b) not proved in the source: "the `G_0`-independent
variety"): a form `σ(a, x)` on `G_0 × G_I`, linear in `a`, with `‖𝔼_{a,x} e(σ)‖ ≥ η > 0` vanishes for every `a` on a multilinear
variety `Z = {ζ = 0} ⊆ G_I` of codimension `r ≤ C (log (2/η))^A` (the constants depend on `k = |I|` only and precede `p` and the
spaces). It is `arankprank_coordinate_free` for the form `bigForm σ` on the product indexed by `Option I`, with the distinguished
coordinate `none = G_0`. -/
theorem coordinate_free_sys (k : ℕ) :
    ∃ C Ae : ℝ, 0 < C ∧ 0 < Ae ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (I : Finset ι), I.card = k →
        ∀ (σ : A → (∀ i, G i) → ZMod p), (∀ a, IsFormOn p I (σ a)) →
        (∀ x (a b : A), σ (a + b) x = σ a x + σ b x) →
        ∀ η : ℝ, 0 < η → η ≤ ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (σ a x)‖ →
        ∃ (r : ℕ) (ζ : MixedLinearMap p G r), (r : ℝ) ≤ C * Real.log (2 / η) ^ Ae ∧ ζ.IsHomogeneous ∧
          (∀ t, ζ.supp t ⊆ I) ∧ ∀ x ∈ ζ.zeroSet, ∀ a, σ a x = 0 := by
  obtain ⟨C, Ae, hC, hAe, h⟩ := arankprank_coordinate_free k
  refine ⟨C, Ae, hC, hAe, ?_⟩
  intro p _ ι _ _ G _ _ _ A _ _ _ I hIk σ hσ hadd η hη hηb
  have hform := isFormOn_bigForm I σ hσ hadd
  have hbias : bias p (bigForm I σ) = 𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (σ a x) := by
    unfold bias; exact expect_bigForm I σ hσ
  obtain ⟨b, hb0, hb⟩ := bias_form_nonneg (I := (Finset.univ : Finset (Option I))) Finset.univ_nonempty hform
  have hbb : bias p (bigForm I σ) = (b : ℂ) := hb
  have hre : η ≤ (bias p (bigForm I σ)).re := by
    have h1 : ‖bias p (bigForm I σ)‖ = b := by rw [hbb, Complex.norm_real, Real.norm_of_nonneg hb0]
    rw [hbb, Complex.ofReal_re]
    rw [hbias] at h1
    linarith
  have hcard : Fintype.card (Option I) = k + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, hIk]
  obtain ⟨r, ζ, hr, hhom, hsupp, hzero⟩ := h p hcard none (ExtG A G I) (bigForm I σ) hform η hη hre
  have hcomp_none : ∀ (t : Fin r) (a a' : A) (x : ∀ i, G i),
      ζ.comp t (ptX I a x) = ζ.comp t (ptX I a' x) := by
    intro t a a' x
    refine (ζ.isFormOn t).1 _ _ fun o ho => ?_
    cases o with
    | none => exact absurd rfl (Finset.mem_erase.1 (hsupp t ho)).1
    | some i => rfl
  have hf : ∀ t, IsFormOn p (toSupp I (ζ.supp t)) (fun x => ζ.comp t (ptX I 0 x)) := by
    intro t
    refine ⟨fun x y hxy => ?_, fun j hj x a' b' => ?_⟩
    · refine (ζ.isFormOn t).1 _ _ fun o ho => ?_
      cases o with
      | none => rfl
      | some i =>
        show x i.1 = y i.1
        exact hxy i.1 ((mem_toSupp I).2 ⟨i.2, by simpa using ho⟩)
    · obtain ⟨hjI, hjs⟩ := (mem_toSupp I).1 hj
      have e1 := ptX_update I (0 : A) x hjI (a' + b')
      have e2 := ptX_update I (0 : A) x hjI a'
      have e3 := ptX_update I (0 : A) x hjI b'
      show ζ.comp t (ptX I 0 (Function.update x j (a' + b'))) =
        ζ.comp t (ptX I 0 (Function.update x j a')) + ζ.comp t (ptX I 0 (Function.update x j b'))
      rw [e1, e2, e3]
      exact (ζ.isFormOn t).2 _ hjs _ a' b'
  refine ⟨r, ⟨fun t => toSupp I (ζ.supp t), fun t x => ζ.comp t (ptX I 0 x), hf⟩, hr, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨o, ho⟩ := hhom t
    cases o with
    | none => exact absurd rfl (Finset.mem_erase.1 (hsupp t ho)).1
    | some i => exact ⟨i.1, (mem_toSupp I).2 ⟨i.2, ho⟩⟩
  · intro t j hj
    obtain ⟨hjI, _⟩ := (mem_toSupp I).1 hj
    exact hjI
  · intro x hx a
    have hq : ptX I a x ∈ ζ.zeroSet := fun t => by rw [hcomp_none t a 0 x]; exact hx t
    have h0 := hzero _ hq
    have e : σ a x = bigForm I σ (ptX I a x) := by
      unfold bigForm
      refine (hσ a).1 _ _ fun i hi => ?_
      exact (sext_of_mem I (0 : ∀ i, G i) (fun i : I => x i.1) hi).symm
    rw [e]
    exact h0

end CF

end RestrictedAPInverse.Mil26E
