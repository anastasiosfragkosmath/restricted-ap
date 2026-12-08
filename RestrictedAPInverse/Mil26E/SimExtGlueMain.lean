module

public import RestrictedAPInverse.Mil26E.SimExtGlueMain2
public import RestrictedAPInverse.Mil26E.SimExtAlmostExt

/-!
# [Mil26] §4: the gluing and global extension

Step `gluing-and-global-extension` of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L923-L929): `glue_main`.

Let `Y` be the set of good slices (`claim_good_slices`), `A ⊆ V ∩ (U^{(I^c)} × G_I)` the points over `Y`, `φ'` the merge of the
slice extensions (`SimExtGlueSpec.lean`), and `GlueRel` the relation "the three points of the triple lie in `A` and, in a
direction `d ∉ I`, `α` is `η^{1/4}`-quasirandom with respect to the pair of slices". By `glue_rel_respects` `φ'`
respects every related triple (`tau_zero` in a direction `d ∉ I`). The count of the failing pairs inside the slice
`V_a²` that `almost_multilinear_extension_weak` requires (`glue_dir_count`, from `glue_count_dir` and `markov_bad`, using
`pair_slices_quasirandom`) holds with `ε = √(6 η^{1/4} p^{4r})`. The extension `Φ` is then compared with `φ` and `ψ` by the
uniqueness lemma `TED.uniq_sparse_full` (`glue_conclude`), and is unique by `good_point_zero` and the same lemma.

Statement conventions: the hypothesis `hqr` (quasirandomness of `α` with respect to `(β, γ)`, input of the claim on good slices)
is a hypothesis of `glue_main`; the proposition `simext-singlestepprop` has only the pair hypothesis, from which `hqr` follows
when `I^c ≠ ∅` (`SimExtProp.lean`, if present). The constant `C` depends on `k` only; `η ≤ p^{-C(r+1)}` (the printed `p^{-Cr}` fails for `r = 0`).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Numerics

/-- The parameters of the gluing: `θ = η^{1/4}`, `ε = √(6 θ p^{4r})`. -/
lemma glue_numerics {p : ℕ} (hp : 2 ≤ p) (r : ℕ) {η θ ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hθ : θ = η ^ (1 / 4 : ℝ)) (hε : ε = Real.sqrt (6 * θ * (p : ℝ) ^ (4 * r))) (M : ℕ) :
    (3 * (Real.sqrt η * (p : ℝ) ^ (r + r)) + θ + 2 * θ * (p : ℝ) ^ ((r + r) + (r + r)) ≤ ε * ε) ∧
    (θ ≤ ((p : ℝ) ^ ((2 * M + 7) * (r + 1)))⁻¹ → ε ≤ ((p : ℝ) ^ (M * (r + 1)))⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.rpow_pos_of_pos hη0 _
  have hθ4 : θ ^ 4 = η := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
  have hθ2 : θ ^ 2 = Real.sqrt η := by
    rw [hθ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact Real.rpow_le_one hη0.le hη1 (by norm_num)
  have hsη : Real.sqrt η ≤ θ := by rw [← hθ2]; nlinarith
  have h4r : (1 : ℝ) ≤ (p : ℝ) ^ (4 * r) := one_le_pow₀ hp1
  have hpr : (p : ℝ) ^ (r + r) ≤ (p : ℝ) ^ (4 * r) := pow_le_pow_right₀ hp1 (by omega)
  have hpe : (p : ℝ) ^ ((r + r) + (r + r)) = (p : ℝ) ^ (4 * r) := by congr 1; ring
  have hεε : ε * ε = 6 * θ * (p : ℝ) ^ (4 * r) := by
    rw [hε]; exact Real.mul_self_sqrt (by positivity)
  refine ⟨?_, fun hθM => ?_⟩
  · rw [hεε, hpe]
    have h1 : Real.sqrt η * (p : ℝ) ^ (r + r) ≤ θ * (p : ℝ) ^ (4 * r) :=
      mul_le_mul hsη hpr (by positivity) hθ0.le
    nlinarith
  · have hy0 : 0 ≤ ((p : ℝ) ^ (M * (r + 1)))⁻¹ := by positivity
    rw [hε]
    refine Real.sqrt_le_iff.2 ⟨hy0, ?_⟩
    have h6 : (6 : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp2 3]
    have hq : ((p : ℝ) ^ (M * (r + 1)))⁻¹ ^ 2 = ((p : ℝ) ^ (2 * M * (r + 1)))⁻¹ := by
      rw [inv_pow, ← pow_mul]; congr 2; ring
    rw [hq]
    have hkey : (p : ℝ) ^ 3 * (p : ℝ) ^ (4 * r) * ((p : ℝ) ^ ((2 * M + 7) * (r + 1)))⁻¹ ≤
        ((p : ℝ) ^ (2 * M * (r + 1)))⁻¹ := by
      rw [← pow_add, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hp1 (by nlinarith)
    calc 6 * θ * (p : ℝ) ^ (4 * r) ≤ (p : ℝ) ^ 3 * θ * (p : ℝ) ^ (4 * r) := by gcongr
      _ = θ * ((p : ℝ) ^ 3 * (p : ℝ) ^ (4 * r)) := by ring
      _ ≤ ((p : ℝ) ^ ((2 * M + 7) * (r + 1)))⁻¹ * ((p : ℝ) ^ 3 * (p : ℝ) ^ (4 * r)) := by gcongr
      _ = (p : ℝ) ^ 3 * (p : ℝ) ^ (4 * r) * ((p : ℝ) ^ ((2 * M + 7) * (r + 1)))⁻¹ := by ring
      _ ≤ _ := hkey

end Numerics

section GlueRelSec

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- In a direction `d ∉ I`, `α` is `θ`-quasirandom with respect to the pair of slices at the base point `a`
(vacuous in a direction of `I`). -/
def PairG (I : Finset ι) (α : (∀ i, G i) → ZMod p) {r : ℕ} (β γ : MixedLinearMap p G r) (θ : ℝ) (d : ι)
    (a : ∀ i, G i) (x y : G d) : Prop :=
  d ∈ I ∨ IsQuasirandomWrt p θ (fun z => α ((Iᶜ \ {d}).piecewise a z))
    ((pairMap (β.append γ) d x y).slice (Iᶜ \ {d}) a)

/-- The relation of respected triples of the gluing: the three points are in the good set `A` and, in a direction
`d ∉ I`, the pair of slices is quasirandom. -/
def GlueRel (I : Finset ι) (α : (∀ i, G i) → ZMod p) {r : ℕ} (β γ : MixedLinearMap p G r) (θ : ℝ)
    (A : Finset (∀ i, G i)) (d : ι) (a : ∀ i, G i) (x y : G d) : Prop :=
  (Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧ Function.update a d (x + y) ∈ A) ∧
    (d ∉ I → PairG I α β γ θ d a x y)

open Classical in
/-- The count hypothesis of `almost_multilinear_extension_weak` in direction `d` for the relation `GlueRel`. -/
theorem glue_dir_count (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) (hI : I.Nonempty) {η θ ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hθ : θ = η ^ (1 / 4 : ℝ)) (hε0 : 0 < ε)
    (hε : 3 * (Real.sqrt η * (p : ℝ) ^ (r + r)) + θ + 2 * θ * (p : ℝ) ^ ((r + r) + (r + r)) ≤ ε * ε)
    (Wz : Set (∀ i, G i)) (htc : IsTripleClosed Wz) (Gd : (∀ i, G i) → Prop) (A : Finset (∀ i, G i))
    (hA : ∀ x, x ∈ A ↔ x ∈ Wz ∧ Gd x)
    (hS : ((univ.filter fun x : ∀ i, G i => x ∈ Wz ∧ ¬ Gd x).card : ℝ) ≤
      (Real.sqrt η * (p : ℝ) ^ (r + r)) * Fintype.card (∀ i, G i)) (d : ι)
    (hpair : d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p η α (pairMap (β.append γ) d ab.1 ab.2)).card : ℝ) ≤
          η * (Fintype.card (G d) : ℝ) ^ 2) (X : (∀ i, G i) → Prop) :
    ((Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ X a ∧
        ε * (Fintype.card (G d) : ℝ) ^ 2 <
          ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧
            Function.update a d q.2 ∈ Wz ∧ ¬ GlueRel I α β γ θ A d a q.1 q.2).card : ℝ)).card : ℝ) ≤
      ε * (Finset.univ.filter fun a : ∀ i, G i => a d = 0).card := by
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.rpow_pos_of_pos hη0 _
  have hpe : ∀ y' : ∀ i, G i, (univ.filter fun ab : G d × G d => ¬ PairG I α β γ θ d y' ab.1 ab.2) =
      univ.filter fun ab : G d × G d => d ∉ I ∧ ¬ IsQuasirandomWrt p θ
        (fun z => α ((Iᶜ \ {d}).piecewise y' z))
        ((pairMap (β.append γ) d ab.1 ab.2).slice (Iᶜ \ {d}) y') := by
    intro y'
    refine Finset.filter_congr fun ab _ => ?_
    simp only [PairG, not_or]
  have hTinv : ∀ (y : ∀ i, G i) (t : G d),
      (θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ PairG I α β γ θ d y ab.1 ab.2).card : ℝ)) ↔
      (θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ PairG I α β γ θ d (Function.update y d t) ab.1 ab.2).card : ℝ)) := by
    intro y t
    by_cases hdI : d ∈ I
    · have h0 : ∀ y' : ∀ i, G i, ((univ.filter fun ab : G d × G d => ¬ PairG I α β γ θ d y' ab.1 ab.2).card : ℝ)
          = 0 := by
        intro y'
        rw [hpe y']; simp [hdI]
      rw [h0 y, h0 (Function.update y d t)]
    · have hdJ : d ∉ Iᶜ \ {d} := by simp
      rw [hpe y, hpe (Function.update y d t)]
      have e3 : (univ.filter fun ab : G d × G d => d ∉ I ∧ ¬ IsQuasirandomWrt p θ
            (fun z => α ((Iᶜ \ {d}).piecewise (Function.update y d t) z))
            ((pairMap (β.append γ) d ab.1 ab.2).slice (Iᶜ \ {d}) (Function.update y d t))) =
          univ.filter fun ab : G d × G d => d ∉ I ∧ ¬ IsQuasirandomWrt p θ
            (fun z => α ((Iᶜ \ {d}).piecewise y z))
            ((pairMap (β.append γ) d ab.1 ab.2).slice (Iᶜ \ {d}) y) :=
        Finset.filter_congr fun ab _ => and_congr_right fun _ =>
          not_congr (pairGood_update (β.append γ) α hdJ θ y t ab.1 ab.2)
      rw [e3]
  have hT : ((univ.filter fun y : ∀ i, G i => θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ PairG I α β γ θ d y ab.1 ab.2).card : ℝ)).card : ℝ) ≤
        (2 * θ * (p : ℝ) ^ ((r + r) + (r + r))) * Fintype.card (∀ i, G i) := by
    by_cases hdI : d ∈ I
    · have h0 : ∀ y' : ∀ i, G i, ((univ.filter fun ab : G d × G d => ¬ PairG I α β γ θ d y' ab.1 ab.2).card : ℝ)
          = 0 := by
        intro y'
        rw [hpe y']; simp [hdI]
      have : (univ.filter fun y : ∀ i, G i => θ * (Fintype.card (G d) : ℝ) ^ 2 <
          ((univ.filter fun ab : G d × G d => ¬ PairG I α β γ θ d y ab.1 ab.2).card : ℝ)) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun y _ => by rw [h0 y]; simp; positivity
      rw [this]; simp; positivity
    · have hIJ : (I ∩ (Iᶜ \ {d})ᶜ).Nonempty := by
        obtain ⟨i, hi⟩ := hI
        exact ⟨i, by simp [hi]⟩
      have := pair_slices_quasirandom hIJ hα (β.append γ) d hη0 hη1 (hpair hdI)
      rw [← hθ] at this
      simp only [hpe, hdI, not_false_eq_true, true_and]
      exact this
  have key := glue_hcount d Wz htc Gd A hA (d ∉ I) (PairG I α β γ θ d) hθ0.le hε0 hε hS hTinv hT X
  convert key using 8
  congr 1
  ext q
  simp [GlueRel]

/-- The merged map respects every triple of `GlueRel` (`glue_respects`). -/
theorem glue_rel_respects (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ qrExtThreshold p I.card (r + r))
    (hθ2 : θ ≤ ((p : ℝ) ^ (connC I.card * (1 + ((r + r) + (r + r)) + 1)))⁻¹)
    {φ ψ : (∀ i, G i) → H} (hφ : IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ)
    (hψ : IsMultilinearOn γ.zeroSet ψ) {φ' : (∀ i, G i) → H} (Gd : (∀ i, G i) → Prop)
    (hGd : ∀ y, Gd y → GoodData I α β γ θ y)
    (hφ' : ∀ x, Gd x → ∃ f, SliceExtSpec I α β γ φ ψ x f ∧ φ' x = f x)
    (Wz : Set (∀ i, G i)) (hWz : ∀ x ∈ Wz, x ∈ β.zeroSet) (A : Finset (∀ i, G i))
    (hA : ∀ x, x ∈ A ↔ x ∈ Wz ∧ Gd x) (d : ι) (a : ∀ i, G i) (x y : G d)
    (h : GlueRel I α β γ θ A d a x y) :
    φ' (Function.update a d x) + φ' (Function.update a d y) = φ' (Function.update a d (x + y)) := by
  obtain ⟨⟨h1, h2, h3⟩, hp⟩ := h
  exact glue_respects I hα β γ hθ0 hθ1 hθ2 hφ hψ Gd hGd hφ' d a x y ((hA _).1 h1).2 ((hA _).1 h2).2
    ((hA _).1 h3).2 (hWz _ ((hA _).1 h1).1) (hWz _ ((hA _).1 h2).1) (fun hd => (hp hd).resolve_left hd)

end GlueRelSec

section Conclude

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

open Classical

/-- Subtraction of two maps multilinear on a set. -/
lemma isMultilinearOn_sub {S : Set (∀ i, G i)} {f g : (∀ i, G i) → H} (hf : IsMultilinearOn S f)
    (hg : IsMultilinearOn S g) : IsMultilinearOn S (fun x => f x - g x) := by
  intro i x a b h1 h2 h3
  have e1 := hf i x a b h1 h2 h3
  have e2 := hg i x a b h1 h2 h3
  simp only
  rw [← e1, ← e2]
  abel

lemma isMultilinearOn_mono {S T : Set (∀ i, G i)} {f : (∀ i, G i) → H} (hST : S ⊆ T)
    (hf : IsMultilinearOn T f) : IsMultilinearOn S f :=
  fun i x a b h1 h2 h3 => hf i x a b (hST h1) (hST h2) (hST h3)

/-- A map multilinear on a homogeneous variety and nonzero at few points vanishes (a wrapper of `TED.uniq_sparse_full`). -/
lemma sparse_zero {m : ℕ} (B : MixedLinearMap p G m) (hB : B.IsHomogeneous) (Δ : (∀ i, G i) → H)
    (hΔ : IsMultilinearOn B.zeroSet Δ) {δ : ℝ} (hδ : δ ≤ TED.deltaU p (Fintype.card ι) m)
    (hsp : ((univ.filter fun x => x ∈ B.zeroSet ∧ Δ x ≠ 0).card : ℝ) ≤ δ * Fintype.card (∀ i, G i)) :
    ∀ x ∈ B.zeroSet, Δ x = 0 :=
  TED.uniq_sparse_full B hB Δ hΔ (hsp.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))

/-- The conclusion of the gluing: the global map `Φ` agrees with `φ` on `V ∩ (U^{(I^c)} × G_I) ∩ {α = 0}` and with `ψ`
on `V ∩ U`, and is unique with these properties. -/
theorem glue_conclude (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) (hI : I.Nonempty) (hβh : β.IsHomogeneous) (hγh : γ.IsHomogeneous) {θ : ℝ}
    (hθ1 : θ ≤ qrExtThreshold p I.card (r + r)) {φ ψ : (∀ i, G i) → H}
    (hφ : IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ) (hψ : IsMultilinearOn γ.zeroSet ψ)
    (Gd : (∀ i, G i) → Prop) (hGd : ∀ y, Gd y → GoodData I α β γ θ y) {φ' : (∀ i, G i) → H}
    (hφ' : ∀ x, Gd x → ∃ f, SliceExtSpec I α β γ φ ψ x f ∧ φ' x = f x) (A : Finset (∀ i, G i))
    (hA : ∀ x, x ∈ A ↔ x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ Gd x) (Z : Finset (∀ i, G i)) (hZA : Z ⊆ A)
    {Φ : (∀ i, G i) → H} (hΦm : IsMultilinearOn (β.append (subMap γ Iᶜ)).zeroSet Φ)
    (hΦZ : ∀ x ∈ Z, Φ x = φ' x) {δ₁ δ₂ : ℝ}
    (hδ₁a : δ₁ ≤ TED.deltaU p (Fintype.card ι) ((r + r) + 1)) (hδ₁b : δ₁ ≤ TED.deltaU p (Fintype.card ι) (r + r))
    (hZs : ((univ.filter fun x => x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ x ∉ Z).card : ℝ) ≤
      δ₁ * Fintype.card (∀ i, G i))
    (hδ₂ : δ₂ ≤ TED.deltaU p (Fintype.card ι) (r + r))
    (hS : ((univ.filter fun x : ∀ i, G i => x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ ¬ Gd x).card : ℝ) ≤
      δ₂ * Fintype.card (∀ i, G i)) :
    (∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Φ x = φ x) ∧
      (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Φ x = ψ x) ∧
      ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Ψ →
        (∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Ψ x = φ x) →
        (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Ψ x = ψ x) →
        ∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, Ψ x = Φ x := by
  set Wmap : MixedLinearMap p G (r + r) := β.append (subMap γ Iᶜ) with hWmap
  have hWz : Wmap.zeroSet = β.zeroSet ∩ γ.subZeroSet Iᶜ := zeroSet_W β γ I
  have hWh : Wmap.IsHomogeneous := isHomogeneous_append hβh (isHomogeneous_subMap hγh _)
  have hΦm' : IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Φ := hWz ▸ hΦm
  -- agreement with `φ`
  have hP1 : ∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Φ x = φ x := by
    set Va : MixedLinearMap p G ((r + r) + 1) := Wmap.append (alphaMap I α hα) with hVa
    have hVaz : Va.zeroSet = (β.zeroSet ∩ γ.subZeroSet Iᶜ) ∩ {x | α x = 0} := by
      rw [hVa, MixedLinearMap.zeroSet_append, hWz, zeroSet_alphaMap]
    have hVah : Va.IsHomogeneous := isHomogeneous_append hWh (isHomogeneous_alphaMap hI α hα)
    have hmem : ∀ x ∈ Va.zeroSet, x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ ∧ α x = 0 := fun x hx => by
      rw [hVaz] at hx; exact hx
    have hΔ : IsMultilinearOn Va.zeroSet (fun x => Φ x - φ x) := by
      refine isMultilinearOn_sub (isMultilinearOn_mono ?_ hΦm') (isMultilinearOn_mono ?_ hφ)
      · intro x hx; exact (hmem x hx).1
      · intro x hx; exact ⟨(hmem x hx).1.1, (hmem x hx).2⟩
    have := sparse_zero Va hVah _ hΔ hδ₁a (by
      refine le_trans ?_ hZs
      refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨by rw [hWz]; exact (hmem x hx.1).1, fun hxZ => hx.2 ?_⟩
      have hxA := (hA x).1 (hZA hxZ)
      rw [hΦZ x hxZ]
      have := glue_eq_phi (hφ' x hxA.2) (hmem x hx.1).1.1 (hmem x hx.1).2
      rw [this, sub_self])
    intro x hx hx0
    have := this x (by rw [hVaz]; exact ⟨hx, hx0⟩)
    exact sub_eq_zero.1 this
  -- agreement with `ψ`
  have hP2 : ∀ x ∈ β.zeroSet ∩ γ.zeroSet, Φ x = ψ x := by
    set Vu : MixedLinearMap p G (r + r) := β.append γ with hVu
    have hVuz : Vu.zeroSet = β.zeroSet ∩ γ.zeroSet := MixedLinearMap.zeroSet_append β γ
    have hVuh : Vu.IsHomogeneous := isHomogeneous_append hβh hγh
    have hΔ : IsMultilinearOn Vu.zeroSet (fun x => Φ x - ψ x) := by
      refine isMultilinearOn_sub (isMultilinearOn_mono ?_ hΦm') (isMultilinearOn_mono ?_ hψ)
      · intro x hx; rw [hVuz] at hx; exact ⟨hx.1, fun j hj => hx.2 j⟩
      · intro x hx; rw [hVuz] at hx; exact hx.2
    have := sparse_zero Vu hVuh _ hΔ hδ₁b (by
      refine le_trans ?_ hZs
      refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hVuz] at hx
      refine ⟨by rw [hWz]; exact ⟨hx.1.1, fun j hj => hx.1.2 j⟩, fun hxZ => hx.2 ?_⟩
      have hxA := (hA x).1 (hZA hxZ)
      rw [hΦZ x hxZ]
      have := glue_eq_psi (hφ' x hxA.2) hx.1.1 hx.1.2
      rw [this, sub_self])
    intro x hx
    have := this x (by rw [hVuz]; exact hx)
    exact sub_eq_zero.1 this
  refine ⟨hP1, hP2, fun Ψ hΨm hΨφ hΨψ x hx => ?_⟩
  -- uniqueness
  have hΔ : IsMultilinearOn Wmap.zeroSet (fun x => Ψ x - Φ x) := by
    rw [hWz]; exact isMultilinearOn_sub hΨm hΦm'
  have hgood : ∀ x ∈ Wmap.zeroSet, Gd x → Ψ x - Φ x = 0 := by
    intro x hxW hxG
    rw [hWz] at hxW
    refine good_point_zero I hα β γ hθ1 (Δ := fun x => Ψ x - Φ x) (isMultilinearOn_sub hΨm hΦm')
      (fun y hy hy0 => ?_) (fun y hy => ?_) hxW (hGd x hxG)
    · rw [hΨφ y hy hy0, hP1 y hy hy0, sub_self]
    · rw [hΨψ y hy, hP2 y hy, sub_self]
  have := sparse_zero Wmap hWh _ hΔ hδ₂ (by
    refine le_trans ?_ hS
    refine Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨hy.1, fun hyG => hy.2 (hgood y hy.1 hyG)⟩)
  rw [← hWz] at hx
  exact sub_eq_zero.1 (this x hx) |>.symm.symm

end Conclude

section GlueMain

open Classical

/-- The assembly of the gluing from the numerical facts (see `glue_main` for the constants): the almost-multilinear
extension applied to the merged map, and `glue_conclude`. -/
theorem glue_assemble (k : ℕ) (hk : 0 < k) :
    ∃ (C_w : ℕ) (b : ℝ), 0 < b ∧ ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)) (α : (∀ i, G i) → ZMod p), IsFormOn p I α → ∀ (r : ℕ) (β γ : MixedLinearMap p G r),
      β.IsHomogeneous → γ.IsHomogeneous → I.Nonempty → ∀ η θ ε : ℝ, 0 < η → η ≤ 1 → θ = η ^ (1 / 4 : ℝ) →
      0 < θ → θ ≤ qrExtThreshold p I.card (r + r) →
      θ ≤ ((p : ℝ) ^ (connC I.card * (1 + ((r + r) + (r + r)) + 1)))⁻¹ → 0 < ε →
      3 * (Real.sqrt η * (p : ℝ) ^ (r + r)) + θ + 2 * θ * (p : ℝ) ^ ((r + r) + (r + r)) ≤ ε * ε →
      ε ≤ ((p : ℝ) ^ (C_w * ((r + r) + 1)))⁻¹ →
      ε ^ b ≤ TED.deltaU p (Fintype.card (Fin k)) ((r + r) + 1) →
      ε ^ b ≤ TED.deltaU p (Fintype.card (Fin k)) (r + r) →
      ε * ε ≤ TED.deltaU p (Fintype.card (Fin k)) (r + r) →
      ∀ Gd : (∀ i, G i) → Prop, (∀ y, Gd y → GoodData I α β γ θ y) →
      ((univ.filter fun x : ∀ i, G i => x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ ¬ Gd x).card : ℝ) ≤
        (Real.sqrt η * (p : ℝ) ^ (r + r)) * Fintype.card (∀ i, G i) →
      (∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p η α (pairMap (β.append γ) d ab.1 ab.2)).card : ℝ) ≤
          η * (Fintype.card (G d) : ℝ) ^ 2) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ → IsMultilinearOn γ.zeroSet ψ →
      (∀ x ∈ β.zeroSet, α x = 0 → x ∈ γ.zeroSet → φ x = ψ x) →
      ∃ Φ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Φ ∧
        (∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Φ x = φ x) ∧
        (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Φ x = ψ x) ∧
        ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Ψ →
          (∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Ψ x = φ x) →
          (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Ψ x = ψ x) →
          ∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, Ψ x = Φ x := by
  obtain ⟨C_w, b, hb0, hweak⟩ := almost_multilinear_extension_weak k hk
  refine ⟨C_w, b, hb0, ?_⟩
  intro p _ G _ _ _ H _ _ I α hα r β γ hβh hγh hI η θ ε hη0 hη1 hθdef hθ0 hθ1 hθ2 hε0 hε1 hεw hδa hδb hδc Gd hGdData
    hS hpair φ ψ hφ hψ hagree
  have hWz : (β.append (subMap γ Iᶜ)).zeroSet = β.zeroSet ∩ γ.subZeroSet Iᶜ := zeroSet_W β γ I
  have hWh : (β.append (subMap γ Iᶜ)).IsHomogeneous :=
    isHomogeneous_append hβh (isHomogeneous_subMap hγh _)
  obtain ⟨A, hA⟩ : ∃ A : Finset (∀ i, G i), ∀ x, x ∈ A ↔ x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ Gd x :=
    ⟨univ.filter (fun x => x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ Gd x), fun x => by simp⟩
  obtain ⟨φ', hφ'⟩ := glue_exists I hα β γ hθ1 hφ hψ hagree Gd hGdData
  have hAV : ∀ x ∈ A, x ∈ (β.append (subMap γ Iᶜ)).zeroSet := fun x hx => ((hA x).1 hx).1
  have hRA : ∀ (d : Fin k) (a : ∀ i, G i) (x y : G d), GlueRel I α β γ θ A d a x y →
      Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧ Function.update a d (x + y) ∈ A :=
    fun d a x y h => h.1
  have hcount := fun d : Fin k => glue_dir_count I hα β γ hI hη0 hη1 hθdef hε0 hε1
    (β.append (subMap γ Iᶜ)).zeroSet (isTripleClosed_zeroSet _) Gd A hA hS d (hpair d)
    (fun a => a ∈ (β.append (subMap γ Iᶜ)).subZeroSet {d}ᶜ)
  obtain ⟨Z, hZA, hZsize, hZext⟩ := hweak p G H (r + r) (β.append (subMap γ Iᶜ)) hWh ε hε0 hεw A hAV
    (GlueRel I α β γ θ A) hRA hcount
  have hres : ∀ (d : Fin k) (a : ∀ i, G i) (x y : G d), GlueRel I α β γ θ A d a x y →
      φ' (Function.update a d x) + φ' (Function.update a d y) = φ' (Function.update a d (x + y)) :=
    fun d a x y h => glue_rel_respects I hα β γ hθ0 hθ1 hθ2 hφ hψ Gd hGdData hφ' _
      (fun x hx => by rw [hWz] at hx; exact hx.1) A hA d a x y h
  obtain ⟨Φ, hΦm, hΦZ, -⟩ := hZext φ' hres
  have hΦm' : IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Φ := hWz ▸ hΦm
  have hc₁ε : Real.sqrt η * (p : ℝ) ^ (r + r) ≤ ε * ε := by
    have h1 : 0 ≤ Real.sqrt η * (p : ℝ) ^ (r + r) := by positivity
    have h2 : 0 ≤ 2 * θ * (p : ℝ) ^ ((r + r) + (r + r)) := by positivity
    linarith
  obtain ⟨hP1, hP2, hP3⟩ := glue_conclude I hα β γ hI hβh hγh hθ1 hφ hψ Gd hGdData hφ' A hA Z hZA hΦm hΦZ
    hδa hδb hZsize hδc (hS.trans (mul_le_mul_of_nonneg_right hc₁ε (Nat.cast_nonneg _)))
  exact ⟨Φ, hΦm', hP1, hP2, hP3⟩

/-- **`simext-singlestepprop` (`gluing-and-global-extension`)** ([Mil26] L923-L929), conditional on the quasirandomness
of `α` with respect to `(β, γ)` (`hqr`). The constant `C` depends on `k` only (and on the constants of
`almost_multilinear_extension_weak`, `claim_good_slices`); `η ≤ p^{-C(r+1)}`. The map `Φ` is the unique multilinear map on
`V ∩ (U^{(I^c)} × G_I)` agreeing with `φ` on `{α = 0}` and with `ψ` on `V ∩ U`. -/
theorem glue_main (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)) (α : (∀ i, G i) → ZMod p), IsFormOn p I α → ∀ (r : ℕ) (β γ : MixedLinearMap p G r),
      β.IsHomogeneous → γ.IsHomogeneous → ∀ η : ℝ, 0 < η → η ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ →
      IsQuasirandomWrt p η α (β.append γ) →
      (∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p η α (pairMap (β.append γ) d ab.1 ab.2)).card : ℝ) ≤
          η * (Fintype.card (G d) : ℝ) ^ 2) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ → IsMultilinearOn γ.zeroSet ψ →
      (∀ x ∈ β.zeroSet, α x = 0 → x ∈ γ.zeroSet → φ x = ψ x) →
      ∃ Φ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Φ ∧
        (∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Φ x = φ x) ∧
        (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Φ x = ψ x) ∧
        ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Ψ →
          (∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Ψ x = φ x) →
          (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Ψ x = ψ x) →
          ∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, Ψ x = Φ x := by
  obtain ⟨C_w, b, hb0, hasm⟩ := glue_assemble k hk
  obtain ⟨C_g, hclaim⟩ := claim_good_slices (Fin k)
  obtain ⟨C', hC'⟩ : ∃ C' : ℕ, ((2 * k + 1 : ℕ) : ℝ) ≤ C' * b := by
    refine ⟨⌈((2 * k + 1 : ℕ) : ℝ) / b⌉₊, ?_⟩
    have := Nat.le_ceil (((2 * k + 1 : ℕ) : ℝ) / b)
    rwa [div_le_iff₀ hb0] at this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * C_w + 2 * C' + 2 * k + 2 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = vsC k + connC k := ⟨_, rfl⟩
  refine ⟨16 * K0 + 4 * (2 * M + 7) + C_g + 4 * k + 4, ?_⟩
  intro p _ G _ _ _ H _ _ I α hα r β γ hβh hγh η hη0 hηC hqr hpair φ ψ hφ hψ hagree
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hη1 : η ≤ 1 := hηC.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
  have hI : I.Nonempty := form_nonempty_of_qr hα hη1 hqr
  have hIc : I.card ≤ k := by simpa using Finset.card_le_univ I
  have hIc1 : 1 ≤ I.card := Finset.card_pos.2 hI
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = η ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; exact Real.rpow_pos_of_pos hη0 _
  have hηg : η ≤ ((p : ℝ) ^ (C_g * (r + 1)))⁻¹ :=
    inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC
  have hθK : θ ≤ ((p : ℝ) ^ (4 * K0 * (r + 1)))⁻¹ := by
    rw [hθdef]
    exact rpow_quarter_le hη0 (C := 16 * K0) (C' := 4 * K0) (n := r + 1) (by omega)
      (inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC)
  have hθM : θ ≤ ((p : ℝ) ^ ((2 * M + 7) * (r + 1)))⁻¹ := by
    rw [hθdef]
    exact rpow_quarter_le hη0 (C := 4 * (2 * M + 7)) (C' := 2 * M + 7) (n := r + 1) (by omega)
      (inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC)
  have hθ1 : θ ≤ qrExtThreshold p I.card (r + r) := by
    refine eta_le_thr hIc1 le_rfl (inv_pow_anti ?_ hθK)
    have h1 : vsC I.card ≤ K0 := (vsC_mono hIc).trans (by omega)
    calc vsC I.card * (r + r + 1) ≤ K0 * (4 * (r + 1)) := Nat.mul_le_mul h1 (by omega)
      _ = 4 * K0 * (r + 1) := by ring
  have hθ2 : θ ≤ ((p : ℝ) ^ (connC I.card * (1 + ((r + r) + (r + r)) + 1)))⁻¹ := by
    refine inv_pow_anti ?_ hθK
    have h1 : connC I.card ≤ K0 := (connC_mono hIc).trans (by omega)
    calc connC I.card * (1 + ((r + r) + (r + r)) + 1) ≤ K0 * (4 * (r + 1)) := Nat.mul_le_mul h1 (by omega)
      _ = 4 * K0 * (r + 1) := by ring
  -- the good slices
  obtain ⟨Y, hY1, hY2⟩ := hclaim p G I α hα r β γ η hηg hqr
  obtain ⟨Gd, hGd⟩ : ∃ Gd : (∀ i, G i) → Prop, Gd = fun y => y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ ∧
    GoodSlice η α β γ I y := ⟨_, rfl⟩
  have hGdData : ∀ y, Gd y → GoodData I α β γ θ y := by
    intro y hy
    rw [hGd] at hy
    obtain ⟨h1, h2, h3, ⟨a, ha, haB⟩, -⟩ := hy
    refine ⟨h1, h2, ?_, a, ha, haB⟩
    have : (fun z => α (Iᶜ.piecewise y z)) = α := funext fun z => form_piecewise hα y z
    rw [this] at h3
    rw [hθdef]
    exact h3
  have hWz : (β.append (subMap γ Iᶜ)).zeroSet = β.zeroSet ∩ γ.subZeroSet Iᶜ := zeroSet_W β γ I
  have hS : ((univ.filter fun x : ∀ i, G i => x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ ¬ Gd x).card : ℝ) ≤
      (Real.sqrt η * (p : ℝ) ^ (r + r)) * Fintype.card (∀ i, G i) := by
    obtain ⟨P, hP⟩ : ∃ P : Finset (∀ i, G i), P = univ.filter fun y =>
        y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ := ⟨_, rfl⟩
    have hYP : Y ⊆ P := fun y hy => by
      obtain ⟨h1, h2, -⟩ := hY1 y hy
      simp [hP, h1, h2]
    have hsub : (univ.filter fun x : ∀ i, G i => x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ ¬ Gd x) ⊆ P \ Y := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hxW, hxG⟩ := hx
      rw [hWz] at hxW
      refine Finset.mem_sdiff.2 ⟨?_, fun hxY => hxG ?_⟩
      · simp [hP, MixedLinearMap.zeroSet_subset_subZeroSet β Iᶜ hxW.1, hxW.2]
      · obtain ⟨h1, h2, h3⟩ := hY1 x hxY
        rw [hGd]; exact ⟨h1, h2, h3⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hYP] at h1
    have h2 : ((univ.filter fun x : ∀ i, G i => x ∈ (β.append (subMap γ Iᶜ)).zeroSet ∧ ¬ Gd x).card : ℝ) ≤
        (P.card : ℝ) - Y.card := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      rwa [Nat.cast_sub (Finset.card_le_card hYP)] at this
    have h3 : (P.card : ℝ) - Real.sqrt η * (p : ℝ) ^ (r + r) * (Fintype.card (∀ i, G i) : ℝ) ≤ Y.card := by
      rw [hP]; exact hY2
    linarith
  -- the parameters
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = Real.sqrt (6 * θ * (p : ℝ) ^ (4 * r)) := ⟨_, rfl⟩
  obtain ⟨hε1, hε2⟩ := glue_numerics hp2 r hη0 hη1 hθdef hεdef M
  have hε0 : 0 < ε := by rw [hεdef]; exact Real.sqrt_pos.2 (by positivity)
  have hεM := hε2 hθM
  have hεw : ε ≤ ((p : ℝ) ^ (C_w * ((r + r) + 1)))⁻¹ :=
    inv_pow_anti (by nlinarith [Nat.zero_le (C_w * r), Nat.zero_le (M * r)]) hεM
  have hδa : ε ^ b ≤ TED.deltaU p (Fintype.card (Fin k)) ((r + r) + 1) := by
    rw [Fintype.card_fin]
    exact TED.eps_pow_le_deltaU k C' hb0 hε0 ((r + r) + 1) hC'
      (inv_pow_anti (by nlinarith [Nat.zero_le (C' * r), Nat.zero_le (M * r)] : C' * ((r + r + 1) + 1) ≤ M * (r + 1)) hεM)
  have hδb : ε ^ b ≤ TED.deltaU p (Fintype.card (Fin k)) (r + r) := by
    rw [Fintype.card_fin]
    exact TED.eps_pow_le_deltaU k C' hb0 hε0 (r + r) hC'
      (inv_pow_anti (by nlinarith [Nat.zero_le (C' * r), Nat.zero_le (M * r)] : C' * ((r + r) + 1) ≤ M * (r + 1)) hεM)
  have hδc : ε * ε ≤ TED.deltaU p (Fintype.card (Fin k)) (r + r) := by
    rw [Fintype.card_fin]
    have := TED.eps_pow_le_deltaU k (k + 1) (a := 2) (by norm_num) hε0 (r + r) (by push_cast; linarith)
      (inv_pow_anti (by nlinarith [Nat.zero_le (k * r), Nat.zero_le (M * r)] : (k + 1) * ((r + r) + 1) ≤ M * (r + 1)) hεM)
    rwa [Real.rpow_two, sq] at this
  exact hasm p G H I α hα r β γ hβh hγh hI η θ ε hη0 hη1 hθdef hθ0 hθ1 hθ2 hε0 hε1 hεw hδa hδb hδc Gd hGdData hS
    hpair φ ψ hφ hψ hagree

end GlueMain

end RestrictedAPInverse.Mil26E
