module

public import RestrictedAPInverse.Mil26E.ARankPRank
public import RestrictedAPInverse.Mil26E.LinSysVanishCore

/-!
# [Mil26] §3: removing the biased part in the dichotomy

The step `remove-biased-part` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1202-L1203), at the
level of varieties (the steps feeding the extension to `U` are not in this module):

* `biased_form_vanishing`: a form `f` on a coordinate set `I` with `‖𝔼 e(f)‖ ≥ η > 0` vanishes on a homogeneous variety
  `Z = {ζ = 0}` of codimension `≤ C (1 + log (2/η))^A` with the supports of `ζ` inside `I ∖ {j₀}`
  (`arankprank_coordinate_free` on the sub-product `G_I`; `C, A` depend on a bound `k + 1` for `|I|` only, and precede `p`
  and the spaces);
* `biased_family_variety`: the same for a family of forms on `I` each failing `η`-quasirandomness with respect to a mixed-linear
  map `V` none of whose coordinate sets contains `I`. The passage from "not `η`-quasirandom with respect to `V`" to "the form
  itself has bias `≥ η`" is Lovett's domination `dom_x` (this closes the printed step "apply `arankprank` to the components
  of `β`": `β + μ·V` is not a multilinear form, but `‖𝔼 e(β + μ·V)‖ ≤ ‖𝔼 e(β)‖`; `I` maximal in the down-set gives that no
  coordinate set of `V` contains `I`);
* `dprime_exists`: the variety `D^{𝒫∖{I}} = V ∩ (U × G_I) ∩ (Z × …)` is the zero set of a homogeneous `(𝒫∖{I})`-dependent
  mixed-linear map of codimension `≤ sV + t' sV + r_Z` (the slices of `V` at `e^{(l)}` with empty support are the constants
  `V_j(e^{(l)}) = 0`, dropped);
* `split_by_supp`: `D = V ∩ {α = 0}` with `V` the components whose coordinate set is not `I` and `α` those on `I`;
* `remove_biased_part`: the combination of `biased_family_variety` and `dprime_exists`.

`ofFam` is the re-indexing tool: a mixed-linear map from any finite family of forms.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section Sub

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- A mixed-linear map on the sub-product `G_I` (indexed by `↥I`), as a mixed-linear map on `G`. -/
def subLift (I : Finset ι) {r : ℕ} (ζ : MixedLinearMap (ι := I) (G := fun i : I => G i.1) p r) :
    MixedLinearMap p G r where
  supp t := (ζ.supp t).map (Function.Embedding.subtype (· ∈ I))
  comp t x := ζ.comp t (I.restrict x)
  isFormOn t := by
    refine ⟨fun x y h => (ζ.isFormOn t).1 _ _ fun a ha => ?_, fun i hi x a b => ?_⟩
    · exact h a.1 (Finset.mem_map.2 ⟨a, ha, rfl⟩)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hi
      have key : ∀ (a b : G c.1), ζ.comp t (I.restrict (Function.update x c.1 (a + b))) =
          ζ.comp t (I.restrict (Function.update x c.1 a)) + ζ.comp t (I.restrict (Function.update x c.1 b)) := by
        intro a b
        have e : ∀ v : G c.1, I.restrict (Function.update x c.1 v) = Function.update (I.restrict x) c v :=
          fun v => restrict_update_of_mem I x c.2 v
        rw [e, e, e]
        exact (ζ.isFormOn t).2 c hc (I.restrict x) a b
      exact key a b

lemma subLift_zeroSet (I : Finset ι) {r : ℕ} (ζ : MixedLinearMap (ι := I) (G := fun i : I => G i.1) p r)
    (x : ∀ i, G i) : x ∈ (subLift I ζ).zeroSet ↔ I.restrict x ∈ ζ.zeroSet := Iff.rfl

/-- **`arankprank` (`coordinate-free-variety`)** applied to a form on a coordinate set `I` of size at most `k + 1`
([Mil26] L519-L523, L1202): a form `f` on `I` with `η ≤ ‖𝔼 e(f)‖` vanishes on a homogeneous variety `{ζ = 0}` of
codimension `≤ C (1 + log (2/η))^A` with all coordinate sets inside `I ∖ {j₀}`. The constants `C, A` depend on `k` only. -/
theorem biased_form_vanishing (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (I : Finset ι) (j₀ : ι), j₀ ∈ I → I.card ≤ k + 1 →
        ∀ {f : (∀ i, G i) → ZMod p}, IsFormOn p I f → ∀ η : ℝ, 0 < η → η ≤ ‖𝔼 x, ep p (f x)‖ →
        ∃ (r : ℕ) (ζ : MixedLinearMap p G r), (r : ℝ) ≤ C * (1 + Real.log (2 / η)) ^ A ∧ ζ.IsHomogeneous ∧
          (∀ t, ζ.supp t ⊆ I.erase j₀) ∧ ∀ x ∈ ζ.zeroSet, f x = 0 := by
  choose C A hC hA h using fun m : ℕ => arankprank_coordinate_free m
  refine ⟨∑ m ∈ Finset.range (k + 1), C m, ∑ m ∈ Finset.range (k + 1), A m,
    Finset.sum_pos (fun m _ => hC m) (by simp), Finset.sum_pos (fun m _ => hA m) (by simp), ?_⟩
  intro p _ ι _ _ G _ _ _ I j₀ hj₀ hcard f hf η hη hb
  obtain ⟨b, hb0, hbb⟩ := bias_form_nonneg ⟨j₀, hj₀⟩ hf
  have hnorm : ‖𝔼 x, ep p (f x)‖ = b := by rw [hbb, Complex.norm_real, Real.norm_of_nonneg hb0]
  have hpos : 0 < I.card := Finset.card_pos.2 ⟨j₀, hj₀⟩
  set m : ℕ := I.card - 1 with hm
  have hmk : m < k + 1 := by omega
  have hJ : Fintype.card I = m + 1 := by rw [Fintype.card_coe]; omega
  have hf' := isFormOn_sliceForm_self I (0 : ∀ i, G i) hf
  have hbias : bias p (sliceForm I (0 : ∀ i, G i) f) = bias p f := (bias_sliceForm I 0 hf).symm
  have hre : η ≤ (bias p (sliceForm I (0 : ∀ i, G i) f)).re := by
    rw [hbias]
    have : bias p f = (b : ℂ) := hbb
    rw [this, Complex.ofReal_re]
    rw [hnorm] at hb; exact hb
  obtain ⟨r, ζ, hr, hhom, hsupp, hzero⟩ := h m p hJ ⟨j₀, hj₀⟩ (fun i : I => G i.1) _ hf' η hη hre
  refine ⟨r, subLift I ζ, ?_, ?_, ?_, ?_⟩
  · refine hr.trans ?_
    have hL : Real.log 2 ≤ Real.log (2 / η) := by
      have hη1 : η ≤ 1 := by
        have : ‖𝔼 x, ep p (f x)‖ ≤ 1 := by
          calc ‖𝔼 x, ep p (f x)‖ ≤ 𝔼 x, ‖ep p (f x)‖ := RCLike.norm_expect_le (K := ℂ)
            _ = 1 := by simp [norm_ep]
        linarith
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη]; linarith)
    have hL0 : 0 < Real.log (2 / η) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
    have h1 : Real.log (2 / η) ^ A m ≤ (1 + Real.log (2 / η)) ^ A m :=
      Real.rpow_le_rpow hL0.le (by linarith) (hA m).le
    have h2 : (1 + Real.log (2 / η)) ^ A m ≤ (1 + Real.log (2 / η)) ^ (∑ m ∈ Finset.range (k + 1), A m) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (Finset.single_le_sum (f := A) (fun m _ => (hA m).le) (Finset.mem_range.2 hmk))
    have h3 : C m ≤ ∑ m ∈ Finset.range (k + 1), C m :=
      Finset.single_le_sum (f := C) (fun m _ => (hC m).le) (Finset.mem_range.2 hmk)
    calc C m * Real.log (2 / η) ^ A m ≤ C m * (1 + Real.log (2 / η)) ^ (∑ m ∈ Finset.range (k + 1), A m) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (hC m).le
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  · intro t
    obtain ⟨a, ha⟩ := hhom t
    exact ⟨a.1, Finset.mem_map.2 ⟨a, ha, rfl⟩⟩
  · intro t i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    have := hsupp t ha
    rw [Finset.mem_erase] at this ⊢
    exact ⟨fun h => this.1 (Subtype.ext h), a.2⟩
  · intro x hx
    have h0 : sliceForm I (0 : ∀ i, G i) f (I.restrict x) = 0 := hzero _ hx
    simp only [sliceForm, sext_restrict] at h0
    rw [← h0]
    exact hf.1 _ _ fun i hi => by rw [Finset.piecewise_eq_of_mem _ _ _ hi]

/-- A mixed-linear map from a finite family of forms (re-indexed by `Fin (card κ)`). -/
def ofFam {κ : Type*} [Fintype κ] (supp : κ → Finset ι) (comp : κ → (∀ i, G i) → ZMod p)
    (h : ∀ k, IsFormOn p (supp k) (comp k)) : MixedLinearMap p G (Fintype.card κ) where
  supp j := supp ((Fintype.equivFin κ).symm j)
  comp j := comp ((Fintype.equivFin κ).symm j)
  isFormOn _ := h _

lemma ofFam_zeroSet {κ : Type*} [Fintype κ] (supp : κ → Finset ι) (comp : κ → (∀ i, G i) → ZMod p)
    (h : ∀ k, IsFormOn p (supp k) (comp k)) :
    (ofFam supp comp h).zeroSet = {x | ∀ k, comp k x = 0} := by
  ext x
  simp only [MixedLinearMap.zeroSet, ofFam, Set.mem_ofPred_eq]
  exact ⟨fun hx k => by simpa using hx (Fintype.equivFin κ k), fun hx j => hx _⟩

lemma ofFam_supp {κ : Type*} [Fintype κ] (supp : κ → Finset ι) (comp : κ → (∀ i, G i) → ZMod p)
    (h : ∀ k, IsFormOn p (supp k) (comp k)) (j : Fin (Fintype.card κ)) :
    ∃ k, (ofFam supp comp h).supp j = supp k := ⟨_, rfl⟩

lemma ofFam_isHomogeneous {κ : Type*} [Fintype κ] (supp : κ → Finset ι) (comp : κ → (∀ i, G i) → ZMod p)
    (h : ∀ k, IsFormOn p (supp k) (comp k)) (hs : ∀ k, (supp k).Nonempty) :
    (ofFam supp comp h).IsHomogeneous := fun _ => hs _

lemma ofFam_isDependent {κ : Type*} [Fintype κ] (supp : κ → Finset ι) (comp : κ → (∀ i, G i) → ZMod p)
    (h : ∀ k, IsFormOn p (supp k) (comp k)) {P : Set (Finset ι)} (hs : ∀ k, supp k ∈ P) :
    (ofFam supp comp h).IsDependent P := fun _ => hs _

/-- The coordinate-free varieties of a finite family of forms on `I`, each failing `η`-quasirandomness with respect to a
mixed-linear map `V` none of whose coordinate sets contains `I` ([Mil26] L1202-L1203: "apply `arankprank` to the
components of `β`"; the bridge is Lovett's domination `dom_x`: `η ≤ ‖𝔼 e(β_l + μ·V)‖ ≤ ‖𝔼 e(β_l)‖`). -/
theorem biased_family_variety (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (I : Finset ι) (j₀ : ι), j₀ ∈ I → I.card ≤ k + 1 →
        ∀ {sV : ℕ} (V : MixedLinearMap p G sV), (∀ j, ¬ I ⊆ V.supp j) →
        ∀ {m : ℕ} (β : Fin m → (∀ i, G i) → ZMod p), (∀ l, IsFormOn p I (β l)) →
        ∀ η : ℝ, 0 < η → (∀ l, ¬ IsQuasirandomWrt p η (β l) V) →
        ∃ (r : ℕ) (ζ : MixedLinearMap p G r), (r : ℝ) ≤ m * (C * (1 + Real.log (2 / η)) ^ A) ∧
          ζ.IsHomogeneous ∧ (∀ t, ζ.supp t ⊆ I.erase j₀) ∧ ∀ x ∈ ζ.zeroSet, ∀ l, β l x = 0 := by
  obtain ⟨C, A, hC, hA, h⟩ := biased_form_vanishing k
  refine ⟨C, A, hC, hA, ?_⟩
  intro p _ ι _ _ G _ _ _ I j₀ hj₀ hcard sV V hV m β hβ η hη hbias
  have hbig : ∀ l, η ≤ ‖𝔼 x, ep p (β l x)‖ := by
    intro l
    have := hbias l
    simp only [IsQuasirandomWrt, not_forall, not_lt] at this
    obtain ⟨μ, hμ⟩ := this
    refine hμ.trans ?_
    exact dom_x ⟨j₀, hj₀⟩ (hβ l) V.supp hV V.comp V.isFormOn μ
  choose r ζ hr hhom hsupp hzero using fun l => h p G I j₀ hj₀ hcard (hβ l) η hη (hbig l)
  let κ := Σ l : Fin m, Fin (r l)
  refine ⟨Fintype.card κ, ofFam (fun q : κ => (ζ q.1).supp q.2) (fun q => (ζ q.1).comp q.2)
    (fun q => (ζ q.1).isFormOn q.2), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    calc ∑ l, (r l : ℝ) ≤ ∑ _l : Fin m, C * (1 + Real.log (2 / η)) ^ A := Finset.sum_le_sum fun l _ => hr l
      _ = _ := by simp
  · exact ofFam_isHomogeneous _ _ _ fun q => hhom q.1 q.2
  · intro t
    obtain ⟨q, hq⟩ := ofFam_supp (fun q : κ => (ζ q.1).supp q.2) (fun q => (ζ q.1).comp q.2)
      (fun q => (ζ q.1).isFormOn q.2) t
    rw [hq]; exact hsupp q.1 q.2
  · intro x hx l
    rw [ofFam_zeroSet] at hx
    exact hzero l x (fun j => hx ⟨l, j⟩)

/-- The slice of a component of `V` at the `I`-coordinates `e` (a form on `supp ∖ I`). -/
lemma isFormOn_sliceComp {sV : ℕ} (V : MixedLinearMap p G sV) (I : Finset ι) (e : ∀ i, G i) (j : Fin sV) :
    IsFormOn p (V.supp j \ I) (fun x => V.comp j (I.piecewise e x)) :=
  (V.slice I e).isFormOn j

open Classical in
/-- **`nonvanishing-or-variety-dichotomy` (`remove-biased-part`)** ([Mil26] L1202-L1203), the variety `D^{𝒫∖{I}}`:
for `I` maximal in the down-set `𝒫`, `V` homogeneous and `(𝒫∖{I})`-dependent, points `e^{(l)} ∈ V^{(I)}` and the
coordinate-free variety `Z = {ζ = 0}` (supports in `I ∖ {j₀}`), the intersection
`V ∩ (U × G_I) ∩ (Z × G_{I^c ∪ {j₀}})` (`U = ⋂_l V_{e^{(l)}}`) is the zero set of a homogeneous `(𝒫∖{I})`-dependent
mixed-linear map of codimension at most `sV + t' sV + r_Z` (the components of the slices with empty support are the
constants `V_j(e^{(l)}) = 0` and are dropped). -/
theorem dprime_exists {P : Set (Finset ι)} (hP : IsLowerSet P) {I : Finset ι} (hIP : I ∈ P)
    (hmax : ∀ J ∈ P, I ⊆ J → J = I) {sV : ℕ} (V : MixedLinearMap p G sV) (hVh : V.IsHomogeneous)
    (hVd : V.IsDependent (P \ {I})) {t' : ℕ} (e : Fin t' → ∀ i, G i) (he : ∀ l, e l ∈ V.subZeroSet I)
    {rZ : ℕ} (ζ : MixedLinearMap p G rZ) (hζh : ζ.IsHomogeneous) {j₀ : ι} (hj₀ : j₀ ∈ I)
    (hζs : ∀ t, ζ.supp t ⊆ I.erase j₀) :
    ∃ (r : ℕ) (D' : MixedLinearMap p G r), r ≤ sV + t' * sV + rZ ∧ D'.IsHomogeneous ∧
      D'.IsDependent (P \ {I}) ∧
      D'.zeroSet = V.zeroSet ∩ {x | ∀ l, I.piecewise (e l) x ∈ V.zeroSet} ∩ ζ.zeroSet := by
  have hVI : ∀ j, ¬ I ⊆ V.supp j := by
    intro j hIj
    have hj := hVd j
    exact hj.2 (hmax _ hj.1 hIj)
  let κ := Fin sV ⊕ (Σ _l : Fin t', {j : Fin sV // (V.supp j \ I).Nonempty}) ⊕ Fin rZ
  let sp : κ → Finset ι := Sum.elim V.supp (Sum.elim (fun q => V.supp q.2.1 \ I) ζ.supp)
  let cp : κ → (∀ i, G i) → ZMod p := Sum.elim V.comp
    (Sum.elim (fun q x => V.comp q.2.1 (I.piecewise (e q.1) x)) ζ.comp)
  have hf : ∀ q : κ, IsFormOn p (sp q) (cp q) := by
    rintro (j | ⟨l, j, hj⟩ | t)
    · exact V.isFormOn j
    · exact isFormOn_sliceComp V I (e l) j
    · exact ζ.isFormOn t
  have hzs : ∀ t, ζ.supp t ∈ P \ {I} := by
    intro t
    refine ⟨hP (Finset.erase_subset j₀ I |>.trans' (hζs t)) hIP, ?_⟩
    intro h
    have h1 : ζ.supp t ⊆ I.erase j₀ := hζs t
    rw [Set.mem_singleton_iff] at h
    have : j₀ ∈ ζ.supp t := h ▸ hj₀
    exact (Finset.notMem_erase j₀ I) (h1 this)
  have hss : ∀ j (_ : (V.supp j \ I).Nonempty), V.supp j \ I ∈ P \ {I} := by
    intro j _
    refine ⟨hP (Finset.sdiff_subset) (hVd j).1, ?_⟩
    intro h
    rw [Set.mem_singleton_iff] at h
    apply hVI j
    calc I = V.supp j \ I := h.symm
      _ ⊆ V.supp j := Finset.sdiff_subset
  refine ⟨Fintype.card κ, ofFam sp cp hf, ?_, ?_, ?_, ?_⟩
  · have : Fintype.card κ = sV + (∑ _l : Fin t', Fintype.card {j : Fin sV // (V.supp j \ I).Nonempty}) + rZ := by
      simp only [κ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      ring
    rw [this]
    have h2 : (∑ _l : Fin t', Fintype.card {j : Fin sV // (V.supp j \ I).Nonempty}) ≤ t' * sV := by
      calc _ ≤ ∑ _l : Fin t', sV := Finset.sum_le_sum fun _ _ => by
              simpa using Fintype.card_subtype_le (fun j : Fin sV => (V.supp j \ I).Nonempty)
        _ = t' * sV := by simp
    omega
  · refine ofFam_isHomogeneous _ _ _ ?_
    rintro (j | ⟨l, j, hj⟩ | t)
    · exact hVh j
    · exact hj
    · exact hζh t
  · refine ofFam_isDependent _ _ _ ?_
    rintro (j | ⟨l, j, hj⟩ | t)
    · exact hVd j
    · exact hss j hj
    · exact hzs t
  · rw [ofFam_zeroSet]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MixedLinearMap.zeroSet]
    have hagree : ∀ l j, ¬ (V.supp j \ I).Nonempty → V.comp j (I.piecewise (e l) x) = 0 := by
      intro l j hj
      have hsub : V.supp j ⊆ I := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hj
        exact hj
      have h1 := (V.isFormOn j).1 (I.piecewise (e l) x) (e l) fun i hi => by
        rw [Finset.piecewise_eq_of_mem _ _ _ (hsub hi)]
      rw [h1]
      exact he l j hsub
    constructor
    · intro h
      refine ⟨⟨fun j => h (Sum.inl j), fun l j => ?_⟩, fun t => h (Sum.inr (Sum.inr t))⟩
      by_cases hj : (V.supp j \ I).Nonempty
      · exact h (Sum.inr (Sum.inl ⟨l, j, hj⟩))
      · exact hagree l j hj
    · rintro ⟨⟨h1, h2⟩, h3⟩ (j | ⟨l, j, hj⟩ | t)
      · exact h1 j
      · exact h2 l j
      · exact h3 t

open Classical in
/-- Splitting a mixed-linear map by the coordinate set `I`: `D = V ∩ {α = 0}` with `V` carrying the components whose
coordinate set is not `I` and `α` the components on `I` ([Mil26] L1147: "`D = V ∩ ({α = 0} × G_{I^c})` for a
`(𝒫∖{I})`-dependent variety `V`"). -/
theorem split_by_supp {s : ℕ} (D : MixedLinearMap p G s) (I : Finset ι) :
    ∃ (sV sA : ℕ) (V : MixedLinearMap p G sV) (α : MixedLinearMap p G sA), sV + sA = s ∧
      (∀ j, ∃ j', V.supp j = D.supp j' ∧ D.supp j' ≠ I) ∧ (∀ j, α.supp j = I) ∧
      (∀ j, ∃ j', V.supp j = D.supp j' ∧ V.comp j = D.comp j') ∧
      D.zeroSet = V.zeroSet ∩ α.zeroSet := by
  let κ₁ := {j : Fin s // D.supp j ≠ I}
  let κ₂ := {j : Fin s // D.supp j = I}
  have hc : Fintype.card κ₁ + Fintype.card κ₂ = s := by
    have h3 : Fintype.card κ₁ + Fintype.card κ₂ = Fintype.card (Fin s) := by
      simp only [κ₁, κ₂]
      rw [Fintype.card_subtype_compl (fun j : Fin s => D.supp j = I)]
      have := Fintype.card_subtype_le (fun j : Fin s => D.supp j = I)
      simp only [Fintype.card_fin] at this ⊢
      omega
    simpa using h3
  refine ⟨Fintype.card κ₁, Fintype.card κ₂,
    ofFam (fun q : κ₁ => D.supp q.1) (fun q => D.comp q.1) (fun q => D.isFormOn q.1),
    ofFam (fun q : κ₂ => D.supp q.1) (fun q => D.comp q.1) (fun q => D.isFormOn q.1), hc, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨((Fintype.equivFin κ₁).symm j).1, rfl, ((Fintype.equivFin κ₁).symm j).2⟩
  · intro j
    exact ((Fintype.equivFin κ₂).symm j).2
  · intro j
    exact ⟨((Fintype.equivFin κ₁).symm j).1, rfl, rfl⟩
  · rw [ofFam_zeroSet, ofFam_zeroSet]
    ext x
    simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun q => h q.1, fun q => h q.1⟩
    · rintro ⟨h1, h2⟩ j
      by_cases hj : D.supp j = I
      · exact h2 ⟨j, hj⟩
      · exact h1 ⟨j, hj⟩

/-- **`nonvanishing-or-variety-dichotomy` (`remove-biased-part`)** ([Mil26] L1202-L1203), the whole step at the level of
varieties: the constants `C, A` depend on `k` only (they precede `p` and the spaces). For `I` maximal in the down-set `𝒫`
with `1 ≤ |I| ≤ k + 1`, a homogeneous `(𝒫∖{I})`-dependent `V`, points `e^{(l)} ∈ V^{(I)}`, and forms `β_l` on `I` failing
`η`-quasirandomness with respect to `V`, there is a homogeneous `(𝒫∖{I})`-dependent `D'` of codimension at most
`sV + t' sV + m C (1 + log (2/η))^A` with `D' = V ∩ (U × G_I) ∩ {ζ = 0}` (`ζ` of supports in `I ∖ {j₀}`), inside
`{β = 0}`. -/
theorem remove_biased_part (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        {P : Set (Finset ι)}, IsLowerSet P → ∀ {I : Finset ι}, I ∈ P → (∀ J ∈ P, I ⊆ J → J = I) →
        ∀ {j₀ : ι}, j₀ ∈ I → I.card ≤ k + 1 →
        ∀ {sV : ℕ} (V : MixedLinearMap p G sV), V.IsHomogeneous → V.IsDependent (P \ {I}) →
        ∀ {t' : ℕ} (e : Fin t' → ∀ i, G i), (∀ l, e l ∈ V.subZeroSet I) →
        ∀ {m : ℕ} (β : Fin m → (∀ i, G i) → ZMod p), (∀ l, IsFormOn p I (β l)) →
        ∀ η : ℝ, 0 < η → (∀ l, ¬ IsQuasirandomWrt p η (β l) V) →
        ∃ (rZ : ℕ) (ζ : MixedLinearMap p G rZ) (r : ℕ) (D' : MixedLinearMap p G r),
          (r : ℝ) ≤ sV + t' * sV + m * (C * (1 + Real.log (2 / η)) ^ A) ∧ ζ.IsHomogeneous ∧
          (∀ t, ζ.supp t ⊆ I.erase j₀) ∧ D'.IsHomogeneous ∧ D'.IsDependent (P \ {I}) ∧
          D'.zeroSet = V.zeroSet ∩ {x | ∀ l, I.piecewise (e l) x ∈ V.zeroSet} ∩ ζ.zeroSet ∧
          ∀ x ∈ D'.zeroSet, ∀ l, β l x = 0 := by
  obtain ⟨C, A, hC, hA, h⟩ := biased_family_variety k
  refine ⟨C, A, hC, hA, ?_⟩
  intro p _ ι _ _ G _ _ _ P hP I hIP hmax j₀ hj₀ hcard sV V hVh hVd t' e he m β hβ η hη hbias
  have hVI : ∀ j, ¬ I ⊆ V.supp j := by
    intro j hIj
    have hj := hVd j
    exact hj.2 (hmax _ hj.1 hIj)
  obtain ⟨rZ, ζ, hr, hζh, hζs, hζz⟩ := h p G I j₀ hj₀ hcard V hVI β hβ η hη hbias
  obtain ⟨r, D', hrD, hDh, hDd, hDz⟩ := dprime_exists hP hIP hmax V hVh hVd e he ζ hζh hj₀ hζs
  refine ⟨rZ, ζ, r, D', ?_, hζh, hζs, hDh, hDd, hDz, ?_⟩
  · have : (r : ℝ) ≤ sV + t' * sV + rZ := by exact_mod_cast hrD
    linarith
  · intro x hx l
    rw [hDz] at hx
    exact hζz x hx.2 l

end Sub

end RestrictedAPInverse.Mil26E
