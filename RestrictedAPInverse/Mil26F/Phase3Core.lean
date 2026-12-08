module

public import RestrictedAPInverse.Mil26F.Phase3Count

/-!
# [Mil26] The biased structure claim, the (ii) case

Biased structure claim of `inductivemlbogstep` ([Mil26] L1539-L1563, arXiv:2609.33733v2/multihom2.tex), the case
where condition (ii) of `mlbogregularization` fails (L1547-L1559). The (iii) case (L1561-L1563) is not treated here.

Proof (all steps are formalized):
1. a bad triple `(a, x, y)` has a direction `κ ∉ I`, coefficient vectors `μ, μ', ν, ν'` and more than `η |G_κ|²` pairs
   `(z_κ, z'_κ)` at which `M` is not `η`-quasirandom with respect to the slices (`BadAt`, `exists_badAt`);
2. for each such pair, `MLBogData.per_pair` (`Phase3Pair`): the failure of quasirandomness gives `θ̃, γ̃, ψ`, the parts
   not containing `I` are removed by Gowers-Cauchy-Schwarz (`gcs_removal_avg`), the rest is `N = M + T_a + T'_x + T''_y + Γ`
   given by enumeration data `dat` (`((m+1)p)^{16 r}` choices; the `(pm)^{O(r)}` of L1555);
3. pigeonholing over `κ`, over the pair `(z_κ, z'_κ)` and over the class `(μ, μ', ν, ν', σ, dat)` (`exists_class`, the
   `|G_κ|²·|C|` classes of data), then over the frozen coordinates `t_{[k]∖I}` (`exists_pop`) gives one package
   (`mkPkg`) with `‖bias‖ ≥ η^{2^{|I|}}/2` on `clsConst · |G₀|³` triples;
4. the slot relabelling (`exists_slot_zero`, `Phase3Count`) puts the coefficient outside `Λ` in the slot `μ`.

Reading of the printed statement (deviations): (a) the printed `bias ≥ η^{O(1)}` is `η^{2^{|I|}}/2 ≤ ‖bias‖` (norm of the
complex bias; the exponent `2^{|I|}` of `gcs_removal_avg` replaces the printed `2^k`, which is weaker); (b) `T, T', T''`
are functions `G₀ → G_{[k]} → F_p` that are forms on `I` for each `a` and additive in `a` (so forms on `{0} ∪ I`), `Γ` a form
on `I`, and the bias is the bias over `G_{[k]}` of a function of the `I`-coordinates; (c) the constant is
`η^{2^{|I|}}/2 · η² / (k p^{4r} 4 ((m+1)p)^{16r})`, i.e. `η^{O(1)} (pm)^{-O(r)}` with the number `k` of coordinates and the
`16 r` slots made explicit; (d) the conclusion counts triples with `x+a, x, y+a, y ∈ X`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E RestrictedAPInverse.Extension

section Aux

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma norm_bias_le_one (f : (∀ i, G i) → ZMod p) : ‖bias p f‖ ≤ 1 := by
  unfold bias
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  simp [norm_ep]

/-- The bias of a function of the restriction to `I` is the bias on `G_I`. -/
lemma bias_restrict (I : Finset ι) (h : (∀ i : I, G i) → ZMod p) :
    bias p (fun w : ∀ i, G i => h (I.restrict w)) = bias p h := by
  unfold bias
  rw [expect_slice I 0 (fun w => ep p (h (I.restrict w))) (fun x y hxy => by
    have : I.restrict x = I.restrict y := funext fun i => hxy i i.2
    simp only [this])]
  refine Finset.expect_congr rfl fun q _ => ?_
  simp [restrict_sext]

lemma isFormOn_sliceI_comp {I : Finset ι} {F : (∀ i, G i) → ZMod p} (hF : AddOnI I F) (t : ∀ i, G i) :
    IsFormOn p I (fun w => F (sliceI I t (I.restrict w))) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · have : sliceI I t (I.restrict x) = sliceI I t (I.restrict y) := by
      funext i
      by_cases hi : i ∈ I
      · simp [sliceI, hi, h i hi]
      · simp [sliceI, hi]
    simp only [this]
  · have e := fun c => sliceI_update I t (I.restrict x) ⟨i, hi⟩ c
    simp only [restrict_update_of_mem I x hi, e]
    exact hF i hi _ a b

end Aux

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  {d : MLBogData p k m r G₀ G} [∀ i, Fintype (G i)]

lemma isFormOn_comb (x : G₀) (μ : Fin r → ZMod p) : IsFormOn p d.I (comb (d.α x) μ) := by
  have : comb (d.α x) μ = fun w => ∑ l ∈ Finset.univ, μ l * d.α x l w := by
    funext w
    simp [comb, combLin]
  rw [this]
  exact Rank.isFormOn_sum _ _ fun l _ => Rank.isFormOn_const_mul (d.α_form x l) _

lemma isFormOn_Mform (μ μ' ν ν' : Fin r → ZMod p) (a x y : G₀) : IsFormOn p d.I (d.Mform μ μ' ν ν' a x y) := by
  unfold Mform
  exact Rank.isFormOn_add (Rank.isFormOn_add (Rank.isFormOn_add (isFormOn_comb _ _) (isFormOn_comb _ _))
    (isFormOn_comb _ _)) (isFormOn_comb _ _)

/-- The package built from the data `dat` at the frozen point `t` outside `I` ([Mil26] L1556-L1559: averaging over
`t_{[k]∖I}` makes `T_{a, t}` forms on `G_{I ∪ {0}}`). -/
def mkPkg (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ) (t : ∀ i, G i)
    (μ μ' ν ν' : Fin r → ZMod p) : Pkg d where
  μ := μ
  μ' := μ'
  ν := ν
  ν' := ν'
  T := fun a w => Tf (d := d) dat κ zz a (sliceI d.I t (d.I.restrict w))
  T' := fun a w => Tf' (d := d) dat κ zz a (sliceI d.I t (d.I.restrict w))
  T'' := fun a w => Tf'' (d := d) dat κ zz a (sliceI d.I t (d.I.restrict w))
  Γ := fun w => Gf (d := d) dat κ zz (sliceI d.I t (d.I.restrict w))
  T_form := fun a => isFormOn_sliceI_comp (addOnI_Tf dat hκ zz a) t
  T'_form := fun a => isFormOn_sliceI_comp (addOnI_Tf' dat hκ zz a) t
  T''_form := fun a => isFormOn_sliceI_comp (addOnI_Tf'' dat hκ zz a) t
  Γ_form := isFormOn_sliceI_comp (addOnI_Gf dat hκ zz) t
  T_add := fun a a' _ => Tf_add dat κ zz a a' _
  T'_add := fun a a' _ => Tf'_add dat κ zz a a' _
  T''_add := fun a a' _ => Tf''_add dat κ zz a a' _

lemma mkPkg_F (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ) (t : ∀ i, G i)
    (μ μ' ν ν' : Fin r → ZMod p) (a x y : G₀) (w : ∀ i, G i) :
    (mkPkg dat hκ zz t μ μ' ν ν').F a x y w =
      Nform d μ μ' ν ν' dat κ zz a x y (sliceI d.I t (d.I.restrict w)) := by
  have hM : d.Mform μ μ' ν ν' a x y (sliceI d.I t (d.I.restrict w)) = d.Mform μ μ' ν ν' a x y w :=
    (isFormOn_Mform μ μ' ν ν' a x y).1 _ _ fun i hi => by simp [sliceI, hi]
  simp only [Pkg.F, mkPkg, Nform, hM]

lemma bias_mkPkg_F (dat : Dat p m r) {κ : Fin k} (hκ : κ ∉ d.I) (zz : Fin 2 → G κ)
    (t : ∀ i, G i) (μ μ' ν ν' : Fin r → ZMod p) (a x y : G₀) :
    bias p ((mkPkg dat hκ zz t μ μ' ν ν').F a x y) =
      bias p (fun u : ∀ i : d.I, G i => Nform d μ μ' ν ν' dat κ zz a x y (sliceI d.I t u)) := by
  have : (mkPkg dat hκ zz t μ μ' ν ν').F a x y =
      fun w => (fun u : ∀ i : d.I, G i => Nform d μ μ' ν ν' dat κ zz a x y (sliceI d.I t u)) (d.I.restrict w) :=
    funext fun w => mkPkg_F dat hκ zz t μ μ' ν ν' a x y w
  exact (congrArg (bias p) this).trans
    (bias_restrict d.I (fun u : ∀ i : d.I, G i => Nform d μ μ' ν ν' dat κ zz a x y (sliceI d.I t u)))

section Core

variable [Fintype G₀]

open Classical in
/-- The set of pairs `(z_κ, z'_κ)` at which `M` is not `η`-quasirandom with respect to the slices. -/
def badPairs (d : MLBogData p k m r G₀ G) (η : ℝ) (a x y : G₀) (κ : Fin k) (μ μ' ν ν' : Fin r → ZMod p) :
    Finset (G κ × G κ) :=
  (Finset.univ : Finset (G κ × G κ)).filter fun π =>
    ¬ IsQuasirandomWrt p η (d.Mform μ μ' ν ν' a x y) (d.Dslice a x y κ π.1 π.2)

/-- The triple `(a, x, y)` witnesses the failure of (ii) in the direction `κ` with the coefficients `μ, μ', ν, ν'`. -/
def BadAt (d : MLBogData p k m r G₀ G) (η : ℝ) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (κ : Fin k)
    (a x y : G₀) (μ μ' ν ν' : Fin r → ZMod p) : Prop :=
  (μ ∉ Λ (x + a) ∨ μ' ∉ Λ x ∨ ν ∉ Λ (y + a) ∨ ν' ∉ Λ y) ∧ κ ∉ d.I ∧
    η * (Fintype.card (G κ) : ℝ) ^ 2 < ((badPairs d η a x y κ μ μ' ν ν').card : ℝ)

lemma exists_badAt {η : ℝ} {Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)} {a x y : G₀}
    (h : ¬ d.GoodTriple η Λ a x y) :
    ∃ (κ : Fin k) (μ μ' ν ν' : Fin r → ZMod p), BadAt d η Λ κ a x y μ μ' ν ν' := by
  unfold MLBogData.GoodTriple at h
  push Not at h
  obtain ⟨μ, μ', ν, ν', hc, κ, hκ, hlt⟩ := h
  exact ⟨κ, μ, μ', ν, ν', hc, hκ, hlt⟩

/-- The slot and the enumeration data. -/
abbrev Cls3 (p m r : ℕ) := Fin 4 × Dat p m r

instance instFintypeCls3 (p m r : ℕ) [NeZero p] : Fintype (Cls3 p m r) := inferInstance

/-- The classes of the data: `(μ, μ', ν, ν', (σ, dat))`. -/
abbrev Cls4 (p m r : ℕ) :=
  (Fin r → ZMod p) × (Fin r → ZMod p) × (Fin r → ZMod p) × (Fin r → ZMod p) × Cls3 p m r

lemma card_cls4 (p m r : ℕ) [NeZero p] :
    Fintype.card (Cls4 p m r) = p ^ (4 * r) * 4 * ((m + 1) * p) ^ (16 * r) := by
  have h1 : Fintype.card (Fin r → ZMod p) = p ^ r := by simp [ZMod.card]
  have h3 : Fintype.card (Cls3 p m r) = 4 * ((m + 1) * p) ^ (16 * r) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_dat]
  rw [Fintype.card_prod, h1, Fintype.card_prod, h1, Fintype.card_prod, h1, Fintype.card_prod, h1, h3]
  rw [show 4 * r = r + (r + (r + r)) by ring, pow_add, pow_add, pow_add]
  ring

/-- The constant of the (ii) case: the count is at least `clsConst · |G₀|³`. -/
def clsConst (p k m r n : ℕ) (η : ℝ) : ℝ :=
  η ^ 2 ^ n / 2 * (η ^ 2 / (k * (p ^ (4 * r) * 4 * ((m + 1) * p) ^ (16 * r))))

/-- **The biased structure claim, the (ii) case, before the slot normalization** ([Mil26] L1547-L1559). -/
theorem core_ii (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ) (hη : 0 < η)
    (hfail : ¬ d.CondII X Λ η) :
    ∃ (σ : Fin 4) (P : Pkg d), clsConst p k m r d.I.card η * (Fintype.card G₀ : ℝ) ^ 3 ≤
      P.cnt X Λ σ (η ^ 2 ^ d.I.card / 2) := by
  classical
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold MLBogData.CondII at hfail
  push Not at hfail
  obtain ⟨𝔅, hmem, hcard⟩ : ∃ 𝔅 : Finset (G₀ × G₀ × G₀),
      (∀ τ, τ ∈ 𝔅 ↔ (τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧
        ¬ d.GoodTriple η Λ τ.1 τ.2.1 τ.2.2)) ∧ η * (Fintype.card G₀ : ℝ) ^ 3 < 𝔅.card :=
    ⟨_, fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and], hfail⟩
  have hG₀ : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have h𝔅pos : (0 : ℝ) < 𝔅.card := lt_of_le_of_lt (by positivity) hcard
  let 𝔅κ : Fin k → Finset (G₀ × G₀ × G₀) := fun κ =>
    𝔅.filter fun τ => ∃ μ μ' ν ν', BadAt d η Λ κ τ.1 τ.2.1 τ.2.2 μ μ' ν ν'
  have hsub : 𝔅 ⊆ Finset.univ.biUnion 𝔅κ := by
    intro τ hτ
    obtain ⟨-, -, -, -, hg⟩ := (hmem τ).1 hτ
    obtain ⟨κ, μ, μ', ν, ν', hb⟩ := exists_badAt hg
    exact Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ _, Finset.mem_filter.2 ⟨hτ, μ, μ', ν, ν', hb⟩⟩
  have hk : 0 < k := by
    obtain ⟨τ, hτ⟩ : 𝔅.Nonempty := Finset.card_pos.1 (by exact_mod_cast h𝔅pos)
    obtain ⟨-, -, -, -, hg⟩ := (hmem τ).1 hτ
    obtain ⟨κ, -⟩ := exists_badAt hg
    exact Nat.pos_of_ne_zero fun h => by subst h; exact κ.elim0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨κ, hκ𝔅⟩ : ∃ κ : Fin k, (𝔅.card : ℝ) / k ≤ (𝔅κ κ).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ κ : Fin k, ((𝔅κ κ).card : ℝ) < ∑ κ : Fin k, (𝔅.card : ℝ) / k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun κ _ => hcon κ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hkR.ne'] at h1
    have h2 : (𝔅.card : ℝ) ≤ ∑ κ, ((𝔅κ κ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    linarith
  have hB : ∀ τ ∈ 𝔅κ κ, ∃ μ μ' ν ν', BadAt d η Λ κ τ.1 τ.2.1 τ.2.2 μ μ' ν ν' :=
    fun τ hτ => (Finset.mem_filter.1 hτ).2
  have hne : (𝔅κ κ).Nonempty := by
    apply Finset.card_pos.1
    have : (0 : ℝ) < (𝔅κ κ).card := lt_of_lt_of_le (by positivity) hκ𝔅
    exact_mod_cast this
  obtain ⟨τ₁, hτ₁⟩ := hne
  have hκI : κ ∉ d.I := by
    obtain ⟨μ, μ', ν, ν', hb⟩ := hB τ₁ hτ₁
    exact hb.2.1
  choose! μ₁ μ₂ μ₃ μ₄ hBad using hB
  have hσ : ∀ τ ∈ 𝔅κ κ, ∃ σ : Fin 4, ![μ₁ τ, μ₂ τ, μ₃ τ, μ₄ τ] σ ∉ Λ (xs τ.1 τ.2.1 τ.2.2 σ) := by
    intro τ hτ
    rcases (hBad τ hτ).1 with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  choose! σf hσf using hσ
  let Pr : G₀ × G₀ × G₀ → Finset (G κ × G κ) := fun τ =>
    badPairs d η τ.1 τ.2.1 τ.2.2 κ (μ₁ τ) (μ₂ τ) (μ₃ τ) (μ₄ τ)
  have hPr : ∀ τ ∈ 𝔅κ κ, η * (Fintype.card (G κ) : ℝ) ^ 2 < (Pr τ).card := fun τ hτ => (hBad τ hτ).2.2
  have hD : ∀ τ ∈ 𝔅κ κ, ∀ π ∈ Pr τ, ∃ dat : Dat p m r, η ^ 2 ^ d.I.card ≤ 𝔼 t : ∀ i, G i,
      ‖bias p (fun u : ∀ i : d.I, G i =>
        Nform d (μ₁ τ) (μ₂ τ) (μ₃ τ) (μ₄ τ) dat κ ![π.1, π.2] τ.1 τ.2.1 τ.2.2 (sliceI d.I t u))‖ := by
    intro τ hτ π hπ
    exact per_pair η hη.le τ.1 τ.2.1 τ.2.2 κ hκI π.1 π.2 (μ₁ τ) (μ₂ τ) (μ₃ τ) (μ₄ τ)
      (by simpa [Pr, badPairs] using hπ)
  choose! datf hdat using hD
  obtain ⟨π₀, ⟨m1, m2, m3, m4, s₀, dat₀⟩, hN⟩ := exists_class (𝔅κ κ) Pr
    (fun τ π => (μ₁ τ, μ₂ τ, μ₃ τ, μ₄ τ, (σf τ, datf τ π)))
  set 𝔅'' := (𝔅κ κ).filter (fun τ => π₀ ∈ Pr τ ∧
    (μ₁ τ, μ₂ τ, μ₃ τ, μ₄ τ, (σf τ, datf τ π₀)) = (m1, m2, m3, m4, (s₀, dat₀))) with h𝔅''
  have hcls : ∀ τ ∈ 𝔅'', τ ∈ 𝔅κ κ ∧ π₀ ∈ Pr τ ∧ μ₁ τ = m1 ∧ μ₂ τ = m2 ∧ μ₃ τ = m3 ∧ μ₄ τ = m4 ∧
      σf τ = s₀ ∧ datf τ π₀ = dat₀ := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hτ
    simp only [Prod.mk.injEq] at h3
    exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩
  let g : G₀ × G₀ × G₀ → (∀ i, G i) → ℝ := fun τ t =>
    ‖bias p (fun u : ∀ i : d.I, G i =>
      Nform d m1 m2 m3 m4 dat₀ κ ![π₀.1, π₀.2] τ.1 τ.2.1 τ.2.2 (sliceI d.I t u))‖
  have hg : ∀ τ ∈ 𝔅'', η ^ 2 ^ d.I.card ≤ 𝔼 t, g τ t := by
    intro τ hτ
    obtain ⟨h1, h2, e1, e2, e3, e4, e5, e6⟩ := hcls τ hτ
    have := hdat τ h1 π₀ h2
    rw [e1, e2, e3, e4, e6] at this
    exact this
  obtain ⟨t₀, ht₀⟩ := exists_pop 𝔅'' g (fun τ u => norm_bias_le_one _) (η ^ 2 ^ d.I.card)
    (by positivity) hg
  let P : Pkg d := mkPkg dat₀ hκI ![π₀.1, π₀.2] t₀ m1 m2 m3 m4
  refine ⟨s₀, P, ?_⟩
  have hcnt : (((𝔅''.filter fun τ => η ^ 2 ^ d.I.card / 2 ≤ g τ t₀).card : ℕ) : ℝ) ≤
      P.cnt X Λ s₀ (η ^ 2 ^ d.I.card / 2) := by
    unfold Pkg.cnt
    refine Nat.cast_le.2 (Finset.card_le_card fun τ hτ => ?_)
    obtain ⟨hτ𝔅'', hgt⟩ := Finset.mem_filter.1 hτ
    obtain ⟨h1, h2, e1, e2, e3, e4, e5, e6⟩ := hcls τ hτ𝔅''
    obtain ⟨hX1, hX2, hX3, hX4, -⟩ := (hmem τ).1 (Finset.mem_filter.1 h1).1
    have hs := hσf τ h1
    rw [e5, e1, e2, e3, e4] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hX1, hX2, hX3, hX4, hs, ?_⟩
    have : ‖bias p (P.F τ.1 τ.2.1 τ.2.2)‖ = g τ t₀ := by
      simp only [P, g, bias_mkPkg_F]
    rw [this]
    exact hgt
  refine le_trans ?_ hcnt
  refine le_trans ?_ ht₀
  -- counting
  have hC : (Fintype.card (Cls4 p m r) : ℝ) = p ^ (4 * r) * 4 * ((m + 1) * p) ^ (16 * r) := by
    rw [card_cls4]; push_cast; ring
  have hCpos : (0 : ℝ) < Fintype.card (Cls4 p m r) := by exact_mod_cast Fintype.card_pos
  have hQ : (Fintype.card (G κ × G κ) : ℝ) = (Fintype.card (G κ) : ℝ) ^ 2 := by
    rw [Fintype.card_prod]; push_cast; ring
  have hQpos : (0 : ℝ) < (Fintype.card (G κ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card (G κ) := by exact_mod_cast Fintype.card_pos
    positivity
  have hA : (𝔅κ κ).card * (η * (Fintype.card (G κ) : ℝ) ^ 2) ≤ ∑ τ ∈ 𝔅κ κ, ((Pr τ).card : ℝ) := by
    calc (𝔅κ κ).card * (η * (Fintype.card (G κ) : ℝ) ^ 2) =
          ∑ τ ∈ 𝔅κ κ, η * (Fintype.card (G κ) : ℝ) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun τ hτ => (hPr τ hτ).le
  rw [hQ, div_le_iff₀ (by rw [← hQ] at hQpos ⊢; positivity)] at hN
  have h2 : (𝔅κ κ).card * η ≤ 𝔅''.card * Fintype.card (Cls4 p m r) := by
    have h3 : (𝔅κ κ).card * η * (Fintype.card (G κ) : ℝ) ^ 2 ≤
        𝔅''.card * Fintype.card (Cls4 p m r) * (Fintype.card (G κ) : ℝ) ^ 2 := by
      nlinarith [hA, hN]
    exact le_of_mul_le_mul_right h3 hQpos
  have h4 : (𝔅.card : ℝ) ≤ k * (𝔅κ κ).card := by
    rwa [div_le_iff₀ hkR, mul_comm] at hκ𝔅
  unfold clsConst
  have hpow : (0 : ℝ) < (p : ℝ) ^ (4 * r) * 4 * ((m + 1) * p) ^ (16 * r) := by
    rw [← hC]; exact hCpos
  have hη1 : (0 : ℝ) < η ^ 2 ^ d.I.card := by positivity
  have key : η ^ 2 * (Fintype.card G₀ : ℝ) ^ 3 / (k * ((p : ℝ) ^ (4 * r) * 4 * ((m + 1) * p) ^ (16 * r))) ≤
      𝔅''.card := by
    rw [div_le_iff₀ (by positivity)]
    rw [← hC]
    nlinarith [h2, h4, hcard, hη, hCpos, hkR]
  calc η ^ 2 ^ d.I.card / 2 * (η ^ 2 / (↑k * (↑p ^ (4 * r) * 4 * ((↑m + 1) * ↑p) ^ (16 * r)))) *
        ↑(Fintype.card G₀) ^ 3 = η ^ 2 ^ d.I.card / 2 * (η ^ 2 * (Fintype.card G₀ : ℝ) ^ 3 /
          (k * ((p : ℝ) ^ (4 * r) * 4 * ((m + 1) * p) ^ (16 * r)))) := by ring
    _ ≤ η ^ 2 ^ d.I.card / 2 * 𝔅''.card := by
        exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **The biased structure claim of `inductivemlbogstep`, case (ii)** ([Mil26] L1539-L1559; the (iii) case is not treated
here). If condition (ii) fails for `η > 0`, there is a package `P` (forms `T, T', T'' : G₀ × G_I → F_p`, additive in the
`G₀`-variable and forms on `I`, a form `Γ` on `I`, and `μ, μ', ν, ν' ∈ F_p^r`) such that for at least
`clsConst · |G₀|³` triples `(a, x, y)` with `x + a, x, y + a, y ∈ X` we have `μ ∉ Λ_{x+a}` and
`η^{2^{|I|}} / 2 ≤ ‖bias (μ·α_{x+a} + μ'·α_x + ν·α_{y+a} + ν'·α_y + T_a + T'_x + T''_y + Γ)‖`, with
`clsConst = η^{2^{|I|}}/2 · η² / (k · p^{4r} · 4 · ((m+1) p)^{16 r})`. -/
theorem claim_biased_structure_ii (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ)
    (hη : 0 < η) (hfail : ¬ d.CondII X Λ η) :
    ∃ P : Pkg d, clsConst p k m r d.I.card η * (Fintype.card G₀ : ℝ) ^ 3 ≤
      P.cnt X Λ 0 (η ^ 2 ^ d.I.card / 2) := by
  obtain ⟨σ, P, hP⟩ := core_ii X Λ η hη hfail
  exact exists_slot_zero X Λ _ _ P hP

open Classical in
/-- The explicit form of `claim_biased_structure_ii`. -/
theorem claim_biased_structure_ii_explicit (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p))
    (η : ℝ) (hη : 0 < η) (hfail : ¬ d.CondII X Λ η) :
    ∃ (T T' T'' : G₀ → (∀ i, G i) → ZMod p) (Γ : (∀ i, G i) → ZMod p) (μ μ' ν ν' : Fin r → ZMod p),
      (∀ a, IsFormOn p d.I (T a)) ∧ (∀ a, IsFormOn p d.I (T' a)) ∧ (∀ a, IsFormOn p d.I (T'' a)) ∧
      IsFormOn p d.I Γ ∧ (∀ a a' w, T (a + a') w = T a w + T a' w) ∧
      (∀ a a' w, T' (a + a') w = T' a w + T' a' w) ∧ (∀ a a' w, T'' (a + a') w = T'' a w + T'' a' w) ∧
      clsConst p k m r d.I.card η * (Fintype.card G₀ : ℝ) ^ 3 ≤
        (((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun τ =>
          τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧ μ ∉ Λ (τ.2.1 + τ.1) ∧
            η ^ 2 ^ d.I.card / 2 ≤ ‖bias p (fun w => d.Mform μ μ' ν ν' τ.1 τ.2.1 τ.2.2 w + T τ.1 w + T' τ.2.1 w +
              T'' τ.2.2 w + Γ w)‖).card : ℝ) := by
  obtain ⟨P, hP⟩ := claim_biased_structure_ii X Λ η hη hfail
  exact ⟨P.T, P.T', P.T'', P.Γ, P.μ, P.μ', P.ν, P.ν', P.T_form, P.T'_form, P.T''_form, P.Γ_form, P.T_add,
    P.T'_add, P.T''_add, hP⟩

end Core

end MLBogData

end RestrictedAPInverse.Mil26F
