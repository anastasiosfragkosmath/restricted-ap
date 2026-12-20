module

public import RestrictedKAP.PIT.UH4Stage
public import RestrictedKAP.PIT.Thm14S5OutN
public import RestrictedKAP.PIT.Thm14S5TransferReg

/-!
# The cleaning (I5) of [U, Proposition 5.1] at `d = 4`, part 1: the dictionary

[U] = `halving_UH.tex`, [G] = `thm14_general.tex`, [H] = `halving_general.tex`.  No `sorry`.

The cleaning of a triangle of rows is done on the level of lists: the moving supports of the
three rows (binary forms) and the unary forms cutting out the common box are appended to the
fixed list `𝔏` (strong at a large `L`), and the list ledger `RegOK p 4 L_* ω_*`
([H, Proposition 4.3]; `regOK_four`, from the ledger-form captures at the arities two and three,
`LCapStmt p 2`, `LCapStmt p 3`) gives a list `𝔏''` strong at the *fixed* threshold `L_*`.
Lemma N ([H, Lemma 4.4], `lemmaN`) bounds the number of the generators of `𝔏''` which are needed
besides those of `𝔏`.  This file translates the two relations `𝔏 ⪯ 𝔏''` and
`𝔏'' ⪯ 𝔏 ∪ 𝒩` into the tensor language (`qS`, `tS`, `van`, `Low3`) and proves the two
abstract facts on ternary spaces which replace the capture steps of [G, Proposition 7.3]:

* `idl_pair`, `idl_triple`: an element of the ideal of a set of generators on a pair/triple of
  slots is, on a box on which the unary generators vanish, a form of the binary space (resp. a
  form of the ternary space plus an element of the lower ideal).
* `qS_le_of_genLE`: `𝔏 ⪯ 𝔏''` gives `𝒬^{ab}(𝔏) ≤ 𝒬^{ab}(𝔏'') + van K`, `K` the box of `𝔏''`.
* `tS_low_of_genLE`: `𝔏 ⪯ 𝔏''` gives `𝒯^{abc}(𝔏) ⊆ 𝒯^{abc}(𝔏'') + (lower ideal of 𝔏'' on K)`.
* `nS`, `finrank_nS_le`, `qS_le_of_new`: `𝔏'' ⪯ 𝔏 ∪ 𝒩` gives
  `𝒬^{ab}(𝔏'') ≤ 𝒬^{ab}(𝔏) + 𝒩^{ab} + van K` with `dim 𝒩^{ab} ≤ #{k ∈ 𝒩 : J_k = {a, b}}`.
* `low3`: the lower ideal on a box as a subspace; `slopeT_of_low`: a space `𝒪` of ternary forms
  which lies in `𝒯'' + low3` and meets `low3` in `0` has the slope of `𝒯''`
  (the surviving old ternary forms: no capture step is needed, see `UH4Clean2.lean`).
* `lost_le`: a space `Z` of old ternary forms which lies in the lower ideal of the enlarged
  binary spaces on `K` has `L dim Z ≤ codim(K ≤ Y) + ∑ dim 𝒩` ([G, Lemma 3.3], "lost
  directions"; this is the bound [G, (7)] for the loss `z`).
* `exists_mark`: the marking `𝒬'' = s ⊕ q`, `q = 𝒬'' ∩ (𝒬 + van K)`, `dim s ≤ dim 𝒩`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.UH4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S5 RestrictedKAP.PIT.Thm14.S5.Transfer

/-! ### The lower ideal as a subspace; two abstract facts on ternary spaces -/

section Abs

variable {F : Type} [Field F]
  {A B C : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]

/-- The lower ideal `𝒬^{AB} ⊗ C^* + 𝒬^{AC} ⊗ B^* + 𝒬^{BC} ⊗ A^*` on the box `N`, as a subspace
(it contains the forms vanishing on `N`). -/
def low3 (𝒬AB : Submodule F (Bil F A B)) (𝒬AC : Submodule F (Bil F A C))
    (𝒬BC : Submodule F (Bil F B C)) (N1 : Submodule F A) (N2 : Submodule F B)
    (N3 : Submodule F C) : Submodule F (Tri F A B C) where
  carrier := {t | Low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 t}
  add_mem' := by
    rintro t t' ⟨c3, c2, c1, h3, h2, h1, h⟩ ⟨c3', c2', c1', h3', h2', h1', h'⟩
    refine ⟨c3 + c3', c2 + c2', c1 + c1', fun x => 𝒬AB.add_mem (h3 x) (h3' x),
      fun x => 𝒬AC.add_mem (h2 x) (h2' x), fun x => 𝒬BC.add_mem (h1 x) (h1' x),
      fun a ha b hb c hc => ?_⟩
    simp only [LinearMap.add_apply, h a ha b hb c hc, h' a ha b hb c hc]
    ring
  zero_mem' := ⟨0, 0, 0, fun _ => 𝒬AB.zero_mem, fun _ => 𝒬AC.zero_mem, fun _ => 𝒬BC.zero_mem,
    fun a _ b _ c _ => by simp⟩
  smul_mem' := by
    rintro r t ⟨c3, c2, c1, h3, h2, h1, h⟩
    refine ⟨r • c3, r • c2, r • c1, fun x => 𝒬AB.smul_mem _ (h3 x),
      fun x => 𝒬AC.smul_mem _ (h2 x), fun x => 𝒬BC.smul_mem _ (h1 x),
      fun a ha b hb c hc => ?_⟩
    simp only [LinearMap.smul_apply, h a ha b hb c hc, smul_eq_mul]
    ring

theorem mem_low3 {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {N1 : Submodule F A} {N2 : Submodule F B}
    {N3 : Submodule F C} {t : Tri F A B C} :
    t ∈ low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 ↔ Low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 t := Iff.rfl

theorem low3_anti {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {N1 K1 : Submodule F A} {N2 K2 : Submodule F B}
    {N3 K3 : Submodule F C} (h1 : N1 ≤ K1) (h2 : N2 ≤ K2) (h3 : N3 ≤ K3) :
    low3 𝒬AB 𝒬AC 𝒬BC K1 K2 K3 ≤ low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 := by
  rintro t ⟨c3, c2, c1, a3, a2, a1, h⟩
  exact ⟨c3, c2, c1, a3, a2, a1, fun a ha b hb c hc => h a (h1 ha) b (h2 hb) c (h3 hc)⟩

/-- **The surviving old ternary forms have the slope of the new ternary space.**  If every form
of `𝒪` is a form of `𝒯` plus an element of the lower ideal on `Y`, and no nonzero form of `𝒪`
lies in the lower ideal on `Y`, then `𝒪` has the slope of `𝒯`. -/
theorem slopeT_of_low {Y1 : Submodule F A} {Y2 : Submodule F B} {Y3 : Submodule F C} {L : ℕ}
    {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {𝒯 𝒪 : Submodule F (Tri F A B C)}
    (h𝒯 : SlopeT Y1 Y2 Y3 L 𝒬AB 𝒬AC 𝒬BC 𝒯)
    (hlow : ∀ t ∈ 𝒪, ∃ t' ∈ 𝒯, Low3 𝒬AB 𝒬AC 𝒬BC Y1 Y2 Y3 (t - t'))
    (hinj : ∀ t ∈ 𝒪, Low3 𝒬AB 𝒬AC 𝒬BC Y1 Y2 Y3 t → t = 0) :
    SlopeT Y1 Y2 Y3 L 𝒬AB 𝒬AC 𝒬BC 𝒪 := by
  intro T hT hpos
  obtain ⟨Q, φ, hQ, hcoord⟩ := exists_coords_sub (M := Tri F A B C) T
  choose t' ht' hl using fun a => hlow (Q a) (hT (hQ a))
  set g : Tri F A B C →ₗ[F] Tri F A B C := ∑ a, (φ a).smulRight (t' a) with hg
  have hg𝒯 : ∀ t, g t ∈ 𝒯 := fun t => by
    simp only [hg, LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun a _ => 𝒯.smul_mem _ (ht' a)
  have hdiff : ∀ t ∈ T, t - g t ∈ low3 𝒬AB 𝒬AC 𝒬BC Y1 Y2 Y3 := fun t ht => by
    have e0 : g t = ∑ a, φ a t • t' a := by
      simp only [hg, LinearMap.sum_apply, LinearMap.smulRight_apply]
    have e : t - g t = ∑ a, φ a t • (Q a - t' a) := by
      rw [e0]
      conv_lhs => arg 1; rw [hcoord t ht]
      simp only [smul_sub, Finset.sum_sub_distrib]
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hl a)
  have hinjg : Function.Injective (g.domRestrict T) := by
    refine (injective_iff_map_eq_zero _).2 fun t ht0 => ?_
    have h0 : g t.1 = 0 := ht0
    have h1 := hdiff t.1 t.2
    rw [h0, sub_zero] at h1
    exact Subtype.ext (hinj t.1 (hT t.2) h1)
  have hfr : finrank F ↥(T.map g) = finrank F T := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinjg
  obtain ⟨t'', ht'', hN⟩ := h𝒯 (T.map g) (by
    rintro _ ⟨t, -, rfl⟩
    exact hg𝒯 t) (by rw [hfr]; exact hpos)
  obtain ⟨t, ht, rfl⟩ := ht''
  refine ⟨t, ht, fun N1 N2 N3 h1 h2 h3 hlowt => ?_⟩
  rw [← hfr]
  refine hN N1 N2 N3 h1 h2 h3 ?_
  have a1 : t ∈ low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 := hlowt
  have a2 : t - g t ∈ low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 := low3_anti h1 h2 h3 (hdiff t ht)
  have a3 := Submodule.sub_mem _ a1 a2
  rwa [sub_sub_cancel] at a3

/-- Linear splitting of a map with values in `s + q + V` (cf. `exists_split3`). -/
theorem split_map [Fintype F] {E M : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup M] [Module F M] (s q V : Submodule F E) (c : M →ₗ[F] E)
    (hc : ∀ x, c x ∈ s ⊔ q ⊔ V) :
    ∃ cs cq cV : M →ₗ[F] E, (∀ x, cs x ∈ s) ∧ (∀ x, cq x ∈ q) ∧ (∀ x, cV x ∈ V) ∧
      c = cs + cq + cV := by
  obtain ⟨ν, κ, ω, hν, hκ, hω, hsum⟩ := exists_split3 s q V (s ⊔ q ⊔ V) le_rfl
  refine ⟨ν ∘ₗ c, κ ∘ₗ c, ω ∘ₗ c, fun x => hν _, fun x => hκ _, fun x => hω _, ?_⟩
  ext x
  simpa using hsum (c x) (hc x)

theorem cdim_cut_ker {E M : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] (Y K : Submodule F E)
    (𝒩 : Submodule F M) (c : E →ₗ[F] M) (hc : ∀ x, c x ∈ 𝒩) :
    cdim Y (K ⊓ LinearMap.ker c) ≤ cdim Y K + finrank F 𝒩 := by
  have h1 := cdim_inf_ker Y K c
  have h2 : finrank F ↥((K ⊓ Y).map c) ≤ finrank F 𝒩 :=
    Submodule.finrank_mono (by rintro _ ⟨x, -, rfl⟩; exact hc x)
  omega

/-- **Lost directions** ([G, Lemma 3.3]; the bound [G, (7)] for the loss of the cleaning): a
space `Z` of forms of the old ternary space (slope `L` on `Y` relative to `𝒬`) all of whose
members lie in the lower ideal of the enlarged binary spaces `𝒬' ≤ 𝒬 + 𝒩 + van K` on a
sub-box `K ≤ Y` has `L dim Z ≤ codim(K ≤ Y) + ∑ dim 𝒩`. -/
theorem lost_le [Fintype F] {Y1 K1 : Submodule F A} {Y2 K2 : Submodule F B} {Y3 K3 : Submodule F C}
    (hK1 : K1 ≤ Y1) (hK2 : K2 ≤ Y2) (hK3 : K3 ≤ Y3) {L : ℕ}
    {𝒬AB 𝒬AB' 𝒩AB : Submodule F (Bil F A B)} {𝒬AC 𝒬AC' 𝒩AC : Submodule F (Bil F A C)}
    {𝒬BC 𝒬BC' 𝒩BC : Submodule F (Bil F B C)} {𝒯 Z : Submodule F (Tri F A B C)}
    (h𝒯 : SlopeT Y1 Y2 Y3 L 𝒬AB 𝒬AC 𝒬BC 𝒯) (hZ : Z ≤ 𝒯)
    (hAB : 𝒬AB' ≤ 𝒬AB ⊔ 𝒩AB ⊔ van K1 K2) (hAC : 𝒬AC' ≤ 𝒬AC ⊔ 𝒩AC ⊔ van K1 K3)
    (hBC : 𝒬BC' ≤ 𝒬BC ⊔ 𝒩BC ⊔ van K2 K3)
    (hlow : ∀ t ∈ Z, Low3 𝒬AB' 𝒬AC' 𝒬BC' K1 K2 K3 t) :
    L * finrank F Z ≤ cdim Y1 K1 + cdim Y2 K2 + cdim Y3 K3 +
      (finrank F 𝒩AB + finrank F 𝒩AC + finrank F 𝒩BC) := by
  rcases Nat.eq_zero_or_pos (finrank F Z) with h0 | hpos
  · rw [h0]; simp
  obtain ⟨t, ht, hN⟩ := h𝒯 Z hZ hpos
  obtain ⟨c3, c2, c1, h3, h2, h1, hrel⟩ := hlow t ht
  obtain ⟨s3, n3, v3, hs3, hn3, hv3, e3⟩ := split_map 𝒬AB 𝒩AB (van K1 K2) c3
    (fun x => hAB (h3 x))
  obtain ⟨s2, n2, v2, hs2, hn2, hv2, e2⟩ := split_map 𝒬AC 𝒩AC (van K1 K3) c2
    (fun x => hAC (h2 x))
  obtain ⟨s1, n1, v1, hs1, hn1, hv1, e1⟩ := split_map 𝒬BC 𝒩BC (van K2 K3) c1
    (fun x => hBC (h1 x))
  have key := hN (K1 ⊓ LinearMap.ker n1) (K2 ⊓ LinearMap.ker n2) (K3 ⊓ LinearMap.ker n3)
    (inf_le_left.trans hK1) (inf_le_left.trans hK2) (inf_le_left.trans hK3)
    ⟨s3, s2, s1, hs3, hs2, hs1, fun a ha b hb c hc => by
      rw [hrel a ha.1 b hb.1 c hc.1, e3, e2, e1]
      have z3 : n3 c = 0 := hc.2
      have z2 : n2 b = 0 := hb.2
      have z1 : n1 a = 0 := ha.2
      have w3 : v3 c a b = 0 := hv3 c a ha.1 b hb.1
      have w2 : v2 b a c = 0 := hv2 b a ha.1 c hc.1
      have w1 : v1 a b c = 0 := hv1 a b hb.1 c hc.1
      simp only [LinearMap.add_apply, z3, z2, z1, w3, w2, w1, LinearMap.zero_apply, add_zero]⟩
  have b1 := cdim_cut_ker Y1 K1 𝒩BC n1 hn1
  have b2 := cdim_cut_ker Y2 K2 𝒩AC n2 hn2
  have b3 := cdim_cut_ker Y3 K3 𝒩AB n3 hn3
  omega

/-- **The marking of a cleaned binary space**: if `𝒬' ≤ 𝒬 + 𝒩 + V` (`V` the forms vanishing on
the new box), then `𝒬' = s ⊕ q` with `q = 𝒬' ∩ (𝒬 + V)` (the quotiented labels: old forms
modulo vanishing forms) and `dim s ≤ dim 𝒩` (the surviving labels: new forms). -/
theorem exists_mark {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {𝒬 𝒬' 𝒩 V : Submodule F E} (h : 𝒬' ≤ 𝒬 ⊔ 𝒩 ⊔ V) :
    ∃ s : Submodule F E, s ≤ 𝒬' ∧ s ⊓ (𝒬' ⊓ (𝒬 ⊔ V)) = ⊥ ∧ 𝒬' ≤ s ⊔ 𝒬' ⊓ (𝒬 ⊔ V) ∧
      finrank F s ≤ finrank F 𝒩 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (𝒬' ⊓ (𝒬 ⊔ V))
  have hbot : (C ⊓ 𝒬') ⊓ (𝒬' ⊓ (𝒬 ⊔ V)) = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact fun x hx => ⟨hx.2, hx.1.1⟩
  refine ⟨C ⊓ 𝒬', inf_le_right, hbot, fun x hx => ?_, ?_⟩
  · have hx' : x ∈ (𝒬' ⊓ (𝒬 ⊔ V)) ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hx'
    have hc𝒬 : c ∈ 𝒬' := by
      have := 𝒬'.sub_mem hx hu.1
      simpa using this
    rw [add_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hc, hc𝒬⟩) (Submodule.mem_sup_right hu)
  · have hd : (C ⊓ 𝒬') ⊓ (𝒬 ⊔ V) = ⊥ := by
      rw [eq_bot_iff, ← hbot]
      exact fun x hx => ⟨hx.1, hx.1.2, hx.2⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (C ⊓ 𝒬') (𝒬 ⊔ V)
    rw [hd, finrank_bot, add_zero] at h1
    have h2 : finrank F ↥(C ⊓ 𝒬' ⊔ (𝒬 ⊔ V)) ≤ finrank F ↥((𝒬 ⊔ V) ⊔ 𝒩) :=
      Submodule.finrank_mono (sup_le (inf_le_right.trans (h.trans (by
        rw [sup_assoc, sup_comm 𝒩 V, ← sup_assoc]))) le_sup_left)
    have h3 := Submodule.finrank_add_le_finrank_add_finrank (𝒬 ⊔ V) 𝒩
    omega

/-- A complement of `Z` inside `𝒯`. -/
theorem exists_rel_compl {E : Type} [AddCommGroup E] [Module F E] {Z 𝒯 : Submodule F E}
    (h : Z ≤ 𝒯) : ∃ 𝒪 : Submodule F E, 𝒪 ≤ 𝒯 ∧ 𝒪 ⊓ Z = ⊥ ∧ 𝒯 ≤ 𝒪 ⊔ Z := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Z
  refine ⟨C ⊓ 𝒯, inf_le_right, ?_, fun x hx => ?_⟩
  · rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact fun x hx => ⟨hx.2, hx.1.1⟩
  · have hx' : x ∈ Z ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hx'
    have hc𝒯 : c ∈ 𝒯 := by
      have := 𝒯.sub_mem hx (h hu)
      simpa using this
    rw [add_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hc, hc𝒯⟩) (Submodule.mem_sup_right hu)

/-- **The cleaning of one ternary space** ([G, Proposition 7.3] for the supports of size three,
at `d = 4`).  Let `𝒯` have slope `L` on `Y` relative to `𝒬`, let `𝒯'` have slope `L'` on a
sub-box `K` relative to enlarged binary spaces `𝒬' ≤ 𝒬 + 𝒩 + van K`, and let every form of `𝒯`
be a form of `𝒯'` plus an element of the lower ideal of `𝒬'` on `K`.  Then `𝒯 = 𝒪 + Z` where
`𝒪` (the surviving labels: actual old forms) has slope `L'` on `K` relative to `𝒬'`, `Z` (the
lost labels) lies in the lower ideal of `𝒬'` on `K`, and
`L dim Z ≤ codim(K ≤ Y) + ∑ dim 𝒩`. -/
theorem clean_tern [Fintype F] {Y1 K1 : Submodule F A} {Y2 K2 : Submodule F B}
    {Y3 K3 : Submodule F C} (hK1 : K1 ≤ Y1) (hK2 : K2 ≤ Y2) (hK3 : K3 ≤ Y3) {L L' : ℕ}
    {𝒬AB 𝒬AB' 𝒩AB : Submodule F (Bil F A B)} {𝒬AC 𝒬AC' 𝒩AC : Submodule F (Bil F A C)}
    {𝒬BC 𝒬BC' 𝒩BC : Submodule F (Bil F B C)} {𝒯 𝒯' : Submodule F (Tri F A B C)}
    (h𝒯 : SlopeT Y1 Y2 Y3 L 𝒬AB 𝒬AC 𝒬BC 𝒯) (h𝒯' : SlopeT K1 K2 K3 L' 𝒬AB' 𝒬AC' 𝒬BC' 𝒯')
    (hAB : 𝒬AB' ≤ 𝒬AB ⊔ 𝒩AB ⊔ van K1 K2) (hAC : 𝒬AC' ≤ 𝒬AC ⊔ 𝒩AC ⊔ van K1 K3)
    (hBC : 𝒬BC' ≤ 𝒬BC ⊔ 𝒩BC ⊔ van K2 K3)
    (hlow : ∀ t ∈ 𝒯, ∃ t' ∈ 𝒯', Low3 𝒬AB' 𝒬AC' 𝒬BC' K1 K2 K3 (t - t')) :
    ∃ 𝒪 Z : Submodule F (Tri F A B C), 𝒪 ≤ 𝒯 ∧ Z ≤ 𝒯 ∧ 𝒯 ≤ 𝒪 ⊔ Z ∧
      SlopeT K1 K2 K3 L' 𝒬AB' 𝒬AC' 𝒬BC' 𝒪 ∧ (∀ t ∈ Z, Low3 𝒬AB' 𝒬AC' 𝒬BC' K1 K2 K3 t) ∧
      L * finrank F Z ≤ cdim Y1 K1 + cdim Y2 K2 + cdim Y3 K3 +
        (finrank F 𝒩AB + finrank F 𝒩AC + finrank F 𝒩BC) := by
  obtain ⟨𝒪, h𝒪, hbot, hsup⟩ :=
    exists_rel_compl (Z := 𝒯 ⊓ low3 𝒬AB' 𝒬AC' 𝒬BC' K1 K2 K3) (𝒯 := 𝒯) inf_le_left
  refine ⟨𝒪, 𝒯 ⊓ low3 𝒬AB' 𝒬AC' 𝒬BC' K1 K2 K3, h𝒪, inf_le_left, hsup,
    slopeT_of_low h𝒯' (fun t ht => hlow t (h𝒪 ht)) (fun t ht hl => ?_), fun t ht => ht.2,
    lost_le hK1 hK2 hK3 h𝒯 inf_le_left hAB hAC hBC (fun t ht => ht.2)⟩
  have : t ∈ 𝒪 ⊓ (𝒯 ⊓ low3 𝒬AB' 𝒬AC' 𝒬BC' K1 K2 K3) := ⟨ht, h𝒪 ht, hl⟩
  rw [hbot] at this
  exact (Submodule.mem_bot F).1 this

/-- Rewriting a ternary coefficient map with values in `𝒯 ≤ 𝒪 + Z` by a map with values in
`𝒪`, on a subspace of codimension `≤ dim Z`. -/
theorem rewrite_tern [Fintype F] {X E : Type} [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {𝒯 𝒪 Z : Submodule F E} (h : 𝒯 ≤ 𝒪 ⊔ Z) (θ : X →ₗ[F] E) (hθ : ∀ x, θ x ∈ 𝒯) :
    ∃ (θ' : X →ₗ[F] E) (N : Submodule F X), (∀ x, θ' x ∈ 𝒪) ∧ (∀ x ∈ N, θ x = θ' x) ∧
      ∀ V : Submodule F X, cdim V N ≤ finrank F Z := by
  obtain ⟨ν, κ, ω, hν, hκ, hω, hsum⟩ := exists_split3 𝒪 Z ⊥ 𝒯 (by rwa [sup_bot_eq])
  refine ⟨ν ∘ₗ θ, LinearMap.ker (κ ∘ₗ θ), fun x => hν _, fun x hx => ?_, fun V => ?_⟩
  · have h1 := hsum (θ x) (hθ x)
    have h2 : κ (θ x) = 0 := hx
    have h3 : ω (θ x) = 0 := (Submodule.mem_bot F).1 (hω _)
    rw [h2, h3, add_zero, add_zero] at h1
    exact h1
  · rw [cdim_ker]
    exact Submodule.finrank_mono (by rintro _ ⟨x, -, rfl⟩; exact hκ _)

/-- Rewriting a binary coefficient tensor with values in `𝒬 ≤ q + V` by a tensor with values
in `q`, up to a tensor with values in `V`. -/
theorem rewrite_bin [Fintype F] {C P E : Type} [AddCommGroup C] [Module F C] [AddCommGroup P]
    [Module F P] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {𝒬 q V : Submodule F E} (h : 𝒬 ≤ q ⊔ V) (τ : C →ₗ[F] P →ₗ[F] E) (hτ : ∀ c d, τ c d ∈ 𝒬) :
    ∃ τq τV : C →ₗ[F] P →ₗ[F] E, (∀ c d, τq c d ∈ q) ∧ (∀ c d, τV c d ∈ V) ∧
      ∀ c d, τ c d = τq c d + τV c d := by
  obtain ⟨ν, κ, ω, hν, hκ, hω, hsum⟩ := exists_split3 q V ⊥ 𝒬 (by rwa [sup_bot_eq])
  refine ⟨τ.compr₂ ν, τ.compr₂ κ, fun c d => hν _, fun c d => hκ _, fun c d => ?_⟩
  have h1 := hsum (τ c d) (hτ c d)
  have h3 : ω (τ c d) = 0 := (Submodule.mem_bot F).1 (hω _)
  rw [h3, add_zero] at h1
  simpa only [LinearMap.compr₂_apply] using h1

end Abs

/-! ### Ideals on pairs and triples of slots -/

section Dict

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {m' : ℕ} {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

theorem sub_pair_cases : ∀ (a b : Fin 4) (I : Finset (Fin 4)), I ⊆ {a, b} → I.Nonempty →
    I = {a, b} ∨ I = {a} ∨ I = {b} := by decide

set_option maxRecDepth 100000 in
theorem sub_triple_cases : ∀ (a b c : Fin 4) (I : Finset (Fin 4)), I ⊆ {a, b, c} → I.Nonempty →
    I = {a, b, c} ∨ I = {a, b} ∨ I = {a, c} ∨ I = {b, c} ∨ I = {a} ∨ I = {b} ∨ I = {c} := by
  decide

/-- **An element of the ideal on a pair of slots** is, on a box on which the unary generators
vanish, a form of the binary space. -/
theorem idl_pair {S : Set (Finset (Fin 4) × ((∀ i, G i) → ZMod p))} {a b : Fin 4}
    (𝒬 : Submodule (ZMod p) (Bil (ZMod p) (G a) (G b))) (Ya : Submodule (ZMod p) (G a))
    (Yb : Submodule (ZMod p) (G b))
    (hS : ∀ g ∈ S, g.1 ⊆ {a, b} → (g.1 = {a, b} ∧ ∃ q ∈ 𝒬, ∀ x, g.2 x = q (x a) (x b)) ∨
      (∀ x : ∀ i, G i, x a ∈ Ya → x b ∈ Yb → g.2 x = 0))
    {f : (∀ i, G i) → ZMod p} (hf : f ∈ idl p S {a, b}) :
    ∃ q ∈ 𝒬, ∀ x : ∀ i, G i, x a ∈ Ya → x b ∈ Yb → f x = q (x a) (x b) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, hgI, ψ, hψ, rfl⟩ := hf
    rcases hS g hg hgI with ⟨hfull, q, hq, hgq⟩ | hv
    · rw [hfull, Finset.sdiff_self] at hψ
      refine ⟨ψ 0 • q, 𝒬.smul_mem _ hq, fun x _ _ => ?_⟩
      have e : ψ x = ψ 0 := hψ.1 x 0 (fun i hi => absurd hi (Finset.notMem_empty i))
      simp only [hgq x, e, LinearMap.smul_apply, smul_eq_mul]
      ring
    · exact ⟨0, 𝒬.zero_mem, fun x ha hb => by simp [hv x ha hb]⟩
  | zero => exact ⟨0, 𝒬.zero_mem, fun x _ _ => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨q, hq, h⟩ := ihf
    obtain ⟨q', hq', h'⟩ := ihg
    exact ⟨q + q', 𝒬.add_mem hq hq', fun x ha hb => by
      simp [h x ha hb, h' x ha hb]⟩
  | smul r f _ ih =>
    obtain ⟨q, hq, h⟩ := ih
    exact ⟨r • q, 𝒬.smul_mem _ hq, fun x ha hb => by simp [h x ha hb]⟩

/-- A function of the point which is, on a box, a form of `𝒯` plus an element of the lower
ideal. -/
def TriRep {a b c : Fin 4} (𝒯 : Submodule (ZMod p) (Tri (ZMod p) (G a) (G b) (G c)))
    (𝒬ab : Submodule (ZMod p) (Bil (ZMod p) (G a) (G b)))
    (𝒬ac : Submodule (ZMod p) (Bil (ZMod p) (G a) (G c)))
    (𝒬bc : Submodule (ZMod p) (Bil (ZMod p) (G b) (G c)))
    (Ya : Submodule (ZMod p) (G a)) (Yb : Submodule (ZMod p) (G b))
    (Yc : Submodule (ZMod p) (G c)) (f : (∀ i, G i) → ZMod p) : Prop :=
  ∃ t ∈ 𝒯, ∃ (c3 : G c →ₗ[ZMod p] Bil (ZMod p) (G a) (G b))
    (c2 : G b →ₗ[ZMod p] Bil (ZMod p) (G a) (G c))
    (c1 : G a →ₗ[ZMod p] Bil (ZMod p) (G b) (G c)),
    (∀ x, c3 x ∈ 𝒬ab) ∧ (∀ x, c2 x ∈ 𝒬ac) ∧ (∀ x, c1 x ∈ 𝒬bc) ∧
    ∀ x : ∀ i, G i, x a ∈ Ya → x b ∈ Yb → x c ∈ Yc →
      f x = t (x a) (x b) (x c) + c3 (x c) (x a) (x b) + c2 (x b) (x a) (x c) +
        c1 (x a) (x b) (x c)

/-- **An element of the ideal on a triple of slots** is, on a box on which the unary generators
vanish, a form of the ternary space plus an element of the lower ideal. -/
theorem idl_triple {S : Set (Finset (Fin 4) × ((∀ i, G i) → ZMod p))} {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (𝒯 : Submodule (ZMod p) (Tri (ZMod p) (G a) (G b) (G c)))
    (𝒬ab : Submodule (ZMod p) (Bil (ZMod p) (G a) (G b)))
    (𝒬ac : Submodule (ZMod p) (Bil (ZMod p) (G a) (G c)))
    (𝒬bc : Submodule (ZMod p) (Bil (ZMod p) (G b) (G c)))
    (Ya : Submodule (ZMod p) (G a)) (Yb : Submodule (ZMod p) (G b))
    (Yc : Submodule (ZMod p) (G c))
    (hS : ∀ g ∈ S, g.1 ⊆ {a, b, c} →
      (g.1 = {a, b, c} ∧ ∃ t ∈ 𝒯, ∀ x, g.2 x = t (x a) (x b) (x c)) ∨
      (g.1 = {a, b} ∧ ∃ q ∈ 𝒬ab, ∀ x, g.2 x = q (x a) (x b)) ∨
      (g.1 = {a, c} ∧ ∃ q ∈ 𝒬ac, ∀ x, g.2 x = q (x a) (x c)) ∨
      (g.1 = {b, c} ∧ ∃ q ∈ 𝒬bc, ∀ x, g.2 x = q (x b) (x c)) ∨
      (∀ x : ∀ i, G i, x a ∈ Ya → x b ∈ Yb → x c ∈ Yc → g.2 x = 0))
    {f : (∀ i, G i) → ZMod p} (hf : f ∈ idl p S {a, b, c}) :
    TriRep 𝒯 𝒬ab 𝒬ac 𝒬bc Ya Yb Yc f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, hgI, ψ, hψ, rfl⟩ := hf
    rcases hS g hg hgI with ⟨hfull, t, ht, hgt⟩ | ⟨hfull, q, hq, hgq⟩ | ⟨hfull, q, hq, hgq⟩ |
      ⟨hfull, q, hq, hgq⟩ | hv
    · rw [hfull, Finset.sdiff_self] at hψ
      refine ⟨ψ 0 • t, 𝒯.smul_mem _ ht, 0, 0, 0, fun _ => 𝒬ab.zero_mem, fun _ => 𝒬ac.zero_mem,
        fun _ => 𝒬bc.zero_mem, fun x _ _ _ => ?_⟩
      have e : ψ x = ψ 0 := hψ.1 x 0 (fun i hi => absurd hi (Finset.notMem_empty i))
      simp only [hgt x, e, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, add_zero]
      ring
    · rw [hfull, sdiff_ab hac hbc] at hψ
      refine ⟨0, 𝒯.zero_mem, (slotLin ψ c).smulRight q, 0, 0, fun _ => 𝒬ab.smul_mem _ hq,
        fun _ => 𝒬ac.zero_mem, fun _ => 𝒬bc.zero_mem, fun x _ _ _ => ?_⟩
      simp only [hgq x, LinearMap.smulRight_apply, slotLin_eq hψ x, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.zero_apply, add_zero, zero_add]
      ring
    · rw [hfull, sdiff_ac hab hbc] at hψ
      refine ⟨0, 𝒯.zero_mem, 0, (slotLin ψ b).smulRight q, 0, fun _ => 𝒬ab.zero_mem,
        fun _ => 𝒬ac.smul_mem _ hq, fun _ => 𝒬bc.zero_mem, fun x _ _ _ => ?_⟩
      simp only [hgq x, LinearMap.smulRight_apply, slotLin_eq hψ x, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.zero_apply, add_zero, zero_add]
      ring
    · rw [hfull, sdiff_bc hab hac] at hψ
      refine ⟨0, 𝒯.zero_mem, 0, 0, (slotLin ψ a).smulRight q, fun _ => 𝒬ab.zero_mem,
        fun _ => 𝒬ac.zero_mem, fun _ => 𝒬bc.smul_mem _ hq, fun x _ _ _ => ?_⟩
      simp only [hgq x, LinearMap.smulRight_apply, slotLin_eq hψ x, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.zero_apply, add_zero, zero_add]
      ring
    · exact ⟨0, 𝒯.zero_mem, 0, 0, 0, fun _ => 𝒬ab.zero_mem, fun _ => 𝒬ac.zero_mem,
        fun _ => 𝒬bc.zero_mem, fun x ha hb hc => by simp [hv x ha hb hc]⟩
  | zero =>
    exact ⟨0, 𝒯.zero_mem, 0, 0, 0, fun _ => 𝒬ab.zero_mem, fun _ => 𝒬ac.zero_mem,
      fun _ => 𝒬bc.zero_mem, fun x _ _ _ => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨t, ht, c3, c2, c1, h3, h2, h1, h⟩ := ihf
    obtain ⟨t', ht', c3', c2', c1', h3', h2', h1', h'⟩ := ihg
    refine ⟨t + t', 𝒯.add_mem ht ht', c3 + c3', c2 + c2', c1 + c1',
      fun x => 𝒬ab.add_mem (h3 x) (h3' x), fun x => 𝒬ac.add_mem (h2 x) (h2' x),
      fun x => 𝒬bc.add_mem (h1 x) (h1' x), fun x ha hb hc => ?_⟩
    simp only [Pi.add_apply, h x ha hb hc, h' x ha hb hc, LinearMap.add_apply]
    ring
  | smul r f _ ih =>
    obtain ⟨t, ht, c3, c2, c1, h3, h2, h1, h⟩ := ih
    refine ⟨r • t, 𝒯.smul_mem _ ht, r • c3, r • c2, r • c1, fun x => 𝒬ab.smul_mem _ (h3 x),
      fun x => 𝒬ac.smul_mem _ (h2 x), fun x => 𝒬bc.smul_mem _ (h1 x), fun x ha hb hc => ?_⟩
    simp only [Pi.smul_apply, h x ha hb hc, LinearMap.smul_apply, smul_eq_mul]
    ring

/-! ### Lists: the forms of `qS`, `tS` lie in the ideal -/

theorem bil_idl (hP : ProperFactors p J φ) {a b : Fin 4} (hab : a ≠ b)
    {q : Bil (ZMod p) (G a) (G b)} (hq : q ∈ qS J φ a b) :
    (fun x : ∀ i, G i => q (x a) (x b)) ∈ idl p (gens J φ) {a, b} := by
  obtain ⟨l, rfl⟩ := hq
  have e : (fun x : ∀ i, G i => evB J φ a b l (x a) (x b)) =
      ∑ j, (if J j = {a, b} then l j • φ j else 0) := by
    funext x
    rw [evB_eval hP hab l x, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    have := gen_mem (p := p) (S := gens J φ) (g := (J j, φ j)) ⟨j, rfl⟩
    rwa [h] at this
  · exact Submodule.zero_mem _

theorem tri_idl (hP : ProperFactors p J φ) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {t : Tri (ZMod p) (G a) (G b) (G c)} (ht : t ∈ tS J φ a b c) :
    (fun x : ∀ i, G i => t (x a) (x b) (x c)) ∈ idl p (gens J φ) {a, b, c} := by
  obtain ⟨l, rfl⟩ := ht
  have e : (fun x : ∀ i, G i => evT J φ a b c l (x a) (x b) (x c)) =
      ∑ j, (if J j = {a, b, c} then l j • φ j else 0) := by
    funext x
    rw [evT_eval hP hab hac hbc l x, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    have := gen_mem (p := p) (S := gens J φ) (g := (J j, φ j)) ⟨j, rfl⟩
    rwa [h] at this
  · exact Submodule.zero_mem _

/-- The point with the coordinates `u, v` at the slots `a, b`. -/
theorem exists_pt2 {a b : Fin 4} (hab : a ≠ b) (u : G a) (v : G b) :
    ∃ x : ∀ i, G i, x a = u ∧ x b = v :=
  ⟨Function.update (Function.update 0 a u) b v,
    by rw [Function.update_of_ne hab, Function.update_self], by rw [Function.update_self]⟩

theorem exists_pt3 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : G a)
    (v : G b) (w : G c) : ∃ x : ∀ i, G i, x a = u ∧ x b = v ∧ x c = w :=
  ⟨Function.update (Function.update (Function.update 0 a u) b v) c w,
    by rw [Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self],
    by rw [Function.update_of_ne hbc, Function.update_self], by rw [Function.update_self]⟩

/-- The generators of a list of proper factors with support in a pair. -/
theorem gen_pair (hP' : ProperFactors p J' φ') {a b : Fin 4} (hab : a ≠ b) (j : Fin m')
    (hj : J' j ⊆ {a, b}) :
    (J' j = {a, b} ∧ ∃ q ∈ qS J' φ' a b, ∀ x, φ' j x = q (x a) (x b)) ∨
      (∀ x : ∀ i, G i, x a ∈ yBox J' φ' a → x b ∈ yBox J' φ' b → φ' j x = 0) := by
  rcases sub_pair_cases a b (J' j) hj (hP' j).1 with h | h | h
  · exact Or.inl ⟨h, bilOf (φ' j) a b, bilOf_mem_qS hP' h,
      fun x => (bilOf_apply hab (h ▸ (hP' j).2.2) x).symm⟩
  · exact Or.inr fun x ha _ => yBox_spec hP' h ha
  · exact Or.inr fun x _ hb => yBox_spec hP' h hb

/-- **`𝔏 ⪯ 𝔏''` on binary spaces**: `𝒬^{ab}(𝔏) ≤ 𝒬^{ab}(𝔏'') + van K`, `K` the box of
`𝔏''`. -/
theorem qS_le_of_genLE (hP : ProperFactors p J φ) (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens J φ) (gens J' φ')) {a b : Fin 4} (hab : a ≠ b) :
    qS J φ a b ≤ qS J' φ' a b ⊔ van (yBox J' φ' a) (yBox J' φ' b) := by
  intro q hq
  obtain ⟨q', hq', h⟩ := idl_pair (qS J' φ' a b) (yBox J' φ' a) (yBox J' φ' b)
    (by
      rintro g ⟨j, rfl⟩ hj
      exact gen_pair hP' hab j hj)
    (idl_le_of_genLE hG _ (bil_idl hP hab hq))
  have e : q = q' + (q - q') := by abel
  rw [e]
  refine Submodule.add_mem _ (Submodule.mem_sup_left hq') (Submodule.mem_sup_right ?_)
  intro u hu v hv
  obtain ⟨x, rfl, rfl⟩ := exists_pt2 hab u v
  have := h x hu hv
  simp only [LinearMap.sub_apply]
  rw [this, sub_self]

/-- **`𝔏 ⪯ 𝔏''` on ternary spaces**: every form of `𝒯^{abc}(𝔏)` is a form of `𝒯^{abc}(𝔏'')`
plus an element of the lower ideal of `𝔏''` on the box of `𝔏''`. -/
theorem tS_low_of_genLE (hP : ProperFactors p J φ) (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens J φ) (gens J' φ')) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {t : Tri (ZMod p) (G a) (G b) (G c)} (ht : t ∈ tS J φ a b c) :
    ∃ t' ∈ tS J' φ' a b c, Low3 (qS J' φ' a b) (qS J' φ' a c) (qS J' φ' b c) (yBox J' φ' a)
      (yBox J' φ' b) (yBox J' φ' c) (t - t') := by
  obtain ⟨t', ht', c3, c2, c1, h3, h2, h1, h⟩ := idl_triple hab hac hbc (tS J' φ' a b c)
    (qS J' φ' a b) (qS J' φ' a c) (qS J' φ' b c) (yBox J' φ' a) (yBox J' φ' b) (yBox J' φ' c)
    (by
      rintro g ⟨j, rfl⟩ hj
      rcases sub_triple_cases a b c (J' j) hj (hP' j).1 with h | h | h | h | h | h | h
      · exact Or.inl ⟨h, triOf (φ' j) a b c, triOf_mem_tS hP' h,
          fun x => (triOf_apply hab hac hbc (h ▸ (hP' j).2.2) x).symm⟩
      · exact Or.inr (Or.inl ⟨h, bilOf (φ' j) a b, bilOf_mem_qS hP' h,
          fun x => (bilOf_apply hab (h ▸ (hP' j).2.2) x).symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, bilOf (φ' j) a c, bilOf_mem_qS hP' h,
          fun x => (bilOf_apply hac (h ▸ (hP' j).2.2) x).symm⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, bilOf (φ' j) b c, bilOf_mem_qS hP' h,
          fun x => (bilOf_apply hbc (h ▸ (hP' j).2.2) x).symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun x ha _ _ => yBox_spec hP' h ha)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun x _ hb _ => yBox_spec hP' h hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun x _ _ hc => yBox_spec hP' h hc))))
    (idl_le_of_genLE hG _ (tri_idl hP hab hac hbc ht))
  refine ⟨t', ht', c3, c2, c1, h3, h2, h1, fun u hu v hv w hw => ?_⟩
  obtain ⟨x, rfl, rfl, rfl⟩ := exists_pt3 hab hac hbc u v w
  have := h x hu hv hw
  simp only [LinearMap.sub_apply]
  linear_combination this

/-- The span of the binary forms on `{a, b}` of a set `𝒩` of generators. -/
def nS (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p)
    (𝒩 : Finset (Fin m')) (a b : Fin 4) : Submodule (ZMod p) (Bil (ZMod p) (G a) (G b)) :=
  Submodule.span (ZMod p)
    ((fun k => bilOf (φ' k) a b) '' ((𝒩.filter fun k => J' k = {a, b} : Finset (Fin m')) :
      Set (Fin m')))

theorem finrank_nS_le (𝒩 : Finset (Fin m')) (a b : Fin 4) :
    finrank (ZMod p) (nS J' φ' 𝒩 a b) ≤ (𝒩.filter fun k => J' k = {a, b}).card := by
  classical
  unfold nS
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- **`𝔏'' ⪯ 𝔏 ∪ 𝒩` on binary spaces** (Lemma N): `𝒬^{ab}(𝔏'') ≤ 𝒬^{ab}(𝔏) + 𝒩^{ab} + van K`,
`K` the box of `𝔏''`. -/
theorem qS_le_of_new (hP : ProperFactors p J φ) (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens J φ) (gens J' φ')) (𝒩 : Finset (Fin m'))
    (hN : GenLE p (gens J' φ') (gens J φ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m'))))
    {a b : Fin 4} (hab : a ≠ b) :
    qS J' φ' a b ≤ qS J φ a b ⊔ nS J' φ' 𝒩 a b ⊔ van (yBox J' φ' a) (yBox J' φ' b) := by
  intro q hq
  have hY := fun u => Transfer.yBox_le_of_genLE hP hP' hG u
  obtain ⟨q', hq', h⟩ := idl_pair (qS J φ a b ⊔ nS J' φ' 𝒩 a b) (yBox J' φ' a) (yBox J' φ' b)
    (by
      rintro g (⟨j, rfl⟩ | ⟨k, hk, rfl⟩) hj
      · rcases gen_pair hP hab j hj with ⟨h, q, hq, hx⟩ | hv
        · exact Or.inl ⟨h, q, Submodule.mem_sup_left hq, hx⟩
        · exact Or.inr fun x ha hb => hv x (hY a ha) (hY b hb)
      · rcases gen_pair hP' hab k hj with ⟨h, -, -, -⟩ | hv
        · refine Or.inl ⟨h, bilOf (φ' k) a b, Submodule.mem_sup_right (Submodule.subset_span
            ⟨k, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hk, h⟩), rfl⟩),
            fun x => (bilOf_apply hab (h ▸ (hP' k).2.2) x).symm⟩
        · exact Or.inr hv)
    (idl_le_of_genLE hN _ (bil_idl hP' hab hq))
  have e : q = q' + (q - q') := by abel
  rw [e]
  refine Submodule.add_mem _ (Submodule.mem_sup_left hq') (Submodule.mem_sup_right ?_)
  intro u hu v hv
  obtain ⟨x, rfl, rfl⟩ := exists_pt2 hab u v
  have := h x hu hv
  simp only [LinearMap.sub_apply]
  rw [this, sub_self]

end Dict

end RestrictedKAP.PIT.Thm14.UH4
