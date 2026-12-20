module

public import RestrictedKAP.PIT.UH4Clean
public import RestrictedKAP.PIT.Thm14S5Out

/-!
# The cleaning (I5) of [U, Proposition 5.1] at `d = 4`, part 2: the cleaned list

[U] = `halving_UH.tex`, [G] = `thm14_general.tex`, [H] = `halving_general.tex`.  No `sorry`.

`clean_list`: let `𝔏 = (J, φ)` be strong at `L ≥ 12 ω²` and let `(Jn, φn)` be a finite family
of proper factors (in [U, Proposition 5.1]: the moving supports of the three rows of a triangle,
binary forms, and the unary forms cutting out the box `B = B_h ∩ B_a ∩ B_b`).  If the list
ledger `RegOK p 4 L_* ω` holds ([H, Proposition 4.3]; `regOK_four`: for all `L_* ≥ L_s`,
`ω ≥ A_s L_* + 1`), there is a list `𝔏'' = (J', φ')` strong at `L_*` with `𝔏 ∪ 𝔫 ⪯ 𝔏''` and
subspaces `𝒩^{ab}` of binary forms such that, with `K = yBox 𝔏''`, `Y = yBox 𝔏` and
`W = ∑_k ω^{|Jn_k| - 1}`:

* `codim(K ≤ Y) + ∑_{ab} dim 𝒩^{ab} ≤ n ≤ 2 W`   ([U, Proposition 5.1(i)]);
* `𝒬^{ab}(𝔏'') ≤ 𝒬^{ab}(𝔏) + 𝒩^{ab} + van K`.

`clean_fixed`: the same in the language of `Fixed4` (`Φ = fixedOf 𝔏`, `Φ' = fixedOf 𝔏''`),
with the cleaned ternary spaces: for each of the four triples `𝒯_v(𝔏) = 𝒪_v + Z_v` where the
surviving space `𝒪_v` (actual old forms) has slope `⌊L_*⌋` on `K` relative to the binary
spaces of `𝔏''`, the lost space `Z_v` lies in the lower ideal of `𝔏''` on `K`, and
`⌊L⌋ ∑_v dim Z_v ≤ 3 n` ([G, (7)]: the loss is `O(R / L)`).

## Comparison with [G, Definition 7.2, Proposition 7.3] and [U, Proposition 5.1]

* The cleaned list is produced by the list ledger (which is proved from the ledger-form
  captures `LCap_2`, `LCap_3`) and Lemma N, not by the algorithm of [G, Proposition 7.3]; the
  constants are `2 W` in place of `a_* (N + z)`.
* The label spaces are not split as `𝒪 ⊕ 𝒩` for the binary supports.  Instead the marking is
  `𝒬''^{ab} = s ⊕ q` with `q = 𝒬''^{ab} ∩ (𝒬^{ab} + van K)` (`exists_mark`), `dim s ≤ dim 𝒩^{ab}`:
  every old binary form is in `q + van K`, so *no binary label is lost*.
* For the ternary supports the surviving labels are actual old forms, as in [G]; the lost
  ternary labels `Z_v` are removed by restricting the slot `v` to a subspace of codimension
  `≤ dim Z_v` (`rewrite_tern`): a product of a ternary form and a linear form vanishes on the
  kernel of its linear factor.  So the loss enters the codimension `c` of `syz_four_two`, not
  the number `w` of the error products.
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
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S5 RestrictedKAP.PIT.Thm14.S5.Transfer

section List

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {m' : ℕ} {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

theorem sum_filter_le (𝒩 : Finset (Fin m')) (T : Finset (Finset (Fin 4))) :
    ∑ A ∈ T, (𝒩.filter fun k => J' k = A).card ≤ 𝒩.card := by
  classical
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun A _ => Finset.filter_subset _ _)
  · intro A _ B _ hAB
    exact Finset.disjoint_filter.2 fun k _ h1 h2 => hAB (h1.symm.trans h2)

theorem ten_filter_le (𝒩 : Finset (Fin m')) :
    (𝒩.filter fun k => J' k = {0}).card + (𝒩.filter fun k => J' k = {1}).card +
      (𝒩.filter fun k => J' k = {2}).card + (𝒩.filter fun k => J' k = {3}).card +
      ((𝒩.filter fun k => J' k = {0, 1}).card + (𝒩.filter fun k => J' k = {0, 2}).card +
        (𝒩.filter fun k => J' k = {0, 3}).card + (𝒩.filter fun k => J' k = {1, 2}).card +
        (𝒩.filter fun k => J' k = {1, 3}).card + (𝒩.filter fun k => J' k = {2, 3}).card) ≤
      𝒩.card := by
  have h := sum_filter_le (J' := J') 𝒩
    ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} :
      Finset (Finset (Fin 4)))
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  omega

/-- **The cleaned list of a triangle** (see the file docstring). -/
theorem clean_list {Ls ω L : ℝ} (hreg : RegOK p 4 Ls ω) (hω : 1 ≤ ω) (hL : 12 * ω ^ 2 ≤ L)
    (hs : StrongList p L J φ) {κ : Type} [Fintype κ] {Jn : κ → Finset (Fin 4)}
    {φn : κ → (∀ i, G i) → ZMod p}
    (hn : ∀ k, (Jn k).Nonempty ∧ (Jn k)ᶜ.Nonempty ∧ IsFormOn p (Jn k) (φn k)) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p)
      (hs' : StrongList p Ls J' φ'),
      GenLE p (gens (extJ J Jn) (extφ φ φn)) (gens J' φ') ∧ GenLE p (gens J φ) (gens J' φ') ∧
      ∃ (n : ℕ) (𝒩 : ∀ a b : Fin 4, Submodule (ZMod p) (Bil (ZMod p) (G a) (G b))),
        (n : ℝ) ≤ 2 * ∑ k, ω ^ ((Jn k).card - 1) ∧
        cd4 (toBox4 (yBox J φ)) (toBox4 (yBox J' φ')) +
          (finrank (ZMod p) (𝒩 0 1) + finrank (ZMod p) (𝒩 0 2) + finrank (ZMod p) (𝒩 0 3) +
            finrank (ZMod p) (𝒩 1 2) + finrank (ZMod p) (𝒩 1 3) + finrank (ZMod p) (𝒩 2 3)) ≤
          n ∧
        ∀ a b : Fin 4, a ≠ b →
          qS J' φ' a b ≤ qS J φ a b ⊔ 𝒩 a b ⊔ van (yBox J' φ' a) (yBox J' φ' b) := by
  obtain ⟨m', J', φ', hs', hG, hw⟩ := hreg G _ (extJ J Jn) (extφ φ φn) (proper_ext hs.1 hn)
  have hG0 : GenLE p (gens J φ) (gens J' φ') := genLE_trans (genLE_ext Jn φn) hG
  rw [wlen_ext] at hw
  obtain ⟨𝒩, hcard, hN⟩ := lemmaN hω hL hs hs'.1 hG0 hw
  refine ⟨m', J', φ', hs', hG, hG0, 𝒩.card, nS J' φ' 𝒩, hcard, ?_,
    fun a b hab => qS_le_of_new hs.1 hs'.1 hG0 𝒩 hN hab⟩
  have u0 := cdim_yBox_le hs.1 hs'.1 𝒩 hN 0
  have u1 := cdim_yBox_le hs.1 hs'.1 𝒩 hN 1
  have u2 := cdim_yBox_le hs.1 hs'.1 𝒩 hN 2
  have u3 := cdim_yBox_le hs.1 hs'.1 𝒩 hN 3
  have b01 := finrank_nS_le (J' := J') (φ' := φ') 𝒩 0 1
  have b02 := finrank_nS_le (J' := J') (φ' := φ') 𝒩 0 2
  have b03 := finrank_nS_le (J' := J') (φ' := φ') 𝒩 0 3
  have b12 := finrank_nS_le (J' := J') (φ' := φ') 𝒩 1 2
  have b13 := finrank_nS_le (J' := J') (φ' := φ') 𝒩 1 3
  have b23 := finrank_nS_le (J' := J') (φ' := φ') 𝒩 2 3
  have ht := ten_filter_le (J' := J') 𝒩
  show cdim (yBox J φ 0) (yBox J' φ' 0) + cdim (yBox J φ 1) (yBox J' φ' 1) +
    cdim (yBox J φ 2) (yBox J' φ' 2) + cdim (yBox J φ 3) (yBox J' φ' 3) + _ ≤ _
  omega

end List

/-! ### The cleaned system in the language of `Fixed4` -/

section CleanDef

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- **`Φ'` is a cleaning of `Φ` of size `n`** ([G, Definition 7.2] at `d = 4`, in the form
produced by the list ledger): the box `K` of `Φ'` is a sub-box of the box `Y` of `Φ`; the old
binary forms are new binary forms modulo `van K`; the new binary spaces are spanned, modulo
`van K`, by the old ones and by spaces `𝒩^{ab}` with `codim(K ≤ Y) + ∑ dim 𝒩^{ab} ≤ n`; and the
old ternary forms are new ternary forms modulo the lower ideal of `Φ'` on `K`. -/
structure Clean (Φ Φ' : Fixed4 F X1 X2 X3 X4) (n : ℕ) : Prop where
  hY : Φ'.Y.le Φ.Y
  f12 : Φ.𝒬12 ≤ Φ'.𝒬12 ⊔ van Φ'.Y.s1 Φ'.Y.s2
  f13 : Φ.𝒬13 ≤ Φ'.𝒬13 ⊔ van Φ'.Y.s1 Φ'.Y.s3
  f14 : Φ.𝒬14 ≤ Φ'.𝒬14 ⊔ van Φ'.Y.s1 Φ'.Y.s4
  f23 : Φ.𝒬23 ≤ Φ'.𝒬23 ⊔ van Φ'.Y.s2 Φ'.Y.s3
  f24 : Φ.𝒬24 ≤ Φ'.𝒬24 ⊔ van Φ'.Y.s2 Φ'.Y.s4
  f34 : Φ.𝒬34 ≤ Φ'.𝒬34 ⊔ van Φ'.Y.s3 Φ'.Y.s4
  back : ∃ (𝒩12 : Submodule F (Bil F X1 X2)) (𝒩13 : Submodule F (Bil F X1 X3))
    (𝒩14 : Submodule F (Bil F X1 X4)) (𝒩23 : Submodule F (Bil F X2 X3))
    (𝒩24 : Submodule F (Bil F X2 X4)) (𝒩34 : Submodule F (Bil F X3 X4)),
    cd4 Φ.Y Φ'.Y + (finrank F 𝒩12 + finrank F 𝒩13 + finrank F 𝒩14 + finrank F 𝒩23 +
      finrank F 𝒩24 + finrank F 𝒩34) ≤ n ∧
    Φ'.𝒬12 ≤ Φ.𝒬12 ⊔ 𝒩12 ⊔ van Φ'.Y.s1 Φ'.Y.s2 ∧
    Φ'.𝒬13 ≤ Φ.𝒬13 ⊔ 𝒩13 ⊔ van Φ'.Y.s1 Φ'.Y.s3 ∧
    Φ'.𝒬14 ≤ Φ.𝒬14 ⊔ 𝒩14 ⊔ van Φ'.Y.s1 Φ'.Y.s4 ∧
    Φ'.𝒬23 ≤ Φ.𝒬23 ⊔ 𝒩23 ⊔ van Φ'.Y.s2 Φ'.Y.s3 ∧
    Φ'.𝒬24 ≤ Φ.𝒬24 ⊔ 𝒩24 ⊔ van Φ'.Y.s2 Φ'.Y.s4 ∧
    Φ'.𝒬34 ≤ Φ.𝒬34 ⊔ 𝒩34 ⊔ van Φ'.Y.s3 Φ'.Y.s4
  t1 : ∀ t ∈ Φ.𝒯1, ∃ t' ∈ Φ'.𝒯1,
    Low3 Φ'.𝒬23 Φ'.𝒬24 Φ'.𝒬34 Φ'.Y.s2 Φ'.Y.s3 Φ'.Y.s4 (t - t')
  t2 : ∀ t ∈ Φ.𝒯2, ∃ t' ∈ Φ'.𝒯2,
    Low3 Φ'.𝒬13 Φ'.𝒬14 Φ'.𝒬34 Φ'.Y.s1 Φ'.Y.s3 Φ'.Y.s4 (t - t')
  t3 : ∀ t ∈ Φ.𝒯3, ∃ t' ∈ Φ'.𝒯3,
    Low3 Φ'.𝒬12 Φ'.𝒬14 Φ'.𝒬24 Φ'.Y.s1 Φ'.Y.s2 Φ'.Y.s4 (t - t')
  t4 : ∀ t ∈ Φ.𝒯4, ∃ t' ∈ Φ'.𝒯4,
    Low3 Φ'.𝒬12 Φ'.𝒬13 Φ'.𝒬23 Φ'.Y.s1 Φ'.Y.s2 Φ'.Y.s3 (t - t')

end CleanDef

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}

/-- **The cleaning (I5) of [U, Proposition 5.1] at `d = 4`** (see the file docstring): for a list
strong at `L ≥ 12 ω²` and a family of appended proper factors of weighted length `W`, there is a
list strong at `L_*` which dominates the extended list and whose `Fixed4` is a cleaning of size
`n ≤ 2 W` of the `Fixed4` of the given list. -/
theorem clean_fixed {Ls ω L : ℝ} (hreg : RegOK p 4 Ls ω) (hLs : 0 ≤ Ls) (hω : 1 ≤ ω)
    (hL : 12 * ω ^ 2 ≤ L) (hL0 : 0 ≤ L) (hs : StrongList p L J φ) {κ : Type} [Fintype κ]
    {Jn : κ → Finset (Fin 4)} {φn : κ → (∀ i, G i) → ZMod p}
    (hn : ∀ k, (Jn k).Nonempty ∧ (Jn k)ᶜ.Nonempty ∧ IsFormOn p (Jn k) (φn k)) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p)
      (hs' : StrongList p Ls J' φ') (n : ℕ),
      GenLE p (gens (extJ J Jn) (extφ φ φn)) (gens J' φ') ∧
      (n : ℝ) ≤ 2 * ∑ k, ω ^ ((Jn k).card - 1) ∧
      Clean (fixedOf (slopes4_of_strong hL0 hs)) (fixedOf (slopes4_of_strong hLs hs')) n := by
  obtain ⟨m', J', φ', hs', hG, hG0, n, 𝒩, hn2, hcount, hback⟩ :=
    clean_list hreg hω hL hs hn
  have hP := hs.1
  have hP' := hs'.1
  refine ⟨m', J', φ', hs', n, hG, hn2,
    { hY := ⟨Transfer.yBox_le_of_genLE hP hP' hG0 0, Transfer.yBox_le_of_genLE hP hP' hG0 1,
        Transfer.yBox_le_of_genLE hP hP' hG0 2, Transfer.yBox_le_of_genLE hP hP' hG0 3⟩
      f12 := qS_le_of_genLE hP hP' hG0 (by decide)
      f13 := qS_le_of_genLE hP hP' hG0 (by decide)
      f14 := qS_le_of_genLE hP hP' hG0 (by decide)
      f23 := qS_le_of_genLE hP hP' hG0 (by decide)
      f24 := qS_le_of_genLE hP hP' hG0 (by decide)
      f34 := qS_le_of_genLE hP hP' hG0 (by decide)
      back := ⟨𝒩 0 1, 𝒩 0 2, 𝒩 0 3, 𝒩 1 2, 𝒩 1 3, 𝒩 2 3, hcount, hback 0 1 (by decide),
        hback 0 2 (by decide), hback 0 3 (by decide), hback 1 2 (by decide),
        hback 1 3 (by decide), hback 2 3 (by decide)⟩
      t1 := fun t ht => tS_low_of_genLE hP hP' hG0 (by decide) (by decide) (by decide) ht
      t2 := fun t ht => tS_low_of_genLE hP hP' hG0 (by decide) (by decide) (by decide) ht
      t3 := fun t ht => tS_low_of_genLE hP hP' hG0 (by decide) (by decide) (by decide) ht
      t4 := fun t ht => tS_low_of_genLE hP hP' hG0 (by decide) (by decide) (by decide) ht }⟩

end Fixed

section Appended

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {m' : ℕ} {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}
  {κ : Type} [Fintype κ] {Jn : κ → Finset (Fin 4)} {φn : κ → (∀ i, G i) → ZMod p}

/-- **[U, Proposition 5.1(ii)] at `d = 4`**: an appended binary form lies in the binary space of
the cleaned list modulo the forms vanishing on its box. -/
theorem appended_bil_mem (hPe : ProperFactors p (extJ J Jn) (extφ φ φn))
    (hP' : ProperFactors p J' φ') (hG : GenLE p (gens (extJ J Jn) (extφ φ φn)) (gens J' φ'))
    {a b : Fin 4} (hab : a ≠ b) (q : Bil (ZMod p) (G a) (G b)) (k : κ) (hJ : Jn k = {a, b})
    (hφ : φn k = bilF a b q) :
    q ∈ qS J' φ' a b ⊔ van (yBox J' φ' a) (yBox J' φ' b) :=
  qS_le_of_genLE hPe hP' hG hab (bil_mem_qS_ext hPe hab q k hJ hφ)

/-- An appended unary form vanishes on the box of the cleaned list: the box of the cleaned list
lies in the box cut out by the appended unary forms. -/
theorem appended_un_van (hPe : ProperFactors p (extJ J Jn) (extφ φ φn))
    (hP' : ProperFactors p J' φ') (hG : GenLE p (gens (extJ J Jn) (extφ φ φn)) (gens J' φ'))
    {u : Fin 4} (k : κ) (hJ : Jn k = {u}) (x : ∀ i, G i) (hx : x u ∈ yBox J' φ' u) :
    φn k x = 0 := by
  have hx' := Transfer.yBox_le_of_genLE hPe hP' hG u hx
  have h := yBox_spec hPe (j := Fintype.equivFin (Fin m ⊕ κ) (Sum.inr k)) (u := u)
    (by simp only [extJ, Equiv.symm_apply_apply, Sum.elim_inr]; exact hJ) hx'
  simpa only [extφ, Equiv.symm_apply_apply, Sum.elim_inr] using h

end Appended

end RestrictedKAP.PIT.Thm14.UH4
