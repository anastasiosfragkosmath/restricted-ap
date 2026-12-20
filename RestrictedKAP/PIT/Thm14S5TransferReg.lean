module

public import RestrictedKAP.PIT.Thm14S5Transfer

/-!
# (S5) at arity four: extended lists, the new factors, and the regularization between the stages

Second part of item 4 of §8 of `Thm14S5.lean` (see the docstring of `Thm14S5Transfer.lean`).
Everything here is proved (no `sorry`, no hypothesis left).

* `extJ`, `extφ`: the list `(J, φ)` extended by a finite family `(Jn, φn)` of new factors;
  `gens_ext`, `proper_ext`, `genLE_ext`, `wlen_ext`, `wlen_ext_card`.
* `qS_mono`, `tS_mono`: the spaces of a list grow with the set of generators; `bilF`, `triF`,
  `bil_mem_qS_ext`, `tri_mem_tS_ext`: a new binary (ternary) factor lies in the space of the
  extended list.  `coefL_mono`, `ternL_mono`.
* `ternL_ext1`, `shift1_out_ext`: **the new ternary factors `c_k` of a shift of type 1 at the
  slot `1`** (`anchor_row`, `shift1_slot1`): the output of `shift1_slot1` is a row for the list
  extended by the `c_k` (support `{1, 2, 3}` in `Fin 4`); `proper_ext_tri1`, `wlen_ext_tri1`
  (the weighted length grows by `r ω²`).
* `transfer_reg`: **the regularization between the stages** (§4): from `RegOK p 4 L ω`
  (`regOK_four`) a list of proper factors is replaced by a list strong at `L` with `GenLE`, no
  larger weighted length and a smaller box, and every row is transferred, with coefficients in
  the `Fixed4` of the new list (`fixedOf`), on the fixed box `X₀ ⊓ yBox`.
* `shift1_reg`: the composition of `shift1_out_ext` and `transfer_reg`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5.Transfer
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High

section Ext

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {m' : ℕ} {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

/-! ### Extended lists -/

/-- The supports of the list extended by a finite family of new factors. -/
def extJ (J : Fin m → Finset (Fin 4)) {κ : Type} [Fintype κ] (Jn : κ → Finset (Fin 4)) :
    Fin (Fintype.card (Fin m ⊕ κ)) → Finset (Fin 4) :=
  fun j => Sum.elim J Jn ((Fintype.equivFin (Fin m ⊕ κ)).symm j)

/-- The forms of the list extended by a finite family of new factors. -/
def extφ (φ : Fin m → (∀ i, G i) → ZMod p) {κ : Type} [Fintype κ]
    (φn : κ → (∀ i, G i) → ZMod p) : Fin (Fintype.card (Fin m ⊕ κ)) → (∀ i, G i) → ZMod p :=
  fun j => Sum.elim φ φn ((Fintype.equivFin (Fin m ⊕ κ)).symm j)

theorem gens_ext {κ : Type} [Fintype κ] (Jn : κ → Finset (Fin 4))
    (φn : κ → (∀ i, G i) → ZMod p) :
    gens (extJ J Jn) (extφ φ φn) = gens J φ ∪ Set.range (fun k => (Jn k, φn k)) := by
  ext g
  constructor
  · rintro ⟨j, rfl⟩
    rcases h : (Fintype.equivFin (Fin m ⊕ κ)).symm j with i | k
    · exact Or.inl ⟨i, by simp only [extJ, extφ, h, Sum.elim_inl]⟩
    · exact Or.inr ⟨k, by simp only [extJ, extφ, h, Sum.elim_inr]⟩
  · rintro (⟨i, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Fintype.equivFin _ (Sum.inl i), by
        simp only [extJ, extφ, Equiv.symm_apply_apply, Sum.elim_inl]⟩
    · exact ⟨Fintype.equivFin _ (Sum.inr k), by
        simp only [extJ, extφ, Equiv.symm_apply_apply, Sum.elim_inr]⟩

theorem proper_ext (hP : ProperFactors p J φ) {κ : Type} [Fintype κ] {Jn : κ → Finset (Fin 4)}
    {φn : κ → (∀ i, G i) → ZMod p}
    (hn : ∀ k, (Jn k).Nonempty ∧ (Jn k)ᶜ.Nonempty ∧ IsFormOn p (Jn k) (φn k)) :
    ProperFactors p (extJ J Jn) (extφ φ φn) := by
  intro j
  rcases h : (Fintype.equivFin (Fin m ⊕ κ)).symm j with i | k
  · simp only [extJ, extφ, h, Sum.elim_inl]
    exact hP i
  · simp only [extJ, extφ, h, Sum.elim_inr]
    exact hn k

theorem gens_subset_ext {κ : Type} [Fintype κ] (Jn : κ → Finset (Fin 4))
    (φn : κ → (∀ i, G i) → ZMod p) : gens J φ ⊆ gens (extJ J Jn) (extφ φ φn) := by
  rw [gens_ext]
  exact Set.subset_union_left

theorem genLE_ext {κ : Type} [Fintype κ] (Jn : κ → Finset (Fin 4))
    (φn : κ → (∀ i, G i) → ZMod p) : GenLE p (gens J φ) (gens (extJ J Jn) (extφ φ φn)) :=
  fun g hg => gen_mem (gens_subset_ext Jn φn hg)

/-- The weighted length of the extended list. -/
theorem wlen_ext (ω : ℝ) {κ : Type} [Fintype κ] (Jn : κ → Finset (Fin 4)) :
    wlen ω (extJ J Jn) = wlen ω J + ∑ k, ω ^ ((Jn k).card - 1) := by
  unfold wlen extJ
  rw [Equiv.sum_comp (Fintype.equivFin (Fin m ⊕ κ)).symm
    (fun s => ω ^ ((Sum.elim J Jn s).card - 1)), Fintype.sum_sum_type]
  rfl

theorem wlen_ext_card (ω : ℝ) {κ : Type} [Fintype κ] (Jn : κ → Finset (Fin 4)) (q : ℕ)
    (hq : ∀ k, (Jn k).card = q) :
    wlen ω (extJ J Jn) = wlen ω J + Fintype.card κ * ω ^ (q - 1) := by
  rw [wlen_ext, Finset.sum_congr rfl (fun k _ => by rw [hq k]), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-! ### The spaces of a list grow with the generators -/

theorem qS_mono (hP' : ProperFactors p J' φ') (hsub : gens J φ ⊆ gens J' φ') (a b : Fin 4) :
    qS J φ a b ≤ qS J' φ' a b := by
  rintro q ⟨l, rfl⟩
  unfold evB
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  split_ifs with h
  · rw [LinearMap.smulRight_apply]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨j', hj'⟩ := hsub ⟨j, rfl⟩
    have h1 : J' j' = J j := congrArg Prod.fst hj'
    have h2 : φ' j' = φ j := congrArg Prod.snd hj'
    rw [← h2]
    exact bilOf_mem_qS hP' (h1.trans h)
  · rw [LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem tS_mono (hP' : ProperFactors p J' φ') (hsub : gens J φ ⊆ gens J' φ') (a b c : Fin 4) :
    tS J φ a b c ≤ tS J' φ' a b c := by
  rintro q ⟨l, rfl⟩
  unfold evT
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  split_ifs with h
  · rw [LinearMap.smulRight_apply]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨j', hj'⟩ := hsub ⟨j, rfl⟩
    have h1 : J' j' = J j := congrArg Prod.fst hj'
    have h2 : φ' j' = φ j := congrArg Prod.snd hj'
    rw [← h2]
    exact triOf_mem_tS hP' (h1.trans h)
  · rw [LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem coefL_mono (hP' : ProperFactors p J' φ') (hsub : gens J φ ⊆ gens J' φ')
    {c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hc : CoefL J φ c) : CoefL J' φ' c := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  exact ⟨fun a b => qS_mono hP' hsub _ _ (c1 a b), fun a b => qS_mono hP' hsub _ _ (c2 a b),
    fun a b => qS_mono hP' hsub _ _ (c3 a b), fun a b => qS_mono hP' hsub _ _ (c4 a b),
    fun a b => qS_mono hP' hsub _ _ (c5 a b), fun a b => qS_mono hP' hsub _ _ (c6 a b)⟩

theorem ternL_mono (hP' : ProperFactors p J' φ') (hsub : gens J φ ⊆ gens J' φ')
    {θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hθ : TernL J φ θ) : TernL J' φ' θ := by
  obtain ⟨t1, t2, t3, t4⟩ := hθ
  exact ⟨fun x => tS_mono hP' hsub _ _ _ (t1 x), fun x => tS_mono hP' hsub _ _ _ (t2 x),
    fun x => tS_mono hP' hsub _ _ _ (t3 x), fun x => tS_mono hP' hsub _ _ _ (t4 x)⟩

/-! ### New binary and ternary factors -/

/-- A bilinear form on the slots `a, b` as a function of the point. -/
def bilF (a b : Fin 4) (q : Bil (ZMod p) (G a) (G b)) : (∀ i, G i) → ZMod p :=
  fun x => q (x a) (x b)

/-- A trilinear form on the slots `a, b, c` as a function of the point. -/
def triF (a b c : Fin 4) (t : Tri (ZMod p) (G a) (G b) (G c)) : (∀ i, G i) → ZMod p :=
  fun x => t (x a) (x b) (x c)

theorem isFormOn_bilF {a b : Fin 4} (hab : a ≠ b) (q : Bil (ZMod p) (G a) (G b)) :
    IsFormOn p {a, b} (bilF a b q) :=
  isFormOn_bil hab (fun u v => q u v) (fun v u u' => by simp) (fun u v v' => by simp)

theorem isFormOn_triF {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : Tri (ZMod p) (G a) (G b) (G c)) : IsFormOn p {a, b, c} (triF a b c t) :=
  isFormOn_tri hab hac hbc (fun u v w => t u v w) (fun v w u u' => by simp)
    (fun u w v v' => by simp) (fun u v w w' => by simp)

theorem bilOf_bilF {a b : Fin 4} (hab : a ≠ b) (q : Bil (ZMod p) (G a) (G b)) :
    bilOf (bilF a b q) a b = q := by
  ext u v
  set x : ∀ i, G i := Function.update (Function.update 0 a u) b v with hx
  have ha : x a = u := by
    rw [hx, Function.update_of_ne hab, Function.update_self]
  have hb : x b = v := by rw [hx, Function.update_self]
  have h := bilOf_apply hab (isFormOn_bilF hab q) x
  have e : bilF a b q x = q (x a) (x b) := rfl
  rw [e, ha, hb] at h
  exact h

theorem triOf_triF {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : Tri (ZMod p) (G a) (G b) (G c)) : triOf (triF a b c t) a b c = t := by
  ext u v w
  set x : ∀ i, G i := Function.update (Function.update (Function.update 0 a u) b v) c w with hx
  have ha : x a = u := by
    rw [hx, Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
  have hb : x b = v := by
    rw [hx, Function.update_of_ne hbc, Function.update_self]
  have hc : x c = w := by rw [hx, Function.update_self]
  have h := triOf_apply hab hac hbc (isFormOn_triF hab hac hbc t) x
  have e : triF a b c t x = t (x a) (x b) (x c) := rfl
  rw [e, ha, hb, hc] at h
  exact h

/-- A binary generator of a list lies in its space `qS`. -/
theorem bil_mem_qS_of_gen (hP' : ProperFactors p J' φ') {a b : Fin 4} (hab : a ≠ b)
    (q : Bil (ZMod p) (G a) (G b))
    (hg : (({a, b} : Finset (Fin 4)), bilF a b q) ∈ gens J' φ') : q ∈ qS J' φ' a b := by
  obtain ⟨j, hj⟩ := hg
  have h1 : J' j = {a, b} := congrArg Prod.fst hj
  have h2 : φ' j = bilF a b q := congrArg Prod.snd hj
  have := bilOf_mem_qS hP' h1
  rwa [h2, bilOf_bilF hab] at this

/-- A ternary generator of a list lies in its space `tS`. -/
theorem tri_mem_tS_of_gen (hP' : ProperFactors p J' φ') {a b c : Fin 4} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (t : Tri (ZMod p) (G a) (G b) (G c))
    (hg : (({a, b, c} : Finset (Fin 4)), triF a b c t) ∈ gens J' φ') : t ∈ tS J' φ' a b c := by
  obtain ⟨j, hj⟩ := hg
  have h1 : J' j = {a, b, c} := congrArg Prod.fst hj
  have h2 : φ' j = triF a b c t := congrArg Prod.snd hj
  have := triOf_mem_tS hP' h1
  rwa [h2, triOf_triF hab hac hbc] at this

/-- A new binary factor lies in the space `qS` of the extended list. -/
theorem bil_mem_qS_ext {κ : Type} [Fintype κ] {Jn : κ → Finset (Fin 4)}
    {φn : κ → (∀ i, G i) → ZMod p} (hPe : ProperFactors p (extJ J Jn) (extφ φ φn))
    {a b : Fin 4} (hab : a ≠ b) (q : Bil (ZMod p) (G a) (G b)) (k : κ) (hJ : Jn k = {a, b})
    (hφ : φn k = bilF a b q) : q ∈ qS (extJ J Jn) (extφ φ φn) a b := by
  refine bil_mem_qS_of_gen hPe hab q ?_
  rw [gens_ext]
  exact Or.inr ⟨k, by show (Jn k, φn k) = _; rw [hJ, hφ]⟩

/-- A new ternary factor lies in the space `tS` of the extended list. -/
theorem tri_mem_tS_ext {κ : Type} [Fintype κ] {Jn : κ → Finset (Fin 4)}
    {φn : κ → (∀ i, G i) → ZMod p} (hPe : ProperFactors p (extJ J Jn) (extφ φ φn))
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : Tri (ZMod p) (G a) (G b) (G c)) (k : κ) (hJ : Jn k = {a, b, c})
    (hφ : φn k = triF a b c t) : t ∈ tS (extJ J Jn) (extφ φ φn) a b c := by
  refine tri_mem_tS_of_gen hPe hab hac hbc t ?_
  rw [gens_ext]
  exact Or.inr ⟨k, by show (Jn k, φn k) = _; rw [hJ, hφ]⟩

/-! ### The new ternary factors of a shift of type 1 at the slot `1` -/

/-- The list extended by the new ternary factors `c_k` of a shift of type 1 at the slot `1`
(forms on the slots `{1, 2, 3}` of `Fin 4`) is a list of proper factors. -/
theorem proper_ext_tri1 (hP : ProperFactors p J φ) {r : ℕ}
    (cc : Fin r → Tri (ZMod p) (G 1) (G 2) (G 3)) :
    ProperFactors p (extJ J (fun _ : Fin r => ({1, 2, 3} : Finset (Fin 4))))
      (extφ φ (fun k => triF 1 2 3 (cc k))) :=
  proper_ext hP (fun k => ⟨by decide, by decide,
    isFormOn_triF (by decide) (by decide) (by decide) (cc k)⟩)

/-- The weighted length grows by `r ω²`. -/
theorem wlen_ext_tri1 (ω : ℝ) (r : ℕ) :
    wlen ω (extJ J (fun _ : Fin r => ({1, 2, 3} : Finset (Fin 4)))) = wlen ω J + r * ω ^ 2 := by
  rw [wlen_ext_card ω _ 3 (fun _ => by decide), Fintype.card_fin]

/-- **The ternary coefficients of a shift of type 1 at the slot `1`** are coefficients for the
list extended by the new ternary factors `c_k`. -/
theorem ternL_ext1 (hP : ProperFactors p J φ) {r : ℕ}
    (cc : Fin r → Tri (ZMod p) (G 1) (G 2) (G 3))
    {θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    (h1 : ∀ x, θ.θ1 x ∈ tS J φ 1 2 3 ⊔ Submodule.span (ZMod p) (Set.range cc))
    (h2 : ∀ x, θ.θ2 x ∈ tS J φ 0 2 3) (h3 : ∀ x, θ.θ3 x ∈ tS J φ 0 1 3)
    (h4 : ∀ x, θ.θ4 x ∈ tS J φ 0 1 2) :
    TernL (extJ J (fun _ : Fin r => ({1, 2, 3} : Finset (Fin 4))))
      (extφ φ (fun k => triF 1 2 3 (cc k))) θ := by
  have hPe := proper_ext_tri1 hP cc
  have hsub := gens_subset_ext (J := J) (φ := φ) (fun _ : Fin r => ({1, 2, 3} : Finset (Fin 4)))
    (fun k => triF 1 2 3 (cc k))
  refine ⟨fun x => ?_, fun x => tS_mono hPe hsub _ _ _ (h2 x),
    fun x => tS_mono hPe hsub _ _ _ (h3 x), fun x => tS_mono hPe hsub _ _ _ (h4 x)⟩
  refine (sup_le (tS_mono hPe hsub 1 2 3) (Submodule.span_le.2 ?_)) (h1 x)
  rintro t ⟨k, rfl⟩
  exact tri_mem_tS_ext hPe (by decide) (by decide) (by decide) (cc k) k rfl rfl

/-- **The output of `shift1_slot1` is a row for the extended list**: binary coefficients in the
old spaces, `θ'.θ1` valued in `𝒯₁ ⊔ span (c_k)`, the other ternary coefficients those of the old
row. -/
theorem shift1_out_ext (hP : ProperFactors p J φ) {r : ℕ}
    (cc : Fin r → Tri (ZMod p) (G 1) (G 2) (G 3))
    {c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    {θ' θh : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)} (hc' : CoefL J φ c')
    (h1 : ∀ x, θ'.θ1 x ∈ tS J φ 1 2 3 ⊔ Submodule.span (ZMod p) (Set.range cc))
    (e2 : θ'.θ2 = θh.θ2) (e3 : θ'.θ3 = θh.θ3) (e4 : θ'.θ4 = θh.θ4) (hθh : TernL J φ θh) :
    CoefL (extJ J (fun _ : Fin r => ({1, 2, 3} : Finset (Fin 4))))
        (extφ φ (fun k => triF 1 2 3 (cc k))) c' ∧
      TernL (extJ J (fun _ : Fin r => ({1, 2, 3} : Finset (Fin 4))))
        (extφ φ (fun k => triF 1 2 3 (cc k))) θ' :=
  ⟨coefL_mono (proper_ext_tri1 hP cc) (gens_subset_ext _ _) hc',
    ternL_ext1 hP cc h1 (fun x => e2 ▸ hθh.2.1 x) (fun x => e3 ▸ hθh.2.2.1 x)
      (fun x => e4 ▸ hθh.2.2.2 x)⟩

/-! ### The regularization between the stages -/

/-- **The regularization between the stages** (§4 of `Thm14S5.lean`).  From the list ledger
`RegOK p 4 L ω` (`regOK_four`): a list `(J, φ)` of proper factors is replaced by a list
`(J', φ')` which is strong at `L`, dominates `(J, φ)`, has no larger weighted length and a
smaller box; and every pair of coefficients `(c, θ)` of `(J, φ)` is replaced by coefficients
`(c', θ')` in the `Fixed4` of `(J', φ')` such that every row `Holds T c θ E N K X₀ 𝒰` gives the row
`Holds T c' θ' E N K (X₀ ⊓ yBox J' φ') 𝒰` (same `T`, `E`, `N`, `K`, `𝒰`). -/
theorem transfer_reg {L ω : ℝ} (hreg : RegOK p 4 L ω) (hL : 0 ≤ L) (hP : ProperFactors p J φ) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p)
      (hs : StrongList p L J' φ'),
      GenLE p (gens J φ) (gens J' φ') ∧ wlen ω J' ≤ wlen ω J ∧
      (∀ u, yBox J' φ' u ≤ yBox J φ u) ∧
      ∀ (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
        (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)), CoefL J φ c → TernL J φ θ →
        ∃ (c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
          (θ' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)),
          CoefIn (fixedOf (slopes4_of_strong hL hs)) c' ∧
          θ'.In (fixedOf (slopes4_of_strong hL hs)).𝒯1 (fixedOf (slopes4_of_strong hL hs)).𝒯2
            (fixedOf (slopes4_of_strong hL hs)).𝒯3 (fixedOf (slopes4_of_strong hL hs)).𝒯4 ∧
          ∀ (T : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)) (E : G 0 → G 1 → G 2 → G 3 → ZMod p)
            (N K X₀ : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (𝒰 : Prop → Prop → Prop → Prop → Prop), Holds T c θ E N K X₀ 𝒰 →
              Holds T c' θ' E N K (binf X₀ (toBox4 (yBox J' φ'))) 𝒰 := by
  obtain ⟨m', J', φ', hs, hG, hw⟩ := hreg G m J φ hP
  refine ⟨m', J', φ', hs, hG, hw, yBox_le_of_genLE hP hs.1 hG, fun c θ hc hθ => ?_⟩
  obtain ⟨c', θ', hc', hθ', he⟩ := transfer_coef hP hs.1 hG hc hθ
  exact ⟨c', θ', hc', hθ', fun T E N K X₀ 𝒰 h =>
    holds_transfer (Y' := toBox4 (yBox J' φ')) h he⟩

/-- **A shift of type 1 at the slot `1`, followed by the regularization.**  The list is extended
by the `r` new ternary factors `c_k` of the anchor (`anchor_row`) and regularized: the new list
is strong at `L`, dominates the extended list, its weighted length is at most
`wlen ω J + r ω²`, and every output row of `shift1_slot1` (coefficients `c'`, `θ'`) is
transferred to the new list. -/
theorem shift1_reg {L ω : ℝ} (hreg : RegOK p 4 L ω) (hL : 0 ≤ L) (hP : ProperFactors p J φ)
    {r : ℕ} (cc : Fin r → Tri (ZMod p) (G 1) (G 2) (G 3)) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p)
      (hs : StrongList p L J' φ'),
      GenLE p (gens (extJ J (fun _ : Fin r => ({1, 2, 3} : Finset (Fin 4))))
        (extφ φ (fun k => triF 1 2 3 (cc k)))) (gens J' φ') ∧
      GenLE p (gens J φ) (gens J' φ') ∧
      wlen ω J' ≤ wlen ω J + r * ω ^ 2 ∧
      (∀ u, yBox J' φ' u ≤ yBox J φ u) ∧
      ∀ (c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
        (θ' θh : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)), CoefL J φ c' →
        (∀ x, θ'.θ1 x ∈ tS J φ 1 2 3 ⊔ Submodule.span (ZMod p) (Set.range cc)) →
        θ'.θ2 = θh.θ2 → θ'.θ3 = θh.θ3 → θ'.θ4 = θh.θ4 → TernL J φ θh →
        ∃ (c'' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
          (θ'' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)),
          CoefIn (fixedOf (slopes4_of_strong hL hs)) c'' ∧
          θ''.In (fixedOf (slopes4_of_strong hL hs)).𝒯1 (fixedOf (slopes4_of_strong hL hs)).𝒯2
            (fixedOf (slopes4_of_strong hL hs)).𝒯3 (fixedOf (slopes4_of_strong hL hs)).𝒯4 ∧
          ∀ (T : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)) (E : G 0 → G 1 → G 2 → G 3 → ZMod p)
            (N K X₀ : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
            (𝒰 : Prop → Prop → Prop → Prop → Prop), Holds T c' θ' E N K X₀ 𝒰 →
              Holds T c'' θ'' E N K (binf X₀ (toBox4 (yBox J' φ'))) 𝒰 := by
  have hPe := proper_ext_tri1 hP cc
  obtain ⟨m', J', φ', hs, hG, hw, hY, H⟩ := transfer_reg hreg hL hPe
  have hG0 : GenLE p (gens J φ) (gens J' φ') := genLE_trans (genLE_ext _ _) hG
  refine ⟨m', J', φ', hs, hG, hG0, ?_, yBox_le_of_genLE hP hs.1 hG0,
    fun c' θ' θh hc' h1 e2 e3 e4 hθh => ?_⟩
  · rw [wlen_ext_tri1] at hw
    exact hw
  · obtain ⟨a, b⟩ := shift1_out_ext hP cc hc' h1 e2 e3 e4 hθh
    exact H c' θ' a b

end Ext

end RestrictedKAP.PIT.Thm14.S5.Transfer
