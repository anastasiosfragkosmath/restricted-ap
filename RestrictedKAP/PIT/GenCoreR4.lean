module

public import RestrictedKAP.PIT.GenCoreR3

/-!
# `CoreStmt`: [G, Theorem 8.2], Steps 1–5 for normalized data

Reference: [G] = `thm14_general.tex`, Theorem 8.2 (with `R'`, [R, Theorem 7.1]).

* `exists_unary_cut` : the sub-box `Y¹` cut by the unary members of a family of forms
  (Step 1, "appending").
* `core_step` : Steps 1–5 of [G, Theorem 8.2] for a relation `∑_{k ∈ S} g_k a'_k = ∑_e α_e α'_e`
  on `Y` whose top marked coefficients are *globally* sums `∑_θ b_{θ,k} γ_θ` of tuple products
  (`κ_I = 0`): cleaning of `(𝒢, Y¹, n)` (`cleaning`), the working list (`GenCoreR2.lean`), the
  identity [G, (9)] with factors in `(𝔅 ∖ H)`, the reinsertion bound `RPrime`, and
  `trk ≤ r_I + dim 𝓛_I`.  The conclusion keeps the loss `z` explicit, with the bound [G, (10)].

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le cdim_inf_ker)

section Core

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The sub-box cut by the unary members of a family of forms. -/
theorem exists_unary_cut {Φ : Type} [Fintype Φ] (D : Φ → Finset ι)
    (f : Φ → (∀ i, G i) → ZMod p) (hf : ∀ φ, IsFormOn p (D φ) (f φ)) (Y : Bx p G) :
    ∃ Y1 : Bx p G, (∀ i, Y1 i ≤ Y i) ∧
      (∀ φ i, D φ = {i} → ∀ x : ∀ i, G i, x i ∈ Y1 i → f φ x = 0) ∧
      ∑ i, cdim (Y i) (Y1 i) ≤ Fintype.card Φ := by
  classical
  have hf' : ∀ i (φ : {φ : Φ // D φ = {i}}), IsFormOn p {i} (f φ.1) := fun i φ => fo_congr φ.2 (hf φ.1)
  set ℓ : ∀ i, G i →ₗ[ZMod p] ({φ : Φ // D φ = {i}} → ZMod p) := fun i =>
    LinearMap.pi fun φ => slotL (hf' i φ) with hℓ
  refine ⟨fun i => Y i ⊓ LinearMap.ker (ℓ i), fun i => inf_le_left, fun φ i hφ x hx => ?_, ?_⟩
  · have h1 : ℓ i (x i) = 0 := hx.2
    have h2 := congrFun h1 ⟨φ, hφ⟩
    rw [← slotL_eq (hf' i ⟨φ, hφ⟩) x]
    exact h2
  · have h1 : ∀ i, cdim (Y i) (Y i ⊓ LinearMap.ker (ℓ i)) ≤
        (Finset.univ.filter fun φ : Φ => D φ = {i}).card := by
      intro i
      have h2 := cdim_inf_ker (Y i) (Y i) (ℓ i)
      rw [cdim_of_le le_rfl, zero_add] at h2
      refine h2.trans ((Submodule.finrank_le _).trans ?_)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_univ _
    · intro i _ i' _ hne
      refine Finset.disjoint_filter.2 fun φ _ h2 h3 => hne ?_
      exact Finset.singleton_injective (h2.symm.trans h3)

set_option maxHeartbeats 3200000 in
/-- **[G, Theorem 8.2], Steps 1–5**, for normalized data.  See the header. -/
theorem core_step (hd : 2 ≤ Fintype.card ι) {h : ℕ} (h2 : 2 ≤ h) {Lc Cc L b : ℝ}
    (hcap : ∀ q, 2 ≤ q → q ≤ Fintype.card ι - 1 → CapI p ι q Lc Cc) (hLc : Lc ≤ L)
    (hL0 : 0 ≤ L) (hCc : 0 ≤ Cc) (hR : RPrime p ι h L b)
    {κ : Type} [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (U Y : Bx p G) (Lsl : Finset ι → ℝ) (j : ι) (a' : κ → (∀ i, G i) → ZMod p)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (hsz : ∀ k ∈ S, 2 ≤ (J k).card ∧ (J k).card ≤ Fintype.card ι - 1)
    (hLpos : ∀ A, 0 < Lsl A) (hsl : ∀ A, 2 ≤ A.card → Slope J g S A U (Lsl A))
    (hYU : ∀ i, Y i ≤ U i) (hmark : ∀ k ∈ S, j ∈ J k → (J k).card ≤ h)
    (ha : ∀ k ∈ S, IsFormOn p (J k)ᶜ (a' k))
    (hσ : (1 + Cc * L) ^ (Fintype.card ι - 1) * sig J S Lsl ≤ 1 / 2)
    (Θ : Type) [Fintype Θ] (CΘ : Θ → Finset ι) (γΘ : Θ → (∀ i, G i) → ZMod p)
    (bb : Θ → κ → (∀ i, G i) → ZMod p)
    (hΘ : ∀ θ, (CΘ θ).Nonempty ∧ j ∉ CΘ θ ∧ IsFormOn p (CΘ θ) (γΘ θ))
    (hbb : ∀ θ, ∀ k ∈ S, j ∈ J k → (J k).card = h →
      (∀ x, bb θ k x = 0) ∨ (CΘ θ ⊆ (J k)ᶜ ∧ IsFormOn p ((J k)ᶜ \ CΘ θ) (bb θ k)))
    (hH : ∀ k ∈ S, j ∈ J k → (J k).card = h → ∀ x, a' k x = ∑ θ, bb θ k x * γΘ θ x)
    (ε : Type) [Fintype ε] (De : ε → Finset ι) (α α' : ε → (∀ i, G i) → ZMod p)
    (hε : ∀ e, (De e).Nonempty ∧ j ∉ De e ∧ IsFormOn p (De e) (α' e) ∧
      IsFormOn p (De e)ᶜ (α e))
    (hrel : ∀ x, OnS Finset.univ Y x → ∑ k ∈ S, g k x * a' k x = ∑ e, α e x * α' e x) :
    ∃ (z : ℕ) (r : Finset ι → ℕ),
      (∀ I, j ∈ I → I.card = h → TrkLE J g S I Y (S.filter fun k => J k = I) a' (r I)) ∧
      ((∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, r I : ℕ) : ℝ) ≤
        b * (Fintype.card ε + z) + z ∧
      (z : ℝ) ≤ 2 * sig J S Lsl * ((1 + Cc * L) ^ (Fintype.card ι - 1) *
        (Fintype.card Θ + Fintype.card ε) + ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) +
          (Fintype.card Θ + Fintype.card ε)) := by
  classical
  set d := Fintype.card ι with hdd
  set Hp : κ → Prop := fun k => j ∈ J k ∧ (J k).card = h with hHp
  -- the appended family
  set D : Θ ⊕ ε → Finset ι := Sum.elim CΘ De with hD
  set f : Θ ⊕ ε → (∀ i, G i) → ZMod p := Sum.elim γΘ α' with hfdef
  have hDf : ∀ φ, (D φ).Nonempty ∧ j ∉ D φ ∧ IsFormOn p (D φ) (f φ) := by
    rintro (θ | e)
    · exact hΘ θ
    · exact hε e |>.imp_right fun h => ⟨h.1, h.2.1⟩
  have hDcard : ∀ φ, (D φ).card ≤ d - 1 := by
    intro φ
    have h1 : D φ ⊆ Finset.univ.erase j := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => (hDf φ).2.1 (h ▸ hi), Finset.mem_univ _⟩
    have := Finset.card_le_card h1
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
  obtain ⟨Y1, hY1, hY1f, hY1c⟩ := exists_unary_cut D f (fun φ => (hDf φ).2.2) Y
  -- the non-unary appended forms
  set N := Fintype.card {φ : Θ ⊕ ε // 2 ≤ (D φ).card} with hN
  set eN : {φ : Θ ⊕ ε // 2 ≤ (D φ).card} ≃ Fin N := Fintype.equivFin _ with heN
  set Jn0 : Fin N → Finset ι := fun t => D (eN.symm t).1 with hJn0
  set gn0 : Fin N → (∀ i, G i) → ZMod p := fun t => f (eN.symm t).1 with hgn0
  have hNle : (N : ℝ) ≤ Fintype.card Θ + Fintype.card ε := by
    have := Fintype.card_subtype_le (fun φ : Θ ⊕ ε => 2 ≤ (D φ).card)
    rw [Fintype.card_sum] at this
    exact_mod_cast this
  -- the cleaning
  obtain ⟨st, hst, hslst⟩ := cleaning (Y := Y1) (Jn0 := Jn0) (gn0 := gn0) hcap hLc hL0 hCc hg hsz
    (fun t => ⟨(eN.symm t).2, hDcard _, (hDf _).2.2⟩)
  have hb1 : (1 : ℝ) ≤ 1 + Cc * L := by nlinarith [mul_nonneg hCc hL0]
  have hloss := hst.loss hb1 hg (fun k hk => (hsz k hk).1) (U := U) hLpos hsl hσ
  have hKY : ∀ i, st.K i ≤ Y i := fun i => (hst.KY i).trans (hY1 i)
  choose n μ hn hμK hμY hμs using fun i => exists_cut_exact (Y i) (st.K i) (hKY i)
  set Jl : κ ⊕ st.ν → Finset ι := st.J J with hJl
  set gl : κ ⊕ st.ν → (∀ i, G i) → ZMod p := st.g g with hgl'
  have hgl : ∀ k ∈ st.act, IsFormOn p (Jl k) (gl k) := by
    rintro (k | l) hk
    · exact hg k (hst.SoS (Finset.inl_mem_disjSum.1 hk))
    · exact (hst.new l (Finset.inr_mem_disjSum.1 hk)).2.1
  have hszl : ∀ k ∈ st.act, 2 ≤ (Jl k).card := by
    rintro (k | l) hk
    · exact (hsz k (hst.SoS (Finset.inl_mem_disjSum.1 hk))).1
    · exact (hst.new l (Finset.inr_mem_disjSum.1 hk)).1
  have hmarkn : ∀ l ∈ st.Sn, j ∈ st.Jn l → (st.Jn l).card < h := by
    intro l hl hj
    rcases (hst.new l hl).2.2 with ⟨t, ht⟩ | ⟨k, hk, hlt⟩
    · exact absurd (ht hj) (hDf _).2.1
    · have h1 := hmark k hk (hlt.1 hj)
      have h3 := Finset.card_lt_card hlt
      omega
  have hcardl : ∀ k ∈ st.act, (Jl k).card ≤ d - 1 := by
    rintro (k | l) hk
    · exact (hsz k (hst.SoS (Finset.inl_mem_disjSum.1 hk))).2
    · rcases (hst.new l (Finset.inr_mem_disjSum.1 hk)).2.2 with ⟨t, ht⟩ | ⟨k, hk, hlt⟩
      · exact (Finset.card_le_card ht).trans (hDcard _)
      · exact (Finset.card_lt_card hlt).le.trans (hsz k hk).2
  set JB := WJ Jl n with hJB
  set gB := Wg gl μ with hgB
  set SB := WS st.act n with hSB
  -- the appended forms lie in the ideal of the working list
  have hAL : ∀ φ, f φ ∈ Idl JB gB SB (D φ) Y := by
    intro φ
    refine wl_lift hμY hgl (hDf φ).2.2 ?_
    by_cases h2' : 2 ≤ (D φ).card
    · have := hst.c2n (eN ⟨φ, h2'⟩)
      simp only [hgn0, hJn0, Equiv.symm_apply_apply] at this
      exact this
    · obtain ⟨i, hi⟩ : ∃ i, D φ = {i} := by
        have h1 := (hDf φ).1.card_pos
        exact Finset.card_eq_one.1 (by omega)
      refine idl_congr idl_zero fun x hx => ?_
      exact hY1f φ i hi x (hst.KY i (hx i (by rw [hi]; exact Finset.mem_singleton_self i)))
  -- the lost generators
  have hc3 : ∀ k, ∃ c : κ → ZMod p, k ∈ S → k ∉ st.So →
      (fun x => g k x - ∑ l ∈ st.So.filter (fun l => J l = J k), c l * g l x) ∈
        st.Low J g (J k) := by
    intro k
    by_cases hk : k ∈ S ∧ k ∉ st.So
    · obtain ⟨c, hc⟩ := hst.c3 k hk.1 hk.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose cc hcc using hc3
  set lm : κ → (∀ i, G i) → ZMod p := fun k x =>
    g k x - ∑ l ∈ st.So.filter (fun l => J l = J k), cc k l * g l x with hlm
  set PO : κ → (∀ i, G i) → ZMod p := fun k x =>
    a' k x + ∑ k' ∈ (S \ st.So).filter (fun k' => J k' = J k), cc k' k * a' k' x with hPO
  set ii : κ → (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i)) := fun k => Sum.inl (Sum.inl k) with hii
  set PB : (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i)) → (∀ i, G i) → ZMod p :=
    Sum.elim (Sum.elim PO (fun _ _ => 0)) (fun _ _ => 0) with hPB
  set Os : Finset ((κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) :=
    (st.So.filter fun k => j ∉ J k).image ii with hOs
  set Bq : Finset ((κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) :=
    (st.So.filter fun k => ¬ Hp k).image ii with hBq
  set AA : ε ⊕ ↥(S \ st.So) → Finset ι := Sum.elim De (fun k' => J k'.1) with hAA
  set γγ : ε ⊕ ↥(S \ st.So) → (∀ i, G i) → ZMod p := Sum.elim α' (fun k' => lm k'.1) with hγγ
  set ΓΓ : ε ⊕ ↥(S \ st.So) → (∀ i, G i) → ZMod p :=
    Sum.elim α (fun k' x => - a' k'.1 x) with hΓΓ
  have hPOf : ∀ k ∈ S, IsFormOn p (J k)ᶜ (PO k) := by
    intro k hk
    refine fo_add (ha k hk) (fo_sum _ _ fun k' hk' => ?_)
    obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hk'
    rw [← h2']
    exact fo_smul _ (ha k' (Finset.mem_sdiff.1 h1).1)
  have hlmf : ∀ k ∈ S, IsFormOn p (J k) (lm k) := by
    intro k hk
    refine fo_sub (hg k hk) (fo_sum _ _ fun l hl => ?_)
    obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hl
    rw [← h2']
    exact fo_smul _ (hg l (hst.SoS h1))
  have ha'I : ∀ k ∈ S, Hp k → a' k ∈ Idl JB gB SB (J k)ᶜ Y := by
    intro k hk hHk
    refine idl_congr (idl_sum Finset.univ (fun θ x => bb θ k x * γΘ θ x) fun θ _ => ?_)
      (fun x _ => hH k hk hHk.1 hHk.2 x)
    rcases hbb θ k hk hHk.1 hHk.2 with h0 | ⟨h1, h2'⟩
    · exact idl_congr idl_zero fun x _ => by rw [h0 x, zero_mul]
    · exact idl_congr (idl_mul (hAL (Sum.inl θ)) h2' Finset.disjoint_sdiff
        (Finset.union_sdiff_of_subset h1) (fun _ hk' _ => hk') (fun _ => le_rfl))
        fun x _ => mul_comm _ _
  have hprop : ∀ kB ∈ SB, (JB kB).Nonempty ∧ JB kB ≠ Finset.univ := by
    rintro (k | q) hkB
    · have hk := Finset.inl_mem_disjSum.1 hkB
      have h1 := hszl k hk
      have h3 := hcardl k hk
      refine ⟨Finset.card_pos.1 (by show 0 < (Jl k).card; omega), fun hu => ?_⟩
      have hu' : Jl k = Finset.univ := hu
      rw [hu', Finset.card_univ] at h3
      omega
    · refine ⟨Finset.singleton_nonempty _, fun hu => ?_⟩
      have hu' : ({q.1} : Finset ι) = Finset.univ := hu
      have := congrArg Finset.card hu'
      rw [Finset.card_singleton, Finset.card_univ] at this
      omega
  have hmarkB : ∀ kB ∈ SB, j ∈ JB kB → (JB kB).card ≤ h := by
    rintro ((k | l) | q) hkB hj
    · exact hmark k (hst.SoS (Finset.inl_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hkB))) hj
    · exact (hmarkn l (Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hkB)) hj).le
    · show ({q.1} : Finset ι).card ≤ h
      rw [Finset.card_singleton]
      omega
  have hOsm : ∀ kB ∈ Os, kB ∈ SB ∧ j ∉ JB kB := by
    intro kB hkB
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hkB
    obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hk
    exact ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2 h1), h2'⟩
  have hBqm : ∀ kB ∈ Bq, kB ∈ SB ∧ (kB ∈ Os ∨ (j ∈ JB kB ∧ (JB kB).card < h)) := by
    intro kB hkB
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hkB
    obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hk
    refine ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2 h1), ?_⟩
    by_cases hj : j ∈ J k
    · right
      refine ⟨hj, ?_⟩
      have h3 := hmark k (hst.SoS h1) hj
      have h4 : (J k).card ≠ h := fun h4 => h2' ⟨hj, h4⟩
      show (J k).card < h
      omega
    · left
      exact Finset.mem_image_of_mem ii (Finset.mem_filter.2 ⟨h1, hj⟩)
  have h8 : ∀ kB ∈ SB, j ∈ JB kB → (JB kB).card = h →
      IsFormOn p (JB kB)ᶜ (PB kB) ∧ PB kB ∈ Idl JB gB SB (JB kB)ᶜ Y := by
    rintro ((k | l) | q) hkB hj hc
    · have hk : k ∈ st.So := Finset.inl_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hkB)
      have hkS := hst.SoS hk
      have hj' : j ∈ J k := hj
      have hc' : (J k).card = h := hc
      refine ⟨hPOf k hkS, ?_⟩
      show PO k ∈ Idl JB gB SB (J k)ᶜ Y
      refine idl_add (ha'I k hkS ⟨hj', hc'⟩) (idl_sum _ _ fun k' hk' => ?_)
      obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hk'
      have hk'S := (Finset.mem_sdiff.1 h1).1
      have := idl_smul (cc k' k) (ha'I k' hk'S ⟨by rw [h2']; exact hj', by rw [h2']; exact hc'⟩)
      rw [h2'] at this
      exact this
    · exfalso
      have hl : l ∈ st.Sn := Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hkB)
      have h1 := hmarkn l hl hj
      have hc' : (st.Jn l).card = h := hc
      omega
    · exfalso
      have hc' : ({q.1} : Finset ι).card = h := hc
      rw [Finset.card_singleton] at hc'
      omega
  have h9 : ∀ a : ε ⊕ ↥(S \ st.So), (AA a).Nonempty ∧ AA a ≠ Finset.univ ∧
      IsFormOn p (AA a) (γγ a) ∧
      γγ a ∈ Idl JB gB (SB.filter fun k => ¬ (j ∈ JB k ∧ (JB k).card = h)) (AA a) Y ∧
      IsFormOn p (AA a)ᶜ (ΓΓ a) := by
    rintro (e | ⟨k', hk'⟩)
    · obtain ⟨h1, h3, h4, h5⟩ := hε e
      refine ⟨h1, fun hu => ?_, h4, idl_mono (fun kB hkB hsub => ?_) (fun _ => le_rfl)
        (hAL (Sum.inr e)), h5⟩
      · have hu' : De e = Finset.univ := hu
        rw [hu'] at h3
        exact h3 (Finset.mem_univ _)
      · exact Finset.mem_filter.2 ⟨hkB, fun hh => h3 (hsub hh.1)⟩
    · obtain ⟨hkS, hkSo⟩ := Finset.mem_sdiff.1 hk'
      have hlow := hcc k' hkS hkSo
      have hs1 := (hsz k' hkS).1
      have hs2 := (hsz k' hkS).2
      refine ⟨Finset.card_pos.1 (by show 0 < (J k').card; omega), fun hu => ?_, hlmf k' hkS, ?_,
        fo_neg (ha k' hkS)⟩
      · have hu' : J k' = Finset.univ := hu
        rw [hu', Finset.card_univ] at hs2
        omega
      refine idl_mono (fun kB hkB hsub => ?_) (fun _ => le_rfl)
        (wl_lift hμY (T := st.act.filter fun l => st.J J l ⊂ J k')
          (fun l hl => hgl l (Finset.mem_filter.1 hl).1) (hlmf k' hkS) hlow)
      rcases kB with l | q
      · obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hkB)
        refine Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2 hl1, fun hh => ?_⟩
        have hj' : j ∈ J k' := hl2.1 hh.1
        have h3 := hmark k' hkS hj'
        have h4 := Finset.card_lt_card hl2
        have hh2 : (Jl l).card = h := hh.2
        have h5 : (st.J J l).card = (Jl l).card := rfl
        omega
      · refine Finset.mem_filter.2 ⟨Finset.inr_mem_disjSum.2 (Finset.mem_univ _), fun hh => ?_⟩
        have hh2 : ({q.1} : Finset ι).card = h := hh.2
        rw [Finset.card_singleton] at hh2
        omega
  have h10 : (fun x => ∑ kB ∈ SB.filter (fun kB => j ∈ JB kB ∧ (JB kB).card = h),
        gB kB x * PB kB x - ∑ a, γγ a x * ΓΓ a x) ∈ Idl JB gB Bq Finset.univ Y := by
    refine idl_of_finset (st.So.filter fun k => ¬ Hp k) ii (fun k x => - PO k x)
      (fun k hk => ?_) (fun x hx => ?_)
    · obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hk
      exact ⟨Finset.mem_image_of_mem ii hk, Finset.subset_univ _,
        fo_congr (Finset.compl_eq_univ_sdiff _) (fo_neg (hPOf k (hst.SoS h1)))⟩
    · have e1 : ∑ kB ∈ SB.filter (fun kB => j ∈ JB kB ∧ (JB kB).card = h),
          gB kB x * PB kB x = ∑ k ∈ st.So.filter Hp, g k x * PO k x := by
        symm
        refine Finset.sum_bij_ne_zero (fun k _ _ => ii k) (fun k hk _ => ?_)
          (fun _ _ _ _ _ _ hh => Sum.inl_injective (Sum.inl_injective hh))
          (fun b hb hb0 => ?_) (fun _ _ _ => rfl)
        · obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hk
          exact Finset.mem_filter.2
            ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2 h1), h2'⟩
        · obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hb
          rcases b with (k | l) | q
          · exact ⟨k, Finset.mem_filter.2
              ⟨Finset.inl_mem_disjSum.1 (Finset.inl_mem_disjSum.1 h1), h2'⟩, hb0, rfl⟩
          · exact absurd (mul_zero _) hb0
          · exact absurd (mul_zero _) hb0
      have e2 : ∑ a, γγ a x * ΓΓ a x =
          ∑ e, α' e x * α e x - ∑ k' ∈ S \ st.So, lm k' x * a' k' x := by
        rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        rw [← Finset.sum_coe_sort (S \ st.So)]
        exact Finset.sum_congr rfl fun k' _ => by
          show lm k'.1 x * (- a' k'.1 x) = _
          ring
      have e3 : ∑ k ∈ st.So, g k x * PO k x + ∑ k' ∈ S \ st.So, lm k' x * a' k' x =
          ∑ k ∈ S, g k x * a' k x :=
        ki_identity S st.So hst.SoS J (fun k => g k x) (fun k => a' k x) (fun k' k => cc k' k)
      have e4 := hrel x hx
      have e5 : ∑ k ∈ st.So, g k x * PO k x = ∑ k ∈ st.So.filter Hp, g k x * PO k x +
          ∑ k ∈ st.So.filter (fun k => ¬ Hp k), g k x * PO k x :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have e6 : ∑ e, α e x * α' e x = ∑ e, α' e x * α e x :=
        Finset.sum_congr rfl fun e _ => mul_comm _ _
      have e7 : ∑ k ∈ st.So.filter (fun k => ¬ Hp k), gB (ii k) x * (fun k x => - PO k x) k x =
          - ∑ k ∈ st.So.filter (fun k => ¬ Hp k), g k x * PO k x := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          show g k x * (- PO k x) = _
          ring
      rw [e7, e1, e2]
      linear_combination (-1 : ZMod p) * e5 + e3 + e4 + e6
  obtain ⟨rB, hrB1, hrB2⟩ := hR G ((κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) JB gB SB Y j Os Bq PB
    (ε ⊕ ↥(S \ st.So)) AA γγ ΓΓ (wg_form hgl) hprop (wl_unInd hszl hμs)
    (fun A hA => wl_slope hKY hμK hA (hslst A hA)) hmarkB hOsm hBqm h8 h9 h10
  set HBimg : Finset (Finset ι) :=
    (SB.filter fun kB => j ∈ JB kB ∧ (JB kB).card = h).image JB with hHBimg
  set zI : Finset ι → ℕ := fun I => ((S \ st.So).filter fun k => J k = I).card with hzI
  refine ⟨(S \ st.So).card, fun I => (if I ∈ HBimg then rB I else 0) + zI I,
    fun I hjI hcI => ?_, ?_, ?_⟩
  · have hB : TrkLE JB gB Os I Y (SB.filter fun kB => JB kB = I) PB
        (if I ∈ HBimg then rB I else 0) := by
      by_cases hI : I ∈ HBimg
      · rw [if_pos hI]
        exact hrB1 I hjI hcI
      · rw [if_neg hI]
        refine trk_zero fun kB hkB => ?_
        exfalso
        apply hI
        obtain ⟨h1, h2'⟩ := Finset.mem_filter.1 hkB
        exact Finset.mem_image.2 ⟨kB, Finset.mem_filter.2 ⟨h1, by rw [h2']; exact ⟨hjI, hcI⟩⟩, h2'⟩
    obtain ⟨r0, h0, C, b0, γ0, Q0, hC, hQ, hP⟩ := hB
    set lostI : Finset κ := (S \ st.So).filter fun k => J k = I with hlostI
    refine trk_of_fintype (σ := Fin r0 ⊕ ↥lostI) (Sum.elim C fun _ => Iᶜ)
      (Sum.elim (fun s k => if k ∈ st.So then b0 s (ii k) else fun _ => 0)
        (fun k' k _ => if k = k'.1 then 1 else if k ∈ st.So then - cc k'.1 k else 0))
      (Sum.elim γ0 fun k' => a' k'.1)
      (fun k => if k ∈ st.So then Q0 (ii k) else fun _ => 0) ?_ ?_ ?_ ?_
    · rintro (s | k')
      · obtain ⟨h1, h2', h3, h4⟩ := hC s
        refine ⟨h1, h2', fun k => ?_, h4⟩
        show IsFormOn p (Iᶜ \ C s) (if k ∈ st.So then b0 s (ii k) else fun _ => 0)
        split_ifs
        · exact h3 _
        · exact fo_zero _
      · have hk'm := Finset.mem_filter.1 k'.2
        have hk'S := (Finset.mem_sdiff.1 hk'm.1).1
        have hs2 := (hsz _ hk'S).2
        refine ⟨?_, Finset.Subset.refl _,
          fun k => fo_congr (Finset.sdiff_self _).symm (fo_const _), ?_⟩
        · show (Iᶜ : Finset ι).Nonempty
          rw [← hk'm.2]
          refine Finset.card_pos.1 ?_
          rw [Finset.card_compl]
          omega
        · show IsFormOn p Iᶜ (a' k'.1)
          rw [← hk'm.2]
          exact ha _ hk'S
    · intro k hk
      obtain ⟨hkS, hkI⟩ := Finset.mem_filter.1 hk
      show (if k ∈ st.So then Q0 (ii k) else fun _ => 0) ∈ Idl J g S Iᶜ Y
      split_ifs with hkSo
      · have hmem : ii k ∈ SB.filter fun kB => JB kB = I :=
          Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hkSo), hkI⟩
        refine idl_of_gens (fun kB hkB _ => ?_) (fun _ => le_rfl) (hQ _ hmem)
        obtain ⟨k0, hk0, rfl⟩ := Finset.mem_image.1 hkB
        exact idl_gen (hst.SoS (Finset.mem_filter.1 hk0).1)
      · exact idl_zero
    · intro k hk x hx
      obtain ⟨hkS, hkI⟩ := Finset.mem_filter.1 hk
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_coe_sort lostI (fun k' =>
        (if k = k' then (1 : ZMod p) else if k ∈ st.So then - cc k' k else 0) * a' k' x)]
      by_cases hkSo : k ∈ st.So
      · simp only [if_pos hkSo]
        have hmem : ii k ∈ SB.filter fun kB => JB kB = I :=
          Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hkSo), hkI⟩
        have h1 := hP _ hmem x hx
        have h2' : PB (ii k) x = a' k x + ∑ k' ∈ lostI, cc k' k * a' k' x := by
          show a' k x + ∑ k' ∈ (S \ st.So).filter (fun k' => J k' = J k), _ = _
          rw [hkI]
        have h3 : ∑ k' ∈ lostI, (if k = k' then (1 : ZMod p) else - cc k' k) * a' k' x =
            - ∑ k' ∈ lostI, cc k' k * a' k' x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k' hk' => ?_
          have hne : k ≠ k' := fun e =>
            (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk').1).2 (e ▸ hkSo)
          rw [if_neg hne]
          ring
        rw [h3]
        linear_combination h1 - h2'
      · simp only [if_neg hkSo]
        have hkl : k ∈ lostI := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hkS, hkSo⟩, hkI⟩
        rw [Finset.sum_eq_single k (fun k' _ hne => by rw [if_neg (Ne.symm hne), zero_mul])
          (fun hh => absurd hkl hh)]
        simp
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      exact Nat.add_le_add h0 le_rfl
  · set 𝓘 : Finset (Finset ι) := (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J with h𝓘
    have hs1 : ∑ I ∈ 𝓘, (if I ∈ HBimg then rB I else 0) ≤ ∑ I ∈ HBimg, rB I := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset fun I hI => (Finset.mem_filter.1 hI).2
    have hs2 : ∑ I ∈ 𝓘, zI I ≤ (S \ st.So).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := J)
        (s := (S \ st.So).filter fun k => J k ∈ 𝓘) (t := 𝓘)
        (fun k hk => (Finset.mem_filter.1 hk).2)
      have h2' : ∑ I ∈ 𝓘, zI I = ∑ I ∈ 𝓘,
          (((S \ st.So).filter fun k => J k ∈ 𝓘).filter fun k => J k = I).card := by
        refine Finset.sum_congr rfl fun I hI => ?_
        show ((S \ st.So).filter fun k => J k = I).card = _
        congr 1
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h3, h4⟩
          exact ⟨⟨h3, h4 ▸ hI⟩, h4⟩
        · rintro ⟨⟨h3, -⟩, h4⟩
          exact ⟨h3, h4⟩
      rw [h2', ← h1]
      exact Finset.card_filter_le _ _
    have h3 := hrB2
    rw [Fintype.card_sum, Fintype.card_coe] at h3
    have hs1' : ((∑ I ∈ 𝓘, (if I ∈ HBimg then rB I else 0) : ℕ) : ℝ) ≤
        ((∑ I ∈ HBimg, rB I : ℕ) : ℝ) := by exact_mod_cast hs1
    have hs2' : ((∑ I ∈ 𝓘, zI I : ℕ) : ℝ) ≤ ((S \ st.So).card : ℝ) := by exact_mod_cast hs2
    rw [Finset.sum_add_distrib]
    push_cast at h3 hs1' hs2' ⊢
    linarith
  · have hσ0 : 0 ≤ sig J S Lsl := sig_nonneg J S fun A => (hLpos A).le
    have hc1 : ((∑ i, cdim (U i) (Y1 i) : ℕ) : ℝ) ≤ ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) +
        (Fintype.card Θ + Fintype.card ε) := by
      have h1 : ∑ i, cdim (U i) (Y1 i) ≤ ∑ i, cdim (U i) (Y i) + ∑ i, cdim (Y i) (Y1 i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h4 := cdim_chain (U i) (Y i) (Y1 i)
        rwa [inf_eq_left.2 (hY1 i)] at h4
      have h3 := h1.trans (Nat.add_le_add_left hY1c _)
      rw [Fintype.card_sum] at h3
      exact_mod_cast h3
    have ha0 : (0 : ℝ) ≤ (1 + Cc * L) ^ (d - 1) := by positivity
    refine hloss.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := mul_le_mul_of_nonneg_left hNle ha0
    linarith

end Core

end RestrictedKAP.PIT.Gen14
