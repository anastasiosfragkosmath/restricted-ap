module

public import RestrictedKAP.PIT.GenRIn3

/-!
# The reinsertion step: the one-sided presentation ([R, Lemma 3.3])

Reference: [R] = `thm14_reinsertion.tex`, Lemma 3.3 (= [v1, §3.1]); [G] = `thm14_general.tex`,
Proposition 7.3 (cleaning), Lemma 3.1, Lemma 3.2(b).

* `os_core` : **[R, Lemma 3.3]** for lists on the whole spaces, with explicit constants: a list
  `B = (J, g, S)` (proper, independent unaries, slopes `≥ L`) with a slot `j'` lying in no
  support; every `X ∈ (B)_{[m]}` of partition rank `≤ e` is a sum of at most
  `(2 a + 3) e` products `γ_b Γ_b` with `γ_b ∈ (B)_{D_b}`, `Γ_b` a form on `D_b^c`,
  `∅ ≠ D_b ⊊ [m]`; here `a = (1 + C^cap L₁)^{m-1}` and `L ≥ 2^{m+1} (a + 1)`.
  The proof is that of [R]: appending, cleaning (`Gen14.cleaning`), the working list
  `𝔚 = O ⊔ N` (index type `(κ ⊕ ν) ⊕ Σ i, Fin (n i)`: old generators, new forms, cutting
  functionals of the cleaned box in the kernel of the unaries of `B`), its freeness
  (`reg_exists`, hypothesis `hreg`), and `(O) ∩ (N) = ∑ n (O)` (`idl_inter_S`).
* `one_sided` : the same with the constants chosen from `LowM p m` and capture.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenRIn
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le)

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 3200000 in
/-- **[R, Lemma 3.3] (one-sided presentation)**, explicit constants.  See the header. -/
theorem os_core {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    {Lc Cc L1 Lreg L : ℝ} (hm : 2 ≤ Fintype.card ι)
    (hcap : ∀ q, 2 ≤ q → q ≤ Fintype.card ι - 1 → CapI p ι q Lc Cc)
    (hLc : Lc ≤ L1) (hL1 : 1 ≤ L1) (hCc : 0 ≤ Cc) (hLreg : Lreg ≤ L1)
    (hreg : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι)
      (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (j : ι),
      (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
      UnInd J g S (tb p G) → (∀ A, 2 ≤ A.card → Slope J g S A (tb p G) Lreg) →
      (∀ k ∈ S, j ∈ J k → (J k).card < 2) →
      ∀ T, T ⊆ S → T.Nonempty → ∃ k ∈ T, Reg J g T k)
    (hL : (2 : ℝ) ^ (Fintype.card ι + 1) * ((1 + Cc * L1) ^ (Fintype.card ι - 1) + 1) ≤ L)
    {κ : Type} [Fintype κ] [DecidableEq κ] (J : κ → Finset ι)
    (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (j' : ι)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (hprop : ∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ)
    (hU : UnInd J g S (tb p G)) (hsl : ∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L)
    (hj' : ∀ k ∈ S, j' ∉ J k) {X : (∀ i, G i) → ZMod p}
    (hX : X ∈ Idl J g S Finset.univ (tb p G)) {e : ℕ} (hpr : PartitionRankLE p X e) :
    ∃ (β : Type) (_ : Fintype β) (D : β → Finset ι) (γ Γ : β → (∀ i, G i) → ZMod p),
      (Fintype.card β : ℝ) ≤ (2 * (1 + Cc * L1) ^ (Fintype.card ι - 1) + 3) * e ∧
      (∀ b, (D b).Nonempty ∧ D b ≠ Finset.univ ∧ γ b ∈ Idl J g S (D b) (tb p G) ∧
        IsFormOn p (D b)ᶜ (Γ b)) ∧ ∀ x, X x = ∑ b, γ b x * Γ b x := by
  classical
  set m := Fintype.card ι with hmdef
  set a : ℝ := (1 + Cc * L1) ^ (m - 1) with ha
  have hb1 : (1 : ℝ) ≤ 1 + Cc * L1 := by nlinarith [mul_nonneg hCc (le_trans zero_le_one hL1)]
  have ha1 : 1 ≤ a := one_le_pow₀ hb1
  set P : ℝ := (2 : ℝ) ^ m with hP
  have hPpos : 0 < P := by positivity
  have hL' : 2 * P * (a + 1) ≤ L := by
    rw [pow_succ] at hL
    linarith
  have hLpos : 0 < L := by nlinarith
  have hcardS : ∀ k ∈ S, (J k).card ≤ m - 1 := by
    intro k hk
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hprop k hk).2)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨un, hun⟩ := exists_un S hg
  set U : Bx p G := fun i => LinearMap.ker (un i) with hUdef
  set S2 := S.filter (fun k => 2 ≤ (J k).card) with hS2
  set S1 := S.filter (fun k => (J k).card = 1) with hS1
  have hS2S : S2 ⊆ S := Finset.filter_subset _ _
  have hS1S : S1 ⊆ S := Finset.filter_subset _ _
  have hg2 : ∀ k ∈ S2, IsFormOn p (J k) (g k) := fun k hk => hg k (hS2S hk)
  have hsz2 : ∀ k ∈ S2, 2 ≤ (J k).card ∧ (J k).card ≤ m - 1 := fun k hk =>
    ⟨(Finset.mem_filter.1 hk).2, hcardS k (hS2S hk)⟩
  -- the unaries vanish on `U`
  have hgU : ∀ k ∈ S1, ∀ x, OnS (J k) U x → g k x = 0 := by
    intro k hk x hx
    obtain ⟨hkS, h1⟩ := Finset.mem_filter.1 hk
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    have h3 := hun i k x
    rw [if_pos ⟨hkS, hi⟩] at h3
    rw [← h3]
    have : un i (x i) = 0 := hx i (by rw [hi]; exact Finset.mem_singleton_self i)
    rw [this]
    rfl
  have hslU : ∀ A, 2 ≤ A.card → Slope J g S2 A U L := by
    intro A hA W hW hpos
    obtain ⟨c, hc, hr⟩ := hsl A hA W
      (fun c hc k hk => hW c hc k fun hk' => hk ⟨hS2S hk'.1, hk'.2⟩) hpos
    refine ⟨c, hc, fun r hrel => hr r ?_⟩
    have hlab : IsFormOn p A (fun x => ∑ k ∈ S2, c k * g k x) :=
      fo_label (fun k hk => hg k (hS2S hk)) (hW c hc)
    refine (relLE_unary hS2S hg un hun hA hlab hrel).congr fun x _ => ?_
    refine (Finset.sum_subset hS2S fun k _ hk' => ?_).symm
    rw [hW c hc k fun h => hk' h.1, zero_mul]
  -- the partition products, with the side missing `j'`
  obtain ⟨e', he', As, β0, γ0, hAs, hXe⟩ := (partitionRankOnLE_univ_iff X e).2 hpr
  set C : Fin e' → Finset ι := fun s => if j' ∈ As s then Finset.univ \ As s else As s
    with hCdef
  set α' : Fin e' → (∀ i, G i) → ZMod p := fun s => if j' ∈ As s then γ0 s else β0 s
    with hα'
  set αc : Fin e' → (∀ i, G i) → ZMod p := fun s => if j' ∈ As s then β0 s else γ0 s
    with hαc
  have hC : ∀ s, (C s).Nonempty ∧ j' ∉ C s ∧ IsFormOn p (C s) (α' s) ∧
      IsFormOn p (C s)ᶜ (αc s) := by
    intro s
    obtain ⟨h1, h2, h3, h4, h5⟩ := hAs s
    by_cases hj : j' ∈ As s
    · simp only [hCdef, hα', hαc, if_pos hj]
      refine ⟨h3, fun h => (Finset.mem_sdiff.1 h).2 hj, h5, ?_⟩
      rw [← Finset.compl_eq_univ_sdiff, compl_compl]
      exact h4
    · simp only [hCdef, hα', hαc, if_neg hj]
      refine ⟨h2, hj, h4, ?_⟩
      rw [Finset.compl_eq_univ_sdiff]
      exact h5
  have hXs : ∀ x, X x = ∑ s, αc s x * α' s x := by
    intro x
    rw [hXe x]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hj : j' ∈ As s
    · simp only [hα', hαc, if_pos hj]
    · simp only [hα', hαc, if_neg hj]
      ring
  have hCcard : ∀ s, (C s).card ≤ m - 1 := by
    intro s
    have h1 : C s ⊆ Finset.univ.erase j' := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => (hC s).2.1 (h ▸ hi), Finset.mem_univ _⟩
    have := Finset.card_le_card h1
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
  obtain ⟨Y1, hY1, hY1f, hY1c⟩ := exists_unary_cut C α' (fun s => (hC s).2.2.1) U
  set N0 := Fintype.card {s : Fin e' // 2 ≤ (C s).card} with hN0
  set eN : {s : Fin e' // 2 ≤ (C s).card} ≃ Fin N0 := Fintype.equivFin _ with heN
  set Jn0 : Fin N0 → Finset ι := fun t => C (eN.symm t).1 with hJn0
  set gn0 : Fin N0 → (∀ i, G i) → ZMod p := fun t => α' (eN.symm t).1 with hgn0
  have hN0le : N0 ≤ e' := by
    have := Fintype.card_subtype_le (fun s : Fin e' => 2 ≤ (C s).card)
    rwa [Fintype.card_fin] at this
  obtain ⟨st, hst, hslst⟩ := cleaning (Y := Y1) (Jn0 := Jn0) (gn0 := gn0) hcap hLc
    (le_trans zero_le_one hL1) hCc hg2 hsz2
    (fun t => ⟨(eN.symm t).2, hCcard _, (hC _).2.2.1⟩)
  -- the loss
  have hσle : sig J S2 (fun _ => L) ≤ P / L := sig_le J S2 hLpos (fun _ => le_rfl)
  have hσ0 : 0 ≤ sig J S2 (fun _ => L) := sig_nonneg J S2 fun _ => hLpos.le
  have hσ : a * sig J S2 (fun _ => L) ≤ 1 / 2 := by
    have h1 : a * (P / L) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hLpos]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hσle (by linarith)).trans h1
  have hloss := hst.loss hb1 hg2 (fun k hk => (hsz2 k hk).1) (U := U) (Lsl := fun _ => L)
    (fun _ => hLpos) hslU hσ
  have hc1 : ((∑ i, cdim (U i) (Y1 i) : ℕ) : ℝ) ≤ e' := by
    have := hY1c
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hN0r : (N0 : ℝ) ≤ e' := by exact_mod_cast hN0le
  have hze : (((S2 \ st.So).card : ℕ) : ℝ) ≤ e' := by
    have hT0 : 0 ≤ a * N0 + ((∑ i, cdim (U i) (Y1 i) : ℕ) : ℝ) :=
      add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h1 : a * N0 + ((∑ i, cdim (U i) (Y1 i) : ℕ) : ℝ) ≤ (a + 1) * e' := by
      have := mul_le_mul_of_nonneg_left hN0r (by linarith : (0 : ℝ) ≤ a)
      linarith
    have hq : 2 * (a + 1) * (P / L) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hLpos]
      linarith
    have hPL : 0 ≤ P / L := div_nonneg hPpos.le hLpos.le
    have s1 : 2 * sig J S2 (fun _ => L) * (a * N0 + ((∑ i, cdim (U i) (Y1 i) : ℕ) : ℝ)) ≤
        2 * (P / L) * ((a + 1) * e') :=
      mul_le_mul (mul_le_mul_of_nonneg_left hσle zero_le_two) h1 hT0 (by positivity)
    have s2 : 2 * (P / L) * ((a + 1) * e') = (2 * (a + 1) * (P / L)) * e' := by ring
    have s3 : (2 * (a + 1) * (P / L)) * (e' : ℝ) ≤ 1 * e' :=
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
    linarith
  have hKY1 : ∀ i, st.K i ≤ Y1 i := hst.KY
  have hKU : ∀ i, st.K i ≤ U i := fun i => (hKY1 i).trans (hY1 i)
  choose n μ hn hμK hμY hμs using fun i => exists_cut_exact (U i) (st.K i) (hKU i)
  set Jl : κ ⊕ st.ν → Finset ι := st.J J with hJl
  set gl : κ ⊕ st.ν → (∀ i, G i) → ZMod p := st.g g with hgl'
  have hSoS2 : st.So ⊆ S2 := hst.SoS
  have hnewj : ∀ l ∈ st.Sn, j' ∉ st.Jn l := by
    intro l hl hj
    rcases (hst.new l hl).2.2 with ⟨t, ht⟩ | ⟨k, hk, hlt⟩
    · exact (hC _).2.1 (ht hj)
    · exact hj' k (hS2S hk) (hlt.1 hj)
  -- the working list
  set T0 : Finset (κ ⊕ st.ν) := st.act ∪ S1.disjSum ∅ with hT0
  have hT0old : ∀ k, (Sum.inl k : κ ⊕ st.ν) ∈ T0 → k ∈ S1 ∨ k ∈ st.So := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · exact Or.inr (Finset.inl_mem_disjSum.1 h)
    · exact Or.inl (Finset.inl_mem_disjSum.1 h)
  have hT0new : ∀ l, (Sum.inr l : κ ⊕ st.ν) ∈ T0 → l ∈ st.Sn := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact Finset.inr_mem_disjSum.1 h
    · exact absurd (Finset.inr_mem_disjSum.1 h) (Finset.notMem_empty _)
  have holdS : ∀ k, k ∈ S1 ∨ k ∈ st.So → k ∈ S := by
    rintro k (h | h)
    · exact hS1S h
    · exact hS2S (hSoS2 h)
  have hgT0 : ∀ k ∈ T0, IsFormOn p (Jl k) (gl k) := by
    rintro (k | l) hk
    · exact hg k (holdS k (hT0old k hk))
    · exact (hst.new l (hT0new l hk)).2.1
  have hgl : ∀ k ∈ st.act, IsFormOn p (Jl k) (gl k) := fun k hk =>
    hgT0 k (Finset.mem_union_left _ hk)
  set JW : (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i)) → Finset ι := WJ Jl n with hJW
  set gW : (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i)) → (∀ i, G i) → ZMod p := Wg gl μ with hgW
  set SW : Finset ((κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) := WS T0 n with hSW
  set OW : Finset ((κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) :=
    ((S1 ∪ st.So).disjSum (∅ : Finset st.ν)).disjSum (∅ : Finset (Σ i, Fin (n i))) with hOW
  set NW : Finset ((κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) :=
    ((∅ : Finset κ).disjSum st.Sn).disjSum Finset.univ with hNW
  set SU : Finset ((κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) :=
    (S1.disjSum (∅ : Finset st.ν)).disjSum (∅ : Finset (Σ i, Fin (n i))) with hSU
  have hSWold : ∀ k, (Sum.inl (Sum.inl k) : (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) ∈ SW →
      k ∈ S1 ∨ k ∈ st.So := fun k hk => hT0old k (Finset.inl_mem_disjSum.1 hk)
  have hSWnew : ∀ l, (Sum.inl (Sum.inr l) : (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) ∈ SW →
      l ∈ st.Sn := fun l hl => hT0new l (Finset.inl_mem_disjSum.1 hl)
  have hSWeq : SW = OW ∪ NW := by
    ext ω
    rcases ω with (k | l) | q
    · simp only [hSW, hOW, hNW, hT0, WS, CSt.act, Finset.mem_union, Finset.inl_mem_disjSum,
        Finset.notMem_empty]
      tauto
    · simp only [hSW, hOW, hNW, hT0, WS, CSt.act, Finset.mem_union, Finset.inl_mem_disjSum,
        Finset.inr_mem_disjSum, Finset.notMem_empty]
      tauto
    · simp only [hSW, hOW, hNW, WS, Finset.mem_union, Finset.inr_mem_disjSum,
        Finset.mem_univ, Finset.notMem_empty]
      tauto
  have hONW : Disjoint OW NW := by
    rw [Finset.disjoint_left]
    rintro ((k | l) | q) h1 h2
    · exact absurd (Finset.inl_mem_disjSum.1 (Finset.inl_mem_disjSum.1 h2))
        (Finset.notMem_empty _)
    · exact absurd (Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 h1))
        (Finset.notMem_empty _)
    · exact absurd (Finset.inr_mem_disjSum.1 h1) (Finset.notMem_empty _)
  have hOWsub : OW ⊆ SW := by rw [hSWeq]; exact Finset.subset_union_left
  have hNWsub : NW ⊆ SW := by rw [hSWeq]; exact Finset.subset_union_right
  have hmemO : ∀ k, (Sum.inl (Sum.inl k) : (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i))) ∈ OW ↔
      k ∈ S1 ∨ k ∈ st.So := by
    intro k
    simp only [hOW, Finset.inl_mem_disjSum, Finset.mem_union]
  have hSUsub : SU ⊆ SW := by
    rintro ((k | l) | q) h
    · exact hOWsub ((hmemO k).2 (Or.inl (Finset.inl_mem_disjSum.1
        (Finset.inl_mem_disjSum.1 h))))
    · exact absurd (Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 h))
        (Finset.notMem_empty _)
    · exact absurd (Finset.inr_mem_disjSum.1 h) (Finset.notMem_empty _)
  have hWSsub : WS st.act n ⊆ SW := by
    rintro (k' | q) hω
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_union_left _ (Finset.inl_mem_disjSum.1 hω))
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_univ _)
  have hgWf : ∀ ω ∈ SW, IsFormOn p (JW ω) (gW ω) := wg_form hgT0
  have hWprop : ∀ ω ∈ SW, (JW ω).Nonempty ∧ JW ω ≠ Finset.univ := by
    rintro ((k | l) | q) hω
    · exact hprop k (holdS k (hSWold k hω))
    · have hl := hSWnew l hω
      have h3 := (hst.new l hl).1
      have h3' : 0 < (st.Jn l).card := by omega
      refine ⟨Finset.card_pos.1 h3', fun h => hnewj l hl ?_⟩
      have h' : st.Jn l = Finset.univ := h
      rw [h']
      exact Finset.mem_univ _
    · refine ⟨Finset.singleton_nonempty _, fun h => ?_⟩
      have h' : ({q.1} : Finset ι) = Finset.univ := h
      have h1 : ({q.1} : Finset ι).card = m := by rw [h', Finset.card_univ]
      rw [Finset.card_singleton] at h1
      omega
  have hWj : ∀ ω ∈ SW, j' ∈ JW ω → (JW ω).card < 2 := by
    rintro ((k | l) | q) hω hj
    · exact absurd hj (hj' k (holdS k (hSWold k hω)))
    · exact absurd hj (hnewj l (hSWnew l hω))
    · show ({q.1} : Finset ι).card < 2
      rw [Finset.card_singleton]
      omega
  -- independence of the unaries of the working list
  have hWU : UnInd JW gW SW (tb p G) := by
    intro i c hc h0
    have hnew0 : ∀ l, c (Sum.inl (Sum.inr l)) = 0 := by
      intro l
      refine hc _ ?_
      rintro ⟨h1, h2⟩
      have h3 := (hst.new l (hSWnew l h1)).1
      have h4 : st.Jn l = {i} := h2
      rw [h4, Finset.card_singleton] at h3
      omega
    have hso0 : ∀ k, k ∉ S1 → c (Sum.inl (Sum.inl k)) = 0 := by
      intro k hk
      refine hc _ ?_
      rintro ⟨h1, h2⟩
      have h4 : J k = {i} := h2
      rcases hSWold k h1 with h | h
      · exact hk h
      · have h3 := (hsz2 k (hSoS2 h)).1
        rw [h4, Finset.card_singleton] at h3
        omega
    have hoth0 : ∀ i' t, i' ≠ i → c (Sum.inr ⟨i', t⟩) = 0 := by
      intro i' t hi'
      refine hc _ ?_
      rintro ⟨-, h2⟩
      have h4 : ({i'} : Finset ι) = {i} := h2
      exact hi' (Finset.singleton_injective h4)
    have hmu0 : ∀ t, c (Sum.inr ⟨i, t⟩) = 0 := by
      intro t
      obtain ⟨y, hyU, hy⟩ := hμs i (Pi.single t 1)
      have h1 := h0 (Function.update 0 i y) (onS_top _ _)
      rw [Finset.sum_eq_single (Sum.inr ⟨i, t⟩)] at h1
      · have h2 : gW (Sum.inr ⟨i, t⟩) (Function.update 0 i y) = 1 := by
          show μ i (Function.update (0 : ∀ i, G i) i y i) t = 1
          rw [Function.update_self, hy, Pi.single_eq_same]
        rw [h2, mul_one] at h1
        exact h1
      · rintro ((k | l) | ⟨i', t'⟩) hω hne
        · by_cases hk : k ∈ S1
          · have hx : OnS (J k) U (Function.update (0 : ∀ i, G i) i y) := by
              intro i' _
              by_cases hi' : i' = i
              · subst hi'
                rw [Function.update_self]
                exact hyU
              · rw [Function.update_of_ne hi']
                exact (U i').zero_mem
            have h2 : gW (Sum.inl (Sum.inl k)) (Function.update 0 i y) = 0 := hgU k hk _ hx
            rw [h2, mul_zero]
          · rw [hso0 k hk, zero_mul]
        · rw [hnew0 l, zero_mul]
        · by_cases hi' : i' = i
          · subst hi'
            have htt : t' ≠ t := fun h => hne (by rw [h])
            have h2 : gW (Sum.inr ⟨i', t'⟩) (Function.update 0 i' y) = 0 := by
              show μ i' (Function.update (0 : ∀ i, G i) i' y i') t' = 0
              rw [Function.update_self, hy, Pi.single_eq_of_ne htt]
            rw [h2, mul_zero]
          · rw [hoth0 i' t' hi', zero_mul]
      · intro h
        exact absurd (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)) h
    have hall : ∀ ω ∈ SW, (∀ k ∈ S1, ω ≠ Sum.inl (Sum.inl k)) → c ω = 0 := by
      rintro ((k | l) | ⟨i', t'⟩) hω hne
      · exact hso0 k fun hk => hne k hk rfl
      · exact hnew0 l
      · by_cases hi' : i' = i
        · subst hi'
          exact hmu0 t'
        · exact hoth0 i' t' hi'
    have h5 := hU i (fun k => c (Sum.inl (Sum.inl k))) (fun k hk => by
      by_cases hk1 : k ∈ S1
      · refine hc _ ?_
        rintro ⟨h1, h2⟩
        exact hk ⟨hS1S hk1, h2⟩
      · exact hso0 k hk1) (fun x hx => by
      have h1 := h0 x (onS_top _ _)
      have e1 : ∑ ω ∈ SW, c ω * gW ω x =
          ∑ ω ∈ S1.map ((Function.Embedding.inl : κ ↪ κ ⊕ st.ν).trans
            (Function.Embedding.inl : κ ⊕ st.ν ↪ (κ ⊕ st.ν) ⊕ (Σ i, Fin (n i)))),
            c ω * gW ω x := by
        symm
        refine Finset.sum_subset (fun ω hω => ?_) (fun ω hω hω' => ?_)
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hω
          exact hOWsub ((hmemO k).2 (Or.inl hk))
        · rw [hall ω hω (fun k hk hωk => hω' (Finset.mem_map.2 ⟨k, hk, hωk.symm⟩)), zero_mul]
      rw [e1, Finset.sum_map] at h1
      rw [← h1]
      symm
      refine Finset.sum_subset hS1S (fun k _ hk => ?_)
      show c (Sum.inl (Sum.inl k)) * g k x = 0
      rw [hso0 k hk, zero_mul])
    rintro ((k | l) | ⟨i', t'⟩)
    · exact h5 k
    · exact hnew0 l
    · by_cases hi' : i' = i
      · subst hi'
        exact hmu0 t'
      · exact hoth0 i' t' hi'
  -- slopes of the working list
  have hWsl : ∀ A, 2 ≤ A.card → Slope JW gW SW A (tb p G) Lreg := by
    intro A hA
    have h1 : Slope JW gW (WS st.act n) A U L1 := wl_slope hKU hμK hA (hslst A hA)
    refine (slope_add_unary (S' := WS st.act n) hWSsub ?_ hA h1).anti hLreg
    rintro ((k | l) | q) hω hω'
    · have hk1 : k ∈ S1 := by
        rcases hSWold k hω with h | h
        · exact h
        · exact absurd (Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2 h)) hω'
      exact ⟨(Finset.mem_filter.1 hk1).2, fun x hx => hgU k hk1 x hx⟩
    · exact absurd (Finset.inl_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (hSWnew l hω))) hω'
    · exact absurd (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)) hω'
  have hregW := hreg _ JW gW SW j' hgWf hWprop hWU hWsl hWj
  -- lifting from the cleaned box
  obtain ⟨unW, hunW⟩ := exists_un (J := JW) (g := gW) SU (fun ω hω => hgWf ω (hSUsub hω))
  have hkerW : ∀ i, LinearMap.ker (unW i) ≤ U i := by
    intro i y hy
    have hy0 : unW i y = 0 := hy
    show un i y = 0
    funext k
    have h1 := hun i k (Function.update 0 i y)
    rw [Function.update_self] at h1
    rw [h1]
    by_cases hk : k ∈ S ∧ J k = {i}
    · rw [if_pos hk]
      have hk1 : k ∈ S1 := Finset.mem_filter.2 ⟨hk.1, by rw [hk.2, Finset.card_singleton]⟩
      have h2 := hunW i (Sum.inl (Sum.inl k)) (Function.update 0 i y)
      rw [Function.update_self, if_pos ⟨Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hk1),
        hk.2⟩, hy0] at h2
      exact h2.symm
    · rw [if_neg hk]
      rfl
  have hlift : ∀ (A : Finset ι) (f : (∀ i, G i) → ZMod p), IsFormOn p A f →
      f ∈ Idl Jl gl st.act A st.K → f ∈ Idl JW gW SW A (tb p G) := by
    intro A f hf h
    have h1 : f ∈ Idl JW gW (WS st.act n) A U := wl_lift hμY hgl hf h
    exact idl_lift_ker (S := SU) (T := WS st.act n) (fun ω hω => hgWf ω (hWSsub hω)) unW hunW hf
      hWSsub hSUsub (idl_mono (fun k hk _ => hk) hkerW h1)
  have hc_old : ∀ k ∈ S2, g k ∈ Idl JW gW SW (J k) (tb p G) := fun k hk =>
    hlift (J k) (g k) (hg2 k hk) (hst.c2 k hk)
  have hc_new : ∀ s, α' s ∈ Idl JW gW SW (C s) (tb p G) := by
    intro s
    by_cases h2 : 2 ≤ (C s).card
    · have h3 := hst.c2n (eN ⟨s, h2⟩)
      simp only [hgn0, hJn0, Equiv.symm_apply_apply] at h3
      exact hlift _ _ (hC s).2.2.1 h3
    · have h1 : (C s).card = 1 := by
        have := Finset.card_pos.2 (hC s).1
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      refine hlift _ _ (hC s).2.2.1 (idl_congr idl_zero fun x hx => ?_)
      exact hY1f s i hi x (hKY1 i (hx i (by rw [hi]; exact Finset.mem_singleton_self i)))
  have hOB : ∀ (A : Finset ι) (f : (∀ i, G i) → ZMod p), f ∈ Idl JW gW OW A (tb p G) →
      f ∈ Idl J g S A (tb p G) := by
    intro A f h
    refine idl_of_gens (fun ω hω _ => ?_) (fun _ => le_rfl) h
    rcases ω with (k | l) | q
    · exact idl_gen (holdS k ((hmemO k).1 hω))
    · exact absurd (Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hω))
        (Finset.notMem_empty _)
    · exact absurd (Finset.inr_mem_disjSum.1 hω) (Finset.notMem_empty _)
  have hsplit : ∀ (A : Finset ι) (f : (∀ i, G i) → ZMod p), f ∈ Idl JW gW SW A (tb p G) →
      ∃ fO fN : (∀ i, G i) → ZMod p, fO ∈ Idl JW gW OW A (tb p G) ∧
        fN ∈ Idl JW gW NW A (tb p G) ∧ ∀ x, f x = fO x + fN x := by
    intro A f h
    rw [hSWeq] at h
    obtain ⟨fO, fN, h1, h2, h3⟩ := idl_split hONW h
    exact ⟨fO, fN, h1, h2, fun x => h3 x (onS_top _ _)⟩
  have hlostsplit : ∀ k, ∃ fO fN : (∀ i, G i) → ZMod p, k ∈ S2 →
      (fO ∈ Idl JW gW OW (J k) (tb p G) ∧ fN ∈ Idl JW gW NW (J k) (tb p G) ∧
        ∀ x, g k x = fO x + fN x) := by
    intro k
    by_cases hk : k ∈ S2
    · obtain ⟨fO, fN, h⟩ := hsplit _ _ (hc_old k hk)
      exact ⟨fO, fN, fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hk⟩
  choose gO gN hgON using hlostsplit
  choose aO aN haON using fun s => hsplit _ _ (hc_new s)
  -- the expansion of `X`
  obtain ⟨acf, hacf, hXa⟩ := hX
  have hXa' : ∀ x, X x = ∑ k ∈ S, g k x * acf k x := by
    intro x
    rw [hXa x (onS_top _ _), Finset.filter_true_of_mem (fun k _ => Finset.subset_univ _)]
  have hacf' : ∀ k ∈ S, IsFormOn p (J k)ᶜ (acf k) := fun k hk => by
    have := hacf k hk (Finset.subset_univ _)
    rwa [← Finset.compl_eq_univ_sdiff] at this
  set Lz := S2 \ st.So with hLz
  have hLzS2 : ∀ c ∈ Lz, c ∈ S2 := fun c hc => (Finset.mem_sdiff.1 hc).1
  have hSdec : S = (S1 ∪ st.So) ∪ Lz := by
    ext k
    simp only [hLz, hS1, hS2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · intro hk
      by_cases h2 : 2 ≤ (J k).card
      · by_cases hso : k ∈ st.So
        · exact Or.inl (Or.inr hso)
        · exact Or.inr ⟨⟨hk, h2⟩, hso⟩
      · have := Finset.card_pos.2 (hprop k hk).1
        exact Or.inl (Or.inl ⟨hk, by omega⟩)
    · rintro ((⟨h, -⟩ | h) | ⟨⟨h, -⟩, -⟩)
      · exact h
      · exact hS2S (hSoS2 h)
      · exact h
  have hSdis : Disjoint (S1 ∪ st.So) Lz := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk'
    rcases Finset.mem_union.1 hk with h | h
    · have h3 := (Finset.mem_filter.1 h).2
      have h4 := (Finset.mem_filter.1 h1).2
      omega
    · exact h2 h
  have hRoN : (fun x => ∑ c ∈ Lz, gN c x * acf c x) ∈ Idl JW gW NW Finset.univ (tb p G) := by
    refine idl_sum _ _ fun c hc => ?_
    exact idl_mul (hgON c (hLzS2 c hc)).2.1 (hacf' c (hS2S (hLzS2 c hc))) disjoint_compl_right
      (Finset.union_compl _) (fun _ hk _ => hk) (fun _ => le_rfl)
  have hRsO : (fun x => ∑ s, aO s x * αc s x) ∈ Idl JW gW OW Finset.univ (tb p G) := by
    refine idl_sum _ _ fun s _ => ?_
    exact idl_mul (haON s).1 (hC s).2.2.2 disjoint_compl_right
      (Finset.union_compl _) (fun _ hk _ => hk) (fun _ => le_rfl)
  have hXRo : (fun x => X x - ∑ c ∈ Lz, gN c x * acf c x) ∈
      Idl JW gW OW Finset.univ (tb p G) := by
    have h1 : (fun x => ∑ k ∈ S1 ∪ st.So, g k x * acf k x) ∈
        Idl JW gW OW Finset.univ (tb p G) := by
      refine idl_of_finset (S1 ∪ st.So) (fun k => Sum.inl (Sum.inl k)) acf
        (fun k hk => ⟨(hmemO k).2 (Finset.mem_union.1 hk), Finset.subset_univ _, ?_⟩)
        (fun x _ => rfl)
      exact hacf k (holdS k (Finset.mem_union.1 hk)) (Finset.subset_univ _)
    have h2 : (fun x => ∑ c ∈ Lz, gO c x * acf c x) ∈ Idl JW gW OW Finset.univ (tb p G) := by
      refine idl_sum _ _ fun c hc => ?_
      exact idl_mul (hgON c (hLzS2 c hc)).1 (hacf' c (hS2S (hLzS2 c hc))) disjoint_compl_right
        (Finset.union_compl _) (fun _ hk _ => hk) (fun _ => le_rfl)
    refine idl_congr (idl_add h1 h2) fun x _ => ?_
    have e0 : X x = ∑ k ∈ S1 ∪ st.So, g k x * acf k x + ∑ c ∈ Lz, g c x * acf c x := by
      rw [hXa' x]
      conv_lhs => rw [hSdec]
      exact Finset.sum_union hSdis
    have e1 : ∑ c ∈ Lz, g c x * acf c x =
        ∑ c ∈ Lz, gO c x * acf c x + ∑ c ∈ Lz, gN c x * acf c x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [(hgON c (hLzS2 c hc)).2.2 x]
      ring
    rw [e0, e1]
    ring
  have hXRs : (fun x => X x - ∑ s, aO s x * αc s x) ∈ Idl JW gW NW Finset.univ (tb p G) := by
    have h1 : (fun x => ∑ s, aN s x * αc s x) ∈ Idl JW gW NW Finset.univ (tb p G) :=
      idl_sum _ _ fun s _ => idl_mul (haON s).2.1 (hC s).2.2.2 disjoint_compl_right
        (Finset.union_compl _) (fun _ hk _ => hk) (fun _ => le_rfl)
    refine idl_congr h1 fun x _ => ?_
    rw [hXs x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(haON s).2.2 x]
    ring
  set Δ : (∀ i, G i) → ZMod p := fun x =>
    X x - (∑ c ∈ Lz, gN c x * acf c x) - ∑ s, aO s x * αc s x with hΔdef
  have hΔO : Δ ∈ Idl JW gW OW Finset.univ (tb p G) :=
    idl_congr (Gen14.idl_sub hXRo hRsO) fun x _ => rfl
  have hΔN : Δ ∈ Idl JW gW NW Finset.univ (tb p G) :=
    idl_congr (Gen14.idl_sub hXRs hRoN) fun x _ => by
      simp only [hΔdef]
      ring
  have hWne : ∀ ω ∈ SW, (JW ω).Nonempty := fun ω hω => (hWprop ω hω).1
  obtain ⟨d, hd, hΔ⟩ := idl_inter_S hgWf hWne hregW hOWsub hNWsub hONW hΔO hΔN
  -- the terms
  set Nf := (NW.subtype (· ∈ SW)).filter (fun nn => JW nn.1 ⊆ Finset.univ) with hNf
  have hNfN : ∀ nn ∈ Nf, nn.1 ∈ NW := fun nn hnn =>
    Finset.mem_subtype.1 (Finset.mem_filter.1 hnn).1
  refine ⟨(↥Lz ⊕ Fin e') ⊕ ↥Nf, inferInstance,
    Sum.elim (Sum.elim (fun c => J c.1) C) (fun nn => (JW nn.1.1)ᶜ),
    Sum.elim (Sum.elim (fun c => gN c.1) aO) (fun nn => d nn.1),
    Sum.elim (Sum.elim (fun c => acf c.1) αc) (fun nn => gW nn.1.1), ?_, ?_, ?_⟩
  · -- the count
    have hcard : Fintype.card ((↥Lz ⊕ Fin e') ⊕ ↥Nf) = Lz.card + e' + Nf.card := by
      simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    have hNfc : Nf.card ≤ st.Sn.card + ∑ i, n i := by
      have h1 : Nf.card ≤ NW.card := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_subtype]
        exact Finset.card_filter_le _ _
      have h2 : NW.card = st.Sn.card + ∑ i, n i := by
        rw [hNW, Finset.card_disjSum, Finset.card_disjSum, Finset.card_empty, zero_add,
          Finset.card_univ, Fintype.card_sigma]
        simp only [Fintype.card_fin]
      omega
    have hnsum : ∑ i, n i ≤ ∑ i, cdim (U i) (Y1 i) + ∑ i, cdim (Y1 i) (st.K i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h4 := cdim_chain (U i) (Y1 i) (st.K i)
      rw [inf_eq_left.2 (hKY1 i)] at h4
      rw [hn i]
      exact h4
    have hsize := hst.size hb1
    have hNfr : (Nf.card : ℝ) ≤ st.Sn.card + (((∑ i, cdim (U i) (Y1 i) : ℕ) : ℝ) +
        ((∑ i, cdim (Y1 i) (st.K i) : ℕ) : ℝ)) := by
      have : Nf.card ≤ st.Sn.card + (∑ i, cdim (U i) (Y1 i) + ∑ i, cdim (Y1 i) (st.K i)) := by
        omega
      exact_mod_cast this
    have hee : (e' : ℝ) ≤ e := by exact_mod_cast he'
    have ha0 : (0 : ℝ) ≤ a := by linarith
    have p1 := mul_le_mul_of_nonneg_left hN0r ha0
    have p2 := mul_le_mul_of_nonneg_left hze ha0
    have p3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 2 * a + 3)
    rw [hcard]
    push_cast
    have hsize' : ((∑ i, cdim (Y1 i) (st.K i) : ℕ) : ℝ) + st.Sn.card ≤
        a * (N0 + ((S2 \ st.So).card : ℝ)) := hsize
    have hLzc : ((Lz.card : ℕ) : ℝ) = ((S2 \ st.So).card : ℝ) := rfl
    push_cast at hNfr hc1 hsize' hze
    nlinarith
  · rintro ((c | s) | nn)
    · have hcS2 := hLzS2 c.1 c.2
      have hcS := hS2S hcS2
      refine ⟨(hprop c.1 hcS).1, (hprop c.1 hcS).2, ?_, hacf' c.1 hcS⟩
      refine idl_congr (Gen14.idl_sub (idl_gen (g := g) (J := J) hcS)
        (hOB _ _ (hgON c.1 hcS2).1)) fun x _ => ?_
      show gN c.1 x = g c.1 x - gO c.1 x
      rw [(hgON c.1 hcS2).2.2 x]
      ring
    · refine ⟨(hC s).1, fun h => (hC s).2.1 ?_, hOB _ _ (haON s).1, (hC s).2.2.2⟩
      have h' : C s = Finset.univ := h
      rw [h']
      exact Finset.mem_univ _
    · have hωS : nn.1.1 ∈ SW := nn.1.2
      have hωN : nn.1.1 ∈ NW := hNfN nn.1 nn.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ((JW nn.1.1)ᶜ).Nonempty
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact (hWprop _ hωS).2 ((Finset.compl_eq_empty_iff _).1 h)
      · show (JW nn.1.1)ᶜ ≠ Finset.univ
        intro h
        have h1 : JW nn.1.1 = ∅ := (Finset.compl_eq_univ_iff _).1 h
        exact (Finset.nonempty_iff_ne_empty.1 (hWprop _ hωS).1) h1
      · show d nn.1 ∈ Idl J g S (JW nn.1.1)ᶜ (tb p G)
        rw [Finset.compl_eq_univ_sdiff]
        exact hOB _ _ (hd nn.1 hωN (Finset.subset_univ _))
      · show IsFormOn p ((JW nn.1.1)ᶜ)ᶜ (gW nn.1.1)
        rw [compl_compl]
        exact hgWf _ hωS
  · intro x
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 : ∑ c : ↥Lz, gN c.1 x * acf c.1 x = ∑ c ∈ Lz, gN c x * acf c x :=
      Finset.sum_coe_sort Lz (fun c => gN c x * acf c x)
    have e2 : ∑ nn : ↥Nf, d nn.1 x * gW nn.1.1 x = ∑ nn ∈ Nf, gW nn.1 x * d nn x := by
      rw [← Finset.sum_coe_sort Nf]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e3 := hΔ x
    rw [e1, e2, ← e3]
    simp only [hΔdef]
    ring

/-- **[R, Lemma 3.3] (one-sided presentation)**: the constants from `LowM p m` and the capture
at the arities `≤ m - 1`. -/
theorem one_sided {ι : Type} [Fintype ι] [DecidableEq ι] (hlow : LowM p (Fintype.card ι))
    {Lc Cc : ℝ} (hLc : 1 ≤ Lc) (hCc : 0 ≤ Cc)
    (hcap : ∀ q, 2 ≤ q → q ≤ Fintype.card ι - 1 → CapI p ι q Lc Cc) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
    ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι)
      (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (j' : ι) (X : (∀ i, G i) → ZMod p)
      (e : ℕ),
      (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
      UnInd J g S (tb p G) → (∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L) →
      (∀ k ∈ S, j' ∉ J k) → X ∈ Idl J g S Finset.univ (tb p G) → PartitionRankLE p X e →
      ∃ (β : Type) (_ : Fintype β) (D : β → Finset ι) (γ Γ : β → (∀ i, G i) → ZMod p),
        (Fintype.card β : ℝ) ≤ C * e ∧
        (∀ b, (D b).Nonempty ∧ D b ≠ Finset.univ ∧ γ b ∈ Idl J g S (D b) (tb p G) ∧
          IsFormOn p (D b)ᶜ (Γ b)) ∧ ∀ x, X x = ∑ b, γ b x * Γ b x := by
  classical
  obtain ⟨Lreg, hLreg0, hreg⟩ := reg_exists hlow 2 (fun h' h1 h2 => by omega)
  set m := Fintype.card ι with hmdef
  set L1 : ℝ := max Lc Lreg with hL1
  have hL11 : 1 ≤ L1 := hLc.trans (le_max_left _ _)
  have hb1 : (1 : ℝ) ≤ 1 + Cc * L1 := by nlinarith [mul_nonneg hCc (le_trans zero_le_one hL11)]
  have ha1 : (1 : ℝ) ≤ (1 + Cc * L1) ^ (m - 1) := one_le_pow₀ hb1
  refine ⟨(2 : ℝ) ^ (m + 1) * ((1 + Cc * L1) ^ (m - 1) + 1),
    2 * (1 + Cc * L1) ^ (m - 1) + 3, by positivity, by linarith, ?_⟩
  intro G _ _ _ κ _ _ J g S j' X e hg hprop hU hsl hj' hX hpr
  by_cases hm : 2 ≤ m
  · exact os_core hm hcap (le_max_left _ _) hL11 hCc (le_max_right _ _)
      (fun κ _ _ J g S j => hreg G κ J g S j) le_rfl J g S j' hg hprop hU hsl hj' hX hpr
  · -- no generator
    have hS : ∀ k, k ∉ S := by
      intro k hk
      have h1 := Finset.card_pos.2 (hprop k hk).1
      have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hprop k hk).2)
      rw [Finset.card_univ] at h2
      omega
    obtain ⟨ψ, -, hXx⟩ := hX
    refine ⟨Fin 0, inferInstance, fun b => b.elim0, fun b => b.elim0, fun b => b.elim0,
      ?_, fun b => b.elim0, fun x => ?_⟩
    · simp only [Fintype.card_fin, Nat.cast_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    · rw [hXx x (onS_top _ _)]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).1 (hS k)

end RestrictedKAP.PIT.GenRIn
