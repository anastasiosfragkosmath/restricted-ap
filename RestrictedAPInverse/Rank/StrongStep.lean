module

public import RestrictedAPInverse.Rank.StrongStage

/-!
# The step from `𝓕` to `𝓕 ∪ {S}` ([LukaRank] L403-L488)

`stage_step` assembles `split_and_points` (the splitting of the `S`-forms and the choice of the points), `layers_connected`
(`nonzeroConn` for the layers), `layerEquation` and `weak_on_slab` (`Weak` applied to each `γ_l` on `G_S`):

* the new `ρ`-data are the old ones, the new `ρ_i` with points `y_i` (support `S`), and the products
  `-ρ_i(x_S) ρ^old_j(y_i, x_{J_j ∖ S})` (support `S ∪ J_j`) that arise from expanding `A'(y_i, x_rest)` in the old data
  (the printed count `n_{𝓕 ∪ {S}} ≤ n_𝓕 + m_𝓕` does not include these products: the correct count is
  `n + m + m n`; see the uncertainty list of the handoff);
* the new `β`-data are the old forms with `I ≠ S`, their substitutions `β_u(y_i, x_{I_u ∖ S})`, and the forms that `Weak(|S|)`
  gives for the `γ_l` (supports properly inside `S`).

Hypotheses on the up-set: `hup` (`𝓕` is closed under supersets inside `E`) and `hup'` (the same for `𝓕 ∪ {S}`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section Step

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **Step of the induction on up-sets** (including absorbing `γ`, [LukaRank] L403-L488): from the data at the
up-set `𝓕` to the data at `𝓕 ∪ {S}`, with `m' ≤ m + m² + m ⌈C_w log^{D_w} η⁻¹⌉` and `n' ≤ n + m + m n`,
`η = 2^{-2|S|} p^{-(|S|+1)(3m+2)}` (`eta p |S| m`). `hW` is `Weak(|S|)` (`= WeakWith (|S|-1) Cw Dw`). -/
theorem stage_step {E : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p Finset.univ α) {Cw Dw : ℝ}
    (S : Finset ι) (hS : S.Nonempty) (hSE : S ⊆ E) (hW : WeakWith (S.card - 1) Cw Dw)
    {𝓕 : Finset (Finset ι)} (hSF : S ∉ 𝓕)
    (hup : ∀ T ∈ 𝓕, ∀ T', T ⊆ T' → T' ⊆ E → T' ∈ 𝓕)
    (hup' : ∀ T ∈ insert S 𝓕, ∀ T', T ⊆ T' → T' ⊆ E → T' ∈ insert S 𝓕)
    {n m : ℕ} (h : Stage α E 𝓕 n m) :
    Stage α E (insert S 𝓕) (n + m + m * n)
      (m + m * m + m * ⌈Cw * Real.logb p (p / eta p S.card m) ^ Dw⌉₊) := by
  obtain ⟨ν, κ, hν, hκ, hcν, hcκ, J, ρD, yD, I, β, hJ, hI, hH0⟩ := h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set A' : (∀ i, G i) → ZMod p := fun x => α x - ∑ i, ρD i x * α ((J i).piecewise (yD i) x) with hA'
  have hA'form : IsFormOn p Finset.univ A' := isFormOn_reduced hα J ρD (fun i => (hJ i).2.2) yD
  have hH0' : ∀ x, (∀ u, β u x = 0) → A' x = 0 := hH0
  let a0 : ∀ i, G i := fun _ => 0
  set η₀ : ℝ := eta p S.card m with hη₀def
  have hη₀ : 0 < η₀ := eta_pos hp0 _ _
  obtain ⟨κγ, hκγ, t, γ, ρ, y, hγS, hρS, hcardT, hγbias, hii, hiii, hy0, hy1, hy2, hy3⟩ :=
    split_and_points S hS a0 I β (fun u => (hI u).2.2.2) A' hH0' (η := η₀)
  have hScard : S.card = (S.card - 1) + 1 := (Nat.succ_pred_eq_of_pos hS.card_pos).symm
  obtain ⟨s0, hs0⟩ := hS
  have hweak : ∀ l, ∃ r : ℕ, (r : ℝ) ≤ Cw * Real.logb p (p / η₀) ^ Dw ∧
      ∃ (I' : Fin r → Finset ι) (b : Fin r → (∀ i, G i) → ZMod p),
        (∀ s, (I' s).Nonempty ∧ I' s ⊆ S.erase s0 ∧ IsFormOn p (I' s) (b s)) ∧ ∀ x, (∀ s, b s x = 0) → γ l x = 0 :=
    fun l => weak_on_slab hW S hScard hs0 a0 (γ l) (hγS l) hη₀ (hγbias l)
  choose r hr I' b hIb hbγ using hweak
  have hS' : S.Nonempty := ⟨s0, hs0⟩
  have htm : t ≤ m := by
    have h1 : Fintype.card {u : κ // I u = S} ≤ Fintype.card κ := Fintype.card_subtype_le _
    omega
  have hκγm : Fintype.card κγ ≤ m := by
    have h1 : Fintype.card {u : κ // I u = S} ≤ Fintype.card κ := Fintype.card_subtype_le _
    omega
  -- the new families
  let Kk := {u : κ // I u ≠ S}
  let Ks := {u : κ // I u ≠ S ∧ (I u \ S).Nonempty}
  let ν'' := ν ⊕ (Fin t ⊕ (Fin t × ν))
  let κ'' := Kk ⊕ ((Fin t × Ks) ⊕ (Σ l : κγ, Fin (r l)))
  let J'' : ν'' → Finset ι := Sum.elim J (Sum.elim (fun _ => S) (fun q => S ∪ J q.2))
  let ρ'' : ν'' → (∀ i, G i) → ZMod p := Sum.elim ρD (Sum.elim (fun i => ρ i)
    (fun q x => -(ρ q.1 x * ρD q.2 (S.piecewise (y q.1) x))))
  let Ypt : Fin t → ν → (∀ i, G i) := fun i j => (J j).piecewise (yD j) (S.piecewise (y i) (yD j))
  let y'' : ν'' → (∀ i, G i) := Sum.elim yD (Sum.elim y (fun q => Ypt q.1 q.2))
  let I'' : κ'' → Finset ι := Sum.elim (fun u : Kk => I u.1) (Sum.elim (fun q : Fin t × Ks => I q.2.1 \ S)
    (fun q : (Σ l : κγ, Fin (r l)) => I' q.1 q.2))
  let β'' : κ'' → (∀ i, G i) → ZMod p := Sum.elim (fun u : Kk => β u.1) (Sum.elim
    (fun q : Fin t × Ks => fun x => β q.2.1 (S.piecewise (y q.1) x)) (fun q => b q.1 q.2))
  have hpw : ∀ i j x, (S ∪ J j).piecewise (Ypt i j) x = (J j).piecewise (yD j) (S.piecewise (y i) x) := by
    intro i j x
    funext z
    simp only [Ypt]
    by_cases hz1 : z ∈ J j
    · simp only [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_right _ hz1),
        Finset.piecewise_eq_of_mem _ _ _ hz1]
    · by_cases hz2 : z ∈ S
      · simp only [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_left _ hz2),
          Finset.piecewise_eq_of_notMem _ _ _ hz1, Finset.piecewise_eq_of_mem _ _ _ hz2]
      · have hz3 : z ∉ S ∪ J j := fun h => by rcases Finset.mem_union.1 h with h | h <;> contradiction
        simp only [Finset.piecewise_eq_of_notMem _ _ _ hz3, Finset.piecewise_eq_of_notMem _ _ _ hz1,
          Finset.piecewise_eq_of_notMem _ _ _ hz2]
  refine ⟨ν'', κ'', inferInstance, inferInstance, ?_, ?_, J'', ρ'', y'', I'', β'', ?_, ?_, ?_⟩
  · simp only [ν'', Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · have h1 : Fintype.card Kk ≤ m := le_trans (Fintype.card_subtype_le _) hcκ
    have h2 : Fintype.card Ks ≤ m := le_trans (Fintype.card_subtype_le _) hcκ
    have h3 : Fintype.card (Σ l : κγ, Fin (r l)) ≤ m * ⌈Cw * Real.logb p (p / η₀) ^ Dw⌉₊ := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      calc ∑ l, r l ≤ ∑ _l : κγ, ⌈Cw * Real.logb p (p / η₀) ^ Dw⌉₊ :=
            Finset.sum_le_sum fun l _ => Nat.cast_le.1 ((hr l).trans (Nat.le_ceil _))
        _ = Fintype.card κγ * ⌈Cw * Real.logb p (p / η₀) ^ Dw⌉₊ := by simp
        _ ≤ m * ⌈Cw * Real.logb p (p / η₀) ^ Dw⌉₊ := Nat.mul_le_mul_right _ hκγm
    simp only [κ'', Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h4 : t * Fintype.card Ks ≤ m * m := Nat.mul_le_mul htm h2
    linarith
  · rintro (j | i | ⟨i, j⟩)
    · exact hJ j
    · exact ⟨hS', hSE, hρS i⟩
    · refine ⟨⟨s0, Finset.mem_union_left _ hs0⟩, Finset.union_subset hSE (hJ j).2.1, ?_⟩
      have h1 := isFormOn_piecewise_right (hJ j).2.2 S (y i)
      have h2 := isFormOn_mul_disjoint (I := S) (I' := J j \ S) Finset.disjoint_sdiff (hρS i) h1
      have h3 := isFormOn_neg h2
      rw [Finset.union_sdiff_self_eq_union] at h3
      exact h3
  · rintro (u | ⟨i, u⟩ | ⟨l, s⟩)
    · refine ⟨(hI u.1).1, (hI u.1).2.1, ?_, (hI u.1).2.2.2⟩
      intro hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · exact u.2 h
      · exact (hI u.1).2.2.1 h
    · refine ⟨u.2.2, Finset.sdiff_subset.trans (hI u.1).2.1, ?_, isFormOn_piecewise_right (hI u.1).2.2.2 S (y i)⟩
      intro hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · have h' : I u.1 \ S = S := h
        have : s0 ∈ I u.1 \ S := by rw [h']; exact hs0
        exact (Finset.mem_sdiff.1 this).2 hs0
      · exact (hI u.1).2.2.1 (hup _ h _ Finset.sdiff_subset (hI u.1).2.1)
    · have hsub : I' l s ⊆ S := (hIb l s).2.1.trans (Finset.erase_subset _ _)
      refine ⟨(hIb l s).1, hsub.trans hSE, ?_, (hIb l s).2.2⟩
      intro hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · have h' : I' l s = S := h
        have : s0 ∈ I' l s := by rw [h']; exact hs0
        exact (Finset.mem_erase.1 ((hIb l s).2.1 this)).1 rfl
      · exact hSF (hup _ h S hsub hSE)
  · intro x hx
    have hxk : ∀ u : κ, I u ≠ S → β u x = 0 := fun u hu => hx (Sum.inl ⟨u, hu⟩)
    have hxV : ∀ i (u : κ), I u ≠ S → β u (S.piecewise (y i) x) = 0 := by
      intro i u hu
      by_cases hne : (I u \ S).Nonempty
      · exact hx (Sum.inr (Sum.inl (i, ⟨u, hu, hne⟩)))
      · have hsub : I u ⊆ S := by
          intro z hz
          by_contra hzS
          exact hne ⟨z, Finset.mem_sdiff.2 ⟨hz, hzS⟩⟩
        have : β u (S.piecewise (y i) x) = β u (y i) :=
          (hI u).2.2.2.1 _ _ fun z hz => by simp [Finset.piecewise_eq_of_mem _ _ _ (hsub hz)]
        rw [this]
        exact hy3 i u hsub hu
    have hxγ : ∀ l, γ l x = 0 := fun l => hbγ l x (fun s => hx (Sum.inr (Sum.inr ⟨l, s⟩)))
    -- the algebra
    have hsum : ∑ i'', ρ'' i'' x * α ((J'' i'').piecewise (y'' i'') x) =
        ∑ j, ρD j x * α ((J j).piecewise (yD j) x) + (∑ i, ρ i x * α (S.piecewise (y i) x) +
          ∑ i, ∑ j, (-(ρ i x * ρD j (S.piecewise (y i) x))) * α ((S ∪ J j).piecewise (Ypt i j) x)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      rfl
    have hexp : α x - ∑ i'', ρ'' i'' x * α ((J'' i'').piecewise (y'' i'') x) =
        A' x - ∑ i, ρ i x * A' (S.piecewise (y i) x) := by
      rw [hsum]
      simp only [hpw, hA', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
      have : ∀ i j, ρ i x * (ρD j (S.piecewise (y i) x) * α ((J j).piecewise (yD j) (S.piecewise (y i) x))) =
          ρ i x * ρD j (S.piecewise (y i) x) * α ((J j).piecewise (yD j) (S.piecewise (y i) x)) :=
        fun i j => by ring
      simp only [this]
      ring
    rw [hexp]
    -- the layer equation at the base point `x`
    let g : κγ ⊕ Kk → (∀ i, G i) → ZMod p := Sum.elim γ (fun u z => β u.1 (S.piecewise z x))
    have hg : ∀ w, ∃ I' ⊆ S, IsFormOn p I' (g w) := by
      rintro (l | u)
      · exact ⟨S, Finset.Subset.refl _, hγS l⟩
      · exact ⟨I u.1 ∩ S, Finset.inter_subset_right, isFormOn_piecewise_left (hI u.1).2.2.2 S x⟩
    let ŷ : Fin t → ∀ i, G i := fun i => S.piecewise (y i) x
    have hŷ0 : ∀ i, ŷ i ∈ slab S x := fun i => mem_slab.2 fun z hz => by
      simp [ŷ, Finset.piecewise_eq_of_notMem _ _ _ hz]
    have hŷ1 : ∀ i j, ρ j (ŷ i) = if j = i then 1 else 0 := fun i j => by
      rw [← hy1 i j]
      exact (hρS j).1 _ _ fun z hz => by simp [ŷ, Finset.piecewise_eq_of_mem _ _ _ hz]
    have hŷŷ : ∀ i, S.piecewise (ŷ i) x = ŷ i := fun i => by
      funext z
      by_cases hz : z ∈ S <;> simp [ŷ, hz]
    have hŷ2 : ∀ i w, g w (ŷ i) = 0 := by
      intro i w
      cases w with
      | inl l =>
        show γ l (ŷ i) = 0
        rw [← hy2 i l]
        exact (hγS l).1 _ _ fun z hz => by simp [ŷ, Finset.piecewise_eq_of_mem _ _ _ hz]
      | inr u =>
        show β u.1 (S.piecewise (ŷ i) x) = 0
        rw [hŷŷ]
        exact hxV i u.1 u.2
    have hcardle : t + Fintype.card κγ + Fintype.card Kk ≤ m := by
      have h1 : Fintype.card Kk = Fintype.card κ - Fintype.card {u : κ // I u = S} :=
        Fintype.card_subtype_compl (fun u => I u = S)
      have h2 : Fintype.card {u : κ // I u = S} ≤ Fintype.card κ := Fintype.card_subtype_le _
      omega
    have hη : η₀ ≤ eta p S.card (t + Fintype.card κγ + Fintype.card Kk) := eta_anti hp0 hcardle
    have hiiX : ∀ (ν : κγ → ZMod p) (τ : Fin t → ZMod p), τ ≠ 0 →
        (sbias p S x (fun z => ∑ l, ν l * γ l z + ∑ j, τ j * ρ j z)).re ≤ η₀ := by
      intro ν τ hτ
      have hform : IsFormOn p S (fun z => ∑ l, ν l * γ l z + ∑ j, τ j * ρ j z) :=
        isFormOn_add (isFormOn_sum _ _ fun l _ => isFormOn_const_mul (hγS l) _)
          (isFormOn_sum _ _ fun j _ => isFormOn_const_mul (hρS j) _)
      rw [sbias_base hform x a0]
      exact (hii ν τ hτ).le
    have hconn : ∀ i : Fin t, ∃ D, IsConnDiamLE
        {z | z ∈ slab S x ∧ (∀ w, g w z = 0) ∧ (∀ j, i < j → ρ j z = 0) ∧ ρ i z ≠ 0} D := by
      intro i
      refine ⟨(2 * S.card + 1) * (2 ^ S.card - 1), ?_⟩
      have := layers_connected S x ρ hρS γ hγS (fun (u : Kk) z => β u.1 (S.piecewise z x)) (fun u => I u.1 ∩ S)
        (fun u => Finset.inter_subset_right) (fun u hu => by
          have hsub : S ⊆ I u.1 := Finset.inter_eq_right.1 hu
          have hne : I u.1 ≠ S := u.2
          have hmem := hup' S (Finset.mem_insert_self _ _) (I u.1) hsub (hI u.1).2.1
          rcases Finset.mem_insert.1 hmem with h | h
          · exact hne h
          · exact (hI u.1).2.2.1 h)
        (fun u => isFormOn_piecewise_left (hI u.1).2.2.2 S x) hη hiiX i
      convert this using 2
      ext z
      simp only [Sum.forall, g, Sum.elim_inl, Sum.elim_inr]
      tauto
    have hiii' : ∀ z ∈ slab S x, (∀ w, g w z = 0) → (∀ i, ρ i z = 0) → A' z = 0 := by
      intro z hz hgz hρz
      refine hiii z (fun l => hgz (Sum.inl l)) hρz (fun u hu => ?_)
      have hzz : S.piecewise z x = z := funext fun i => by
        by_cases hi : i ∈ S
        · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
        · simp [Finset.piecewise_eq_of_notMem _ _ _ hi, mem_slab.1 hz i hi]
      have := hgz (Sum.inr ⟨u, hu⟩)
      simpa [g, hzz] using this
    have hgx : ∀ w, g w x = 0 := by
      rintro (l | u)
      · exact hxγ l
      · show β u.1 (S.piecewise x x) = 0
        rw [Finset.piecewise_same]
        exact hxk u.1 u.2
    have := layerEquation S x ρ hρS g hg A' hA'form ŷ hŷ0 hŷ1 hŷ2 hconn hiii' (self_mem_slab S x) hgx
    exact sub_eq_zero.2 this

end Step

end RestrictedAPInverse.Rank
