module

public import RestrictedAPInverse.Extension.MainThmSlice

/-!
# [MultilinearExtensions] Theorem 1.4: the slice system of one extension step (infrastructure for the induction step of Proposition
`mainThmIndStep`, `arXiv:1906.04807v1/main.tex` L574-L580)

In the inductive step one extends a multilinear map in the directions of a coordinate set `S`, one slice `x_{ι∖S}` at a
time. For `x ∈ G_{ι∖S}` the slice of the domain is the variety `ZSe` in `G_S` cut out by the top forms `tf k` (forms on all of
`S`, the `ρ_j` and `α_j` of the source) and the slices of the lower forms `lf j` (forms on a set not containing `S`). It is the
zero set of the mixed-linear map `sliceSys` of `qr_extension` for the index type `↥S` (`zeroSet_sliceSys`), whose
quasirandomness hypothesis follows from the bias estimate (`sliceSys_qr`; only the top forms carry coefficients in
`QrCondition`, so Lovett's lemma `mlBias` is not needed for the lower-order forms). `exists_base_point` is the base point
`z_S` of the source, from `nonzeroPtLemma`; `qr_extension_gen` is `qr_extension` on an arbitrary finite index type; `GoodE`,
`Theta` select the extension `θ_x` of the source.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

section Sys

variable (S : Finset ι) {κt κl : Type} [Fintype κt] [Fintype κl]
  (tf : κt → (∀ i, G i) → ZMod p) (lsupp : κl → Finset ι) (lf : κl → (∀ i, G i) → ZMod p) (n : ℕ)

/-- The coordinate sets of the slice system: the top forms have full support, the others `I ∩ S`. -/
def sliceSupp : κt ⊕ (κl × Fin n) → Finset S :=
  Sum.elim (fun _ => Finset.univ) (fun jh => (lsupp jh.1).subtype (· ∈ S))

/-- The components of the slice system: the top forms, and the slices of the lower forms at the points `xs`. -/
def sliceComp (xs : Fin n → ∀ i, G i) : κt ⊕ (κl × Fin n) → (∀ i : S, G i.1) → ZMod p :=
  Sum.elim (fun k => sliceForm S 0 (tf k)) (fun jh => sliceForm S (xs jh.2) (lf jh.1))

lemma sliceSys_isForm (htf : ∀ k, IsFormOn p S (tf k)) (hlf : ∀ j, IsFormOn p (lsupp j) (lf j))
    (xs : Fin n → ∀ i, G i) :
    ∀ k, IsFormOn (ι := S) (G := fun i : S => G i.1) p (sliceSupp S lsupp n k) (sliceComp S tf lf n xs k) := by
  rintro (k | jh)
  · exact isFormOn_sliceForm_self S 0 (htf k)
  · exact isFormOn_sliceForm S _ (hlf jh.1)

/-- The slice system: the top forms (on all of `S`) and the slices of the lower forms at the points `xs`. -/
def sliceSys (htf : ∀ k, IsFormOn p S (tf k)) (hlf : ∀ j, IsFormOn p (lsupp j) (lf j))
    (xs : Fin n → ∀ i, G i) :
    MixedLinearMap p (fun i : S => G i.1) (Fintype.card (κt ⊕ (κl × Fin n))) :=
  mlmOfFam (sliceSupp S lsupp n) (sliceComp S tf lf n xs) (sliceSys_isForm S tf lsupp lf n htf hlf xs)

/-- The zero set of the slice system. -/
def ZSs (xs : Fin n → ∀ i, G i) : Set (∀ i : S, G i.1) :=
  {y | (∀ k, tf k (sext S 0 y) = 0) ∧ ∀ j h, lf j (sext S (xs h) y) = 0}

lemma zeroSet_sliceSys (htf : ∀ k, IsFormOn p S (tf k)) (hlf : ∀ j, IsFormOn p (lsupp j) (lf j))
    (xs : Fin n → ∀ i, G i) :
    (sliceSys S tf lsupp lf n htf hlf xs).zeroSet = ZSs S tf lf n xs := by
  ext y
  unfold sliceSys
  rw [mem_zeroSet_mlmOfFam]
  constructor
  · intro h
    exact ⟨fun k => h (Sum.inl k), fun j h' => h (Sum.inr (j, h'))⟩
  · rintro ⟨h1, h2⟩ (k | jh)
    · exact h1 k
    · exact h2 jh.1 jh.2

/-- The quasirandomness hypothesis of `qr_extension` for the slice system, from the bias estimate for the top forms. -/
lemma sliceSys_qr (hS : S.Nonempty) {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p S ρ)
    (htf : ∀ k, IsFormOn p S (tf k)) (hlf : ∀ j, IsFormOn p (lsupp j) (lf j))
    (hl : ∀ j, ¬ S ⊆ lsupp j) (xs : Fin n → ∀ i, G i) {τ : ℝ}
    (hQ : ∀ μ : κt → ZMod p, ‖bias p (fun w => ρ w + ∑ k, μ k * tf k w)‖ < τ) {N : ℕ}
    (hτ : τ ≤ Tq p (Fintype.card ι) N) (hN : Fintype.card κt + n * Fintype.card κl ≤ N) :
    QrCondition (ι := S) (G := fun i : S => G i.1) (sliceForm S 0 ρ)
      (sliceSys S tf lsupp lf n htf hlf xs) := by
  intro μ hμ
  have hcard : Fintype.card (κt ⊕ (κl × Fin n)) = Fintype.card κt + Fintype.card κl * n := by
    simp
  set e := Fintype.equivFin (κt ⊕ (κl × Fin n)) with he
  set μ' : κt ⊕ (κl × Fin n) → ZMod p := fun k => μ (e k) with hμ'
  have hsum : ∀ y : ∀ i : S, G i.1, ∑ t, μ t * (sliceSys S tf lsupp lf n htf hlf xs).comp t y =
      ∑ k : κt, μ' (Sum.inl k) * sliceForm S 0 (tf k) y := by
    intro y
    have h1 : ∑ t, μ t * (sliceSys S tf lsupp lf n htf hlf xs).comp t y =
        ∑ k : κt ⊕ (κl × Fin n), μ' k * sliceComp S tf lf n xs k y := by
      refine Fintype.sum_equiv e.symm _ _ fun t => ?_
      simp [sliceSys, mlmOfFam, μ', he]
    rw [h1, Fintype.sum_sum_type]
    have h2 : ∀ jh : κl × Fin n, μ' (Sum.inr jh) * sliceComp S tf lf n xs (Sum.inr jh) y = 0 := by
      intro jh
      have : μ (e (Sum.inr jh)) = 0 := by
        apply hμ
        simp only [sliceSys, mlmOfFam]
        intro hfull
        rw [he, Equiv.symm_apply_apply] at hfull
        simp only [sliceSupp, Sum.elim_inr] at hfull
        apply hl jh.1
        intro i hi
        have : (⟨i, hi⟩ : S) ∈ (lsupp jh.1).subtype (· ∈ S) := by rw [hfull]; exact Finset.mem_univ _
        exact Finset.mem_subtype.1 this
      simp [μ', this]
    simp only [h2, Finset.sum_const_zero, add_zero]
    rfl
  have hform : IsFormOn p S (fun w => ρ w + ∑ k, μ' (Sum.inl k) * tf k w) :=
    isFormOn_add hρ (isFormOn_sum _ _ fun k _ => isFormOn_const_mul (htf k) _)
  have hb : bias (ι := S) (G := fun i : S => G i.1) p
      (fun y => sliceForm S 0 ρ y + ∑ t, μ t * (sliceSys S tf lsupp lf n htf hlf xs).comp t y) =
      bias p (fun w => ρ w + ∑ k, μ' (Sum.inl k) * tf k w) := by
    rw [bias_sliceForm S 0 hform]
    congr 1
    funext y
    simp only [hsum, sliceForm]
  show ‖bias (ι := S) (G := fun i : S => G i.1) p _‖ < Tq p (Fintype.card S) (Fintype.card (κt ⊕ (κl × Fin n)))
  rw [hb]
  refine (hQ _).trans_le (hτ.trans (Tq_mono ?_ ?_ ?_))
  · rw [Fintype.card_coe]; exact Finset.card_pos.2 hS
  · rw [Fintype.card_coe]; exact Finset.card_le_univ S
  · rw [hcard]; nlinarith

open Classical in
/-- The base point `z_S` of the source ([MultilinearExtensions] L574, by `nonzeroPtLemma`). -/
lemma exists_base_point (hS : S.Nonempty) {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p S ρ)
    (htf : ∀ k, IsFormOn p S (tf k)) (hlf : ∀ j, IsFormOn p (lsupp j) (lf j))
    (hl1 : ∀ j, (lsupp j).Nonempty) (hl2 : ∀ j, ¬ S ⊆ lsupp j) {τ : ℝ}
    (hQ : ∀ μ : κt → ZMod p, ‖bias p (fun w => ρ w + ∑ k, μ k * tf k w)‖ < τ) {N : ℕ}
    (hτ : τ ≤ Tq p (Fintype.card ι) N) (hN : Fintype.card κt + Fintype.card κl ≤ N) :
    ∃ z : ∀ i, G i, ρ z = 1 ∧ (∀ k, tf k z = 0) ∧ ∀ j, lsupp j ⊆ S → lf j z = 0 := by
  have : Nonempty S := hS.to_subtype
  let eT := Fintype.equivFin κt
  let κ1 : Type := {j : κl // lsupp j ⊆ S}
  let eL := Fintype.equivFin κ1
  have hk1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨hS.choose⟩
  obtain ⟨x, hx1, hx2, hx3⟩ := nonzeroPtLemma (ι := S) (G := fun i : S => G i.1) (sliceForm S 0 ρ)
    (isFormOn_sliceForm_self S 0 hρ) (r := Fintype.card κt)
    (fun i => sliceForm S 0 (tf (eT.symm i))) (fun i => isFormOn_sliceForm_self S 0 (htf _))
    (m := Fintype.card κ1) (fun i => (lsupp (eL.symm i).1).subtype (· ∈ S))
    (fun i => sliceForm S 0 (lf (eL.symm i).1))
    (fun i => by
      obtain ⟨j, hj⟩ := eL.symm i
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha⟩ := hl1 j
        exact ⟨⟨a, hj ha⟩, Finset.mem_subtype.2 ha⟩
      · intro hfull
        exact hl2 j (fun i hi => Finset.mem_subtype.1 (hfull ▸ Finset.mem_univ (⟨i, hi⟩ : S))))
    (fun i => isFormOn_sliceForm S 0 (hlf _))
    (fun lam => by
      have h1 : (fun y : ∀ i : S, G i.1 => sliceForm S 0 ρ y + ∑ i, lam i * sliceForm S 0 (tf (eT.symm i)) y) =
          sliceForm S 0 (fun w => ρ w + ∑ k, lam (eT k) * tf k w) := by
        funext y
        simp only [sliceForm]
        congr 1
        exact Fintype.sum_equiv eT.symm _ _ fun i => by simp
      rw [h1, ← bias_sliceForm S 0 (isFormOn_add hρ (isFormOn_sum _ _ fun k _ =>
        isFormOn_const_mul (htf k) _))]
      refine (hQ _).trans_le (hτ.trans (Tq_le_inv_pow hk1 ?_))
      rw [Fintype.card_coe]
      have h2 : S.card ≤ Fintype.card ι := Finset.card_le_univ S
      have h3 : Fintype.card κ1 ≤ Fintype.card κl := Fintype.card_subtype_le _
      calc S.card * (Fintype.card κt + Fintype.card κ1) ≤ Fintype.card ι * (N + 1) :=
            Nat.mul_le_mul h2 (by omega))
  refine ⟨sext S 0 x, ?_, ?_, ?_⟩
  · exact hx1
  · intro k
    have := hx2 (eT k)
    simpa [sliceForm] using this
  · intro j hj
    have := hx3 (eL ⟨j, hj⟩)
    simpa [sliceForm] using this

lemma sext_restrict_eq {x w : ∀ i, G i} (h : ∀ i, i ∉ S → x i = w i) :
    sext S x (S.restrict w) = w := by
  funext i
  by_cases hi : i ∈ S
  · rw [sext_of_mem S _ _ hi]; rfl
  · rw [sext_of_notMem S _ _ hi, h i hi]

lemma form_sext_zero {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p S f) (w : ∀ i, G i) :
    f (sext S 0 (S.restrict w)) = f w :=
  hf.1 _ _ fun i hi => by rw [sext_of_mem S _ _ hi]; rfl

/-- The zero set of the slice system at one point (`e` is the slice embedding `y ↦ (x_{ι∖S}, y)`). -/
def ZSe (e : (∀ i : S, G i.1) → ∀ i, G i) : Set (∀ i : S, G i.1) :=
  {y | (∀ k, tf k (sext S 0 y) = 0) ∧ ∀ j, lf j (e y) = 0}

lemma ZSs_one (x : ∀ i, G i) : ZSs S tf lf 1 (fun _ => x) = ZSe S tf lf (sext S x) := by
  ext y
  simp [ZSs, ZSe]

lemma restrict_mem_ZSe (htf : ∀ k, IsFormOn p S (tf k)) {w x : ∀ i, G i} (h : ∀ i, i ∉ S → x i = w i)
    (h1 : ∀ k, tf k w = 0) (h2 : ∀ j, lf j w = 0) : S.restrict w ∈ ZSe S tf lf (sext S x) :=
  ⟨fun k => by rw [form_sext_zero S (htf k)]; exact h1 k,
   fun j => by show lf j (sext S x (S.restrict w)) = 0; rw [sext_restrict_eq S h]; exact h2 j⟩

variable (ρ : (∀ i, G i) → ZMod p) (ψ : (∀ i, G i) → H) (z : ∀ i, G i)

/-- A slice extension: multilinear on the slice variety, equal to the slice of `ψ` where `ρ = 0`, zero at `z_S`. -/
def GoodE (e : (∀ i : S, G i.1) → ∀ i, G i) (θ : (∀ i : S, G i.1) → H) : Prop :=
  IsMultilinearOn (ι := S) (G := fun i : S => G i.1) (ZSe S tf lf e) θ ∧
    (∀ y ∈ ZSe S tf lf e, sliceForm S 0 ρ y = 0 → θ y = ψ (e y)) ∧ θ (S.restrict z) = 0

open Classical in
/-- The chosen slice extension (junk if there is none). -/
def Theta (e : (∀ i : S, G i.1) → ∀ i, G i) : (∀ i : S, G i.1) → H :=
  if h : ∃ θ, GoodE S tf lf ρ ψ z e θ then h.choose else 0

open Classical in
lemma Theta_spec {e : (∀ i : S, G i.1) → ∀ i, G i} (h : ∃ θ, GoodE S tf lf ρ ψ z e θ) :
    GoodE S tf lf ρ ψ z e (Theta S tf lf ρ ψ z e) := by
  unfold Theta
  split_ifs
  exact h.choose_spec

end Sys

/-- `qr_extension` for an arbitrary finite nonempty index type. -/
theorem qr_extension_gen [Nonempty ι] {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ}
    {β : MixedLinearMap p G m} (hqr : QrCondition ρ β) {φ : (∀ i, G i) → H}
    (hφ : IsMultilinearOn {x | x ∈ β.zeroSet ∧ ρ x = 0} φ) {z : ∀ i, G i} (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0)
    (h₀ : H) : ∃ ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet ψ ∧
        (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀ :=
  (qr_extension_of_pathIndep hρ hqr hφ hz hz0 (pathIndep hρ hqr hφ hz hz0) h₀).1

lemma isMultilinearOn_add {S : Set (∀ i, G i)} {f g : (∀ i, G i) → H} (hf : IsMultilinearOn S f)
    (hg : IsMultilinearOn S g) : IsMultilinearOn S (fun x => f x + g x) := by
  intro i x a b h1 h2 h3
  have := hf i x a b h1 h2 h3
  have := hg i x a b h1 h2 h3
  simp only
  rw [add_add_add_comm, ‹f _ + f _ = f _›, ‹g _ + g _ = g _›]

section Step

variable (S : Finset ι) {κt κl : Type} [Fintype κt] [Fintype κl]
  (tf : κt → (∀ i, G i) → ZMod p) (lf : κl → (∀ i, G i) → ZMod p)
  (ρ : (∀ i, G i) → ZMod p) (ψ : (∀ i, G i) → H)

lemma sext_mem_Dprev (hρ : IsFormOn p S ρ) (htf : ∀ k, IsFormOn p S (tf k)) {Bprev : Set (∀ i, G i)}
    (hB : ∀ x x', (∀ i, i ∉ S → x i = x' i) → x ∈ Bprev → x' ∈ Bprev) {x : ∀ i, G i} (hx : x ∈ Bprev)
    {y : ∀ i : S, G i.1} (hy : y ∈ ZSe S tf lf (sext S x)) (hρy : sliceForm S 0 ρ y = 0) :
    sext S x y ∈ {w | w ∈ Bprev ∧ ρ w = 0 ∧ (∀ k, tf k w = 0) ∧ ∀ j, lf j w = 0} := by
  refine ⟨hB x _ (fun i hi => (sext_of_notMem S x y hi).symm) hx, ?_, fun k => ?_, hy.2⟩
  · rw [← hρy]
    exact hρ.1 _ _ fun i hi => by rw [sext_of_mem S _ _ hi, sext_of_mem S _ _ hi]
  · have := hy.1 k
    rw [← this]
    exact (htf k).1 _ _ fun i hi => by rw [sext_of_mem S _ _ hi, sext_of_mem S _ _ hi]

lemma slice_multilinear (hρ : IsFormOn p S ρ) (htf : ∀ k, IsFormOn p S (tf k)) {Bprev : Set (∀ i, G i)}
    (hB : ∀ x x', (∀ i, i ∉ S → x i = x' i) → x ∈ Bprev → x' ∈ Bprev)
    (hψ : IsMultilinearOn {w | w ∈ Bprev ∧ ρ w = 0 ∧ (∀ k, tf k w = 0) ∧ ∀ j, lf j w = 0} ψ)
    {x : ∀ i, G i} (hx : x ∈ Bprev) :
    IsMultilinearOn (ι := S) (G := fun i : S => G i.1)
      {y | y ∈ ZSe S tf lf (sext S x) ∧ sliceForm S 0 ρ y = 0} (fun y => ψ (sext S x y)) := by
  intro i y a b ha hb hab
  have e : ∀ c : G i.1, sext S x (Function.update y i c) = Function.update (sext S x y) i.1 c :=
    fun c => sext_update_of_mem S x y i.2 c
  have := hψ i.1 (sext S x y) a b
    (by rw [← e]; exact sext_mem_Dprev S tf lf ρ hρ htf hB hx ha.1 ha.2)
    (by rw [← e]; exact sext_mem_Dprev S tf lf ρ hρ htf hB hx hb.1 hb.2)
    (by rw [← e]; exact sext_mem_Dprev S tf lf ρ hρ htf hB hx hab.1 hab.2)
  simpa only [e] using this

end Step

end RestrictedAPInverse.Extension
