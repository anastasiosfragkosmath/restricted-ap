module

public import RestrictedKAP.PIT.ScalarInduction
public import RestrictedKAP.PIT.ChenYeFinal
public import RestrictedAPInverse.GM.Symmetrize
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import RestrictedAPInverse.Proof.LukaRank.StrongInvThm
public import RestrictedAPInverse.Rank.Coupled

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Symm

open RestrictedAP RestrictedKAP.PIT

section Aux

variable {p m : ℕ} {G : Type*} [AddCommGroup G]

lemma isFormOn_perm (σ : Equiv.Perm (Fin m))
    {I : Finset (Fin m)} {f : (Fin m → G) → ZMod p}
    (hf : RestrictedAPInverse.IsFormOn (G := fun _ : Fin m => G) p I f) :
    RestrictedAPInverse.IsFormOn (G := fun _ : Fin m => G) p (I.map σ.toEmbedding)
      (fun z => f (z ∘ σ)) := by
  refine ⟨fun x y hxy => hf.1 _ _ fun i hi => hxy (σ i) (Finset.mem_map_of_mem _ hi),
    fun i' hi' x a b => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hi'
  have e : ∀ c : G, Function.update x (σ.toEmbedding i) c ∘ σ = Function.update (x ∘ σ) i c := by
    intro c; funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (σ.injective.ne h)]
  show f (_ ∘ σ) = f (_ ∘ σ) + f (_ ∘ σ)
  rw [e, e, e]; exact hf.2 i hi _ a b

lemma prle_perm {α : (Fin m → G) → ZMod p} {r : ℕ} (σ : Equiv.Perm (Fin m))
    (h : RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p α r) :
    RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p (fun z => α (z ∘ σ)) r := by
  obtain ⟨r', hr', I, β, γ, hI, hsum⟩ := h
  refine ⟨r', hr', fun k => (I k).map σ.toEmbedding, fun k z => β k (z ∘ σ),
    fun k z => γ k (z ∘ σ), fun k => ⟨?_, ?_, isFormOn_perm σ (hI k).2.2.1, ?_⟩, fun x => hsum _⟩
  · exact Finset.map_nonempty.2 (hI k).1
  · have : ((I k).map σ.toEmbedding)ᶜ = (I k)ᶜ.map σ.toEmbedding := by
      ext b; simp [Finset.mem_map_equiv]
    rw [this]; exact Finset.map_nonempty.2 (hI k).2.1
  · have : ((I k).map σ.toEmbedding)ᶜ = (I k)ᶜ.map σ.toEmbedding := by
      ext b; simp [Finset.mem_map_equiv]
    rw [this]; exact isFormOn_perm σ (hI k).2.2.2

lemma exists_prle [Fintype G] [Fact p.Prime] (hm : 2 ≤ m) (α : (Fin m → G) → ZMod p)
    (hα : RestrictedAPInverse.IsFormOn (G := fun _ : Fin m => G) p Finset.univ α) :
    ∃ r, RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p α r := by
  classical
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, by omega⟩ with hi1
  have h10 : i1 ≠ i0 := by simp [hi0, hi1, Fin.ext_iff]
  let V : Submodule (ZMod p) ((Fin m → G) → ZMod p) :=
    { carrier := {γ | RestrictedAPInverse.IsFormOn (G := fun _ : Fin m => G) p {i0}ᶜ γ}
      add_mem' := by
        intro a b ha hb
        refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
        · show a x + b x = a y + b y
          rw [ha.1 x y hxy, hb.1 x y hxy]
        · show a _ + b _ = (a _ + b _) + (a _ + b _)
          rw [ha.2 i hi x u v, hb.2 i hi x u v]; ring
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
      smul_mem' := by
        intro c a ha
        refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
        · show c * a x = c * a y
          rw [ha.1 x y hxy]
        · show c * a _ = c * a _ + c * a _
          rw [ha.2 i hi x u v]; ring }
  have hw : ∀ g : G, (fun z : Fin m → G => α (Function.update z i0 g)) ∈ V := by
    intro g
    refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
    · have : Function.update x i0 g = Function.update y i0 g := by
        funext i
        by_cases h : i = i0
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          exact hxy i (by simpa using h)
      show α _ = α _
      rw [this]
    · have hne : i ≠ i0 := by simpa using hi
      have e : ∀ c, Function.update (Function.update x i0 g) i c =
          Function.update (Function.update x i c) i0 g := fun c =>
        Function.update_comm hne.symm _ _ _
      show α _ = α _ + α _
      rw [← e, ← e, ← e]
      exact hα.2 i (Finset.mem_univ _) _ u v
  let wV : G → V := fun g => ⟨_, hw g⟩
  have hadd : ∀ a b, wV (a + b) = wV a + wV b := by
    intro a b
    apply Subtype.ext
    funext z
    show α (Function.update z i0 (a + b)) = α (Function.update z i0 a) + α (Function.update z i0 b)
    exact hα.2 i0 (Finset.mem_univ _) z a b
  let B := Module.finBasis (ZMod p) V
  let c : Fin (Module.finrank (ZMod p) V) → G → ZMod p := fun k g => B.repr (wV g) k
  have hc : ∀ k a b, c k (a + b) = c k a + c k b := by
    intro k a b; simp [c, hadd]
  refine ⟨Module.finrank (ZMod p) V, Module.finrank (ZMod p) V, le_rfl, fun _ => {i0}, fun k z => c k (z i0),
    fun k z => (B k : (Fin m → G) → ZMod p) z, fun k => ⟨⟨i0, Finset.mem_singleton_self _⟩,
    ⟨i1, by simpa using h10⟩, ?_, (B k).2⟩, fun z => ?_⟩
  · refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
    · simp [hxy i0 (Finset.mem_singleton_self _)]
    · obtain rfl : i = i0 := Finset.mem_singleton.1 hi
      simp [hc]
  · have h1 : α z = (wV (z i0) : (Fin m → G) → ZMod p) z := by
      show α z = α (Function.update z i0 (z i0))
      rw [Function.update_eq_self]
    rw [h1]
    have h2 := congrArg (fun v : V => (v : (Fin m → G) → ZMod p) z) (B.sum_repr (wV (z i0))).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [h2]


lemma prle_mrank [Fintype G] {α : (Fin m → G) → ZMod p}
    (h : ∃ r, RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p α r) :
    RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p α (mrank p m α) := by
  classical
  unfold mrank prank
  rw [dif_pos h]
  exact Nat.find_spec h

lemma mrank_le [Fintype G] {α : (Fin m → G) → ZMod p} {r : ℕ}
    (h : RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p α r) :
    mrank p m α ≤ r := by
  classical
  unfold mrank prank
  rw [dif_pos ⟨r, h⟩]
  exact Nat.find_min' _ h

lemma isMForm_sub {A B : (Fin m → G) → ZMod p} (hA : IsMForm p m A) (hB : IsMForm p m B) :
    IsMForm p m (fun z => A z - B z) := by
  refine ⟨fun x y hxy => ?_, fun i hi x a b => ?_⟩
  · have : x = y := funext fun i => hxy i (Finset.mem_univ _)
    rw [this]
  · show A _ - B _ = (A _ - B _) + (A _ - B _)
    rw [hA.2 i hi x a b, hB.2 i hi x a b]; ring

lemma isMForm_perm {A : (Fin m → G) → ZMod p} (hA : IsMForm p m A) (σ : Equiv.Perm (Fin m)) :
    IsMForm p m (fun z => A (z ∘ σ)) := by
  have := isFormOn_perm σ hA
  rwa [Finset.map_univ_equiv] at this

lemma sub_symm [Fact p.Prime] (hm : (m.factorial : ZMod p) ≠ 0) (F P : (Fin m → G) → ZMod p) (w : Fin m → G) :
    F w - symmForm p m P w =
      ((m.factorial : ZMod p))⁻¹ * ∑ σ : Equiv.Perm (Fin m), (F w - permForm σ P w) := by
  simp only [symmForm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma factorial_ne_zero_zmod [Fact p.Prime] (hmp : m < p) : (m.factorial : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd ((Nat.Prime.dvd_factorial (Fact.out : Nat.Prime p)).1 h) (by omega)

inductive SwapLen {m : ℕ} : Equiv.Perm (Fin m) → ℕ → Prop
  | one : SwapLen 1 0
  | step {σ : Equiv.Perm (Fin m)} {k : ℕ} {a b : Fin m} :
      SwapLen σ k → a ≠ b → SwapLen (σ * Equiv.swap a b) (k + 1)

lemma exists_swapLen (σ : Equiv.Perm (Fin m)) : ∃ k, SwapLen σ k :=
  Equiv.Perm.swap_induction_on' σ ⟨0, SwapLen.one⟩
    (fun _ _ _ hab ⟨k, hk⟩ => ⟨k + 1, hk.step hab⟩)

lemma prle_swapLen [Fintype G] {M : (Fin m → G) → ZMod p} {N : ℕ}
    (hsw : ∀ a b : Fin m, a ≠ b → RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p
      (fun w => M w - M (w ∘ Equiv.swap a b)) N)
    {σ : Equiv.Perm (Fin m)} {k : ℕ} (h : SwapLen σ k) :
    RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin m => G) p
      (fun w => M w - M (w ∘ σ)) (k * N) := by
  induction h with
  | one =>
    rw [Nat.zero_mul, RestrictedAPInverse.partitionRankLE_zero_iff]
    intro w; simp
  | @step σ k a b _ hab ih =>
    have h2 := prle_perm σ (hsw a b hab)
    have h3 := RestrictedAPInverse.GM.partitionRankLE_add ih h2
    rw [Nat.succ_mul]
    convert h3 using 1
    funext w
    show M w - M ((w ∘ ⇑σ) ∘ ⇑(Equiv.swap a b)) = _
    ring

end Aux

variable {G : Type*} [AddCommGroup G]

theorem prank_symmForm [Fintype G] (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 ≤ j) (hjp : j < p)
    (T P : (Fin j → G) → ZMod p) (hT : IsMForm p j T) (hP : IsMForm p j P)
    (hsym : ∀ (σ : Equiv.Perm (Fin j)) z, T (z ∘ σ) = T z) (r : ℕ)
    (hr : mrank p j (fun z => T z - P z) ≤ r) :
    mrank p j (fun z => T z - symmForm p j P z) ≤ j.factorial * r := by
  have hN := factorial_ne_zero_zmod (p := p) hjp
  have hD := isMForm_sub hT hP
  have h1 := (prle_mrank (exists_prle hj _ hD)).mono hr
  have h2 := RestrictedAPInverse.GM.partitionRankLE_sum Finset.univ
    (fun (σ : Equiv.Perm (Fin j)) z => (fun z => T z - P z) (z ∘ σ)) (fun _ => r)
    (fun σ _ => prle_perm σ h1)
  have h3 := RestrictedAPInverse.GM.partitionRankLE_smul ((j.factorial : ZMod p)⁻¹) h2
  have e : (fun z => T z - symmForm p j P z) = fun z =>
      (j.factorial : ZMod p)⁻¹ * ∑ σ : Equiv.Perm (Fin j), (fun z => T z - P z) (z ∘ σ) := by
    funext z
    rw [sub_symm hN T P z]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [permForm, hsym σ z]
  refine mrank_le ?_
  rw [e]
  convert h3 using 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

theorem prank_sub_symmForm (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 2 ≤ m) (hmp : m < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
        (M : (Fin m → G) → ZMod p), IsMForm p m M →
        ∀ η : ℝ, 0 < η → η ≤ 1 →
          (∀ a b : Fin m, a ≠ b → η ≤ (RestrictedAPInverse.bias (G := fun _ : Fin m => G) p
            (fun w => M w - M (w ∘ Equiv.swap a b))).re) →
          (mrank p m (fun w => M w - symmForm p m M w) : ℝ) ≤ C * Real.logb p (1 / η) := by
  classical
  have hN := factorial_ne_zero_zmod (p := p) hmp
  obtain ⟨C0, hC0, hCY⟩ := chen_ye m hm
  choose k hk using fun σ : Equiv.Perm (Fin m) => exists_swapLen σ
  set K := Finset.univ.sup k with hK
  refine ⟨(m.factorial : ℝ) * ((K : ℝ) + 1) * C0, by positivity, ?_⟩
  intro G _ _ _ M hM η hη hη1 hbias
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  set L := Real.logb p (1 / η) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg hp1 (by rw [le_div_iff₀ hη]; linarith)
  set N := ⌊C0 * L⌋₊ with hNdef
  have hNle : (N : ℝ) ≤ C0 * L := Nat.floor_le (by positivity)
  have hsw : ∀ a b : Fin m, a ≠ b → RestrictedAPInverse.PartitionRankLE
      (G := fun _ : Fin m => G) p (fun w => M w - M (w ∘ Equiv.swap a b)) N := by
    intro a b hab
    have hD := isMForm_sub hM (isMForm_perm hM (Equiv.swap a b))
    have h1 := prle_mrank (exists_prle hm _ hD)
    refine h1.mono ?_
    have hcy := (hCY p (fun _ : Fin m => G) (fun w => M w - M (w ∘ Equiv.swap a b)) hD).2
    have hb := hbias a b hab
    have hpos : 0 < (RestrictedAPInverse.bias (G := fun _ : Fin m => G) p
            (fun w => M w - M (w ∘ Equiv.swap a b))).re := lt_of_lt_of_le hη hb
    have har : RestrictedAPInverse.arank (G := fun _ : Fin m => G) p
        (fun w => M w - M (w ∘ Equiv.swap a b)) ≤ L := by
      unfold RestrictedAPInverse.arank
      rw [hL, one_div, Real.logb_inv, neg_le_neg_iff]
      exact Real.logb_le_logb_of_le hp1 hη hb
    refine Nat.le_floor ?_
    exact hcy.trans (mul_le_mul_of_nonneg_left har hC0.le)
  have hrank : ∀ σ : Equiv.Perm (Fin m), RestrictedAPInverse.PartitionRankLE
      (G := fun _ : Fin m => G) p (fun w => M w - M (w ∘ σ)) (K * N) := fun σ =>
    (prle_swapLen hsw (hk σ)).mono (Nat.mul_le_mul_right _ (Finset.le_sup (f := k) (Finset.mem_univ σ)))
  have h2 := RestrictedAPInverse.GM.partitionRankLE_sum Finset.univ
    (fun (σ : Equiv.Perm (Fin m)) w => M w - M (w ∘ σ)) (fun _ => K * N) (fun σ _ => hrank σ)
  have h3 := RestrictedAPInverse.GM.partitionRankLE_smul ((m.factorial : ZMod p)⁻¹) h2
  have e : (fun w => M w - symmForm p m M w) = fun w =>
      (m.factorial : ZMod p)⁻¹ * ∑ σ : Equiv.Perm (Fin m), (M w - M (w ∘ σ)) := by
    funext w
    exact sub_symm hN M M w
  have h4 : mrank p m (fun w => M w - symmForm p m M w) ≤ m.factorial * (K * N) := by
    refine mrank_le ?_
    rw [e]
    convert h3 using 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have h5 : (mrank p m (fun w => M w - symmForm p m M w) : ℝ) ≤ m.factorial * (K * N) := by
    exact_mod_cast h4
  calc _ ≤ (m.factorial : ℝ) * (K * N) := h5
    _ ≤ (m.factorial : ℝ) * (K * (C0 * L)) := by gcongr
    _ ≤ (m.factorial : ℝ) * ((K + 1) * C0) * L := by
        have : 0 ≤ (m.factorial : ℝ) * (C0 * L) := by positivity
        nlinarith
    _ = _ := by ring

end RestrictedKAP.PIT.Symm
