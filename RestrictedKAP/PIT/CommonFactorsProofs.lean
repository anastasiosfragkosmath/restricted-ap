module

public import RestrictedKAP.PIT.CommonFactors
public import RestrictedKAP.PIT.TensorEstimates

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.CFProofs
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse

section PRank

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

theorem PRLE_add {α β : (∀ i, G i) → ZMod p} {r₁ r₂ : ℕ}
    (h₁ : PartitionRankLE p α r₁) (h₂ : PartitionRankLE p β r₂) :
    PartitionRankLE p (fun x => α x + β x) (r₁ + r₂) := by
  obtain ⟨s₁, hs₁, I₁, b₁, c₁, hI₁, e₁⟩ := h₁
  obtain ⟨s₂, hs₂, I₂, b₂, c₂, hI₂, e₂⟩ := h₂
  refine ⟨s₁ + s₂, by omega, Fin.append I₁ I₂, Fin.append b₁ b₂, Fin.append c₁ c₂, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hI₁ i
    · simpa using hI₂ i
  · intro x
    rw [Fin.sum_univ_add]
    simp [← e₁ x, ← e₂ x]

/-- A form, as a linear map in one of its coordinates. -/
def formLin [NeZero p] [∀ i, Module (ZMod p) (G i)] {I : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I) (x : ∀ j, G j) : G i →ₗ[ZMod p] ZMod p where
  toFun v := f (Function.update x i v)
  map_add' a b := hf.2 i hi x a b
  map_smul' c a := by simpa using hf.map_update_smul hi x c a

theorem formLin_apply [NeZero p] [∀ i, Module (ZMod p) (G i)] {I : Finset ι}
    {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I) (x : ∀ j, G j) (v : G i) :
    formLin hf hi x v = f (Function.update x i v) := rfl

end PRank

section Exists

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem exists_PRLE (hd : 2 ≤ d) (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α) :
    ∃ r, PartitionRankLE p α r := by
  classical
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  haveI : Module.Finite (ZMod p) (G i0) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (G i0)
  refine ⟨Module.finrank (ZMod p) (G i0), Module.finrank (ZMod p) (G i0), le_rfl,
    fun _ => {i0}, fun k x => b.coord k (x i0), fun k x => α (Function.update x i0 (b k)),
    ?_, ?_⟩
  · intro k
    have hne : ({i0} : Finset (Fin d)).Nonempty := Finset.singleton_nonempty _
    refine ⟨hne, ?_, ?_, ?_⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp [Finset.mem_compl, hi0, Fin.ext_iff]
    · refine ⟨fun x y h => ?_, fun i hi x a c => ?_⟩
      · simp at h; simp [h]
      · simp at hi; subst hi
        simp
    · refine ⟨fun x y h => ?_, fun i hi x a c => ?_⟩
      · have : Function.update x i0 (b k) = Function.update y i0 (b k) := by
          funext j
          by_cases hj : j = i0
          · subst hj; simp
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
            exact h j (by simpa using hj)
        simp only [this]
      · have hne : i ≠ i0 := by simpa using hi
        have := hα.2 i (Finset.mem_univ _) (Function.update x i0 (b k)) a c
        simpa only [Function.update_comm hne] using this
  · intro x
    have hx : x = Function.update x i0 (x i0) := by simp
    have h1 : α x = formLin hα (Finset.mem_univ i0) x (x i0) := by
      rw [formLin_apply]; congr 1
    rw [h1]
    conv_lhs => rw [← b.sum_repr (x i0)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, formLin_apply]
    simp [mul_comm]

theorem prank_spec (hd : 2 ≤ d) (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α) :
    PartitionRankLE p α (prank p α) := by
  classical
  have h := exists_PRLE hd α hα
  unfold prank
  rw [dif_pos h]
  exact Nat.find_spec h

theorem prank_add_le (hd : 2 ≤ d) (α β : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α)
    (hβ : IsFormOn p Finset.univ β) (hαβ : IsFormOn p Finset.univ (fun x => α x + β x)) :
    prank p (fun x => α x + β x) ≤ prank p α + prank p β := by
  classical
  have h := PRLE_add (prank_spec hd α hα) (prank_spec hd β hβ)
  have h' : ∃ r, PartitionRankLE p (fun x => α x + β x) r := ⟨_, h⟩
  unfold prank
  rw [dif_pos h']
  exact Nat.find_min' h' h

theorem PRLE_le_prank (hd : 2 ≤ d) (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α)
    {r : ℕ} (h : PartitionRankLE p α r) : prank p α ≤ r := by
  classical
  have h' : ∃ r, PartitionRankLE p α r := ⟨_, h⟩
  unfold prank
  rw [dif_pos h']
  exact Nat.find_min' h' h

end Exists

/-- **The max-rank form of `Det_d`** (the induction step; for `d = 2` it is proved below as
`detMax_two`): a pencil all of whose members have partition rank `≤ R` has `O_{p,d}(R)` common
proper physical factors. `Det_d` follows from it for every `d` (`det_of_detMax`). -/
def DetMax (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p),
        (∀ a b x, T (a + b) x = T a x + T b x) →
        (∀ a, RestrictedAPInverse.IsFormOn p Finset.univ (T a)) →
        ∀ R : ℕ, (∀ a, prank p (T a) ≤ R) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * R ∧
          (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ RestrictedAPInverse.IsFormOn p (J j) (φ j)) ∧
          ∀ a, InIdealOf p J φ (T a)

/-- `Det_d` (average rank) follows from the max-rank statement: by Markov, at least `2/3` of the
labels have rank `≤ 3 𝔼 pr`, and a set of density `> 1/2` satisfies `S + S = Λ`, so every
label has rank `≤ 6 𝔼 pr` by subadditivity. -/
theorem det_of_detMax (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : 2 ≤ d) (h : DetMax p d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p),
        (∀ a b x, T (a + b) x = T a x + T b x) →
        (∀ a, RestrictedAPInverse.IsFormOn p Finset.univ (T a)) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * 𝔼 a : Λ, (prank p (T a) : ℝ) ∧
          (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ RestrictedAPInverse.IsFormOn p (J j) (φ j)) ∧
          ∀ a, InIdealOf p J φ (T a) := by
  classical
  obtain ⟨C, hC, hmain⟩ := h
  refine ⟨6 * C, by positivity, ?_⟩
  intro G _ _ _ Λ _ _ _ T hadd hform
  set rb : ℝ := 𝔼 a : Λ, (prank p (T a) : ℝ) with hrb
  have hrb0 : 0 ≤ rb := Finset.expect_nonneg fun a _ => Nat.cast_nonneg _
  have hΛ : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ a : Λ, (prank p (T a) : ℝ) = Fintype.card Λ * rb := by
    rw [hrb, Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ]
    field_simp
  -- the bound on all ranks
  have hbound : ∀ c : Λ, (prank p (T c) : ℝ) ≤ 6 * rb := by
    by_cases hrb' : rb = 0
    · intro c
      have h0 : ∀ a, (prank p (T a) : ℝ) = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => (Nat.cast_nonneg _ : (0:ℝ) ≤ prank p (T a)))).1
          (by rw [hsum, hrb']; simp)
        exact fun a => this a (Finset.mem_univ _)
      rw [h0 c, hrb']; simp
    · have hrbpos : 0 < rb := lt_of_le_of_ne hrb0 (Ne.symm hrb')
      set S : Finset Λ := Finset.univ.filter fun a => (prank p (T a) : ℝ) ≤ 3 * rb with hS
      have hbad : ((Finset.univ.filter fun a => ¬ (prank p (T a) : ℝ) ≤ 3 * rb).card : ℝ) *
          (3 * rb) ≤ Fintype.card Λ * rb := by
        rw [← hsum]
        calc ((Finset.univ.filter fun a => ¬ (prank p (T a) : ℝ) ≤ 3 * rb).card : ℝ) * (3 * rb)
            = ∑ a ∈ Finset.univ.filter (fun a => ¬ (prank p (T a) : ℝ) ≤ 3 * rb), (3 * rb) := by
              simp
          _ ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ (prank p (T a) : ℝ) ≤ 3 * rb),
                (prank p (T a) : ℝ) := Finset.sum_le_sum fun a ha => by
              simp only [Finset.mem_filter, not_le] at ha; exact ha.2.le
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun a _ _ => Nat.cast_nonneg _)
      have hcardS : (S.card : ℝ) + ((Finset.univ.filter fun a => ¬ (prank p (T a) : ℝ) ≤ 3 * rb).card : ℝ)
          = Fintype.card Λ := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Λ))
          (fun a => (prank p (T a) : ℝ) ≤ 3 * rb)
        rw [hS]; exact_mod_cast (by simpa using this)
      have hSbig : (Fintype.card Λ : ℝ) < 2 * S.card := by
        have : ((Finset.univ.filter fun a => ¬ (prank p (T a) : ℝ) ≤ 3 * rb).card : ℝ) * 3 ≤ Fintype.card Λ := by
          have := hbad
          nlinarith
        nlinarith
      intro c
      -- S and c - S intersect
      have hcS : ((S.image fun s => c - s).card : ℝ) = S.card := by
        rw [Finset.card_image_of_injective _ (sub_right_injective)]
      have hinter : (S ∩ S.image fun s => c - s).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h1 := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hne)
        have h2 : (S ∪ S.image fun s => c - s).card ≤ Fintype.card Λ := Finset.card_le_univ _
        have h3 : ((S ∪ S.image fun s => c - s).card : ℝ) = S.card + S.card := by
          rw [h1]; push_cast; rw [hcS]
        have : ((S ∪ S.image fun s => c - s).card : ℝ) ≤ Fintype.card Λ := by exact_mod_cast h2
        linarith
      obtain ⟨s1, hs1⟩ := hinter
      obtain ⟨s2, hs2, hs2eq⟩ := Finset.mem_image.1 (Finset.mem_of_mem_inter_right hs1)
      have hs1S := (Finset.mem_filter.1 (Finset.mem_of_mem_inter_left hs1)).2
      have hs2S := (Finset.mem_filter.1 hs2).2
      have hc : c = s2 + s1 := by rw [← hs2eq]; abel
      have heq : T c = fun x => T s2 x + T s1 x := by
        funext x; rw [hc, hadd]
      have := prank_add_le hd (T s2) (T s1) (hform s2) (hform s1) (heq ▸ hform c)
      rw [← heq] at this
      have h' : (prank p (T c) : ℝ) ≤ prank p (T s2) + prank p (T s1) := by exact_mod_cast this
      linarith
  set R : ℕ := ⌊6 * rb⌋₊ with hR
  have hRle : (R : ℝ) ≤ 6 * rb := Nat.floor_le (by positivity)
  have hrk : ∀ a, prank p (T a) ≤ R := fun a => Nat.le_floor (hbound a)
  obtain ⟨m, J, φ, hm, hJ, hI⟩ := hmain G Λ T hadd hform R hrk
  refine ⟨m, J, φ, ?_, hJ, hI⟩
  calc (m : ℝ) ≤ C * R := hm
    _ ≤ C * (6 * rb) := mul_le_mul_of_nonneg_left hRle hC.le
    _ = 6 * C * rb := by ring


/-! ### Arity two -/

section Two

variable {p : ℕ} [Fact p.Prime] {G : Fin 2 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)]

/-- The point of `G 0 × G 1` with prescribed coordinates. -/
def pt (u : G 0) (w : G 1) : ∀ i, G i :=
  Function.update (Function.update (0 : ∀ i, G i) 0 u) 1 w

theorem pt_zero (u : G 0) (w : G 1) : pt u w 0 = u := by
  simp [pt, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

theorem pt_one (u : G 0) (w : G 1) : pt u w 1 = w := by simp [pt]

theorem pt_eta (x : ∀ i, G i) : pt (x 0) (x 1) = x := by
  funext i
  fin_cases i
  · simpa using pt_zero (x 0) (x 1)
  · simpa using pt_one (x 0) (x 1)

theorem pt_comm (u : G 0) (w : G 1) :
    pt u w = Function.update (Function.update (0 : ∀ i, G i) 1 w) 0 u := by
  unfold pt
  rw [Function.update_comm (show (1 : Fin 2) ≠ 0 by decide)]

/-- The bilinear map of a form on `{0,1}`. -/
def bl {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) :
    G 0 →ₗ[ZMod p] G 1 →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (fun u w => f (pt u w))
    (fun u u' w => by
      simp only [pt_comm]
      exact hf.2 0 (Finset.mem_univ _) _ u u')
    (fun c u w => by
      simp only [pt_comm]
      simpa using hf.map_update_smul (Finset.mem_univ (0 : Fin 2)) _ c u)
    (fun u w w' => by
      exact hf.2 1 (Finset.mem_univ _) _ w w')
    (fun c u w => by
      simpa [pt] using hf.map_update_smul (Finset.mem_univ (1 : Fin 2)) _ c w)

theorem bl_apply {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) (u : G 0) (w : G 1) :
    bl hf u w = f (pt u w) := rfl

theorem form_eq_bl {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) (x : ∀ i, G i) :
    f x = bl hf (x 0) (x 1) := by
  rw [bl_apply, pt_eta]

theorem isFormOn_slot (i : Fin 2) (L : G i →ₗ[ZMod p] ZMod p) :
    IsFormOn p {i} (fun x : ∀ i, G i => L (x i)) := by
  refine ⟨fun x y h => ?_, fun j hj x a b => ?_⟩
  · simp [h i (by simp)]
  · simp at hj; subst hj; simp

theorem fin2_cases (J : Finset (Fin 2)) (h1 : J.Nonempty) (h2 : Jᶜ.Nonempty) :
    J = {0} ∨ J = {1} := by
  revert J; decide

theorem compl_zero : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
theorem compl_one : ({1} : Finset (Fin 2))ᶜ = {0} := by decide

theorem bl_rank_le [∀ i, Fintype (G i)] {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p Finset.univ f) {r : ℕ}
    (h : PartitionRankLE p f r) :
    Module.finrank (ZMod p) (LinearMap.range (bl hf)) ≤ r := by
  classical
  obtain ⟨r', hr', J, β, γ, hJ, e⟩ := h
  have key : ∀ j, ∃ (c : G 0 → ZMod p) (g : G 1 →ₗ[ZMod p] ZMod p), ∀ u w,
      β j (pt u w) * γ j (pt u w) = c u * g w := by
    intro j
    obtain ⟨hne, hne', hβ, hγ⟩ := hJ j
    rcases fin2_cases _ hne hne' with h0 | h0
    · rw [h0] at hβ hγ
      rw [compl_zero] at hγ
      refine ⟨fun u => β j (pt u 0), formLin hγ (i := 1) (by simp) 0, fun u w => ?_⟩
      rw [formLin_apply]
      have e1 : β j (pt u w) = β j (pt u 0) :=
        hβ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_zero])
      have e2 : γ j (pt u w) = γ j (Function.update 0 1 w) :=
        hγ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_one])
      rw [e1, e2]
    · rw [h0] at hβ hγ
      rw [compl_one] at hγ
      refine ⟨fun u => γ j (pt u 0), formLin hβ (i := 1) (by simp) 0 , fun u w => ?_⟩
      rw [formLin_apply]
      have e1 : γ j (pt u w) = γ j (pt u 0) :=
        hγ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_zero])
      have e2 : β j (pt u w) = β j (Function.update 0 1 w) :=
        hβ.1 _ _ (fun i hi => by simp at hi; subst hi; simp [pt_one])
      rw [e1, e2, mul_comm]
  choose c g hcg using key
  have hrange : LinearMap.range (bl hf) ≤ Submodule.span (ZMod p) (Set.range g) := by
    rintro _ ⟨u, rfl⟩
    have : bl hf u = ∑ j, c j u • g j := by
      ext w
      rw [bl_apply, e]
      simp [hcg]
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  calc _ ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range g)) :=
        Submodule.finrank_mono hrange
    _ ≤ Fintype.card (Fin r') := finrank_range_le_card g
    _ ≤ r := by simpa using hr'

theorem unary_ideal [∀ i, Fintype (G i)] (A : Submodule (ZMod p) (G 0)) (B : Submodule (ZMod p) (G 1)) :
    ∃ (J : Fin (Module.finrank (ZMod p) (G 0 ⧸ A) + Module.finrank (ZMod p) (G 1 ⧸ B)) → Finset (Fin 2))
      (φ : Fin (Module.finrank (ZMod p) (G 0 ⧸ A) + Module.finrank (ZMod p) (G 1 ⧸ B)) →
        (∀ i, G i) → ZMod p),
      (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ IsFormOn p (J j) (φ j)) ∧
      ∀ f : (∀ i, G i) → ZMod p, ∀ hf : IsFormOn p Finset.univ f,
        (∀ u ∈ A, ∀ w ∈ B, bl hf u w = 0) → InIdealOf p J φ f := by
  classical
  haveI : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective A.mkQ (by simp)
  obtain ⟨σ', hσ'⟩ := LinearMap.exists_rightInverse_of_surjective B.mkQ (by simp)
  have hσ1 : ∀ q, A.mkQ (σ q) = q := fun q => by simpa using congrArg (fun g => g q) hσ
  have hσ1' : ∀ q, B.mkQ (σ' q) = q := fun q => by simpa using congrArg (fun g => g q) hσ'
  set e := Module.finBasis (ZMod p) (G 0 ⧸ A) with he
  set e' := Module.finBasis (ZMod p) (G 1 ⧸ B) with he'
  let ℓ : Fin (Module.finrank (ZMod p) (G 0 ⧸ A)) → G 0 →ₗ[ZMod p] ZMod p :=
    fun i => (e.coord i) ∘ₗ A.mkQ
  let ℓ' : Fin (Module.finrank (ZMod p) (G 1 ⧸ B)) → G 1 →ₗ[ZMod p] ZMod p :=
    fun i => (e'.coord i) ∘ₗ B.mkQ
  let Pr : G 0 →ₗ[ZMod p] G 0 := LinearMap.id - σ ∘ₗ A.mkQ
  let Pr' : G 1 →ₗ[ZMod p] G 1 := LinearMap.id - σ' ∘ₗ B.mkQ
  have hPr : ∀ u, Pr u ∈ A := fun u => by
    rw [← Submodule.ker_mkQ A, LinearMap.mem_ker]
    show A.mkQ (u - σ (A.mkQ u)) = 0
    rw [map_sub, hσ1, sub_self]
  have hPr' : ∀ w, Pr' w ∈ B := fun w => by
    rw [← Submodule.ker_mkQ B, LinearMap.mem_ker]
    show B.mkQ (w - σ' (B.mkQ w)) = 0
    rw [map_sub, hσ1', sub_self]
  have hdec : ∀ u, u = Pr u + ∑ i, ℓ i u • σ (e i) := fun u => by
    have h1 : σ (A.mkQ u) = ∑ i, ℓ i u • σ (e i) := by
      conv_lhs => rw [← e.sum_repr (A.mkQ u)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    rw [← h1]; simp [Pr]
  have hdec' : ∀ w, w = Pr' w + ∑ i, ℓ' i w • σ' (e' i) := fun w => by
    have h1 : σ' (B.mkQ w) = ∑ i, ℓ' i w • σ' (e' i) := by
      conv_lhs => rw [← e'.sum_repr (B.mkQ w)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    rw [← h1]; simp [Pr']
  refine ⟨Fin.append (fun _ => {0}) (fun _ => {1}),
    Fin.append (fun i x => ℓ i (x 0)) (fun k x => ℓ' k (x 1)), ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      refine ⟨Finset.singleton_nonempty _, ?_, isFormOn_slot 0 (ℓ i)⟩
      rw [compl_zero]; exact Finset.singleton_nonempty _
    · simp only [Fin.append_left, Fin.append_right]
      refine ⟨Finset.singleton_nonempty _, ?_, isFormOn_slot 1 (ℓ' k)⟩
      rw [compl_one]; exact Finset.singleton_nonempty _
  · intro f hf hv
    refine ⟨Fin.append (fun i x => bl hf (σ (e i)) (x 1))
      (fun k x => bl hf (Pr (x 0)) (σ' (e' k))), ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun k => ?_) j
      · simp only [Fin.append_left]
        rw [compl_zero]; exact isFormOn_slot 1 (bl hf (σ (e i)))
      · simp only [Fin.append_left, Fin.append_right]
        rw [compl_one]
        exact isFormOn_slot 0 ((bl hf).flip (σ' (e' k)) ∘ₗ Pr)
    · intro x
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [form_eq_bl hf x]
      have h1 : bl hf (Pr (x 0)) (Pr' (x 1)) = 0 := hv _ (hPr _) _ (hPr' _)
      generalize x 0 = u at h1 ⊢
      generalize x 1 = w at h1 ⊢
      have key : bl hf u w = bl hf (Pr u + ∑ i, ℓ i u • σ (e i)) w := by rw [← hdec u]
      have key2 : bl hf (Pr u) w = bl hf (Pr u) (Pr' w + ∑ i, ℓ' i w • σ' (e' i)) := by
        rw [← hdec' w]
      rw [key]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, h1, zero_add] at key2
      rw [key2]
      ring

end Two

theorem pencil_smul {p : ℕ} [Fact p.Prime] {X Λ : Type*} [AddCommGroup Λ] [Module (ZMod p) Λ]
    (T : Λ → X → ZMod p) (hadd : ∀ a b x, T (a + b) x = T a x + T b x) (c : ZMod p) (a : Λ)
    (x : X) : T (c • a) x = c * T a x := by
  have h0 : ∀ y, T 0 y = 0 := fun y => by
    have := hadd 0 0 y
    simp only [add_zero] at this
    exact left_eq_add.1 this
  have hn : ∀ n : ℕ, T (n • a) x = n • T a x := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  have hc : (c.val : ZMod p) • a = c.val • a := Nat.cast_smul_eq_nsmul (ZMod p) c.val a
  rw [← ZMod.natCast_zmod_val c, hc, hn, nsmul_eq_mul]

theorem detMax_two (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : DetMax p 2 := by
  classical
  refine ⟨3, by norm_num, ?_⟩
  intro G _ _ _ Λ _ _ _ T hadd hform R hR
  haveI : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  have hcard : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  have hrank : ∀ a, Module.finrank (ZMod p) (LinearMap.range (bl (hform a))) ≤ R := fun a =>
    (bl_rank_le (hform a) (prank_spec le_rfl _ (hform a))).trans (hR a)
  obtain ⟨A, B, hcost, hvan⟩ := pk_vanish_abs (F := ZMod p) hcard R (L := G 0) (R := G 1)
    (Lab := Λ) (fun a => bl (hform a))
    (by
      intro a x c
      refine ⟨c • a + x, ?_⟩
      ext u w
      simp only [bl_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hadd, pencil_smul T hadd])
    hrank
  obtain ⟨J, φ, hJφ, hI⟩ := unary_ideal A B
  have h1 := Submodule.finrank_quotient_add_finrank A
  have h2 := Submodule.finrank_quotient_add_finrank B
  refine ⟨_, J, φ, ?_, hJφ, fun a => hI _ (hform a) (hvan a)⟩
  have : Module.finrank (ZMod p) (G 0 ⧸ A) + Module.finrank (ZMod p) (G 1 ⧸ B) ≤ 3 * R := by
    omega
  exact_mod_cast this


/-- **Theorem 1.3, `Det_d`, general `d`, conditional on the max-rank form `DetMax p d`.**
Statement identical to `RestrictedKAP.PIT.common_physical_factors_det`. -/
theorem common_physical_factors_det_of_detMax (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hdp : d < p) (h : DetMax p d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p),
        (∀ a b x, T (a + b) x = T a x + T b x) →
        (∀ a, RestrictedAPInverse.IsFormOn p Finset.univ (T a)) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * 𝔼 a : Λ, (prank p (T a) : ℝ) ∧
          (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ RestrictedAPInverse.IsFormOn p (J j) (φ j)) ∧
          ∀ a, InIdealOf p J φ (T a) :=
  det_of_detMax p d hd h

/-- **Theorem 1.3, `Det_d`, at arity `d = 2`** (unconditional): the statement of
`RestrictedKAP.PIT.common_physical_factors_det` with `d := 2`. -/
theorem common_physical_factors_det_two_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin 2 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p),
        (∀ a b x, T (a + b) x = T a x + T b x) →
        (∀ a, RestrictedAPInverse.IsFormOn p Finset.univ (T a)) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin 2)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * 𝔼 a : Λ, (prank p (T a) : ℝ) ∧
          (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ RestrictedAPInverse.IsFormOn p (J j) (φ j)) ∧
          ∀ a, InIdealOf p J φ (T a) :=
  common_physical_factors_det_of_detMax p hp 2 le_rfl hdp (detMax_two p (by omega))

end RestrictedKAP.PIT.CFProofs
