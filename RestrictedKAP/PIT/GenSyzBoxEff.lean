module

public import RestrictedKAP.PIT.GenSyzBoxCoef

/-!
# The syzygy bound on a box, part 2: the effective slots of a pattern

[U] = `halving_UH.tex`, §3.1 and the step of the proof of Theorem 3.1.  No `sorry`.

* `SyzBox.OSAt p ι L C`, `SyzBox.OSStmt p d` : **[R, Lemma 3.3]** (one-sided presentation with a
  generator-free slot) in the internal language, for unary-free lists on the whole spaces, on a
  slot type `ι` (`OSStmt p d`: on every slot type with `2 ≤ |ι| < d`, common constants).
  A hypothesis, not proved here.
* `SyzBox.BPAt p ι L C` : **[H, Proposition 4.2]** (bounded presentation) in the same language.
  A hypothesis, not proved here.
* `ES Q R`, `EG` : the effective slots of a pattern `Q` (virtual slots `v_A`, `A ∈ Q`, with spaces
  `κ → 𝔽_p`, and the unused slots `R`), `Phi`, `Psi` : the two changes of slots.
* `SyzBox.EffLE` : effective rank of a family indexed by the selections with pattern `Q`.
* `SyzBox.eff_os` : the one-sided presentation on the effective slots, in coordinates.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert

/-- **[R, Lemma 3.3]** (one-sided presentation with a generator-free slot `j'`), internal
language, unary-free lists on the whole spaces: if the list has slopes `≥ L` and `X ∈ (𝔏)_{[m]}`
has `pr X ≤ e`, then `X = ∑_{b < n} γ_b Γ_b`, `n ≤ C e`, `γ_b ∈ (𝔏)_{D_b}`, `Γ_b` a form on
`D_b^c`, `∅ ≠ D_b ⊊ [m]`. -/
def OSAt (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (L C : ℝ) : Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (j' : ι) (X : (∀ i, G i) → ZMod p) (e : ℕ),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, 2 ≤ (J k).card ∧ j' ∉ J k) →
    (∀ A : Finset ι, 2 ≤ A.card → Slope J g S A (tb p G) L) →
    X ∈ Idl J g S Finset.univ (tb p G) → PartitionRankLE p X e →
    ∃ (n : ℕ) (D : Fin n → Finset ι) (γ Γ : Fin n → (∀ i, G i) → ZMod p),
      (n : ℝ) ≤ C * e ∧
      (∀ b, (D b).Nonempty ∧ (D b)ᶜ.Nonempty ∧ γ b ∈ Idl J g S (D b) (tb p G) ∧
        IsFormOn p (D b)ᶜ (Γ b)) ∧
      ∀ x, X x = ∑ b, γ b x * Γ b x

/-- **[R, Lemma 3.3] on fewer than `d` slots**, with common constants. -/
def OSStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    2 ≤ Fintype.card ι → Fintype.card ι < d → OSAt p ι L C

/-- **[H, Proposition 4.2]** (bounded presentation), internal language, unary-free proper lists
on the whole spaces. -/
def BPAt (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (L C : ℝ) : Prop :=
  ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ)
    (X : (∀ i, G i) → ZMod p) (e : ℕ),
    (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, 2 ≤ (J k).card ∧ (J k)ᶜ.Nonempty) →
    (∀ A : Finset ι, 2 ≤ A.card → Slope J g S A (tb p G) L) →
    X ∈ Idl J g S Finset.univ (tb p G) → PartitionRankLE p X e →
    ∃ (n : ℕ) (D : Fin n → Finset ι) (γ Γ : Fin n → (∀ i, G i) → ZMod p),
      (n : ℝ) ≤ C * e ∧
      (∀ b, (D b).Nonempty ∧ (D b)ᶜ.Nonempty ∧ γ b ∈ Idl J g S (D b) (tb p G) ∧
        IsFormOn p (D b)ᶜ (Γ b)) ∧
      ∀ x, X x = ∑ b, γ b x * Γ b x

/-- **[H, Proposition 4.2] at arity `d`**. -/
def BPStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ BPAt p (Fin d) L C

/-! ### The effective slots -/

/-- The effective slots of the pattern `Q` with unused slots `R`. -/
abbrev ES {d : ℕ} (Q : Finset (Finset (Fin d))) (R : Finset (Fin d)) : Type :=
  {A // A ∈ Q} ⊕ {i // i ∈ R}

/-- The spaces of the effective slots. -/
@[reducible] def EG (p : ℕ) {d : ℕ} (G : Fin d → Type) (κ : Type) (Q : Finset (Finset (Fin d)))
    (R : Finset (Fin d)) : ES Q R → Type
  | Sum.inl _ => κ → ZMod p
  | Sum.inr i => G i.1

section Inst

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {κ : Type} {Q : Finset (Finset (Fin d))} {R : Finset (Fin d)}

instance egACG (i' : ES Q R) : AddCommGroup (EG p G κ Q R i') :=
  match i' with
  | Sum.inl _ => inferInstanceAs (AddCommGroup (κ → ZMod p))
  | Sum.inr i => inferInstanceAs (AddCommGroup (G i.1))

instance egMod (i' : ES Q R) : Module (ZMod p) (EG p G κ Q R i') :=
  match i' with
  | Sum.inl _ => inferInstanceAs (Module (ZMod p) (κ → ZMod p))
  | Sum.inr i => inferInstanceAs (Module (ZMod p) (G i.1))

instance egFin [Fintype κ] [DecidableEq κ] [∀ i, Fintype (G i)] (i' : ES Q R) :
    Fintype (EG p G κ Q R i') :=
  match i' with
  | Sum.inl _ => inferInstanceAs (Fintype (κ → ZMod p))
  | Sum.inr i => inferInstanceAs (Fintype (G i.1))

end Inst

section Slots

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {κ : Type} [DecidableEq κ]
  {Q : Finset (Finset (Fin d))} {R : Finset (Fin d)} {J : κ → Finset (Fin d)}

open Classical in
/-- The real slots `D ⊆ R` as effective slots. -/
def upS (Q : Finset (Finset (Fin d))) (R : Finset (Fin d)) (D : Finset (Fin d)) :
    Finset (ES Q R) :=
  Finset.univ.filter (fun i' => ∃ i : {i // i ∈ R}, i' = Sum.inr i ∧ i.1 ∈ D)

open Classical in
/-- The virtual slots of `Q₁ ⊆ Q`. -/
def vS (Q : Finset (Finset (Fin d))) (R : Finset (Fin d)) (Q₁ : Finset (Finset (Fin d))) :
    Finset (ES Q R) :=
  Finset.univ.filter (fun i' => ∃ A : {A // A ∈ Q}, i' = Sum.inl A ∧ A.1 ∈ Q₁)

open Classical in
/-- The real slots of a set of effective slots. -/
def dnS (D' : Finset (ES Q R)) : Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ h : i ∈ R, Sum.inr ⟨i, h⟩ ∈ D')

open Classical in
/-- The virtual slots of a set of effective slots, as a subset of `Q`. -/
def dnQ (D' : Finset (ES Q R)) : Finset (Finset (Fin d)) :=
  Q.filter (fun A => ∃ h : A ∈ Q, Sum.inl ⟨A, h⟩ ∈ D')

theorem mem_upS_inr {D : Finset (Fin d)} {i : {i // i ∈ R}} :
    (Sum.inr i : ES Q R) ∈ upS Q R D ↔ i.1 ∈ D := by
  simp [upS]

theorem not_mem_upS_inl {D : Finset (Fin d)} (A : {A // A ∈ Q}) :
    (Sum.inl A : ES Q R) ∉ upS Q R D := by
  simp [upS]

theorem mem_vS_inl {Q₁ : Finset (Finset (Fin d))} {A : {A // A ∈ Q}} :
    (Sum.inl A : ES Q R) ∈ vS Q R Q₁ ↔ A.1 ∈ Q₁ := by
  simp [vS]

theorem not_mem_vS_inr {Q₁ : Finset (Finset (Fin d))} (i : {i // i ∈ R}) :
    (Sum.inr i : ES Q R) ∉ vS Q R Q₁ := by
  simp [vS]

theorem mem_dnS {D' : Finset (ES Q R)} {i : Fin d} :
    i ∈ dnS D' ↔ ∃ h : i ∈ R, Sum.inr ⟨i, h⟩ ∈ D' := by
  simp [dnS]

theorem mem_dnQ {D' : Finset (ES Q R)} {A : Finset (Fin d)} :
    A ∈ dnQ D' ↔ ∃ h : A ∈ Q, Sum.inl ⟨A, h⟩ ∈ D' := by
  unfold dnQ
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem dnS_sub (D' : Finset (ES Q R)) : dnS D' ⊆ R := fun i hi => (mem_dnS.1 hi).1

theorem dnQ_sub (D' : Finset (ES Q R)) : dnQ D' ⊆ Q := fun A hA => (mem_dnQ.1 hA).1

theorem dnS_upS {D : Finset (Fin d)} (hD : D ⊆ R) : dnS (upS Q R D) = D := by
  ext i
  rw [mem_dnS]
  constructor
  · rintro ⟨h, hi⟩
    exact mem_upS_inr.1 hi
  · intro hi
    exact ⟨hD hi, mem_upS_inr.2 hi⟩

theorem dnS_sdiff (D₁ D₂ : Finset (ES Q R)) : dnS (D₁ \ D₂) = dnS D₁ \ dnS D₂ := by
  ext i
  simp only [mem_dnS, Finset.mem_sdiff]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨⟨h, h1⟩, fun ⟨_, h3⟩ => h2 h3⟩
  · rintro ⟨⟨h, h1⟩, h2⟩
    exact ⟨h, h1, fun h3 => h2 ⟨h, h3⟩⟩

theorem dnS_compl (D' : Finset (ES Q R)) : dnS D'ᶜ = R \ dnS D' := by
  ext i
  simp only [mem_dnS, Finset.mem_sdiff, Finset.mem_compl]
  constructor
  · rintro ⟨h, h1⟩
    exact ⟨h, fun ⟨_, h3⟩ => h1 h3⟩
  · rintro ⟨h, h2⟩
    exact ⟨h, fun h3 => h2 ⟨h, h3⟩⟩

theorem upS_sub_iff {D : Finset (Fin d)} (hD : D ⊆ R) (D' : Finset (ES Q R)) :
    upS Q R D ⊆ D' ↔ D ⊆ dnS D' := by
  constructor
  · intro h i hi
    exact mem_dnS.2 ⟨hD hi, h (mem_upS_inr.2 hi)⟩
  · intro h i' hi'
    cases i' with
    | inl A => exact absurd hi' (not_mem_upS_inl A)
    | inr i =>
      obtain ⟨_, h2⟩ := mem_dnS.1 (h (mem_upS_inr.1 hi'))
      exact h2

/-- The point of the effective slots attached to a set `τ` of generators and a point `x`:
in the virtual slot `v_A` the indicator of the generators of `τ` with support `A`. -/
def Phi (p : ℕ) {G : Fin d → Type} (Q : Finset (Finset (Fin d))) (R : Finset (Fin d))
    (J : κ → Finset (Fin d)) (τ : Finset κ) (x : ∀ i, G i) : ∀ i', EG p G κ Q R i'
  | Sum.inl A => fun k => if k ∈ τ ∧ J k = A.1 then 1 else 0
  | Sum.inr i => x i.1

/-- The real point of a point on the effective slots (zero off `R`). -/
def Psi (x' : ∀ i', EG p G κ Q R i') : ∀ i, G i :=
  fun i => if h : i ∈ R then x' (Sum.inr ⟨i, h⟩) else 0

/-- The coordinate vector of a point in the virtual slot `v_A` (zero if `A ∉ Q`). -/
def VV (x' : ∀ i', EG p G κ Q R i') (A : Finset (Fin d)) : κ → ZMod p :=
  if h : A ∈ Q then x' (Sum.inl ⟨A, h⟩) else 0

theorem Psi_Phi (τ : Finset κ) (x : ∀ i, G i) {i : Fin d} (hi : i ∈ R) :
    Psi (Phi p Q R J τ x) i = x i := by
  unfold Psi
  rw [dif_pos hi]
  rfl

theorem form_Psi_Phi {D : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p D f)
    (hD : D ⊆ R) (τ : Finset κ) (x : ∀ i, G i) : f (Psi (Phi p Q R J τ x)) = f x :=
  hf.1 _ _ fun i hi => Psi_Phi τ x (hD hi)

/-- A form on effective slots, at the points `Phi τ x`, is a form on the real slots. -/
theorem fo_down {D' : Finset (ES Q R)} {F : (∀ i', EG p G κ Q R i') → ZMod p}
    (hF : IsFormOn p D' F) (τ : Finset κ) :
    IsFormOn p (dnS D') (fun x => F (Phi p Q R J τ x)) := by
  refine ⟨fun x y h => hF.1 _ _ fun i' hi' => ?_, fun i hi x a b => ?_⟩
  · cases i' with
    | inl A => rfl
    | inr i => exact h i.1 (mem_dnS.2 ⟨i.2, hi'⟩)
  · obtain ⟨hR, hD⟩ := mem_dnS.1 hi
    have e : ∀ c : G i, Phi p Q R J τ (Function.update x i c) =
        Function.update (Phi p Q R J τ x) (Sum.inr ⟨i, hR⟩) c := by
      intro c
      funext i'
      cases i' with
      | inl A =>
        rw [Function.update_of_ne (by simp)]
        rfl
      | inr j =>
        by_cases hj : j = ⟨i, hR⟩
        · subst hj
          rw [Function.update_self]
          show Function.update x i c i = c
          rw [Function.update_self]
        · rw [Function.update_of_ne (by simpa using hj)]
          show Function.update x i c j.1 = x j.1
          rw [Function.update_of_ne]
          intro h
          exact hj (Subtype.ext h)
    beta_reduce
    rw [e, e, e]
    exact hF.2 _ hD _ a b

/-- A form on real slots `D ⊆ R` is a form on the effective slots. -/
theorem fo_up {D : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p D f)
    (hD : D ⊆ R) :
    IsFormOn p (upS Q R D) (fun x' : (∀ i', EG p G κ Q R i') => f (Psi x')) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i' hi' x a b => ?_⟩
  · have hR := hD hi
    unfold Psi
    rw [dif_pos hR, dif_pos hR]
    exact h _ (mem_upS_inr.2 hi)
  · cases i' with
    | inl A => exact absurd hi' (not_mem_upS_inl A)
    | inr j =>
      have hj : j.1 ∈ D := mem_upS_inr.1 hi'
      have e : ∀ c : G j.1, Psi (Function.update x (Sum.inr j) c) =
          Function.update (Psi x) j.1 c := by
        intro c
        funext i
        by_cases hi : i = j.1
        · subst hi
          rw [Function.update_self]
          unfold Psi
          rw [dif_pos j.2]
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne hi]
          unfold Psi
          by_cases hR : i ∈ R
          · rw [dif_pos hR, dif_pos hR, Function.update_of_ne]
            intro h
            exact hi (congrArg Subtype.val (Sum.inr_injective h))
          · rw [dif_neg hR, dif_neg hR]
      beta_reduce
      rw [e, e, e]
      exact hf.2 _ hj _ a b

/-- The monomial of a selection in the virtual slots. -/
def mon (J : κ → Finset (Fin d)) (σ : Finset κ) (x' : ∀ i', EG p G κ Q R i') : ZMod p :=
  ∏ k ∈ σ, VV x' (J k) k

theorem fo_mon {σ : Finset κ} {Q₁ : Finset (Finset (Fin d))} (hinj : Set.InjOn J (σ : Set κ))
    (himg : σ.image J = Q₁) (hQ₁ : Q₁ ⊆ Q) :
    IsFormOn p (vS Q R Q₁) (mon (p := p) (G := G) (Q := Q) (R := R) J σ) := by
  have hJQ : ∀ k ∈ σ, J k ∈ Q := fun k hk => hQ₁ (himg ▸ Finset.mem_image_of_mem J hk)
  refine ⟨fun x y h => ?_, fun i' hi' x a b => ?_⟩
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : J k ∈ Q₁ := himg ▸ Finset.mem_image_of_mem J hk
    unfold VV
    rw [dif_pos (hQ₁ hk1), dif_pos (hQ₁ hk1)]
    rw [h _ (mem_vS_inl.2 hk1)]
  · cases i' with
    | inr i => exact absurd hi' (not_mem_vS_inr i)
    | inl A =>
      have hA : A.1 ∈ Q₁ := mem_vS_inl.1 hi'
      rw [← himg] at hA
      obtain ⟨k₀, hk₀, hk₀A⟩ := Finset.mem_image.1 hA
      have hAe : (⟨J k₀, hJQ k₀ hk₀⟩ : {A // A ∈ Q}) = A := Subtype.ext hk₀A
      have key : ∀ c : EG p G κ Q R (Sum.inl A),
          mon J σ (Function.update x (Sum.inl A) c) =
            (show κ → ZMod p from c) k₀ * ∏ k ∈ σ.erase k₀, VV x (J k) k := by
        intro c
        unfold mon
        rw [← Finset.mul_prod_erase σ _ hk₀]
        congr 1
        · unfold VV
          rw [dif_pos (hJQ k₀ hk₀), hAe, Function.update_self]
        · refine Finset.prod_congr rfl fun k hk => ?_
          obtain ⟨hne, hkσ⟩ := Finset.mem_erase.1 hk
          unfold VV
          rw [dif_pos (hJQ k hkσ), dif_pos (hJQ k hkσ), Function.update_of_ne]
          intro h
          have h1 : J k = A.1 := congrArg Subtype.val (Sum.inl_injective h)
          exact hne (hinj hkσ hk₀ (h1.trans hk₀A.symm))
      rw [key, key, key]
      show ((show κ → ZMod p from a) k₀ + (show κ → ZMod p from b) k₀) * _ = _
      ring

theorem mon_Phi {σ' : Finset κ} (hσ' : ∀ k ∈ σ', J k ∈ Q) (τ : Finset κ) (x : ∀ i, G i) :
    mon J σ' (Phi p Q R J τ x) = if σ' ⊆ τ then 1 else 0 := by
  unfold mon
  have h1 : ∀ k ∈ σ', VV (Phi p Q R J τ x) (J k) k = if k ∈ τ then 1 else 0 := by
    intro k hk
    unfold VV
    rw [dif_pos (hσ' k hk)]
    show (if k ∈ τ ∧ J k = J k then (1 : ZMod p) else 0) = _
    simp
  rw [Finset.prod_congr rfl h1, Finset.prod_ite_zero]
  simp [Finset.subset_iff]

/-- Two points `Phi τ x`, `Phi τ' x` agree on `D'` if `τ`, `τ'` have the same generators with
support in the virtual slots of `D'`. -/
theorem Phi_agree {D' : Finset (ES Q R)} {F : (∀ i', EG p G κ Q R i') → ZMod p}
    (hF : IsFormOn p D' F) {τ τ' : Finset κ}
    (h : ∀ A (hA : A ∈ Q), (Sum.inl ⟨A, hA⟩ : ES Q R) ∈ D' →
      ∀ k, (k ∈ τ ∧ J k = A) ↔ (k ∈ τ' ∧ J k = A)) (x : ∀ i, G i) :
    F (Phi p Q R J τ x) = F (Phi p Q R J τ' x) := by
  refine hF.1 _ _ fun i' hi' => ?_
  cases i' with
  | inr i => rfl
  | inl A =>
    funext k
    show (if k ∈ τ ∧ J k = A.1 then (1 : ZMod p) else 0) = if k ∈ τ' ∧ J k = A.1 then 1 else 0
    rw [if_congr (h A.1 A.2 hi' k) rfl rfl]

end Slots

end RestrictedKAP.PIT.Gen.SyzBox
