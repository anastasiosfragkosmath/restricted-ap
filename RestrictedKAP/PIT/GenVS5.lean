module

public import RestrictedKAP.PIT.GenVS4

/-!
# The order induction of [R, Theorem 5.1]: selections of the next order (Step 5)

Reference: [R] = `thm14_reinsertion.tex`, proof of Theorem 5.1, Step 5; the bookkeeping is that
of `GenSyzBoxStep.lean` (`claim_step`), for lists with unaries and with the generators of `H`
left out.

* `sels_reindex` : the pairs (selection `σ` of order `ℓ`, generator `l ∈ s` with support in the
  unused slots) are the pairs (selection `σ'` of order `ℓ + 1`, `l ∈ σ'`).
* `rhs_step` : from the one-sided presentations of the patterns of order `ℓ` (in coordinates),
  the coefficients `T σ l` of the generators, and the effective rank of the new right-hand
  sides `S_{Q'}`, `|Q'| = ℓ + 1` ([R, Step 5]).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section Step

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p} {s : Finset κ}

theorem gRest_insert {σ : Finset κ} {l : κ} (hl : l ∉ σ) :
    gRest J (insert l σ) = gRest J σ \ J l := by
  have := gRest_erase (J := J) (Finset.mem_insert_self l σ)
  rw [Finset.erase_insert hl] at this
  exact this.symm

/-- Reindexing: (selection of order `ℓ`, one more generator) ↔ (selection of order `ℓ + 1`, one
of its members). -/
theorem sels_reindex (hne : ∀ k, (J k).Nonempty) (ℓ : ℕ) (K : Finset (Fin d))
    (U : Finset κ → κ → ZMod p) (gx : κ → ZMod p) :
    ∑ σ ∈ (sels J s ℓ).filter (fun σ => K ⊆ gRest J σ),
        ∑ l ∈ s.filter (fun l => J l ⊆ gRest J σ \ K), (∏ k ∈ σ, gx k) * (gx l * U σ l) =
      ∑ σ' ∈ (sels J s (ℓ + 1)).filter (fun σ' => K ⊆ gRest J σ'),
        ∑ l ∈ σ', (∏ k ∈ σ', gx k) * U (σ'.erase l) l := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun y => ⟨insert y.2 y.1, y.2⟩) (fun y => ⟨y.1.erase y.2, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, l⟩ hy
    obtain ⟨h1, h3⟩ := Finset.mem_sigma.1 hy
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    obtain ⟨hl, hJ⟩ := Finset.mem_filter.1 h3
    have hins := sels_insert hne h1a hl (hJ.trans Finset.sdiff_subset)
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hins.2, ?_⟩, Finset.mem_insert_self _ _⟩
    show K ⊆ gRest J (insert l σ)
    rw [gRest_insert hins.1]
    intro i hi
    exact Finset.mem_sdiff.2 ⟨h1b hi, fun hil => (Finset.mem_sdiff.1 (hJ hil)).2 hi⟩
  · rintro ⟨σ', k⟩ hy
    obtain ⟨h1, hk⟩ := Finset.mem_sigma.1 hy
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    have hk' : k ∈ σ' := hk
    have h3 := sels_erase h1a hk'
    have hKsub : K ⊆ gRest J (σ'.erase k) \ J k := by
      rw [gRest_erase hk']
      exact h1b
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨h3.1, hKsub.trans Finset.sdiff_subset⟩,
      Finset.mem_filter.2 ⟨h3.2.1, fun i hi => ?_⟩⟩
    exact Finset.mem_sdiff.2 ⟨h3.2.2 hi, fun hiK => (Finset.mem_sdiff.1 (hKsub hiK)).2 hi⟩
  · rintro ⟨σ, l⟩ hy
    obtain ⟨h1, h3⟩ := Finset.mem_sigma.1 hy
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    obtain ⟨hl, hJ⟩ := Finset.mem_filter.1 h3
    have hnot := (sels_insert hne h1a hl (hJ.trans Finset.sdiff_subset)).1
    simp [Finset.erase_insert hnot]
  · rintro ⟨σ', k⟩ hy
    obtain ⟨h1, hk⟩ := Finset.mem_sigma.1 hy
    have hk' : k ∈ σ' := hk
    simp [Finset.insert_erase hk']
  · rintro ⟨σ, l⟩ hy
    obtain ⟨h1, h3⟩ := Finset.mem_sigma.1 hy
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    obtain ⟨hl, hJ⟩ := Finset.mem_filter.1 h3
    have hnot := (sels_insert hne h1a hl (hJ.trans Finset.sdiff_subset)).1
    show (∏ k ∈ σ, gx k) * (gx l * U σ l) =
      (∏ k ∈ insert l σ, gx k) * U ((insert l σ).erase l) l
    rw [Finset.prod_insert hnot, Finset.erase_insert hnot]
    ring

/-- **[R, Theorem 5.1], Step 5** (bookkeeping): the coefficients of the generators in the
one-sided presentations of the patterns of order `ℓ`, and the effective rank of the new right-hand
sides. -/
theorem rhs_step (hne : ∀ k, (J k).Nonempty) {ℓ : ℕ} {M : ℝ} (hM : 0 ≤ M) (mk : κ → Prop)
    [DecidablePred mk]
    (nQ : Finset (Finset (Fin d)) → ℕ)
    (Q₁Q : ∀ Q, Fin (nQ Q) → Finset (Finset (Fin d)))
    (D₁Q : ∀ Q, Fin (nQ Q) → Finset (Fin d))
    (cQ : ∀ Q, Fin (nQ Q) → κ → Finset κ → (∀ i, G i) → ZMod p)
    (ΓQ : ∀ Q, Fin (nQ Q) → Finset κ → (∀ i, G i) → ZMod p)
    (hQd : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.card = ℓ → (nQ Q : ℝ) ≤ M ∧
      (∀ b, Q₁Q Q b ⊆ Q ∧ D₁Q Q b ⊆ rest Q ∧ ((Q₁Q Q b).Nonempty ∨ (D₁Q Q b).Nonempty) ∧
        ((Q \ Q₁Q Q b).Nonempty ∨ (rest Q \ D₁Q Q b).Nonempty) ∧
        (∀ k τ, J k ⊆ D₁Q Q b → IsFormOn p (D₁Q Q b \ J k) (cQ Q b k τ)) ∧
        ∀ τ, IsFormOn p (rest Q \ D₁Q Q b) (ΓQ Q b τ))) :
    ∃ T : Finset κ → κ → (∀ i, G i) → ZMod p,
      (∀ σ ∈ sels J s ℓ, ∀ l, IsFormOn p (gRest J σ \ J l) (T σ l)) ∧
      (∀ σ ∈ sels J s ℓ, ∀ l, ¬ J l ⊆ gRest J σ → ∀ x, T σ l x = 0) ∧
      (∀ σ ∈ sels J s ℓ, ∀ x, ∑ b : Fin (nQ (σ.image J)),
        (∑ l ∈ Finset.univ.filter (fun l => ¬ mk l ∧ J l ⊆ D₁Q (σ.image J) b),
          g l x * cQ (σ.image J) b l (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x) *
          ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x =
        ∑ l ∈ Finset.univ.filter (fun l => ¬ mk l), g l x * T σ l x) ∧
      ∀ Q' : Finset (Finset (Fin d)), IsPat Q' → Q'.card = ℓ + 1 →
        EffLE J s Q' (fun σ' x => ∑ k ∈ σ', T (σ'.erase k) k x) (d * M) := by
  classical
  have hpatσ : ∀ σ ∈ sels J s ℓ, IsPat (σ.image J) ∧ (σ.image J).card = ℓ ∧
      σ ∈ selOf J s (σ.image J) := fun σ hσ =>
    ⟨gSel_pat (mem_sels.1 hσ), gSel_card_image hne (mem_sels.1 hσ),
      gSel_selOf hne (mem_sels.1 hσ)⟩
  -- the coefficients of the generators
  obtain ⟨T, hTdef⟩ : ∃ T : Finset κ → κ → (∀ i, G i) → ZMod p,
      ∀ σ l x (Q0 : Finset (Finset (Fin d))), Q0 = σ.image J →
        T σ l x = ∑ b ∈ Finset.univ.filter (fun b : Fin (nQ Q0) => J l ⊆ D₁Q Q0 b),
          cQ Q0 b l (σ.filter fun k => J k ∈ Q₁Q Q0 b) x *
            ΓQ Q0 b (σ.filter fun k => J k ∉ Q₁Q Q0 b) x :=
    ⟨fun σ l x => ∑ b ∈ Finset.univ.filter
        (fun b : Fin (nQ (σ.image J)) => J l ⊆ D₁Q (σ.image J) b),
        cQ (σ.image J) b l (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x *
          ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x,
      fun σ l x Q0 h => by subst h; rfl⟩
  have hT1 : ∀ σ ∈ sels J s ℓ, ∀ x, ∑ b : Fin (nQ (σ.image J)),
      (∑ l ∈ Finset.univ.filter (fun l => ¬ mk l ∧ J l ⊆ D₁Q (σ.image J) b),
        g l x * cQ (σ.image J) b l (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x) *
        ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x =
      ∑ l ∈ Finset.univ.filter (fun l => ¬ mk l), g l x * T σ l x := by
    intro σ hσ x
    have h1 : ∀ b : Fin (nQ (σ.image J)),
        (∑ k ∈ Finset.univ.filter (fun k => ¬ mk k ∧ J k ⊆ D₁Q (σ.image J) b),
          g k x * cQ (σ.image J) b k (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x) *
          ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x =
        ∑ k, if ¬ mk k ∧ J k ⊆ D₁Q (σ.image J) b then
          g k x * (cQ (σ.image J) b k (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x *
            ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x) else 0 := by
      intro b
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have h3 : ∀ l, (if ¬ mk l then g l x * T σ l x else 0) = ∑ b : Fin (nQ (σ.image J)),
        if ¬ mk l ∧ J l ⊆ D₁Q (σ.image J) b then
          g l x * (cQ (σ.image J) b l (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x *
            ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x) else 0 := by
      intro l
      by_cases hl : mk l
      · simp [hl]
      · rw [if_pos hl, hTdef σ l x _ rfl, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun b _ => by simp [hl]
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_filter,
      Finset.sum_congr rfl fun l _ => h3 l, Finset.sum_comm]
  have hT2 : ∀ σ ∈ sels J s ℓ, ∀ l, IsFormOn p (gRest J σ \ J l) (T σ l) := by
    intro σ hσ l
    obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ hσ
    refine fo_ext (fo_sum _ (fun b x =>
      cQ (σ.image J) b l (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x *
        ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x) fun b hb => ?_)
      (fun x => hTdef σ l x _ rfl)
    have hlb : J l ⊆ D₁Q (σ.image J) b := (Finset.mem_filter.1 hb).2
    obtain ⟨-, s2, -, -, s5, s6⟩ := (hQd _ hpat hcard).2 b
    refine fo_mul (sdiff_disj_aux _ _ _) ?_ (s5 l _ hlb) (s6 _)
    rw [sdiff_union_aux hlb s2, gRest_eq rfl]
  have hT3 : ∀ σ ∈ sels J s ℓ, ∀ l, ¬ J l ⊆ gRest J σ → ∀ x, T σ l x = 0 := by
    intro σ hσ l hl x
    obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ hσ
    rw [hTdef σ l x _ rfl]
    refine Finset.sum_eq_zero fun b hb => absurd ?_ hl
    have h1 := (Finset.mem_filter.1 hb).2.trans ((hQd _ hpat hcard).2 b).2.1
    rwa [← gRest_eq (rfl : σ.image J = σ.image J)] at h1
  refine ⟨T, hT2, hT3, hT1, fun Q' hpat' hcard' => ?_⟩
  by_cases hsel : (selOf J s Q').Nonempty
  swap
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      by simpa using mul_nonneg (Nat.cast_nonneg d) hM, fun b => b.elim0,
      fun σ hσ => absurd ⟨σ, hσ⟩ hsel⟩
  obtain ⟨σ₀, hσ₀⟩ := hsel
  have hd' : Q'.card ≤ d := by
    have hpd := (gSel_of_selOf hpat' hσ₀).2.2
    have h1 : (σ₀.biUnion J).card = ∑ k ∈ σ₀, (J k).card :=
      Finset.card_biUnion fun a ha b hb hab => hpd (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hab
    have h3 : σ₀.card ≤ ∑ k ∈ σ₀, (J k).card := by
      calc σ₀.card = ∑ k ∈ σ₀, 1 := by simp
        _ ≤ ∑ k ∈ σ₀, (J k).card := Finset.sum_le_sum fun k _ => Finset.card_pos.2 (hne k)
    have h4 := Finset.card_le_univ (σ₀.biUnion J)
    rw [Fintype.card_fin] at h4
    rw [← selOf_card hσ₀]
    omega
  have hQ0 : ∀ A ∈ Q', IsPat (Q'.erase A) ∧ (Q'.erase A).card = ℓ := fun A hA =>
    ⟨pat_erase hpat' A, by rw [Finset.card_erase_of_mem hA, hcard']; rfl⟩
  refine effLE_of_fintype
    (B := Σ A : {A // A ∈ Q'},
      {b : Fin (nQ (Q'.erase A.1)) // A.1 ⊆ D₁Q (Q'.erase A.1) b})
    (fun y => insert y.1.1 (Q₁Q (Q'.erase y.1.1) y.2.1))
    (fun y => D₁Q (Q'.erase y.1.1) y.2.1 \ y.1.1)
    (fun y τ x => ∑ k ∈ τ.filter (fun k => J k = y.1.1),
      cQ (Q'.erase y.1.1) y.2.1 k (τ.filter fun k => J k ∈ Q₁Q (Q'.erase y.1.1) y.2.1) x)
    (fun y τ => ΓQ (Q'.erase y.1.1) y.2.1 τ) ?_ ?_ ?_
  · rw [Fintype.card_sigma]
    push_cast
    calc ∑ A : {A // A ∈ Q'},
          (Fintype.card {b : Fin (nQ (Q'.erase A.1)) // A.1 ⊆ D₁Q (Q'.erase A.1) b} : ℝ)
        ≤ ∑ A : {A // A ∈ Q'}, M := Finset.sum_le_sum fun A _ =>
          (Nat.cast_le.2 ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))).trans
            (hQd _ (hQ0 A.1 A.2).1 (hQ0 A.1 A.2).2).1
      _ = Q'.card * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ d * M := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hd') hM
  · rintro ⟨⟨A, hA⟩, ⟨b, hb⟩⟩
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := (hQd (Q'.erase A) (hQ0 A hA).1 (hQ0 A hA).2).2 b
    have hb' : A ⊆ D₁Q (Q'.erase A) b := hb
    have hrestEq : rest Q' \ (D₁Q (Q'.erase A) b \ A) =
        rest (Q'.erase A) \ D₁Q (Q'.erase A) b := by
      rw [rest_erase hA]
      ext i
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h3⟩, h4⟩
        exact ⟨h1, fun h => h4 ⟨h, h3⟩⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun h => h3 (hb' h)⟩, fun h => h3 h.1⟩
    refine ⟨?_, ?_, Or.inl ⟨A, Finset.mem_insert_self _ _⟩, ?_, fun τ => ?_, fun τ => ?_⟩
    · exact Finset.insert_subset hA (s1.trans (Finset.erase_subset _ _))
    · show D₁Q (Q'.erase A) b \ A ⊆ rest Q'
      rw [rest_erase hA]
      exact Finset.sdiff_subset_sdiff s2 (Finset.Subset.refl _)
    · rcases s4 with ⟨X, hX⟩ | ⟨i, hi⟩
      · left
        obtain ⟨hX1, hX2⟩ := Finset.mem_sdiff.1 hX
        obtain ⟨hXA, hXQ⟩ := Finset.mem_erase.1 hX1
        exact ⟨X, Finset.mem_sdiff.2 ⟨hXQ, fun h => (Finset.mem_insert.1 h).elim hXA hX2⟩⟩
      · right
        refine ⟨i, ?_⟩
        show i ∈ rest Q' \ (D₁Q (Q'.erase A) b \ A)
        rw [hrestEq]
        exact hi
    · refine fo_sum _ _ fun k hk => ?_
      have hJk : J k = A := (Finset.mem_filter.1 hk).2
      have h1 := s5 k (τ.filter fun k => J k ∈ Q₁Q (Q'.erase A) b) (by rw [hJk]; exact hb')
      rwa [hJk] at h1
    · show IsFormOn p (rest Q' \ (D₁Q (Q'.erase A) b \ A)) (ΓQ (Q'.erase A) b τ)
      rw [hrestEq]
      exact s6 τ
  · intro σ' hσ' x
    obtain ⟨hsub, hinj, himg⟩ := mem_selOf.1 hσ'
    obtain ⟨F, hF⟩ : ∃ F : (A : Finset (Fin d)) → Fin (nQ (Q'.erase A)) → ZMod p,
        ∀ A b, F A b = (∑ k ∈ (σ'.filter fun k => J k ∈ insert A (Q₁Q (Q'.erase A) b)).filter
            (fun k => J k = A),
          cQ (Q'.erase A) b k ((σ'.filter fun k => J k ∈ insert A (Q₁Q (Q'.erase A) b)).filter
            fun k => J k ∈ Q₁Q (Q'.erase A) b) x) *
          ΓQ (Q'.erase A) b (σ'.filter fun k => J k ∉ insert A (Q₁Q (Q'.erase A) b)) x :=
      ⟨_, fun _ _ => rfl⟩
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun A _ =>
      Finset.sum_congr rfl fun b _ => hF A.1 b.1)
    have h2' : ∀ A : {A // A ∈ Q'},
        ∑ b : {b : Fin (nQ (Q'.erase A.1)) // A.1 ⊆ D₁Q (Q'.erase A.1) b}, F A.1 b.1 =
          ∑ b ∈ Finset.univ.filter (fun b => A.1 ⊆ D₁Q (Q'.erase A.1) b), F A.1 b :=
      fun A => (Finset.sum_subtype _ (fun b => by simp) (F A.1)).symm
    rw [Finset.sum_congr rfl fun A _ => h2' A,
      Finset.sum_coe_sort Q' (fun A => ∑ b ∈ Finset.univ.filter
        (fun b => A ⊆ D₁Q (Q'.erase A) b), F A b)]
    have h3 := Finset.sum_image (s := σ') (g := J)
      (f := fun A => ∑ b ∈ Finset.univ.filter (fun b => A ⊆ D₁Q (Q'.erase A) b), F A b)
      (fun a ha b hb h => hinj (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h)
    rw [himg] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hQk : Q'.erase (J k) = (σ'.erase k).image J := by rw [image_erase hinj hk, himg]
    rw [hTdef (σ'.erase k) k x (Q'.erase (J k)) hQk]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hJkQ : J k ∈ Q' := himg ▸ Finset.mem_image_of_mem J hk
    have hQ₁sub := ((hQd _ (hQ0 _ hJkQ).1 (hQ0 _ hJkQ).2).2 b).1
    have hnot : J k ∉ Q₁Q (Q'.erase (J k)) b := fun h => (Finset.mem_erase.1 (hQ₁sub h)).1 rfl
    have e1 : (σ'.filter fun k' => J k' ∈ insert (J k) (Q₁Q (Q'.erase (J k)) b)).filter
        (fun k' => J k' = J k) = {k} := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact hinj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 hk) h3
      · rintro rfl
        exact ⟨⟨hk, Or.inl rfl⟩, rfl⟩
    have e2 : (σ'.filter fun k' => J k' ∈ insert (J k) (Q₁Q (Q'.erase (J k)) b)).filter
        (fun k' => J k' ∈ Q₁Q (Q'.erase (J k)) b) =
        (σ'.erase k).filter (fun k' => J k' ∈ Q₁Q (Q'.erase (J k)) b) := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨⟨fun h => hnot (h ▸ h3), h1⟩, h3⟩
      · rintro ⟨⟨_, h1⟩, h3⟩
        exact ⟨⟨h1, Or.inr h3⟩, h3⟩
    have e3 : (σ'.filter fun k' => J k' ∉ insert (J k) (Q₁Q (Q'.erase (J k)) b)) =
        (σ'.erase k).filter (fun k' => J k' ∉ Q₁Q (Q'.erase (J k)) b) := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, not_or]
      constructor
      · rintro ⟨h1, h3, h4⟩
        exact ⟨⟨fun h => h3 (h ▸ rfl), h1⟩, h4⟩
      · rintro ⟨⟨h3, h1⟩, h4⟩
        exact ⟨h1, fun h => h3 (hinj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 hk) h), h4⟩
    rw [hF, e1, Finset.sum_singleton, e2, e3]


end Step

end RestrictedKAP.PIT.Gen.SyzBox
