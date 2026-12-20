module

public import RestrictedKAP.PIT.GenSyzBoxSel

/-!
# The syzygy bound on a box, part 6: the induction on the order

[U] = `halving_UH.tex`, proof of Theorem 3.1: the case `ℓ = 1` and the step `ℓ → ℓ + 1`.
No `sorry`.

* `SyzBox.claim_one` : the claim for `ℓ = 1`, with `N = C_BP w`, from the bounded presentation.
* `SyzBox.claim_step` : the claim for `ℓ + 1`, with the bound `d C_OS N`, from the claim for `ℓ`
  with the bound `N`, the memberships `e_σ ∈ (𝔖)_{R_σ}` (coefficient comparison) and the
  one-sided presentation on the effective slots (`eff_os`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert

section Step

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p} {s : Finset κ}

theorem rest_singleton (A : Finset (Fin d)) : rest ({A} : Finset (Finset (Fin d))) = Aᶜ := by
  unfold rest
  rw [Finset.singleton_biUnion, Finset.compl_eq_univ_sdiff]
  rfl

theorem sdiff_union_aux {α : Type} [DecidableEq α] {X D R : Finset α} (hX : X ⊆ D)
    (hD : D ⊆ R) : (D \ X) ∪ (R \ D) = R \ X := by
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨hD h1, h2⟩
    · exact ⟨h1, fun h => h2 (hX h)⟩
  · rintro ⟨h1, h2⟩
    by_cases h : i ∈ D
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h1, h⟩

theorem sdiff_disj_aux {α : Type} [DecidableEq α] (X D R : Finset α) :
    Disjoint (D \ X) (R \ D) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1

/-- **The claim for `ℓ = 1`** ([U, proof of Theorem 3.1], from (I3)). -/
theorem claim_one {L CBP : ℝ} (hBP : BPAt p (Fin d) L CBP)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (h2 : ∀ k, 2 ≤ (J k).card ∧ (J k)ᶜ.Nonempty)
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    {E : (∀ i, G i) → ZMod p} {w : ℕ} (hEi : E ∈ Idl J g Finset.univ Finset.univ (tb p G))
    (hE : PartitionRankLE p E w) : Claim J g s E 1 (CBP * w) := by
  classical
  obtain ⟨n, D, γ, Γ, hn, hD, hEx⟩ := hBP G κ J g Finset.univ E w (fun k _ => hg k)
    (fun k _ => h2 k) hsl hEi hE
  have hex : ∀ b, ∃ c : κ → (∀ i, G i) → ZMod p,
      (∀ k, J k ⊆ D b → IsFormOn p (D b \ J k) (c k)) ∧
      ∀ x, γ b x = ∑ k ∈ Finset.univ.filter (fun k => J k ⊆ D b), g k x * c k x := by
    intro b
    obtain ⟨c, h1, h3⟩ := (hD b).2.2.1
    exact ⟨c, fun k hk => h1 k (Finset.mem_univ k) hk, fun x => h3 x (onS_top _ _)⟩
  choose c hcf hcx using hex
  obtain ⟨ek, hekd⟩ : ∃ ek : κ → (∀ i, G i) → ZMod p, ∀ k x,
      ek k x = ∑ b ∈ Finset.univ.filter (fun b => J k ⊆ D b), c b k x * Γ b x :=
    ⟨_, fun _ _ => rfl⟩
  have hek : ∀ k, IsFormOn p (J k)ᶜ (ek k) := by
    intro k
    refine fo_ext (fo_sum _ (fun b x => c b k x * Γ b x) fun b hb => ?_) (hekd k)
    have hkb : J k ⊆ D b := (Finset.mem_filter.1 hb).2
    refine fo_mul (sdiff_disj_aux _ _ _) ?_ (hcf b k hkb) (by
      have := (hD b).2.2.2
      rwa [Finset.compl_eq_univ_sdiff] at this)
    rw [sdiff_union_aux hkb (Finset.subset_univ _), Finset.compl_eq_univ_sdiff]
  have hEk : ∀ x, E x = ∑ k, g k x * ek k x := by
    intro x
    rw [hEx]
    have h1 : ∀ b, γ b x * Γ b x =
        ∑ k, if J k ⊆ D b then g k x * (c b k x * Γ b x) else 0 := by
      intro b
      rw [hcx, Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have h3 : ∀ k, g k x * ek k x =
        ∑ b, if J k ⊆ D b then g k x * (c b k x * Γ b x) else 0 := by
      intro k
      rw [hekd, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_congr rfl fun k _ => h3 k,
      Finset.sum_comm]
  refine ⟨fun σ x => ∑ k ∈ σ, ek k x, fun σ hσ => ?_, ⟨ek, hek, fun x => ?_⟩,
    fun Q hpat hcard => ?_⟩
  · rw [sels_one] at hσ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hσ
    have hr : gRest J ({k} : Finset κ) = (J k)ᶜ := by
      unfold gRest
      rw [Finset.singleton_biUnion, Finset.compl_eq_univ_sdiff]
    rw [hr]
    exact fo_ext (hek k) fun x => Finset.sum_singleton _ _
  · rw [sels_one, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    simp only [Finset.prod_singleton, Finset.sum_singleton]
    rw [hEk x, sum_split s]
    ring
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 hcard
    refine effLE_of_fintype (B := {b : Fin n // A ⊆ D b}) (fun _ => {A}) (fun b => D b.1 \ A)
      (fun b τ x => ∑ k ∈ τ.filter (fun k => J k = A), c b.1 k x) (fun b τ => Γ b.1) ?_ ?_ ?_
    · refine le_trans (Nat.cast_le.2 ?_) hn
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    · rintro ⟨b, hb⟩
      have hr : rest {A} \ (D b \ A) = (D b)ᶜ := by
        rw [rest_singleton]
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_compl]
        constructor
        · rintro ⟨h1, h3⟩ h
          exact h3 ⟨h, h1⟩
        · intro h
          exact ⟨fun hA => h (hb hA), fun h3 => h h3.1⟩
      refine ⟨Finset.Subset.refl _, ?_, Or.inl (Finset.singleton_nonempty A), Or.inr ?_,
        fun τ => ?_, fun τ => ?_⟩
      · rw [rest_singleton]
        intro i hi
        exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hi).2
      · show (rest {A} \ (D b \ A)).Nonempty
        rw [hr]
        exact (hD b).2.1
      · refine fo_sum _ _ fun k hk => ?_
        have hJk : J k = A := (Finset.mem_filter.1 hk).2
        have := hcf b k (by rw [hJk]; exact hb)
        rwa [hJk] at this
      · show IsFormOn p (rest {A} \ (D b \ A)) (Γ b)
        rw [hr]
        exact (hD b).2.2.2
    · intro σ hσ x
      have hc1 : σ.card = 1 := by rw [selOf_card hσ, Finset.card_singleton]
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hc1
      have hJk : J k = A := by
        have := (mem_selOf.1 hσ).2.2
        rw [Finset.image_singleton] at this
        exact Finset.singleton_injective this
      subst hJk
      have hf : ((({k} : Finset κ).filter fun k' => J k' ∈ ({J k} : Finset (Finset (Fin d)))).filter
          fun k' => J k' = J k) = {k} := by
        ext k'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h, _⟩, _⟩
          exact h
        · rintro rfl
          exact ⟨⟨rfl, rfl⟩, rfl⟩
      simp only [hf, Finset.sum_singleton]
      rw [hekd]
      exact Finset.sum_subtype (Finset.univ.filter fun b => J k ⊆ D b) (fun b => by simp)
        (fun b => c b k x * Γ b x)

/-- **The step `ℓ → ℓ + 1`** ([U, proof of Theorem 3.1], from (I4) on the effective slots). -/
theorem claim_step {L COS N : ℝ} (hC : 0 ≤ COS) (hN : 0 ≤ N)
    (hOS : ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'], 2 ≤ Fintype.card ι' →
      Fintype.card ι' < d → OSAt p ι' L COS)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (h2 : ∀ k, 2 ≤ (J k).card ∧ (J k)ᶜ.Nonempty)
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    {E : (∀ i, G i) → ZMod p} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (e : Finset κ → (∀ i, G i) → ZMod p)
    (ψ₁ : κ → (∀ i, G i) → ZMod p) (hψ₁ : ∀ k, IsFormOn p (J k)ᶜ (ψ₁ k))
    (hbq : ∀ x, E x - ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * e σ x =
      ∑ k ∈ Finset.univ.filter (fun k => k ∉ s), g k x * ψ₁ k x)
    (hEff : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.card = ℓ → EffLE J s Q e N)
    (hidl : ∀ σ ∈ sels J s ℓ, e σ ∈ Idl J g Finset.univ (gRest J σ) (tb p G)) :
    Claim J g s E (ℓ + 1) (d * COS * N) := by
  classical
  have hne : ∀ k, (J k).Nonempty := fun k =>
    Finset.card_pos.1 (by have := (h2 k).1; omega)
  -- the one-sided presentations of the patterns of order `ℓ`
  have hdata : ∀ Q : Finset (Finset (Fin d)), ∃ (n : ℕ) (Q₁ : Fin n → Finset (Finset (Fin d)))
      (D₁ : Fin n → Finset (Fin d)) (c : Fin n → κ → Finset κ → (∀ i, G i) → ZMod p)
      (Γ : Fin n → Finset κ → (∀ i, G i) → ZMod p), IsPat Q → Q.card = ℓ →
      ((n : ℝ) ≤ COS * N ∧
      (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
        ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
        (∀ k τ, J k ⊆ D₁ b → IsFormOn p (D₁ b \ J k) (c b k τ)) ∧
        ∀ τ, IsFormOn p (rest Q \ D₁ b) (Γ b τ)) ∧
      ∀ σ ∈ selOf J s Q, ∀ x,
        e σ x = ∑ b, (∑ k ∈ Finset.univ.filter (fun k => J k ⊆ D₁ b),
            g k x * c b k (σ.filter fun k => J k ∈ Q₁ b) x) *
          Γ b (σ.filter fun k => J k ∉ Q₁ b) x) := by
    intro Q
    by_cases hQ : IsPat Q ∧ Q.card = ℓ ∧ (selOf J s Q).Nonempty
    · obtain ⟨hpat, hcard, σ₀, hσ₀⟩ := hQ
      have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
      have hES := pat_card hpat hσ₀ h2 (by omega)
      have he : ∀ σ ∈ selOf J s Q, e σ ∈ Idl J g Finset.univ (rest Q) (tb p G) := by
        intro σ hσ
        have h1 := hidl σ (mem_sels.2 (hcard ▸ gSel_of_selOf hpat hσ))
        rwa [gRest_eq (mem_selOf.1 hσ).2.2] at h1
      obtain ⟨n, Q₁, D₁, c, Γ, h1, h3, h4⟩ := eff_os hC hQne (hOS _ hES.1 hES.2) hg
        (fun k => (h2 k).1) hsl he (hEff Q hpat hcard)
      exact ⟨n, Q₁, D₁, c, Γ, fun _ _ => ⟨h1, h3, h4⟩⟩
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun hpat hcard =>
        ⟨?_, fun b => b.elim0, fun σ hσ => absurd ⟨hpat, hcard, σ, hσ⟩ hQ⟩⟩
      simpa using mul_nonneg hC hN
  choose nQ Q₁Q D₁Q cQ ΓQ hQd using hdata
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
  have hT1 : ∀ σ ∈ sels J s ℓ, ∀ x, e σ x = ∑ l, g l x * T σ l x := by
    intro σ hσ x
    obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ hσ
    rw [(hQd _ hpat hcard).2.2 σ hsel x]
    have h1 : ∀ b : Fin (nQ (σ.image J)),
        (∑ k ∈ Finset.univ.filter (fun k => J k ⊆ D₁Q (σ.image J) b),
          g k x * cQ (σ.image J) b k (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x) *
          ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x =
        ∑ k, if J k ⊆ D₁Q (σ.image J) b then
          g k x * (cQ (σ.image J) b k (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x *
            ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x) else 0 := by
      intro b
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have h3 : ∀ l, g l x * T σ l x = ∑ b : Fin (nQ (σ.image J)),
        if J l ⊆ D₁Q (σ.image J) b then
          g l x * (cQ (σ.image J) b l (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x *
            ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x) else 0 := by
      intro l
      rw [hTdef σ l x _ rfl, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_congr rfl fun l _ => h3 l,
      Finset.sum_comm]
  have hT2 : ∀ σ ∈ sels J s ℓ, ∀ l, IsFormOn p (gRest J σ \ J l) (T σ l) := by
    intro σ hσ l
    obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ hσ
    refine fo_ext (fo_sum _ (fun b x =>
      cQ (σ.image J) b l (σ.filter fun k => J k ∈ Q₁Q (σ.image J) b) x *
        ΓQ (σ.image J) b (σ.filter fun k => J k ∉ Q₁Q (σ.image J) b) x) fun b hb => ?_)
      (fun x => hTdef σ l x _ rfl)
    have hlb : J l ⊆ D₁Q (σ.image J) b := (Finset.mem_filter.1 hb).2
    obtain ⟨-, s2, -, -, s5, s6⟩ := (hQd _ hpat hcard).2.1 b
    refine fo_mul (sdiff_disj_aux _ _ _) ?_ (s5 l _ hlb) (s6 _)
    rw [sdiff_union_aux hlb s2, gRest_eq rfl]
  have hT3 : ∀ σ ∈ sels J s ℓ, ∀ l, ¬ J l ⊆ gRest J σ → ∀ x, T σ l x = 0 := by
    intro σ hσ l hl x
    obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ hσ
    rw [hTdef σ l x _ rfl]
    refine Finset.sum_eq_zero fun b hb => absurd ?_ hl
    have h1 := (Finset.mem_filter.1 hb).2.trans ((hQd _ hpat hcard).2.1 b).2.1
    rwa [← gRest_eq (rfl : σ.image J = σ.image J)] at h1
  refine ⟨fun σ' x => ∑ k ∈ σ', T (σ'.erase k) k x, fun σ' hσ' => ?_,
    ⟨fun l x => ψ₁ l x + ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * T σ l x, fun l => ?_,
      fun x => ?_⟩, fun Q' hpat' hcard' => ?_⟩
  · refine fo_sum _ _ fun k hk => ?_
    have h1 := hT2 _ (sels_erase hσ' hk).1 k
    rwa [gRest_erase hk] at h1
  · refine fo_add (hψ₁ l) (fo_sum _ _ fun σ hσ => ?_)
    by_cases hl : J l ⊆ gRest J σ
    · refine fo_mul ?_ ?_ (fo_prod (g := g) (K := σ) (fun k _ => hg k) (mem_sels.1 hσ).2.2)
        (hT2 σ hσ l)
      · rw [Finset.disjoint_left]
        intro i hi hi'
        exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi').1).2 hi
      · ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, gRest,
          Finset.mem_univ, true_and]
        constructor
        · rintro (h | ⟨_, h⟩)
          · intro hil
            exact (Finset.mem_sdiff.1 (hl hil)).2 h
          · exact h
        · intro h
          by_cases hi : i ∈ σ.biUnion J
          · exact Or.inl hi
          · exact Or.inr ⟨hi, h⟩
    · exact fo_ext (fo_zero _) fun x => by rw [hT3 σ hσ l hl x, mul_zero]
  · have key1 : ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * e σ x =
        ∑ σ ∈ sels J s ℓ, ∑ l ∈ s, (∏ k ∈ σ, g k x) * (g l x * T σ l x) +
          ∑ l ∈ Finset.univ.filter (fun k => k ∉ s),
            g l x * ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * T σ l x := by
      have h1 : ∀ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * e σ x =
          ∑ l ∈ s, (∏ k ∈ σ, g k x) * (g l x * T σ l x) +
            ∑ l ∈ Finset.univ.filter (fun k => k ∉ s),
              (∏ k ∈ σ, g k x) * (g l x * T σ l x) := by
        intro σ hσ
        rw [hT1 σ hσ x, Finset.mul_sum, sum_split s]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have key2 : ∑ σ ∈ sels J s ℓ, ∑ l ∈ s, (∏ k ∈ σ, g k x) * (g l x * T σ l x) =
        ∑ σ' ∈ sels J s (ℓ + 1), (∏ k ∈ σ', g k x) * ∑ k ∈ σ', T (σ'.erase k) k x := by
      have hL : ∀ σ ∈ sels J s ℓ, ∑ l ∈ s, (∏ k ∈ σ, g k x) * (g l x * T σ l x) =
          ∑ l ∈ s.filter (fun l => J l ⊆ gRest J σ),
            (∏ k ∈ σ, g k x) * (g l x * T σ l x) := by
        intro σ hσ
        refine (Finset.sum_filter_of_ne fun l _ hne0 => ?_).symm
        by_contra h
        exact hne0 (by rw [hT3 σ hσ l h x]; ring)
      have hR : ∀ σ' ∈ sels J s (ℓ + 1),
          (∏ k ∈ σ', g k x) * ∑ k ∈ σ', T (σ'.erase k) k x =
            ∑ k ∈ σ', (∏ k ∈ σ', g k x) * T (σ'.erase k) k x :=
        fun σ' _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_sigma',
        Finset.sum_sigma']
      refine Finset.sum_nbij' (fun y => ⟨insert y.2 y.1, y.2⟩) (fun y => ⟨y.1.erase y.2, y.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨σ, l⟩ hy
        obtain ⟨h1, h3⟩ := Finset.mem_sigma.1 hy
        obtain ⟨hl, hJ⟩ := Finset.mem_filter.1 h3
        exact Finset.mem_sigma.2 ⟨(sels_insert hne h1 hl hJ).2, Finset.mem_insert_self _ _⟩
      · rintro ⟨σ', k⟩ hy
        obtain ⟨h1, hk⟩ := Finset.mem_sigma.1 hy
        have h3 := sels_erase h1 hk
        exact Finset.mem_sigma.2 ⟨h3.1, Finset.mem_filter.2 ⟨h3.2.1, h3.2.2⟩⟩
      · rintro ⟨σ, l⟩ hy
        obtain ⟨h1, h3⟩ := Finset.mem_sigma.1 hy
        obtain ⟨hl, hJ⟩ := Finset.mem_filter.1 h3
        have hnot := (sels_insert hne h1 hl hJ).1
        simp [Finset.erase_insert hnot]
      · rintro ⟨σ', k⟩ hy
        obtain ⟨h1, hk⟩ := Finset.mem_sigma.1 hy
        have hk' : k ∈ σ' := hk
        simp [Finset.insert_erase hk']
      · rintro ⟨σ, l⟩ hy
        obtain ⟨h1, h3⟩ := Finset.mem_sigma.1 hy
        obtain ⟨hl, hJ⟩ := Finset.mem_filter.1 h3
        have hnot := (sels_insert hne h1 hl hJ).1
        show (∏ k ∈ σ, g k x) * (g l x * T σ l x) =
          (∏ k ∈ insert l σ, g k x) * T ((insert l σ).erase l) l x
        rw [Finset.prod_insert hnot, Finset.erase_insert hnot]
        ring
    have h0 := hbq x
    rw [key1, key2] at h0
    simp only [mul_add, Finset.sum_add_distrib]
    linear_combination h0
  · by_cases hsel : (selOf J s Q').Nonempty
    swap
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
        by simpa using mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC) hN, fun b => b.elim0,
        fun σ hσ => absurd ⟨σ, hσ⟩ hsel⟩
    obtain ⟨σ₀, hσ₀⟩ := hsel
    have hd' : Q'.card ≤ d := by
      have h1 := pat_two hpat' hσ₀ (fun k => (h2 k).1)
      have h4 := Finset.card_le_univ (Q'.biUnion id)
      rw [Fintype.card_fin] at h4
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
          ≤ ∑ A : {A // A ∈ Q'}, COS * N := Finset.sum_le_sum fun A _ =>
            (Nat.cast_le.2 ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))).trans
              (hQd _ (hQ0 A.1 A.2).1 (hQ0 A.1 A.2).2).1
        _ = Q'.card * (COS * N) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ d * COS * N := by
            have h : (Q'.card : ℝ) ≤ d := Nat.cast_le.2 hd'
            nlinarith [mul_nonneg hC hN]
    · rintro ⟨⟨A, hA⟩, ⟨b, hb⟩⟩
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := (hQd (Q'.erase A) (hQ0 A hA).1 (hQ0 A hA).2).2.1 b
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
      have hQ₁sub := ((hQd _ (hQ0 _ hJkQ).1 (hQ0 _ hJkQ).2).2.1 b).1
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
