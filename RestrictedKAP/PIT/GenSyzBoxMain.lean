module

public import RestrictedKAP.PIT.GenSyzBoxStep

/-!
# The syzygy bound on a box, part 7: [U, Theorem 3.1] for lists on the whole spaces

[U] = `halving_UH.tex`.  No `sorry`.

* `SyzBox.syz_top` : **[U, Theorem 3.1]** (without terms of order `m + 1`) for a unary-free proper
  list on the whole spaces with slopes `≥ L`, from: the bounded presentation `BPAt p (Fin d) L C_BP`
  ((I3)), the one-sided presentation `OSAt p ι' L C_OS` on fewer than `d` slots ((I4)) and
  `M(d, h)`, `2 ≤ h < d`, with thresholds `≤ L` (which gives `F(d)`, hence (I6)).
  Constant: `C_syz = (d C_OS)^d C_BP`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert

section Main

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}

theorem syz_top {L CBP COS : ℝ} (hCBP : 0 ≤ CBP) (hCOS : 1 ≤ COS)
    (hBP : BPAt p (Fin d) L CBP)
    (hOS : ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'], 2 ≤ Fintype.card ι' →
      Fintype.card ι' < d → OSAt p ι' L COS)
    (hM : ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, ϑ ≤ L ∧ MFull p (Fin d) h C ϑ)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (h2 : ∀ k, 2 ≤ (J k).card ∧ (J k)ᶜ.Nonempty)
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (s : Finset κ) (ord : ℕ) (hord : 1 ≤ ord) (Tσ : Finset κ → (∀ i, G i) → ZMod p)
    (E : (∀ i, G i) → ZMod p) (w : ℕ) (ψ : κ → (∀ i, G i) → ZMod p)
    (hT : ∀ σ ∈ sels J s ord, IsFormOn p (gRest J σ) (Tσ σ)) (hE : PartitionRankLE p E w)
    (hψ : ∀ k, IsFormOn p (J k)ᶜ (ψ k))
    (hrel : ∀ x, ∑ σ ∈ sels J s ord, (∏ k ∈ σ, g k x) * Tσ σ x - E x =
      ∑ k ∈ Finset.univ.filter (fun k => k ∉ s), g k x * ψ k x) :
    ∃ ε : Finset κ → (∀ i, G i) → ZMod p,
      (∀ σ ∈ sels J s ord, (fun x => Tσ σ x - ε σ x) ∈
        Idl J g Finset.univ (gRest J σ) (tb p G)) ∧
      ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.card = ord →
        EffLE J s Q ε ((d * COS) ^ d * CBP * w) := by
  classical
  have hC0 : 0 ≤ COS := by linarith
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hdC0 : (0 : ℝ) ≤ d * COS := mul_nonneg (Nat.cast_nonneg d) hC0
  have hne : ∀ k, (J k).Nonempty := fun k =>
    Finset.card_pos.1 (by have := (h2 k).1; omega)
  by_cases hemp : sels J s ord = ∅
  · refine ⟨fun _ _ => 0, fun σ hσ => ?_, fun Q hpat hcard => ?_⟩
    · rw [hemp] at hσ
      exact absurd hσ (Finset.notMem_empty σ)
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun b => b.elim0,
        fun σ hσ => ?_⟩
      · simpa using mul_nonneg (mul_nonneg (pow_nonneg hdC0 d) hCBP) hw0
      · have h1 : σ ∈ sels J s ord := mem_sels.2 (hcard ▸ gSel_of_selOf hpat hσ)
        rw [hemp] at h1
        exact absurd h1 (Finset.notMem_empty σ)
  obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
  have hordd : ord ≤ d := by
    have hG := mem_sels.1 hσ₀
    have h1 := pat_two (gSel_pat hG) (gSel_selOf hne hG) (fun k => (h2 k).1)
    rw [gSel_card_image hne hG] at h1
    have h4 := Finset.card_le_univ ((σ₀.image J).biUnion id)
    rw [Fintype.card_fin] at h4
    omega
  have hd1 : 1 ≤ d := by omega
  have hdC1 : (1 : ℝ) ≤ d * COS :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd1) hCOS
  have hreg : ∀ T : Finset κ, T.Nonempty → ∃ k ∈ T, Reg J g T k := by
    refine reg_all (L := L) (fun h h2' hh => hM h h2' (by simpa using hh)) hg (fun k => ?_) hsl
    refine ⟨(h2 k).1, fun h => ?_⟩
    obtain ⟨i, hi⟩ := (h2 k).2
    rw [h] at hi
    exact Finset.mem_compl.1 hi (Finset.mem_univ i)
  -- `E` lies in the ideal
  have hEi : E ∈ Idl J g Finset.univ Finset.univ (tb p G) := by
    have h1 := idl_sum (J := J) (g := g) (S := Finset.univ) (A := Finset.univ) (Y := tb p G)
      (sels J s ord) (fun σ x => (∏ k ∈ σ, g k x) * Tσ σ x)
      (fun σ hσ => prod_idl hg hord (mem_sels.1 hσ) (hT σ hσ))
    have h3 := idl_sum (J := J) (g := g) (S := Finset.univ) (A := Finset.univ) (Y := tb p G)
      (Finset.univ.filter (fun k => k ∉ s)) (fun k x => g k x * ψ k x)
      (fun k _ => idl_term (Finset.mem_univ k) (Finset.subset_univ _) (by
        have := hψ k
        rwa [Finset.compl_eq_univ_sdiff] at this))
    refine idl_congr (idl_add h1 (GenFree.idl_smul (-1) h3)) fun x _ => ?_
    linear_combination (-1 : ZMod p) * hrel x
  -- the induction on the order
  have hind : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ ord → Claim J g s E ℓ ((d * COS) ^ (ℓ - 1) * (CBP * w)) := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base =>
      intro _
      have := claim_one (s := s) hBP hg h2 hsl hEi hE
      simpa using this
    | succ n hn ih =>
      intro hle
      obtain ⟨e, hef, ⟨ψ₁, hψ₁, hbq⟩, hEff⟩ := ih (by omega)
      have hlt : n < ord := by omega
      have hidl : ∀ σ ∈ sels J s n, e σ ∈ Idl J g Finset.univ (gRest J σ) (tb p G) := by
        have hdis : Disjoint (sels J s n) (sels J s ord) := by
          rw [Finset.disjoint_left]
          intro K h1 h3
          have := (mem_sels.1 h1).2.1
          have := (mem_sels.1 h3).2.1
          omega
        have hcc := coef_cmp hg hne hreg s n (sels J s n ∪ sels J s ord)
          (fun K hK => by
            rcases Finset.mem_union.1 hK with h | h
            · exact ⟨(mem_sels.1 h).1, (mem_sels.1 h).2.1.ge, (mem_sels.1 h).2.2⟩
            · exact ⟨(mem_sels.1 h).1, by have := (mem_sels.1 h).2.1; omega, (mem_sels.1 h).2.2⟩)
          (fun K => if K.card = n then e K else fun x => - Tσ K x)
          (fun K hK => by
            rcases Finset.mem_union.1 hK with h | h
            · rw [if_pos (mem_sels.1 h).2.1]
              exact hef K h
            · rw [if_neg (by have := (mem_sels.1 h).2.1; omega)]
              exact fo_neg (hT K h))
          (fun k x => - (ψ k x + ψ₁ k x)) (fun k => fo_neg (fo_add (hψ k) (hψ₁ k)))
          (fun x => by
            rw [Finset.sum_union hdis]
            have e1 : ∀ K ∈ sels J s n, (∏ k ∈ K, g k x) *
                (if K.card = n then e K else fun x => - Tσ K x) x =
                (∏ k ∈ K, g k x) * e K x := fun K h => by rw [if_pos (mem_sels.1 h).2.1]
            have e2 : ∀ K ∈ sels J s ord, (∏ k ∈ K, g k x) *
                (if K.card = n then e K else fun x => - Tσ K x) x =
                - ((∏ k ∈ K, g k x) * Tσ K x) := fun K h => by
              rw [if_neg (by have := (mem_sels.1 h).2.1; omega)]
              ring
            rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
            simp only [mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
            linear_combination (-1 : ZMod p) * hbq x - hrel x)
        intro σ hσ
        have h1 := hcc σ (Finset.mem_union_left _ hσ) (mem_sels.1 hσ).2.1
        rw [if_pos (mem_sels.1 hσ).2.1] at h1
        exact h1
      have hN : (0 : ℝ) ≤ (d * COS) ^ (n - 1) * (CBP * w) :=
        mul_nonneg (pow_nonneg hdC0 _) (mul_nonneg hCBP hw0)
      have hst := claim_step hC0 hN hOS hg h2 hsl hn e ψ₁ hψ₁ hbq hEff hidl
      have hEq : (d : ℝ) * COS * ((d * COS) ^ (n - 1) * (CBP * w)) =
          (d * COS) ^ (n + 1 - 1) * (CBP * w) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      rw [← hEq]
      exact hst
  obtain ⟨e, hef, ⟨ψ₁, hψ₁, hbq⟩, hEff⟩ := hind ord hord le_rfl
  refine ⟨e, ?_, fun Q hpat hcard => (hEff Q hpat hcard).mono ?_⟩
  · have hcc := coef_cmp hg hne hreg s ord (sels J s ord)
      (fun K h => ⟨(mem_sels.1 h).1, (mem_sels.1 h).2.1.ge, (mem_sels.1 h).2.2⟩)
      (fun K x => Tσ K x - e K x) (fun K h => fo_sub (hT K h) (hef K h))
      (fun k x => ψ k x + ψ₁ k x) (fun k => fo_add (hψ k) (hψ₁ k))
      (fun x => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
        linear_combination hrel x + hbq x)
    exact fun σ hσ => hcc σ hσ (mem_sels.1 hσ).2.1
  · have h1 : (d * COS) ^ (ord - 1) ≤ (d * COS) ^ d :=
      pow_le_pow_right₀ hdC1 (by omega)
    calc (d * COS) ^ (ord - 1) * (CBP * w) ≤ (d * COS) ^ d * (CBP * w) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hCBP hw0)
      _ = (d * COS) ^ d * CBP * w := by ring

end Main

end RestrictedKAP.PIT.Gen.SyzBox
