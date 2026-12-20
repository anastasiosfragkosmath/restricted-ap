module

public import RestrictedKAP.PIT.GenSyzBoxEff2

/-!
# The syzygy bound on a box, part 4: [R, Lemma 3.3] on the effective slots, in coordinates

No `sorry`.

* `SyzBox.eff_os` : let `Q` be a nonempty pattern, `(e σ)` a family indexed by the selections with
  pattern `Q`, with `e σ ∈ (𝔖)_{R_Q}` and effective rank `≤ N`.  Then, by `OSAt` on the effective
  slots of `Q` (generator-free slot: a virtual slot), `e` is a sum of at most `C N` effective
  products `γ'_b Γ'_b` with `γ'_b ∈ 𝒮_{Q₁} ⊗ (𝔖)_{D₁}`:
  `e σ = ∑_b (∑_{J_k ⊆ D₁ b} g_k c_{b,k}(σ|Q₁ b)) Γ_b(σ|Q ∖ Q₁ b)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert

section Eff

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {Q : Finset (Finset (Fin d))} {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}
  {s : Finset κ}

theorem eff_os {L C : ℝ} (hC : 0 ≤ C) (hQ : Q.Nonempty) (hOS : OSAt p (ES Q (rest Q)) L C)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (h2 : ∀ k, 2 ≤ (J k).card)
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    {e : Finset κ → (∀ i, G i) → ZMod p}
    (he : ∀ σ ∈ selOf J s Q, e σ ∈ Idl J g Finset.univ (rest Q) (tb p G)) {N : ℝ}
    (hN : EffLE J s Q e N) :
    ∃ (n : ℕ) (Q₁ : Fin n → Finset (Finset (Fin d))) (D₁ : Fin n → Finset (Fin d))
      (c : Fin n → κ → Finset κ → (∀ i, G i) → ZMod p)
      (Γ : Fin n → Finset κ → (∀ i, G i) → ZMod p),
      (n : ℝ) ≤ C * N ∧
      (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
        ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
        (∀ k τ, J k ⊆ D₁ b → IsFormOn p (D₁ b \ J k) (c b k τ)) ∧
        ∀ τ, IsFormOn p (rest Q \ D₁ b) (Γ b τ)) ∧
      ∀ σ ∈ selOf J s Q, ∀ x,
        e σ x = ∑ b, (∑ k ∈ Finset.univ.filter (fun k => J k ⊆ D₁ b),
            g k x * c b k (σ.filter fun k => J k ∈ Q₁ b) x) *
          Γ b (σ.filter fun k => J k ∉ Q₁ b) x := by
  classical
  obtain ⟨n', Q₁', D₁', β, γ, hn', hshape, hε⟩ := hN
  obtain ⟨A₀, hA₀⟩ := hQ
  set S' : Finset κ := Finset.univ.filter fun k => J k ⊆ rest Q with hS'
  have hS'R : ∀ k ∈ S', J k ⊆ rest Q := fun k hk => (Finset.mem_filter.1 hk).2
  have hg' : ∀ k ∈ S', IsFormOn p (upS Q (rest Q) (J k))
      (fun x' : (∀ i', EG p G κ Q (rest Q) i') => g k (Psi x')) :=
    fun k hk => fo_up (hg k) (hS'R k hk)
  have hcard : ∀ k ∈ S', 2 ≤ (upS Q (rest Q) (J k)).card ∧
      (Sum.inl ⟨A₀, hA₀⟩ : ES Q (rest Q)) ∉ upS Q (rest Q) (J k) := by
    intro k hk
    refine ⟨?_, not_mem_upS_inl _⟩
    have h1 : (J k).card ≤ (upS Q (rest Q) (J k)).card := by
      refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ rest Q then Sum.inr ⟨i, h⟩
        else Sum.inl ⟨A₀, hA₀⟩) (fun i hi => ?_) (fun i hi j hj hij => ?_)
      · have hi' : i ∈ J k := hi
        beta_reduce
        rw [dif_pos (hS'R k hk hi')]
        exact mem_upS_inr.2 hi'
      · have hi' : i ∈ J k := hi
        have hj' : j ∈ J k := hj
        beta_reduce at hij
        rw [dif_pos (hS'R k hk hi'), dif_pos (hS'R k hk hj')] at hij
        exact congrArg Subtype.val (Sum.inr_injective hij)
    exact (h2 k).trans h1
  obtain ⟨n, D, γ', Γ', hn, hD, hX⟩ := hOS (EG p G κ Q (rest Q)) κ
    (fun k => upS Q (rest Q) (J k)) (fun k x' => g k (Psi x')) S' (Sum.inl ⟨A₀, hA₀⟩)
    (Xof J s Q e) n' hg' hcard (fun A' _ => slope_eff hg h2 hsl A') (idl_Xof hg he)
    (pr_Xof Q₁' D₁' β γ hshape hε)
  have hex : ∀ b, ∃ ψ : κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p,
      (∀ k ∈ S', upS Q (rest Q) (J k) ⊆ D b →
        IsFormOn p (D b \ upS Q (rest Q) (J k)) (ψ k)) ∧
      ∀ x', γ' b x' = ∑ k ∈ S'.filter (fun k => upS Q (rest Q) (J k) ⊆ D b),
        g k (Psi x') * ψ k x' := by
    intro b
    obtain ⟨ψ, h1, h2'⟩ := (hD b).2.2.1
    exact ⟨ψ, h1, fun x' => h2' x' (onS_top _ _)⟩
  choose ψ' hψ'f hψ'x using hex
  have heform : ∀ σ ∈ selOf J s Q, IsFormOn p (rest Q) (e σ) := fun σ hσ =>
    idl_isForm (fun k _ => hg k) (he σ hσ)
  have hfilt : ∀ b, S'.filter (fun k => upS Q (rest Q) (J k) ⊆ D b) =
      Finset.univ.filter (fun k => J k ⊆ dnS (D b)) := by
    intro b
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS']
    constructor
    · rintro ⟨h1, h3⟩
      exact (upS_sub_iff h1 _).1 h3
    · intro h
      have h1 : J k ⊆ rest Q := h.trans (dnS_sub _)
      exact ⟨h1, (upS_sub_iff h1 _).2 h⟩
  refine ⟨n, fun b => dnQ (D b), fun b => dnS (D b),
    fun b k τ x => ψ' b k (Phi p Q (rest Q) J τ x),
    fun b τ x => Γ' b (Phi p Q (rest Q) J τ x), ?_, fun b => ⟨dnQ_sub _, dnS_sub _, ?_, ?_, ?_, ?_⟩,
    fun σ hσ x => ?_⟩
  · calc (n : ℝ) ≤ C * n' := hn
      _ ≤ C * N := mul_le_mul_of_nonneg_left hn' hC
  · obtain ⟨i', hi'⟩ := (hD b).1
    cases i' with
    | inl A => exact Or.inl ⟨A.1, mem_dnQ.2 ⟨A.2, hi'⟩⟩
    | inr i => exact Or.inr ⟨i.1, mem_dnS.2 ⟨i.2, hi'⟩⟩
  · obtain ⟨i', hi'⟩ := (hD b).2.1
    rw [Finset.mem_compl] at hi'
    cases i' with
    | inl A =>
      refine Or.inl ⟨A.1, Finset.mem_sdiff.2 ⟨A.2, fun h => ?_⟩⟩
      obtain ⟨_, h3⟩ := mem_dnQ.1 h
      exact hi' h3
    | inr i =>
      refine Or.inr ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, fun h => ?_⟩⟩
      obtain ⟨_, h3⟩ := mem_dnS.1 h
      exact hi' h3
  · intro k τ hk
    have hkR : J k ⊆ rest Q := hk.trans (dnS_sub _)
    have hkS : k ∈ S' := Finset.mem_filter.2 ⟨Finset.mem_univ k, hkR⟩
    have h4 := fo_down (J := J) (hψ'f b k hkS ((upS_sub_iff hkR _).2 hk)) τ
    rw [dnS_sdiff, dnS_upS hkR] at h4
    exact h4
  · intro τ
    have h4 := fo_down (J := J) (hD b).2.2.2 τ
    rw [dnS_compl] at h4
    exact h4
  · rw [← Xof_Phi hσ (heform σ hσ) x, hX]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    · rw [hψ'x, hfilt]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : J k ⊆ dnS (D b) := (Finset.mem_filter.1 hk).2
      have hkR : J k ⊆ rest Q := hk'.trans (dnS_sub _)
      have hkS : k ∈ S' := Finset.mem_filter.2 ⟨Finset.mem_univ k, hkR⟩
      rw [form_Psi_Phi (hg k) hkR]
      congr 1
      refine Phi_agree (hψ'f b k hkS ((upS_sub_iff hkR _).2 hk')) (fun A hA hAD k' => ?_) x
      have hAq : A ∈ dnQ (D b) := mem_dnQ.2 ⟨hA, (Finset.mem_sdiff.1 hAD).1⟩
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hAq⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
    · refine Phi_agree (hD b).2.2.2 (fun A hA hAD k' => ?_) x
      have hAq : A ∉ dnQ (D b) := by
        intro h
        obtain ⟨_, h3⟩ := mem_dnQ.1 h
        exact Finset.mem_compl.1 hAD h3
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hAq⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩

end Eff

end RestrictedKAP.PIT.Gen.SyzBox
