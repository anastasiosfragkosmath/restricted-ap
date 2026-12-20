module

public import RestrictedKAP.PIT.GenPS2

/-!
# The parameter-slot lemma: Steps 2-4 (capture with a label slot, restoring, lifting)

Reference: [R] = `thm14_reinsertion.tex`, Lemma 3.5, Steps 2-4.

The label slot `λ` of [R] is realized on the generator-free slot `i₀` itself: the spaces are
enlarged to `G2 i = G i × 𝔽^κ`; the old forms see the first component, the labels are the second
component at the slot `i₀`.  A tuple `(P_k)_{k ∈ T}` at the support `I ∌ i₀`, with the slot `i₀`
fixed to `x`, becomes the form `∑_k c_k P_k(·, x)` on the slots `I^c` of `G2`.

* `ps_cap_apply` : Step 2: the capture hypothesis applied to the forms of a spanning family
  `bs` of the parameters.
* `ps_restore` : Steps 3-4: the tuple rank on the whole spaces from the output of the capture.
* `ps_capture` : Steps 2-4 together.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenPS
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree RestrictedKAP.PIT.GenRIn
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_ker)

/-- The enlarged spaces. -/
abbrev G2 (p : ℕ) {ι : Type} (G : ι → Type) (κ : Type) : ι → Type := fun i => G i × (κ → ZMod p)

section Defs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}

/-- The first components. -/
def phi (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] (κ : Type) : ∀ i, G2 p G κ i →ₗ[ZMod p] G i :=
  fun i => LinearMap.fst _ _ _

/-- The inclusions. -/
def inlL (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] (κ : Type) : ∀ i, G i →ₗ[ZMod p] G2 p G κ i :=
  fun i => LinearMap.inl _ _ _

/-- The point `(z, 0)` with the label `c` at the slot `i₀`. -/
def xp (i₀ : ι) (c : κ → ZMod p) (z : ∀ i, G i) : ∀ i, G2 p G κ i :=
  Function.update (smap (inlL p G κ) z) i₀ (0, c)

/-- The coordinate labels. -/
def eu [DecidableEq κ] (p : ℕ) (u : κ) : κ → ZMod p := fun j => if u = j then 1 else 0

theorem xp_self (i₀ : ι) (c : κ → ZMod p) (z : ∀ i, G i) : xp i₀ c z i₀ = (0, c) := by
  simp [xp]

theorem xp_ne (i₀ : ι) (c : κ → ZMod p) (z : ∀ i, G i) {i : ι} (hi : i ≠ i₀) :
    xp i₀ c z i = (z i, 0) := by
  simp only [xp, Function.update_of_ne hi]
  rfl

theorem xp_phi_update (i₀ : ι) (c : κ → ZMod p) (z : ∀ i, G i) (b : G i₀) :
    Function.update (smap (phi p G κ) (xp i₀ c z)) i₀ b = Function.update z i₀ b := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    show (xp i₀ c z i).1 = z i
    rw [xp_ne i₀ c z hi]

theorem xp_phi_out (i₀ : ι) (c : κ → ZMod p) (z : ∀ i, G i) {B : Finset ι}
    {F : (∀ i, G i) → ZMod p} (hF : IsFormOn p B F) (hB : i₀ ∉ B) :
    F (smap (phi p G κ) (xp i₀ c z)) = F z := by
  refine hF.1 _ _ fun i hi => ?_
  have hne : i ≠ i₀ := fun e => hB (e ▸ hi)
  show (xp i₀ c z i).1 = z i
  rw [xp_ne i₀ c z hne]

theorem fo_xp (i₀ : ι) (c : κ → ZMod p) {B : Finset ι} {F : (∀ i, G2 p G κ i) → ZMod p}
    (hF : IsFormOn p B F) : IsFormOn p (B \ {i₀}) (fun z : ∀ i, G i => F (xp i₀ c z)) :=
  fo_smap (inlL p G κ) (fo_fix hF i₀ ((0 : G i₀), c))

theorem xp_out (i₀ : ι) (c : κ → ZMod p) (z : ∀ i, G i) {B : Finset ι}
    {F : (∀ i, G2 p G κ i) → ZMod p} (hF : IsFormOn p B F) (hB : i₀ ∉ B) :
    F (xp i₀ c z) = F (xp i₀ 0 z) := by
  unfold xp
  rw [fo_update_out hF hB, fo_update_out hF hB]

theorem xp_lin [Fintype κ] [DecidableEq κ] (i₀ : ι) (c : κ → ZMod p) (z : ∀ i, G i)
    {B : Finset ι} {F : (∀ i, G2 p G κ i) → ZMod p} (hF : IsFormOn p B F) (hB : i₀ ∈ B) :
    F (xp i₀ c z) = ∑ u, c u * F (xp i₀ (eu p u) z) := by
  have hl := lin_of_form hF hB (smap (inlL p G κ) z)
  set ℓ : (κ → ZMod p) →ₗ[ZMod p] ZMod p :=
    hl.mk' _ ∘ₗ LinearMap.inr (ZMod p) (G i₀) (κ → ZMod p) with hℓ
  have h1 := LinearMap.pi_apply_eq_sum_univ ℓ c
  exact h1

/-- Linearity of a form in one slot, for a combination. -/
theorem lin_comb {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι}
    (hi : i ∈ I) (z : ∀ i, G i) {t : ℕ} (c : Fin t → ZMod p) (b : Fin t → G i) :
    f (Function.update z i (∑ s, c s • b s)) = ∑ s, c s * f (Function.update z i (b s)) := by
  have hl := lin_of_form hf hi z
  have e1 : (hl.mk' _) (∑ s, c s • b s) = ∑ s, c s * (hl.mk' _) (b s) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
  exact e1

end Defs

section Capture

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {S : Finset κ} {i₀ : ι} {P : κ → (∀ i, G i) → ZMod p} {I : Finset ι}

set_option maxHeartbeats 1600000 in
/-- **[R, Lemma 3.5], Step 2**: the capture hypothesis applied to the tuple forms of a family
`bs` of parameters all of whose combinations satisfy the pointwise statement. -/
theorem ps_cap_apply (hi₀I : i₀ ∉ I) (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (hne : ∀ k ∈ S, (J k).Nonempty)
    (un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hun : ∀ i k (x : ∀ i, G i), un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0)
    {L Lc Cc : ℝ} (hLc : Lc ≤ L) (hsl : ∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L)
    (hcap : CapI p ι Iᶜ.card Lc Cc)
    (hP : ∀ k ∈ S.filter (fun k => J k = I), IsFormOn p Iᶜ (P k))
    {κ' : Type} (ν : G i₀ →ₗ[ZMod p] (κ' → ZMod p)) (R : ℕ)
    (hpt : ∀ x, ν x = 0 →
      ∃ (r' : ℕ) (_ : r' ≤ R) (Cs : Fin r' → Finset ι)
        (b : Fin r' → κ → (∀ i, G i) → ZMod p) (γ : Fin r' → (∀ i, G i) → ZMod p)
        (Q : κ → (∀ i, G i) → ZMod p),
        (∀ s, (Cs s).Nonempty ∧ Cs s ⊆ Iᶜ.erase i₀ ∧
          (∀ k, IsFormOn p (Iᶜ.erase i₀ \ Cs s) (b s k)) ∧ IsFormOn p (Cs s) (γ s)) ∧
        (∀ k ∈ S.filter (fun k => J k = I), Q k ∈ Idl J g S (Iᶜ.erase i₀) (tb p G)) ∧
        ∀ k ∈ S.filter (fun k => J k = I), ∀ z,
          P k (Function.update z i₀ x) = Q k z + ∑ s, b s k z * γ s z)
    {t : ℕ} (bs : Fin t → G i₀) (hbs : ∀ c : Fin t → ZMod p, ν (∑ s, c s • bs s) = 0) :
    ∃ (K' : Bx p (G2 p G κ)) (m : ℕ) (Jm : Fin m → Finset ι)
      (gm : Fin m → (∀ i, G2 p G κ i) → ZMod p),
      (∀ s, Jm s ⊂ Iᶜ ∧ 2 ≤ (Jm s).card ∧ IsFormOn p (Jm s) (gm s)) ∧
      ((∑ i ∈ Iᶜ, cdim ((LinearMap.ker (un i)).comap (phi p G κ i)) (K' i) : ℕ) : ℝ) + m ≤
        Cc * R ∧
      ∀ s, ∃ (ψl : κ → (∀ i, G2 p G κ i) → ZMod p) (ψm : Fin m → (∀ i, G2 p G κ i) → ZMod p),
        (∀ l ∈ (S.filter fun k => 2 ≤ (J k).card).filter (fun k => J k ⊂ Iᶜ),
          IsFormOn p (Iᶜ \ J l) (ψl l)) ∧
        (∀ t, IsFormOn p (Iᶜ \ Jm t) (ψm t)) ∧
        ∀ X, OnS Iᶜ K' X →
          ∑ k ∈ S.filter (fun k => J k = I),
              (X i₀).2 k * P k (Function.update (smap (phi p G κ) X) i₀ (bs s)) =
            ∑ l ∈ (S.filter fun k => 2 ≤ (J k).card).filter (fun k => J k ⊂ Iᶜ),
                g l (smap (phi p G κ) X) * ψl l X + ∑ t, gm t X * ψm t X := by
  classical
  set A : Finset ι := Iᶜ with hA
  set T := S.filter (fun k => J k = I) with hT
  have hi₀A : i₀ ∈ A := Finset.mem_compl.2 hi₀I
  set φ := phi p G κ with hφ
  set U : Bx p G := fun i => LinearMap.ker (un i) with hU
  set K : Bx p (G2 p G κ) := fun i => (U i).comap (φ i) with hK
  set g₂ : κ → (∀ i, G2 p G κ i) → ZMod p := fun k X => g k (smap φ X) with hg₂
  set S₂ := S.filter (fun k => 2 ≤ (J k).card) with hS₂
  set f : Fin t → (∀ i, G2 p G κ i) → ZMod p := fun s X =>
    ∑ k ∈ T, (X i₀).2 k * P k (Function.update (smap φ X) i₀ (bs s)) with hf_def
  have hlab : ∀ k, IsFormOn p {i₀} (fun X : ∀ i, G2 p G κ i => (X i₀).2 k) := fun k =>
    fo_slot (p := p) (G := G2 p G κ) i₀
      ((LinearMap.proj k : (κ → ZMod p) →ₗ[ZMod p] ZMod p) ∘ₗ
        LinearMap.snd (ZMod p) (G i₀) (κ → ZMod p))
  have hdis : ∀ B : Finset ι, Disjoint ({i₀} : Finset ι) (B \ {i₀}) := fun B =>
    Finset.disjoint_sdiff
  have hf : ∀ s, IsFormOn p A (f s) := by
    intro s
    refine fo_sum _ _ fun k hk => ?_
    exact fo_mul (hdis A) (Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 hi₀A))
      (hlab k) (fo_smap φ (fo_fix (hP k hk) i₀ (bs s)))
  -- slopes
  have hslope : ∀ A', A' ⊂ A → 2 ≤ A'.card → Slope J g₂ S₂ A' K Lc := by
    intro A' _ hA' W hW hpos
    have hW' : ∀ c ∈ W, ∀ k, ¬ (k ∈ S ∧ J k = A') → c k = 0 := by
      intro c hc k hk
      refine hW c hc k fun hk' => hk ⟨(Finset.mem_filter.1 hk'.1).1, hk'.2⟩
    obtain ⟨c, hc, hr⟩ := hsl A' hA' W hW' hpos
    refine ⟨c, hc, fun r hrel => lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hLc (Nat.cast_nonneg _)) (hr r ?_)⟩
    have h1 := relLE_smap (inlL p G κ) (Y' := U)
      (fun i y hy => Submodule.mem_comap.2 (by exact hy)) hrel
    have h2 : RelLE J g S₂ A' U (fun x => ∑ k ∈ S₂, c k * g k x) r := h1
    have h3 := relLE_unary (Finset.filter_subset _ S) hg un hun hA'
      (fo_label (fun k hk => hg k (Finset.mem_filter.1 hk).1) (hW c hc)) h2
    refine h3.congr fun x _ => ?_
    refine (Finset.sum_subset (Finset.filter_subset _ S) fun k hkS hk2 => ?_).symm
    rw [hW c hc k (fun h => hk2 h.1), zero_mul]
  -- relative ranks of the combinations
  have hrelc : ∀ c : Fin t → ZMod p, RelLE J g₂ S₂ A K (fun X => ∑ s, c s * f s X) R := by
    intro c
    set x : G i₀ := ∑ s, c s • bs s with hx
    obtain ⟨r', hr', Cs, b, γ, Q, hCs, hQ, hPx⟩ := hpt x (hbs c)
    have hlin : ∀ k ∈ T, ∀ z : ∀ i, G i, P k (Function.update z i₀ x) =
        ∑ s, c s * P k (Function.update z i₀ (bs s)) := fun k hk z =>
      lin_comb (hP k hk) hi₀A z c bs
    refine ⟨fun X => ∑ k ∈ T, (X i₀).2 k * Q k (smap φ X),
      fun X => ∑ s : Fin r', γ s (smap φ X) * ∑ k ∈ T, (X i₀).2 k * b s k (smap φ X),
      ?_, ?_, fun X _ => ?_⟩
    · refine idl_sum T _ fun k hk => ?_
      have q1 : Q k ∈ Idl J g S (A.erase i₀) U :=
        idl_mono (fun k hk _ => hk) (fun _ => le_top) (hQ k hk)
      have q2 := idl_drop_unary hne un hun (fun i => le_rfl) q1
      have q3 := idl_smap φ (Y' := K) (fun i y hy => Submodule.mem_comap.1 hy) q2
      have q4 := idl_mul (S' := S₂.filter (fun k => J k ⊂ A)) (Y' := K) (A' := A) q3 (hlab k)
        (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i₀ A))
        (by
          ext a
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro (⟨_, h⟩ | rfl)
            · exact h
            · exact hi₀A
          · intro h
            by_cases ha : a = i₀
            · exact Or.inr ha
            · exact Or.inl ⟨ha, h⟩)
        (fun l hl hlA => Finset.mem_filter.2 ⟨hl,
          hlA.trans (Finset.erase_subset _ _), fun h => Finset.notMem_erase i₀ A (hlA (h hi₀A))⟩)
        (fun _ => le_rfl)
      exact idl_congr q4 fun X _ => mul_comm _ _
    · refine ⟨r', hr', Cs, fun s X => γ s (smap φ X),
        fun s X => ∑ k ∈ T, (X i₀).2 k * b s k (smap φ X), fun s => ?_, fun X => rfl⟩
      obtain ⟨c1, c2, c3, c4⟩ := hCs s
      have hi₀C : i₀ ∉ Cs s := fun h => Finset.notMem_erase i₀ A (c2 h)
      refine ⟨c2.trans (Finset.erase_subset _ _), c1,
        ⟨i₀, Finset.mem_sdiff.2 ⟨hi₀A, hi₀C⟩⟩, fo_smap φ c4, fo_sum _ _ fun k _ => ?_⟩
      refine fo_mul (A := {i₀}) (B := A.erase i₀ \ Cs s) ?_ ?_ (hlab k) (fo_smap φ (c3 k))
      · rw [Finset.disjoint_singleton_left]
        intro h
        exact Finset.notMem_erase i₀ A (Finset.mem_sdiff.1 h).1
      · ext a
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨⟨_, h⟩, h'⟩)
          · exact ⟨hi₀A, hi₀C⟩
          · exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          by_cases ha : a = i₀
          · exact Or.inl ha
          · exact Or.inr ⟨⟨ha, h⟩, h'⟩
    · have e1 : ∑ s, c s * f s X =
          ∑ k ∈ T, (X i₀).2 k * P k (Function.update (smap φ X) i₀ x) := by
        simp only [hf_def, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hlin k hk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      have e2 : ∀ k ∈ T, (X i₀).2 k * P k (Function.update (smap φ X) i₀ x) =
          (X i₀).2 k * Q k (smap φ X) +
            ∑ s, γ s (smap φ X) * ((X i₀).2 k * b s k (smap φ X)) := by
        intro k hk
        rw [hPx k hk, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun s _ => by ring
      beta_reduce
      rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
  obtain ⟨K', m, Jm, gm, hK'le, hK'out, hJm, hbound, hfmem⟩ :=
    hcap (G2 p G κ) κ J g₂ S₂ K A rfl (fun k hk => fo_smap φ (hg k (Finset.mem_filter.1 hk).1))
      (fun k hk => (Finset.mem_filter.1 hk).2) hslope t f R hf hrelc
  refine ⟨K', m, Jm, gm, hJm, hbound, fun s => ?_⟩
  obtain ⟨ψ, hψ, hfe⟩ := hfmem s
  refine ⟨fun l => ψ (Sum.inl l), fun t => ψ (Sum.inr t), fun l hl => ?_, fun t => ?_,
    fun X hX => ?_⟩
  · exact hψ (Sum.inl l) (Finset.inl_mem_disjSum.2 hl) (Finset.mem_filter.1 hl).2.1
  · exact hψ (Sum.inr t) (Finset.inr_mem_disjSum.2 (Finset.mem_univ t)) (hJm t).1.1
  · have h1 := hfe X hX
    rw [Finset.filter_true_of_mem (by
      rintro (l | t) hk
      · exact (Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hk)).2.1
      · exact (hJm t).1.1), Finset.sum_disjSum] at h1
    exact h1

end Capture

end RestrictedKAP.PIT.GenPS
