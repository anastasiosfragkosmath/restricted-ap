module

public import RestrictedKAP.PIT.GenRIn5

/-!
# The parameter-slot lemma: tools

Reference: [R] = `thm14_reinsertion.tex`, Lemma 3.5.

* `smap φ` : slotwise linear substitution along `φ i : G' i →ₗ G i`; forms, ideals, partition
  ranks and relative ranks pull back (`fo_smap`, `idl_smap`, `prOn_smap`, `relLE_smap`).
* `cdim_comap'` : codimension under a preimage along a linear map between two spaces.
* `idl_drop_unary` : on the common kernel of the unaries, the unaries may be dropped from an
  ideal.
* `trk_unary` : **[G, Lemma 3.4(c)]**: the tuple rank on the common kernel of the unaries is the
  tuple rank on the whole spaces.
* `ann_decomp` : a vector orthogonal to a subspace `K ≤ 𝔽^κ` is a combination of
  `codim K` fixed vectors with coefficients linear in the vector.
* `pr_pull` : partition rank on the slots `≠ i₀` pulled back to `Fin q`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenPS
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree RestrictedKAP.PIT.GenRIn
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_anti cdim_ker cdim_inf_self)

section Smap

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G G' : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  [∀ i, AddCommGroup (G' i)] [∀ i, Module (ZMod p) (G' i)]

/-- Slotwise linear substitution. -/
def smap (φ : ∀ i, G' i →ₗ[ZMod p] G i) (X : ∀ i, G' i) : ∀ i, G i := fun i => φ i (X i)

theorem smap_update (φ : ∀ i, G' i →ₗ[ZMod p] G i) (X : ∀ i, G' i) (i : ι) (v : G' i) :
    smap φ (Function.update X i v) = Function.update (smap φ X) i (φ i v) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [smap]
  · simp [smap, Function.update_of_ne hj]

theorem fo_smap (φ : ∀ i, G' i →ₗ[ZMod p] G i) {I : Finset ι} {F : (∀ i, G i) → ZMod p}
    (hF : IsFormOn p I F) : IsFormOn p I (fun X => F (smap φ X)) := by
  refine ⟨fun X X' h => hF.1 _ _ fun i hi => ?_, fun i hi X u v => ?_⟩
  · show φ i (X i) = φ i (X' i)
    rw [h i hi]
  · simp only [smap_update, map_add]
    exact hF.2 i hi _ _ _

variable {κ : Type} {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}
  {A : Finset ι}

theorem idl_smap (φ : ∀ i, G' i →ₗ[ZMod p] G i) {Y : Bx p G} {Y' : Bx p G'}
    (hY : ∀ i, ∀ y ∈ Y' i, φ i y ∈ Y i) {α : (∀ i, G i) → ZMod p}
    (h : α ∈ Idl J g S A Y) :
    (fun X => α (smap φ X)) ∈ Idl J (fun k X => g k (smap φ X)) S A Y' := by
  obtain ⟨ψ, hψ, hα⟩ := h
  exact ⟨fun k X => ψ k (smap φ X), fun k hk hkA => fo_smap φ (hψ k hk hkA),
    fun X hX => hα _ fun i hi => hY i _ (hX i hi)⟩

theorem prOn_smap (φ : ∀ i, G' i →ₗ[ZMod p] G i) {I : Finset ι} {E : (∀ i, G i) → ZMod p}
    {r : ℕ} (h : PartitionRankOnLE p I E r) :
    PartitionRankOnLE p I (fun X => E (smap φ X)) r := by
  obtain ⟨r0, h0, As, β, γ, hA, hE⟩ := h
  refine ⟨r0, h0, As, fun s X => β s (smap φ X), fun s X => γ s (smap φ X), fun s => ?_,
    fun X => hE _⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA s
  exact ⟨h1, h2, h3, fo_smap φ h4, fo_smap φ h5⟩

theorem relLE_smap (φ : ∀ i, G' i →ₗ[ZMod p] G i) {Y : Bx p G} {Y' : Bx p G'}
    (hY : ∀ i, ∀ y ∈ Y' i, φ i y ∈ Y i) {α : (∀ i, G i) → ZMod p} {r : ℕ}
    (h : RelLE J g S A Y α r) :
    RelLE J (fun k X => g k (smap φ X)) S A Y' (fun X => α (smap φ X)) r := by
  obtain ⟨β, ε, hβ, hε, he⟩ := h
  exact ⟨fun X => β (smap φ X), fun X => ε (smap φ X), idl_smap φ hY hβ, prOn_smap φ hε,
    fun X hX => he _ fun i hi => hY i _ (hX i hi)⟩

end Smap

section Cdim

variable {F E E' : Type} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']

/-- Codimension under a preimage. -/
theorem cdim_comap' {V : Submodule F E} {V' : Submodule F E'} (M : E →ₗ[F] E')
    (hM : ∀ x ∈ V, M x ∈ V') (A : Submodule F E') : cdim V (A.comap M) ≤ cdim V' A := by
  set ℓ : E →ₗ[F] E' ⧸ (A ⊓ V') := (A ⊓ V').mkQ ∘ₗ M with hℓ
  have h1 : LinearMap.ker ℓ ≤ A.comap M := by
    intro x hx
    rw [hℓ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    exact hx.1
  have h2 := cdim_anti V h1
  rw [cdim_ker] at h2
  have h3 : V.map ℓ ≤ V'.map (A ⊓ V').mkQ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨M x, hM x hx, rfl⟩
  have h4 := cdim_ker V' (A ⊓ V').mkQ
  rw [Submodule.ker_mkQ, cdim_inf_self] at h4
  have h5 := Submodule.finrank_mono h3
  omega

end Cdim

section Unary

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {S : Finset κ}

/-- On the common kernel of the unaries, the unaries may be dropped from an ideal. -/
theorem idl_drop_unary (hne : ∀ k ∈ S, (J k).Nonempty)
    (un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hun : ∀ i k (x : ∀ i, G i), un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0)
    {A : Finset ι} {Y : Bx p G} (hY : ∀ i, Y i ≤ LinearMap.ker (un i))
    {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y) :
    α ∈ Idl J g (S.filter fun k => 2 ≤ (J k).card) A Y := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine idl_of_finset ((S.filter (fun k => J k ⊆ A)).filter (fun k => 2 ≤ (J k).card)) id ψ
    (fun k hk => ?_) (fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    exact ⟨Finset.mem_filter.2 ⟨h3, h2⟩, h4, hψ k h3 h4⟩
  · rw [hα x hx, Finset.sum_filter (s := S.filter (fun k => J k ⊆ A))]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
    by_cases h2 : 2 ≤ (J k).card
    · rw [if_pos h2]; rfl
    · rw [if_neg h2]
      have h1 : (J k).card = 1 := by
        have := Finset.card_pos.2 (hne k h3)
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      have hiA : i ∈ A := h4 (by rw [hi]; exact Finset.mem_singleton_self i)
      have h5 := hun i k x
      rw [if_pos ⟨h3, hi⟩] at h5
      have h6 : un i (x i) = 0 := LinearMap.mem_ker.1 (hY i (hx i hiA))
      rw [← h5, h6]
      simp

variable [Fintype ι] [∀ i, Fintype (G i)]

/-- **[G, Lemma 3.4(c)]**: tuple rank on the common kernel of the unaries of the list gives the
same tuple rank on the whole spaces. -/
theorem trk_unary (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hun : ∀ i k (x : ∀ i, G i), un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0)
    {I : Finset ι} {T : Finset κ} {P : κ → (∀ i, G i) → ZMod p}
    (hPf : ∀ k ∈ T, IsFormOn p Iᶜ (P k)) {r : ℕ}
    (h : TrkLE J g S I (fun i => LinearMap.ker (un i)) T P r) :
    TrkLE J g S I (tb p G) T P r := by
  obtain ⟨r0, h0, C, b, γ, Q, f, hC, hQ, hf, hP⟩ :=
    trk_lift_aux (Y := tb p G) hg hPf un (fun i y _ hy => LinearMap.mem_ker.2 hy) h
  refine ⟨r0, h0, C, b, γ, fun k x => Q k x + ∑ i ∈ Iᶜ, ∑ t, un i (x i) t * f k i t x, hC,
    fun k hk => idl_add (hQ k hk) (idl_unary un hun (fun i _ k hk _ => hk) (f k) (hf k)),
    fun k hk x hx => ?_⟩
  rw [hP k hk x hx]
  ring

end Unary

section Ann

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A vector orthogonal to a subspace `K` of `𝔽^κ` is a combination of `codim K` fixed vectors
`ρ v`, with coefficients `∑_u a v u D_u` linear in the vector. -/
theorem ann_decomp (K : Submodule (ZMod p) (κ → ZMod p)) :
    ∃ (n : ℕ) (a ρ : Fin n → κ → ZMod p), n = cdim ⊤ K ∧
      ∀ D : κ → ZMod p, (∀ c ∈ K, ∑ u, c u * D u = 0) →
        ∀ u₀, D u₀ = ∑ v, ρ v u₀ * ∑ u, a v u * D u := by
  obtain ⟨n, μ, hn, hμ⟩ := RanSteps.Three.exists_cutmap (⊤ : Submodule (ZMod p) (κ → ZMod p)) K
  obtain ⟨π', hπ'⟩ := K.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hπ : ∀ y : K, π' (y : κ → ZMod p) = y := fun y => by
    have := congrArg (fun f => f y) hπ'
    simpa using this
  set πc : (κ → ZMod p) →ₗ[ZMod p] (κ → ZMod p) := K.subtype ∘ₗ π' with hπc
  have hπcK : ∀ c, πc c ∈ K := fun c => (π' c).2
  have hπcid : ∀ c, πc (πc c) = πc c := fun c => by
    show ((π' ((π' c : K) : κ → ZMod p) : K) : κ → ZMod p) = _
    rw [hπ]
    rfl
  have hinj : Function.Injective (μ ∘ₗ (LinearMap.ker πc).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : (c : κ → ZMod p) ∈ K := hμ _ Submodule.mem_top hc
    have h2 : πc (c : κ → ZMod p) = c := by
      show ((π' (c : κ → ZMod p) : K) : κ → ZMod p) = _
      have := hπ ⟨_, h1⟩
      simp only at this
      rw [this]
    have h3 : πc (c : κ → ZMod p) = 0 := LinearMap.mem_ker.1 c.2
    exact Subtype.ext (h2.symm.trans h3)
  obtain ⟨σ', hσ'⟩ := (μ ∘ₗ (LinearMap.ker πc).subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  have hσ : ∀ c, πc c = 0 → ((σ' (μ c) : LinearMap.ker πc) : κ → ZMod p) = c := by
    intro c hc
    have := congrArg (fun f => f (⟨c, LinearMap.mem_ker.2 hc⟩ : LinearMap.ker πc)) hσ'
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] at this
    rw [this]
  -- the decomposition of `c - πc c`
  have hdec : ∀ c : κ → ZMod p, ∀ u, (c - πc c) u =
      ∑ v, μ (c - πc c) v * ((σ' (Pi.single v 1) : LinearMap.ker πc) : κ → ZMod p) u := by
    intro c u
    have h1 : πc (c - πc c) = 0 := by rw [map_sub, hπcid, sub_self]
    have h2 := hσ _ h1
    have h3 : μ (c - πc c) = ∑ v, μ (c - πc c) v • (Pi.single v 1 : Fin n → ZMod p) := by
      funext w
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← h2, h3]
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨n, fun v => ((σ' (Pi.single v 1) : LinearMap.ker πc) : κ → ZMod p),
    fun v u₀ => μ (Pi.single u₀ 1 - πc (Pi.single u₀ 1)) v, hn, fun D hD u₀ => ?_⟩
  set e : κ → ZMod p := Pi.single u₀ 1 with he
  have h1 : D u₀ = ∑ u, e u * D u := by
    rw [Finset.sum_eq_single u₀ (fun u _ hu => by rw [he, Pi.single_eq_of_ne hu, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), he, Pi.single_eq_same, one_mul]
  have h2 : ∑ u, e u * D u = ∑ u, (e - πc e) u * D u := by
    have := hD _ (hπcK e)
    have h3 : ∑ u, (e - πc e) u * D u = ∑ u, e u * D u - ∑ u, πc e u * D u := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [Pi.sub_apply]; ring
    rw [h3, this, sub_zero]
  rw [h1, h2]
  simp only [hdec e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring

end Ann

section Pull

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {q : ℕ} {e : Fin q → ι}

/-- Partition rank on the slots in the range of `e`, pulled back to `Fin q`. -/
theorem pr_pull (he : Function.Injective e) {B : Finset ι} (hB : ∀ i, i ∈ B ↔ ∃ a, e a = i)
    {E : (∀ i, G i) → ZMod p} {w : ℕ} (h : PartitionRankOnLE p B E w) :
    PartitionRankLE p (fun y : ∀ a, tb p G (e a) => E (upT e y)) w := by
  obtain ⟨r0, h0, As, β, γ, hA, hE⟩ := h
  refine ⟨r0, h0, fun s => preT e (As s), fun s y => β s (upT e y), fun s y => γ s (upT e y),
    fun s => ?_, fun y => hE _⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA s
  have hc : (preT e (As s))ᶜ = preT e (B \ As s) := by
    ext a
    simp only [Finset.mem_compl, mem_preT, Finset.mem_sdiff]
    constructor
    · intro h
      exact ⟨(hB _).2 ⟨a, rfl⟩, h⟩
    · intro h
      exact h.2
  refine ⟨?_, ?_, fo_pull (K := tb p G) he h4, ?_⟩
  · obtain ⟨i, hi⟩ := h2
    obtain ⟨a, rfl⟩ := (hB i).1 (h1 hi)
    exact ⟨a, mem_preT.2 hi⟩
  · rw [hc]
    obtain ⟨i, hi⟩ := h3
    obtain ⟨a, rfl⟩ := (hB i).1 (Finset.mem_sdiff.1 hi).1
    exact ⟨a, mem_preT.2 hi⟩
  · rw [hc]
    exact fo_pull (K := tb p G) he h5

end Pull

end RestrictedKAP.PIT.GenPS
