module

public import RestrictedAPInverse.Mil26F.BiasedSystemMainDual
public import RestrictedAPInverse.Mil26F.BiasedSystemMainFreiman
public import RestrictedAPInverse.Mil26F.Phase1MainBound

/-!
# [Mil26] §6: the Freiman multihomomorphism step of `biasedsystemmm`

Freiman multihomomorphism step of `biasedsystemmm` ([Mil26] L1482-L1484): `biased_freiman_multihom`.

The `k` spaces of Theorem 4 are `GO i₀ G₀ G`: `G_0` at `none` and `G_j` (`j ≠ i₀`) at `some j`, indexed by
`Option {j // j ≠ i₀}`, so that `∏_o GO o ≃ G_0 × G_{[k-1]}` (`optEquiv`). The Freiman multihomomorphism is the dot-product map
`dotOpt f u = A(u_0, u_{[k-1]})` of `BiasedSystemMainDual`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Opt

variable {ι : Type} [DecidableEq ι] (i₀ : ι) (G₀ : Type) (G : ι → Type)

/-- The `k` spaces of Theorem 4 in `biasedsystemmm`: `G_0` (at `none`) and `G_j`, `j ≠ i₀` (at `some j`). -/
def GO : Option {j : ι // j ≠ i₀} → Type
  | none => G₀
  | some j => G j.1

instance GO.instAddCommGroup [AddCommGroup G₀] [∀ i, AddCommGroup (G i)] : ∀ o, AddCommGroup (GO i₀ G₀ G o)
  | none => inferInstanceAs (AddCommGroup G₀)
  | some j => inferInstanceAs (AddCommGroup (G j.1))

instance GO.instModule (p : ℕ) [AddCommGroup G₀] [∀ i, AddCommGroup (G i)] [Module (ZMod p) G₀]
    [∀ i, Module (ZMod p) (G i)] : ∀ o, Module (ZMod p) (GO i₀ G₀ G o)
  | none => inferInstanceAs (Module (ZMod p) G₀)
  | some j => inferInstanceAs (Module (ZMod p) (G j.1))

instance GO.instFintype [Fintype G₀] [∀ i, Fintype (G i)] : ∀ o, Fintype (GO i₀ G₀ G o)
  | none => inferInstanceAs (Fintype G₀)
  | some j => inferInstanceAs (Fintype (G j.1))

/-- `∏_{o} GO o ≃ G_0 × G_{[k-1]}`. -/
def optEquiv : (∀ o, GO i₀ G₀ G o) ≃ G₀ × PP G i₀ := Equiv.piOptionEquivProd

end Opt

section OptLemmas

variable {ι : Type} [DecidableEq ι] (i₀ : ι) {G₀ : Type} {G : ι → Type}

lemma optEquiv_apply (u : ∀ o, GO i₀ G₀ G o) :
    optEquiv i₀ G₀ G u = (u none, fun j => u (some j)) := rfl

lemma optEquiv_symm_apply_none (q : G₀ × PP G i₀) : (optEquiv i₀ G₀ G).symm q none = q.1 := rfl

lemma optEquiv_symm_apply_some (q : G₀ × PP G i₀) (j : {j : ι // j ≠ i₀}) :
    (optEquiv i₀ G₀ G).symm q (some j) = q.2 j := rfl

lemma optEquiv_update_none (u : ∀ o, GO i₀ G₀ G o) (a : GO i₀ G₀ G none) :
    optEquiv i₀ G₀ G (Function.update u none a) = (a, (optEquiv i₀ G₀ G u).2) := by
  refine Prod.ext ?_ ?_
  · exact Function.update_self (β := fun o => GO i₀ G₀ G o) none a u
  · funext j
    exact Function.update_of_ne (β := fun o => GO i₀ G₀ G o) (Option.some_ne_none j) a u

lemma optEquiv_update_some (u : ∀ o, GO i₀ G₀ G o) (j : {j : ι // j ≠ i₀}) (a : GO i₀ G₀ G (some j)) :
    optEquiv i₀ G₀ G (Function.update u (some j) a) =
      ((optEquiv i₀ G₀ G u).1, Function.update (optEquiv i₀ G₀ G u).2 j a) := by
  refine Prod.ext ?_ ?_
  · exact Function.update_of_ne (β := fun o => GO i₀ G₀ G o) (Option.some_ne_none j).symm a u
  · funext j'
    by_cases h : j' = j
    · subst h
      simp [optEquiv_apply, Function.update]
      rfl
    · have h' : some j' ≠ some j := fun e => h (Option.some_injective _ e)
      simp [optEquiv_apply, Function.update, h]
      rfl

lemma optEquiv_symm_update_none (x : G₀) (a : GO i₀ G₀ G none) (w : PP G i₀) :
    (optEquiv i₀ G₀ G).symm (a, w) = Function.update ((optEquiv i₀ G₀ G).symm (x, w)) none a := by
  apply (optEquiv i₀ G₀ G).injective
  rw [optEquiv_update_none]
  simp
  rfl

lemma optEquiv_symm_update_some (x : G₀) (w : PP G i₀) (j : {j : ι // j ≠ i₀}) (a : GO i₀ G₀ G (some j)) :
    (optEquiv i₀ G₀ G).symm (x, Function.update w j a) =
      Function.update ((optEquiv i₀ G₀ G).symm (x, w)) (some j) a := by
  apply (optEquiv i₀ G₀ G).injective
  rw [optEquiv_update_some]
  simp

end OptLemmas

section Freiman

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {G₀ : Type} [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
  (i₀ : ι)

/-- The dot-product map `A` as a function on `∏_o GO o` (the point `(x, w) ↦ A(x, w)`). -/
def dotOpt (f : G₀ → (∀ i, G i) → ZMod p) (u : ∀ o, GO i₀ G₀ G o) : Module.Dual (ZMod p) (G i₀) :=
  dotMap i₀ f (optEquiv i₀ G₀ G u).1 (optEquiv i₀ G₀ G u).2

lemma mem_optSet {Y₀ : Finset (G₀ × PP G i₀)} {u : ∀ o, GO i₀ G₀ G o} :
    u ∈ (Y₀.map (optEquiv i₀ G₀ G).symm.toEmbedding : Finset (∀ o, GO i₀ G₀ G o)) ↔ optEquiv i₀ G₀ G u ∈ Y₀ := by
  simp [Finset.mem_map_equiv]

/-- The fibrewise Freiman property in `x` and the additivity of `A(x, ·)` give a Freiman multihomomorphism on `∏_o GO o`. -/
lemma dotOpt_isFreiman {f : G₀ → (∀ i, G i) → ZMod p} {X : Finset G₀} (hf : ∀ x ∈ X, IsFormOn p Finset.univ (f x))
    (Y₀ : Finset (G₀ × PP G i₀)) (hY : ∀ y ∈ Y₀, y.1 ∈ X)
    (hfib : ∀ (w : PP G i₀) (x₁ x₂ x₃ x₄ : G₀), x₁ + x₂ = x₃ + x₄ → (x₁, w) ∈ Y₀ → (x₂, w) ∈ Y₀ → (x₃, w) ∈ Y₀ →
      (x₄, w) ∈ Y₀ → dotMap i₀ f x₁ w + dotMap i₀ f x₂ w = dotMap i₀ f x₃ w + dotMap i₀ f x₄ w) :
    IsFreimanMultihom ((Y₀.map (optEquiv i₀ G₀ G).symm.toEmbedding : Finset (∀ o, GO i₀ G₀ G o)) :
      Set (∀ o, GO i₀ G₀ G o)) (dotOpt i₀ f) := by
  intro d u a₁ a₂ a₃ a₄ hq h1 h2 h3 h4
  simp only [Finset.mem_coe, mem_optSet] at h1 h2 h3 h4
  cases d with
  | none =>
    simp only [optEquiv_update_none] at h1 h2 h3 h4
    simp only [dotOpt, optEquiv_update_none]
    exact hfib _ a₁ a₂ a₃ a₄ hq h1 h2 h3 h4
  | some j =>
    simp only [optEquiv_update_some] at h1 h2 h3 h4
    simp only [dotOpt, optEquiv_update_some]
    have hx := hf _ (hY _ h1)
    have e12 := dotMap_add_coord i₀ hx (optEquiv i₀ G₀ G u).2 j a₁ a₂
    have e34 := dotMap_add_coord i₀ hx (optEquiv i₀ G₀ G u).2 j a₃ a₄
    have e : dotMap i₀ f (optEquiv i₀ G₀ G u).1 (Function.update (optEquiv i₀ G₀ G u).2 j (a₁ + a₂)) =
        dotMap i₀ f (optEquiv i₀ G₀ G u).1 (Function.update (optEquiv i₀ G₀ G u).2 j (a₃ + a₄)) := by rw [hq]
    exact e12.symm.trans (e.trans e34)

end Freiman

section Node

lemma qpLower_one_eq_rpow {c : ℝ} (hc : 0 < c) (D : ℝ) : qpLower D 1 c = (c / 2) ^ D := by
  unfold qpLower
  rw [Real.rpow_one]
  exact exp_neg_mul_log hc D

/-- `(c/2)^{D}` with `D = 8 (C + 1)` is at most `(c⁸/2)^{C+1}`. -/
lemma rpow_half_le {c : ℝ} (hc : 0 < c) {C : ℝ} (hC : 0 ≤ C) :
    (c / 2) ^ (8 * (C + 1)) ≤ (c ^ 8 / 2) ^ (C + 1) := by
  have h1 : (c / 2) ^ (8 * (C + 1)) = ((c / 2) ^ (8 : ℕ)) ^ (C + 1) := by
    rw [Real.rpow_mul (by positivity)]
    congr 1
    exact_mod_cast Real.rpow_natCast (c / 2) 8
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  rw [div_pow]
  have : (0 : ℝ) < c ^ 8 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

open Classical in
/-- **The Freiman multihomomorphism step of `biasedsystemmm`** ([Mil26] L1482-L1484). There are `C, e > 0` (depending on `p` only) such that
for a system `f` of forms (`f_x`, `x ∈ X`) satisfying the corrected display `DirAddQuadsBoundCorr p c X f`
(`eq:diraddquadsmultbogaux`), the dot-product map `A` (`dotOpt`, `A(x, y_{[k-1]})·y_k = f_x(y_{[k]})`) is a Freiman
multihomomorphism on a set `Y ⊆ X × G_{[k-1]}` (viewed in `G_0 × ∏_{j ≠ i₀} G_j = ∏_{o} GO o`) of size at least
`qpLower C e c |G_{[0,k-1]}|` (`= exp(-log^{O(1)}(2c⁻¹))`). The distinguished coordinate `i₀` plays the role of `G_k`. -/
theorem biased_freiman_multihom (p : ℕ) [Fact p.Prime] :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        (ι : Type) [DecidableEq ι] [Fintype ι] (G : ι → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (i₀ : ι)
        (X : Finset G₀) (f : G₀ → (∀ i, G i) → ZMod p) (c : ℝ), 0 < c →
        (∀ x ∈ X, IsFormOn p Finset.univ (f x)) → DirAddQuadsBoundCorr p c X f →
        ∃ Y : Finset (G₀ × PP G i₀), (∀ y ∈ Y, y.1 ∈ X) ∧
          qpLower C e c * ((Fintype.card G₀ : ℝ) * Fintype.card (PP G i₀)) ≤ Y.card ∧
          IsFreimanMultihom ((Y.map (optEquiv i₀ G₀ G).symm.toEmbedding : Finset (∀ o, GO i₀ G₀ G o)) :
            Set (∀ o, GO i₀ G₀ G o)) (dotOpt i₀ f) := by
  obtain ⟨C₁, hC₁, H⟩ := freiman_fibre_core p
  refine ⟨8 * (C₁ + 1), 1, by positivity, one_pos, ?_⟩
  intro G₀ _ _ _ ι _ _ G _ _ _ i₀ X f c hc hf hQ
  let _ : Fintype (Module.Dual (ZMod p) (G i₀)) := dualFintype (G i₀)
  have hcount := count_of_dirAddQuads i₀ c X f hf hQ
  obtain ⟨Y, hYX, hYcard, hfib⟩ := H G₀ (PP G i₀) (Module.Dual (ZMod p) (G i₀)) X (dotMap i₀ f) (c ^ 8)
    (by positivity) hcount
  refine ⟨Y, hYX, ?_, dotOpt_isFreiman i₀ hf Y hYX hfib⟩
  refine le_trans ?_ hYcard
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [qpLower_one_eq_rpow hc]
  exact rpow_half_le hc hC₁.le

end Node

end RestrictedAPInverse.Mil26F
