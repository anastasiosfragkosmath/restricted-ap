module

public import RestrictedAPInverse.GM.MultiaffineStep
public import RestrictedAPInverse.Mil26E.PassStepQPL
public import RestrictedAPInverse.Mil26E.PassStepQuad
public import RestrictedAPInverse.Mil26E.PassStepCube

/-!
# [Mil26] §2.3: from a Freiman multihomomorphism to a system of multilinear maps

Source passages (arXiv:2609.33733v2/multihom2.tex L711-L735), all in `mlmaps-pass-step-proposition`:

* `slice-affine-maps` (L718-L719): `slice_affine_maps`;
* `quadruple-density` (L720-L723): `card_goodQuads` (`PassStepQuad`);
* `multilinear-parts-zero-set` (L725-L728; not proved in the source): `card_zero_ge`, with the cube count
  `cube_count_le` (`PassStepCube`) and the identity `multilinPart_univ_sub_eq_mixedDiff` (`PassStepIdent`; the sign
  `(-1)^{|I|}` of L726 is `(-1)^{k-|I|}`);
* `mlmaps-pass-step-proposition`, first conclusion (the zero sets of `φ_{x₁} - φ_{x₂} + φ_{x₃} - φ_{x₄}`):
  `mlmaps_pass_step_part_one`.

The induction hypothesis (Theorem 4 for `k` spaces) is the explicit premise `hSTR : GM.StrFmultStmt p k`. `GM.StrFmultStmt p k`
(`RestrictedAPInverse/GM/MultiaffineStep.lean`) is the statement of the frozen `RestrictedAPInverse.Mil26.strFmult p k`
verbatim: `p` and `k` are fixed before `∃ C A`, and the spaces, `S`, `c`, `φ` are quantified after (checked against
`Frozen/Mil26/StrFmult.lean`, which is not imported). The constants of the conclusions are chosen before `G`, `H`, `A`,
`c`, `φ` (they depend only on those of `hSTR` and on `k`).

Not proved in this file, and why:

* `second-part-formula` (L730-L735) and the second conclusion of the proposition (the formula
  `φ_x(y) = φ(x, y + t) + ψ(x, y)` on `eplog(c)|G_{[k]}|` points `y`, for every `x ∈ X`, with `ψ` multiaffine and `t` independent
  of `x`): the printed step does not follow. (i) Averaging over `z` gives a `t_x` depending on `x`; one `t` for all `x ∈ X`
  can be chosen only for a dense subset `X_t ⊆ X`, after which the quadruple count (first conclusion) must be redone on
  `X_t` (it only needs the mass `∑_{x ∈ X_t} |S_x|`, so this part can be fixed). (ii) The terms `φ(x, (y+t)_I, t_{I^c})`,
  `I ≠ [k]`, are lower-arity Freiman multihomomorphisms in `(x, y_I)`; Theorem 4 (lower arity) gives one multiaffine
  `Ψ_I(x, y_I)` agreeing with each only on a dense set `E_I ⊆ G_0 × G_I` of pairs, not for each `x`. The formula needs `y` with
  `(x, y_I) ∈ E_I` for all `I ≠ [k]` simultaneously, and the events `{y : (x, y_I) ∈ E_I}` are events on overlapping
  coordinate sets, so their intersection can be empty (e.g. `I = {1}` and `I = {1, 2}`): no density bound for the
  intersection follows from the marginal densities. Smallest fix: a version that applies the lower-arity theorem to the
  successive differences `φ(x, (y+t)_I, t_{I^c}) - Ψ_I` in increasing `|I|` on the previously obtained agreement set, i.e.
  restating (2) with an agreement set of density `eplog(c)` in `G_0 × G_{[k]}` obtained by this induction; or restating
  `ψ` as a lower-order map. This is a genuine gap, not merely unwritten.
* `mlmaps-pass-step-proposition` itself is therefore not proved in this file (it is proved in corrected form in
  `PassStepFull`); `mlmaps_pass_step_part_one` is the part (1) of the statement (a different, weaker statement).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Slices

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

/-- The slice `A_x = {y_{[k]} : (x, y_{[k]}) ∈ A}` of a set `A ⊆ G_{[0,k]}` at `x ∈ G_0`. -/
def sliceSet (A : Finset (∀ i, G i)) (x : G 0) : Finset (∀ i : Fin k, G i.succ) :=
  Finset.univ.filter fun y => (Fin.cons x y : ∀ i, G i) ∈ A

lemma mem_sliceSet {A : Finset (∀ i, G i)} {x : G 0} {y : ∀ i : Fin k, G i.succ} :
    y ∈ sliceSet A x ↔ (Fin.cons x y : ∀ i, G i) ∈ A := by
  simp [sliceSet]

lemma card_pi_cons : Fintype.card (∀ i, G i) = Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (Fin.consEquiv G)).symm

lemma sum_card_sliceSet (A : Finset (∀ i, G i)) : ∑ x, (sliceSet A x).card = A.card := by
  have h1 : ∀ x, (sliceSet A x).card =
      ∑ y : ∀ i : Fin k, G i.succ, if (Fin.cons x y : ∀ i, G i) ∈ A then 1 else 0 := by
    intro x
    unfold sliceSet
    rw [Finset.card_filter]
  simp only [h1]
  have e : ∑ x : G 0, ∑ y : ∀ i : Fin k, G i.succ, (if (Fin.cons x y : ∀ i, G i) ∈ A then 1 else 0) =
      ∑ q : G 0 × (∀ i : Fin k, G i.succ), (if (Fin.cons q.1 q.2 : ∀ i, G i) ∈ A then 1 else 0) :=
    (Fintype.sum_prod_type' (fun x y => if (Fin.cons x y : ∀ i, G i) ∈ A then 1 else 0)).symm
  rw [e]
  have := Equiv.sum_comp (Fin.consEquiv G) (fun w : ∀ i, G i => if w ∈ A then 1 else 0)
  refine Eq.trans ?_ ((this.trans (by rw [← Finset.card_filter]; simp)))
  rfl

/-- A slice of a Freiman multihomomorphism is a Freiman multihomomorphism ([Mil26] L271). -/
lemma isFreimanMultihom_slice {A : Finset (∀ i, G i)} {φ : (∀ i, G i) → H}
    (hφ : IsFreimanMultihom (A : Set (∀ i, G i)) φ) (x : G 0) :
    IsFreimanMultihom (G := fun i : Fin k => G i.succ) ((sliceSet A x : Finset _) : Set (∀ i : Fin k, G i.succ))
      (fun y => φ (Fin.cons x y)) := by
  intro d y a₁ a₂ a₃ a₄ hs h1 h2 h3 h4
  simp only [Finset.mem_coe, mem_sliceSet, Fin.cons_update] at h1 h2 h3 h4 ⊢
  have := hφ d.succ (Fin.cons x y) a₁ a₂ a₃ a₄ hs h1 h2 h3 h4
  simpa only [Fin.cons_update] using this

/-- **`mlmaps-pass-step-proposition`, `slice-affine-maps`** ([Mil26] L718-L719), conditional on the induction hypothesis
`hSTR : GM.StrFmultStmt p k` (the frozen statement of [Mil26] Theorem 4 for `k` spaces, a premise of the source): for `A ⊆ G_{[0,k]}` of density `c` and a Freiman multihomomorphism `φ` on `A`, the set `X` of `x ∈ G_0` with
`|A_x| ≥ (c/2)|G_{[k]}|` has `|X| ≥ (c/2)|G_0|` and each `x ∈ X` carries a global multiaffine `Φ x` agreeing with
`φ(x, ·)` on `≥ eplog(c/2)|G_{[k]}|` points of `A_x`. The constants `C, e` are those of `hSTR`. -/
theorem slice_affine_maps (hSTR : GM.StrFmultStmt p k) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ A.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (A : Set (∀ i, G i)) φ →
          ∃ (X : Finset (G 0)) (Φ : G 0 → (∀ i : Fin k, G i.succ) → H),
            c / 2 * Fintype.card (G 0) ≤ X.card ∧
            ∀ x ∈ X, c / 2 * Fintype.card (∀ i : Fin k, G i.succ) ≤ (sliceSet A x).card ∧ IsMultiaffine (Φ x) ∧
              qpLower C e (c / 2) * Fintype.card (∀ i : Fin k, G i.succ) ≤
                (((sliceSet A x).filter fun y => φ (Fin.cons x y) = Φ x y).card : ℝ) := by
  obtain ⟨C, e, hC, he, h⟩ := hSTR
  refine ⟨C, e, hC, he, ?_⟩
  intro G _ _ _ H _ _ _ A c hc hA φ hφ
  have hG0 : (0 : ℝ) < Fintype.card (G 0) := by exact_mod_cast Fintype.card_pos
  have hGk : (0 : ℝ) < Fintype.card (∀ i : Fin k, G i.succ) := by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card (∀ i, G i) : ℝ) = Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) := by
    exact_mod_cast card_pi_cons
  have hc1 : c ≤ 1 := by
    have h1 : (A.card : ℝ) ≤ Fintype.card (∀ i, G i) := by exact_mod_cast Finset.card_le_univ A
    have hNp : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    by_contra hcon
    have := not_le.1 hcon
    nlinarith
  set X : Finset (G 0) := Finset.univ.filter fun x =>
    c / 2 * (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) ≤ ((sliceSet A x).card : ℝ) with hX
  have hXcard : c / 2 * Fintype.card (G 0) ≤ X.card := by
    have hsum : (∑ x, ((sliceSet A x).card : ℝ)) = A.card := by exact_mod_cast sum_card_sliceSet A
    have hle : ∀ x, ((sliceSet A x).card : ℝ) ≤
        (if x ∈ X then (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) else 0) +
          c / 2 * Fintype.card (∀ i : Fin k, G i.succ) := by
      intro x
      by_cases hx : x ∈ X
      · rw [if_pos hx]
        have : ((sliceSet A x).card : ℝ) ≤ Fintype.card (∀ i : Fin k, G i.succ) := by
          exact_mod_cast Finset.card_le_univ _
        nlinarith [hGk]
      · rw [if_neg hx, zero_add]
        simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
        exact hx.le
    have h2 : (A.card : ℝ) ≤ X.card * Fintype.card (∀ i : Fin k, G i.succ) +
        Fintype.card (G 0) * (c / 2 * Fintype.card (∀ i : Fin k, G i.succ)) := by
      rw [← hsum]
      refine (Finset.sum_le_sum fun x _ => hle x).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
    have h3 : c * (Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ A.card := by
      rw [← hN]; exact hA
    have h4 : c / 2 * Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) ≤
        X.card * Fintype.card (∀ i : Fin k, G i.succ) := by nlinarith
    exact le_of_mul_le_mul_right h4 hGk
  have hex : ∀ x : G 0, ∃ Φ : (∀ i : Fin k, G i.succ) → H, x ∈ X →
      (c / 2 * Fintype.card (∀ i : Fin k, G i.succ) ≤ (sliceSet A x).card ∧ IsMultiaffine Φ ∧
        qpLower C e (c / 2) * Fintype.card (∀ i : Fin k, G i.succ) ≤
          (((sliceSet A x).filter fun y => φ (Fin.cons x y) = Φ y).card : ℝ)) := by
    intro x
    by_cases hx : x ∈ X
    · have hxd : c / 2 * (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) ≤ ((sliceSet A x).card : ℝ) := by
        simpa only [hX, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      obtain ⟨Φ, h1, h2⟩ := h (fun i : Fin k => G i.succ) H (sliceSet A x) (c / 2) (by positivity) hxd
        (fun y => φ (Fin.cons x y)) (isFreimanMultihom_slice hφ x)
      exact ⟨Φ, fun _ => ⟨hxd, h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose Φ hΦ using hex
  exact ⟨X, Φ, hXcard, fun x hx => hΦ x hx⟩

/-- **`mlmaps-pass-step-proposition`, first conclusion** ([Mil26] L711-L714 and L717-L728), conditional on the induction
hypothesis `hSTR : GM.StrFmultStmt p k` (Theorem 4 for `k` spaces; a premise of the source): there are a set
`X ⊆ G_0` (with `|X| ≥ (c/2)|G_0|`, as in the proof) and global multilinear maps `ψ x : G_{[k]} → H` (`x ∈ X`; the multilinear
parts `φ_x` of the multiaffine `φ^aff_x`) such that at least `eplog(c)|G_0|³` additive quadruples `(x₁, x₂, x₃, x₄)`
(`x₁ + x₃ = x₂ + x₄`, all in `X`) have `|Z(φ_{x₁} - φ_{x₂} + φ_{x₃} - φ_{x₄})| ≥ eplog(c)|G_{[k]}|`. The constants
`C, e > 0` are chosen before `G`, `H`, `A`, `c` and `φ` and depend only on those of `hSTR` and on `k`.

This is only the first conclusion of the proposition; the second (the formula with `ψ` and `t`) is not proved (see the
header of this file). -/
theorem mlmaps_pass_step_part_one (hSTR : GM.StrFmultStmt p k) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ A.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (A : Set (∀ i, G i)) φ →
          ∃ (X : Finset (G 0)) (ψ : G 0 → (∀ i : Fin k, G i.succ) → H),
            c / 2 * Fintype.card (G 0) ≤ X.card ∧
            (∀ x ∈ X, IsMultilinearOn Set.univ (ψ x)) ∧
            ∃ Q : Finset (G 0 × G 0 × G 0 × G 0),
              qpLower C e c * (Fintype.card (G 0) : ℝ) ^ 3 ≤ Q.card ∧
              ∀ q ∈ Q, q.1 ∈ X ∧ q.2.1 ∈ X ∧ q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X ∧ q.1 + q.2.2.1 = q.2.1 + q.2.2.2 ∧
                qpLower C e c * Fintype.card (∀ i : Fin k, G i.succ) ≤
                  ((Finset.univ.filter fun y => ψ q.1 y - ψ q.2.1 y + ψ q.2.2.1 y - ψ q.2.2.2 y = 0).card : ℝ) := by
  obtain ⟨C₀, e₀, hC₀, he₀, hS⟩ := slice_affine_maps hSTR
  have hq₀ : QPL (fun c => qpLower C₀ e₀ c) := ⟨C₀, e₀, hC₀, he₀, fun _ _ _ => le_rfl⟩
  have hδ : QPL (fun c => c / 2 * qpLower C₀ e₀ (c / 2)) := QPL.half.mul hq₀.half_arg
  have hhalf : QPL (fun _ => (1 : ℝ) / 2) := QPL.half.mono (fun c _ _ => by linarith)
  have hθ : QPL (fun c => (c / 2 * qpLower C₀ e₀ (c / 2)) ^ 4 / 2) := by
    have := (hδ.pow 4).mul hhalf
    exact this.mono (fun c _ _ => by rw [mul_one_div])
  have hF : QPL (fun c => ((c / 2 * qpLower C₀ e₀ (c / 2)) ^ 4 / 2) ^ 2 ^ k) := hθ.pow _
  obtain ⟨C, e, hC, he, hFb⟩ := hF
  refine ⟨C, e, hC, he, ?_⟩
  intro G _ _ _ H _ _ _ A c hc hA φ hφ
  obtain ⟨X, Φ, hXc, hX⟩ := hS G H A c hc hA φ hφ
  have hG0 : (0 : ℝ) < Fintype.card (G 0) := by exact_mod_cast Fintype.card_pos
  have hGk : (0 : ℝ) < Fintype.card (∀ i : Fin k, G i.succ) := by exact_mod_cast Fintype.card_pos
  have hc1 : c ≤ 1 := by
    have h1 : (A.card : ℝ) ≤ Fintype.card (∀ i, G i) := by exact_mod_cast Finset.card_le_univ A
    have hNp : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    by_contra hcon
    have := not_le.1 hcon
    nlinarith
  set ε : ℝ := qpLower C₀ e₀ (c / 2) with hε
  set S : G 0 → Finset (∀ i : Fin k, G i.succ) := fun x =>
    (sliceSet A x).filter fun y => φ (Fin.cons x y) = Φ x y with hSdef
  set δ : ℝ := c / 2 * ε with hδdef
  have hε0 : 0 < ε := qpLower_pos _ _ _
  have hδ0 : 0 ≤ δ := by positivity
  have hmass : δ * Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ) ≤ ∑ x ∈ X, ((S x).card : ℝ) := by
    have h1 : ∑ x ∈ X, ε * Fintype.card (∀ i : Fin k, G i.succ) ≤ ∑ x ∈ X, ((S x).card : ℝ) :=
      Finset.sum_le_sum fun x hx => (hX x hx).2.2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    refine le_trans ?_ h1
    have hpos : 0 ≤ ε * (Fintype.card (∀ i : Fin k, G i.succ) : ℝ) := by positivity
    calc δ * Fintype.card (G 0) * Fintype.card (∀ i : Fin k, G i.succ)
        = (ε * Fintype.card (∀ i : Fin k, G i.succ)) * (c / 2 * Fintype.card (G 0)) := by
          rw [hδdef]; ring
      _ ≤ (ε * Fintype.card (∀ i : Fin k, G i.succ)) * X.card := mul_le_mul_of_nonneg_left hXc hpos
      _ = X.card * (ε * Fintype.card (∀ i : Fin k, G i.succ)) := mul_comm _ _
  have hQ := card_goodQuads X S δ hδ0 hmass
  have hFb' := hFb c hc hc1
  have hθ1 : δ ^ 4 / 2 ≤ 1 := by
    have h1 : c / 2 ≤ 1 / 2 := by linarith
    have h2 : ε ≤ 1 := qpLower_le_one hC₀.le (by positivity) (by linarith)
    have h3 : δ ≤ 1 := by
      rw [hδdef]; nlinarith
    have h4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0 h3
    linarith
  have hθ0 : 0 ≤ δ ^ 4 / 2 := by positivity
  have hpowle : (δ ^ 4 / 2) ^ 2 ^ k ≤ δ ^ 4 / 2 := pow_le_of_le_one hθ0 hθ1 (by positivity)
  refine ⟨X, fun x => multilinPart (Φ x) Finset.univ, hXc, fun x hx => ?_,
    goodQuads X S (δ ^ 4 / 2), ?_, ?_⟩
  · intro i y a b _ _ _
    exact (multilinPart_add (hX x hx).2.1 (Finset.mem_univ i) y a b).symm
  · exact le_trans (mul_le_mul_of_nonneg_right (hFb'.trans hpowle) (by positivity)) hQ
  · intro q hq
    simp only [goodQuads, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2, h3, h4⟩, hsum, hT⟩ := hq
    refine ⟨h1, h2, h3, h4, hsum, ?_⟩
    set T := S q.1 ∩ S q.2.1 ∩ S q.2.2.1 ∩ S q.2.2.2 with hTdef
    have hmem : ∀ w ∈ T, (∀ x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (G 0)), w ∈ S x) := by
      intro w hw x hx
      simp only [hTdef, Finset.mem_inter] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hw.1.1.1
      · exact hw.1.1.2
      · exact hw.1.2
      · exact hw.2
    have hTrel : ∀ w ∈ T, Φ q.1 w - Φ q.2.1 w + Φ q.2.2.1 w - Φ q.2.2.2 w = 0 := by
      intro w hw
      have hs : ∀ x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (G 0)),
          (Fin.cons x w : ∀ i, G i) ∈ A ∧ φ (Fin.cons x w) = Φ x w := by
        intro x hx
        have := Finset.mem_filter.1 (hmem w hw x hx)
        exact ⟨mem_sliceSet.1 this.1, this.2⟩
      have a1 := hs q.1 (by simp)
      have a2 := hs q.2.1 (by simp)
      have a3 := hs q.2.2.1 (by simp)
      have a4 := hs q.2.2.2 (by simp)
      have hfr := hφ 0 (Fin.cons q.1 w) q.1 q.2.2.1 q.2.1 q.2.2.2 hsum
        (by simpa using a1.1) (by simpa using a3.1) (by simpa using a2.1) (by simpa using a4.1)
      simp only [Fin.update_cons_zero] at hfr
      rw [a1.2, a2.2, a3.2, a4.2] at hfr
      calc Φ q.1 w - Φ q.2.1 w + Φ q.2.2.1 w - Φ q.2.2.2 w
          = (Φ q.1 w + Φ q.2.2.1 w) - (Φ q.2.1 w + Φ q.2.2.2 w) := by abel
        _ = 0 := sub_eq_zero.2 hfr
    have hZ := card_zero_ge (Φ q.1) (Φ q.2.1) (Φ q.2.2.1) (Φ q.2.2.2) (hX q.1 h1).2.1 (hX q.2.1 h2).2.1
      (hX q.2.2.1 h3).2.1 (hX q.2.2.2 h4).2.1 T hTrel (δ ^ 4 / 2) hθ0 hT
    rw [Fintype.card_fin] at hZ
    exact le_trans (mul_le_mul_of_nonneg_right hFb' hGk.le) hZ

end Slices

end RestrictedAPInverse.Mil26E
