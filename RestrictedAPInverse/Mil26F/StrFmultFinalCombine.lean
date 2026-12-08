module

public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineAux
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineCount
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineFlat
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineGlobal
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineConst
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineVar

/-!
# [Mil26] §8: combining the equalities (eqn2), (eqn3), (eqn4)

Combining the equalities in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2019-L2022).

`combine_equalities` takes the data produced upstream: the pass-step data `X₀, φ⁽⁰⁾` (multilinear on `X₀`); the output of
`apply_phase1`, a subspace `U₁` of codimension `≤ r₁` and multilinear `φ⁽¹⁾_x` (`x ∈ U₁`) with (eqn2) at every `x ∈ U₁`
(`PetEqn2` on `exp(-r₁)|G_0|³` representing quadruples of `X₀`); the output of the (Phase 2-3) step: `X₃`, the MM-`s`-maps `φ⁽³⁾_x` and
(eqn3) (`PetEqn3`) at every `x ∈ X₃`; the output of Phase 4: the homogeneous variety `U⁽⁴⁾ = {β = 0}` of codimension `s₄`, the map
`Ψ` affine in direction `0` and multilinear in the directions `[k]` on it, and (eqn4) (`PetEqn4`) at every `x ∈ (U⁽⁴⁾)^{({0})}`.
The bounds `r₁, s, s₄ ≤ log^{O(1)}(2c⁻¹)` and `c₃ ≥ exp(-log^{O(1)}(2c⁻¹))` are those of the source, as `qpUpper K A c` and
`qpLower K A c` (one pair of constants for all of them; the consumer takes the maximum).

Conclusion (the form consumed by `translate_average`): a global multiaffine `Ψ'` (agreeing with `Ψ` on a subvariety of `U⁽⁴⁾`, the
"slightly smaller multilinear variety" of L2018), a set `𝒜` of tuples `x_{[2ℓ]}` in `X₀`, `2ℓ = 16 · 2d · 4 = n`, with
`|𝒜| ≥ δ |G_0|^n`, such that every `x ∈ 𝒜` has `Ψ'(∑ (-1)^i x_i, y) = ∑ (-1)^i φ⁽⁰⁾_{x_i}(y)` for at least `δ |G_{[k]}|` points `y`,
`δ = exp(-C log(2/c)^e)`.

Proof. `CombineGlobal.global_multiaffine` (Ψ'), `CombineAux.combGoodSet` (the set of `a`, density `exp(-(k+1)(s₄+r') log p)`),
`CombineCount.top_count` (the tree of tuples), `CombineVar.zero_combine` (the variety, with the zero-set lemma
`mmrmapszerosetslemma`), `CombineFlat` (the flattening, with `∑ (-1)^m` signs), `CombineConst.const_exists` (the constants).

Deviations from the printed text (to be recorded): the tuples are 0-indexed with sign `(-1)^i`, `a = ∑ (-1)^i x_i`; `ℓ = 64 d`
(`2ℓ = 16 · 2d · 4 = 128 d`); the printed conclusion's "`a` ranges over `G_0`" is restricted to the `a` of `combGoodSet` (those with
`(a, 0) ∈ (U⁽⁴⁾)^{({0})}` and `(a, 0)` in the variety of the global extension), which are the `a` for which (eqn4) is stated;
`Ψ'` is the global multiaffine replacement of `Ψ` (the source's "without loss of generality"); the hypotheses on `Ψ` are
`AffineDir0` and multilinearity in the directions `[k]` on `{β = 0}`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Classical in
/-- **Combining the equalities** ([Mil26] L2019-L2022). See the module docstring. -/
theorem combine_equalities (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (dd : ℕ) (hdd : 1 ≤ dd) (K A : ℝ)
    (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] (c : ℝ), 0 < c → c ≤ 1 →
        ∀ (X : Finset (G 0)) (φ0 : G 0 → (∀ i : Fin k, G i.succ) → H),
        (∀ x ∈ X, IsMultilinearOn Set.univ (φ0 x)) →
        ∀ (r₁ : ℝ) (U₁ : Submodule (ZMod p) (G 0)) (φ1 : G 0 → (∀ i : Fin k, G i.succ) → H),
        0 ≤ r₁ → r₁ ≤ qpUpper K A c → (Module.finrank (ZMod p) (G 0 ⧸ U₁) : ℝ) ≤ r₁ →
        (∀ x ∈ U₁, IsMultilinearOn Set.univ (φ1 x)) →
        (∀ x ∈ U₁, Real.exp (-r₁) * (Fintype.card (G 0) : ℝ) ^ 3 ≤
          ((Finset.univ.filter fun q : G 0 × G 0 × G 0 × G 0 => IsRep X x q ∧ PetEqn2 r₁ φ1 φ0 x q).card : ℝ)) →
        ∀ (s : ℕ) (c₃ : ℝ) (X₃ : Finset (G 0)) (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s),
        (s : ℝ) ≤ qpUpper K A c → qpLower K A c ≤ c₃ →
        (∀ x ∈ X₃, (φ3 x).dom.IsHomogeneous) → (∀ x ∈ X₃, PetEqn3 dd c₃ (s : ℝ) U₁ φ1 φ3 x) →
        ∀ (s₄ : ℕ) (β : MixedLinearMap p G s₄) (Ψ : (∀ i, G i) → H),
        β.IsHomogeneous → (s₄ : ℝ) ≤ qpUpper K A c → CombineGlobal.AffineDir0 β.zeroSet Ψ →
        IsMultilinearOnCoords {i | i ≠ 0} β.zeroSet Ψ →
        (∀ x : G 0, (Fin.cons x 0 : ∀ i, G i) ∈ β.subZeroSet ({0} : Finset (Fin (k + 1))) →
          PetEqn4 (s₄ : ℝ) β Ψ X₃ φ3 x) →
        ∀ n : ℕ, n = 16 * (2 * dd) * 4 →
        ∃ Ψ' : (∀ i, G i) → H, IsMultiaffine Ψ' ∧
          ∃ (𝒜 : Finset (Fin n → G 0)) (δ : ℝ), qpLower C e c ≤ δ ∧ 0 < δ ∧
            (∀ x ∈ 𝒜, ∀ m, x m ∈ X) ∧
            δ * (Fintype.card (G 0) : ℝ) ^ n ≤ 𝒜.card ∧
            ∀ x ∈ 𝒜, δ * Fintype.card (∀ i : Fin k, G i.succ) ≤
              ((Finset.univ.filter fun y : (∀ i : Fin k, G i.succ) =>
                Ψ' (Fin.cons (altSum x) y) = altMap φ0 x y).card : ℝ) := by
  classical
  obtain ⟨Cg, Dg, hCg, hDg, hglob⟩ := CombineGlobal.global_multiaffine k hk
  obtain ⟨Cm, Dm, hCm, hDm, hzc⟩ := CombineVar.zero_combine k hk (2 * dd)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨C, e, hC, he, hconst⟩ := CombineConst.const_exists p hp2 k dd K A Cg Dg Cm Dm hK hA hCg hDg hCm hDm
  refine ⟨C, e, hC, he, ?_⟩
  intro G _ _ _ H _ _ c hc hc1 X φ0 hm0 r₁ U₁ φ1 hr₁ hr₁B hU₁ hm1 hq2 s c₃ X₃ φ3 hsB hc₃ hdom hq3 s₄ β Ψ hβ hs₄B hAff
    hMul hq4 n hn
  obtain ⟨Ψ', hΨ'ma, r', γ, hγh, hr', hγsub⟩ := hglob p G H s₄ β hβ Ψ hAff hMul
  obtain ⟨hE1, hE2⟩ := hconst c hc hc1 r₁ (s : ℝ) (s₄ : ℝ) (r' : ℝ) hr₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hr₁B hsB hs₄B hr'
  refine ⟨Ψ', hΨ'ma, ?_⟩
  set N : ℕ := Fintype.card (G 0) with hN
  set Nk : ℕ := Fintype.card (∀ i : Fin k, G i.succ) with hNk
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hNk0 : (0 : ℝ) ≤ Nk := Nat.cast_nonneg _
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hc'pos : 0 < qpLower K A c := qpLower_pos _ _ _
  have hc'e : qpLower K A c ≤ Real.exp (-r₁) := by
    show Real.exp (-(qpUpper K A c)) ≤ _
    exact Real.exp_le_exp.2 (by linarith)
  have hc'3 : qpLower K A c ≤ c₃ := hc₃
  -- the representation sets
  let S : Finset (G 0) := CombineAux.combGoodSet β γ
  let R4 : G 0 → Finset (Fin 16 → G 0) := fun a => CombineAux.eqn4Rep β Ψ X₃ φ3 a
  let R3 : G 0 → Finset (Fin (2 * dd) → G 0) := fun y => CombineAux.eqn3Rep dd c₃ U₁ φ1 φ3 y
  let R2 : G 0 → Finset (Fin 4 → G 0) := fun z => CombineAux.eqn2Rep X r₁ φ1 φ0 z
  let F₂ : (Fin 4 → G 0) → G 0 := fun w => w 0 + w 1 - w 2 - w 3
  have hR2sum : ∀ z, ∀ w ∈ R2 z, F₂ w = z := fun z w hw => (CombineAux.mem_eqn2Rep hw).1.2.2.2.2
  have hR3sum : ∀ y, ∀ z ∈ R3 y, altSum z = y := by
    intro y z hz
    simp only [R3, CombineAux.eqn3Rep, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hz.2.1
  have hR4sum : ∀ a, ∀ y ∈ R4 a, altSum y = a := fun a y hy => (CombineAux.mem_eqn4Rep hy).2.1
  have hX3 : ∀ a y, y ∈ R4 a → ∀ j, y j ∈ (X₃ : Set (G 0)) := fun a y hy j => (CombineAux.mem_eqn4Rep hy).1 j
  have hU : ∀ y z, z ∈ R3 y → ∀ i, z i ∈ (U₁ : Set (G 0)) := by
    intro y z hz i
    simp only [R3, CombineAux.eqn3Rep, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hz.1 i
  -- the counts
  have hS : Real.exp (-(((k : ℝ) + 1) * ((s₄ : ℝ) + r') * Real.log p)) * N ≤ (S.card : ℝ) :=
    CombineAux.combGoodSet_card β γ hβ hγh
  have h4 : ∀ a ∈ S, Real.exp (-(s₄ : ℝ)) * (N : ℝ) ^ 15 ≤ (R4 a).card := fun a ha =>
    CombineAux.eqn4Rep_card (hq4 a (CombineAux.mem_combGoodSet ha).1)
  have hU1c : Real.exp (-(r₁ * Real.log p)) * N ≤ (Nat.card U₁ : ℝ) := CombineAux.submodule_card_ge U₁ r₁ hU₁
  have h3 : ∀ y ∈ (X₃ : Set (G 0)), Real.exp (-(s : ℝ)) * (Real.exp (-(r₁ * Real.log p)) * N) ^ (2 * dd - 1) ≤
      (R3 y).card := by
    intro y hy
    have h := CombineAux.eqn3Rep_card (hq3 y (Finset.mem_coe.1 hy))
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU1c _) (Real.exp_pos _).le) h
  have h2 : ∀ z ∈ (U₁ : Set (G 0)), Real.exp (-r₁) * (N : ℝ) ^ 3 ≤ (R2 z).card := fun z hz =>
    CombineAux.eqn2Rep_card (hq2 z hz)
  have htop := CombineCount.top_count (n₃ := 2 * dd) (n₄ := 16) F₂ R3 R2 R4 S (X₃ : Set (G 0)) (U₁ : Set (G 0))
    (Real.exp (-(((k : ℝ) + 1) * ((s₄ : ℝ) + r') * Real.log p)) * N) (Real.exp (-(s₄ : ℝ)) * (N : ℝ) ^ 15)
    (Real.exp (-(s : ℝ)) * (Real.exp (-(r₁ * Real.log p)) * N) ^ (2 * dd - 1)) (Real.exp (-r₁) * (N : ℝ) ^ 3)
    (by positivity) (by positivity) (by positivity) hR2sum hR3sum hR4sum hX3 hU hS h4 h3 h2
  rw [CombineAux.prod_identity k dd hdd n hn] at htop
  set T := CombineCount.top F₂ R3 R2 R4 S with hT
  have hδ : qpLower C e c ≤ Real.exp (-(((k : ℝ) + 1) * ((s₄ : ℝ) + r') * Real.log p + (s₄ : ℝ) +
      16 * ((s : ℝ) + ((2 * dd - 1 : ℕ) : ℝ) * r₁ * Real.log p + ((2 * dd : ℕ) : ℝ) * r₁))) := by
    show Real.exp (-(qpUpper C e c)) ≤ _
    exact Real.exp_le_exp.2 (by linarith [hE1])
  -- the entries of the leaves lie in `X`
  have hentries : ∀ t ∈ T, ∀ j i u, t j i u ∈ X := by
    intro t ht j i u
    obtain ⟨-, -, hl⟩ := CombineCount.mem_top ht
    have h := (CombineAux.mem_eqn2Rep ((hl j).2 i)).1
    fin_cases u
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  refine ⟨T.image (CombineFlat.flat (2 * dd) n hn), qpLower C e c, le_rfl, qpLower_pos _ _ _, ?_, ?_, ?_⟩
  · intro x hx m
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    simp only [CombineFlat.flat]
    generalize CombineFlat.leafEquiv (2 * dd) n hn m = l
    obtain ⟨⟨j, i⟩, u⟩ := l
    exact hentries t ht j i u
  · rw [Finset.card_image_of_injective _ (CombineFlat.flat_injective (2 * dd) n hn)]
    exact le_trans (mul_le_mul_of_nonneg_right hδ (by positivity)) htop
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨haS, hyR4, hl⟩ := CombineCount.mem_top ht
    set y : Fin 16 → G 0 := fun j => altSum (fun i => F₂ (t j i)) with hy
    set a : G 0 := altSum (fun j => altSum (fun i => F₂ (t j i))) with ha
    have hmem4 := CombineAux.mem_eqn4Rep hyR4
    have hsum : altSum (CombineFlat.flat (2 * dd) n hn t) =
        altSum (fun j => altSum (fun i => F₂ (t j i))) := by
      unfold altSum
      exact CombineFlat.sum_flat (fun v => v) (2 * dd) n hn t
    have hmap : ∀ w, altMap φ0 (CombineFlat.flat (2 * dd) n hn t) w =
        ∑ j : Fin 16, ((-1 : ℤ) ^ (j : ℕ)) • ∑ i : Fin (2 * dd), ((-1 : ℤ) ^ (i : ℕ)) •
          (φ0 (t j i 0) w + φ0 (t j i 1) w - φ0 (t j i 2) w - φ0 (t j i 3) w) := fun w =>
      CombineFlat.sum_flat (fun v => φ0 v w) (2 * dd) n hn t
    have hmem3 : ∀ j, (∀ i, F₂ (t j i) ∈ U₁) ∧ c₃ * (Nk : ℝ) ≤
        ((Finset.univ.filter fun w : (∀ i : Fin k, G i.succ) => w ∈ (φ3 (y j)).dom.zeroSet ∧
          (φ3 (y j)).toFun w - altMap φ1 (fun i => F₂ (t j i)) w = 0).card : ℝ) := by
      intro j
      have hj := (hl j).1
      simp only [R3, CombineAux.eqn3Rep, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨hU', hc⟩ := hj
      exact ⟨hU', hc⟩
    obtain ⟨R, γ', hγ'h, hR, hid⟩ := hzc p G H s₄ r' s β γ Ψ Ψ' φ0 φ1 φ3 (qpLower K A c) hc'pos a y
      (fun j i => F₂ (t j i)) t (CombineAux.mem_combGoodSet haS).2 (fun x hx => (hγsub hx).2)
      (fun j => hdom (y j) (hmem4.1 j))
      (fun j i => hm1 _ ((hmem3 j).1 i)) (fun j i u => hm0 _ (hentries t ht j i u)) hmem4.2.2
      (fun j => le_trans (mul_le_mul_of_nonneg_right hc'3 hNk0) (hmem3 j).2)
      (fun j i => le_trans (mul_le_mul_of_nonneg_right hc'e hNk0) (CombineAux.mem_eqn2Rep ((hl j).2 i)).2)
    have hvar : CombineVar.VarIn p {w : (∀ i : Fin k, G i.succ) |
        Ψ' (Fin.cons (altSum (CombineFlat.flat (2 * dd) n hn t)) w) =
          altMap φ0 (CombineFlat.flat (2 * dd) n hn t) w} _ :=
      ⟨R, γ', hγ'h, hR, fun w hw => by
        show Ψ' (Fin.cons (altSum (CombineFlat.flat (2 * dd) n hn t)) w) =
          altMap φ0 (CombineFlat.flat (2 * dd) n hn t) w
        rw [hsum, hmap w]
        exact hid w hw⟩
    have hcard := hvar.card_le
    rw [Fintype.card_fin] at hcard
    refine le_trans ?_ (le_trans hcard (Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)))
    · refine mul_le_mul_of_nonneg_right ?_ hNk0
      show Real.exp (-(qpUpper C e c)) ≤ _
      exact Real.exp_le_exp.2 (by linarith [hE2])
    · simpa using hw

end RestrictedAPInverse.Mil26F
