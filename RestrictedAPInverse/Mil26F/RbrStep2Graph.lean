module

public import RestrictedAPInverse.Mil26F.Phase1Step3
public import RestrictedAPInverse.Mil26F.Nbr

/-!
# [Mil26] Robust Bogolyubov-Ruzsa step 2: the graph selection

The graph selection step of `rob-bog-ruzsa-step2` (arXiv:2609.33733v2/multihom2.tex L1837-L1846): `graph_selection`.
It consumes `Mil26.rbrlemma` through `step3_bogolyubov_and_define` (the same application of the robust
Bogolyubov-Ruzsa lemma to `X`), then a pigeonhole on the error index `j` and the Cauchy-Schwarz count of `Nbr.lean`.

The display `eq:functionalrespcon-br2` (L1825) is the hypothesis of the proposition; for this step only its
consequence "every additive `8`-tuple in `X` satisfies it for some `j`" is used, and the equation is abstracted to a
predicate `Resp` (see the docstring of `graph_selection`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Graph

variable {G₀ : Type*} [AddCommGroup G₀]

/-- The additive `8`-tuple `(x₁, x₃, x₂, x₄, y₃, y₁, y₄, y₂)` of two quadruples `x = (x₁, x₂, x₃, x₄)`, `y` with
`x₁ + x₂ - x₃ - x₄ = y₁ + y₂ - y₃ - y₄`: its alternating sum is `(x₁ + x₂ - x₃ - x₄) - (y₁ + y₂ - y₃ - y₄)`. -/
def eight (q q' : G₀ × G₀ × G₀ × G₀) : Fin 8 → G₀ :=
  ![q.1, q.2.2.1, q.2.1, q.2.2.2, q'.2.2.1, q'.1, q'.2.2.2, q'.2.1]

lemma altSum_eight (q q' : G₀ × G₀ × G₀ × G₀) :
    altSum (eight q q') = (q.1 + q.2.1 - q.2.2.1 - q.2.2.2) - (q'.1 + q'.2.1 - q'.2.2.1 - q'.2.2.2) := by
  simp [altSum, eight, Fin.sum_univ_succ, pow_succ]
  abel

lemma isAdditiveTuple_eight {X : Finset G₀} {a : G₀} {q q' : G₀ × G₀ × G₀ × G₀} (hq : IsRep X a q)
    (hq' : IsRep X a q') : IsAdditiveTuple (eight q q') := by
  unfold IsAdditiveTuple
  rw [altSum_eight, hq.2.2.2.2, hq'.2.2.2.2, sub_self]

lemma eight_mem {X : Finset G₀} {a : G₀} {q q' : G₀ × G₀ × G₀ × G₀} (hq : IsRep X a q)
    (hq' : IsRep X a q') (i : Fin 8) : eight q q' i ∈ X := by
  obtain ⟨a1, a2, a3, a4⟩ := mem_of_isRep hq
  obtain ⟨b1, b2, b3, b4⟩ := mem_of_isRep hq'
  fin_cases i <;> simp [eight, *]

lemma altSum_const (x : G₀) : altSum (fun _ : Fin 8 => x) = 0 := by
  simp [altSum, Fin.sum_univ_succ, pow_succ]

open Classical in
/-- **The graph selection of `rob-bog-ruzsa-step2`** ([Mil26] L1837-L1846). Let `X ⊆ G₀` have density `c`, and let
`Resp j z` (`j ∈ [m]`) be any predicate on additive `8`-tuples such that every additive `8`-tuple in `X` satisfies
`Resp j` for some `j` (the display `functionalrespcon-br2`, with `d = 1`; its content as an equation between maps is not
used here). Then there is a subspace `U ≤ G₀` of codimension at most `qpUpper C₁ C₂ c` such that for every `a ∈ U`, writing
`T_a` for the set of quadruples `(x₁, x₂, x₃, x₄) ∈ X⁴` with `x₁ + x₂ - x₃ - x₄ = a`: some `j` serves at least
`(c/(2m))^{C₄}|G₀|⁶` pairs `(q, q') ∈ T_a²` (pigeonhole on `j`), and there is `P ⊆ T_a × T_a`, `|P| ≥ (c/(2m))^{C₄}|G₀|⁶`,
such that each `(q, q') ∈ P` has at least `(c/(2m))^{C₄}|G₀|³` common neighbours `y ∈ T_a` (`Resp j (eight q y)` and
`Resp j (eight q' y)`).

Deviations (the source records them as `(c/2)^{O(1)}`, `(c/m)^{O(1)}`): the quantities are `(c/(2m))^{C₄}`, as in the other
`(c/2)^{O(1)}`; the vertex set `T_a` consists of quadruples `(x₁, x₂, x₃, x₄)` instead of triples `(x₁, x₂, x₃)` (`x₄` is
determined by them); the display is abstracted to an arbitrary predicate `Resp`, an edge between `q` and `q'` being
`Resp j (eight q q')`. -/
theorem graph_selection (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ C₄ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₄ ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (X : Finset G₀) (c : ℝ),
        0 < c → c * Fintype.card G₀ ≤ X.card →
        ∀ (m : ℕ) (Resp : Fin m → (Fin 8 → G₀) → Prop),
          (∀ z : Fin 8 → G₀, (∀ i, z i ∈ X) → IsAdditiveTuple z → ∃ j, Resp j z) →
          ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ c ∧
            ∀ a ∈ U, ∃ j : Fin m,
              (c / (2 * m)) ^ C₄ * (Fintype.card G₀ : ℝ) ^ 6 ≤
                ((((Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X a q) ×ˢ
                    (Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X a q)).filter fun pr =>
                      Resp j (eight pr.1 pr.2)).card : ℝ) ∧
              ∃ P : Finset ((G₀ × G₀ × G₀ × G₀) × (G₀ × G₀ × G₀ × G₀)),
                (∀ pr ∈ P, IsRep X a pr.1 ∧ IsRep X a pr.2) ∧
                (c / (2 * m)) ^ C₄ * (Fintype.card G₀ : ℝ) ^ 6 ≤ P.card ∧
                ∀ pr ∈ P, (c / (2 * m)) ^ C₄ * (Fintype.card G₀ : ℝ) ^ 3 ≤
                  (((Finset.univ.filter fun y : G₀ × G₀ × G₀ × G₀ => IsRep X a y).filter fun y =>
                    Resp j (eight pr.1 y) ∧ Resp j (eight pr.2 y)).card : ℝ) := by
  obtain ⟨C₁, C₂, C₃, h₁, h₂, h₃, H⟩ := step3_bogolyubov_and_define p
  refine ⟨C₁, C₂, 2 * C₃ + 2, h₁, h₂, by positivity, ?_⟩
  intro G₀ _ _ _ X c hc hX m Resp hResp
  obtain ⟨U, hU, Q, hQ, hcount⟩ := H G₀ X c hc hX
  refine ⟨U, hU, ?_⟩
  intro a ha
  have hN : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hc1 : c ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h2 : (X.card : ℝ) ≤ Fintype.card G₀ := by exact_mod_cast Finset.card_le_univ X
    nlinarith
  have hXne : X.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < X.card := lt_of_lt_of_le (by positivity) hX
    exact_mod_cast this
  obtain ⟨x₀, hx₀⟩ := hXne
  have hm : 0 < m := by
    obtain ⟨j, _⟩ := hResp (fun _ => x₀) (fun _ => hx₀) (altSum_const x₀)
    exact Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set T := Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X a q with hT
  have hTmem : ∀ q, q ∈ T ↔ IsRep X a q := by intro q; simp [hT]
  have hTcard : (c / 2) ^ C₃ * (Fintype.card G₀ : ℝ) ^ 3 ≤ T.card := hcount a ha
  -- pigeonhole on j
  have hcover : ∀ pr ∈ T ×ˢ T, ∃ j : Fin m, Resp j (eight pr.1 pr.2) := by
    intro pr hpr
    rw [Finset.mem_product, hTmem, hTmem] at hpr
    exact hResp _ (eight_mem hpr.1 hpr.2) (isAdditiveTuple_eight hpr.1 hpr.2)
  have hsub : T ×ˢ T ⊆ Finset.univ.biUnion fun j : Fin m =>
      (T ×ˢ T).filter fun pr => Resp j (eight pr.1 pr.2) := by
    intro pr hpr
    obtain ⟨j, hj⟩ := hcover pr hpr
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨j, hpr, hj⟩
  have hsum : ((T ×ˢ T).card : ℝ) ≤
      ∑ j : Fin m, (((T ×ˢ T).filter fun pr => Resp j (eight pr.1 pr.2)).card : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast this
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin m)))
    (f := fun _ => ((T ×ˢ T).card : ℝ) / m)
    (g := fun j => (((T ×ˢ T).filter fun pr => Resp j (eight pr.1 pr.2)).card : ℝ))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (by positivity)]
      exact hsum)
  have hTT : ((T ×ˢ T).card : ℝ) = (T.card : ℝ) ^ 2 := by simp [sq]
  rw [hTT] at hj
  have hmpos : (0 : ℝ) < m := by positivity
  -- the constant
  set r : ℝ := c / (2 * m) with hr
  have hrpos : 0 < r := by positivity
  have hkey : r ^ (2 * C₃ + 2) ≤ ((c / 2) ^ C₃) ^ 2 * (1 / (2 * (m : ℝ) ^ 2)) := by
    rw [Real.rpow_add hrpos]
    have e1 : r ^ (2 * C₃) ≤ ((c / 2) ^ C₃) ^ 2 := by
      have : ((c / 2) ^ C₃) ^ 2 = (c / 2) ^ (2 * C₃) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [this]
      refine Real.rpow_le_rpow hrpos.le ?_ (by positivity)
      rw [hr]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e2 : r ^ (2 : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2) := by
      rw [Real.rpow_two, hr, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : c ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (m : ℝ)]
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have ht0 : (c / 2) ^ C₃ ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) h₃.le
  have ht0nn : 0 ≤ (c / 2) ^ C₃ := by positivity
  -- the common-neighbour step
  obtain ⟨P, hPsub, hPcard, hPcn⟩ := common_nbr_pairs T (fun q q' => Resp j (eight q q')) (δ := 1 / m)
    (by positivity) (by
      have : (T.card : ℝ) ^ 2 / m = 1 / m * (T.card : ℝ) ^ 2 := by ring
      rw [← this]; exact hj)
  have hT2 : (((c / 2) ^ C₃) * (Fintype.card G₀ : ℝ) ^ 3) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hTcard 2
  have hbase : r ^ (2 * C₃ + 2) * (Fintype.card G₀ : ℝ) ^ 6 ≤ (T.card : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) := by
    calc r ^ (2 * C₃ + 2) * (Fintype.card G₀ : ℝ) ^ 6
        ≤ ((c / 2) ^ C₃) ^ 2 * (1 / (2 * (m : ℝ) ^ 2)) * (Fintype.card G₀ : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = (((c / 2) ^ C₃) * (Fintype.card G₀ : ℝ) ^ 3) ^ 2 / (2 * (m : ℝ) ^ 2) := by
          field_simp
      _ ≤ (T.card : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) := by gcongr
  have hm2 : (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
  refine ⟨j, ?_, P, ?_, ?_, ?_⟩
  · refine le_trans hbase (le_trans ?_ hj)
    exact div_le_div_of_nonneg_left (by positivity) hmpos hm2
  · intro pr hpr
    have := Finset.mem_product.1 (hPsub hpr)
    exact ⟨(hTmem _).1 this.1, (hTmem _).1 this.2⟩
  · refine le_trans (le_trans hbase ?_) hPcard
    have : (1 / (m : ℝ)) ^ 2 / 2 * (T.card : ℝ) ^ 2 = (T.card : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) := by
      field_simp
    rw [this]
  · intro pr hpr
    refine le_trans ?_ (hPcn pr hpr)
    have h1 : r ^ (2 * C₃ + 2) * (Fintype.card G₀ : ℝ) ^ 3 ≤
        ((c / 2) ^ C₃) ^ 2 * (1 / (2 * (m : ℝ) ^ 2)) * (Fintype.card G₀ : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hkey (by positivity)
    refine le_trans h1 ?_
    have h2 : ((c / 2) ^ C₃) ^ 2 * (Fintype.card G₀ : ℝ) ^ 3 ≤
        (c / 2) ^ C₃ * (Fintype.card G₀ : ℝ) ^ 3 := by
      have : ((c / 2) ^ C₃) ^ 2 ≤ (c / 2) ^ C₃ := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h3 : ((c / 2) ^ C₃) ^ 2 * (1 / (2 * (m : ℝ) ^ 2)) * (Fintype.card G₀ : ℝ) ^ 3 =
        (((c / 2) ^ C₃) ^ 2 * (Fintype.card G₀ : ℝ) ^ 3) * (1 / (2 * (m : ℝ) ^ 2)) := by ring
    rw [h3]
    have h4 : (1 / (m : ℝ)) ^ 2 / 2 * (T.card : ℝ) = (T.card : ℝ) * (1 / (2 * (m : ℝ) ^ 2)) := by
      field_simp
    rw [h4]
    exact mul_le_mul (h2.trans hTcard) le_rfl (by positivity) (by positivity)

end Graph

end RestrictedAPInverse.Mil26F
