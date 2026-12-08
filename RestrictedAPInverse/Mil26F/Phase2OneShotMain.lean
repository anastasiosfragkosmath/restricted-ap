module

public import RestrictedAPInverse.Mil26F.Phase2OneShotVar
public import RestrictedAPInverse.Mil26F.Phase2Base

/-!
# [Mil26] Phase 2: `changecategorystep` by the one-shot construction

Proposition `changecategorystep` and its steps (new varieties and peeling, random subspaces, terminal step)
(arXiv:2609.33733v2/multihom2.tex L1345-L1350, L1417-L1425), with one system `V_x` for all `d ≤ D`.

`changecategorystep_oneshot`: for `0 < ε ≤ 1` there are homogeneous mixed-linear maps `V_x` (`Phase2OneShotVar.Vmap`) with
`r ≤ C log(2/(εc))^A` components such that, for every `d ≤ D`, at most `ε` times the number of additive `2d`-tuples fail to be
variety-respected in `(φ_x : V_x → H)`.  Proof: the root decomposition of `T_q` (`changecategorystep_base`, `root_decomp`),
Lemma G (`lemmaG_unconditional`, `δ = ε/(D+1)`) for every additive tuple `q`, a first-moment (Markov) choice of the grid
`w = (e, f)` good for all `d ≤ D` at once, and `⋂ Ṽ_{q_i} ⊆ Ṽ(T_q, E)` (`respected_of_good`).

Deviations from the printed statement: the constants `A` (exponent, depends on `k, D`) and `C`
(depends on `p, k, D`) of the codimension bound; the number of components is `≤ 2^k s^{k+1}` (not `2^k s^k`);
`ε ≤ 1` is assumed (for `ε ≥ 1` the conclusion is vacuous); the number of additive `2d`-tuples is written as the cardinality of
the finset of additive tuples (it equals `|G₀|^{2d-1}`; that equality is not proved here); the system `V` has the common
number `r` of components for all `d ≤ D` (`Phase2` must supply variety-respectedness for all `d ∈ {2..D}`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Arith

lemma rpow_le_two_pow_mul {x a b : ℝ} (hx : 1 / 2 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) : x ^ a ≤ 2 ^ b * x ^ b := by
  have hx0 : 0 < x := by linarith
  rw [← Real.mul_rpow (by norm_num) hx0.le]
  rcases le_or_gt 1 x with h1 | h1
  · calc x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h1 hab
      _ ≤ (2 * x) ^ b := Real.rpow_le_rpow hx0.le (by linarith) (by linarith)
  · calc x ^ a ≤ 1 := Real.rpow_le_one hx0.le h1.le ha
      _ ≤ (2 * x) ^ b := Real.one_le_rpow (by linarith) (by linarith)

/-- The arithmetic of the final bound: `s ≤ K (R + L)^E + 1`, `R ≲ C₀ Z^{A₀}`, `L ≤ D + Z` give `2^k s^{k+1} ≤ C Z^{A}`. -/
lemma arith_final (A0 E K C0 : ℝ) (D k : ℕ) (hA0 : 0 ≤ A0) (hE : 1 ≤ E) (hK : 0 < K) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ℝ), 1 / 2 ≤ Z → ∀ (R : ℕ), (R : ℝ) ≤ C0 * 2 ^ A0 * Z ^ A0 + 1 →
      ∀ Ld : ℝ, 0 ≤ Ld → Ld ≤ D + Z → ∀ s : ℕ, (s : ℝ) ≤ K * ((R : ℝ) + Ld) ^ E + 1 →
        (2 : ℝ) ^ k * (s : ℝ) ^ (k + 1) ≤ C * Z ^ (((A0 + 1) * E) * (k + 1)) := by
  set b1 : ℝ := A0 + 1 with hb1
  set B : ℝ := b1 * E with hB
  set M0 : ℝ := C0 * 2 ^ A0 + D + 2 with hM0
  set M2 : ℝ := (K * M0 ^ E + 1) * 2 ^ B with hM2
  have hM0pos : 0 < M0 := by rw [hM0]; positivity
  have hM2pos : 0 < M2 := by rw [hM2]; positivity
  refine ⟨2 ^ k * M2 ^ (k + 1), by positivity, ?_⟩
  intro Z hZ R hR Ld hLd0 hLd s hs
  have hZ0 : 0 < Z := by linarith
  have hb1pos : 0 ≤ b1 := by rw [hb1]; linarith
  have h1 : Z ^ A0 ≤ 2 ^ b1 * Z ^ b1 := rpow_le_two_pow_mul hZ hA0 (by rw [hb1]; linarith)
  have h2 : Z ≤ 2 ^ b1 * Z ^ b1 := by
    have := rpow_le_two_pow_mul (a := 1) hZ (by norm_num) (by rw [hb1]; linarith : (1 : ℝ) ≤ b1)
    simpa using this
  have h3 : 1 ≤ 2 ^ b1 * Z ^ b1 := by
    have := rpow_le_two_pow_mul (a := 0) hZ (by norm_num) hb1pos
    simpa using this
  set P : ℝ := 2 ^ b1 * Z ^ b1 with hP
  have hP0 : 0 ≤ P := by linarith
  have hC2 : 0 ≤ C0 * 2 ^ A0 := by positivity
  have hY : (R : ℝ) + Ld ≤ M0 * P := by
    have e1 : C0 * 2 ^ A0 * Z ^ A0 ≤ C0 * 2 ^ A0 * P := mul_le_mul_of_nonneg_left h1 hC2
    have e2 : (D : ℝ) ≤ D * P := by
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      nlinarith
    rw [hM0]
    nlinarith
  have hY0 : 0 ≤ (R : ℝ) + Ld := by positivity
  have hYE : ((R : ℝ) + Ld) ^ E ≤ M0 ^ E * (2 ^ B * Z ^ B) := by
    calc ((R : ℝ) + Ld) ^ E ≤ (M0 * P) ^ E := Real.rpow_le_rpow hY0 hY (by linarith)
      _ = M0 ^ E * P ^ E := Real.mul_rpow hM0pos.le hP0
      _ = M0 ^ E * (2 ^ B * Z ^ B) := by
          rw [hP, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul hZ0.le]
  have h4 : 1 ≤ 2 ^ B * Z ^ B := by
    have := rpow_le_two_pow_mul (a := 0) hZ (by norm_num)
      (by rw [hB]; nlinarith : (0 : ℝ) ≤ B)
    simpa using this
  have hsB : (s : ℝ) ≤ M2 * Z ^ B := by
    have e1 : K * ((R : ℝ) + Ld) ^ E ≤ K * (M0 ^ E * (2 ^ B * Z ^ B)) := mul_le_mul_of_nonneg_left hYE hK.le
    have e2 : (1 : ℝ) ≤ 2 ^ B * Z ^ B := h4
    have : M2 * Z ^ B = K * M0 ^ E * (2 ^ B * Z ^ B) + 2 ^ B * Z ^ B := by rw [hM2]; ring
    rw [this]
    nlinarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  calc (2 : ℝ) ^ k * (s : ℝ) ^ (k + 1) ≤ 2 ^ k * (M2 * Z ^ B) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsB _) (by positivity)
    _ = 2 ^ k * M2 ^ (k + 1) * Z ^ (B * (k + 1)) := by
        have hz : (Z ^ B) ^ (k + 1) = Z ^ (B * ((k : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (Z ^ B) (k + 1), ← Real.rpow_mul hZ0.le]
          push_cast
          rfl
        rw [mul_pow, hz]
        ring
    _ = _ := by rw [hB]

end Arith

section Main

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]
  [Module (ZMod p) H] [Fintype H] {G₀ : Type} [AddCommGroup G₀]

/-- The system `(φ_x : Ṽ_x → H)_{x ∈ G₀}` of MM-maps. -/
def VMM (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) (hφ : ∀ x, IsMultilinearOn Set.univ (φ x))
    (e : ∀ i, Fin s → G i) (f : Fin s → H) : G₀ → MMMap p G H (Fintype.card (VIdx ι s)) :=
  fun x => ⟨Vmap dot φ hφ e f x, φ x, (hφ x).mono (Set.subset_univ _)⟩

/-- The root shape of `T_q` from the base case (`changecategorystep_base`). -/
lemma root_decomp (dot : H →+ H →+ ZMod p) (φ : G₀ → (∀ i, G i) → H) {n r0 : ℕ} (q : Fin n → G₀)
    (h : ControlledPRankEq p (fun x y h => dot (φ x y) h) (Finset.univ.erase ∅)
      (fun _ => trivialVar p G r0) q) :
    ∃ d : Decomp (p := p) G H, d.Valid ∅ (altForm dot φ q) ∧ d.n ≤ r0 := by
  obtain ⟨L, ⟨t, ht, I, β, γ, hform, hL⟩, hS⟩ := h
  refine ⟨⟨t, I, β, γ⟩, ⟨fun j => ?_, fun y h => ?_⟩, ht⟩
  · obtain ⟨hP, hb, hg⟩ := hform j
    refine ⟨Finset.ne_empty_iff_nonempty.1 (Finset.mem_erase.1 hP).1, Finset.disjoint_empty_right _, hb, ?_⟩
    simpa using hg
  · have h1 := hS y h (fun i => by simp)
    have h2 : altForm dot φ q y h = ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • dot (φ (q i) y) h := by
      unfold altForm altMap
      simp only [map_sum, AddMonoidHom.finsetSum_apply, map_zsmul, AddMonoidHom.smul_apply]
    rw [h2, h1, hL y h]

/-- A good grid for `q` makes `q` variety-respected for the system `(φ_x : Ṽ_x → H)`
(`⋂ Ṽ_{q_i} ⊆ Ṽ(T_q, E)`). -/
lemma respected_of_good (dot : H →+ H →+ ZMod p) (hdot : ∀ v, (∀ h, dot v h = 0) → v = 0)
    (φ : G₀ → (∀ i, G i) → H) (hφ : ∀ x, IsMultilinearOn Set.univ (φ x)) {n : ℕ} (q : Fin n → G₀)
    (e : ∀ i, Fin s → G i) (f : Fin s → H)
    (hgood : ∀ z, GridVan (altForm dot φ q) e f z → ∀ h, altForm dot φ q z h = 0) :
    IsVarietyRespected (VMM dot φ hφ e f) q := by
  intro y hy
  have hz : GridVan (altForm dot φ q) e f y :=
    gridVan_of_gen (altForm_isFormOnD dot φ hφ q) e f y fun S hS j jh =>
      altForm_gen_of_mem dot φ hφ q e f y hy S hS j jh
  have := hgood y hz
  show altMap φ q y = 0
  exact hdot _ this

end Main

section Final

open Classical in
/-- **`Mil26.changecategorystep`, one-shot proof (via Lemma G; all `k ≥ 1`, all `d ≤ D` with one system)**
([Mil26] L1345-L1350, with the proof at L1417-L1425 replaced by the one-shot construction).

Let `(φ_x : G_{[k]} → H)_{x ∈ G₀}` be a system of global multilinear maps (`dot` a non-degenerate pairing of `H`) such that
every additive quadruple is `c`-respected, and `0 < ε ≤ 1`.  Then there are homogeneous mixed-linear maps `V_x`
(multilinear varieties) with `r ≤ C log(2/(εc))^A` components, `A` depending on `k, D` only and `C` on `p, k, D`, such that for
every `d ≤ D` at most `ε` times the number of additive `2d`-tuples are not variety-respected in `(φ_x : V_x → H)`.  The
number of additive `2d`-tuples is `|G₀|^{2d-1}`. -/
theorem changecategorystep_oneshot (k D : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (dot : H →+ H →+ ZMod p),
        (∀ v, (∀ h, dot v h = 0) → v = 0) →
        ∀ {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] (φ : G₀ → (∀ i, G i) → H),
        (∀ x, IsMultilinearOn Set.univ (φ x)) → ∀ c : ℝ, 0 < c →
        (∀ x : Fin 4 → G₀, IsAdditiveTuple x → IsCRespected φ c x) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / (ε * c)) ^ A ∧
          ∃ V : G₀ → MMMap p G H r, (∀ x, (V x).dom.IsHomogeneous) ∧ (∀ x, (V x).toFun = φ x) ∧
            ∀ d : ℕ, d ≤ D →
              ((Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q ∧ ¬ IsVarietyRespected V q).card :
                ℝ) ≤ ε * (Finset.univ.filter fun q : Fin (2 * d) → G₀ => IsAdditiveTuple q).card := by
  classical
  choose Cb Ab hCb hAb hbase using fun d => changecategorystep_base k d
  set A0 : ℝ := ∑ d ∈ Finset.range (D + 1), Ab d with hA0
  set C0 : ℝ := ∑ d ∈ Finset.range (D + 1), Cb d with hC0
  have hA0n : 0 ≤ A0 := Finset.sum_nonneg fun d _ => (hAb d).le
  have hC0n : 0 ≤ C0 := Finset.sum_nonneg fun d _ => (hCb d).le
  obtain ⟨E, hE1, hlem⟩ := lemmaG_unconditional k hk
  refine ⟨((A0 + 1) * E) * (k + 1), by positivity, fun p _ => ?_⟩
  obtain ⟨K, hK, hKlem⟩ := hlem p
  obtain ⟨C1, hC1, harith⟩ := arith_final A0 E K C0 D k hA0n hE1 hK hC0n
  refine ⟨C1, hC1, ?_⟩
  intro ι _ _ hι G _ _ _ H _ _ _ dot hdot G₀ _ _ φ hφ c hc hquad ε hε0 hε1
  -- `c ≤ 1`
  have hc1 : c ≤ 1 := by
    have h := hquad (fun _ => 0) (by simp [IsAdditiveTuple, altSum])
    unfold IsCRespected at h
    have h2 : ((Finset.univ.filter fun y : ∀ i, G i => altMap φ (fun _ : Fin 4 => (0 : G₀)) y = 0).card : ℝ) ≤
        Fintype.card (∀ i, G i) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
    have h3 : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hεc0 : 0 < ε * c := mul_pos hε0 hc
  have hεc1 : ε * c ≤ 1 := by nlinarith
  set Z : ℝ := Real.log (2 / (ε * c)) with hZ
  have hZ2 : Real.log 2 ≤ Z :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hεc0]; linarith)
  have hZh : (1 : ℝ) / 2 ≤ Z := by linarith
  have hxZ : Real.log (2 / c) ≤ Z :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hεc0 (by nlinarith))
  have hx2 : Real.log 2 ≤ Real.log (2 / c) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc]; linarith)
  have hxh : (1 : ℝ) / 2 ≤ Real.log (2 / c) := by linarith
  -- the common root length `R`
  set R : ℕ := ⌈C0 * 2 ^ A0 * Z ^ A0⌉₊ with hR
  have hR0 : 0 ≤ C0 * 2 ^ A0 * Z ^ A0 := by positivity
  have hRle : (R : ℝ) ≤ C0 * 2 ^ A0 * Z ^ A0 + 1 := (Nat.ceil_lt_add_one hR0).le
  have hbd : ∀ d ≤ D, ∃ r0 : ℕ, r0 ≤ R ∧ ∀ q : Fin (2 * d) → G₀, IsAdditiveTuple q →
      ControlledPRankEq p (fun x y h => dot (φ x y) h) (Finset.univ.erase ∅) (fun _ => trivialVar p G r0) q := by
    intro d hd
    obtain ⟨r0, hr0, hq⟩ := hbase d p hι G H dot hdot φ hφ c hc hquad
    have hdm : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
    have hAd : Ab d ≤ A0 := Finset.single_le_sum (fun i _ => (hAb i).le) hdm
    have hCd : Cb d ≤ C0 := Finset.single_le_sum (fun i _ => (hCb i).le) hdm
    have hrR : (r0 : ℝ) ≤ C0 * 2 ^ A0 * Z ^ A0 := by
      calc (r0 : ℝ) ≤ Cb d * Real.log (2 / c) ^ Ab d := hr0
        _ ≤ Cb d * (2 ^ A0 * Real.log (2 / c) ^ A0) :=
            mul_le_mul_of_nonneg_left (rpow_le_two_pow_mul hxh (hAb d).le hAd) (hCb d).le
        _ ≤ Cb d * (2 ^ A0 * Z ^ A0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith) hxZ hA0n) (by positivity)) (hCb d).le
        _ ≤ C0 * (2 ^ A0 * Z ^ A0) := mul_le_mul_of_nonneg_right hCd (by positivity)
        _ = _ := by ring
    exact ⟨r0, Nat.cast_le.1 (hrR.trans (Nat.le_ceil _)), hq⟩
  -- the parameters `δ`, `L`, `s`
  set δ : ℝ := ε / (D + 1) with hδ
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  set Ld : ℝ := Real.log (2 / δ) with hLd
  have h2δ : 2 / δ = ((D : ℝ) + 1) * (2 / ε) := by rw [hδ]; field_simp
  have hLd0 : 0 ≤ Ld := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hLdle : Ld ≤ D + Z := by
    rw [hLd, h2δ, Real.log_mul (by positivity) (by positivity)]
    have h1 : Real.log ((D : ℝ) + 1) ≤ D := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < D + 1)
      linarith
    have h2 : Real.log (2 / ε) ≤ Z :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hεc0 (by nlinarith))
    linarith
  set s : ℕ := ⌈K * ((R : ℝ) + Ld) ^ E⌉₊ with hs
  have hY0 : 0 ≤ K * ((R : ℝ) + Ld) ^ E := by positivity
  have hs1 : K * ((R : ℝ) + Ld) ^ E ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ K * ((R : ℝ) + Ld) ^ E + 1 := (Nat.ceil_lt_add_one hY0).le
  have hfin := harith Z hZh R hRle Ld hLd0 hLdle s hs2
  -- counting
  let W : Type := (∀ i, Fin s → G i) × (Fin s → H)
  let Q : (d : ℕ) → Finset (Fin (2 * d) → G₀) := fun d => Finset.univ.filter fun q => IsAdditiveTuple q
  let bad : (d : ℕ) → (Fin (2 * d) → G₀) → W → Prop := fun d q w =>
    ¬ ∀ z, GridVan (altForm dot φ q) w.1 w.2 z → ∀ h, altForm dot φ q z h = 0
  have hcount : ∀ d ≤ D, ∀ q ∈ Q d,
      ((Finset.univ.filter fun w : W => bad d q w).card : ℝ) ≤ δ * Fintype.card W := by
    intro d hd q hq
    obtain ⟨r0, hr0R, hq0⟩ := hbd d hd
    have hqa : IsAdditiveTuple q := (Finset.mem_filter.1 hq).2
    obtain ⟨dc, hdc, hdcn⟩ := root_decomp dot φ q (hq0 q hqa)
    exact hKlem hι G H (altForm dot φ q) (altForm_isFormOnD dot φ hφ q) R
      ⟨dc, hdc, hdcn.trans hr0R⟩ δ hδ0 hδ1 s hs1
  have hF : ∀ d ≤ D, ∑ w : W, (((Q d).filter fun q => bad d q w).card : ℝ) ≤
      δ * (Q d).card * Fintype.card W := by
    intro d hd
    calc ∑ w : W, (((Q d).filter fun q => bad d q w).card : ℝ)
        = ∑ w : W, ∑ q ∈ Q d, (if bad d q w then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_boole]
      _ = ∑ q ∈ Q d, ∑ w : W, (if bad d q w then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ q ∈ Q d, (((Finset.univ.filter fun w : W => bad d q w).card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_boole]
      _ ≤ ∑ q ∈ Q d, δ * Fintype.card W := Finset.sum_le_sum fun q hq => hcount d hd q hq
      _ = δ * (Q d).card * Fintype.card W := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hQpos : ∀ d, (0 : ℝ) < (Q d).card := fun d => by
    have : (fun _ => (0 : G₀)) ∈ Q d :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [IsAdditiveTuple, altSum]⟩
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  set Gf : W → ℝ := fun w => ∑ d ∈ Finset.range (D + 1),
    (((Q d).filter fun q => bad d q w).card : ℝ) / (Q d).card with hGf
  have hWpos : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hsumG : ∑ w : W, Gf w ≤ ∑ _w : W, ε := by
    have e1 : ∑ w : W, Gf w = ∑ d ∈ Finset.range (D + 1),
        (∑ w : W, (((Q d).filter fun q => bad d q w).card : ℝ)) / (Q d).card := by
      rw [hGf]
      simp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_div]
    rw [e1]
    calc _ ≤ ∑ d ∈ Finset.range (D + 1), δ * Fintype.card W := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdD : d ≤ D := by have := Finset.mem_range.1 hd; omega
          rw [div_le_iff₀ (hQpos d)]
          calc _ ≤ δ * (Q d).card * Fintype.card W := hF d hdD
            _ = _ := by ring
      _ = ∑ _w : W, ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [hδ]
          push_cast
          field_simp
  obtain ⟨w0, -, hw0⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsumG
  refine ⟨Fintype.card (VIdx ι s), ?_, VMM dot φ hφ w0.1 w0.2,
    fun x => Vmap_homogeneous dot φ hφ w0.1 w0.2 x, fun x => rfl, ?_⟩
  · have h1 := card_VIdx_le (ι := ι) (s := s)
    rw [hι] at h1
    have h2 : ((Fintype.card (VIdx ι s) : ℕ) : ℝ) ≤ 2 ^ k * (s : ℝ) ^ (k + 1) := by exact_mod_cast h1
    exact h2.trans hfin
  · intro d hd
    have hdm : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
    have hnn : ∀ d' ∈ Finset.range (D + 1), 0 ≤ (((Q d').filter fun q => bad d' q w0).card : ℝ) / (Q d').card :=
      fun d' _ => by have := hQpos d'; positivity
    have h1 : (((Q d).filter fun q => bad d q w0).card : ℝ) / (Q d).card ≤ Gf w0 :=
      Finset.single_le_sum (f := fun d' => (((Q d').filter fun q => bad d' q w0).card : ℝ) / (Q d').card) hnn hdm
    have h2 : (((Q d).filter fun q => bad d q w0).card : ℝ) ≤ ε * (Q d).card := by
      have := h1.trans hw0
      rw [div_le_iff₀ (hQpos d)] at this
      exact this
    refine le_trans ?_ h2
    refine Nat.cast_le.2 (Finset.card_le_card fun q hq => ?_)
    obtain ⟨hqa, hqn⟩ := (Finset.mem_filter.1 hq).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hqa⟩, ?_⟩
    intro hgood
    exact hqn (respected_of_good dot hdot φ hφ q w0.1 w0.2 hgood)

end Final

end RestrictedAPInverse.Mil26F
