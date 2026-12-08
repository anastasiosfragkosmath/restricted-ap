module

public import RestrictedAPInverse.Combinatorics.AbsgZLemmas

/-!
# [QPU4genab] Theorem 4.1: the inductive step on `ℓ`

The induction step on `ℓ` of [QPU4genab] Theorem 4.1, with the heavy elements of `W, W'`, the application of arithmetic richness
to `W, W'` and the property of `W, W'`
(arXiv:2601.01682/genu4.tex L1370-L1397), for `X = G`, `K = 1`.

`absgZ_step`: if `𝒵_ℓ^{(a_{[ℓ]})}` and `𝒵_1^{(a_{ℓ+1})}` have at least `δ N^{3ℓ-1}` and `γ N²` elements
(inside `B`), and the arithmetic-richness property of `B` holds (`hrich`), then `𝒵_{ℓ+1}^{(a_{[ℓ+1]})}` has at
least `δ³ γ³ κ² 2^{-19} N^{3ℓ+2}` elements. The heavy last entries `W` of `𝒵_ℓ` and first entries `W'` of
`𝒵_1` (`heavy_set`) carry `κ`-rich quadruples `(y + t, y, z + t, z)`, which give the elements
`Phi y z t ∈ 𝒵_{ℓ+1}` (`Phi_mem`); the map `(q, y, z) ↦ Phi y z (q₁ - q₂)` is injective.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace RestrictedAPInverse.Combinatorics

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma exists_finset_of_set {α : Type*} [Finite α] (S : Set α) :
    ∃ F : Finset α, (∀ x, x ∈ F ↔ x ∈ S) ∧ (S.ncard : ℝ) = #F := by
  have hfin := S.toFinite
  refine ⟨hfin.toFinset, fun x => hfin.mem_toFinset, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]

/-- Heavy fibres: many elements `y ∈ F` with bounded fibres give many heavy values
([QPU4genab] L1381-L1383). -/
lemma heavy_set {α : Type*} (B : Finset G) (F : Finset α) (f : α → G)
    (hf : ∀ y ∈ F, f y ∈ B) (M ε : ℝ) (hε : 0 < ε) (hM : 0 < M)
    (hfib : ∀ w, (#(F.filter fun y => f y = w) : ℝ) ≤ M)
    (hF : ε * Fintype.card G * M ≤ #F) :
    ∃ W : Finset G, W ⊆ B ∧ (∀ w ∈ W, ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)) ∧
      ε / 2 * Fintype.card G ≤ #W := by
  refine ⟨B.filter fun w => ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ), filter_subset _ _,
    fun w hw => (mem_filter.1 hw).2, ?_⟩
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hB : (#B : ℝ) ≤ N := by rw [hN]; exact_mod_cast card_le_univ B
  have h1 : (#F : ℝ) = ∑ w ∈ B, (#(F.filter fun y => f y = w) : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := F) (t := B) (f := f) hf
  have hs := sum_filter_add_sum_filter_not B
    (fun w => ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ))
    (fun w => (#(F.filter fun y => f y = w) : ℝ))
  have hW : ∑ w ∈ B.filter (fun w => ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)),
      (#(F.filter fun y => f y = w) : ℝ) ≤
      #(B.filter fun w => ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)) * M := by
    have := sum_le_sum (s := B.filter (fun w => ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)))
      (f := fun w => (#(F.filter fun y => f y = w) : ℝ)) (g := fun _ => M) (fun w _ => hfib w)
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hnW : ∑ w ∈ B.filter (fun w => ¬ ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)),
      (#(F.filter fun y => f y = w) : ℝ) ≤ N * (ε * M / 2) := by
    have h2 := sum_le_sum (s := B.filter (fun w => ¬ ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)))
      (f := fun w => (#(F.filter fun y => f y = w) : ℝ)) (g := fun _ => ε * M / 2)
      (fun w hw => (not_le.1 (mem_filter.1 hw).2).le)
    rw [sum_const, nsmul_eq_mul] at h2
    refine h2.trans ?_
    have h3 : (#(B.filter fun w => ¬ ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)) : ℝ) ≤ N :=
      le_trans (by exact_mod_cast card_filter_le _ _) hB
    have : 0 ≤ ε * M / 2 := by positivity
    exact mul_le_mul_of_nonneg_right h3 this
  have h4 : ε * N * M / 2 ≤
      #(B.filter fun w => ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)) * M := by
    nlinarith
  have h5 : ε / 2 * N * M ≤ #(B.filter fun w => ε * M / 2 ≤ (#(F.filter fun y => f y = w) : ℝ)) * M := by
    linarith
  exact le_of_mul_le_mul_right h5 hM

/-- **Inductive step on `ℓ`** ( [QPU4genab] L1370-L1397, `X = G`, `K = 1`). -/
lemma absgZ_step (B : Finset G) (Q : Set (G × G × G × G))
    (hadd : ∀ q ∈ Q, q.1 + q.2.2.2 = q.2.1 + q.2.2.1)
    (κ γ δ c' : ℝ) (_hκ : 0 < κ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ℓ : ℕ) (a : Fin (ℓ + 2) → G)
    (hIH : δ * (Fintype.card G : ℝ) ^ (3 * ℓ + 2) ≤ (absgZ (B : Set G) Q ℓ (Fin.init a)).ncard)
    (hbase : γ * (Fintype.card G : ℝ) ^ 2 ≤
      (absgZ (B : Set G) Q 0 (fun _ => a (Fin.last _))).ncard)
    (hrich : ∀ (W W' : Finset G), W ⊆ B → W' ⊆ B → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      β₁ * (Fintype.card G : ℝ) ≤ #W → β₂ * (Fintype.card G : ℝ) ≤ #W' →
      c' ≤ (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 / 10 →
      (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 * (Fintype.card G : ℝ) ^ 3 ≤
        #(univ.filter fun q : G × G × G × G =>
          q ∈ Q ∧ q.1 ∈ W ∧ q.2.1 ∈ W ∧ q.2.2.1 ∈ W' ∧ q.2.2.2 ∈ W'))
    (hc' : c' ≤ (δ * γ * κ / 4) ^ 2 / 2 ^ 13 / 10) :
    δ ^ 3 * γ ^ 3 * κ ^ 2 / 2 ^ 19 * (Fintype.card G : ℝ) ^ (3 * ℓ + 5) ≤
      (absgZ (B : Set G) Q (ℓ + 1) a).ncard := by
  have hNpos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  generalize hN : (Fintype.card G : ℝ) = N at *
  -- the finsets `Zf`, `Zf'`
  obtain ⟨Zf, hZmem, hZcard⟩ := exists_finset_of_set (absgZ (B : Set G) Q ℓ (Fin.init a))
  obtain ⟨Zf', hZmem', hZcard'⟩ :=
    exists_finset_of_set (absgZ (B : Set G) Q 0 (fun _ => a (Fin.last (ℓ + 1))))
  -- heavy last entries of `Zf` and heavy first entries of `Zf'`
  obtain ⟨W, hWB, hWfib, hWsize⟩ := heavy_set B Zf (fun y => y ⟨3 * ℓ + 2, by omega⟩)
    (fun y hy => Finset.mem_coe.1
      (absgZ_mem_all ℓ _ y ((hZmem y).1 hy) ⟨3 * ℓ + 2, by omega⟩))
    (N ^ (3 * ℓ + 1)) δ hδ (by positivity)
    (fun w => by
      have := card_fibre_absgZ_last hadd ℓ (Fin.init a) Zf (fun y hy => (hZmem y).1 hy) w
      have h2 : (#(Zf.filter fun y => y ⟨3 * ℓ + 2, by omega⟩ = w) : ℝ) ≤
          ((Fintype.card G ^ (3 * ℓ + 1) : ℕ) : ℝ) := Nat.cast_le.2 this
      rw [Nat.cast_pow, hN] at h2
      exact h2)
    (by
      rw [hN]
      have : δ * N * N ^ (3 * ℓ + 1) = δ * N ^ (3 * ℓ + 2) := by ring
      rw [this, ← hZcard]
      exact hIH)
  rw [hN] at hWsize
  obtain ⟨W', hWB', hWfib', hWsize'⟩ := heavy_set B Zf' (fun z => z 0)
    (fun z hz => Finset.mem_coe.1 (absgZ_mem_all 0 _ z ((hZmem' z).1 hz) 0))
    N γ hγ hNpos
    (fun w => by
      have := card_fibre_absgZ_zero_first hadd (a (Fin.last (ℓ + 1))) Zf' (fun z hz => (hZmem' z).1 hz) w
      have h2 : (#(Zf'.filter fun z => z 0 = w) : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.2 this
      rw [hN] at h2
      exact h2)
    (by
      rw [hN]
      have : γ * N * N = γ * N ^ 2 := by ring
      rw [this, ← hZcard']
      exact hbase)
  rw [hN] at hWsize'
  have hr := hrich W W' hWB hWB'
    (δ / 2) (γ / 2) (by positivity) (by positivity) hWsize hWsize' (by
      have : (δ / 2 * (γ / 2) * κ) ^ 2 = (δ * γ * κ / 4) ^ 2 := by ring
      rw [this]; exact hc')
  obtain ⟨Qr, hQrmem, hQrcard⟩ : ∃ Qr : Finset (G × G × G × G),
      (∀ q, q ∈ Qr ↔ q ∈ Q ∧ q.1 ∈ W ∧ q.2.1 ∈ W ∧ q.2.2.1 ∈ W' ∧ q.2.2.2 ∈ W') ∧
      (δ / 2 * (γ / 2) * κ) ^ 2 / 2 ^ 13 * N ^ 3 ≤ #Qr :=
    ⟨_, fun q => by simp, hr⟩
  let S' : Finset (Σ _ : G × G × G × G, (Fin (3 * (ℓ + 1)) → G) × (Fin 3 → G)) :=
    Qr.sigma fun q => (Zf.filter fun y => y ⟨3 * ℓ + 2, by omega⟩ = q.2.1) ×ˢ
      (Zf'.filter fun z => z 0 = q.2.2.2)
  have hS'card : (δ * γ / 4 * N ^ (3 * ℓ + 2)) * #Qr ≤ #S' := by
    have : (#S' : ℝ) = ∑ q ∈ Qr, (#(Zf.filter fun y => y ⟨3 * ℓ + 2, by omega⟩ = q.2.1) : ℝ) *
        (#(Zf'.filter fun z => z 0 = q.2.2.2) : ℝ) := by
      simp only [S', card_sigma, card_product]
      push_cast; rfl
    rw [this]
    have h2 : ∀ q ∈ Qr, δ * N ^ (3 * ℓ + 1) / 2 * (γ * N / 2) ≤
        (#(Zf.filter fun y => y ⟨3 * ℓ + 2, by omega⟩ = q.2.1) : ℝ) *
        (#(Zf'.filter fun z => z 0 = q.2.2.2) : ℝ) := by
      intro q hq
      have hq' := (hQrmem q).1 hq
      have h3 := hWfib _ hq'.2.2.1
      have h4 := hWfib' _ hq'.2.2.2.2
      have h5 : 0 ≤ δ * N ^ (3 * ℓ + 1) / 2 := by positivity
      exact mul_le_mul h3 h4 (by positivity) (Nat.cast_nonneg _)
    have h6 := sum_le_sum h2
    rw [sum_const, nsmul_eq_mul] at h6
    have : δ * γ / 4 * N ^ (3 * ℓ + 2) = δ * N ^ (3 * ℓ + 1) / 2 * (γ * N / 2) := by ring
    rw [this, mul_comm]
    exact h6
  let Ψ : (Σ _ : G × G × G × G, (Fin (3 * (ℓ + 1)) → G) × (Fin 3 → G)) → (Fin (3 * (ℓ + 2)) → G) :=
    fun s => Phi ℓ s.2.1 s.2.2 (s.1.1 - s.1.2.1)
  have hmem : ∀ s ∈ S', Ψ s ∈ absgZ (B : Set G) Q (ℓ + 1) a := by
    rintro ⟨⟨q1, q2, q3, q4⟩, y, z⟩ hs
    simp only [S', mem_sigma, mem_product, mem_filter] at hs
    obtain ⟨hqQr, ⟨hy, hylast⟩, ⟨hz, hz0⟩⟩ := hs
    have hq := (hQrmem _).1 hqQr
    have hadd' := hadd _ hq.1
    dsimp only at hq hadd' hylast hz0
    have e1 : q2 + (q1 - q2) = q1 := by abel
    have e2 : q4 + (q1 - q2) = q3 := by
      have : q3 = q1 + q4 - q2 := by rw [eq_sub_iff_add_eq, add_comm]; exact hadd'.symm
      rw [this]; abel
    refine Phi_mem hadd ℓ a y z (q1 - q2) ((hZmem y).1 hy) ((hZmem' z).1 hz) ?_ ?_ ?_
    · rw [hylast, hz0, e1, e2]; exact hq.1
    · rw [hylast, e1]; exact Finset.mem_coe.2 (hWB hq.2.1)
    · rw [hz0, e2]; exact Finset.mem_coe.2 (hWB' hq.2.2.2.1)
  have hinj : Set.InjOn Ψ (S' : Set (Σ _ : G × G × G × G, (Fin (3 * (ℓ + 1)) → G) × (Fin 3 → G))) := by
    rintro ⟨⟨q1, q2, q3, q4⟩, y, z⟩ hs ⟨⟨q1', q2', q3', q4'⟩, y', z'⟩ hs' hss'
    simp only [Finset.mem_coe, S', mem_sigma, mem_product, mem_filter] at hs hs'
    obtain ⟨hqQr, ⟨hy, hylast⟩, ⟨hz, hz0⟩⟩ := hs
    obtain ⟨hqQr', ⟨hy', hylast'⟩, ⟨hz', hz0'⟩⟩ := hs'
    have hq := (hQrmem _).1 hqQr
    have hq' := (hQrmem _).1 hqQr'
    have hadd1 := hadd _ hq.1
    have hadd2 := hadd _ hq'.1
    dsimp only at hq hq' hadd1 hadd2 hylast hz0 hylast' hz0'
    have hzm := (hZmem' z).1 hz
    have hzm' := (hZmem' z').1 hz'
    rw [absgZ] at hzm hzm'
    have hza := hadd _ hzm.2
    have hza' := hadd _ hzm'.2
    dsimp only at hza hza'
    have hΨ : Phi ℓ y z (q1 - q2) = Phi ℓ y' z' (q1' - q2') := hss'
    have ea := congrFun hΨ ⟨3 * ℓ + 2, by omega⟩
    have eb := congrFun hΨ ⟨3 * ℓ + 3, by omega⟩
    have ec := congrFun hΨ ⟨3 * ℓ + 4, by omega⟩
    have ed := congrFun hΨ ⟨3 * ℓ + 5, by omega⟩
    rw [Phi_a, Phi_a] at ea
    rw [Phi_b, Phi_b] at eb
    rw [Phi_c, Phi_c] at ec
    rw [Phi_d, Phi_d] at ed
    have hz0z : z 0 = z' 0 := by
      have h1 : z 0 = a (Fin.last _) + z 1 - z 2 := by rw [eq_sub_iff_add_eq]; exact hza.symm
      have h2 : z' 0 = a (Fin.last _) + z' 1 - z' 2 := by rw [eq_sub_iff_add_eq]; exact hza'.symm
      rw [h1, h2, ec, ed]
    have h4 : q4 = q4' := by rw [← hz0, ← hz0', hz0z]
    rw [hylast, hylast'] at ea
    rw [hz0z] at eb
    have h1 : q1 = q1' := by
      have : q2 + (q1 - q2) = q2' + (q1' - q2') := ea
      have e1 : q2 + (q1 - q2) = q1 := by abel
      have e2 : q2' + (q1' - q2') = q1' := by abel
      rw [e1, e2] at this; exact this
    have ht : q1 - q2 = q1' - q2' := add_left_cancel eb
    have h2 : q2 = q2' := by
      have := ht; rw [h1] at this
      exact (sub_right_inj.1 this)
    have h3 : q3 = q3' := by
      have e3 : q3 = q1 + q4 - q2 := by rw [eq_sub_iff_add_eq, add_comm]; exact hadd1.symm
      have e3' : q3' = q1' + q4' - q2' := by rw [eq_sub_iff_add_eq, add_comm]; exact hadd2.symm
      rw [e3, e3', h1, h2, h4]
    subst h1 h2 h3 h4
    have hyy : y = y' := by
      funext j
      obtain ⟨j, hj⟩ := j
      by_cases hjl : j < 3 * ℓ + 2
      · have := congrFun hΨ ⟨j, by omega⟩
        rw [Phi_lt ℓ y z _ j hjl, Phi_lt ℓ y' z' _ j hjl] at this
        exact this
      · have hj2 : j = 3 * ℓ + 2 := by omega
        subst hj2
        exact hylast.trans hylast'.symm
    have hzz : z = z' := by
      funext j
      fin_cases j
      · exact hz0z
      · exact ec
      · exact ed
    subst hyy hzz
    rfl
  have hsub : (↑(S'.image Ψ) : Set (Fin (3 * (ℓ + 2)) → G)) ⊆ absgZ (B : Set G) Q (ℓ + 1) a := by
    intro x hx
    simp only [coe_image, Set.mem_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact hmem s hs
  have hle : #(S'.image Ψ) ≤ (absgZ (B : Set G) Q (ℓ + 1) a).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard : #(S'.image Ψ) = #S' := card_image_of_injOn hinj
  have hle' : (#S' : ℝ) ≤ (absgZ (B : Set G) Q (ℓ + 1) a).ncard := by
    rw [← hcard] at *
    exact_mod_cast hle
  have hfinal : δ ^ 3 * γ ^ 3 * κ ^ 2 / 2 ^ 19 * N ^ (3 * ℓ + 5) =
      (δ * γ / 4 * N ^ (3 * ℓ + 2)) * ((δ / 2 * (γ / 2) * κ) ^ 2 / 2 ^ 13 * N ^ 3) := by ring
  rw [hfinal]
  have h0 : 0 ≤ δ * γ / 4 * N ^ (3 * ℓ + 2) := by positivity
  calc (δ * γ / 4 * N ^ (3 * ℓ + 2)) * ((δ / 2 * (γ / 2) * κ) ^ 2 / 2 ^ 13 * N ^ 3)
      ≤ (δ * γ / 4 * N ^ (3 * ℓ + 2)) * #Qr := mul_le_mul_of_nonneg_left hQrcard h0
    _ ≤ #S' := hS'card
    _ ≤ _ := hle'

end RestrictedAPInverse.Combinatorics
