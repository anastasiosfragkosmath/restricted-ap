module

public import RestrictedAPInverse.Mil26F.Phase4RBRCore

/-!
# [Mil26] Phase 4: Proposition `rob-bog-ruzsa-step2`

Proposition `rob-bog-ruzsa-step2` (arXiv:2609.33733v2/multihom2.tex L1823-L1829; proof L1836-L1873).

* `ph4r_pad`: padding an `8`-tuple to an `8d`-tuple by copies of its first entry; `ph4r_pad_sum`.
* `ph4r_blk`: the `8d`-tuple made of the `2d` blocks `(x_{i,1}, x_{i,3}, x_{i,2}, x_{i,4})` (`i` even) or
  `(x_{i,3}, x_{i,1}, x_{i,4}, x_{i,2})` (`i` odd), `x_{i,4} = x_{i,1} + x_{i,2} - x_{i,3} - a_i`, whose alternating sum of
  maps is `∑ (-1)^i (φ_{x_{i,1}} + φ_{x_{i,2}} - φ_{x_{i,3}} - φ_{x_{i,4}})` (L1871); `ph4r_blk_sum`.
* `rob_bog_ruzsa_step2`: the proposition. The `8d`-tuples are indexed by `Fin (2 * d * 4)`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Tuples

variable {G₀ : Type} [AddCommGroup G₀] {n : ℕ}

/-- Padding an `8`-tuple by copies of its first entry. -/
def ph4r_pad (N : ℕ) (z : Fin 8 → G₀) (idx : Fin N) : G₀ := if h : idx.val < 8 then z ⟨idx, h⟩ else z 0

lemma ph4r_pad_ind (N : ℕ) (z : Fin 8 → G₀) (P : G₀ → Prop) (h : ∀ i, P (z i)) (idx : Fin N) :
    P (ph4r_pad N z idx) := by
  unfold ph4r_pad
  split_ifs
  · exact h _
  · exact h _

lemma ph4r_pad_sum {M : Type} [AddCommGroup M] (g : G₀ → M) (z : Fin 8 → G₀) (d' : ℕ) :
    ∑ idx : Fin (2 * (d' + 1) * 4), (-1 : ℤ) ^ (idx : ℕ) • g (ph4r_pad _ z idx) =
      ∑ i : Fin 8, (-1 : ℤ) ^ (i : ℕ) • g (z i) := by
  let F : ℕ → M := fun i => (-1 : ℤ) ^ i • g (if h : i < 8 then z ⟨i, h⟩ else z 0)
  have e1 : ∑ idx : Fin (2 * (d' + 1) * 4), (-1 : ℤ) ^ (idx : ℕ) • g (ph4r_pad _ z idx) =
      ∑ i ∈ Finset.range (2 * (d' + 1) * 4), F i := Fin.sum_univ_eq_sum_range F _
  have hN : 2 * (d' + 1) * 4 = 8 + 2 * (4 * d') := by ring
  have e2 : ∑ x ∈ Finset.range (2 * (4 * d')), F (8 + x) = 0 := by
    have h : ∀ x, F (8 + x) = (-1 : ℤ) ^ x • g (z 0) := by
      intro x
      have hx : ¬ (8 + x < 8) := by omega
      simp only [F, dif_neg hx, pow_add]
      norm_num
    simp only [h]
    rw [← Finset.sum_smul, ← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), ph4s3_alt_sum_zero, zero_smul]
  rw [e1, hN, Finset.sum_range_add, e2, add_zero, ← Fin.sum_univ_eq_sum_range F 8]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F, dif_pos i.is_lt]

/-- One block: `(x_1, x_3, x_2, x_4)` or `(x_3, x_1, x_4, x_2)`, `x_4 = x_1 + x_2 - x_3 - a`. -/
def ph4r_blk4 (t : Fin 3 → G₀) (a : G₀) (ev : Prop) [Decidable ev] : Fin 4 → G₀ :=
  if ev then ![t 0, t 2, t 1, t 0 + t 1 - t 2 - a] else ![t 2, t 0, t 0 + t 1 - t 2 - a, t 1]

/-- The tuple of length `4n` made of the blocks of the triples `τ_i` and the elements `a_i`. -/
def ph4r_blk (a : Fin n → G₀) (τ : Fin n → Fin 3 → G₀) (idx : Fin (n * 4)) : G₀ :=
  ph4r_blk4 (τ (finProdFinEquiv.symm idx).1) (a (finProdFinEquiv.symm idx).1)
    (Even ((finProdFinEquiv.symm idx).1 : ℕ)) (finProdFinEquiv.symm idx).2

lemma ph4r_blk4_ind (t : Fin 3 → G₀) (a : G₀) (ev : Prop) [Decidable ev] (P : G₀ → Prop)
    (h : P (t 0) ∧ P (t 1) ∧ P (t 2) ∧ P (t 0 + t 1 - t 2 - a)) (e : Fin 4) : P (ph4r_blk4 t a ev e) := by
  unfold ph4r_blk4
  split_ifs
  · fin_cases e
    · exact h.1
    · exact h.2.2.1
    · exact h.2.1
    · exact h.2.2.2
  · fin_cases e
    · exact h.2.2.1
    · exact h.1
    · exact h.2.2.2
    · exact h.2.1

lemma ph4r_blk_ind (a : Fin n → G₀) (τ : Fin n → Fin 3 → G₀) (P : G₀ → Prop)
    (h : ∀ i, P (τ i 0) ∧ P (τ i 1) ∧ P (τ i 2) ∧ P (τ i 0 + τ i 1 - τ i 2 - a i)) (idx : Fin (n * 4)) :
    P (ph4r_blk a τ idx) :=
  ph4r_blk4_ind _ _ _ P (h _) _

lemma ph4r_blk4_sum {M : Type} [AddCommGroup M] (g : G₀ → M) (t : Fin 3 → G₀) (a : G₀) (i : ℕ) :
    ∑ e : Fin 4, (-1 : ℤ) ^ (e : ℕ) • g (ph4r_blk4 t a (Even i) e) =
      (-1 : ℤ) ^ i • (g (t 0) + g (t 1) - g (t 2) - g (t 0 + t 1 - t 2 - a)) := by
  rw [Fin.sum_univ_four]
  rcases Nat.even_or_odd i with h | h
  · simp [ph4r_blk4, h, h.neg_one_pow]
    abel
  · simp [ph4r_blk4, Nat.not_even_iff_odd.2 h, h.neg_one_pow]
    abel

lemma ph4r_blk_sum {M : Type} [AddCommGroup M] (g : G₀ → M) (a : Fin n → G₀) (τ : Fin n → Fin 3 → G₀) :
    ∑ idx : Fin (n * 4), (-1 : ℤ) ^ (idx : ℕ) • g (ph4r_blk a τ idx) =
      ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • (g (τ i 0) + g (τ i 1) - g (τ i 2) - g (τ i 0 + τ i 1 - τ i 2 - a i)) := by
  rw [← Equiv.sum_comp finProdFinEquiv (fun idx => (-1 : ℤ) ^ (idx : ℕ) • g (ph4r_blk a τ idx)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ph4r_blk4_sum g (τ i) (a i) i]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hb : ph4r_blk a τ (finProdFinEquiv (i, e)) = ph4r_blk4 (τ i) (a i) (Even (i : ℕ)) e := by
    simp only [ph4r_blk, Equiv.symm_apply_apply]
  have hs : (-1 : ℤ) ^ ((finProdFinEquiv (i, e) : Fin (n * 4)) : ℕ) = (-1 : ℤ) ^ (e : ℕ) := by
    have hv : ((finProdFinEquiv (i, e) : Fin (n * 4)) : ℕ) = (e : ℕ) + 4 * (i : ℕ) := rfl
    rw [hv, pow_add, pow_mul]
    norm_num
  rw [hb, hs]

end Tuples

open Classical in
/-- **`Mil26.rob-bog-ruzsa-step2`** ([Mil26] L1823-L1829; proof L1836-L1873), "Robust Bogolyubov-Ruzsa step 2", with
repairs of the printed text.

Let `d ≥ 1`, let `(φ_x : W ∩ V_x → H)` be a system of maps (`W` a homogeneous variety of codimension `r`, `V_x = α(x, ·)` a
linear system of codimension `r`), `|X| ≥ c |G_0|`, and let `ψ_1, …, ψ_m` be multilinear on `W` such that every additive
`8d`-tuple in `X` has some `j` with `∑ (-1)^i φ_{x_i} - ψ_j = 0` on `W ∩ V_{x_1} ∩ ⋯ ∩ V_{x_{8d}}` (display
`functionalrespcon-br2`, `ph4r_resp`). Then there are a subspace `U ≤ G_0` of codimension `≤ qpUpper C₁ C₂ c`
(`= C₁ log(2/c)^{C₂}`), a homogeneous variety `W' ⊆ W` of codimension `s` and a linear system `(V'_x)`, `V'_x ⊆ V_x`, of
codimension `r'`, `s, r' ≤ K (r + 1 + log(2m/c))^B`, and maps `θ_a`, multilinear on `W' ∩ V_a` for `a ∈ U`, such that
for `a ∈ U` at least `(c/(2m))^D |G_0|³` triples `(x_1, x_2, x_3)` with `x_1, x_2, x_3, x_1 + x_2 - x_3 - a ∈ X` satisfy
`θ_a = φ_{x_1} + φ_{x_2} - φ_{x_3} - φ_{x_1 + x_2 - x_3 - a}` on `W' ∩ V_a ∩ V'_{x_1} ∩ V'_{x_2} ∩ V'_{x_3}` (`ph4r_good`), and
every additive `2d`-tuple `a` in `U` has some `j` with `∑ (-1)^i θ_{a_i} - ψ_j = 0` on `W' ∩ V'_{a_1} ∩ ⋯ ∩ V'_{a_{2d}}`.

Constants depend on `k, p, d`. -/
theorem rob_bog_ruzsa_step2 (k : ℕ) (hk : 0 < k) (d : ℕ) (hd : 1 ≤ d) (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ D K B : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < D ∧ 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (r : ℕ) (W : MixedLinearMap p G r)
        (α : LinSys p G₀ G r), W.IsHomogeneous → ∀ (φ : G₀ → (∀ i, G i) → H),
        (∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c * (Fintype.card G₀ : ℝ) ≤ X.card →
        ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ j, IsMultilinearOn W.zeroSet (ψ j)) →
        (∀ x : Fin (2 * d * 4) → G₀, (∀ i, x i ∈ X) → IsAdditiveTuple x →
          ∃ j, ph4r_resp W.zeroSet α φ (ψ j) x) →
        ∃ U : Submodule (ZMod p) G₀, (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ c ∧
          ∃ (s : ℕ) (W' : MixedLinearMap p G s) (r' : ℕ) (α' : LinSys p G₀ G r') (θ : G₀ → (∀ i, G i) → H),
            W'.IsHomogeneous ∧ W'.zeroSet ⊆ W.zeroSet ∧ (∀ a, α'.zeroSet a ⊆ α.zeroSet a) ∧
            (s : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 * m / c)) ^ B ∧
            (r' : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 * m / c)) ^ B ∧
            (∀ a ∈ U, IsMultilinearOn (W'.zeroSet ∩ α.zeroSet a) (θ a)) ∧
            (∀ a ∈ U, (c / (2 * m)) ^ D * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun τ : Fin 3 → G₀ =>
              ph4r_good W'.zeroSet α α' φ X (θ a) a τ).card : ℝ)) ∧
            ∀ a : Fin (2 * d) → G₀, (∀ i, a i ∈ U) → altSum a = 0 →
              ∃ j, ∀ z ∈ W'.zeroSet, (∀ i, z ∈ α'.zeroSet (a i)) → altMap θ a z - ψ j z = 0 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C₁, C₂, D, K, B, hC₁, hC₂, hD, hK, hB, hcore⟩ := ph4r_core k hk (2 * (d' + 1)) p
  refine ⟨C₁, C₂, D, K, B, hC₁, hC₂, hD, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW φ hφ X c hc hX m ψ hψ hyp
  refine hcore G H G₀ r W α hW φ hφ X c hc hX m ψ hψ ?_ ?_
  · -- additive `8`-tuples, by padding
    intro z hzX hzadd
    obtain ⟨j, hj⟩ := hyp (ph4r_pad _ z) (fun idx => ph4r_pad_ind _ z (· ∈ X) hzX idx) (by
      show altSum (ph4r_pad _ z) = 0
      have := ph4r_pad_sum (fun x : G₀ => x) z d'
      exact this.trans hzadd)
    refine ⟨j, fun y hy hyz => ?_⟩
    have h := hj y hy (fun idx => ph4r_pad_ind _ z (fun x => y ∈ α.zeroSet x) hyz idx)
    have e : altMap φ (ph4r_pad _ z) y = altMap φ z y := ph4r_pad_sum (fun x : G₀ => φ x y) z d'
    rw [e] at h
    exact h
  · -- the tuples made of blocks
    intro a τ hrep hadd
    obtain ⟨j, hj⟩ := hyp (ph4r_blk a τ) (fun idx => ph4r_blk_ind a τ (· ∈ X) hrep idx) (by
      show altSum (ph4r_blk a τ) = 0
      have h := ph4r_blk_sum (fun x : G₀ => x) a τ
      refine (h.trans ?_).trans hadd
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      abel)
    refine ⟨j, fun y hy hyτ hya => ?_⟩
    have h := hj y hy (fun idx => ph4r_blk_ind a τ (fun x => y ∈ α.zeroSet x)
      (fun i => ⟨hyτ i 0, hyτ i 1, hyτ i 2, ph4r_mem_fourth α (hyτ i) (hya i)⟩) idx)
    have e : altMap φ (ph4r_blk a τ) y = ∑ i : Fin (2 * (d' + 1)), (-1 : ℤ) ^ (i : ℕ) • ph4r_quad φ (τ i) (a i) y :=
      ph4r_blk_sum (fun x : G₀ => φ x y) a τ
    rw [e] at h
    exact h

end RestrictedAPInverse.Mil26F
