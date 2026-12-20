module

public import RestrictedKAP.PIT.GenChain

/-!
# The halving at general arity `d`: the component statements

References: [H] = `halving_general.tex`, [U] = `halving_UH.tex`, [G] = `thm14_general.tex`,
[R] = `thm14_reinsertion.tex`, [C] = `thm14_capture.tex`.  Every component is a closed
`def … : Prop`, parametrized by the prime `p` and the arity `d`; at arity `d` it is to be proved
from the induction hypothesis `∀ q, 2 ≤ q → q < d → Combined p q`.  No `sorry`.

## A. Inputs available before the halving at arity `d` ([H, §3 (1)-(3)], [U, §2.2 (I1)-(I8)])

* `CapAdjoin.CapAdjoinStmt p q` (`Cap_q`, [G, Hypothesis 7.1]; **proved** from `LCapStmt p q`:
  `CapAdjoin.capAdjoinStmt_of_lcapStmt`).
* `RegStmt p d` (the ledger, [H, Proposition 4.3]); **proved** here from `LCapStmt p q`, `q < d`:
  `regStmt_of_lower`.
* `LemmaNStmt p d` ([H, Lemma 4.4]); **proved** at `d = 4`: `lemmaNStmt_four`.
* `FreeStmt p d` (`F(d)`), `EstimateStmt p d` (`M(d, h)`, all `h`): [G, Theorem 2.2], in the
  language of `Coordinates.lean` (the bodies of `square_free_coordinates_free`,
  `square_free_coordinates_estimate`, without the hypotheses on `p`).
* `PeelStmt p d` ([H, Proposition 4.1] = [G, Proposition 5.2] with `m = d - 1`).
* `BoundedPresStmt p d` ([H, Proposition 4.2]).
* `SyzStmt p d` ([U, Theorem 3.1], all orders `m`).

## B. The unary reduction `UH_d` ([H, Definition 2.2]; [U, Theorem 7.1])

* `UHStmt p d` (the statement), and the three components of its proof: `UInitStmt p d`
  (level `0`: the canonical table), `UStageStmt p d` ([U, Corollary 6.2]: one stage, averaged,
  with the ledger), `UOutStmt p d` (the conclusion: Lemma N and the boxes `B̃_h`).

## C. From `UH_d` to the halving ([H, Theorem 2.3])

* `HInitStmt p d` (level `0` of [H, §7]), `HStageStmt p d` ([H, Corollary 6.4]: one shift,
  averaged, with the ledger), `HOutStmt p d` (the output of [H, §7]: Lemma N and the relative
  ranks).

The wiring (`GenUH.lean`, `GenHalving.lean`, `GenFinal.lean`) consumes B and C directly; the
statements of A are the inputs from which the stages are to be proved.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox)

/-! ## A. Inputs -/

/-- **The ledger at arity `d`** ([H, Proposition 4.3]): there are `L_reg, A_reg ≥ 0` such that
`RegOK p d L ω` holds for `L ≥ L_reg`, `ω ≥ A_reg L + 1`. -/
def RegStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ Ls As : ℝ, 0 ≤ Ls ∧ 0 ≤ As ∧ ∀ L ω : ℝ, Ls ≤ L → As * L + 1 ≤ ω → RegOK p d L ω

/-- **[H, Proposition 4.3]**: the ledger at arity `d` from the ledger-form captures at the
arities `2 ≤ q < d` (as in the proof of `ledgerStmt_of_raw`). -/
theorem regStmt_of_lower {p d : ℕ} [Fact p.Prime] (hlow : ∀ q, 2 ≤ q → q < d → LCapStmt p q) :
    RegStmt p d := by
  have hlow' : ∀ q, ∃ Lq Aq Cq : ℝ, 2 ≤ q → q < d → (0 ≤ Lq ∧ 0 ≤ Aq ∧ 0 ≤ Cq ∧
      ∀ L ω : ℝ, Lq ≤ L → Aq * L + 1 ≤ ω → LCap p q L ω (Cq * ω ^ (q - 2))) := by
    intro q
    by_cases h : 2 ≤ q ∧ q < d
    · obtain ⟨Lq, Aq, Cq, h'⟩ := hlow q h.1 h.2
      exact ⟨Lq, Aq, Cq, fun _ _ => h'⟩
    · exact ⟨0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Lq Aq Cq hq using hlow'
  set Ls : ℝ := ∑ q ∈ Finset.range d, |Lq q| with hLs
  set As : ℝ := ∑ q ∈ Finset.range d, (|Aq q| + |Cq q|) with hAs
  have hLs0 : 0 ≤ Ls := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAs0 : 0 ≤ As := Finset.sum_nonneg fun _ _ => by positivity
  have hLq : ∀ q, q < d → Lq q ≤ Ls := fun q hqd => by
    have h1 : |Lq q| ≤ ∑ q ∈ Finset.range d, |Lq q| :=
      Finset.single_le_sum (f := fun q => |Lq q|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hqd)
    have h2 := le_abs_self (Lq q)
    linarith
  have hAq : ∀ q, q < d → |Aq q| + |Cq q| ≤ As := fun q hqd =>
    Finset.single_le_sum (f := fun q => |Aq q| + |Cq q|) (fun _ _ => by positivity)
      (Finset.mem_range.2 hqd)
  refine ⟨Ls, As, hLs0, hAs0, fun L ω hL hω => ?_⟩
  have hL0 : 0 ≤ L := hLs0.trans hL
  have hω1 : 1 ≤ ω := by nlinarith [mul_nonneg hAs0 hL0]
  refine regularize' (K := fun q => Cq q * ω ^ (q - 2))
    (supCap_of_lCap fun q h2 hqd => ?_) (fun q h2 hqd => ?_) hω1 (fun q h2 hqd => ?_)
  · refine (hq q h2 hqd).2.2.2 L ω ((hLq q hqd).trans hL) ?_
    have h1 := hAq q hqd
    have h3 := le_abs_self (Aq q)
    have h4 := abs_nonneg (Cq q)
    nlinarith [mul_le_mul_of_nonneg_right (show Aq q ≤ As by linarith) hL0]
  · exact mul_nonneg (hq q h2 hqd).2.2.1 (pow_nonneg (by linarith) _)
  · have hC := (hq q h2 hqd).2.2.1
    have h1 : Cq q * L + 1 ≤ ω := by
      have h1 := hAq q hqd
      have h3 := le_abs_self (Cq q)
      have h4 := abs_nonneg (Aq q)
      nlinarith [mul_le_mul_of_nonneg_right (show Cq q ≤ As by linarith) hL0]
    have h2' : (1 : ℝ) ≤ ω ^ (q - 2) := one_le_pow₀ hω1
    have e : ω ^ (q - 1) = ω * ω ^ (q - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    show Cq q * ω ^ (q - 2) * L + 1 ≤ ω ^ (q - 1)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ω ^ (q - 2) by linarith),
      mul_nonneg hC hL0]

/-- `RegStmt p d` from the induction hypothesis. -/
theorem regStmt_of_combined {p d : ℕ} [Fact p.Prime]
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) : RegStmt p d :=
  regStmt_of_lower fun q h2 hq => (hlow q h2 hq).2

/-- **Lemma N at arity `d`** ([H, Lemma 4.4]): if `𝔏₀` is strong at
`L₀ ≥ 2^{d+1} ω^{d-2}`, `ω ≥ 1`, and the proper list `𝔏'` dominates `𝔏₀` with
`wlen_ω 𝔏' ≤ wlen_ω 𝔏₀ + W`, then `𝔏' ⪯ 𝔏₀ ∪ 𝒩` for a set `𝒩` of at most `2 W` generators of
`𝔏'`. -/
def LemmaNStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (m' : ℕ) (J' : Fin m' → Finset (Fin d))
    (φ' : Fin m' → (∀ i, G i) → ZMod p) (L₀ ω W : ℝ), 1 ≤ ω →
    2 ^ (d + 1) * ω ^ (d - 2) ≤ L₀ → StrongList p L₀ J₀ φ₀ → ProperFactors p J' φ' →
    GenLE p (gens J₀ φ₀) (gens J' φ') → wlen ω J' ≤ wlen ω J₀ + W →
    ∃ 𝒩 : Finset (Fin m'), (𝒩.card : ℝ) ≤ 2 * W ∧
      GenLE p (gens J' φ') (gens J₀ φ₀ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m')))

/-- **Sanity check at `d = 4`**: `LemmaNStmt p 4` is `Thm14.S5.lemmaN`. -/
theorem lemmaNStmt_four (p : ℕ) [Fact p.Prime] : LemmaNStmt p 4 := by
  intro G _ _ _ m₀ J₀ φ₀ m' J' φ' L₀ ω W hω hL hs hP hle hw
  have hL' : (32 : ℝ) * ω ^ 2 ≤ L₀ := by norm_num at hL; exact hL
  exact RestrictedKAP.PIT.Thm14.S5.lemmaN hω (by nlinarith [sq_nonneg ω]) hs hP hle hw

/-- **`F(d)`** ([G, Theorem 2.2]; [PIT26, Theorem 1.4], qualitative form): the body of
`square_free_coordinates_free`, with no hypothesis on `p`. -/
def FreeStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ thr : Finset (Fin d) → ℝ,
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (L : FormList p G),
      (∀ k, L.supp k ≠ Finset.univ) → L.IsStrong thr →
      L.HasFreeCoordinatesThrough Set.univ

open Classical in
/-- **`M(d, h)` for all `2 ≤ h ≤ d - 1`** ([G, Theorem 2.2]; [PIT26, Theorem 1.4], quantitative
form): the body of `square_free_coordinates_estimate`, with no hypothesis on `p`. -/
def EstimateStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ (C : ℝ) (thr : Finset (Fin d) → ℝ), 0 < C ∧ (∀ A, 0 < thr A) ∧
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (L : FormList p G),
      (∀ k, L.supp k ≠ Finset.univ) → L.UnaryIndependent →
      ∀ Lsl : Finset (Fin d) → ℝ, (∀ A, 2 ≤ A.card → thr A ≤ Lsl A) →
      (∀ A, 2 ≤ A.card → HasSlopeAtLeast p L A (Lsl A)) →
      ∀ (j : Fin d) (h : ℕ), 2 ≤ h → h < d →
      (∀ k, j ∈ L.supp k → (L.supp k).card ≤ h) →
      (∃ k, j ∈ L.supp k ∧ (L.supp k).card = h) →
      ∀ (Y : ∀ i, Submodule (ZMod p) (G i))
        (P : Fin L.m → (∀ i, Y i) → ZMod p) (E : (∀ i, Y i) → ZMod p) (w : ℕ),
      (∀ k, j ∈ L.supp k → (L.supp k).card = h →
        RestrictedAPInverse.IsFormOn p (L.supp k)ᶜ (P k)) →
      RestrictedAPInverse.PartitionRankLE p E w →
      (fun y => (∑ k ∈ Finset.univ.filter (fun k => j ∈ L.supp k ∧ (L.supp k).card = h),
          (L.restrict Y).form k y * P k y) - E y) ∈
        idealOn p Finset.univ (L.restrict Y)
          (fun k => ¬ (j ∈ L.supp k ∧ (L.supp k).card = h)) →
      ∃ r : Finset (Fin d) → ℕ,
        (∀ I ∈ (Finset.univ.filter (fun k => j ∈ L.supp k ∧ (L.supp k).card = h)).image L.supp,
          TupleRelRankLE p (L.restrict Y) Iᶜ
            (Finset.univ.filter (fun k => j ∈ L.supp k ∧ (L.supp k).card = h ∧ L.supp k = I))
            P (r I)) ∧
        ((∑ I ∈ (Finset.univ.filter
              (fun k => j ∈ L.supp k ∧ (L.supp k).card = h)).image L.supp, r I : ℕ) : ℝ) ≤
          C * ((w : ℝ) + (∑ i, (Module.finrank (ZMod p) (G i ⧸ Y i) : ℝ)) *
            ∑ A ∈ Finset.univ.filter
              (fun A : Finset (Fin d) => 2 ≤ A.card ∧ ∃ k, L.supp k = A), 1 / Lsl A)

open Classical in
/-- **Peeling** ([H, Proposition 4.1]; [G, Proposition 5.2] with `m = d - 1`; the tuple form of
Theorem 1.4 at arity `d`).  Let `𝔏` be strong at `L ≥ L_pe`, `B ≤ Y(𝔏)` a box of codimension
`c` in `Y(𝔏)`, `a_k` forms on `J_k^c` (`k` non-unary), `E` of partition rank `≤ w`, with
`∑_k g_k a_k = E` on `B`.  Then there are `n ≤ C_pe (w + 2^d c / L)` tuple products
(`J(s)`, `∅ ≠ C_s ⊆ J(s)^c`, `γ_s` on `C_s`, `b_{s,k}` on `J(s)^c ∖ C_s`) and forms `c_{kl}` on
`J_k^c ∖ J_l` with
`a_k = ∑_{l : J_l ⊆ J_k^c} g_l c_{kl} + ∑_{s : J(s) = J_k} b_{s,k} γ_s` on `B`, for every `k`. -/
def PeelStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ Cpe Lpe : ℝ, 1 ≤ Cpe ∧ 1 ≤ Lpe ∧
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (m : ℕ) (J : Fin m → Finset (Fin d))
      (φ : Fin m → (∀ i, G i) → ZMod p) (L : ℝ), Lpe ≤ L → StrongList p L J φ →
      ∀ (B : Box p G), B ≤ yBox J φ →
      ∀ (a : Fin m → (∀ i, G i) → ZMod p) (E : (∀ i, G i) → ZMod p) (w : ℕ),
      (∀ k, IsFormOn p (J k)ᶜ (a k)) → PartitionRankLE p E w →
      (∀ x, InBox B x →
        ∑ k ∈ Finset.univ.filter (fun k => 2 ≤ (J k).card), φ k x * a k x = E x) →
      ∃ (n : ℕ) (Js Cs : Fin n → Finset (Fin d)) (γ : Fin n → (∀ i, G i) → ZMod p)
        (b : Fin n → Fin m → (∀ i, G i) → ZMod p) (c : Fin m → Fin m → (∀ i, G i) → ZMod p),
        (n : ℝ) ≤ Cpe * (w + 2 ^ d * (bcodimIn B (yBox J φ) : ℝ) / L) ∧
        (∀ s, (Cs s).Nonempty ∧ Cs s ⊆ (Js s)ᶜ ∧ IsFormOn p (Cs s) (γ s) ∧
          ∀ k, IsFormOn p ((Js s)ᶜ \ Cs s) (b s k)) ∧
        (∀ k l, IsFormOn p ((J k)ᶜ \ J l) (c k l)) ∧
        ∀ k, 2 ≤ (J k).card → ∀ x, InBox B x →
          a k x = ∑ l ∈ Finset.univ.filter (fun l => 2 ≤ (J l).card ∧ J l ⊆ (J k)ᶜ),
              φ l x * c k l x +
            ∑ s ∈ Finset.univ.filter (fun s => Js s = J k), b s k x * γ s x

/-- **Bounded presentation at arity `d`** ([H, Proposition 4.2]; the general form of
`bounded_presentation_sum` at `d = 4`): if `𝔏` is strong at `L_BP` and `G ∈ (𝔏)_{[d]}` has
`pr G ≤ e`, then `G = ∑_{b ≤ n} γ_b Γ_b` with `n ≤ C_BP e`, `γ_b ∈ (𝔏)_{D_b}`, `Γ_b` a form on
`D_b^c`, `∅ ≠ D_b ⊊ [d]`. -/
def BoundedPresStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ LBP CBP : ℝ, 1 ≤ LBP ∧ 1 ≤ CBP ∧
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (m : ℕ) (J : Fin m → Finset (Fin d))
      (φ : Fin m → (∀ i, G i) → ZMod p), StrongList p LBP J φ →
      ∀ (Gf : (∀ i, G i) → ZMod p) (e : ℕ), InIdealOf p J φ Gf → PartitionRankLE p Gf e →
      ∃ (n : ℕ) (D : Fin n → Finset (Fin d)) (γ Γ : Fin n → (∀ i, G i) → ZMod p),
        (n : ℝ) ≤ CBP * e ∧
        (∀ b, (D b).Nonempty ∧ (D b)ᶜ.Nonempty ∧ γ b ∈ idl p (gens J φ) (D b) ∧
          IsFormOn p (D b)ᶜ (Γ b)) ∧
        ∀ x, Gf x = ∑ b, γ b x * Γ b x

section Syz

variable {d : ℕ}

/-- A *selection of order `ℓ`* of surviving generators: `ℓ` generators of the marked set `s` with
pairwise disjoint supports.  The selections with a given set of supports `Q` (a pattern of order
`ℓ`, [U, §3.1]) index the coordinates of `𝒮_Q^s = ⨂_{A ∈ Q} 𝒮_A^s`. -/
def IsSel {m : ℕ} (J : Fin m → Finset (Fin d)) (s : Finset (Fin m)) (ℓ : ℕ)
    (σ : Finset (Fin m)) : Prop :=
  σ ⊆ s ∧ σ.card = ℓ ∧ (σ : Set (Fin m)).PairwiseDisjoint J

/-- The unused slots `R_Q` of the pattern of a selection. -/
def selRest {m : ℕ} (J : Fin m → Finset (Fin d)) (σ : Finset (Fin m)) : Finset (Fin d) :=
  Finset.univ \ σ.biUnion J

open Classical in
/-- **Effective rank** ([U, §3.1], `epr`) of an element `ε ∈ 𝒮_Q^s ⊗ W_{R_Q}`, given in
coordinates as a family `ε σ` of forms on `R_Q` indexed by the selections `σ` with pattern `Q`:
`ε` is a sum of at most `n` *effective products* `β γ`, where the effective slots (the virtual
slots `v_A`, `A ∈ Q`, and the slots of `R_Q`) are split into two nonempty parts
`(Q₁, D₁)`, `(Q ∖ Q₁, R_Q ∖ D₁)`, `β` is a family of forms on `D₁` indexed by the selections with
pattern `Q₁` and `γ` a family of forms on `R_Q ∖ D₁` indexed by the selections with pattern
`Q ∖ Q₁`. -/
def EffRankLE (p : ℕ) {G : Fin d → Type} [∀ i, AddCommGroup (G i)] {m : ℕ}
    (J : Fin m → Finset (Fin d)) (s : Finset (Fin m)) (Q : Finset (Finset (Fin d)))
    (ε : Finset (Fin m) → (∀ i, G i) → ZMod p) (n : ℕ) : Prop :=
  ∃ (n' : ℕ) (_ : n' ≤ n) (Q₁ : Fin n' → Finset (Finset (Fin d)))
    (D₁ : Fin n' → Finset (Fin d)) (β γ : Fin n' → Finset (Fin m) → (∀ i, G i) → ZMod p),
    (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
      ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
      (∀ σ, IsFormOn p (D₁ b) (β b σ)) ∧ ∀ σ, IsFormOn p (rest Q \ D₁ b) (γ b σ)) ∧
    ∀ σ, IsSel J s Q.card σ → σ.image J = Q → ∀ x,
      ε σ x = ∑ b, β b (σ.filter fun k => J k ∈ Q₁ b) x * γ b (σ.filter fun k => J k ∉ Q₁ b) x

end Syz

open Classical in
/-- **Syzygy bound of every order** ([U, Theorem 3.1]).  A *system* on a box `K` is a unary-free
list on the spaces `K_i` (so the statement is made for arbitrary spaces `G i` and a list all of
whose supports have size in `[2, d-1]`), with slope `≥ L_*` at every support; a *marking* is,
after a change of basis of the label spaces, a set `s` of surviving generators.  Let `m ≥ 1`,
`T σ` a form on `R_σ` for every selection `σ` of order `m`, and `E` of partition rank `≤ w` with
`∑_σ (∏_{k ∈ σ} g_k) T_σ - E ∈ (B_q)_{[d]} + ((B_s)^{m+1})_{[d]}`.
Then for every pattern `Q` of order `m`: `T_Q ∈ 𝒮_Q^s ⊗ (𝔖)_{R_Q} + {epr ≤ C_syz w}`. -/
def SyzStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ Lstar Csyz : ℝ, 1 ≤ Lstar ∧ 1 ≤ Csyz ∧
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (m : ℕ) (J : Fin m → Finset (Fin d))
      (φ : Fin m → (∀ i, G i) → ZMod p), StrongList p Lstar J φ → (∀ k, 2 ≤ (J k).card) →
      ∀ (s : Finset (Fin m)) (ord : ℕ), 1 ≤ ord →
      ∀ (Tσ : Finset (Fin m) → (∀ i, G i) → ZMod p) (E : (∀ i, G i) → ZMod p) (w : ℕ)
        (ψ : Fin m → (∀ i, G i) → ZMod p) (cσ : Finset (Fin m) → (∀ i, G i) → ZMod p),
      (∀ σ, IsSel J s ord σ → IsFormOn p (selRest J σ) (Tσ σ)) → PartitionRankLE p E w →
      (∀ k, IsFormOn p (J k)ᶜ (ψ k)) →
      (∀ σ, IsSel J s (ord + 1) σ → IsFormOn p (selRest J σ) (cσ σ)) →
      (∀ x, ∑ σ ∈ Finset.univ.filter (IsSel J s ord), (∏ k ∈ σ, φ k x) * Tσ σ x - E x =
        ∑ k ∈ Finset.univ.filter (fun k => k ∉ s), φ k x * ψ k x +
          ∑ σ ∈ Finset.univ.filter (IsSel J s (ord + 1)), (∏ k ∈ σ, φ k x) * cσ σ x) →
      ∃ τ ε : Finset (Fin m) → (∀ i, G i) → ZMod p,
        (∀ σ, IsSel J s ord σ → τ σ ∈ idl p (gens J φ) (selRest J σ) ∧
          ∀ x, Tσ σ x = τ σ x + ε σ x) ∧
        ∀ Q : Finset (Finset (Fin d)), Q.card = ord →
          ∃ n : ℕ, (n : ℝ) ≤ Csyz * w ∧ EffRankLE p J s Q ε n

/-! ## B. The unary reduction -/

open Classical in
/-- **`UH_d`** ([H, Definition 2.2]): for every `ε ∈ (0, 1]` there are `L₁, C₁ ≥ 1` and `N₁`
such that for every pencil `T`, every list `𝔏₀` strong at `L₁` and every `ρ ≥ 1` there is a
decoder on the transcripts such that for every subspace `K` of labels of relative rank
`≤ ⌊ρ⌋` there are a transcript `t`, boxes `B_h` and integers `k(h)` with: `𝔡₁(t)` a proper list of
at most `C₁ ρ` forms, `codim(B_h ≤ X) ≤ C₁ ρ`,
`T_h ∈ (𝔏₀ ∪ 𝔡₁(t))_{[d]} + I(B_h) + {pr ≤ k(h)}` and `∑_{h ∈ K} k(h) ≤ ε |K| ρ`.
(The transcripts have a discrete component, as those of `RawHalvingMean`;
see [U, Remark 7.2(c)].) -/
def UHStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (L₁ C₁ : ℝ) (N₁ : ℕ), 1 ≤ L₁ ∧ 1 ≤ C₁ ∧ 1 ≤ N₁ ∧
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
        StrongList p L₁ J₀ φ₀ → ∀ ρ : ℝ, 1 ≤ ρ →
        ∃ (n : (Fin N₁ → Λ) × Fin N₁ → ℕ) (Jn : ∀ t, Fin (n t) → Finset (Fin d))
          (φn : ∀ t, Fin (n t) → (∀ i, G i) → ZMod p),
          ∀ K : Submodule (ZMod p) Λ, (∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
            ∃ t, (n t : ℝ) ≤ C₁ * ρ ∧ ProperFactors p (Jn t) (φn t) ∧
              ∃ (B : Λ → Box p G) (k : Λ → ℕ),
                (∀ a ∈ K, (bcodim (B a) : ℝ) ≤ C₁ * ρ ∧
                  UHRow (Fin.append J₀ (Jn t)) (Fin.append φ₀ (φn t)) (T a) (B a) (k a)) ∧
                ∑ a : K, (k a : ℝ) ≤ ε * (Fintype.card K * ρ)

/-- **Level `0` of [U, Theorem 7.1]** (the canonical table, [H, Definition 8.2]): for a list
`𝔏₀` strong at `L` and `r ≥ 0` there is a state with the list `𝔏₀`, all types live and cap `r`
whose domain contains every label of relative rank `≤ r`, with error `0`. -/
def UInitStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (L : ℝ),
      StrongList p L J₀ φ₀ → ∀ r : ℕ,
      ∃ S : UState T J₀ φ₀ L, S.live = allTypes d ∧ S.cap = r ∧
        (∀ ω : ℝ, wlen ω S.J = wlen ω J₀) ∧
        ∀ h, RelRankLE p J₀ φ₀ (T h) r → S.has h ∧ S.cost h = 0

/-- **One stage of the unary reduction, averaged, with the ledger** ([U, Corollary 6.2], which
contains [U, Proposition 5.1] and [U, Proposition 6.1]).  Constants `A₁ ≥ 1`, `C_c`, `L_c ≥ 1`,
`D₁` depending on `p, d` only.  Let `β ∈ (0, 1]`, `q_β = ⌈1/β⌉`, `L ≥ L_c`, `ω ≥ 1` with the
ledger `RegOK p d L ω`, a state with cap `R` whose live types form a set closed under `⊴`, and
`P` a `⊴`-minimal live type.  Then there is a new state, a function of the old one and of a
transcript of `q_β + 1` labels (the training labels and the anchor) and a discrete value
(the number `q ≤ q_β` of training labels used), with `P` removed and cap
`(1 + (q_β + 1) D₁) R`, such that for every subspace `𝒦` of the domain some transcript gives:
`𝒦` in the new domain, `wlen_ω` increased by at most `(q_β + 1) R ω^{d-2}`, and
`∑_{h ∈ 𝒦} m''_h ≤ A₁ ∑_{h ∈ 𝒦} m_h + |𝒦| (β R + C_c R / L)`. -/
def UStageStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ A₁ Cc Lc D₁ : ℝ, 1 ≤ A₁ ∧ 0 ≤ Cc ∧ 1 ≤ Lc ∧ 0 ≤ D₁ ∧
    ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ L ω : ℝ, Lc ≤ L → 1 ≤ ω → RegOK p d L ω →
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
        (S : UState T J₀ φ₀ L) (P : Finset (Finset (Fin d))),
        (∀ P' ∈ S.live, IsType d P') → P ∈ S.live →
        (∀ P' ∈ S.live, Shrinks P' P → P' = P) →
        (∀ P'', IsType d P'' → Shrinks P P'' → P'' ∈ S.live) → 0 ≤ S.cap →
        ∃ nxt : (Fin (⌈1 / β⌉₊ + 1) → Λ) × Fin (⌈1 / β⌉₊ + 1) → UState T J₀ φ₀ L,
          (∀ c, (nxt c).live = S.live.erase P ∧
            (nxt c).cap = (1 + ((⌈1 / β⌉₊ : ℝ) + 1) * D₁) * S.cap) ∧
          ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, S.has h) →
            ∃ c, (∀ h ∈ 𝒦, (nxt c).has h) ∧
              wlen ω (nxt c).J ≤ wlen ω S.J + ((⌈1 / β⌉₊ : ℝ) + 1) * S.cap * ω ^ (d - 2) ∧
              ∑ h : 𝒦, ((nxt c).cost h : ℝ) ≤
                A₁ * ∑ h : 𝒦, (S.cost h : ℝ) +
                  Fintype.card 𝒦 * (β * S.cap + Cc * S.cap / L)

/-- **The conclusion of [U, Theorem 7.1]**: a state without live types, whose list has weighted
length `≤ wlen_ω 𝔏₀ + W`, over a base list strong at `L₁ ≥ 2^{d+1} ω^{d-2}`, gives a proper list
`𝒩` of at most `2 W` forms (Lemma N) and, for every label `h` of the domain, a box `B̃_h` of
codimension `≤ cap` in `X` with `T_h ∈ (𝔏₀ ∪ 𝒩)_{[d]} + I(B̃_h) + {pr ≤ m_h}`. -/
def UOutStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ (L₁ L ω W : ℝ), 1 ≤ ω → 2 ^ (d + 1) * ω ^ (d - 2) ≤ L₁ →
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
        StrongList p L₁ J₀ φ₀ → ∀ S : UState T J₀ φ₀ L, S.live = ∅ →
        wlen ω S.J ≤ wlen ω J₀ + W →
        ∃ (n : ℕ) (Jn : Fin n → Finset (Fin d)) (φn : Fin n → (∀ i, G i) → ZMod p),
          ProperFactors p Jn φn ∧ (n : ℝ) ≤ 2 * W ∧
          ∀ h, S.has h → ∃ B : Box p G, (bcodim B : ℝ) ≤ S.cap ∧
            UHRow (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) B (S.cost h)

/-! ## C. From `UH_d` to the halving -/

/-- **Level `0` of [H, §7]**: for a proper base list `𝔏₀`, a proper list `𝔡` of `n` forms and a
cap `R`, the ledger gives a state of level `0` with cap `R`, fixed cost `0`, a list of weighted
length `≤ wlen_ω 𝔏₀ + n ω^{d-2}`, whose domain contains every label `h` with
`T_h ∈ (𝔏₀ ∪ 𝔡)_{[d]} + I(B) + {pr ≤ k}` for some box `B` of codimension `≤ R`, at cost `≤ k`. -/
def HInitStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ (L ω : ℝ), 1 ≤ ω → RegOK p d L ω →
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
        ProperFactors p J₀ φ₀ →
        ∀ (n : ℕ) (Jn : Fin n → Finset (Fin d)) (φn : Fin n → (∀ i, G i) → ZMod p),
        ProperFactors p Jn φn → ∀ R : ℝ,
        ∃ S : HState T J₀ φ₀ L, S.lev = 0 ∧ S.cap = R ∧ S.fcost = 0 ∧
          wlen ω S.J ≤ wlen ω J₀ + n * ω ^ (d - 2) ∧
          ∀ (h : Λ) (B : Box p G) (k : ℕ), (bcodim B : ℝ) ≤ R →
            UHRow (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) B k → S.has h ∧ S.rcost h ≤ k

/-- **One shift, averaged, with the ledger** ([H, Corollary 6.4], which contains
[H, Proposition 6.3]).  Constants `A ≥ 1`, `C_pe`, `L_pe ≥ 1` depending on `p, d` only.  Let
`β ∈ (0, 1]`, `q_β = ⌈1/β⌉`, `L ≥ L_pe`, `ω ≥ 1` with the ledger `RegOK p d L ω`, and a state of
level `j < d` with cap `R` and fixed cost `c₀`.  Then there is a new state of level `j + 1` with
cap `2 R`, a function of the old one and of a transcript of `q_β + 1` labels and a discrete value,
such that for every subspace `𝒦` of the domain some transcript gives: `𝒦` in the new domain,
`wlen_ω` increased by at most `2^j R ω^{d-2}`, fixed cost `≤ c₀ + (q_β + d) R`, and
`∑_{h ∈ 𝒦} r''(h) ≤ 3 A ∑_{h ∈ 𝒦} r(h) + |𝒦| (A β R + (2^d C_pe / L)(c₀ + (q_β + 4 d) R))`. -/
def HStageStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ A Cpe Lpe : ℝ, 1 ≤ A ∧ 0 ≤ Cpe ∧ 1 ≤ Lpe ∧
    ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ L ω : ℝ, Lpe ≤ L → 1 ≤ ω → RegOK p d L ω →
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
        (S : HState T J₀ φ₀ L), S.lev < d → 0 ≤ S.cap →
        ∃ nxt : (Fin (⌈1 / β⌉₊ + 1) → Λ) × Fin (⌈1 / β⌉₊ + 1) → HState T J₀ φ₀ L,
          (∀ c, (nxt c).lev = S.lev + 1 ∧ (nxt c).cap = 2 * S.cap) ∧
          ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, S.has h) →
            ∃ c, (∀ h ∈ 𝒦, (nxt c).has h) ∧
              wlen ω (nxt c).J ≤ wlen ω S.J + 2 ^ S.lev * S.cap * ω ^ (d - 2) ∧
              ((nxt c).fcost : ℝ) ≤ S.fcost + ((⌈1 / β⌉₊ : ℝ) + d) * S.cap ∧
              ∑ h : 𝒦, ((nxt c).rcost h : ℝ) ≤
                3 * A * ∑ h : 𝒦, (S.rcost h : ℝ) +
                  Fintype.card 𝒦 * (A * β * S.cap +
                    2 ^ d * Cpe / L * (S.fcost + ((⌈1 / β⌉₊ : ℝ) + 4 * d) * S.cap))

/-- **The output of [H, §7]**: a state of level `d` whose list has weighted length
`≤ wlen_ω 𝔏₀ + W`, over a base list strong at `L₀ ≥ 2^{d+1} ω^{d-2}`, gives a proper list of at
most `2 W + c₀` forms (the set `𝒩` of Lemma N and the linear forms `ζ_i` cutting out the fixed
box) modulo which every label `h` of the domain has relative rank `≤ r(h)`. -/
def HOutStmt (p d : ℕ) [Fact p.Prime] : Prop :=
  2 ≤ d → ∀ (L₀ L ω W : ℝ), 1 ≤ ω → 2 ^ (d + 1) * ω ^ (d - 2) ≤ L₀ →
    ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
        StrongList p L₀ J₀ φ₀ → ∀ S : HState T J₀ φ₀ L, S.lev = d →
        wlen ω S.J ≤ wlen ω J₀ + W →
        ∃ (n : ℕ) (Jn : Fin n → Finset (Fin d)) (φn : Fin n → (∀ i, G i) → ZMod p),
          ProperFactors p Jn φn ∧ (n : ℝ) ≤ 2 * W + S.fcost ∧
          ∀ h, S.has h → RelRankLE p (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) (S.rcost h)

end RestrictedKAP.PIT.Gen
