module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.IsCombDirections
public import RestrictedAP.Frozen.AffineCombMap
public import RestrictedAP.Frozen.PartitionConst
public import RestrictedAP.Frozen.PartitionThreshold
import RestrictedAP.Comb.Annihilation
import RestrictedAP.Partition.Compose
import RestrictedAP.Partition.Constants
import RestrictedAP.Partition.Params
import RestrictedAP.Partition.Restrict

/-!
# Proof of `RestrictedAP.polynomial_constant_partition` (Theorem 4.5, `thm:partition`)

The proof is by induction on the degree `d` (base `d = 0`: the whole space is one part), with the
induction step following Steps 1-5 of the source proof: the top homogeneous component is
annihilated on `h` combinatorial directions (Lemma 4.4), every coset of their span drops to degree
`< d`, the induction hypothesis partitions each coset, and the pieces are composed (Lemma 4.2).
-/

@[expose] public section

open MvPolynomial

namespace RestrictedAP.Proof

open RestrictedAP.Partition

private theorem base_case {p : ℕ} [Fact p.Prime] {R n : ℕ}
    (P : Fin R → MvPolynomial (Fin n) (ZMod p)) (hP : ∀ ℓ, (P ℓ).totalDegree ≤ 0) :
    ∃ (ι : Type) (dim : ι → ℕ) (a : ι → Fin n → ZMod p)
        (v : ∀ c, Fin (dim c) → Fin n → ZMod p),
      (∀ c, IsCombDirections (v c)) ∧
      (∀ x : Fin n → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v c))) ∧
      (∀ c, partitionConst p R 0 * (n : ℝ) ^ ((1 : ℝ) / (Nat.factorial 0 : ℕ)) ≤ dim c) ∧
      ∀ c ℓ t t', MvPolynomial.eval (affineCombMap (a c) (v c) t) (P ℓ) =
        MvPolynomial.eval (affineCombMap (a c) (v c) t') (P ℓ) := by
  refine ⟨Unit, fun _ => n, fun _ => 0, fun _ j => Pi.single j 1, ?_, ?_, ?_, ?_⟩
  · intro _
    refine ⟨fun j i => ?_, fun j h => ?_, fun j j' hne i => ?_⟩
    · by_cases hij : i = j <;> simp [hij]
    · have := congrFun h j
      simp at this
    · by_cases hij : i = j
      · right; simp [hij, Ne.symm hne]
      · left; simp [hij]
  · intro x
    refine ⟨(), ⟨x, ?_⟩, fun _ _ => rfl⟩
    funext i
    simp [affineCombMap, Finset.sum_apply, Pi.single_apply]
  · intro _
    simp [partitionConst_zero]
  · intro _ ℓ t t'
    have hc := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hP ℓ))
    obtain ⟨c, hc'⟩ : ∃ c, P ℓ = C c := ⟨_, hc⟩
    simp only [hc', eval_C]

/-- The inductive statement, for all degrees. -/
theorem partition_aux {p : ℕ} [Fact p.Prime] {R : ℕ} (hR : 1 ≤ R) :
    ∀ (d n : ℕ), partitionThreshold p R d ≤ n →
      ∀ P : Fin R → MvPolynomial (Fin n) (ZMod p), (∀ ℓ, (P ℓ).totalDegree ≤ d) →
        ∃ (ι : Type) (dim : ι → ℕ) (a : ι → Fin n → ZMod p)
            (v : ∀ c, Fin (dim c) → Fin n → ZMod p),
          (∀ c, IsCombDirections (v c)) ∧
          (∀ x : Fin n → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v c))) ∧
          (∀ c, partitionConst p R d * (n : ℝ) ^ ((1 : ℝ) / d.factorial) ≤ dim c) ∧
          ∀ c ℓ t t', MvPolynomial.eval (affineCombMap (a c) (v c) t) (P ℓ) =
            MvPolynomial.eval (affineCombMap (a c) (v c) t') (P ℓ) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro d
  induction d with
  | zero =>
    intro n hn P hP
    exact base_case P hP
  | succ e ih =>
    intro n hn P hP
    obtain ⟨h, hNh, h1, hbud, hconst⟩ := exists_param hp hR hn
    obtain ⟨v, hv, hann⟩ := exists_comb_directions_annihilating hR (by omega : 1 ≤ e + 1) h1
      (fun ℓ => homogeneousComponent (e + 1) (P ℓ))
      (fun ℓ => homogeneousComponent_isHomogeneous _ _) hbud
    refine exists_partition_of_cosets v hv P _ fun a => ?_
    obtain ⟨ι, dim, b, w, hw, hpart, hdim, hc⟩ := ih h hNh (fun ℓ => restrictPoly a v (P ℓ))
      (fun ℓ => totalDegree_restrictPoly_le a v e (P ℓ) (hP ℓ) (hann ℓ))
    refine ⟨ι, dim, b, w, hw, hpart, fun c => hconst.trans (hdim c), fun c ℓ t t' => ?_⟩
    have := hc c ℓ t t'
    rwa [eval_restrictPoly, eval_restrictPoly] at this

/-- **Theorem 4.5** (explicit form). -/
theorem polynomial_constant_partition_explicit (p : ℕ) [Fact p.Prime] (R d : ℕ) (hR : 1 ≤ R)
    (_hd : 1 ≤ d) :
    1 / (8 * ((p : ℝ) * R) ^ 2) < partitionConst p R d ∧
      ∀ n : ℕ, partitionThreshold p R d ≤ n →
        ∀ P : Fin R → MvPolynomial (Fin n) (ZMod p), (∀ ℓ, (P ℓ).totalDegree ≤ d) →
          ∃ (ι : Type) (dim : ι → ℕ) (a : ι → Fin n → ZMod p)
              (v : ∀ c, Fin (dim c) → Fin n → ZMod p),
            (∀ c, IsCombDirections (v c)) ∧
            (∀ x : Fin n → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v c))) ∧
            (∀ c, partitionConst p R d * (n : ℝ) ^ ((1 : ℝ) / d.factorial) ≤ dim c) ∧
            ∀ c ℓ t t', MvPolynomial.eval (affineCombMap (a c) (v c) t) (P ℓ) =
              MvPolynomial.eval (affineCombMap (a c) (v c) t') (P ℓ) :=
  ⟨one_div_lt_partitionConst (Fact.out : p.Prime).two_le hR d, partition_aux hR d⟩

/-- **Theorem 4.5** (form used by the frozen theorem): data binders implicit, hypotheses found by `assumption`. -/
theorem polynomial_constant_partition {p : ℕ} [Fact p.Prime] {R d : ℕ}
    (hR : 1 ≤ R := by assumption) (hd : 1 ≤ d := by assumption) :
    1 / (8 * ((p : ℝ) * R) ^ 2) < partitionConst p R d ∧
      ∀ n : ℕ, partitionThreshold p R d ≤ n →
        ∀ P : Fin R → MvPolynomial (Fin n) (ZMod p), (∀ ℓ, (P ℓ).totalDegree ≤ d) →
          ∃ (ι : Type) (dim : ι → ℕ) (a : ι → Fin n → ZMod p)
              (v : ∀ c, Fin (dim c) → Fin n → ZMod p),
            (∀ c, IsCombDirections (v c)) ∧
            (∀ x : Fin n → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v c))) ∧
            (∀ c, partitionConst p R d * (n : ℝ) ^ ((1 : ℝ) / d.factorial) ≤ dim c) ∧
            ∀ c ℓ t t', MvPolynomial.eval (affineCombMap (a c) (v c) t) (P ℓ) =
              MvPolynomial.eval (affineCombMap (a c) (v c) t') (P ℓ) :=
  polynomial_constant_partition_explicit p R d hR hd

end RestrictedAP.Proof
