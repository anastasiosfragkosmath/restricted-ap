module

public import RestrictedAPInverse.Multilinear.Variety
public import RestrictedAPInverse.Frozen.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Bias, analytic rank, partition rank and quasirandomness
* `bias p α` — [Mil26] L455-L456 (`bias α = 𝔼_x ω(α(x))`, `ω = e_p`) and [LukaRank] L181.
* `arank p α` — [LukaRank] L181-L182: `-log_p` of the bias (for a multilinear form the bias is a positive real).
* `PartitionRankLE p α r` — [Mil26] L457-L459 and [LukaRank] L186-L190: `α = ∑_{j<r} β_j(x_{I_j}) γ_j(x_{ι∖I_j})` with
  `∅ ≠ I_j ≠ ι` and multilinear forms `β_j, γ_j`. [Mil26] does not print `∅ ≠ I_j ≠ ι`; without it every form would have
  partition rank at most 1, and [LukaRank] L186 states it. `r = 0` means `α = 0` ([LukaRank] `prank 0 = 0`).
* `IsQuasirandomWrt p η α β` — [Mil26] L461-L463: `|𝔼_x ω(α(x) + ∑ μ_j β_j(x))| < η` for every `μ`; for a map
  `α : G → F_p^s`, `IsQuasirandomMapWrt` asks this of every nonzero combination of its components.

Forms are functions of the full point (a form "on `G_I`" is one that ignores the other coordinates, `IsFormOn`).
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- [Mil26] L455-L456: the bias `𝔼_x e_p(α(x))` of a form `α`. -/
def bias (p : ℕ) (α : (∀ i, G i) → ZMod p) : ℂ := 𝔼 x, ep p (α x)

/-- [LukaRank] L181-L182: the analytic rank `-log_p bias α`. Only meaningful for a multilinear form `α` in at least two
variables, whose bias is a positive real: for one variable a nonzero linear form has bias `0` and this definition then
returns `0`, not the source's infinite value. Lemmas about `arank` must assume `2 ≤ Fintype.card ι` and
`IsFormOn p univ α`. -/
def arank (p : ℕ) (α : (∀ i, G i) → ZMod p) : ℝ := -Real.logb p (bias p α).re

/-- [Mil26] L457-L459, [LukaRank] L186-L190: `α` has partition rank at most `r`: it is a sum of at most `r` products
`β_j(x_{I_j}) γ_j(x_{ι∖I_j})` with `∅ ≠ I_j ≠ ι`. ("At most" is built in, so the notion is monotone in `r` also when
`|ι| ≤ 1`, where no admissible `I_j` exists.) -/
def PartitionRankLE (p : ℕ) (α : (∀ i, G i) → ZMod p) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (_ : r' ≤ r) (I : Fin r' → Finset ι) (β γ : Fin r' → (∀ i, G i) → ZMod p),
    (∀ j, (I j).Nonempty ∧ (I j)ᶜ.Nonempty ∧ IsFormOn p (I j) (β j) ∧ IsFormOn p (I j)ᶜ (γ j)) ∧
      ∀ x, α x = ∑ j, β j x * γ j x

/-- [Mil26] L461-L463: the form `α` is `η`-quasirandom with respect to the mixed-linear map `β`. -/
def IsQuasirandomWrt (p : ℕ) (η : ℝ) (α : (∀ i, G i) → ZMod p) {r : ℕ} (β : MixedLinearMap p G r) : Prop :=
  ∀ μ : Fin r → ZMod p, ‖𝔼 x, ep p (α x + ∑ j, μ j * β.comp j x)‖ < η

/-- [Mil26] L463-L465: the map `α : G → F_p^s` is `η`-quasirandom with respect to `β` if every nonzero combination of its
components is. -/
def IsQuasirandomMapWrt (p : ℕ) (η : ℝ) {s : ℕ} (α : Fin s → (∀ i, G i) → ZMod p) {r : ℕ}
    (β : MixedLinearMap p G r) : Prop :=
  ∀ μ : Fin s → ZMod p, μ ≠ 0 → IsQuasirandomWrt p η (fun x => ∑ l, μ l * α l x) β

omit [∀ i, Fintype (G i)] in
/-- Partition rank zero means the zero form. -/
lemma partitionRankLE_zero_iff (α : (∀ i, G i) → ZMod p) : PartitionRankLE p α 0 ↔ ∀ x, α x = 0 := by
  constructor
  · rintro ⟨r', hr', I, β, γ, -, h⟩ x
    obtain rfl : r' = 0 := Nat.le_zero.1 hr'
    simpa using h x
  · intro h
    exact ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun x => by simpa using h x⟩

omit [∀ i, Fintype (G i)] in
lemma PartitionRankLE.mono {α : (∀ i, G i) → ZMod p} {r s : ℕ} (h : PartitionRankLE p α r) (hrs : r ≤ s) :
    PartitionRankLE p α s := by
  obtain ⟨r', hr', rest⟩ := h
  exact ⟨r', hr'.trans hrs, rest⟩

end RestrictedAPInverse
