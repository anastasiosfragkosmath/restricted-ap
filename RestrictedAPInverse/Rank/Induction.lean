module

public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Multilinear.BoxNorm
public import RestrictedAPInverse.Quasipoly.Basic

/-!
# The five states of the coupled induction of [LukaRank] (arXiv:1902.09830v2/main.tex L232-L263)

Conventions (all of this file):
* `F = F_p`, `|F| = p`; the constants of the source are independent of `p`, so `p` is quantified *after* the constants
  (the same reading of Strong is applied to the other four states);
* every state is indexed by `k` with **`k + 1` variables** (`G : Fin (k+1) → Type`), exactly like the frozen
  `LukaRank.strongInvThm`: `StrongInv k` is the source's `Strong(k+1)`, `WeakInv k` is `Weak(k+1)`, `InnerInv k` is
  `Inner(k+1)`, `ColumnsInv k` is `Columns(k+1)` and `ConvInv k l` is `Conv(k+1, l+1)`. The source's `[K-1]` is
  `univ.erase (Fin.last k)` for `K = k+1`; a point of `G_{[K-1]}` is `x' : ∀ i : Fin k, G i.castSucc` and
  `Fin.snoc x' y` is the point of `G_{[K]}` with last coordinate `y`.
* `log` of the source (`log x = log_{|F|}(|F| x)`) is `Real.logb p (p * x)`; for `c⁻¹` it is `Real.logb p (p / c)`, as in
  the frozen statement.
* layers, internal/external `ε`-approximation: `IntApprox`, `ExtApprox` (L242-L243); convolutions: `convPrefix`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

/-- `layers of β internally ε-approximate X` ([LukaRank] L242): there are layers `{β = λ}`, `λ ∈ L`, all contained in `X`, with
`|X ∖ ⋃ layers| ≤ ε |Ω|`. -/
def IntApprox {Ω : Type*} [Fintype Ω] {p s : ℕ} (β : Ω → Fin s → ZMod p) (X : Set Ω) (ε : ℝ) : Prop :=
  ∃ L : Finset (Fin s → ZMod p), (∀ x, β x ∈ L → x ∈ X) ∧
    ((Finset.univ.filter fun x => x ∈ X ∧ β x ∉ L).card : ℝ) ≤ ε * Fintype.card Ω

/-- `layers of β externally ε-approximate X` ([LukaRank] L243): `X ⊆ ⋃ layers` with `|⋃ layers ∖ X| ≤ ε |Ω|`. -/
def ExtApprox {Ω : Type*} [Fintype Ω] {p s : ℕ} (β : Ω → Fin s → ZMod p) (X : Set Ω) (ε : ℝ) : Prop :=
  ∃ L : Finset (Fin s → ZMod p), (∀ x, x ∈ X → β x ∈ L) ∧
    ((Finset.univ.filter fun x => β x ∈ L ∧ x ∉ X).card : ℝ) ≤ ε * Fintype.card Ω

/-- `conv_m ⋯ conv_1 f` ([LukaRank] L258-L262): the package-0 directional convolution `dirConv` in directions
`0, …, m-1` (0-based), direction `0` first. `dirConv i f x = 𝔼_y f(…, y + x_i, …) conj f(…, y, …)` is the source's. -/
def convPrefix {n : ℕ} {G : Fin n → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (f : (∀ i, G i) → ℂ) : (m : ℕ) → m ≤ n → (∀ i, G i) → ℂ
  | 0, _ => f
  | m + 1, h => dirConv ⟨m, h⟩ (convPrefix f m (Nat.le_of_succ_le h))

/-- **Weak(k+1)** (`LukaRank.weakInvThm`, [LukaRank] L232-L237), `F = F_p`: constants `C, D > 0` depending only on `k`; for every
`p`, every multilinear `α : G_{[k+1]} → F_p` with `𝔼 χ(α) ≥ c > 0` there are `r ≤ C log^D(c⁻¹)` multilinear `β_i` on
`∅ ≠ I_i ⊆ [k]` with `{β = 0} ⊆ {α = 0}`. -/
def WeakInv (k : ℕ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
      ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
          ∃ (I : Fin r → Finset (Fin (k + 1))) (β : Fin r → (∀ i, G i) → ZMod p),
            (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last k) ∧ IsFormOn p (I j) (β j)) ∧
            ∀ x, (∀ j, β j x = 0) → α x = 0

/-- **Strong(k+1)** (`LukaRank.strongInvThm`, [LukaRank] L239-L241): the body is exactly that of the frozen
`RestrictedAPInverse.LukaRank.strongInvThm k`, so that `fun k => (proof : StrongInv k)` closes it. -/
def StrongInv (k : ℕ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
      ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
        ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
          ∃ (I : Fin r → Finset (Fin (k + 1))) (β γ : Fin r → (∀ i, G i) → ZMod p),
            (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last k) ∧ IsFormOn p (I j) (β j) ∧
              IsFormOn p (I j)ᶜ (γ j)) ∧
            ∀ x, α x = ∑ j, β j x * γ j x

/-- **Inner(k+1)** (`LukaRank.innerAppThm`, [LukaRank] L248-L249): constants `C, D > 0` depending only on `k`; for every `p`,
finite `F_p`-space `H`, `ε > 0` and multiaffine `B_1..B_r : G_{[k+1]} → H`, with `Z_λ = {∑ λ_i B_i = 0}`, there are
`s ≤ C (r log_{|F|}(|F| ε⁻¹))^D` and a multiaffine `β : G_{[k+1]} → F_p^s` such that for each `λ ∈ F_p^r` layers of `β`
internally `ε`-approximate `Z_λ`. (`log_{|F|}(|F|ε⁻¹) = logb p (p/ε)`; `0 < ε` only, as printed.) -/
def InnerInv (k : ℕ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (ε : ℝ), 0 < ε →
      ∀ (r : ℕ) (B : Fin r → (∀ i, G i) → H), (∀ j, IsMultiaffine (B j)) →
        ∃ s : ℕ, (s : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
          ∃ β : (∀ i, G i) → Fin s → ZMod p, IsMultiaffine β ∧
            ∀ lam : Fin r → ZMod p,
              IntApprox β {x | ∑ j, lam j • B j x = 0} ε

/-- **Columns(k+1)** (`LukaRank.denseColumnsThm`, [LukaRank] L251-L256): constants depending only on `k`; for every `p`, `ε > 0`,
multiaffine `α : G_{[k+1]} → F_p^r` and `S ⊆ F_p^r`, with the set of `ε`-dense columns
`X = {x' ∈ G_{[k]} : |{y ∈ G_{k+1} : α(x', y) ∈ S}| ≥ ε |G_{k+1}|}`, there are `s ≤ C (r log_{|F|}(|F| ε⁻¹))^D` and a multiaffine
`β : G_{[k]} → F_p^s` such that layers of `β` `ε`-internally and `ε`-externally approximate `X`. -/
def ColumnsInv (k : ℕ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (ε : ℝ), 0 < ε → ∀ (r : ℕ) (α : (∀ i, G i) → Fin r → ZMod p), IsMultiaffine α →
      ∀ S : Set (Fin r → ZMod p),
        ∃ s : ℕ, (s : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
          ∃ β : (∀ i : Fin k, G i.castSucc) → Fin s → ZMod p, IsMultiaffine β ∧
            IntApprox β {x' | ε * Fintype.card (G (Fin.last k)) ≤
              ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ)} ε ∧
            ExtApprox β {x' | ε * Fintype.card (G (Fin.last k)) ≤
              ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ)} ε

/-- **Conv(k+1, l+1)** (`LukaRank.convAppThm`, [LukaRank] L260-L263), `l : Fin (k+1)` the 0-based direction: constants depending
only on `k, l`; for every `p`, `ε > 0` and multilinear `α : G_{[k+1]} → F_p^r` with `Z = {α = 0}` there are `s, t ≤ C (r log_{|F|}
(|F| ε⁻¹))^D`, multiaffine forms `β_1..β_s : G_{[k+1]} → F_p`, a multiaffine `γ : G_{[k+1]∖{l}} → F_p^t` (a multiaffine function
of the full point that ignores coordinate `l`), constants `c_i ∈ ℂ`, `ρ_i ∈ span{β_j}` (`ρ_i = ∑_j μ_{ij} β_j`) and layers `Λ`
of `γ` with
`|conv_{l+1} ⋯ conv_1 Z(x) - ∑_i c_i χ(ρ_i(x))| ≤ ε` for all `x` outside `(⋃ layers) × G_l`, `|⋃ layers| ≤ ε |G_{[k+1]∖l}|` (the same
as `#{x : γ x ∈ Λ} ≤ ε |G_{[k+1]}|`) and `∑ |c_i| ≤ 1`. `χ = ep p`. -/
def ConvInv (k : ℕ) (l : Fin (k + 1)) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (ε : ℝ), 0 < ε → ∀ (r : ℕ) (α : Fin r → (∀ i, G i) → ZMod p),
      (∀ j, IsFormOn p Finset.univ (α j)) →
        ∃ s t : ℕ, (s : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
          (t : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
          ∃ (β : Fin s → (∀ i, G i) → ZMod p) (γ : (∀ i, G i) → Fin t → ZMod p) (m : ℕ) (c : Fin m → ℂ)
            (μ : Fin m → Fin s → ZMod p) (Λ : Finset (Fin t → ZMod p)),
            (∀ j, IsMultiaffine (β j)) ∧ IsMultiaffine γ ∧
            (∀ (x : ∀ i, G i) (z : G l), γ (Function.update x l z) = γ x) ∧
            (∑ i, ‖c i‖ ≤ 1) ∧
            (((Finset.univ.filter fun x : (∀ i, G i) => γ x ∈ Λ).card : ℝ) ≤ ε * Fintype.card (∀ i, G i)) ∧
            ∀ x : (∀ i, G i), γ x ∉ Λ →
              ‖convPrefix (fun y => if ∀ j, α j y = 0 then (1 : ℂ) else 0) (l.val + 1) (Nat.succ_le_of_lt l.2) x -
                ∑ i, c i * ep p (∑ j, μ i j * β j x)‖ ≤ ε

end RestrictedAPInverse.Rank
