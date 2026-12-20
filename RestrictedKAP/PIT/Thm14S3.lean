module

public import RestrictedKAP.PIT.Thm14S2

/-!
# (S3) at arity four: Lemma R (restriction to prescribed unary supports), dual form

Stage (S3) of the plan in `Thm14B.lean` towards `RanSteps.Cross.MeanStmtFour p`.  Files:
`Thm14S3.lean` (this file: statement, pen-and-paper proof, three-slot tools),
`Thm14S3Slot.lean` (the normal form of (S2) and the view from one slot),
`Thm14S3Three.lean` (`lemmaR_pat3`), `Thm14S3Two.lean` (`lemmaR_pat2`, `lemmaR_pat2_sum`).
No `sorry`; nothing is left as a hypothesis.

## How Lemma R is consumed at `d = 3`, and the form chosen here

At `d = 3` the proof never uses the primal Lemma R of `RanThree.lean`
(`D = G + E' + F'`) but its *dual form* (`RanThree2Core.Sys.lemmaR2`, `RanThree2One.stage1_core`):
a table gives for each label `h` boxes `N_h` (kernels of the unary factors of the error slices)
and `K_h` (kernels of the moving supports) with `T_h = Φτ_h` at the points of `N_h` whose set of
slots lying in `K_h` belongs to a family `𝒰` (`Tab.van`).  For a triangle the element
`Φτ = Φ(τ_h + τ_a - τ_{h+a})` of the fixed ideal vanishes at such points, and Lemma R says:

* (`lemmaR2`, the case `|S| ≥ 2`) if `Φτ` vanishes on `N` whenever two slots are in `K`, then
  `Φτ` vanishes on a sub-box `N' ≤ N` with `L codim(N' ≤ N) ≤ 6 (c₀ + codim N + codim K)`;
* (`stage1_core`, the case `S = {s}`) if `Φτ` vanishes on `K`, each `τ_u` vanishes on `K_u`
  on a box of small codimension.

In `shift_one` the conclusion is applied at the points `x' = (M x_i, x_j)`: there
`f_h(x') = Φτ(x') = 0`.  At `d = 4` an error contains binary-binary products, which do not vanish
on a box, so the table has to read `T_h = Φ_h + E_h` at the pattern points of `N_h`,
`Φ_h = Φτ_h + Φθ_h` in the fixed ideal, `E_h` a sum of `m_h` binary-binary products; a triangle
gives `Φ = E` (`w = m_h + m_a + m_{h+a}` products) at the pattern points of
`N = N_h ∩ N_a ∩ N_{h+a}` with respect to `K = K_h ∩ K_a ∩ K_{h+a}`.  The shift needs `Φ(x')` as
(few products) + (terms whose fixed factor is off the shifted slot).  This is what is proved.

## Statement

Fixed data: a `Setup` `S` (boxes `X ≤ Y`, six `𝒬^{st}` of strict slope `L ≥ 866602` on `Y`,
`w` binary-binary products `E`), four ternary spaces `𝒯_v` with `SlopeT`, a finite field with
`≥ 3` elements.  A box `N` with `X ≤ N ≤ Y`: `N` is the free box and `X = N ∩ K` the kernel box
(a slot is "in `K`" iff it is in `X`).  `c = codim(X ≤ Y)`, `C₀ = 36923523516958`.
`T = (τ^{st})` (`Coef4`, values in `𝒬^{st}`), `θ = (θ_v : X_v → 𝒯_v)` (`Tern4`),
`Φ = ∑ Φτ^{st} + ∑ Φθ_v`.  For a pair `ab` with complement `{c, d}` the tensor `τ^{ab}` is a
function of `(x_c, x_d)` with values in the forms on `(x_a, x_b)`.

**Lemma R, `k = 1`** (pattern: four slots in `K`).  This is (S2) (`bounded_presentation`), in
the normal form `s3_normal`: there are `M ≤ X` and `T' = (s^{st})` with values in `𝒬^{st}`,
`ΦT' = ΦT` *identically* (the difference is Koszul), `θ_v = 0` on `M_v`,
`s^{ab}(M_c × M_d) ⊆ D^{ab}`, `codim(M ≤ X), dim D^{ab} ≤ n₀`, `L n₀ ≤ C₀ (L w + c)`.

**Lemma R, `k = 2`** (`lemmaR_pat3`).  *If `Φ = E` at the points of `N` with at least three
slots in `X`, then there are boxes `M ≤ X`, `M ≤ N' ≤ N`, spaces `D^{ab} ≤ 𝒬^{ab}` and `T'` as
above (`ΦT' = ΦT` identically) with: `θ_v = 0` on `N'_v`; `s^{ab}(x_c, x_d) ∈ D^{ab}` when one of
`x_c, x_d` is in `M` and the other in `N'`; `codim(M ≤ X), codim(N' ≤ N), dim D^{ab} ≤ n`,
`L n ≤ (629 C₀ + 480)(L w + c)`.*
So on `N'`: `Φ = ∑ s^{ab}(x_c, x_d)(x_a, x_b)`, and a term is a sum of `≤ n` products with a
fixed factor unless both `x_c, x_d` are outside `M`: the surviving terms have their fixed factor
`𝒬^{ab}` off the two slots `c, d` carrying the supports (`F'` of the primal Lemma R for
`S = {c, d}`), all ternary terms are gone.

**Lemma R, `k ≥ 3`** (`lemmaR_pat2`, `lemmaR_pat2_sum`).  *If `Φ = E` at the points of `N` with
at least two slots in `X`, then there are a box `N'' ≤ N`, `D^{ab} ≤ 𝒬^{ab}` and `T'` with
`θ_v = 0` on `N''_v`, `s^{ab}(N''_c × N''_d) ⊆ D^{ab}`, `codim(N'' ≤ N), dim D^{ab} ≤ n`,
`L n ≤ (307 (629 C₀ + 480) + 234)(L w + c)`; in particular on `N''` (no pattern)
`Φ = ∑ Φτ₁^{ab}` with `τ₁^{ab}` valued in `D^{ab}` everywhere: `≤ 6n` products with a fixed
factor (`F' = 0`).*  This is the analogue of `Sys.lemmaR2`.

In all cases `n ≤ C (w + c / L)`: the unary data (`N`, `K`) cost `c / L`, the products cost `w`.
No extra hypothesis is needed beyond those of (S2) (`|F| ≥ 3`, `L ≥ 866602`, element-wise
ternary slope).  Consumption in the shift at the slot `i` (stage `k`, family `𝒰`): at
`x' = (M x_i, x_j)` the pattern of `x'` contains the pattern of `x` minus `i`; for `k ≥ 3`,
`Φ(x') = ∑ τ₁(x')`, products composed with `M`; for `k = 2`, `Φ(x') = ∑ s^{ab}(x'_c, x'_d)`, where
either one of `c, d` is in the pattern (products) or `{a, b}` is the pattern: the fixed factor
`Q^{ab}` is off the slot `i`, so the term stays in the fixed ideal after composition with `M`.
(Here "in the pattern" has to mean "in `M`", not only in `X`: the consumer replaces `N` by a
sub-box `N₁` with `N₁ ∩ K ≤ M`, of codimension `≤ codim(M ≤ X) ≤ n` in `N`.  The consumer, stage
(S5), does not exist yet, so this matching is by design and has not been tested by a use.)

## Proof

*Step 0* (`s3_normal`).  (S2) gives `M`, `τ'^{st}` valued in `D^{st}`, Koszul `κ` with
`τ = τ' + tr κ`, `σ = σ' - κ` on `M`.  Put `s = τ - tr κ`, `s' = σ + κ`.

*View from a slot `v`* (`slot1_pt`, …, `slot4_pt`).  Fix `x_v` and write the triple `v^c` as
`{a, b, c}`.  In `ΦT'(x) + Φθ(x) = E(x)` the terms are: `θ_v(x_v)`; the three coefficient terms
`s^{ab}(x_v, x_c)(x_a, x_b)` (pairs inside the triple); the terms `s^{va}(x_b, x_c)(x_v, x_a)`,
`θ_a(x_a)(x_v, …)`; and the products of `E`, each of which has `x_v` in one factor
`A_e(x_v, x_a)`.  If `s^{va}(x_b, x_c) ∈ D^{va}`, the term vanishes when `x_a` is in the kernel
of the `dim D^{va}` unary forms `q(x_v, ·)`, `q ∈ D^{va}`; a product vanishes when `x_a` is in
the kernel of `A_e(x_v, ·)`.  So there are `K_a, K_b, K_c` (depending on `x_v`) of codimension
`≤ w + n` each, such that at points of `K` where the `s^{va}` are in `D^{va}` and the `θ_a`
vanish, `Φ = E` reads `θ_v(x_v) + ∑ (coefficient terms) = 0`.

*Three-slot tools.*  (`tern_rank`) If for every `x ∈ N_V` the form `θ(x)` is in the lower ideal
on a box of codimension `≤ m` in `Y`, then `L rk(θ|N_V) ≤ m` (`SlopeT`, element-wise).
(`three_R2`, Lemma Z/R on three slots with strict slopes) If `c₃ + c₂ + c₁ = 0` at the points of
a box `Z` with two slots in a sub-box `B`, then
`L (rk c₁|Z_A + rk c₂|Z_B + rk c₃|Z_C) ≤ 4 codim(B ≤ Y)`: the forms `c₁(Z_A)` vanish on
`(B_B ∩ ker c₂) × (B_C ∩ ker c₃)`, so `L rk c₁|Z ≤ codim B_B + codim B_C + rk c₂|B + rk c₃|B`;
add the three inequalities and absorb (`L ≥ 4`).
(`capture`, from the matrix-space lemma `pencil_capture`) If `c(x, ·)` has rank `≤ r` on `M_A`
for every `x ∈ N_V`, then `c(N_V × M'_A) ⊆ D` with `codim(M'_A ≤ M_A) + dim D ≤ 3r`.
(`view`) = `three_R2` at each `x_v`, then `capture`: with `Z = N ∩ K(x_v)`, `B = M ∩ K(x_v)`, the
rank of `c_i(x_v, ·)` on `N` is `≤ r = (w + n) + 4 (codim(M ≤ Y) + 3 (w + n)) / L`.

*`k = 2`.*  For `x_v ∈ N_v` and the other slots in `M`: the pattern hypothesis applies,
`s^{va}(M × M) ⊆ D₀`, `θ_a(M_a) = 0`.  So `θ_v(x_v)` is in the lower ideal on `M ∩ K(x_v)`
(`tern_rank`: `L rk(θ_v|N_v) ≤ c + n₀ + 3 (w + n₀)`; `N'_v = N_v ∩ ker θ_v`), and for
`x_v ∈ N'_v` the coefficient terms form a three-slot syzygy on `M ∩ K(x_v)` (`view` with
`N = M`): `s^{ab}(N'_v × M'_c) ⊆ D`.  Do this for the four slots and intersect.

*`k ≥ 3`.*  Apply `k = 2`; now for `x_v ∈ N'_v`, the triple in `N' ∩ K(x_v)` with two slots in
`M'`: the pattern hypothesis (two slots in `X`) applies, `θ = 0` on `N'`, and
`s^{va}(x_b, x_c) ∈ D` because one of `x_b, x_c` is in `M'` and the other in `N'`.  So the
coefficient terms satisfy the hypothesis of `three_R2` with `Z = N' ∩ K`, `B = M' ∩ K`, and
`view` gives `s^{ab}(N'_v × N''_c) ⊆ D'`.  The slots `v = 1, 2, 3` cover the six pairs.  ∎

Remark.  The previous sketch (`Thm14S4.lean`) is confirmed with one change: Lemma Z per slice
does not give rank `O((R' + c₀ + w)/L)` but `O(w + (c₀ + R')/L)` (the kernels `K(x_v)` of the
`w` products depend on `x_v` and are paid in full); this is what the statement needs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Gen

variable {F : Type} [Field F] [Fintype F]
  {V A B C U : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- The kernel of the unary forms `q(x, ·)`, `q ∈ D`. -/
theorem exists_ker_left (D : Submodule F (Bil F A B)) (x : A) :
    ∃ Z : Submodule F B, (∀ W : Submodule F B, cdim W Z ≤ finrank F D) ∧
      ∀ b ∈ Z, ∀ q ∈ D, q x b = 0 := by
  obtain ⟨Z, hZc, hZ⟩ := exists_ker_sub (M := Bil F A B) D (evL x)
  exact ⟨Z, hZc, fun b hb q hq => hZ b hb q hq⟩

/-- The kernel of the unary forms `q(·, y)`, `q ∈ D`. -/
theorem exists_ker_right (D : Submodule F (Bil F A B)) (y : B) :
    ∃ Z : Submodule F A, (∀ W : Submodule F A, cdim W Z ≤ finrank F D) ∧
      ∀ a ∈ Z, ∀ q ∈ D, q a y = 0 := by
  obtain ⟨Z, hZc, hZ⟩ := exists_ker_sub (M := Bil F A B) D (evR y)
  exact ⟨Z, hZc, fun a ha q hq => hZ a ha q hq⟩

/-- The kernel of the unary forms `A_e(·, y)`. -/
theorem exists_ker_fam' {Ee : Type} [Fintype Ee] (Ae : Ee → Bil F A B) (y : B) :
    ∃ Z : Submodule F A, (∀ W : Submodule F A, cdim W Z ≤ Fintype.card Ee) ∧
      ∀ a ∈ Z, ∀ e, Ae e a y = 0 := by
  obtain ⟨Z, hZc, hZ⟩ := exists_ker_fam (fun e => fl (Ae e)) y
  exact ⟨Z, hZc, fun a ha e => by simpa using hZ a ha e⟩

/-- **The ternary coefficients** (`SlopeT`): if every `θ(x)`, `x ∈ N_V`, is in the lower ideal on
a box of codimension `≤ n` in `Y`, the rank of `θ` on `N_V` is `≤ n / L`. -/
theorem tern_rank {YA : Submodule F A} {YB : Submodule F B} {YC : Submodule F C} {L : ℕ}
    {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {𝒯 : Submodule F (Tri F A B C)}
    (hT : SlopeT YA YB YC L 𝒬AB 𝒬AC 𝒬BC 𝒯) (θ : V →ₗ[F] Tri F A B C) (hθ : ∀ x, θ x ∈ 𝒯)
    (NV : Submodule F V) (n : ℕ)
    (h : ∀ x ∈ NV, ∃ (ZA : Submodule F A) (ZB : Submodule F B) (ZC : Submodule F C),
      ZA ≤ YA ∧ ZB ≤ YB ∧ ZC ≤ YC ∧ cdim YA ZA + cdim YB ZB + cdim YC ZC ≤ n ∧
        Low3 𝒬AB 𝒬AC 𝒬BC ZA ZB ZC (θ x)) :
    L * cdim NV (LinearMap.ker θ) ≤ n := by
  rw [cdim_ker]
  rcases Nat.eq_zero_or_pos (finrank F ↥(NV.map θ)) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨t, ht, hN⟩ := hT (NV.map θ) (by rintro _ ⟨x, -, rfl⟩; exact hθ x) hpos
    obtain ⟨x, hx, rfl⟩ := ht
    obtain ⟨ZA, ZB, ZC, hA, hB, hC, hn, hlow⟩ := h x hx
    exact ((hN ZA ZB ZC hA hB hC hlow).trans_le hn).le

/-- One pair of `three_R2`. -/
theorem pair_R2 {YB : Submodule F B} {YC : Submodule F C} {L : ℕ}
    {𝒬BC : Submodule F (Bil F B C)} (hBC : SlopeS YB YC L 𝒬BC)
    (c1 : A →ₗ[F] Bil F B C) (h1 : ∀ a, c1 a ∈ 𝒬BC) {E2 E3 : Type} [AddCommGroup E2]
    [Module F E2] [AddCommGroup E3] [Module F E3] (c2 : B →ₗ[F] E2) (c3 : C →ₗ[F] E3)
    (ZA : Submodule F A) (ZB BB : Submodule F B) (ZC BC : Submodule F C)
    (hBB : BB ≤ ZB) (hBC' : BC ≤ ZC) (hZB : ZB ≤ YB) (hZC : ZC ≤ YC)
    (hv : ∀ a ∈ ZA, ∀ b ∈ BB, ∀ c ∈ BC, c2 b = 0 → c3 c = 0 → c1 a b c = 0) :
    L * cdim ZA (LinearMap.ker c1) ≤
      cdim YB BB + cdim ZB (LinearMap.ker c2) + (cdim YC BC + cdim ZC (LinearMap.ker c3)) := by
  have b1 := hBC (ZA.map c1) (by rintro _ ⟨a, -, rfl⟩; exact h1 a)
    (LinearMap.ker c2 ⊓ BB) (LinearMap.ker c3 ⊓ BC)
    (inf_le_right.trans (hBB.trans hZB)) (inf_le_right.trans (hBC'.trans hZC))
    (by
      rintro _ ⟨a, ha, rfl⟩ b hb c hc
      exact hv a ha b hb.2 c hc.2 (LinearMap.mem_ker.1 hb.1) (LinearMap.mem_ker.1 hc.1))
  rw [← cdim_ker] at b1
  have a2 := cdim_chain YB BB (LinearMap.ker c2)
  have a3 := cdim_chain YC BC (LinearMap.ker c3)
  have m2 := cdim_mono_left hBB (LinearMap.ker c2)
  have m3 := cdim_mono_left hBC' (LinearMap.ker c3)
  omega

/-- **Lemma Z / Lemma R on three slots, strict slopes.**  If the element with coefficient maps
`c₁, c₂, c₃` vanishes at the points of the box `Z` with at least two slots in the sub-box `B`,
the ranks of the coefficient maps on `Z` add up to at most `4 codim(B ≤ Y) / L`. -/
theorem three_R2 {YA : Submodule F A} {YB : Submodule F B} {YC : Submodule F C} {L : ℕ}
    (hL : 4 ≤ L) {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} (hAB : SlopeS YA YB L 𝒬AB) (hAC : SlopeS YA YC L 𝒬AC)
    (hBC : SlopeS YB YC L 𝒬BC) (c1 : A →ₗ[F] Bil F B C) (c2 : B →ₗ[F] Bil F A C)
    (c3 : C →ₗ[F] Bil F A B) (h1 : ∀ a, c1 a ∈ 𝒬BC) (h2 : ∀ b, c2 b ∈ 𝒬AC)
    (h3 : ∀ c, c3 c ∈ 𝒬AB) (ZA BA : Submodule F A) (ZB BB : Submodule F B)
    (ZC BC : Submodule F C) (hBA : BA ≤ ZA) (hBB : BB ≤ ZB) (hBC' : BC ≤ ZC) (hZA : ZA ≤ YA)
    (hZB : ZB ≤ YB) (hZC : ZC ≤ YC)
    (hrel : ∀ a ∈ ZA, ∀ b ∈ ZB, ∀ c ∈ ZC,
      ((b ∈ BB ∧ c ∈ BC) ∨ (a ∈ BA ∧ c ∈ BC) ∨ (a ∈ BA ∧ b ∈ BB)) →
        c3 c a b + c2 b a c + c1 a b c = 0) :
    L * (cdim ZA (LinearMap.ker c1) + cdim ZB (LinearMap.ker c2) +
      cdim ZC (LinearMap.ker c3)) ≤ 4 * (cdim YA BA + cdim YB BB + cdim YC BC) := by
  have b1 := pair_R2 hBC c1 h1 c2 c3 ZA ZB BB ZC BC hBB hBC' hZB hZC
    (fun a ha b hb c hc e2 e3 => by
      have := hrel a ha b (hBB hb) c (hBC' hc) (Or.inl ⟨hb, hc⟩)
      rw [e2, e3] at this
      simpa using this)
  have b2 := pair_R2 hAC c2 h2 c1 c3 ZB ZA BA ZC BC hBA hBC' hZA hZC
    (fun b hb a ha c hc e1 e3 => by
      have := hrel a (hBA ha) b hb c (hBC' hc) (Or.inr (Or.inl ⟨ha, hc⟩))
      rw [e1, e3] at this
      simpa using this)
  have b3 := pair_R2 hAB c3 h3 c1 c2 ZC ZA BA ZB BB hBA hBB hZA hZB
    (fun c hc a ha b hb e1 e2 => by
      have := hrel a (hBA ha) b (hBB hb) c hc (Or.inr (Or.inr ⟨ha, hb⟩))
      rw [e1, e2] at this
      simpa using this)
  have m1 := Nat.mul_le_mul_right (cdim ZA (LinearMap.ker c1)) hL
  have m2 := Nat.mul_le_mul_right (cdim ZB (LinearMap.ker c2)) hL
  have m3 := Nat.mul_le_mul_right (cdim ZC (LinearMap.ker c3)) hL
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- **Capture** (matrix-space lemma): if `c(x, ·)` has rank `≤ r` on `M_A` for all `x ∈ N_V`,
then `c` maps `N_V × M'_A` into `D`, with `codim(M'_A ≤ M_A) + dim D ≤ 3r`. -/
theorem capture (hF : 3 ≤ Fintype.card F) (c : V →ₗ[F] A →ₗ[F] U) (NV : Submodule F V)
    (MA : Submodule F A) (𝒬 : Submodule F U) (hc : ∀ x a, c x a ∈ 𝒬) (r : ℕ)
    (hr : ∀ x ∈ NV, cdim MA (LinearMap.ker (c x)) ≤ r) :
    ∃ (MA' : Submodule F A) (D : Submodule F U), MA' ≤ MA ∧ D ≤ 𝒬 ∧
      cdim MA MA' + finrank F D ≤ 3 * r ∧ ∀ x ∈ NV, ∀ a ∈ MA', c x a ∈ D := by
  obtain ⟨πA, hπA, hπA'⟩ := exists_proj MA
  obtain ⟨πV, hπV, hπV'⟩ := exists_proj NV
  set e : A →ₗ[F] V →ₗ[F] U := (c.flip).compl₁₂ πA πV with he
  have hea : ∀ a x, e a x = c (πV x) (πA a) := fun a x => rfl
  obtain ⟨A0, D, hcost, hmem⟩ := pencil_capture hF e r (by
    intro x'
    have h1 : LinearMap.range (e.flip x') ≤ MA.map (c (πV x')) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨πA a, hπA a, rfl⟩
    have h2 := Submodule.finrank_mono h1
    rw [← cdim_ker] at h2
    exact h2.trans (hr _ (hπV x')))
  refine ⟨MA ⊓ A0, D ⊓ 𝒬, inf_le_left, inf_le_right, ?_, fun x hx a ha => ⟨?_, hc x a⟩⟩
  · have h1 := cdim_le_quot MA A0
    have h2 := Submodule.finrank_quotient_add_finrank A0
    have h3 : finrank F ↥(D ⊓ 𝒬) ≤ finrank F D := Submodule.finrank_mono inf_le_left
    rw [cdim_inf_self']
    omega
  · have := hmem a ha.2 x
    rwa [hea, hπV' x hx, hπA' a ha.1] at this

/-- **The view from one slot.**  For every `x ∈ N_V` let the three-slot element with coefficient
maps `c₁(x), c₂(x), c₃(x)` vanish at the points of `N ∩ K(x)` with two slots in `M`
(`K(x)` of codimension `≤ w` in each slot).  Then `c_i` maps `N_V × N'` into small spaces. -/
theorem view (hF : 3 ≤ Fintype.card F) {YA : Submodule F A} {YB : Submodule F B}
    {YC : Submodule F C} {L : ℕ} (hL : 4 ≤ L) {𝒬AB : Submodule F (Bil F A B)}
    {𝒬AC : Submodule F (Bil F A C)} {𝒬BC : Submodule F (Bil F B C)}
    (hAB : SlopeS YA YB L 𝒬AB) (hAC : SlopeS YA YC L 𝒬AC) (hBC : SlopeS YB YC L 𝒬BC)
    (c1 : V →ₗ[F] A →ₗ[F] Bil F B C) (c2 : V →ₗ[F] B →ₗ[F] Bil F A C)
    (c3 : V →ₗ[F] C →ₗ[F] Bil F A B) (h1 : ∀ x a, c1 x a ∈ 𝒬BC) (h2 : ∀ x b, c2 x b ∈ 𝒬AC)
    (h3 : ∀ x c, c3 x c ∈ 𝒬AB) (NV : Submodule F V) (NA MA : Submodule F A)
    (NB MB : Submodule F B) (NC MC : Submodule F C) (hMA : MA ≤ NA) (hMB : MB ≤ NB)
    (hMC : MC ≤ NC) (hNA : NA ≤ YA) (hNB : NB ≤ YB) (hNC : NC ≤ YC) (cM w : ℕ)
    (hcM : cdim YA MA + cdim YB MB + cdim YC MC ≤ cM)
    (hrel : ∀ x ∈ NV, ∃ (KA : Submodule F A) (KB : Submodule F B) (KC : Submodule F C),
      (∀ W, cdim W KA ≤ w) ∧ (∀ W, cdim W KB ≤ w) ∧ (∀ W, cdim W KC ≤ w) ∧
      ∀ a ∈ NA ⊓ KA, ∀ b ∈ NB ⊓ KB, ∀ c ∈ NC ⊓ KC,
        ((b ∈ MB ∧ c ∈ MC) ∨ (a ∈ MA ∧ c ∈ MC) ∨ (a ∈ MA ∧ b ∈ MB)) →
          c3 x c a b + c2 x b a c + c1 x a b c = 0) :
    ∃ (NA' : Submodule F A) (NB' : Submodule F B) (NC' : Submodule F C)
      (DBC : Submodule F (Bil F B C)) (DAC : Submodule F (Bil F A C))
      (DAB : Submodule F (Bil F A B)),
      (NA' ≤ NA ∧ NB' ≤ NB ∧ NC' ≤ NC) ∧ (DBC ≤ 𝒬BC ∧ DAC ≤ 𝒬AC ∧ DAB ≤ 𝒬AB) ∧
      (L * (cdim NA NA' + finrank F DBC) ≤ 3 * (L * w + 4 * (cM + 3 * w)) ∧
        L * (cdim NB NB' + finrank F DAC) ≤ 3 * (L * w + 4 * (cM + 3 * w)) ∧
        L * (cdim NC NC' + finrank F DAB) ≤ 3 * (L * w + 4 * (cM + 3 * w))) ∧
      (∀ x ∈ NV, ∀ a ∈ NA', c1 x a ∈ DBC) ∧ (∀ x ∈ NV, ∀ b ∈ NB', c2 x b ∈ DAC) ∧
      (∀ x ∈ NV, ∀ c ∈ NC', c3 x c ∈ DAB) := by
  have hL0 : 0 < L := by omega
  set r : ℕ := w + 4 * (cM + 3 * w) / L with hr
  have hLr : L * (3 * r) ≤ 3 * (L * w + 4 * (cM + 3 * w)) := by
    have := Nat.mul_div_le (4 * (cM + 3 * w)) L
    rw [hr, show L * (3 * (w + 4 * (cM + 3 * w) / L)) =
      3 * (L * w + L * (4 * (cM + 3 * w) / L)) by ring]
    omega
  have key : ∀ x ∈ NV, cdim NA (LinearMap.ker (c1 x)) ≤ r ∧
      cdim NB (LinearMap.ker (c2 x)) ≤ r ∧ cdim NC (LinearMap.ker (c3 x)) ≤ r := by
    intro x hx
    obtain ⟨KA, KB, KC, kA, kB, kC, hk⟩ := hrel x hx
    have t := three_R2 hL hAB hAC hBC (c1 x) (c2 x) (c3 x) (h1 x) (h2 x) (h3 x)
      (NA ⊓ KA) (MA ⊓ KA) (NB ⊓ KB) (MB ⊓ KB) (NC ⊓ KC) (MC ⊓ KC)
      (inf_le_inf_right _ hMA) (inf_le_inf_right _ hMB) (inf_le_inf_right _ hMC)
      (inf_le_left.trans hNA) (inf_le_left.trans hNB) (inf_le_left.trans hNC)
      (fun a ha b hb c hc hp => hk a ha b hb c hc (by
        rcases hp with hp | hp | hp
        · exact Or.inl ⟨hp.1.1, hp.2.1⟩
        · exact Or.inr (Or.inl ⟨hp.1.1, hp.2.1⟩)
        · exact Or.inr (Or.inr ⟨hp.1.1, hp.2.1⟩)))
    have i1 := cdim_inf_le YA MA KA
    have i2 := cdim_inf_le YB MB KB
    have i3 := cdim_inf_le YC MC KC
    have j1 := kA YA; have j2 := kB YB; have j3 := kC YC
    have t' : L * (cdim (NA ⊓ KA) (LinearMap.ker (c1 x)) + cdim (NB ⊓ KB) (LinearMap.ker (c2 x)) +
        cdim (NC ⊓ KC) (LinearMap.ker (c3 x))) ≤ 4 * (cM + 3 * w) := t.trans (by omega)
    have q : cdim (NA ⊓ KA) (LinearMap.ker (c1 x)) + cdim (NB ⊓ KB) (LinearMap.ker (c2 x)) +
        cdim (NC ⊓ KC) (LinearMap.ker (c3 x)) ≤ 4 * (cM + 3 * w) / L :=
      (Nat.le_div_iff_mul_le hL0).2 (by rw [Nat.mul_comm]; exact t')
    have d1 := (cdim_anti NA (inf_le_left : LinearMap.ker (c1 x) ⊓ (NA ⊓ KA) ≤ _)).trans
      (cdim_chain NA (NA ⊓ KA) (LinearMap.ker (c1 x)))
    have d2 := (cdim_anti NB (inf_le_left : LinearMap.ker (c2 x) ⊓ (NB ⊓ KB) ≤ _)).trans
      (cdim_chain NB (NB ⊓ KB) (LinearMap.ker (c2 x)))
    have d3 := (cdim_anti NC (inf_le_left : LinearMap.ker (c3 x) ⊓ (NC ⊓ KC) ≤ _)).trans
      (cdim_chain NC (NC ⊓ KC) (LinearMap.ker (c3 x)))
    rw [cdim_inf_self'] at d1 d2 d3
    have l1 := kA NA; have l2 := kB NB; have l3 := kC NC
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨NA', DBC, a1, a2, a3, a4⟩ := capture hF c1 NV NA 𝒬BC h1 r (fun x hx => (key x hx).1)
  obtain ⟨NB', DAC, b1, b2, b3, b4⟩ := capture hF c2 NV NB 𝒬AC h2 r
    (fun x hx => (key x hx).2.1)
  obtain ⟨NC', DAB, e1, e2, e3, e4⟩ := capture hF c3 NV NC 𝒬AB h3 r
    (fun x hx => (key x hx).2.2)
  exact ⟨NA', NB', NC', DBC, DAC, DAB, ⟨a1, b1, e1⟩, ⟨a2, b2, e2⟩,
    ⟨(Nat.mul_le_mul_left L a3).trans hLr, (Nat.mul_le_mul_left L b3).trans hLr,
      (Nat.mul_le_mul_left L e3).trans hLr⟩, a4, b4, e4⟩

/-- **The view from one slot, with the ternary term** (`k = 2`): if for every `x ∈ N_V`,
`θ(x) + ∑ (coefficient terms) = 0` on `M ∩ K(x)`, then `θ` has small rank on `N_V` and the
coefficient maps send `(N_V ∩ ker θ) × M'` into small spaces. -/
theorem viewA (hF : 3 ≤ Fintype.card F) {YA : Submodule F A} {YB : Submodule F B}
    {YC : Submodule F C} {L : ℕ} (hL : 4 ≤ L) {𝒬AB : Submodule F (Bil F A B)}
    {𝒬AC : Submodule F (Bil F A C)} {𝒬BC : Submodule F (Bil F B C)}
    (hAB : SlopeS YA YB L 𝒬AB) (hAC : SlopeS YA YC L 𝒬AC) (hBC : SlopeS YB YC L 𝒬BC)
    {𝒯 : Submodule F (Tri F A B C)} (hT : SlopeT YA YB YC L 𝒬AB 𝒬AC 𝒬BC 𝒯)
    (θ : V →ₗ[F] Tri F A B C) (hθ : ∀ x, θ x ∈ 𝒯)
    (c1 : V →ₗ[F] A →ₗ[F] Bil F B C) (c2 : V →ₗ[F] B →ₗ[F] Bil F A C)
    (c3 : V →ₗ[F] C →ₗ[F] Bil F A B) (h1 : ∀ x a, c1 x a ∈ 𝒬BC) (h2 : ∀ x b, c2 x b ∈ 𝒬AC)
    (h3 : ∀ x c, c3 x c ∈ 𝒬AB) (NV : Submodule F V) (MA : Submodule F A)
    (MB : Submodule F B) (MC : Submodule F C) (hMA : MA ≤ YA) (hMB : MB ≤ YB) (hMC : MC ≤ YC)
    (cM w : ℕ) (hcM : cdim YA MA + cdim YB MB + cdim YC MC ≤ cM)
    (hrel : ∀ x ∈ NV, ∃ (KA : Submodule F A) (KB : Submodule F B) (KC : Submodule F C),
      (∀ W, cdim W KA ≤ w) ∧ (∀ W, cdim W KB ≤ w) ∧ (∀ W, cdim W KC ≤ w) ∧
      ∀ a ∈ MA ⊓ KA, ∀ b ∈ MB ⊓ KB, ∀ c ∈ MC ⊓ KC,
        θ x a b c + c3 x c a b + c2 x b a c + c1 x a b c = 0) :
    L * cdim NV (LinearMap.ker θ) ≤ cM + 3 * w ∧
    ∃ (MA' : Submodule F A) (MB' : Submodule F B) (MC' : Submodule F C)
      (DBC : Submodule F (Bil F B C)) (DAC : Submodule F (Bil F A C))
      (DAB : Submodule F (Bil F A B)),
      (MA' ≤ MA ∧ MB' ≤ MB ∧ MC' ≤ MC) ∧ (DBC ≤ 𝒬BC ∧ DAC ≤ 𝒬AC ∧ DAB ≤ 𝒬AB) ∧
      (L * (cdim MA MA' + finrank F DBC) ≤ 3 * (L * w + 4 * (cM + 3 * w)) ∧
        L * (cdim MB MB' + finrank F DAC) ≤ 3 * (L * w + 4 * (cM + 3 * w)) ∧
        L * (cdim MC MC' + finrank F DAB) ≤ 3 * (L * w + 4 * (cM + 3 * w))) ∧
      (∀ x ∈ NV ⊓ LinearMap.ker θ, ∀ a ∈ MA', c1 x a ∈ DBC) ∧
      (∀ x ∈ NV ⊓ LinearMap.ker θ, ∀ b ∈ MB', c2 x b ∈ DAC) ∧
      (∀ x ∈ NV ⊓ LinearMap.ker θ, ∀ c ∈ MC', c3 x c ∈ DAB) := by
  refine ⟨tern_rank hT θ hθ NV _ (fun x hx => ?_), ?_⟩
  · obtain ⟨KA, KB, KC, kA, kB, kC, hk⟩ := hrel x hx
    refine ⟨MA ⊓ KA, MB ⊓ KB, MC ⊓ KC, inf_le_left.trans hMA, inf_le_left.trans hMB,
      inf_le_left.trans hMC, ?_, -c3 x, -c2 x, -c1 x, fun y => ?_, fun y => ?_, fun y => ?_,
      fun a ha b hb c hc => ?_⟩
    · have i1 := cdim_inf_le YA MA KA
      have i2 := cdim_inf_le YB MB KB
      have i3 := cdim_inf_le YC MC KC
      have j1 := kA YA; have j2 := kB YB; have j3 := kC YC
      omega
    · rw [LinearMap.neg_apply]; exact Submodule.neg_mem _ (h3 x y)
    · rw [LinearMap.neg_apply]; exact Submodule.neg_mem _ (h2 x y)
    · rw [LinearMap.neg_apply]; exact Submodule.neg_mem _ (h1 x y)
    · have := hk a ha b hb c hc
      simp only [LinearMap.neg_apply]
      linear_combination this
  · exact view hF hL hAB hAC hBC c1 c2 c3 h1 h2 h3 (NV ⊓ LinearMap.ker θ) MA MA MB MB MC MC
      le_rfl le_rfl le_rfl hMA hMB hMC cM w hcM (fun x hx => by
        obtain ⟨KA, KB, KC, kA, kB, kC, hk⟩ := hrel x hx.1
        refine ⟨KA, KB, KC, kA, kB, kC, fun a ha b hb c hc _ => ?_⟩
        have := hk a ha b hb c hc
        rw [LinearMap.mem_ker.1 hx.2] at this
        simpa using this)

end Gen

end RestrictedKAP.PIT.Thm14
