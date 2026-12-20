module

public import RestrictedKAP.PIT.Thm14S3Three

/-!
# (S3) at arity four: Lemma R for the pattern "two slots in the kernel box" (`k ≥ 3`)

`lemmaR_pat2`, `lemmaR_pat2_sum` (the analogue of `RanSteps.Three.Sys.lemmaR2`); statement and
proof in `Thm14S3.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

theorem r2_arith {L n1 w c : ℕ} (hL : 1 ≤ L) (hn1 : L * n1 ≤ 23224896292167062 * (L * w + c))
    {b1 b2 b3 b4 b5 b6 : ℕ}
    (g1 : L * b1 ≤ 3 * (L * (w + n1) + 4 * (c + n1 + 3 * (w + n1))))
    (g2 : L * b2 ≤ 3 * (L * (w + n1) + 4 * (c + n1 + 3 * (w + n1))))
    (g3 : L * b3 ≤ 3 * (L * (w + n1) + 4 * (c + n1 + 3 * (w + n1))))
    (g4 : L * b4 ≤ 3 * (L * (w + n1) + 4 * (c + n1 + 3 * (w + n1))))
    (g5 : L * b5 ≤ 3 * (L * (w + n1) + 4 * (c + n1 + 3 * (w + n1))))
    (g6 : L * b6 ≤ 3 * (L * (w + n1) + 4 * (c + n1 + 3 * (w + n1)))) :
    L * (n1 + (b1 + b2 + b3 + b4 + b5 + b6)) ≤ 7130043161695288268 * (L * w + c) := by
  have e : L * (n1 + (b1 + b2 + b3 + b4 + b5 + b6)) =
      L * n1 + (L * b1 + L * b2 + L * b3 + L * b4 + L * b5 + L * b6) := by ring
  have e' : L * (w + n1) = L * w + L * n1 := Nat.mul_add _ _ _
  have p1 : n1 ≤ L * n1 := Nat.le_mul_of_pos_left _ hL
  have p2 : w ≤ L * w := Nat.le_mul_of_pos_left _ hL
  rw [e]
  generalize L * n1 = N1 at *
  generalize L * w = W at *
  omega

theorem pat2_of_pat3 {a b c d : Prop} (h : Pat3 a b c d) : Pat2 a b c d := by
  unfold Pat3 at h; unfold Pat2; tauto

theorem pat2_234 {a b c d : Prop} (h : (c ∧ d) ∨ (b ∧ d) ∨ (b ∧ c)) : Pat2 a b c d := by
  unfold Pat2; tauto

theorem pat2_134 {a b c d : Prop} (h : (c ∧ d) ∨ (a ∧ d) ∨ (a ∧ c)) : Pat2 a b c d := by
  unfold Pat2; tauto

theorem pat2_124 {a b c d : Prop} (h : (b ∧ d) ∨ (a ∧ d) ∨ (a ∧ b)) : Pat2 a b c d := by
  unfold Pat2; tauto

section Main

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

/-- **Lemma R at arity four, pattern "two slots in the kernel box"** (`k ≥ 3`).
If `ΦT + Φθ = E` at the points of the box `N` with at least two slots in the kernel box `S.X`,
then up to Koszul terms (`T.Eqv T'`) there are a box `N'' ≤ N` and spaces `D^{ab} ≤ 𝒬^{ab}` such
that `θ` vanishes on `N''` and `T'^{ab}` maps `N'' × N''` into `D^{ab}`; all costs are `≤ n`,
`L n ≤ 7130043161695288268 (L w + codim(X ≤ Y))`. -/
theorem lemmaR_pat2 (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (T : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (hT : T.In S)
    (hθ : θ.In 𝒯1 𝒯2 𝒯3 𝒯4) (N : Box4 F X1 X2 X3 X4) (hXN : S.X.le N) (hNY : N.le S.Y)
    (hsyz : S.IsSyzP N Pat2 T θ) :
    ∃ (n : ℕ) (N'' : Box4 F X1 X2 X3 X4) (D : Sp6 F X1 X2 X3 X4) (T' : Coef4 F X1 X2 X3 X4),
      N''.le N ∧ cd4 N N'' ≤ n ∧ θ.KerOn N'' ∧ D.Le S ∧ D.DimLE n ∧ T'.In S ∧ T.Eqv T' ∧
      T'.On D N'' N'' ∧
      S.L * n ≤ 7130043161695288268 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) := by
  obtain ⟨n1, M, N', D1, T', ⟨hMX, hMN', hN'N⟩, ⟨hcdM, hcdN⟩, hker, hD1, hfr1, hT', hE,
    ⟨u2, u3, u4, u23, u24, u34⟩, ⟨v2, v3, v4, v23, v24, v34⟩, hn1⟩ :=
    lemmaR_pat3 hF S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 T θ hT hθ N hXN
      (fun x1 h1 x2 h2 x3 h3 x4 h4 hp => hsyz x1 h1 x2 h2 x3 h3 x4 h4 (pat2_of_pat3 hp))
  have hN'Y : N'.le S.Y := Box4.le_trans hN'N hNY
  have hL4 : 4 ≤ S.L := by omega
  have hcYM : cdim S.Y.s1 M.s1 + cdim S.Y.s2 M.s2 + cdim S.Y.s3 M.s3 + cdim S.Y.s4 M.s4 ≤
      cd4 S.Y S.X + n1 := (cd4_chain (K := S.Y) hMX).trans (by omega)
  obtain ⟨t2, t3, t4, s23, s24, s34⟩ := hT'
  obtain ⟨k1, k2, k3, k4⟩ := hker
  have z1 : ∀ x ∈ N'.s1, θ.θ1 x = 0 := fun x hx => LinearMap.mem_ker.1 (k1 hx)
  have z2 : ∀ x ∈ N'.s2, θ.θ2 x = 0 := fun x hx => LinearMap.mem_ker.1 (k2 hx)
  have z3 : ∀ x ∈ N'.s3, θ.θ3 x = 0 := fun x hx => LinearMap.mem_ker.1 (k3 hx)
  have z4 : ∀ x ∈ N'.s4, θ.θ4 x = 0 := fun x hx => LinearMap.mem_ker.1 (k4 hx)
  have i1 : ∀ x, x ∈ M.s1 → x ∈ S.X.s1 := fun x hx => hMX.1 hx
  have i2 : ∀ x, x ∈ M.s2 → x ∈ S.X.s2 := fun x hx => hMX.2.1 hx
  have i3 : ∀ x, x ∈ M.s3 → x ∈ S.X.s3 := fun x hx => hMX.2.2.1 hx
  have i4 : ∀ x, x ∈ M.s4 → x ∈ S.X.s4 := fun x hx => hMX.2.2.2 hx
  have j1 : ∀ x, x ∈ N'.s1 → x ∈ N.s1 := fun x hx => hN'N.1 hx
  have j2 : ∀ x, x ∈ N'.s2 → x ∈ N.s2 := fun x hx => hN'N.2.1 hx
  have j3 : ∀ x, x ∈ N'.s3 → x ∈ N.s3 := fun x hx => hN'N.2.2.1 hx
  have j4 : ∀ x, x ∈ N'.s4 → x ∈ N.s4 := fun x hx => hN'N.2.2.2 hx
  -- the values at the points with one slot in `M`
  have e2 : ∀ c ∈ N'.s3, ∀ p ∈ N'.s4, (c ∈ M.s3 ∨ p ∈ M.s4) → T'.τ2 c p ∈ D1.D12 :=
    fun c hc p hp h => h.elim (fun h => u2 c h p hp) (fun h => v2 c hc p h)
  have e3 : ∀ c ∈ N'.s2, ∀ p ∈ N'.s4, (c ∈ M.s2 ∨ p ∈ M.s4) → T'.τ3 c p ∈ D1.D13 :=
    fun c hc p hp h => h.elim (fun h => u3 c h p hp) (fun h => v3 c hc p h)
  have e4 : ∀ c ∈ N'.s2, ∀ p ∈ N'.s3, (c ∈ M.s2 ∨ p ∈ M.s3) → T'.τ4 c p ∈ D1.D14 :=
    fun c hc p hp h => h.elim (fun h => u4 c h p hp) (fun h => v4 c hc p h)
  have e23 : ∀ a ∈ N'.s1, ∀ b ∈ N'.s4, (a ∈ M.s1 ∨ b ∈ M.s4) → T'.σ23 a b ∈ D1.D23 :=
    fun c hc p hp h => h.elim (fun h => u23 c h p hp) (fun h => v23 c hc p h)
  have e24 : ∀ a ∈ N'.s1, ∀ b ∈ N'.s3, (a ∈ M.s1 ∨ b ∈ M.s3) → T'.σ24 a b ∈ D1.D24 :=
    fun c hc p hp h => h.elim (fun h => u24 c h p hp) (fun h => v24 c hc p h)
  have e34 : ∀ a ∈ N'.s1, ∀ b ∈ N'.s2, (a ∈ M.s1 ∨ b ∈ M.s2) → T'.σ34 a b ∈ D1.D34 :=
    fun c hc p hp h => h.elim (fun h => u34 c h p hp) (fun h => v34 c hc p h)
  -- the view from the slot 1
  obtain ⟨N21, N31, N41, D341, D241, D231, ⟨a21, a31, a41⟩, ⟨b341, b241, b231⟩,
    ⟨q21, q31, q41⟩, p341, p241, p231⟩ :=
    view hF hL4 S.h23 S.h24 S.h34 T'.σ34 T'.σ24 T'.σ23 s34 s24 s23 N'.s1
      N'.s2 M.s2 N'.s3 M.s3 N'.s4 M.s4 hMN'.2.1 hMN'.2.2.1 hMN'.2.2.2
      hN'Y.2.1 hN'Y.2.2.1 hN'Y.2.2.2 (cd4 S.Y S.X + n1)
      (Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n1) (by omega) (fun x1 hx1 => by
        obtain ⟨K2, K3, K4, c2, c3, c4, hk⟩ := slot1_pt S T T' θ hE D1 n1 hfr1 x1
        exact ⟨K2, K3, K4, c2, c3, c4, fun a ha b hb c hc hp => by
          have h := hk a ha.2 b hb.2 c hc.2 (e2 b hb.1 c hc.1 (by tauto)) (e3 a ha.1 c hc.1 (by tauto))
            (e4 a ha.1 b hb.1 (by tauto)) (z2 a ha.1) (z3 b hb.1) (z4 c hc.1)
            (hsyz x1 (j1 x1 hx1) a (j2 a ha.1) b (j3 b hb.1) c (j4 c hc.1)
              (pat2_234 (Or.imp (And.imp (i3 b) (i4 c))
                (Or.imp (And.imp (i2 a) (i4 c)) (And.imp (i2 a) (i3 b))) hp)))
          rw [z1 x1 hx1] at h
          simpa using h⟩)
  -- the view from the slot 2
  obtain ⟨N12, N32, N42, D342, D142, D132, ⟨a12, a32, a42⟩, ⟨b342, b142, b132⟩,
    ⟨q12, q32, q42⟩, p342, p142, p132⟩ :=
    view hF hL4 S.h13 S.h14 S.h34 T'.σ34.flip T'.τ4 T'.τ3 (fun x a => s34 a x) t4 t3 N'.s2
      N'.s1 M.s1 N'.s3 M.s3 N'.s4 M.s4 hMN'.1 hMN'.2.2.1 hMN'.2.2.2
      hN'Y.1 hN'Y.2.2.1 hN'Y.2.2.2 (cd4 S.Y S.X + n1)
      (Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n1) (by omega) (fun x2 hx2 => by
        obtain ⟨K1, K3, K4, c1, c3, c4, hk⟩ := slot2_pt S T T' θ hE D1 n1 hfr1 x2
        exact ⟨K1, K3, K4, c1, c3, c4, fun a ha b hb c hc hp => by
          have h := hk a ha.2 b hb.2 c hc.2 (e2 b hb.1 c hc.1 (by tauto)) (e23 a ha.1 c hc.1 (by tauto))
            (e24 a ha.1 b hb.1 (by tauto)) (z1 a ha.1) (z3 b hb.1) (z4 c hc.1)
            (hsyz a (j1 a ha.1) x2 (j2 x2 hx2) b (j3 b hb.1) c (j4 c hc.1)
              (pat2_134 (Or.imp (And.imp (i3 b) (i4 c))
                (Or.imp (And.imp (i1 a) (i4 c)) (And.imp (i1 a) (i3 b))) hp)))
          rw [z2 x2 hx2] at h
          simpa using h⟩)
  -- the view from the slot 3
  obtain ⟨N13, N23, N43, D243, D143, D123, ⟨a13, a23, a43⟩, ⟨b243, b143, b123⟩,
    ⟨q13, q23, q43⟩, p243, p143, p123⟩ :=
    view hF hL4 S.h12 S.h14 S.h24 T'.σ24.flip T'.τ4.flip T'.τ2
      (fun x a => s24 a x) (fun x b => t4 b x) t2 N'.s3
      N'.s1 M.s1 N'.s2 M.s2 N'.s4 M.s4 hMN'.1 hMN'.2.1 hMN'.2.2.2
      hN'Y.1 hN'Y.2.1 hN'Y.2.2.2 (cd4 S.Y S.X + n1)
      (Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n1) (by omega) (fun x3 hx3 => by
        obtain ⟨K1, K2, K4, c1, c2, c4, hk⟩ := slot3_pt S T T' θ hE D1 n1 hfr1 x3
        exact ⟨K1, K2, K4, c1, c2, c4, fun a ha b hb c hc hp => by
          have h := hk a ha.2 b hb.2 c hc.2 (e3 b hb.1 c hc.1 (by tauto)) (e23 a ha.1 c hc.1 (by tauto))
            (e34 a ha.1 b hb.1 (by tauto)) (z1 a ha.1) (z2 b hb.1) (z4 c hc.1)
            (hsyz a (j1 a ha.1) b (j2 b hb.1) x3 (j3 x3 hx3) c (j4 c hc.1)
              (pat2_124 (Or.imp (And.imp (i2 b) (i4 c))
                (Or.imp (And.imp (i1 a) (i4 c)) (And.imp (i1 a) (i2 b))) hp)))
          rw [z3 x3 hx3] at h
          simpa using h⟩)
  -- assembly
  have harith := r2_arith (by omega : 1 ≤ S.L) hn1 q21 q31 q41 q32 q42 q43
  set n : ℕ := n1 + ((cdim N'.s2 N21 + finrank F D341) + (cdim N'.s3 N31 + finrank F D241) +
      (cdim N'.s4 N41 + finrank F D231) + (cdim N'.s3 N32 + finrank F D142) +
      (cdim N'.s4 N42 + finrank F D132) + (cdim N'.s4 N43 + finrank F D123)) with hn
  set N'' : Box4 F X1 X2 X3 X4 := ⟨N'.s1, N21, N31 ⊓ N32, N41 ⊓ N42 ⊓ N43⟩ with hN''
  have hN''N' : N''.le N' :=
    ⟨le_rfl, a21, inf_le_left.trans a31, (inf_le_left.trans inf_le_left).trans a41⟩
  have hdim : finrank F D123 ≤ n ∧ finrank F D132 ≤ n ∧ finrank F D142 ≤ n ∧
      finrank F D231 ≤ n ∧ finrank F D241 ≤ n ∧ finrank F D341 ≤ n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨n, N'', ⟨D123, D132, D142, D231, D241, D341⟩, T', Box4.le_trans hN''N' hN'N, ?_,
    ⟨hN''N'.1.trans k1, hN''N'.2.1.trans k2, hN''N'.2.2.1.trans k3, hN''N'.2.2.2.trans k4⟩,
    ⟨b123, b132, b142, b231, b241, b341⟩, hdim, ⟨t2, t3, t4, s23, s24, s34⟩, hE, ?_, harith⟩
  · have h1 := cd4_chain (K := N) hN''N'
    have e1 : cdim N'.s1 N''.s1 = 0 := cdim_self _
    have e2 : cdim N'.s2 N''.s2 = cdim N'.s2 N21 := rfl
    have e3 : cdim N'.s3 N''.s3 ≤ _ := cdim_inf_le N'.s3 N31 N32
    have e4 : cdim N'.s4 N''.s4 ≤ _ := cdim_inf3_le N'.s4 N41 N42 N43
    have h2 : cd4 N' N'' ≤ cdim N'.s2 N21 + (cdim N'.s3 N31 + cdim N'.s3 N32) +
        (cdim N'.s4 N41 + cdim N'.s4 N42 + cdim N'.s4 N43) := by
      unfold cd4
      omega
    omega
  · exact ⟨fun c hc p hp => p123 c (a31 hc.1) p hp.2,
      fun c hc p hp => p132 c (a21 hc) p hp.1.2,
      fun c hc p hp => p142 c (a21 hc) p hp.2,
      fun a ha b hb => p231 a ha b hb.1.1,
      fun a ha b hb => p241 a ha b hb.1,
      fun a ha b hb => p341 a ha b hb⟩

/-- **Lemma R, pattern "two slots", sum form** (the analogue of `Sys.lemmaR2`): on the sub-box
`N''` of the free box `N` the element `ΦT + Φθ` of the old ideal equals `ΦT₁`, where `T₁^{ab}`
takes its values (everywhere) in a space `D^{ab} ≤ 𝒬^{ab}` of dimension `≤ n`: a sum of at most
`6n` products with one factor a fixed generator. -/
theorem lemmaR_pat2_sum (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (T : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (hT : T.In S)
    (hθ : θ.In 𝒯1 𝒯2 𝒯3 𝒯4) (N : Box4 F X1 X2 X3 X4) (hXN : S.X.le N) (hNY : N.le S.Y)
    (hsyz : S.IsSyzP N Pat2 T θ) :
    ∃ (n : ℕ) (N'' : Box4 F X1 X2 X3 X4) (D : Sp6 F X1 X2 X3 X4) (T₁ : Coef4 F X1 X2 X3 X4),
      N''.le N ∧ cd4 N N'' ≤ n ∧ D.Le S ∧ D.DimLE n ∧
      ((∀ c p, T₁.τ2 c p ∈ D.D12) ∧ (∀ c p, T₁.τ3 c p ∈ D.D13) ∧ (∀ c p, T₁.τ4 c p ∈ D.D14) ∧
        (∀ a b, T₁.σ23 a b ∈ D.D23) ∧ (∀ a b, T₁.σ24 a b ∈ D.D24) ∧
        (∀ a b, T₁.σ34 a b ∈ D.D34)) ∧
      (∀ x1 ∈ N''.s1, ∀ x2 ∈ N''.s2, ∀ x3 ∈ N''.s3, ∀ x4 ∈ N''.s4,
        (T.τ2 x3 x4 x1 x2 + T.σ34 x1 x2 x3 x4) + (T.τ3 x2 x4 x1 x3 + T.σ24 x1 x3 x2 x4) +
            (T.τ4 x2 x3 x1 x4 + T.σ23 x1 x4 x2 x3) +
            (θ.θ1 x1 x2 x3 x4 + θ.θ2 x2 x1 x3 x4 + θ.θ3 x3 x1 x2 x4 + θ.θ4 x4 x1 x2 x3) =
          (T₁.τ2 x3 x4 x1 x2 + T₁.σ34 x1 x2 x3 x4) + (T₁.τ3 x2 x4 x1 x3 + T₁.σ24 x1 x3 x2 x4) +
            (T₁.τ4 x2 x3 x1 x4 + T₁.σ23 x1 x4 x2 x3)) ∧
      S.L * n ≤ 7130043161695288268 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) := by
  obtain ⟨n, N'', D, T', hN, hcd, ⟨k1, k2, k3, k4⟩, hD, hfr, hT', hE,
    ⟨o2, o3, o4, o23, o24, o34⟩, hn⟩ :=
    lemmaR_pat2 hF S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 T θ hT hθ N hXN hNY hsyz
  obtain ⟨π1, m1, f1⟩ := exists_proj N''.s1
  obtain ⟨π2, m2, f2⟩ := exists_proj N''.s2
  obtain ⟨π3, m3, f3⟩ := exists_proj N''.s3
  obtain ⟨π4, m4, f4⟩ := exists_proj N''.s4
  refine ⟨n, N'', D, ⟨T'.τ2.compl₁₂ π3 π4, T'.τ3.compl₁₂ π2 π4, T'.τ4.compl₁₂ π2 π3,
    T'.σ23.compl₁₂ π1 π4, T'.σ24.compl₁₂ π1 π3, T'.σ34.compl₁₂ π1 π2⟩, hN, hcd, hD, hfr,
    ⟨fun c p => o2 _ (m3 c) _ (m4 p), fun c p => o3 _ (m2 c) _ (m4 p),
      fun c p => o4 _ (m2 c) _ (m3 p), fun a b => o23 _ (m1 a) _ (m4 b),
      fun a b => o24 _ (m1 a) _ (m3 b), fun a b => o34 _ (m1 a) _ (m2 b)⟩,
    fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_, hn⟩
  obtain ⟨e2, e3, e4⟩ := hE x1 x2 x3 x4
  have t1 : θ.θ1 x1 x2 x3 x4 = 0 := by rw [LinearMap.mem_ker.1 (k1 h1)]; rfl
  have t2 : θ.θ2 x2 x1 x3 x4 = 0 := by rw [LinearMap.mem_ker.1 (k2 h2)]; rfl
  have t3 : θ.θ3 x3 x1 x2 x4 = 0 := by rw [LinearMap.mem_ker.1 (k3 h3)]; rfl
  have t4 : θ.θ4 x4 x1 x2 x3 = 0 := by rw [LinearMap.mem_ker.1 (k4 h4)]; rfl
  simp only [LinearMap.compl₁₂_apply, f1 x1 h1, f2 x2 h2, f3 x3 h3, f4 x4 h4]
  linear_combination t1 + t2 + t3 + t4 - e2 - e3 - e4

end Main

end RestrictedKAP.PIT.Thm14
