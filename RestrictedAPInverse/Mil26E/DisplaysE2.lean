module

public import RestrictedAPInverse.Mil26E.LinSysVanishPair

/-!
# [Mil26] §4: displays `Mil26.eq.commonextgoodpair` and `Mil26.eq.triangleQR`
Both displays occur in the proof of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1085-L1091), in the setting
of the downward induction: a linear system `α : LinSys p A G r` (`A = G_0`, `V_a = α.zeroSet a`), a coordinate set `I` and a
family `𝒬` of coordinate sets none of which contains `I` (the supports of the lower part `V^{low}_a`, the printed
`(𝒫 ∖ {I} + {0})`-supported part; the components with coordinate set `I` are split, as in `sys_split`, into the biased
`β = λ · α_I` (`lam`) and the quasirandom `ρ = μ · α_I` (`mu`), so `V_a = V^{low}_a ∩ {β_a = 0} ∩ {ρ_a = 0}`), and a variety
`W'` (a mixed-linear map, independent of `G_0`).

* `commonext_goodpair` (display `commonextgoodpair`, L1086): the consequence, for the pair `(x, y)`, of the output of
  `Mil26.simextcorsinglevar` (L1085: `θ_{x,y}` extends `φ_x` from `D ∩ {ρ_x = 0}` and `φ_y` from `D ∩ {ρ_y = 0}`, where
  `D = W' ∩ V^{low}_x ∩ {β_x = 0} ∩ V^{low}_y ∩ {β_y = 0}`): since `W' ∩ V_x ∩ V^{low}_y ∩ {β_y = 0} = D ∩ {ρ_x = 0}`, the
  displayed agreements hold. Only the inclusion `V_x ⊆ V^{low}_x ∩ {β_x = 0} ∩ {ρ_x = 0}` of the split is used.
* `triangle_qr_count`, `triangle_qr_count_eta` (display `triangleQR`, L1089-L1091; the printed text asserts the
  display with no justification, and the proof here is the Cauchy-Schwarz computation of `quasirandomrest` run on the triples of
  parameters, `tuple_cs`/`tuple_bad_count` for `J = Fin 3`, with the domination `dom_A` for the lower forms and the bias split
  for the biased part, exactly as in the pair estimate of `vclaim_step`). `TriangleQR` is the display: the tuple
  `(ρ_x, ρ_y, ρ_z)` is `q`-quasirandom with respect to the forms of the triple variety
  `W' ∩ ⋂_{a ∈ {x,y,z}} (V^{low}_a ∩ {β_a = 0})`, written (as in `pair_vanish`) as the bound on the bias of every phase with a
  nonzero `ρ`-coefficient. The count of the failing triples is `≤ p^{3t + 3|E| + s} (η/q²) |G_0|³`, which for `q = η^{1/4}`
  and `m + t = r` is `≤ p^{6r + s} η^{1/2} |G_0|³` (the printed `p^{O(r + r')} η^{Ω(1)}`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section CommonExt

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {r : ℕ} {H : Type*}

/-- **`Mil26.eq.commonextgoodpair`** (L1086), from the output of `Mil26.simextcorsinglevar` (L1085). `hx`, `hy`: `θ` agrees
with `φ_x` on `D ∩ {ρ_x = 0}` and with `φ_y` on `D ∩ {ρ_y = 0}`, `D = W' ∩ V^{low}_x ∩ {β_x = 0} ∩ V^{low}_y ∩ {β_y = 0}`
(`V^{low}_a = zeroSetQ 𝒬 a`, `{β_a = 0} = ⋂_i {combA (lam i) a = 0}`, `{ρ_a = 0} = ⋂_j {combA (mu j) a = 0}`). The
conclusion is the display: `φ_x = θ` on `W' ∩ V_x ∩ V^{low}_y ∩ {β_y = 0}` and `φ_y = θ` on `W' ∩ V_y ∩ V^{low}_x ∩ {β_x = 0}`.
`hzero` is (the forward half of) the third clause of `sys_split`: `V_a ⊆ {β_a = 0} ∩ {ρ_a = 0}` on the `I`-components. -/
theorem commonext_goodpair (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι) {m t : ℕ}
    (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p)
    (hzero : ∀ a x, (∀ l, α.alphaI I l a x = 0) →
      (∀ i, α.combA I (lam i) a x = 0) ∧ ∀ j, α.combA I (mu j) a x = 0)
    (W' : Set (∀ i, G i)) (x y : A) (φx φy θ : (∀ i, G i) → H)
    (hx : ∀ z ∈ W', z ∈ α.zeroSetQ 𝒬 x → (∀ i, α.combA I (lam i) x z = 0) → z ∈ α.zeroSetQ 𝒬 y →
      (∀ i, α.combA I (lam i) y z = 0) → (∀ j, α.combA I (mu j) x z = 0) → φx z = θ z)
    (hy : ∀ z ∈ W', z ∈ α.zeroSetQ 𝒬 x → (∀ i, α.combA I (lam i) x z = 0) → z ∈ α.zeroSetQ 𝒬 y →
      (∀ i, α.combA I (lam i) y z = 0) → (∀ j, α.combA I (mu j) y z = 0) → φy z = θ z) :
    (∀ z ∈ W', z ∈ α.zeroSet x → z ∈ α.zeroSetQ 𝒬 y → (∀ i, α.combA I (lam i) y z = 0) → φx z = θ z) ∧
    (∀ z ∈ W', z ∈ α.zeroSet y → z ∈ α.zeroSetQ 𝒬 x → (∀ i, α.combA I (lam i) x z = 0) → φy z = θ z) := by
  have hV : ∀ (a : A) (z : ∀ i, G i), z ∈ α.zeroSet a → z ∈ α.zeroSetQ 𝒬 a ∧
      (∀ i, α.combA I (lam i) a z = 0) ∧ ∀ j, α.combA I (mu j) a z = 0 := by
    intro a z hz
    refine ⟨fun j _ => hz j, hzero a z fun l => ?_⟩
    unfold LinSys.alphaI
    split_ifs
    · exact hz l
    · rfl
  refine ⟨fun z hW hzx hzy hzb => ?_, fun z hW hzy hzx hzb => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hV x z hzx
    exact hx z hW h1 h2 hzy hzb h3
  · obtain ⟨h1, h2, h3⟩ := hV y z hzy
    exact hy z hW hzx hzb h1 h2 h3

end CommonExt

section Triangle

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] [Fintype A] {ι : Type} [DecidableEq ι] [Fintype ι]
  {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

open Classical in
/-- **`Mil26.eq.triangleQR`** (L1089-L1090): the tuple `(ρ_x, ρ_y, ρ_z)` (`a = (x, y, z) : Fin 3 → A`, `ρ_a = μ · α_I`) is
`q`-quasirandom with respect to the forms of `W' ∩ ⋂_a (V^{low}_a ∩ {β_a = 0})`: every phase with a nonzero coefficient system
`ν` on the `ρ`'s has bias `< q` for all coefficients `κ` of the `β`'s, `ε` of the lower components and `δ` of the forms of `W'`
(the phase form of `IsQuasirandomMapWrt`, as in `pair_vanish`). -/
def TriangleQR (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι) {m t s : ℕ}
    (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p) (W : MixedLinearMap p G s) (q : ℝ)
    (a : Fin 3 → A) : Prop :=
  ∀ ν : Fin 3 → Fin t → ZMod p, ν ≠ 0 → ∀ (κ : Fin 3 → Fin m → ZMod p)
    (ε : Fin 3 → {j : Fin r // α.supp j ∈ 𝒬} → ZMod p) (δ : Fin s → ZMod p),
    ‖𝔼 x : ∀ i, G i, ep p (∑ j, ∑ u, ν j u * α.combA I (mu u) (a j) x +
      ∑ j, ∑ i, κ j i * α.combA I (lam i) (a j) x + ∑ j, ∑ c, ε j c * α.comp c.1 (a j) x +
      ∑ l, δ l * W.comp l x)‖ < q

open Classical in
/-- **`Mil26.eq.triangleQR`, the count of failing triples** ([Mil26] L1089-L1091; the printed text gives no justification). Hypotheses: `I ≠ ∅`, no
member of `𝒬` contains `I` (`hmax`), and the bias split (`hunb`, the last clause of `sys_split`): every combination
`∑ c_i λ_i·α_I + ∑ d_j μ_j·α_I` with `d ≠ 0` has bias `< η` (as a form of `(a, x) ∈ G_0 × G_{[k]}`). Conclusion: all but
`p^{3t + 3(m + |𝒬-components|) + s} (η/q²) |G_0|³` triples `(x, y, z) ∈ G_0³` satisfy `TriangleQR`. -/
theorem triangle_qr_count (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι) (hI : I.Nonempty)
    (hmax : ∀ J ∈ 𝒬, ¬ I ⊆ J) {m t s : ℕ} (lam : Fin m → Fin r → ZMod p) (mu : Fin t → Fin r → ZMod p)
    (η : ℝ) (hη : 0 ≤ η)
    (hunb : ∀ (c : Fin m → ZMod p) (d : Fin t → ZMod p), d ≠ 0 →
      ‖biasA (fun a x => ∑ i, c i * α.combA I (lam i) a x + ∑ j, d j * α.combA I (mu j) a x)‖ < η)
    (W : MixedLinearMap p G s) {q : ℝ} (hq0 : 0 < q) :
    ((Finset.univ.filter fun a : Fin 3 → A => ¬ TriangleQR α 𝒬 I lam mu W q a).card : ℝ) ≤
      (p : ℝ) ^ (3 * t + 3 * (m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) + s) * (η / q ^ 2) *
        (Fintype.card A : ℝ) ^ 3 := by
  classical
  let ρ : Fin t → A → (∀ i, G i) → ZMod p := fun j a x => α.combA I (mu j) a x
  let E := Fin m ⊕ {j : Fin r // α.supp j ∈ 𝒬}
  let e : E → A → (∀ i, G i) → ZMod p :=
    Sum.elim (fun i a x => α.combA I (lam i) a x) (fun j a x => α.comp j.1 a x)
  let Te : E → Finset ι := Sum.elim (fun _ => I) (fun j => α.supp j.1)
  let h : Fin s → (∀ i, G i) → ZMod p := fun l x => W.comp l x
  let Th : Fin s → Finset ι := fun l => W.supp l
  have hρ : ∀ t a, IsFormOn p I (ρ t a) := fun t a => α.combA_isFormOn I (mu t) a
  have hρa : ∀ t x (a b : A), ρ t (a + b) x = ρ t a x + ρ t b x :=
    fun t x a b => α.combA_additive I (mu t) x a b
  have he : ∀ c a, IsFormOn p (Te c) (e c a) := by
    rintro (i | j) a
    · exact α.combA_isFormOn I (lam i) a
    · exact α.isFormOn j.1 a
  have hea : ∀ c x (a b : A), e c (a + b) x = e c a x + e c b x := by
    rintro (i | j) x a b
    · exact α.combA_additive I (lam i) x a b
    · exact α.additive j.1 x a b
  have hh : ∀ f, IsFormOn p (Th f) (h f) := fun l => W.isFormOn l
  have hq : ∀ ν : Fin t → ZMod p, ν ≠ 0 → ∀ ε : E → ZMod p,
      ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (∑ t, ν t * ρ t a x + ∑ c, ε c * e c a x)‖ < η := by
    intro ν hν ε
    have hf : ∀ a, IsFormOn p I (fun x => ∑ i, ε (Sum.inl i) * α.combA I (lam i) a x +
        ∑ j, ν j * α.combA I (mu j) a x) := fun a =>
      isFormOn_add (isFormOn_sum _ _ fun i _ => isFormOn_const_mul (α.combA_isFormOn I (lam i) a) _)
        (isFormOn_sum _ _ fun j _ => isFormOn_const_mul (α.combA_isFormOn I (mu j) a) _)
    have key := dom_A hI (fun a x => ∑ i, ε (Sum.inl i) * α.combA I (lam i) a x +
        ∑ j, ν j * α.combA I (mu j) a x) hf (C := {j : Fin r // α.supp j ∈ 𝒬})
      (fun j => α.supp j.1) (fun j hj => hmax _ j.2 hj) (fun j a x => α.comp j.1 a x)
      (fun j a => α.isFormOn j.1 a) (fun j => ε (Sum.inr j))
    have e1 : ∀ a x, (∑ t, ν t * ρ t a x + ∑ c, ε c * e c a x) =
        (∑ i, ε (Sum.inl i) * α.combA I (lam i) a x + ∑ j, ν j * α.combA I (mu j) a x) +
          ∑ j : {j : Fin r // α.supp j ∈ 𝒬}, ε (Sum.inr j) * α.comp j.1 a x := by
      intro a x
      have hs := Fintype.sum_sum_type (fun c : E => ε c * e c a x)
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hs
      simp only [ρ]
      rw [hs]
      ring
    simp only [e1]
    exact lt_of_le_of_lt key (hunb (fun i => ε (Sum.inl i)) ν hν)
  have hbad := tuple_bad_count (J := Fin 3) hI ρ hρ hρa e Te he hea h Th hh η hη hq q hq0
  have hcardE : Fintype.card E = m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬} := by
    simp [E, Fintype.card_sum]
  have hexp : Fintype.card (Fin 3) * Fintype.card (Fin t) + Fintype.card (Fin 3) * Fintype.card E +
      Fintype.card (Fin s) = 3 * t + 3 * (m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) + s := by
    rw [hcardE]; simp
  have hcardA : (Fintype.card (Fin 3 → A) : ℝ) = (Fintype.card A : ℝ) ^ 3 := by simp
  rw [hexp, hcardA] at hbad
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hbad
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  unfold TriangleQR at ha
  push Not at ha
  obtain ⟨ν, hν, κ, ε, δ, hle⟩ := ha
  have hph : ∀ x : ∀ i, G i, tphase ρ e h ν (fun j => Sum.elim (κ j) (ε j)) δ a x =
      ∑ j, ∑ u, ν j u * α.combA I (mu u) (a j) x +
      ∑ j, ∑ i, κ j i * α.combA I (lam i) (a j) x + ∑ j, ∑ c, ε j c * α.comp c.1 (a j) x +
      ∑ l, δ l * W.comp l x := by
    intro x
    unfold tphase
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hE : ∀ j : Fin 3, ∑ c : E, (fun j => Sum.elim (κ j) (ε j)) j c * e c (a j) x =
        ∑ i, κ j i * α.combA I (lam i) (a j) x + ∑ c, ε j c * α.comp c.1 (a j) x := by
      intro j
      rw [Fintype.sum_sum_type]
      simp [e]
    simp only [hE, Finset.sum_add_distrib]
    ring
  refine ⟨ν, hν, fun j => Sum.elim (κ j) (ε j), δ, le_trans hle (le_of_eq ?_)⟩
  simp only [hph]

open Classical in
/-- **`Mil26.eq.triangleQR`** ([Mil26] L1089-L1091) in the printed form: with `q = η^{1/4}` (`√√η`), `0 < η`, `m + t = r`,
all but `p^{6r + s} η^{1/2} |G_0|³` triples satisfy `TriangleQR` at the level `η^{1/4}`. -/
theorem triangle_qr_count_eta (α : LinSys p A G r) (𝒬 : Finset (Finset ι)) (I : Finset ι) (hI : I.Nonempty)
    (hmax : ∀ J ∈ 𝒬, ¬ I ⊆ J) {m t s : ℕ} (hmt : m + t = r) (lam : Fin m → Fin r → ZMod p)
    (mu : Fin t → Fin r → ZMod p) {η : ℝ} (hη : 0 < η)
    (hunb : ∀ (c : Fin m → ZMod p) (d : Fin t → ZMod p), d ≠ 0 →
      ‖biasA (fun a x => ∑ i, c i * α.combA I (lam i) a x + ∑ j, d j * α.combA I (mu j) a x)‖ < η)
    (W : MixedLinearMap p G s) :
    ((Finset.univ.filter fun a : Fin 3 → A =>
        ¬ TriangleQR α 𝒬 I lam mu W (Real.sqrt (Real.sqrt η)) a).card : ℝ) ≤
      (p : ℝ) ^ (6 * r + s) * Real.sqrt η * (Fintype.card A : ℝ) ^ 3 := by
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hq0 : 0 < Real.sqrt (Real.sqrt η) := Real.sqrt_pos.2 hs
  have h := triangle_qr_count α 𝒬 I hI hmax lam mu η hη.le hunb W hq0
  have hq2 : Real.sqrt (Real.sqrt η) ^ 2 = Real.sqrt η := Real.sq_sqrt hs.le
  have hη2 : η / Real.sqrt (Real.sqrt η) ^ 2 = Real.sqrt η := by
    rw [hq2]; exact Real.div_sqrt
  rw [hη2] at h
  refine h.trans ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hQ : Fintype.card {j : Fin r // α.supp j ∈ 𝒬} ≤ r := by
    simpa using Fintype.card_subtype_le (fun j : Fin r => α.supp j ∈ 𝒬)
  have hexp : 3 * t + 3 * (m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) + s ≤ 6 * r + s := by omega
  have hpw : (p : ℝ) ^ (3 * t + 3 * (m + Fintype.card {j : Fin r // α.supp j ∈ 𝒬}) + s) ≤ (p : ℝ) ^ (6 * r + s) :=
    pow_le_pow_right₀ hp1 hexp
  have hA : 0 ≤ (Fintype.card A : ℝ) ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpw hs.le) hA

end Triangle

end RestrictedAPInverse.Mil26E
