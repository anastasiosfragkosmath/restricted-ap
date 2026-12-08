module

public import RestrictedAPInverse.GM.PassClaim
public import RestrictedAPInverse.GM.Basic
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Fourier.Basic

/-!
# [GM] Lemma `symmArgumentLemma`: the symmetry argument

The Cauchy–Schwarz chain ([GM] L4185-L4221), the general transposition
([GM] L4184, "the general case is analogous"; the source does not write it out, it is proved here) and `symmArgumentLemma` itself ([GM] L4174-L4221).

Indexing. `r = k - 1 = m + 2` is the number of variables, `G = 𝔽_pⁿ`, and the coordinates `k - 2, k - 1` of the source are
the last two coordinates `Fin.castSucc (Fin.last m)` and `Fin.last (m + 1)` (0-indexed). The multilinear form `ψ : G^r → 𝔽_p`
is a map additive in each coordinate (`hψ`); over `𝔽_p` additivity is linearity. `ψ'` is `ψ` with the coordinates `i₁, i₂`
swapped (`ψ ∘ (· ∘ swap i₁ i₂)`); the printed `ψ'` repeats an argument and the explanation "swapping coordinates `i₁` and
`i₂`" fixes the reading. `bias p α = 𝔼 e_p(α)`.

The exponent is explicit: the proof gives `c^8` (the source's `c^{O(1)}`). The conclusion is on the real part of the bias
(which is a nonnegative real, the average of `|𝔼_u χ(…)|²`), so it is insensitive to the sign convention of the correlation:
the proof only uses the swap `ψ(a', s, t) - ψ(a', t, s)`.

* `GM.core_chain` — the three Cauchy–Schwarz steps with the variable change `z = x₀ - u - v - s`, written for an abstract
  family: a finite index type `Ω` for the coordinates `a_{[k-3]}`, 1-bounded functions `F ω`, and bilinear forms
  `B ω : G →+ G →+ 𝔽_p`, with `d_t d_s F (x₀)` written out.
* `GM.cauchy_schwarz_chain` — the Cauchy–Schwarz chain: the special case `i₁ = k-2, i₂ = k-1` at a point `x₀`.
* `GM.general_transposition` — the general transposition: arbitrary distinct `i₁, i₂`, by relabelling the coordinates with a permutation `σ`
  (`d_{a_1}⋯d_{a_r} f` is invariant under permuting the `a_i`, `mderIter_comp_equiv`).
* `GM.symmArgumentLemma` — the lemma itself: the point `x₀` is chosen by averaging ([GM] `mainAssumptionForSymm`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

lemma conj_expect' {J : Type*} [Fintype J] (W : J → ℂ) : conj (𝔼 j, W j) = 𝔼 j, conj (W j) := by
  simp [Finset.expect_eq_sum_div_card, map_sum, map_div₀]

/-- `|𝔼 W|² = 𝔼_{j, j'} W j · conj (W j')`. -/
lemma expect_sq_norm {J : Type*} [Fintype J] (W : J → ℂ) :
    ((‖𝔼 j, W j‖ ^ 2 : ℝ) : ℂ) = 𝔼 j, 𝔼 j', W j * conj (W j') := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', conj_expect', Fintype.expect_mul_expect]

lemma jensen1 {I : Type*} [Fintype I] [Nonempty I] (g : I → ℂ) : ‖𝔼 i, g i‖ ^ 2 ≤ 𝔼 i, ‖g i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans
    (sq_expect_le_expect_sq _ (fun _ => norm_nonneg _))

lemma jensen2 {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (g : I → J → ℂ) :
    ‖𝔼 i, 𝔼 j, g i j‖ ^ 2 ≤ 𝔼 i, 𝔼 j, ‖g i j‖ ^ 2 :=
  (jensen1 _).trans (Finset.expect_le_expect fun i _ => jensen1 (g i))

lemma jensen3 {I J K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K] [Nonempty K]
    (g : I → J → K → ℂ) : ‖𝔼 i, 𝔼 j, 𝔼 k, g i j k‖ ^ 2 ≤ 𝔼 i, 𝔼 j, 𝔼 k, ‖g i j k‖ ^ 2 :=
  (jensen1 _).trans (Finset.expect_le_expect fun i _ => jensen2 (g i))

lemma jensen4 {I J K L : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K] [Nonempty K]
    [Fintype L] [Nonempty L]
    (g : I → J → K → L → ℂ) : ‖𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, g i j k l‖ ^ 2 ≤ 𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, ‖g i j k l‖ ^ 2 :=
  (jensen1 _).trans (Finset.expect_le_expect fun i _ => jensen3 (g i))

lemma ep_mul_conj (p : ℕ) [Fact p.Prime] (a b : ZMod p) : ep p a * conj (ep p b) = ep p (a - b) := by
  rw [conj_ep, ← ep_add, sub_eq_add_neg]

lemma expect_sub_sub {G : Type*} [AddCommGroup G] [Fintype G] (h : G → ℂ) :
    𝔼 u, 𝔼 u', h (u - u') = 𝔼 w, h w := by
  have : ∀ u : G, (𝔼 u', h (u - u')) = 𝔼 w, h w := fun u =>
    Fintype.expect_equiv (Equiv.subLeft u) (fun u' => h (u - u')) h (fun _ => rfl)
  simp only [this]
  exact Finset.expect_const Finset.univ_nonempty _

section core

variable (p : ℕ) [Fact p.Prime] {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [Fintype G]

/-- The three Cauchy–Schwarz steps of the symmetry argument ([GM] L4188-L4221), for an abstract family `F ω` (the function
`d_{a_{[k-3]}} f`) and bilinear forms `B ω` (`(s, t) ↦ ψ(a_{[k-3]}, s, t)`): if
`c ≤ |𝔼_{ω,s,t} d_t d_s F_ω(x₀) · e_p(B_ω(s, t))|` then `c⁸ ≤ Re 𝔼_{ω,w,w'} e_p(B_ω(w, w') - B_ω(w', w))`. -/
theorem core_chain (F : Ω → G → ℂ) (hF : ∀ ω y, ‖F ω y‖ ≤ 1) (B : Ω → G →+ G →+ ZMod p) (x0 : G)
    (c : ℝ) (hc0 : 0 ≤ c)
    (hc : c ≤ ‖𝔼 ω, 𝔼 s, 𝔼 t, (F ω x0 * conj (F ω (x0 - s)) * (conj (F ω (x0 - t)) * F ω (x0 - t - s))) *
      ep p (B ω s t)‖) :
    c ^ 8 ≤ (𝔼 ω, 𝔼 w, 𝔼 w', ep p (B ω w w' - B ω w' w)).re := by
  obtain ⟨U, hU⟩ : ∃ U : Ω → G → G → ℂ, ∀ ω s t,
      U ω s t = conj (F ω (x0 - t)) * F ω (x0 - t - s) * ep p (B ω s t) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Ω → G → ℂ, ∀ ω s, D ω s = F ω x0 * conj (F ω (x0 - s)) := ⟨_, fun _ _ => rfl⟩
  have hDle : ∀ ω s, ‖D ω s‖ ≤ 1 := by
    intro ω s
    rw [hD, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hF _ _) (hF _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  -- Stage A: the first Cauchy–Schwarz step (the factor `D` of modulus `≤ 1` is dropped)
  have hA : c ^ 2 ≤ 𝔼 ω, 𝔼 s, ‖𝔼 t, U ω s t‖ ^ 2 := by
    have h1 : ∀ ω s, (𝔼 t, (F ω x0 * conj (F ω (x0 - s)) * (conj (F ω (x0 - t)) * F ω (x0 - t - s))) *
        ep p (B ω s t)) = D ω s * 𝔼 t, U ω s t := by
      intro ω s
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun t _ => ?_
      rw [hD, hU]; ring
    simp only [h1] at hc
    have h2 : c ^ 2 ≤ ‖𝔼 ω, 𝔼 s, D ω s * 𝔼 t, U ω s t‖ ^ 2 := pow_le_pow_left₀ hc0 hc 2
    refine h2.trans ((jensen2 _).trans (Finset.expect_le_expect fun ω _ => Finset.expect_le_expect fun s _ => ?_))
    rw [norm_mul, mul_pow]
    have := hDle ω s
    have h3 : ‖D ω s‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) this
    nlinarith [sq_nonneg ‖𝔼 t, U ω s t‖]
  -- Stage B: expand the square and substitute `s = x₀ - u - v - z`
  obtain ⟨V, hV⟩ : ∃ V : Ω → G → G → G → ℂ, ∀ ω z u v, V ω z u v =
      F ω (z + v) * conj (F ω (x0 - u)) * conj (F ω (z + u)) * F ω (x0 - v) *
        ep p ((B ω (x0 - z) u - B ω u u) + (-(B ω (x0 - z) v) + B ω v v + (B ω u v - B ω v u))) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hsubst : ∀ (X : G → G → G → ℂ), 𝔼 s, 𝔼 u, 𝔼 v, X s u v = 𝔼 z, 𝔼 u, 𝔼 v, X (x0 - u - v - z) u v := by
    intro X
    calc 𝔼 s, 𝔼 u, 𝔼 v, X s u v = 𝔼 u, 𝔼 s, 𝔼 v, X s u v := Finset.expect_comm _ _ _
      _ = 𝔼 u, 𝔼 v, 𝔼 s, X s u v := Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _
      _ = 𝔼 u, 𝔼 v, 𝔼 z, X (x0 - u - v - z) u v := Finset.expect_congr rfl fun u _ =>
          Finset.expect_congr rfl fun v _ =>
            (Fintype.expect_equiv (Equiv.subLeft (x0 - u - v)) (fun z => X (x0 - u - v - z) u v)
              (fun s => X s u v) (fun z => rfl)).symm
      _ = 𝔼 u, 𝔼 z, 𝔼 v, X (x0 - u - v - z) u v := Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _
      _ = _ := Finset.expect_comm _ _ _
  have hpt : ∀ ω z u v, U ω (x0 - u - v - z) u * conj (U ω (x0 - u - v - z) v) = V ω z u v := by
    intro ω z u v
    have e1 : x0 - u - (x0 - u - v - z) = z + v := by abel
    have e2 : x0 - v - (x0 - u - v - z) = z + u := by abel
    rw [hU, hU, hV, e1, e2]
    have hph : ep p (B ω (x0 - u - v - z) u) * conj (ep p (B ω (x0 - u - v - z) v)) =
        ep p ((B ω (x0 - z) u - B ω u u) + (-(B ω (x0 - z) v) + B ω v v + (B ω u v - B ω v u))) := by
      rw [ep_mul_conj]
      congr 1
      simp only [map_sub, AddMonoidHom.sub_apply]
      ring
    simp only [map_mul, Complex.conj_conj]
    linear_combination (conj (F ω (x0 - u)) * F ω (z + v) * F ω (x0 - v) * conj (F ω (z + u))) * hph
  have hB : (((𝔼 ω, 𝔼 s, ‖𝔼 t, U ω s t‖ ^ 2 : ℝ)) : ℂ) = 𝔼 ω, 𝔼 z, 𝔼 u, 𝔼 v, V ω z u v := by
    simp only [Complex.ofReal_expect, expect_sq_norm]
    refine Finset.expect_congr rfl fun ω _ => ?_
    rw [hsubst (fun s u v => U ω s u * conj (U ω s v))]
    exact Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun u _ =>
      Finset.expect_congr rfl fun v _ => hpt ω z u v
  -- Stage C: the second Cauchy–Schwarz step (the `v`-independent factors of modulus `≤ 1` are dropped)
  have hC1 : c ^ 4 ≤ 𝔼 ω, 𝔼 z, 𝔼 u, ‖𝔼 v, V ω z u v‖ ^ 2 := by
    have hR : 0 ≤ 𝔼 ω, 𝔼 s, ‖𝔼 t, U ω s t‖ ^ 2 := le_trans (sq_nonneg c) hA
    have h1 : c ^ 4 ≤ (𝔼 ω, 𝔼 s, ‖𝔼 t, U ω s t‖ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg c) hA 2
      calc c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ ≤ _ := this
    have h2 : (𝔼 ω, 𝔼 s, ‖𝔼 t, U ω s t‖ ^ 2) ^ 2 =
        ‖𝔼 ω, 𝔼 z, 𝔼 u, 𝔼 v, V ω z u v‖ ^ 2 := by
      rw [← hB, Complex.norm_real, Real.norm_of_nonneg hR]
    exact (h1.trans (le_of_eq h2)).trans (jensen3 (fun ω z u => 𝔼 v, V ω z u v))
  obtain ⟨V2, hV2⟩ : ∃ V2 : Ω → G → G → G → ℂ, ∀ ω z u v, V2 ω z u v =
      F ω (z + v) * F ω (x0 - v) * ep p ((-(B ω (x0 - z) v) + B ω v v) + (B ω u v - B ω v u)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Ω → G → G → ℂ, ∀ ω z u, P ω z u =
      conj (F ω (x0 - u)) * conj (F ω (z + u)) * ep p (B ω (x0 - z) u - B ω u u) := ⟨_, fun _ _ _ => rfl⟩
  have hPle : ∀ ω z u, ‖P ω z u‖ ≤ 1 := by
    intro ω z u
    rw [hP, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_ep, mul_one]
    calc ‖F ω (x0 - u)‖ * ‖F ω (z + u)‖ ≤ 1 * 1 :=
          mul_le_mul (hF _ _) (hF _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hVP : ∀ ω z u v, V ω z u v = P ω z u * V2 ω z u v := by
    intro ω z u v
    rw [hV, hP, hV2, ep_add (p := p) (B ω (x0 - z) u - B ω u u)]
    ring
  have hC2 : c ^ 4 ≤ 𝔼 ω, 𝔼 z, 𝔼 u, ‖𝔼 v, V2 ω z u v‖ ^ 2 := by
    refine hC1.trans (Finset.expect_le_expect fun ω _ => Finset.expect_le_expect fun z _ =>
      Finset.expect_le_expect fun u _ => ?_)
    have h1 : (𝔼 v, V ω z u v) = P ω z u * 𝔼 v, V2 ω z u v := by
      rw [Finset.mul_expect]
      exact Finset.expect_congr rfl fun v _ => hVP ω z u v
    rw [h1, norm_mul, mul_pow]
    have h3 : ‖P ω z u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hPle ω z u)
    nlinarith [sq_nonneg ‖𝔼 v, V2 ω z u v‖]
  -- expansion of the squared norm in `v, v'`
  obtain ⟨W, hW⟩ : ∃ W : Ω → G → G → G → ℂ, ∀ ω z v v', W ω z v v' =
      F ω (z + v) * F ω (x0 - v) * conj (F ω (z + v')) * conj (F ω (x0 - v')) *
        ep p ((-(B ω (x0 - z) v) + B ω v v) - (-(B ω (x0 - z) v') + B ω v' v')) := ⟨_, fun _ _ _ _ => rfl⟩
  have hWle : ∀ ω z v v', ‖W ω z v v'‖ ≤ 1 := by
    intro ω z v v'
    rw [hW, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_ep, mul_one]
    have h1 := hF ω (z + v)
    have h2 := hF ω (x0 - v)
    have h3 := hF ω (z + v')
    have h4 := hF ω (x0 - v')
    have n1 := norm_nonneg (F ω (z + v))
    have n2 := norm_nonneg (F ω (x0 - v))
    have n3 := norm_nonneg (F ω (z + v'))
    have n4 := norm_nonneg (F ω (x0 - v'))
    calc ‖F ω (z + v)‖ * ‖F ω (x0 - v)‖ * ‖F ω (z + v')‖ * ‖F ω (x0 - v')‖ ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Ω → G → G → G → ZMod p, ∀ ω u v v', Γ ω u v v' =
      (B ω u v - B ω v u) - (B ω u v' - B ω v' u) := ⟨_, fun _ _ _ _ => rfl⟩
  have hpt2 : ∀ ω z u v v', V2 ω z u v * conj (V2 ω z u v') = W ω z v v' * ep p (Γ ω u v v') := by
    intro ω z u v v'
    rw [hV2, hV2, hW, hΓ]
    have hph : ep p ((-(B ω (x0 - z) v) + B ω v v) + (B ω u v - B ω v u)) *
        conj (ep p ((-(B ω (x0 - z) v') + B ω v' v') + (B ω u v' - B ω v' u))) =
        ep p ((-(B ω (x0 - z) v) + B ω v v) - (-(B ω (x0 - z) v') + B ω v' v')) *
          ep p ((B ω u v - B ω v u) - (B ω u v' - B ω v' u)) := by
      rw [ep_mul_conj, ← ep_add]
      congr 1
      ring
    simp only [map_mul]
    linear_combination (F ω (z + v) * F ω (x0 - v) * conj (F ω (z + v')) * conj (F ω (x0 - v'))) * hph
  have hC3 : (((𝔼 ω, 𝔼 z, 𝔼 u, ‖𝔼 v, V2 ω z u v‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 ω, 𝔼 z, 𝔼 v, 𝔼 v', 𝔼 u, W ω z v v' * ep p (Γ ω u v v') := by
    simp only [Complex.ofReal_expect, expect_sq_norm]
    refine Finset.expect_congr rfl fun ω _ => Finset.expect_congr rfl fun z _ => ?_
    calc 𝔼 u, 𝔼 v, 𝔼 v', V2 ω z u v * conj (V2 ω z u v')
        = 𝔼 u, 𝔼 v, 𝔼 v', W ω z v v' * ep p (Γ ω u v v') :=
          Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun v _ =>
            Finset.expect_congr rfl fun v' _ => hpt2 ω z u v v'
      _ = 𝔼 v, 𝔼 u, 𝔼 v', W ω z v v' * ep p (Γ ω u v v') := Finset.expect_comm _ _ _
      _ = 𝔼 v, 𝔼 v', 𝔼 u, W ω z v v' * ep p (Γ ω u v v') :=
          Finset.expect_congr rfl fun v _ => Finset.expect_comm _ _ _
  -- Stage D: the third Cauchy–Schwarz step (the `u`-independent factor `W` of modulus `≤ 1` is dropped)
  have hD2 : c ^ 8 ≤ 𝔼 ω : Ω, 𝔼 z : G, 𝔼 v : G, 𝔼 v' : G, ‖𝔼 u : G, ep p (Γ ω u v v')‖ ^ 2 := by
    have hR : 0 ≤ 𝔼 ω, 𝔼 z, 𝔼 u, ‖𝔼 v, V2 ω z u v‖ ^ 2 := le_trans (pow_nonneg hc0 4) hC2
    have h1 : c ^ 8 ≤ (𝔼 ω, 𝔼 z, 𝔼 u, ‖𝔼 v, V2 ω z u v‖ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (pow_nonneg hc0 4) hC2 2
      calc c ^ 8 = (c ^ 4) ^ 2 := by ring
        _ ≤ _ := this
    have h2 : (𝔼 ω, 𝔼 z, 𝔼 u, ‖𝔼 v, V2 ω z u v‖ ^ 2) ^ 2 =
        ‖𝔼 ω, 𝔼 z, 𝔼 v, 𝔼 v', 𝔼 u, W ω z v v' * ep p (Γ ω u v v')‖ ^ 2 := by
      rw [← hC3, Complex.norm_real, Real.norm_of_nonneg hR]
    refine (h1.trans (le_of_eq h2)).trans ((jensen4 (fun ω z v v' => 𝔼 u, W ω z v v' * ep p (Γ ω u v v'))).trans
      (Finset.expect_le_expect fun ω _ => Finset.expect_le_expect fun z _ =>
        Finset.expect_le_expect fun v _ => Finset.expect_le_expect fun v' _ => ?_))
    rw [← Finset.mul_expect, norm_mul, mul_pow]
    have h3 : ‖W ω z v v'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hWle ω z v v')
    nlinarith [sq_nonneg ‖𝔼 u, ep p (Γ ω u v v')‖]
  -- the final identification with the bias of `ψ - ψ'`
  have hfin : (((𝔼 ω : Ω, 𝔼 z : G, 𝔼 v : G, 𝔼 v' : G, ‖𝔼 u : G, ep p (Γ ω u v v')‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 ω, 𝔼 w, 𝔼 w', ep p (B ω w w' - B ω w' w) := by
    simp only [Complex.ofReal_expect, expect_sq_norm]
    refine Finset.expect_congr rfl fun ω _ => ?_
    have hk : ∀ v v', (𝔼 u, 𝔼 u', ep p (Γ ω u v v') * conj (ep p (Γ ω u' v v'))) =
        𝔼 w, ep p (B ω w (v - v') - B ω (v - v') w) := by
      intro v v'
      have : ∀ u u', ep p (Γ ω u v v') * conj (ep p (Γ ω u' v v')) =
          ep p (B ω (u - u') (v - v') - B ω (v - v') (u - u')) := by
        intro u u'
        rw [ep_mul_conj, hΓ, hΓ]
        congr 1
        simp only [map_sub, AddMonoidHom.sub_apply]
        ring
      simp only [this]
      exact expect_sub_sub (fun w => ep p (B ω w (v - v') - B ω (v - v') w))
    simp only [hk]
    rw [Finset.expect_const Finset.univ_nonempty]
    have := expect_sub_sub (fun w' => 𝔼 w, ep p (B ω w w' - B ω w' w))
    rw [this]
    exact Finset.expect_comm _ _ _
  have hre := congrArg Complex.re hfin
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  exact hD2

end core

section fin

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- The point of `G^{m+2}` whose last two coordinates are `s, t` and whose first `m` coordinates are `ω`. -/
def pt (m : ℕ) (ω : Fin m → 𝔾) (s t : 𝔾) : Fin (m + 2) → 𝔾 :=
  Fin.insertNth (Fin.last (m + 1)) t (Fin.insertNth (Fin.last m) s ω)

variable {p}

lemma pt_apply_last (m : ℕ) (ω : Fin m → 𝔾) (s t : 𝔾) : pt p m ω s t (Fin.last (m + 1)) = t := by
  simp [pt]

lemma pt_apply_s (m : ℕ) (ω : Fin m → 𝔾) (s t : 𝔾) : pt p m ω s t (Fin.castSucc (Fin.last m)) = s := by
  simp [pt, Fin.insertNth_last']

lemma pt_apply_cast (m : ℕ) (ω : Fin m → 𝔾) (s t : 𝔾) (j : Fin m) :
    pt p m ω s t (Fin.castSucc (Fin.castSucc j)) = ω j := by
  simp [pt, Fin.insertNth_last']

lemma pt_update_s (m : ℕ) (ω : Fin m → 𝔾) (s s' t : 𝔾) :
    pt p m ω s' t = Function.update (pt p m ω s t) (Fin.castSucc (Fin.last m)) s' := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [pt_apply_last, Function.update_of_ne (Fin.castSucc_lt_last _).ne', pt_apply_last]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [pt_apply_s, Function.update_self]
    · rw [pt_apply_cast, Function.update_of_ne, pt_apply_cast]
      exact fun h => (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)

lemma pt_update_t (m : ℕ) (ω : Fin m → 𝔾) (s t t' : 𝔾) :
    pt p m ω s t' = Function.update (pt p m ω s t) (Fin.last (m + 1)) t' := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [pt_apply_last, Function.update_self]
  · rw [Function.update_of_ne (Fin.castSucc_lt_last _).ne]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [pt_apply_s, pt_apply_s]
    · rw [pt_apply_cast, pt_apply_cast]

lemma pt_swap (m : ℕ) (ω : Fin m → 𝔾) (s t : 𝔾) :
    (fun j => pt p m ω s t (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) j)) = pt p m ω t s := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Equiv.swap_apply_right, pt_apply_s, pt_apply_last]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Equiv.swap_apply_left, pt_apply_last, pt_apply_s]
    · rw [Equiv.swap_apply_of_ne_of_ne, pt_apply_cast, pt_apply_cast]
      · exact fun h => (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)
      · exact (Fin.castSucc_lt_last _).ne

/-- `d_{a_1}⋯d_{a_{m+2}} f` at the point with last coordinates `s, t` is `d_t d_s (d_{a_{[m]}} f)`. -/
lemma mderIter_pt (m : ℕ) (ω : Fin m → 𝔾) (s t : 𝔾) (f : 𝔾 → ℂ) (x : 𝔾) :
    mderIter (m + 2) (pt p m ω s t) f x =
      mderIter m ω f x * conj (mderIter m ω f (x - s)) *
        (conj (mderIter m ω f (x - t)) * mderIter m ω f (x - t - s)) := by
  rw [pt, mderIter_insertNth (m + 1) (Fin.last (m + 1)), mderIter_insertNth m (Fin.last m)]
  simp only [mder, map_mul, Complex.conj_conj]

lemma expect_pt (m : ℕ) (Φ : (Fin (m + 2) → 𝔾) → ℂ) :
    𝔼 a : Fin (m + 2) → 𝔾, Φ a = 𝔼 ω : Fin m → 𝔾, 𝔼 s : 𝔾, 𝔼 t : 𝔾, Φ (pt p m ω s t) := by
  rw [expect_insertNth (m + 1) (Fin.last (m + 1))]
  rw [expect_insertNth m (Fin.last m) (fun b => 𝔼 t : 𝔾, Φ (Fin.insertNth (Fin.last (m + 1)) t b))]
  rfl

/-- **Cauchy–Schwarz chain** ([GM] L4185-L4221, `arXiv:2002.11667v4/quantitative-Uk.tex`), the special
case `i₁ = k-2`, `i₂ = k-1` (the last two coordinates of `G^{k-1}`, `k = m + 3`): at a point `x₀` with
`c ≤ |𝔼_{a_{[k-1]}} d_{a_1}⋯d_{a_{k-1}} f(x₀) ω^{ψ(a)}|` (`f` 1-bounded, `ψ` additive in each coordinate, `c ≥ 0`),
`c⁸ ≤ bias(ψ - ψ')` with `ψ'` the form with its last two arguments swapped (the real part of the bias; the bias is real). -/
theorem cauchy_schwarz_chain (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ψ : (Fin (m + 2) → 𝔾) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    (x0 : 𝔾) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : c ≤ ‖𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x0 * ep p (ψ a)‖) :
    c ^ 8 ≤ (bias p (G := fun _ : Fin (m + 2) => 𝔾) (fun a =>
      ψ a - ψ (fun j => a (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) j)))).re := by
  have hs : ∀ ω s s' t, ψ (pt p m ω (s + s') t) = ψ (pt p m ω s t) + ψ (pt p m ω s' t) := by
    intro ω s s' t
    rw [pt_update_s m ω 0 (s + s') t, pt_update_s m ω 0 s t, pt_update_s m ω 0 s' t, hψ]
  have ht : ∀ ω s t t', ψ (pt p m ω s (t + t')) = ψ (pt p m ω s t) + ψ (pt p m ω s t') := by
    intro ω s t t'
    rw [pt_update_t m ω s 0 (t + t'), pt_update_t m ω s 0 t, pt_update_t m ω s 0 t', hψ]
  let B : (Fin m → 𝔾) → 𝔾 →+ 𝔾 →+ ZMod p := fun ω =>
    AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun t => ψ (pt p m ω s t)) (fun t t' => ht ω s t t'))
      (fun s s' => AddMonoidHom.ext fun t => hs ω s s' t)
  have hB : ∀ ω s t, B ω s t = ψ (pt p m ω s t) := fun _ _ _ => rfl
  have hc' : c ≤ ‖𝔼 ω : Fin m → 𝔾, 𝔼 s : 𝔾, 𝔼 t : 𝔾,
      (mderIter m ω f x0 * conj (mderIter m ω f (x0 - s)) *
        (conj (mderIter m ω f (x0 - t)) * mderIter m ω f (x0 - t - s))) * ep p (B ω s t)‖ := by
    rw [expect_pt] at hc
    simpa only [mderIter_pt, hB] using hc
  have key := core_chain p (fun ω => mderIter m ω f) (fun ω y => norm_mderIter_le m ω hf y) B x0 c hc0 hc'
  have hbias : bias p (G := fun _ : Fin (m + 2) => 𝔾) (fun a =>
      ψ a - ψ (fun j => a (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) j))) =
      𝔼 ω : Fin m → 𝔾, 𝔼 w : 𝔾, 𝔼 w' : 𝔾, ep p (B ω w w' - B ω w' w) := by
    unfold bias
    rw [expect_pt]
    simp only [pt_swap, hB]
  rw [hbias]
  exact key

/-- Two distinct points can be sent to two prescribed distinct points by a permutation. -/
lemma exists_perm_two {N : ℕ} (s t i1 i2 : Fin N) (hst : s ≠ t) (h12 : i1 ≠ i2) :
    ∃ σ : Equiv.Perm (Fin N), σ s = i1 ∧ σ t = i2 := by
  have h1 : Equiv.swap s i1 s = i1 := Equiv.swap_apply_left s i1
  have hb : Equiv.swap s i1 t ≠ i1 := by
    intro h
    have h' : Equiv.swap s i1 t = Equiv.swap s i1 s := h.trans h1.symm
    exact hst ((Equiv.swap s i1).injective h').symm
  by_cases h2 : Equiv.swap s i1 t = i2
  · exact ⟨Equiv.swap s i1, h1, h2⟩
  · refine ⟨(Equiv.swap (Equiv.swap s i1 t) i2) * Equiv.swap s i1, ?_, ?_⟩
    · show Equiv.swap (Equiv.swap s i1 t) i2 (Equiv.swap s i1 s) = i1
      rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne hb.symm h12
    · show Equiv.swap (Equiv.swap s i1 t) i2 (Equiv.swap s i1 t) = i2
      exact Equiv.swap_apply_left _ _

lemma cubeProd_comp_equiv {G : Type*} [AddCommGroup G] (r : ℕ) (σ : Equiv.Perm (Fin r)) (f : G → ℂ)
    (h : Fin r → G) (x : G) : cubeProd r f (h ∘ σ) x = cubeProd r f h x := by
  unfold cubeProd
  refine Fintype.prod_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 2))) _ _ (fun ω => ?_)
  have e1 : ∑ j, ((ω (σ.symm j) : Fin 2) : ℕ) = ∑ j, (ω j : ℕ) :=
    Equiv.sum_comp σ.symm (fun j => (ω j : ℕ))
  have e2 : ∑ j, ((ω (σ.symm j) : Fin 2) : ℕ) • h j = ∑ j, (ω j : ℕ) • h (σ j) := by
    rw [← Equiv.sum_comp σ (fun j => ((ω (σ.symm j) : Fin 2) : ℕ) • h j)]
    simp
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_def, id, Function.comp_apply]
  rw [e1, e2]

/-- `d_{a_1}⋯d_{a_r} f` is invariant under permuting the `a_i`. -/
lemma mderIter_comp_equiv {G : Type*} [AddCommGroup G] (r : ℕ) (σ : Equiv.Perm (Fin r)) (a : Fin r → G)
    (f : G → ℂ) : mderIter r (a ∘ σ) f = mderIter r a f := by
  rw [mderIter_eq_cubeProd, mderIter_eq_cubeProd]
  funext x
  exact cubeProd_comp_equiv r σ f (fun i => -a i) x

/-- **General transposition** ([GM] L4184, "the general case is analogous",
`arXiv:2002.11667v4/quantitative-Uk.tex`): the conclusion of `cauchy_schwarz_chain` for arbitrary distinct coordinates `i₁ ≠ i₂`, by
relabelling the coordinates with a permutation `σ` with `σ(k-2) = i₁`, `σ(k-1) = i₂` (the derivative `d_{a_1}⋯d_{a_{k-1}} f`
is symmetric in the `a_i`). -/
theorem general_transposition (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ψ : (Fin (m + 2) → 𝔾) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    (x0 : 𝔾) (c : ℝ) (hc0 : 0 ≤ c) (i1 i2 : Fin (m + 2)) (h12 : i1 ≠ i2)
    (hc : c ≤ ‖𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x0 * ep p (ψ a)‖) :
    c ^ 8 ≤ (bias p (G := fun _ : Fin (m + 2) => 𝔾) (fun a =>
      ψ a - ψ (fun j => a (Equiv.swap i1 i2 j)))).re := by
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_two (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) i1 i2
    (Fin.castSucc_lt_last _).ne h12
  set sw := Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) with hsw
  -- the transported form
  let ψ' : (Fin (m + 2) → 𝔾) → ZMod p := fun a => ψ (fun j => a (σ.symm j))
  have hψ' : ∀ i x a b, ψ' (Function.update x i (a + b)) =
      ψ' (Function.update x i a) + ψ' (Function.update x i b) := by
    intro i x a b
    have h1 : ∀ v, ψ' (Function.update x i v) = ψ (Function.update (fun j => x (σ.symm j)) (σ i) v) := by
      intro v
      have := Function.update_comp_equiv x σ.symm i v
      simp only [Equiv.symm_symm] at this
      exact congrArg ψ this
    simp only [h1]
    exact hψ _ _ _ _
  have hc' : c ≤ ‖𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x0 * ep p (ψ' a)‖ := by
    have : (𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x0 * ep p (ψ' a)) =
        𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x0 * ep p (ψ a) := by
      refine Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl 𝔾)) _ _ (fun a => ?_)
      have e : (Equiv.arrowCongr σ (Equiv.refl 𝔾)) a = fun j => a (σ.symm j) := rfl
      rw [e]
      have : mderIter (m + 2) a f = mderIter (m + 2) (fun j => a (σ.symm j)) f := by
        rw [← mderIter_comp_equiv (m + 2) σ (fun j => a (σ.symm j)) f]
        congr 1
        funext j
        simp
      rw [← this]
    rw [this]; exact hc
  have key := cauchy_schwarz_chain m f hf ψ' hψ' x0 c hc0 hc'
  have h2 : ∀ j, sw (σ.symm j) = σ.symm (Equiv.swap i1 i2 j) := by
    intro j
    have h := congrArg (fun π : Equiv.Perm (Fin (m + 2)) => π (σ.symm j)) (Equiv.swap_apply_apply σ.symm i1 i2)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.apply_symm_apply] at h
    have e1 : σ.symm i1 = Fin.castSucc (Fin.last m) := (Equiv.symm_apply_eq σ).2 hσ1.symm
    have e2 : σ.symm i2 = Fin.last (m + 1) := (Equiv.symm_apply_eq σ).2 hσ2.symm
    rw [e1, e2] at h
    exact h
  have hbias : bias p (G := fun _ : Fin (m + 2) => 𝔾) (fun a => ψ' a - ψ' (fun j => a (sw j))) =
      bias p (G := fun _ : Fin (m + 2) => 𝔾) (fun a => ψ a - ψ (fun j => a (Equiv.swap i1 i2 j))) := by
    unfold bias
    refine Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl 𝔾)) _ _ (fun a => ?_)
    have e : (Equiv.arrowCongr σ (Equiv.refl 𝔾)) a = fun j => a (σ.symm j) := rfl
    rw [e]
    have h3 : (fun j => (fun j' => a (σ.symm j')) (Equiv.swap i1 i2 j)) = fun j => a (sw (σ.symm j)) := by
      funext j; rw [h2]
    show ep p (ψ (fun j => a (σ.symm j)) - ψ (fun j => (fun j' => a (sw j')) (σ.symm j))) =
      ep p (ψ (fun j => a (σ.symm j)) - ψ (fun j => (fun j' => a (σ.symm j')) (Equiv.swap i1 i2 j)))
    rw [h3]
  rw [hbias] at key
  exact key

/-- **`GM.symmArgumentLemma`** ([GM] L4174-L4221, `arXiv:2002.11667v4/quantitative-Uk.tex`): `f : 𝔽_pⁿ → 𝔻`, `k - 1 = m + 2`
variables, `i₁ ≠ i₂`, `ψ` a form additive (hence linear over `𝔽_p`) in each of its `k - 1` coordinates, and
`c ≤ |𝔼_{a_{[k-1]}} 𝔼_x d_{a_1}⋯d_{a_{k-1}} f(x) ω^{ψ(a_{[k-1]})}|` (`c ≥ 0`, the source's `c > 0`). Then
`c⁸ ≤ bias(ψ - ψ')`, where `ψ'(a) = ψ(a ∘ swap i₁ i₂)` swaps the coordinates `i₁, i₂` (the source's `c^{O(1)}`, with the
exponent `8` of its proof; the real part of the bias is meant, the bias being real). The point `x₀` of the proof is chosen by
averaging. -/
theorem symmArgumentLemma (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ψ : (Fin (m + 2) → 𝔾) → ZMod p)
    (hψ : ∀ i x a b, ψ (Function.update x i (a + b)) = ψ (Function.update x i a) + ψ (Function.update x i b))
    (c : ℝ) (hc0 : 0 ≤ c) (i1 i2 : Fin (m + 2)) (h12 : i1 ≠ i2)
    (hc : c ≤ ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (ψ a)‖) :
    c ^ 8 ≤ (bias p (G := fun _ : Fin (m + 2) => 𝔾) (fun a =>
      ψ a - ψ (fun j => a (Equiv.swap i1 i2 j)))).re := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ
    (fun x : 𝔾 => ‖𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x * ep p (ψ a)‖) Finset.univ_nonempty
  refine general_transposition m f hf ψ hψ x0 c hc0 i1 i2 h12 ?_
  calc c ≤ ‖𝔼 a : Fin (m + 2) → 𝔾, 𝔼 x : 𝔾, mderIter (m + 2) a f x * ep p (ψ a)‖ := hc
    _ = ‖𝔼 x : 𝔾, 𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x * ep p (ψ a)‖ := by
        rw [Finset.expect_comm]
    _ ≤ 𝔼 x : 𝔾, ‖𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x * ep p (ψ a)‖ :=
        RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 _x : 𝔾, ‖𝔼 a : Fin (m + 2) → 𝔾, mderIter (m + 2) a f x0 * ep p (ψ a)‖ :=
        Finset.expect_le_expect fun x _ => hx0 x (Finset.mem_univ x)
    _ = _ := Finset.expect_const Finset.univ_nonempty _

end fin

end GM
end RestrictedAPInverse
