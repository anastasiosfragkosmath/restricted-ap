module

public import RestrictedAPInverse.GM.Quadruples
public import RestrictedAPInverse.GM.FreBSGFinal
public import RestrictedAPInverse.Quasipoly.Basic

/-!
# [GM] §12.3: a dense set on which the frequency map is a Freiman multihomomorphism

The claim that the frequency map is a Freiman multihomomorphism on a dense set ([GM] L4255; the source only sketches it:
"applying FreBSG and Lemma `multiaffineUkPassClaim` in each direction"). The iteration over the `k - 2 = m + 1` directions and the density
bookkeeping are written out here.

* `GM.IsFreimanDir d S φ` — `φ` respects the additive quadruples of every `d`-slice of `S`; `IsFreimanMultihom` is
  the conjunction over all directions (`isFreimanMultihom_iff_forall`), and `IsFreimanDir` is monotone in `S`.
* `GM.exists_freimanDir_subset` — one direction, purely combinatorial. If `φ` respects at least `κ|G|^{m+3}` `d`-additive
  quadruples in `S`, then the slices carrying at least `(κ/2)|G|³` quadruples form a set of at least `(κ/2)|G|^m` base points;
  on each such slice a `FreBSG`-type statement gives an affine map agreeing with `φ` at `e(κ/2)|G|` points of the slice; the
  union of those agreement sets is a subset `S' ⊆ S` of density at least `(κ/2) e(κ/2)` on which `φ` is Freiman in direction
  `d`. (The map `e` is the density function of the `FreBSG`-type statement, an explicit argument.)
* `GM.step_direction` — the step for `G = 𝔽_pⁿ` and the maximising-frequency hypothesis: the quadruple count for the current
  set `S` comes from `multiaffineUkPassClaim` applied to `S` itself, so that it can be re-applied to the shrinking dense
  subsets.
* `GM.freiman_iter` — the iteration, with the quasipolynomial constants threaded through `qpLower_comp` (`GM.qp_step`).
* `GM.freiman_multihom_on_dense_set` — the claim itself.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section freiman

variable {m : ℕ} {G : Type*} [AddCommGroup G]

/-- `φ` is a Freiman homomorphism of order 2 in the single direction `d` on `S`: on every `d`-slice of `S`, `φ` respects the
additive quadruples (the direction-`d` part of `IsFreimanMultihom`). -/
def IsFreimanDir (d : Fin m) (S : Set (Fin m → G)) (φ : (Fin m → G) → G) : Prop :=
  ∀ (x : Fin m → G) (a₁ a₂ a₃ a₄ : G), a₁ + a₂ = a₃ + a₄ →
    Function.update x d a₁ ∈ S → Function.update x d a₂ ∈ S → Function.update x d a₃ ∈ S →
    Function.update x d a₄ ∈ S →
      φ (Function.update x d a₁) + φ (Function.update x d a₂) =
        φ (Function.update x d a₃) + φ (Function.update x d a₄)

/-- `IsFreimanMultihom` is `IsFreimanDir` in every direction. -/
lemma isFreimanMultihom_iff_forall (S : Set (Fin m → G)) (φ : (Fin m → G) → G) :
    IsFreimanMultihom (G := fun _ : Fin m => G) S φ ↔ ∀ d, IsFreimanDir d S φ :=
  ⟨fun h d => h d, fun h d => h d⟩

lemma IsFreimanDir.mono {d : Fin m} {S T : Set (Fin m → G)} {φ : (Fin m → G) → G} (h : IsFreimanDir d T φ)
    (hST : S ⊆ T) : IsFreimanDir d S φ :=
  fun x a₁ a₂ a₃ a₄ hq h₁ h₂ h₃ h₄ => h x a₁ a₂ a₃ a₄ hq (hST h₁) (hST h₂) (hST h₃) (hST h₄)

end freiman

section slice

variable {G : Type*} [AddCommGroup G] [Fintype G]

open Classical in
/-- The additive quadruples of `A'` respected by `ψ` (the count in `GM.freBSG`). -/
def quadSet (A' : Finset G) (ψ : G → G) : Finset (G × G × G × G) :=
  Finset.univ.filter fun q : G × G × G × G =>
    q.1 ∈ A' ∧ q.2.1 ∈ A' ∧ q.2.2.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
      ψ q.1 + ψ q.2.1 = ψ q.2.2.1 + ψ q.2.2.2

open Classical in
/-- The number of triples `(x, v, v')` of the `d`-slice at `a'` that give a respected additive quadruple
`(v, x - v, v', x - v')`. -/
def sliceCount (m : ℕ) (d : Fin (m + 1)) (S : Finset (Fin (m + 1) → G)) (φ : (Fin (m + 1) → G) → G)
    (a' : Fin m → G) : ℕ :=
  (Finset.univ.filter fun s : G × G × G =>
    Fin.insertNth d s.2.1 a' ∈ S ∧ Fin.insertNth d (s.1 - s.2.1) a' ∈ S ∧
    Fin.insertNth d s.2.2 a' ∈ S ∧ Fin.insertNth d (s.1 - s.2.2) a' ∈ S ∧
    φ (Fin.insertNth d s.2.1 a') + φ (Fin.insertNth d (s.1 - s.2.1) a') =
      φ (Fin.insertNth d s.2.2 a') + φ (Fin.insertNth d (s.1 - s.2.2) a')).card

open Classical in
/-- The `d`-slice of `S` at the base point `a'`. -/
def sliceSet (m : ℕ) (d : Fin (m + 1)) (S : Finset (Fin (m + 1) → G)) (a' : Fin m → G) : Finset G :=
  Finset.univ.filter fun v => Fin.insertNth d v a' ∈ S

open Classical in
/-- The slice count is the number of respected additive quadruples of the slice. -/
lemma sliceCount_eq (m : ℕ) (d : Fin (m + 1)) (S : Finset (Fin (m + 1) → G)) (φ : (Fin (m + 1) → G) → G)
    (a' : Fin m → G) :
    sliceCount m d S φ a' =
      (quadSet (sliceSet m d S a') (fun v => φ (Fin.insertNth d v a'))).card := by
  unfold sliceCount quadSet sliceSet
  refine Finset.card_nbij' (fun s => (s.2.1, s.1 - s.2.1, s.2.2, s.1 - s.2.2))
    (fun q => (q.1 + q.2.1, q.1, q.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, v, v'⟩ hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    refine ⟨h1, h2, h3, h4, by abel, h5⟩
  · rintro ⟨x1, x2, x3, x4⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    have e2 : x1 + x2 - x1 = x2 := by abel
    have e4 : x1 + x2 - x3 = x4 := by rw [h5]; abel
    rw [e2, e4]
    exact ⟨h1, h2, h3, h4, h6⟩
  · rintro ⟨x, v, v'⟩ hs
    simp
  · rintro ⟨x1, x2, x3, x4⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    have e2 : x1 + x2 - x1 = x2 := by abel
    have e4 : x1 + x2 - x3 = x4 := by rw [h5]; abel
    simp [e2, e4]

/-- A slice carries at most `|G|³` triples. -/
lemma sliceCount_le (m : ℕ) (d : Fin (m + 1)) (S : Finset (Fin (m + 1) → G)) (φ : (Fin (m + 1) → G) → G)
    (a' : Fin m → G) : (sliceCount m d S φ a' : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by
  classical
  unfold sliceCount
  have : (Finset.univ.filter fun s : G × G × G =>
    Fin.insertNth d s.2.1 a' ∈ S ∧ Fin.insertNth d (s.1 - s.2.1) a' ∈ S ∧
    Fin.insertNth d s.2.2 a' ∈ S ∧ Fin.insertNth d (s.1 - s.2.2) a' ∈ S ∧
    φ (Fin.insertNth d s.2.1 a') + φ (Fin.insertNth d (s.1 - s.2.1) a') =
      φ (Fin.insertNth d s.2.2 a') + φ (Fin.insertNth d (s.1 - s.2.2) a')).card ≤
      (Finset.univ : Finset (G × G × G)).card := Finset.card_filter_le _ _
  have h2 : (Finset.univ : Finset (G × G × G)).card = Fintype.card G ^ 3 := by
    simp [Finset.card_univ, Fintype.card_prod]; ring
  rw [h2] at this
  exact_mod_cast this

omit [AddCommGroup G] in
/-- Summing over `G^{m+1}` is summing over the coordinate `d` and the other coordinates. -/
lemma sum_insertNth_nat (m : ℕ) (d : Fin (m + 1)) {M : Type*} [AddCommMonoid M]
    (F : (Fin (m + 1) → G) → M) :
    ∑ a : Fin (m + 1) → G, F a = ∑ a' : Fin m → G, ∑ v : G, F (Fin.insertNth d v a') := by
  have e : (∑ q : G × (Fin m → G), F (Fin.insertNth d q.1 q.2)) = ∑ a : Fin (m + 1) → G, F a :=
    Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (m + 1) => G) d) _ _ (fun _ => rfl)
  rw [← e, Fintype.sum_prod_type_right]

open Classical in
/-- On a slice with at least `c|G|³` respected quadruples, the `FreBSG`-type hypothesis gives an affine map agreeing with `φ`
on a large part of the slice. -/
lemma slice_affine (m : ℕ) (d : Fin (m + 1)) (e : ℝ → ℝ)
    (hbsg : ∀ (A' : Finset G) (ψ : G → G) (c : ℝ), 0 < c →
      c * (Fintype.card G : ℝ) ^ 3 ≤ ((quadSet A' ψ).card : ℝ) →
      ∃ α : G → G, (∀ a b c : G, α (a + b - c) = α a + α b - α c) ∧
        e c * (Fintype.card G : ℝ) ≤ ((A'.filter fun x => α x = ψ x).card : ℝ))
    (S : Finset (Fin (m + 1) → G)) (φ : (Fin (m + 1) → G) → G) (c : ℝ) (hc : 0 < c) (a' : Fin m → G) :
    ∃ α : G → G, (∀ a b c : G, α (a + b - c) = α a + α b - α c) ∧
      (c * (Fintype.card G : ℝ) ^ 3 ≤ (sliceCount m d S φ a' : ℝ) → e c * (Fintype.card G : ℝ) ≤
        ((Finset.univ.filter fun v => Fin.insertNth d v a' ∈ S ∧ α v = φ (Fin.insertNth d v a')).card : ℝ)) := by
  by_cases h : c * (Fintype.card G : ℝ) ^ 3 ≤ (sliceCount m d S φ a' : ℝ)
  · rw [sliceCount_eq] at h
    obtain ⟨α, hα, hcard⟩ := hbsg (sliceSet m d S a')
      (fun v => φ (Fin.insertNth d v a')) c hc h
    refine ⟨α, hα, fun _ => ?_⟩
    unfold sliceSet at hcard
    rw [Finset.filter_filter] at hcard
    exact hcard
  · exact ⟨fun _ => 0, fun a b c => by simp, fun h' => absurd h' h⟩

open Classical in
/-- One direction, combinatorial part. If `φ` respects at least `κ|G|^{m+3}` `d`-additive quadruples in `S ⊆ G^{m+1}` and a
`FreBSG`-type statement with density function `e` holds in `G`, there is `S' ⊆ S` of density at least `(κ/2) e(κ/2)` on which
`φ` is a Freiman homomorphism in direction `d`. -/
theorem exists_freimanDir_subset (m : ℕ) (d : Fin (m + 1)) (e : ℝ → ℝ)
    (hbsg : ∀ (A' : Finset G) (ψ : G → G) (c : ℝ), 0 < c →
      c * (Fintype.card G : ℝ) ^ 3 ≤ ((quadSet A' ψ).card : ℝ) →
      ∃ α : G → G, (∀ a b c : G, α (a + b - c) = α a + α b - α c) ∧
        e c * (Fintype.card G : ℝ) ≤ ((A'.filter fun x => α x = ψ x).card : ℝ))
    (S : Finset (Fin (m + 1) → G)) (φ : (Fin (m + 1) → G) → G) (κ : ℝ) (hκ : 0 < κ)
    (he : 0 ≤ e (κ / 2))
    (hQ : κ * (Fintype.card G : ℝ) ^ (m + 3) ≤ (respectedQuads d S φ).card) :
    ∃ S' : Finset (Fin (m + 1) → G), S' ⊆ S ∧ IsFreimanDir d (S' : Set (Fin (m + 1) → G)) φ ∧
      κ / 2 * e (κ / 2) * (Fintype.card G : ℝ) ^ (m + 1) ≤ S'.card := by
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set c := κ / 2 with hc
  have hcpos : 0 < c := by positivity
  have hsumN : ((respectedQuads d S φ).card : ℝ) = ∑ a' : Fin m → G, (sliceCount m d S φ a' : ℝ) := by
    have : (respectedQuads d S φ).card = ∑ a' : Fin m → G, sliceCount m d S φ a' := by
      rw [card_respectedQuads, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      unfold sliceCount
      rw [Finset.card_filter]
    rw [this]; push_cast; rfl
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (Fin m → G),
      B = Finset.univ.filter fun a' => c * N ^ 3 ≤ (sliceCount m d S φ a' : ℝ) := ⟨_, rfl⟩
  have hmemB : ∀ a', a' ∈ B ↔ c * N ^ 3 ≤ (sliceCount m d S φ a' : ℝ) := by
    intro a'; rw [hBdef]; simp
  have hBcard : c * N ^ m ≤ B.card := by
    have h1 : ∑ a' ∈ B, (sliceCount m d S φ a' : ℝ) ≤ B.card * N ^ 3 := by
      calc _ ≤ ∑ _a' ∈ B, N ^ 3 := Finset.sum_le_sum fun a' _ => sliceCount_le m d S φ a'
        _ = _ := by simp
    have h2 : ∑ a' ∈ Finset.univ.filter (fun a' => ¬ c * N ^ 3 ≤ (sliceCount m d S φ a' : ℝ)),
        (sliceCount m d S φ a' : ℝ) ≤ N ^ m * (c * N ^ 3) := by
      calc _ ≤ ∑ _a' ∈ Finset.univ.filter (fun a' => ¬ c * N ^ 3 ≤ (sliceCount m d S φ a' : ℝ)), c * N ^ 3 :=
            Finset.sum_le_sum fun a' ha => by
              have := (Finset.mem_filter.1 ha).2
              exact (not_le.1 this).le
        _ = (Finset.univ.filter (fun a' => ¬ c * N ^ 3 ≤ (sliceCount m d S φ a' : ℝ))).card * (c * N ^ 3) := by
            simp
        _ ≤ N ^ m * (c * N ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (Finset.univ.filter (fun a' : Fin m → G => ¬ c * N ^ 3 ≤ (sliceCount m d S φ a' : ℝ))).card ≤
                Fintype.card (Fin m → G) := by
              rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
            have h3 : (Fintype.card (Fin m → G) : ℝ) = N ^ m := by simp [hN]
            calc _ ≤ ((Fintype.card (Fin m → G) : ℕ) : ℝ) := by exact_mod_cast this
              _ = _ := h3
    have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → G))
      (fun a' => c * N ^ 3 ≤ (sliceCount m d S φ a' : ℝ)) (fun a' => (sliceCount m d S φ a' : ℝ))
    rw [← hBdef] at h3
    have hQ' : κ * N ^ (m + 3) ≤ ∑ a' : Fin m → G, (sliceCount m d S φ a' : ℝ) := by
      rw [← hsumN]; exact hQ
    have hκc : κ = 2 * c := by rw [hc]; ring
    have h4 : c * N ^ (m + 3) ≤ B.card * N ^ 3 := by
      have : κ * N ^ (m + 3) ≤ B.card * N ^ 3 + N ^ m * (c * N ^ 3) := by
        calc _ ≤ _ := hQ'
          _ = _ := h3.symm
          _ ≤ _ := add_le_add h1 h2
      rw [hκc] at this
      have e1 : N ^ (m + 3) = N ^ m * N ^ 3 := pow_add _ _ _
      rw [e1] at this ⊢
      nlinarith
    have e2 : N ^ (m + 3) = N ^ m * N ^ 3 := pow_add _ _ _
    rw [e2] at h4
    have h5 : 0 < N ^ 3 := by positivity
    have h6 : (c * N ^ m) * N ^ 3 ≤ B.card * N ^ 3 := by linarith
    exact le_of_mul_le_mul_right h6 h5
  -- choose the affine maps
  have hα : ∀ a' : Fin m → G, ∃ α : G → G, (∀ a b c : G, α (a + b - c) = α a + α b - α c) ∧
      (a' ∈ B → e c * N ≤
        ((Finset.univ.filter fun v => Fin.insertNth d v a' ∈ S ∧ α v = φ (Fin.insertNth d v a')).card : ℝ)) := by
    intro a'
    obtain ⟨α, hα, hcard⟩ := slice_affine m d e hbsg S φ c hcpos a'
    exact ⟨α, hα, fun ha => hcard ((hmemB a').1 ha)⟩
  choose α hαaff hαcard using hα
  refine ⟨Finset.univ.filter fun a => a ∈ S ∧ Fin.removeNth d a ∈ B ∧
    α (Fin.removeNth d a) (a d) = φ a, ?_, ?_, ?_⟩
  · intro a ha
    exact (Finset.mem_filter.1 ha).2.1
  · intro x a₁ a₂ a₃ a₄ hq h₁ h₂ h₃ h₄
    have key : ∀ a : G, Function.update x d a ∈
        (Finset.univ.filter fun a => a ∈ S ∧ Fin.removeNth d a ∈ B ∧
          α (Fin.removeNth d a) (a d) = φ a : Finset _) →
        α (Fin.removeNth d x) a = φ (Function.update x d a) := by
      intro a h
      have := (Finset.mem_filter.1 h).2.2.2
      simpa [Fin.removeNth_update] using this
    have e1 := key a₁ h₁
    have e2 := key a₂ h₂
    have e3 := key a₃ h₃
    have e4 := key a₄ h₄
    rw [← e1, ← e2, ← e3, ← e4]
    have ea : a₁ = a₃ + a₄ - a₂ := eq_sub_of_add_eq hq
    rw [ea, hαaff]
    abel
  · set S' : Finset (Fin (m + 1) → G) := Finset.univ.filter fun a => a ∈ S ∧ Fin.removeNth d a ∈ B ∧
      α (Fin.removeNth d a) (a d) = φ a with hS'
    have hcard : S'.card = ∑ a' : Fin m → G, if a' ∈ B then
        (Finset.univ.filter fun v => Fin.insertNth d v a' ∈ S ∧ α a' v = φ (Fin.insertNth d v a')).card
        else 0 := by
      rw [hS', Finset.card_filter, sum_insertNth_nat m d]
      refine Finset.sum_congr rfl fun a' _ => ?_
      by_cases ha : a' ∈ B
      · simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same, ha, true_and, ite_true]
        rw [Finset.card_filter]
      · simp [Fin.removeNth_insertNth, ha]
    have hreal : (S'.card : ℝ) = ∑ a' : Fin m → G, if a' ∈ B then
        ((Finset.univ.filter fun v => Fin.insertNth d v a' ∈ S ∧ α a' v = φ (Fin.insertNth d v a')).card : ℝ)
        else 0 := by
      rw [hcard]; push_cast
      refine Finset.sum_congr rfl fun a' _ => ?_
      split_ifs <;> simp
    have hge : (B.card : ℝ) * (e c * N) ≤ S'.card := by
      rw [hreal, ← Finset.sum_filter]
      have : B = Finset.univ.filter fun a' => a' ∈ B := by ext; simp
      calc (B.card : ℝ) * (e c * N) = ∑ _a' ∈ B, e c * N := by simp
        _ ≤ ∑ a' ∈ Finset.univ.filter (fun a' => a' ∈ B),
            ((Finset.univ.filter fun v => Fin.insertNth d v a' ∈ S ∧ α a' v = φ (Fin.insertNth d v a')).card : ℝ) := by
            rw [← this]
            exact Finset.sum_le_sum fun a' ha => hαcard a' ha
    have hen : 0 ≤ e c * N := mul_nonneg he hNpos.le
    calc c * e c * N ^ (m + 1) = (c * N ^ m) * (e c * N) := by ring
      _ ≤ B.card * (e c * N) := mul_le_mul_of_nonneg_right hBcard hen
      _ ≤ _ := hge

end slice

section qp

/-- `qpLower m 1 c = (c / 2)^m`. -/
lemma qpLower_one_eq {c : ℝ} (hc : 0 < c) (m : ℕ) : qpLower m 1 c = (c / 2) ^ m := by
  unfold qpLower
  rw [Real.rpow_one]
  have hc2 : 0 < 2 / c := by positivity
  rw [show -((m : ℝ) * Real.log (2 / c)) = Real.log (2 / c)⁻¹ * m by rw [Real.log_inv]; ring,
    Real.exp_mul, Real.exp_log (inv_pos.2 hc2), inv_div, Real.rpow_natCast]

lemma qpLower_pow_four (C A ρ : ℝ) : qpLower C A ρ ^ 4 = qpLower (4 * C) A ρ := by
  unfold qpLower
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The quasipolynomial bookkeeping of one step of the iteration: if the current density is `qpLower C A ρ`, the next one,
`(q⁴ρ⁸/2) · qpLower C₀ A₀ (q⁴ρ⁸/2)` with `q = qpLower C A ρ`, is at least `qpLower C' A' ρ` with `A' = A₀ A` and `C'`
explicit in `C, A, C₀, A₀`. -/
lemma qp_step (C A C0 A0 : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A) (hC0 : 0 ≤ C0) (hA0 : 1 ≤ A0) :
    ∃ C' A' : ℝ, 0 ≤ C' ∧ 1 ≤ A' ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      qpLower C' A' ρ ≤ (qpLower C A ρ ^ 4 * ρ ^ 8 / 2) * qpLower C0 A0 (qpLower C A ρ ^ 4 * ρ ^ 8 / 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₂ : ℝ := 4 * C + 9 * Real.log 2 ^ (1 - A) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C₃ : ℝ := C0 * (C₂ + Real.log 2 ^ (1 - A)) ^ A0 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨C₂ * Real.log 2 ^ (A - A0 * A) + C₃, A0 * A, by positivity, by nlinarith, fun ρ hρ hρ1 => ?_⟩
  set q := qpLower C A ρ with hq
  have hqpos : 0 < q := qpLower_pos _ _ _
  have hq1 : q ≤ 1 := qpLower_le_one hC hρ hρ1
  set c' := q ^ 4 * ρ ^ 8 / 2 with hc'
  have hc'pos : 0 < c' := by positivity
  have hc'1 : c' ≤ 1 := by
    have h1 : q ^ 4 ≤ 1 := pow_le_one₀ hqpos.le hq1
    have h2 : ρ ^ 8 ≤ 1 := pow_le_one₀ hρ.le hρ1
    rw [hc']
    nlinarith [pow_pos hqpos 4, pow_pos hρ 8]
  -- (i) `c' ≥ qpLower C₂ A ρ`
  have h9 : qpLower 9 1 ρ ≤ ρ ^ 8 / 2 := by
    have := qpLower_one_eq hρ 9
    simp only [Nat.cast_ofNat] at this
    rw [this]
    have h8 : 0 ≤ ρ ^ 8 := by positivity
    have : (ρ / 2) ^ 9 = ρ ^ 8 * (ρ / 512) := by ring
    rw [this]
    nlinarith
  have h9' : qpLower (9 * Real.log 2 ^ (1 - A)) A ρ ≤ qpLower 9 1 ρ :=
    qpLower_le_of_exponent_le (by norm_num) hA hρ hρ1
  have hi : qpLower C₂ A ρ ≤ c' := by
    have e1 : qpLower C₂ A ρ = qpLower (4 * C) A ρ * qpLower (9 * Real.log 2 ^ (1 - A)) A ρ := by
      rw [qpLower_mul, hC₂]
    rw [e1, hc', ← qpLower_pow_four, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h9'.trans h9) (by positivity)
  -- (ii) composition with the `FreBSG` density
  have hiii : qpLower C₃ (A0 * A) ρ ≤ qpLower C0 A0 c' := by
    have h1 := qpLower_comp (C := C0) (A := A0) (C' := C₂) (A' := A) hC0 (by linarith) hC₂0 (by linarith) hρ hρ1
    have h2 : qpLower C0 A0 (qpLower C₂ A ρ) ≤ qpLower C0 A0 c' :=
      qpLower_mono_c hC0 (by linarith) (qpLower_pos _ _ _) hi hc'1
    exact h1.trans h2
  have hiv : qpLower (C₂ * Real.log 2 ^ (A - A0 * A)) (A0 * A) ρ ≤ qpLower C₂ A ρ :=
    qpLower_le_of_exponent_le hC₂0 (by nlinarith) hρ hρ1
  rw [← qpLower_mul]
  exact mul_le_mul (hiv.trans hi) hiii (qpLower_pos _ _ _).le hc'pos.le

end qp

section iteration

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- The `FreBSG` statement for `G = H = 𝔽_pⁿ`, in the form used by `exists_freimanDir_subset`, with density function
`qpLower C₀ A₀` (the agreement count is the one of the frozen statement, with the classical decidability instance). -/
def FreBSGAt (n : ℕ) (C0 A0 : ℝ) : Prop :=
  ∀ (A' : Finset (Fin n → ZMod p)) (ψ : (Fin n → ZMod p) → (Fin n → ZMod p)) (c : ℝ), 0 < c →
    c * (Fintype.card (Fin n → ZMod p) : ℝ) ^ 3 ≤ ((quadSet A' ψ).card : ℝ) →
    ∃ α : (Fin n → ZMod p) → (Fin n → ZMod p), (∀ a b c : (Fin n → ZMod p), α (a + b - c) = α a + α b - α c) ∧
      qpLower C0 A0 c * (Fintype.card (Fin n → ZMod p) : ℝ) ≤
        ((@Finset.filter _ (fun x => α x = ψ x) (fun _ => Classical.propDecidable _) A').card : ℝ)

open Classical in
/-- One direction: from a set `S` of density `θ` on which `|(d_a f)^(φ a)| ≥ ρ`, a subset on which `φ` is Freiman in the
direction `d`, of density at least `(θ⁴ρ⁸/2) · qpLower C₀ A₀ (θ⁴ρ⁸/2)`. The quadruple count is `multiaffineUkPassClaim`
applied to `S`. -/
theorem step_direction {C0 A0 : ℝ} (hbsg : FreBSGAt p n C0 A0) (m : ℕ) (d : Fin (m + 1))
    (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (S : Finset (Fin (m + 1) → 𝔾)) (θ ρ : ℝ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hS : θ * (Fintype.card (Fin (m + 1) → 𝔾) : ℝ) ≤ S.card) (φ : (Fin (m + 1) → 𝔾) → 𝔾)
    (hφ : ∀ a ∈ S, ρ ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (φ a)‖) :
    ∃ S' : Finset (Fin (m + 1) → 𝔾), S' ⊆ S ∧ IsFreimanDir d (S' : Set (Fin (m + 1) → 𝔾)) φ ∧
      (θ ^ 4 * ρ ^ 8 / 2) * qpLower C0 A0 (θ ^ 4 * ρ ^ 8 / 2) *
        (Fintype.card (Fin (m + 1) → 𝔾) : ℝ) ≤ S'.card := by
  have hκ : 0 < θ ^ 4 * ρ ^ 8 := by positivity
  have hQ := multiaffineUkPassClaim p m d f hf S θ ρ hθ.le hρ.le hS φ hφ
  obtain ⟨S', hS'S, hS'F, hS'c⟩ := exists_freimanDir_subset (G := Fin n → ZMod p) m d
    (fun c => qpLower C0 A0 c) hbsg S φ (θ ^ 4 * ρ ^ 8) hκ (qpLower_pos _ _ _).le hQ
  refine ⟨S', hS'S, hS'F, ?_⟩
  have e : (Fintype.card (Fin (m + 1) → 𝔾) : ℝ) = (Fintype.card 𝔾 : ℝ) ^ (m + 1) := by simp
  rw [e]
  exact hS'c

/-- The unconditional `GM.freBSG` gives `FreBSGAt` for every `n`, with common constants. -/
lemma freBSGAt_exists : ∃ C0 A0 : ℝ, 0 < C0 ∧ 1 ≤ A0 ∧ ∀ n : ℕ, FreBSGAt p n C0 A0 := by
  obtain ⟨C, A, hC, hA, h⟩ := freBSG p
  refine ⟨C, A, hC, hA, fun n A' ψ c hc hcount => ?_⟩
  obtain ⟨α, hα, hcard⟩ := h (Fin n → ZMod p) (Fin n → ZMod p) A' ψ c hc hcount
  exact ⟨α, hα, by unfold qpLower; exact hcard⟩

/-- The iteration over the directions `0, …, j - 1`: a subset of `S₀`, of quasipolynomial density in `ρ`, on which `φ` is Freiman
in each of the first `j` directions. -/
theorem freiman_iter {C0 A0 : ℝ} (hC0 : 0 ≤ C0) (hA0 : 1 ≤ A0) (hbsg : ∀ n : ℕ, FreBSGAt p n C0 A0) (m : ℕ) :
    ∀ j : ℕ, j ≤ m + 1 → ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        ∀ (S₀ : Finset (Fin (m + 1) → (Fin n → ZMod p)))
          (φ : (Fin (m + 1) → (Fin n → ZMod p)) → (Fin n → ZMod p)),
          ρ * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) ≤ S₀.card →
          (∀ a ∈ S₀, ρ ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (φ a)‖) →
          ∃ S' : Finset (Fin (m + 1) → (Fin n → ZMod p)), S' ⊆ S₀ ∧
            (∀ d : Fin (m + 1), d.val < j → IsFreimanDir d (S' : Set (Fin (m + 1) → (Fin n → ZMod p))) φ) ∧
            qpLower C A ρ * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) ≤ S'.card := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨1, 1, zero_le_one, le_rfl, fun n f hf ρ hρ hρ1 S₀ φ hS hφ =>
      ⟨S₀, subset_rfl, fun d hd => absurd hd (Nat.not_lt_zero _), ?_⟩⟩
    have h1 : qpLower 1 1 ρ ≤ ρ := by
      have := qpLower_one_eq hρ 1
      simp only [Nat.cast_one] at this
      rw [this]; linarith
    calc _ ≤ ρ * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := hS
  | succ j ih =>
    intro hj
    obtain ⟨C, A, hC, hA, h⟩ := ih (by omega)
    obtain ⟨C', A', hC', hA', hq⟩ := qp_step C A C0 A0 hC hA hC0 hA0
    refine ⟨C', A', hC', hA', fun n f hf ρ hρ hρ1 S₀ φ hS hφ => ?_⟩
    obtain ⟨S₁, hS₁, hF₁, hc₁⟩ := h n f hf ρ hρ hρ1 S₀ φ hS hφ
    obtain ⟨S₂, hS₂, hF₂, hc₂⟩ := step_direction p (hbsg n) m ⟨j, by omega⟩ f hf S₁ (qpLower C A ρ) ρ
      (qpLower_pos _ _ _) hρ hc₁ φ (fun a ha => hφ a (hS₁ ha))
    refine ⟨S₂, hS₂.trans hS₁, fun d hd => ?_, ?_⟩
    · by_cases hdj : d.val < j
      · exact (hF₁ d hdj).mono (Finset.coe_subset.2 hS₂)
      · have : d = ⟨j, by omega⟩ := Fin.ext (by show (d : ℕ) = j; omega)
        rw [this]; exact hF₂
    · calc qpLower C' A' ρ * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ)
          ≤ ((qpLower C A ρ ^ 4 * ρ ^ 8 / 2) * qpLower C0 A0 (qpLower C A ρ ^ 4 * ρ ^ 8 / 2)) *
            (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) :=
            mul_le_mul_of_nonneg_right (hq ρ hρ hρ1) (by positivity)
        _ ≤ S₂.card := hc₂

/-- **Freiman multihomomorphism on a dense set** ([GM] L4255, `arXiv:2002.11667v4/quantitative-Uk.tex`), `k = m + 3`
(so `k - 2 = m + 1` directions), `G = 𝔽_pⁿ`: there are constants `C > 0`, `A ≥ 1` (depending only on `p` and `m`) such that if
`A₀ ⊆ G^{m+1}` has density at least `δ'`, `φ : G^{m+1} → G` has `|(d_{a_1}⋯d_{a_{m+1}} f)^(φ a)| ≥ δ''` on `A₀`
(`f` 1-bounded), then `φ` is a Freiman multihomomorphism on a subset `A'' ⊆ A₀` of density at least
`exp(-C (log(2/(δ'δ'')))^A)`.

The hypotheses are the ones of the source sketch ("applying FreBSG and Lemma `multiaffineUkPassClaim` in each direction"):
the quadruple count of the previous step is re-derived for every intermediate dense subset. -/
theorem freiman_multihom_on_dense_set (m : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∀ (δ' δ'' : ℝ), 0 < δ' → 0 < δ'' →
        ∀ (A₀ : Finset (Fin (m + 1) → (Fin n → ZMod p)))
          (φ : (Fin (m + 1) → (Fin n → ZMod p)) → (Fin n → ZMod p)),
          δ' * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) ≤ A₀.card →
          (∀ a ∈ A₀, δ'' ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (φ a)‖) →
          ∃ A'' : Finset (Fin (m + 1) → (Fin n → ZMod p)), A'' ⊆ A₀ ∧
            IsFreimanMultihom (G := fun _ : Fin (m + 1) => (Fin n → ZMod p))
              (A'' : Set (Fin (m + 1) → (Fin n → ZMod p))) φ ∧
            qpLower C A (δ' * δ'') * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) ≤ A''.card := by
  obtain ⟨C0, A0, hC0, hA0, hb⟩ := freBSGAt_exists p
  obtain ⟨C, A, hC, hA, h⟩ := freiman_iter p hC0.le hA0 hb m (m + 1) le_rfl
  refine ⟨C + 1, A, by linarith, hA, fun n f hf δ' δ'' hδ' hδ'' A₀ φ hS hφ => ?_⟩
  have hN : (0 : ℝ) < (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcard : 0 < A₀.card := by
    have : (0 : ℝ) < A₀.card := lt_of_lt_of_le (mul_pos hδ' hN) hS
    exact_mod_cast this
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 hcard
  have hδ'1 : δ' ≤ 1 := by
    have h1 : (A₀.card : ℝ) ≤ Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) := by
      exact_mod_cast Finset.card_le_univ A₀
    have h2 : δ' * (Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) : ℝ) ≤
        1 * Fintype.card (Fin (m + 1) → (Fin n → ZMod p)) := by
      linarith
    exact le_of_mul_le_mul_right h2 hN
  have hδ''1 : δ'' ≤ 1 :=
    (hφ a₀ ha₀).trans (norm_fourierCoeff_le_one p _ (norm_mderIter_le (m + 1) a₀ hf) _)
  have hρ : 0 < δ' * δ'' := mul_pos hδ' hδ''
  have hρ1 : δ' * δ'' ≤ 1 := by nlinarith
  obtain ⟨S', hS', hF, hc⟩ := h n f hf (δ' * δ'') hρ hρ1 A₀ φ
    (le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hN.le) hS)
    (fun a ha => le_trans (by nlinarith) (hφ a ha))
  refine ⟨S', hS', (isFreimanMultihom_iff_forall _ _).2 fun d => hF d d.isLt, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right (qpLower_anti (by linarith) hρ hρ1) hN.le) hc

end iteration

end GM
end RestrictedAPInverse
