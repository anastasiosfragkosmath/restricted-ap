module

public import RestrictedAPInverse.Extension.Prelim

/-!
# [MultilinearExtensions] Corollary `layerPath` and the one-sided regularity lemma

`nonzeroConnIntro` is [LukaRank] `nonzeroConn` with the constants of [MultilinearExtensions] L223:
`p^{-4(k+1)(r+1)} ≤ 2^{-2k} p^{-(k+1)(3r+2)}`.

`layerPath` ([MultilinearExtensions] L231-L243): a path of single-coordinate moves in `{ρ ≠ 0, γ = 0}`, with `ρ` constant
along it, ending at a diagonal rescaling of `y`. The proof rescales the coordinate changed at each step, so that `ρ` stays
constant (`μ` below), and then removes repeated points.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- A form on `I` is homogeneous in every coordinate: scaling the coordinates by `λ` multiplies it by `∏_{i ∈ I} λ_i`. -/
lemma isFormOn_map_scale {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (lam : ι → ZMod p)
    (x : ∀ i, G i) : f (fun i => lam i • x i) = (∏ i ∈ I, lam i) * f x := by
  classical
  have key : ∀ T : Finset ι, T ⊆ I →
      f (fun i => if i ∈ T then lam i • x i else x i) = (∏ i ∈ T, lam i) * f x := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert j T hj ih =>
      intro hT
      have hjI : j ∈ I := hT (Finset.mem_insert_self _ _)
      have hTI : T ⊆ I := fun a ha => hT (Finset.mem_insert_of_mem ha)
      have e : (fun i => if i ∈ insert j T then lam i • x i else x i) =
          Function.update (fun i => if i ∈ T then lam i • x i else x i) j (lam j • x j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij, hij]
      have e2 : (fun i => if i ∈ T then lam i • x i else x i) =
          Function.update (fun i => if i ∈ T then lam i • x i else x i) j (x j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [Function.update_of_ne hij]
      rw [e, hf.map_update_smul hjI _ (lam j) (x j), ← e2, ih hTI, Finset.prod_insert hj]
      ring
  rw [← key I subset_rfl]
  exact hf.1 _ _ fun i hi => by simp [hi]

/-- The step sequence underlying a `NearIn` path, with a named direction for each step. -/
lemma nearIn_exists_seq [Nonempty ι] {S : Set (∀ i, G i)} :
    ∀ {n : ℕ} {x y : ∀ i, G i}, NearIn S n x y →
      ∃ (q : ℕ → ∀ i, G i) (d : ℕ → ι), q 0 = x ∧ q n = y ∧ (∀ t ≤ n, q t ∈ S) ∧
        ∀ t < n, ∀ j, j ≠ d t → q (t + 1) j = q t j
  | 0, x, y, h => by
    obtain ⟨hxy, hx⟩ := h
    exact ⟨fun _ => x, fun _ => Classical.arbitrary ι, rfl, hxy, fun t ht => by
      obtain rfl : t = 0 := Nat.le_zero.1 ht
      exact hx, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | n + 1, x, y, h => by
    obtain ⟨z, hz, hzS, hyS, hcs⟩ := h
    obtain ⟨q, d, hq0, hqn, hqS, hqd⟩ := nearIn_exists_seq hz
    have hi : ∃ i, ∀ j, j ≠ i → y j = q n j := by
      rcases hcs with h | ⟨i, hi⟩
      · exact ⟨Classical.arbitrary ι, fun j _ => by rw [hqn, h]⟩
      · exact ⟨i, fun j hj => by rw [hqn]; exact (hi j hj).symm⟩
    obtain ⟨i0, hi0⟩ := hi
    refine ⟨fun t => if t ≤ n then q t else y, fun t => if t < n then d t else i0, by simpa using hq0, by simp,
      fun t ht => ?_, fun t ht j hj => ?_⟩
    · by_cases htn : t ≤ n
      · simpa [htn] using hqS t htn
      · simpa [htn] using hyS
    · by_cases htn : t < n
      · have h1 : t + 1 ≤ n := htn
        simp only [h1, htn.le, ite_true]
        exact hqd t htn j (by simpa [htn] using hj)
      · have htn' : t = n := by omega
        subst htn'
        simp only [le_refl, ite_true, lt_irrefl, ite_false, Nat.not_succ_le_self]
        simp only [lt_irrefl, ite_false] at hj
        exact hi0 j hj

/-- Removing repeated points: a path whose consecutive points agree outside one coordinate is replaced by a (not longer)
path whose consecutive points differ in exactly that coordinate, through a subset of the same points. -/
lemma exists_strict_seq [Nonempty ι] :
    ∀ (s : ℕ) (q : ℕ → ∀ i, G i) (d : ℕ → ι), (∀ t < s, ∀ j, j ≠ d t → q (t + 1) j = q t j) →
      ∃ (s' : ℕ) (q' : ℕ → ∀ i, G i) (d' : ℕ → ι), s' ≤ s ∧ q' 0 = q 0 ∧ q' s' = q s ∧
        (∀ t < s', (∀ j, j ≠ d' t → q' (t + 1) j = q' t j) ∧ q' (t + 1) (d' t) ≠ q' t (d' t)) ∧
        ∀ t ≤ s', ∃ u ≤ s, q' t = q u
  | 0, q, d, _ => ⟨0, q, d, le_rfl, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero _),
      fun t ht => ⟨t, ht, rfl⟩⟩
  | s + 1, q, d, h => by
    obtain ⟨s', q', d', hs', h0, hend, hstep, hmem⟩ :=
      exists_strict_seq s q d (fun t ht => h t (Nat.lt_succ_of_lt ht))
    by_cases heq : q (s + 1) = q s
    · refine ⟨s', q', d', hs'.trans (Nat.le_succ _), h0, hend.trans heq.symm, hstep, fun t ht => ?_⟩
      obtain ⟨u, hu, hqu⟩ := hmem t ht
      exact ⟨u, hu.trans (Nat.le_succ _), hqu⟩
    · have hne : q (s + 1) (d s) ≠ q s (d s) := by
        intro hc
        apply heq
        funext j
        by_cases hj : j = d s
        · subst hj; exact hc
        · exact h s (Nat.lt_succ_self s) j hj
      refine ⟨s' + 1, fun t => if t ≤ s' then q' t else q (s + 1), fun t => if t < s' then d' t else d s,
        by omega, by simpa using h0, by simp, fun t ht => ?_, fun t ht => ?_⟩
      · by_cases hts : t < s'
        · have h1 : t + 1 ≤ s' := hts
          simp only [h1, hts.le, hts, ↓reduceIte]
          rw [if_pos hts]
          exact hstep t hts
        · have htt : t = s' := by omega
          subst htt
          simp only [le_refl, lt_irrefl, Nat.not_succ_le_self, hend, ↓reduceIte]
          rw [if_neg (lt_irrefl _)]
          exact ⟨fun j hj => h s (Nat.lt_succ_self s) j hj, hne⟩
      · by_cases hts : t ≤ s'
        · simp only [hts, ite_true]
          obtain ⟨u, hu, hqu⟩ := hmem t hts
          exact ⟨u, hu.trans (Nat.le_succ _), hqu⟩
        · simp only [hts, ite_false]
          exact ⟨s + 1, le_rfl, rfl⟩

/-- **`MLExt.nonzeroConnIntro`** ([MultilinearExtensions] Proposition `nonzeroConnIntro`,
`arXiv:1906.04807v1/main.tex` L223-L228), `F = F_p`, `k = |ι|`: let
`ρ` and `γ_i` (`i ∈ [r]`) be multilinear forms on `G_{[k]}` and `G_{I_i}`, `ℐ = {i : I_i = [k]}`. If
`𝔼 ep(ρ - ∑_{i ∈ ℐ} λ_i γ_i) ≤ p^{-4(k+1)(r+1)}` for all `λ`, then `{x : ρ x ≠ 0, γ_i x = 0 ∀ i}` is connected of
diameter at most `(2k+1)(2^k-1)` (any two of its points are joined by at most that many single-coordinate moves inside
the set; `IsConnDiamLE`). It follows from `LukaRank.nonzeroConnIntro`, whose constant `2^{-2k} p^{-(k+1)(3r+2)}` is
at least `p^{-4(k+1)(r+1)}`. -/
theorem nonzeroConnIntro (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ) {r : ℕ} (I : Fin r → Finset ι)
    (γ : Fin r → (∀ i, G i) → ZMod p) (hγ : ∀ i, IsFormOn p (I i) (γ i))
    (hbias : ∀ lam : Fin r → ZMod p,
      (bias p (fun x => ρ x - ∑ i ∈ Finset.univ.filter (fun i => I i = Finset.univ), lam i * γ i x)).re ≤
        ((p : ℝ) ^ (4 * (Fintype.card ι + 1) * (r + 1)))⁻¹) :
    IsConnDiamLE {x : ∀ i, G i | (∀ i, γ i x = 0) ∧ ρ x ≠ 0}
      ((2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1)) := by
  refine Rank.nonzeroConnIntro ρ hρ I γ hγ fun lam => (hbias lam).trans ?_
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set k := Fintype.card ι
  rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
  have h1 : (2 : ℝ) ^ (2 * k) ≤ (p : ℝ) ^ (2 * k) := pow_le_pow_left₀ (by norm_num) hp _
  have h2 : (2 * k : ℕ) ≤ (k + 1) * (r + 2) := by nlinarith
  calc (2 : ℝ) ^ (2 * k) * (p : ℝ) ^ ((k + 1) * (3 * r + 2))
      ≤ (p : ℝ) ^ (2 * k) * (p : ℝ) ^ ((k + 1) * (3 * r + 2)) := by gcongr
    _ = (p : ℝ) ^ (2 * k + (k + 1) * (3 * r + 2)) := by rw [pow_add]
    _ ≤ (p : ℝ) ^ (4 * (k + 1) * (r + 1)) := by
        refine pow_le_pow_right₀ (by linarith) ?_
        nlinarith

/-- **`MLExt.layerPath`** ([MultilinearExtensions] Corollary `layerPath`, `arXiv:1906.04807v1/main.tex` L231-L243), `F = F_p`,
`k = |ι| ≥ 1`: with `ρ`, `γ_i` as in `nonzeroConnIntro` (same bias hypothesis), let `x, y` with `ρ x ≠ 0 ≠ ρ y` and
`γ_i x = γ_i y = 0` for all `i`. Then there are points `q^0, …, q^s` (`q : ℕ → G_{[k]}`, values beyond `s` are
irrelevant) and nonzero scalars `λ_i` such that consecutive points differ in exactly one coordinate (`d t` names it),
`q^0 = x`, `q^s = (λ_1 y_1, …, λ_k y_k)`, `s ≤ (2k+1)(2^k-1)`, `ρ` is constant along the path and `γ_j(q^t) = 0`. -/
theorem layerPath [Nonempty ι] (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ) {r : ℕ}
    (I : Fin r → Finset ι) (γ : Fin r → (∀ i, G i) → ZMod p) (hγ : ∀ i, IsFormOn p (I i) (γ i))
    (hbias : ∀ lam : Fin r → ZMod p,
      (bias p (fun x => ρ x - ∑ i ∈ Finset.univ.filter (fun i => I i = Finset.univ), lam i * γ i x)).re ≤
        ((p : ℝ) ^ (4 * (Fintype.card ι + 1) * (r + 1)))⁻¹)
    (x y : ∀ i, G i) (hx : ρ x ≠ 0) (hy : ρ y ≠ 0) (hγx : ∀ i, γ i x = 0) (hγy : ∀ i, γ i y = 0) :
    ∃ (s : ℕ) (q : ℕ → ∀ i, G i) (d : ℕ → ι) (lam : ι → ZMod p),
      s ≤ (2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1) ∧ q 0 = x ∧ (∀ i, lam i ≠ 0) ∧
        q s = (fun i => lam i • y i) ∧
        (∀ t < s, (∀ j, j ≠ d t → q (t + 1) j = q t j) ∧ q (t + 1) (d t) ≠ q t (d t)) ∧
        (∀ t ≤ s, ρ (q t) = ρ x) ∧ ∀ t ≤ s, ∀ j, γ j (q t) = 0 := by
  set D := (2 * Fintype.card ι + 1) * (2 ^ Fintype.card ι - 1) with hD
  have hconn := nonzeroConnIntro ρ hρ I γ hγ hbias x ⟨hγx, hx⟩ y ⟨hγy, hy⟩
  obtain ⟨q, d, hq0, hqD, hqS, hqd⟩ := nearIn_exists_seq hconn
  -- cumulative rescalings, keeping `ρ` constant
  obtain ⟨μ, hμ0, hμs⟩ : ∃ μ : ℕ → ι → ZMod p, μ 0 = (fun _ => 1) ∧ ∀ t, μ (t + 1) =
      Function.update (μ t) (d t) (μ t (d t) * (ρ (q t) / ρ (q (t + 1)))) :=
    ⟨fun n => Nat.rec (fun _ => 1) (fun t m => Function.update m (d t) (m (d t) * (ρ (q t) / ρ (q (t + 1))))) n,
      rfl, fun _ => rfl⟩
  have hρq : ∀ t ≤ D, ρ (q t) ≠ 0 := fun t ht => (hqS t ht).2
  have hμne : ∀ t ≤ D, ∀ i, μ t i ≠ 0 := by
    intro t
    induction t with
    | zero => intro _ i; simp [hμ0]
    | succ t ih =>
      intro ht i
      rw [hμs t]
      by_cases hi : i = d t
      · subst hi
        rw [Function.update_self]
        exact mul_ne_zero (ih (Nat.le_of_succ_le ht) _) (div_ne_zero (hρq t (Nat.le_of_succ_le ht)) (hρq _ ht))
      · rw [Function.update_of_ne hi]
        exact ih (Nat.le_of_succ_le ht) i
  have hprod : ∀ t, t + 1 ≤ D → ∏ i, μ (t + 1) i = (∏ i, μ t i) * (ρ (q t) / ρ (q (t + 1))) := by
    intro t ht
    rw [hμs t, Finset.prod_update_of_mem (Finset.mem_univ _),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ (d t)) (μ t)]
    ring
  let pt : ℕ → ∀ i, G i := fun t i => μ t i • q t i
  have hρp : ∀ t ≤ D, ρ (pt t) = ρ x := by
    intro t
    induction t with
    | zero => intro _; simp [pt, hμ0, hq0]
    | succ t ih =>
      intro ht
      have h1 := isFormOn_map_scale hρ (μ (t + 1)) (q (t + 1))
      have h2 := isFormOn_map_scale hρ (μ t) (q t)
      show ρ (fun i => μ (t + 1) i • q (t + 1) i) = _
      rw [h1, ← ih (Nat.le_of_succ_le ht)]
      show _ = ρ (fun i => μ t i • q t i)
      rw [h2, hprod t ht]
      have := hρq (t + 1) ht
      field_simp
  have hγp : ∀ t ≤ D, ∀ j, γ j (pt t) = 0 := by
    intro t ht j
    rw [show pt t = fun i => μ t i • q t i from rfl, isFormOn_map_scale (hγ j), (hqS t ht).1 j, mul_zero]
  have hadj : ∀ t < D, ∀ j, j ≠ d t → pt (t + 1) j = pt t j := by
    intro t ht j hj
    show μ (t + 1) j • q (t + 1) j = μ t j • q t j
    rw [hμs t, Function.update_of_ne hj, hqd t ht j hj]
  obtain ⟨s', q', d', hs', h0, hend, hstep, hmem⟩ := exists_strict_seq D pt d hadj
  refine ⟨s', q', d', μ D, hs', ?_, hμne D le_rfl, ?_, hstep, ?_, ?_⟩
  · rw [h0]; simp [pt, hμ0, hq0]
  · rw [hend]; show (fun i => μ D i • q D i) = _; rw [hqD]
  · intro t ht
    obtain ⟨u, hu, hqu⟩ := hmem t ht
    rw [hqu]; exact hρp u hu
  · intro t ht j
    obtain ⟨u, hu, hqu⟩ := hmem t ht
    rw [hqu]; exact hγp u hu j

end RestrictedAPInverse.Extension
