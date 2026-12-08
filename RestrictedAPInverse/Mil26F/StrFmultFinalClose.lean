module

public import RestrictedAPInverse.Mil26F.ApplyPass
public import RestrictedAPInverse.Mil26E.PassStepFace
public import RestrictedAPInverse.Mil26E.PassStepCube

/-!
# [Mil26] §8: the multilinearization and the closing of the induction

Multilinearization closing step in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2028-L2030), repaired
using the face-agreement lemma `Mil26E.face_agreement` (with `s = z₀ + t`, relative form).

`multilinearize_close` takes the translate-average output as its hypotheses: a set `T ⊆ G_0 × G_{[k]}` of density `δ` of pairs
`(a, y)` with `(a₀ + a, y + t) ∈ A` and

`Ψ(a, y + b) - φ̃(y + b) = φ(a₀ + a, y + t) + ψ⁽⁰⁾(a₀ + a, y) + ∑_{I ⊊ [k]} φ⁽⁰⁾_{a₀+a}(y_I, b_{I^c})`

(`Ψ`, `ψ⁽⁰⁾` multiaffine, `φ̃` multilinear). The conclusion is Theorem 4 at `k + 1` spaces for `φ` on `A`: a global multiaffine
`Φ` agreeing with `φ` on `qpLower C e δ |G_{[0,k]}|` points of `A`, `C, e` depending only on `p, k` (through the induction
hypothesis `hIH`, Theorem 4 at the arities `1 ≤ n ≤ k`).

Proof. The Gowers-Cauchy-Schwarz count (`exists_cube_slice`, via `Mil26E.cube_count_le`) gives `z₀` and a set `R₀ ⊆ T` of density
`(δ/2)^{2^k+1}` all of whose `2^k` corners `(a, y_I, z₀_{I^c})` lie in `T`. The cube sum `∑_I (-1)^{k-|I|}` of the identity at the
corners is the printed multilinear identity: it equals `∑_I (-1)^{k-|I|} φ(a₀ + a, (y_I, z₀_{I^c}) + t)`, because the terms
`φ⁽⁰⁾_{a₀+a}(y_I, b_{I^c})` (`I ⊊ [k]`) miss a coordinate (`mixedDiff_rsum`) and the left side is multiaffine in `(a, y)`
(`finalF`, `isMultiaffine_gK`). Lemma FL for `(A, φ, s = z₀ + t)` and the set `{(a₀ + a, y + t)}` replaces the faces
`I ⊊ [k]` by multiaffine maps `Ψ_I`, and `Φ = M - ∑_{I ⊊ [k]} (-1)^{k-|I|} Ψ_I` is multiaffine.

Deviations from the printed text : the cube sum carries the signs
`(-1)^{k-|I|}`; the terms with `I = ∅` and the other proper faces are handled together by FL (so no separate use of Theorem 4
at arity 1 for `I = ∅`); the equality holds for `(a, y)` in a dense set `T` (the translate-average output) and the cube
points are found inside `T`, not for all `(a, y, z)`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

section Aux

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

lemma isMultiaffine_of_isMultilinearOn {f : (∀ i, G i) → H} (hf : IsMultilinearOn Set.univ f) :
    IsMultiaffine f := by
  intro d x a b c
  have h1 := hf d x (a + b - c) c trivial trivial trivial
  have h2 := hf d x a b trivial trivial trivial
  rw [sub_add_cancel] at h1
  rw [← h2] at h1
  rw [eq_sub_iff_add_eq]
  exact h1

lemma isMultiaffine_sub' {f g : (∀ i, G i) → H} (hf : IsMultiaffine f) (hg : IsMultiaffine g) :
    IsMultiaffine (fun z => f z - g z) := by
  intro d z a b c
  simp only [hf d z a b c, hg d z a b c]
  abel

lemma isMultiaffine_add' {f g : (∀ i, G i) → H} (hf : IsMultiaffine f) (hg : IsMultiaffine g) :
    IsMultiaffine (fun z => f z + g z) := by
  intro d z a b c
  simp only [hf d z a b c, hg d z a b c]
  abel

lemma isMultiaffine_comp_coord {F : (∀ i, G i) → H} (hF : IsMultiaffine F) (g : (∀ i, G i) → (∀ i, G i))
    (S : Set ι) (hS : ∀ d ∈ S, ∀ z x, g (Function.update z d x) = Function.update (g z) d x)
    (hS' : ∀ d, d ∉ S → ∀ z x, g (Function.update z d x) = g z) :
    IsMultiaffine (fun z => F (g z)) := by
  intro d z a b c
  by_cases hd : d ∈ S
  · simp only [hS d hd]
    exact hF d (g z) a b c
  · simp only [hS' d hd]
    abel

end Aux

section Tail

variable {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]

lemma isMultiaffine_tail {f : (∀ i : Fin k, G i.succ) → H} (hf : IsMultiaffine f) :
    IsMultiaffine (fun z : ∀ i, G i => f (Fin.tail z)) := by
  intro d z
  induction d using Fin.cases with
  | zero =>
    intro a b c
    simp only [Fin.tail_update_zero]
    abel
  | succ i =>
    intro a b c
    simp only [Fin.tail_update_succ]
    exact hf i (Fin.tail z) a b c

end Tail

section Final

variable {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]

lemma cons_congr' {x x' : G 0} {u u' : ∀ i : Fin k, G i.succ} (hx : x = x') (hu : u = u') :
    (Fin.cons x u : ∀ i, G i) = Fin.cons x' u' := by
  subst hx; subst hu; rfl

lemma cons_add_cons' (x y : G 0) (u v : ∀ i : Fin k, G i.succ) :
    (Fin.cons x u : ∀ i, G i) + Fin.cons y v = Fin.cons (x + y) (u + v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The multiaffine map of the final step: `F̃(z) = Ψ(z + (-a₀, b - t)) - φ̃(z_{[k]} + b - t) - ψ⁽⁰⁾(z + (0, -t))`; at
`(a₀ + a, y + t)` it is `Ψ(a, y + b) - φ̃(y + b) - ψ⁽⁰⁾(a₀ + a, y)` (`finalF_cons`). -/
def finalF (Ψ ψ0 : (∀ i, G i) → H) (ft : (∀ i : Fin k, G i.succ) → H) (a0 : G 0)
    (t b : ∀ i : Fin k, G i.succ) (z : ∀ i, G i) : H :=
  Ψ (z + Fin.cons (-a0) (b - t)) - ft (Fin.tail z + (b - t)) - ψ0 (z + Fin.cons 0 (-t))

lemma finalF_cons (Ψ ψ0 : (∀ i, G i) → H) (ft : (∀ i : Fin k, G i.succ) → H) (a0 a : G 0)
    (t b y : ∀ i : Fin k, G i.succ) :
    finalF Ψ ψ0 ft a0 t b (Fin.cons (a0 + a) (y + t)) =
      Ψ (Fin.cons a (y + b)) - ft (y + b) - ψ0 (Fin.cons (a0 + a) y) := by
  unfold finalF
  rw [cons_add_cons', cons_add_cons', Fin.tail_cons]
  have e1 : (Fin.cons (a0 + a + -a0) (y + t + (b - t)) : ∀ i, G i) = Fin.cons a (y + b) :=
    cons_congr' (by abel) (by abel)
  have e2 : (Fin.cons (a0 + a + 0) (y + t + -t) : ∀ i, G i) = Fin.cons (a0 + a) y :=
    cons_congr' (by abel) (by abel)
  rw [e1, e2, show y + t + (b - t) = y + b by abel]

lemma isMultiaffine_finalF {Ψ ψ0 : (∀ i, G i) → H} {ft : (∀ i : Fin k, G i.succ) → H} (hΨ : IsMultiaffine Ψ)
    (hψ0 : IsMultiaffine ψ0) (hft : IsMultiaffine ft) (a0 : G 0) (t b : ∀ i : Fin k, G i.succ) :
    IsMultiaffine (finalF Ψ ψ0 ft a0 t b) := by
  have h1 := Mil26E.isMultiaffine_shift hΨ (Fin.cons (-a0) (b - t) : ∀ i, G i)
  have h3 := Mil26E.isMultiaffine_shift hψ0 (Fin.cons 0 (-t) : ∀ i, G i)
  have h2 := isMultiaffine_tail (Mil26E.isMultiaffine_shift hft (b - t))
  exact isMultiaffine_sub' (isMultiaffine_sub' h1 h2) h3

/-- The face map `z ↦ (z_0, K.piecewise z_{[k]} s)`. -/
def gK (K : Finset (Fin k)) (s : ∀ i : Fin k, G i.succ) (z : ∀ i, G i) : ∀ i, G i :=
  Fin.cons (z 0) (K.piecewise (Fin.tail z) s)

lemma gK_cons (K : Finset (Fin k)) (s : ∀ i : Fin k, G i.succ) (x : G 0) (w : ∀ i : Fin k, G i.succ) :
    gK K s (Fin.cons x w : ∀ i, G i) = Fin.cons x (K.piecewise w s) := by
  simp [gK]

lemma isMultiaffine_gK {F : (∀ i, G i) → H} (hF : IsMultiaffine F) (K : Finset (Fin k))
    (s : ∀ i : Fin k, G i.succ) : IsMultiaffine (fun z => F (gK K s z)) := by
  refine isMultiaffine_comp_coord hF (gK K s) {d | d = 0 ∨ ∃ i ∈ K, d = i.succ} ?_ ?_
  · intro d hd z x
    rcases hd with rfl | ⟨i, hi, rfl⟩
    · simp only [gK, Fin.tail_update_zero, Function.update_self]
      rw [Fin.update_cons_zero]
    · simp only [gK, Fin.tail_update_succ]
      rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.cons_update,
        ← Finset.update_piecewise_of_mem (s := K) (hi := hi)]
  · intro d hd z x
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and] at hd
    obtain ⟨hd0, hd1⟩ := hd
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hd0
    have hi : i ∉ K := fun h => hd1 i h rfl
    simp only [gK, Fin.tail_update_succ]
    refine cons_congr' rfl ?_
    funext j
    by_cases hj : j ∈ K
    · have : j ≠ i := fun h => hi (h ▸ hj)
      simp [Finset.piecewise_eq_of_mem _ _ _ hj, Function.update_of_ne this]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hj]

lemma piecewise_add_eq (K : Finset (Fin k)) (y z t : ∀ i : Fin k, G i.succ) :
    K.piecewise (y + t) (z + t) = K.piecewise y z + t := by
  funext i
  by_cases h : i ∈ K <;> simp [Finset.piecewise, h]

lemma mixedDiff_rsum (φ0x : (∀ i : Fin k, G i.succ) → H) (b y z : ∀ i : Fin k, G i.succ) :
    Mil26E.mixedDiff (fun y' => ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
      φ0x (I.piecewise y' b)) y z = 0 := by
  rw [Mil26E.mixedDiff_sum]
  refine Finset.sum_eq_zero fun I hI => ?_
  have hI' : I ≠ Finset.univ := (Finset.mem_erase.1 hI).1
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hI' (Finset.eq_univ_iff_forall.2 hcon)
  refine Mil26E.mixedDiff_eq_zero_of_indep (j := j) (fun x x' h => ?_) y z
  congr 1
  funext i
  by_cases hi : i ∈ I
  · have : i ≠ j := fun h => hj (h ▸ hi)
    simp [Finset.piecewise_eq_of_mem _ _ _ hi, h i this]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]

end Final

section Count

variable {α : Type} [Fintype α] {ι : Type} [DecidableEq ι] [Fintype ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)]

lemma cubeCount_eq_sum (S : Finset (∀ i, X i)) :
    (Mil26E.cubeCount S : ℝ) =
      ∑ z : ∀ i, X i, ((Finset.univ.filter fun y : ∀ i, X i => ∀ I : Finset ι, I.piecewise y z ∈ S).card : ℝ) := by
  unfold Mil26E.cubeCount
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **Counting of the cube-good pairs** (the box-norm count of `cube_count_le` applied slice by slice, then one point
`z₀` by pigeonhole): a set `T ⊆ α × X` of density `δ` has `z₀` and a subset `R₀` of density `(δ/2)^{2^{|ι|}+1}` all of
whose points `(a, y)` have all `2^{|ι|}` corners `(a, y_I, z₀_{I^c})` in `T`. -/
lemma exists_cube_slice (T : Finset (α × ∀ i, X i)) (δ : ℝ) (hδ : 0 < δ)
    (hT : δ * ((Fintype.card α : ℝ) * Fintype.card (∀ i, X i)) ≤ T.card) :
    ∃ (z₀ : ∀ i, X i) (R₀ : Finset (α × ∀ i, X i)),
      (∀ q ∈ R₀, ∀ I : Finset ι, (q.1, I.piecewise q.2 z₀) ∈ T) ∧
      (δ / 2) ^ (2 ^ Fintype.card ι + 1) * ((Fintype.card α : ℝ) * Fintype.card (∀ i, X i)) ≤ R₀.card := by
  set N : ℕ := Fintype.card (∀ i, X i) with hN
  set N0 : ℕ := Fintype.card α with hN0
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hfib : ∀ v : α, (T.filter fun q => q.1 = v).card ≤ N := by
    intro v
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd (t := (Finset.univ : Finset (∀ i, X i)))
      (fun q _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_) (le_of_eq (Finset.card_univ))
    intro q hq q' hq' h
    have h1 := (Finset.mem_filter.1 hq).2
    have h2 := (Finset.mem_filter.1 hq').2
    exact Prod.ext (h1.trans h2.symm) h
  have hpop := Mil26E.popular_projection (X := α × ∀ i, X i) (P := α) Prod.fst N hNpos T hfib
    (by rw [Fintype.card_prod]) δ hδ.le (by rw [Fintype.card_prod]; push_cast; exact hT)
  set D : Finset α := Finset.univ.filter fun v => δ / 2 * N ≤ ((T.filter fun q => q.1 = v).card : ℝ) with hD
  have hDcard : δ / 2 * N0 ≤ D.card := hpop.1
  set Ta : α → Finset (∀ i, X i) := fun a => Finset.univ.filter fun y => (a, y) ∈ T with hTa
  have hTacard : ∀ a, (Ta a).card = (T.filter fun q => q.1 = a).card := by
    intro a
    symm
    refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
    · intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      simp only [hTa, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h2]
      exact h1
    · intro q hq q' hq' h
      exact Prod.ext ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm) h
    · intro y hy
      simp only [hTa, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨(a, y), Finset.mem_filter.2 ⟨hy, rfl⟩, rfl⟩
  have hcube : ∀ a ∈ D, (δ / 2) ^ 2 ^ Fintype.card ι * (N : ℝ) ^ 2 ≤ (Mil26E.cubeCount (Ta a) : ℝ) := by
    intro a ha
    have h1 : δ / 2 * N ≤ ((Ta a).card : ℝ) := by
      rw [hTacard]; exact (Finset.mem_filter.1 ha).2
    have h2 : δ / 2 ≤ ((Ta a).card : ℝ) / N := by rw [le_div_iff₀ hNr]; exact h1
    have h3 := Mil26E.cube_count_le (Ta a)
    have h4 : (δ / 2) ^ 2 ^ Fintype.card ι ≤ ((Ta a).card / (N : ℝ)) ^ 2 ^ Fintype.card ι :=
      pow_le_pow_left₀ (by positivity) h2 _
    have h5 := h4.trans h3
    rw [le_div_iff₀ (by positivity)] at h5
    exact h5
  set g : (∀ i, X i) → ℕ := fun z => ∑ a ∈ D,
    (Finset.univ.filter fun y : ∀ i, X i => ∀ I : Finset ι, I.piecewise y z ∈ Ta a).card with hg
  have hsum : ∑ z, (g z : ℝ) = ∑ a ∈ D, (Mil26E.cubeCount (Ta a) : ℝ) := by
    simp only [hg]
    push_cast
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (cubeCount_eq_sum (Ta a)).symm
  have hlow : (D.card : ℝ) * ((δ / 2) ^ 2 ^ Fintype.card ι * (N : ℝ) ^ 2) ≤ ∑ z, (g z : ℝ) := by
    rw [hsum]
    calc (D.card : ℝ) * ((δ / 2) ^ 2 ^ Fintype.card ι * (N : ℝ) ^ 2)
        = ∑ _a ∈ D, (δ / 2) ^ 2 ^ Fintype.card ι * (N : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hcube
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, (D.card : ℝ) * ((δ / 2) ^ 2 ^ Fintype.card ι * N) ≤ g z₀ := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.univ : Finset (∀ i, X i)).Nonempty := Finset.univ_nonempty
    have := Finset.sum_lt_sum_of_nonempty hne (fun z _ => hcon z)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith
  refine ⟨z₀, (D ×ˢ (Finset.univ : Finset (∀ i, X i))).filter fun q => ∀ I : Finset ι, I.piecewise q.2 z₀ ∈ Ta q.1,
    ?_, ?_⟩
  · intro q hq I
    have := (Finset.mem_filter.1 hq).2 I
    simpa [hTa] using this
  · have hc : ((D ×ˢ (Finset.univ : Finset (∀ i, X i))).filter fun q : α × ∀ i, X i =>
        ∀ I : Finset ι, I.piecewise q.2 z₀ ∈ Ta q.1).card = g z₀ := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter]
    rw [hc]
    have e : (δ / 2) ^ (2 ^ Fintype.card ι + 1) * ((N0 : ℝ) * N) =
        (δ / 2 * N0) * ((δ / 2) ^ 2 ^ Fintype.card ι * N) := by
      rw [pow_succ]; ring
    rw [e]
    refine le_trans ?_ hz₀
    exact mul_le_mul_of_nonneg_right hDcard (by positivity)

end Count

section Main

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

/-- **The multilinearization closing step** ([Mil26] L2028-L2030), with the repairs described in the module docstring.
Under the induction hypothesis (Theorem 4 at the arities `1 ≤ n ≤ k`) there are `C, e > 0`, depending on `p, k` only, such
that: for a Freiman multihomomorphism `φ` on `A ⊆ G_{[0,k]}`, multiaffine `Ψ, ψ⁽⁰⁾`, a multilinear `φ̃`, points `a₀`, `t`, `b`
and a set `T ⊆ G_0 × G_{[k]}` of density `δ` of pairs `(a, y)` with `(a₀ + a, y + t) ∈ A` and
`Ψ(a, y + b) - φ̃(y + b) = φ(a₀ + a, y + t) + ψ⁽⁰⁾(a₀ + a, y) + ∑_{I ⊊ [k]} φ⁽⁰⁾_{a₀+a}(y_I, b_{I^c})`, there is a global
multiaffine `Φ` with `φ = Φ` on at least `qpLower C e δ |G_{[0,k]}|` points of `A`. -/
theorem multilinearize_close (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧
      ∀ (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset (∀ i, G i)) (φ : (∀ i, G i) → H), IsFreimanMultihom (A : Set (∀ i, G i)) φ →
        ∀ (Ψ ψ0 : (∀ i, G i) → H) (ft : (∀ i : Fin k, G i.succ) → H)
          (φ0 : G 0 → (∀ i : Fin k, G i.succ) → H) (a0 : G 0) (t b : ∀ i : Fin k, G i.succ) (δ : ℝ)
          (T : Finset (G 0 × ∀ i : Fin k, G i.succ)),
          0 < δ → IsMultiaffine Ψ → IsMultiaffine ψ0 → IsMultilinearOn Set.univ ft →
          δ * ((Fintype.card (G 0) : ℝ) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ T.card →
          (∀ q ∈ T, (Fin.cons (a0 + q.1) (q.2 + t) : ∀ i, G i) ∈ A ∧
              Ψ (Fin.cons q.1 (q.2 + b)) - ft (q.2 + b) =
                φ (Fin.cons (a0 + q.1) (q.2 + t)) + ψ0 (Fin.cons (a0 + q.1) q.2) +
                  ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
                    φ0 (a0 + q.1) (I.piecewise q.2 b)) →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C e δ * (Fintype.card (∀ i, G i) : ℝ) ≤ ((A.filter fun z => φ z = Φ z).card : ℝ) := by
  obtain ⟨C₁, e₁, hC₁, he₁, hFL⟩ := Mil26E.face_agreement (p := p) (k := k) hIH
  obtain ⟨C₂, A₂, hC₂, hA₂, hq⟩ := Mil26E.QPL.pow Mil26E.QPL.half (2 ^ k + 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < C₂ + Real.log 2 ^ (1 - A₂) := by positivity
  refine ⟨C₁ * (C₂ + Real.log 2 ^ (1 - A₂)) ^ e₁, e₁ * A₂, by positivity, by positivity, ?_⟩
  intro G _ _ _ H _ _ _ A φ hφ Ψ ψ0 ft φ0 a0 t b δ T hδ hΨ hψ0 hft hT hE
  have hftA : IsMultiaffine ft := isMultiaffine_of_isMultilinearOn hft
  set N0 : ℕ := Fintype.card (G 0) with hN0
  set N : ℕ := Fintype.card (∀ i : Fin k, G i.succ) with hN
  have hNN : Fintype.card (∀ i, G i) = N0 * N := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr (Fin.consEquiv G).symm
  have hN0pos : (0 : ℝ) < N0 := by exact_mod_cast Fintype.card_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hδ1 : δ ≤ 1 := by
    have h1 : (T.card : ℝ) ≤ N0 * N := by
      have := Finset.card_le_univ T
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hN0pos hNpos]
  obtain ⟨z₀, R₀, hR₀, hR₀card⟩ := exists_cube_slice T δ hδ hT
  rw [Fintype.card_fin] at hR₀card
  set ρ : ℝ := (δ / 2) ^ (2 ^ k + 1) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  set s : ∀ i : Fin k, G i.succ := z₀ + t with hs
  let e : G 0 × (∀ i : Fin k, G i.succ) → G 0 × (∀ i : Fin k, G i.succ) := fun q => (a0 + q.1, q.2 + t)
  have he : Function.Injective e := by
    intro q q' h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (add_left_cancel h.1) (add_right_cancel h.2)
  set R₁ := R₀.image e with hR₁
  have hR₁card : ρ * ((N0 : ℝ) * N) ≤ R₁.card := by
    rw [hR₁, Finset.card_image_of_injective _ he]; exact hR₀card
  have hstar : ∀ q ∈ R₁, ∀ K : Finset (Fin k), (Fin.cons q.1 (K.piecewise q.2 s) : ∀ i, G i) ∈ A := by
    intro q hq K
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
    have := (hE _ (hR₀ q0 hq0 K)).1
    simp only [e, hs]
    rw [piecewise_add_eq]
    exact this
  obtain ⟨R', hR'sub, hR'card, Ψs, hΨs, hΨs_eq⟩ := hFL G H A φ hφ s ρ hρpos R₁ hR₁card hstar
  have hFmul : IsMultiaffine (finalF Ψ ψ0 ft a0 t b) := isMultiaffine_finalF hΨ hψ0 hftA a0 t b
  refine ⟨fun z => (∑ K : Finset (Fin k), ((-1 : ℤ) ^ (k - K.card)) • finalF Ψ ψ0 ft a0 t b (gK K s z)) -
      ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ, ((-1 : ℤ) ^ (k - K.card)) • Ψs K z, ?_, ?_⟩
  · refine isMultiaffine_sub' ?_ ?_
    · exact Mil26E.isMultiaffine_sum _ fun K _ => Mil26E.isMultiaffine_zsmul (isMultiaffine_gK hFmul K s) _
    · exact Mil26E.isMultiaffine_sum _ fun K hK => Mil26E.isMultiaffine_zsmul (hΨs K (Finset.mem_erase.1 hK).1) _
  · set Φ' : (∀ i, G i) → H := fun z => (∑ K : Finset (Fin k), ((-1 : ℤ) ^ (k - K.card)) •
        finalF Ψ ψ0 ft a0 t b (gK K s z)) -
      ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ, ((-1 : ℤ) ^ (k - K.card)) • Ψs K z with hΦ'
    have hsub : ((R'.image (Fin.consEquiv G))) ⊆ A.filter fun z => φ z = Φ' z := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
      have hq1 := hR'sub hq
      obtain ⟨q0, hq0, hqe⟩ := Finset.mem_image.1 hq1
      obtain ⟨x, w⟩ := q
      have hxw : (a0 + q0.1 = x) ∧ (q0.2 + t = w) := by
        simp only [e, Prod.mk.injEq] at hqe; exact hqe
      obtain ⟨hx, hw⟩ := hxw
      have hzA : (Fin.cons x w : ∀ i, G i) ∈ A := by
        have := hstar _ hq1 Finset.univ
        simpa using this
      refine Finset.mem_filter.2 ⟨by simpa [Fin.consEquiv] using hzA, ?_⟩
      show φ (Fin.cons x w) = Φ' (Fin.cons x w)
      subst hx
      subst hw
      obtain ⟨a, y⟩ := q0
      have hgK : ∀ K : Finset (Fin k), finalF Ψ ψ0 ft a0 t b (gK K s (Fin.cons (a0 + a) (y + t))) =
          φ (Fin.cons (a0 + a) (K.piecewise (y + t) s)) +
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
              φ0 (a0 + a) (I.piecewise (K.piecewise y z₀) b) := by
        intro K
        rw [gK_cons, hs, piecewise_add_eq, finalF_cons]
        have := (hE _ (hR₀ (a, y) hq0 K)).2
        simp only at this
        rw [this]
        abel
      have hsum : ∑ K : Finset (Fin k), ((-1 : ℤ) ^ (k - K.card)) •
            finalF Ψ ψ0 ft a0 t b (gK K s (Fin.cons (a0 + a) (y + t))) =
          ∑ K : Finset (Fin k), ((-1 : ℤ) ^ (k - K.card)) • φ (Fin.cons (a0 + a) (K.piecewise (y + t) s)) := by
        simp_rw [hgK, smul_add, Finset.sum_add_distrib]
        have hmd := mixedDiff_rsum (φ0 (a0 + a)) b y z₀
        unfold Mil26E.mixedDiff at hmd
        simp only [Fintype.card_fin] at hmd
        rw [hmd, add_zero]
      have hΦ : Φ' (Fin.cons (a0 + a) (y + t)) =
          ∑ K : Finset (Fin k), ((-1 : ℤ) ^ (k - K.card)) • φ (Fin.cons (a0 + a) (K.piecewise (y + t) s)) -
            ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
              ((-1 : ℤ) ^ (k - K.card)) • Ψs K (Fin.cons (a0 + a) (y + t)) := by
        simp only [hΦ']
        rw [hsum]
      rw [hΦ, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin k)))]
      have hε : ((-1 : ℤ) ^ (k - (Finset.univ : Finset (Fin k)).card)) = 1 := by simp
      rw [hε, one_smul, Finset.piecewise_univ]
      have : ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
          ((-1 : ℤ) ^ (k - K.card)) • φ (Fin.cons (a0 + a) (K.piecewise (y + t) s)) =
          ∑ K ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
            ((-1 : ℤ) ^ (k - K.card)) • Ψs K (Fin.cons (a0 + a) (y + t)) := by
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [hΨs_eq (a0 + a, y + t) hq K (Finset.mem_erase.1 hK).1]
      rw [this]
      abel
    have hcard : ((R'.image (Fin.consEquiv G)).card : ℝ) ≤ ((A.filter fun z => φ z = Φ' z).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Fin.consEquiv G).injective] at hcard
    have hq1 : qpLower (C₁ * (C₂ + Real.log 2 ^ (1 - A₂)) ^ e₁) (e₁ * A₂) δ ≤ qpLower C₁ e₁ ρ := by
      have h1 := qpLower_comp (C := C₁) (A := e₁) (C' := C₂) (A' := A₂) hC₁.le he₁.le hC₂.le hA₂.le hδ hδ1
      have h2 := qpLower_mono_c (C := C₁) (A := e₁) hC₁.le he₁.le (qpLower_pos C₂ A₂ δ)
        (show qpLower C₂ A₂ δ ≤ ρ from hq δ hδ hδ1) hρ1
      exact h1.trans h2
    rw [hNN]
    push_cast
    calc qpLower (C₁ * (C₂ + Real.log 2 ^ (1 - A₂)) ^ e₁) (e₁ * A₂) δ * ((N0 : ℝ) * N)
        ≤ qpLower C₁ e₁ ρ * ((N0 : ℝ) * N) := mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ ≤ R'.card := hR'card
      _ ≤ _ := hcard

end Main

end RestrictedAPInverse.Mil26F
