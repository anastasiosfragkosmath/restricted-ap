module

public import RestrictedAPInverse.Rank.Basic
public import RestrictedAPInverse.Multilinear.Decomposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A variety inside `{A = 0}` contains a multilinear variety ([LukaRank] L680-L685)

`A : G_{[k]} → H` multilinear, `D = {β = 0}` a nonempty variety of codimension `r` with `D ⊆ {A = 0}`
(`β : Fin r → G_{[k]} → F_p`, each component multiaffine). The source passes to multilinear parts of `β` and removes the
scalars `λ_i` coordinate by coordinate at the cost of doubling. Here the argument is organised around the `2^k` points
`x^T = ((x_i + v_i)_{i ∈ T}, (v_i)_{i ∉ T})` for `v ∈ D`:
* `expand_add`: for `F` additive in the coordinates of `T`, `F(x^T) = ∑_{S ⊆ T} F(x_S, v_{S^c})`;
* with the multilinear parts `β_{j,I}` of `β_j` (`multilinPart`), `β_j(x^T) = ∑_{S ⊆ T} P_{j,S}(x)`, where
  `P_{j,S}(x) = ∑_{I ⊇ S} β_{j,I}(x_S, v_{S^c})` is a form on `S` and `P_{j,∅} = β_j(v) = 0`;
* if all `P_{j,S}(x)`, `S ≠ ∅`, vanish then every `x^T ∈ D`, so `A(x^T) = 0` for all `T`, and by induction on `|S|`
  `A(x_S, v_{S^c}) = 0` for all `S`; in particular `A(x) = 0`.
The number of forms is `r(2^k - 1) ≤ 2^{2k} r`.
-/

@[expose] public section

open Finset

namespace RestrictedAPInverse.Rank

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

/-- Expansion of `F` along the coordinates of `T`, for `F` additive in each coordinate of `T`. -/
lemma expand_add {M : Type*} [AddCommGroup M] (F : (∀ i, G i) → M) (T : Finset ι)
    (hF : ∀ i ∈ T, ∀ (x : ∀ i, G i) (a b : G i),
      F (Function.update x i (a + b)) = F (Function.update x i a) + F (Function.update x i b))
    (x v : ∀ i, G i) (b : ∀ i, G i) :
    F (T.piecewise (fun i => x i + v i) b) = ∑ S ∈ T.powerset, F (S.piecewise x (T.piecewise v b)) := by
  induction T using Finset.induction_on generalizing b with
  | empty => simp
  | insert i T hi ih =>
    have hT : ∀ i ∈ T, ∀ (x : ∀ i, G i) (a b : G i),
        F (Function.update x i (a + b)) = F (Function.update x i a) + F (Function.update x i b) :=
      fun i' hi' => hF i' (mem_insert_of_mem hi')
    have e1 : ∀ c, Function.update (T.piecewise (fun i => x i + v i) b) i c =
        T.piecewise (fun i => x i + v i) (Function.update b i c) :=
      fun c => Finset.update_piecewise_of_notMem T _ _ hi c
    have e2 : ∀ c, T.piecewise v (Function.update b i c) = Function.update (T.piecewise v b) i c :=
      fun c => (Finset.update_piecewise_of_notMem T v b hi c).symm
    have hL : F ((insert i T).piecewise (fun i => x i + v i) b) =
        F (T.piecewise (fun i => x i + v i) (Function.update b i (x i))) +
          F (T.piecewise (fun i => x i + v i) (Function.update b i (v i))) := by
      rw [Finset.piecewise_insert]
      beta_reduce
      rw [hF i (mem_insert_self i T), e1, e1]
    rw [hL, ih hT (Function.update b i (x i)), ih hT (Function.update b i (v i)),
      Finset.sum_powerset_insert hi]
    simp only [e2, Finset.piecewise_insert]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    rw [Finset.update_piecewise_of_notMem S x _ hiS, Function.update_idem]

/-- Möbius induction: if all sums over `T.powerset` vanish, so does every value. -/
lemma eq_zero_of_sum_powerset {H : Type*} [AddCommGroup H] (g : Finset ι → H)
    (h : ∀ T : Finset ι, ∑ S ∈ T.powerset, g S = 0) : ∀ S, g S = 0 := by
  suffices H : ∀ n, ∀ S : Finset ι, S.card = n → g S = 0 from fun S => H _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn
    have h1 := h S
    rw [Finset.sum_eq_single S] at h1
    · exact h1
    · intro T hT hne
      have hlt : T ⊂ S :=
        ⟨Finset.mem_powerset.1 hT, fun hh => hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hT) hh)⟩
      exact ih T.card (hn ▸ Finset.card_lt_card hlt) T rfl
    · intro hS; exact absurd (Finset.mem_powerset.2 subset_rfl) hS

/-- The forms `P_{j,S}(x) = ∑_{I ⊇ S} β_{j,I}(x_S, v_{S^c})`. -/
def partP (βI : Finset ι → (∀ i, G i) → ZMod p) (v : ∀ i, G i) (S : Finset ι) (x : ∀ i, G i) : ZMod p :=
  ∑ I ∈ (Finset.univ : Finset (Finset ι)).filter (fun I => S ⊆ I), βI I (S.piecewise x v)

lemma isFormOn_partP (βI : Finset ι → (∀ i, G i) → ZMod p) (hform : ∀ I, IsFormOn p I (βI I))
    (v : ∀ i, G i) (S : Finset ι) : IsFormOn p S (partP βI v S) := by
  have : ∀ I ∈ (Finset.univ : Finset (Finset ι)).filter (fun I => S ⊆ I),
      IsFormOn p S (fun x => βI I (S.piecewise x v)) := by
    intro I hI
    have hSI : S ⊆ I := (Finset.mem_filter.1 hI).2
    refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
    · have hxy : S.piecewise x v = S.piecewise y v := by
        funext j
        by_cases hj : j ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ hj, Finset.piecewise_eq_of_mem _ _ _ hj, h j hj]
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hj, Finset.piecewise_eq_of_notMem _ _ _ hj]
      show βI I (S.piecewise x v) = βI I (S.piecewise y v)
      rw [hxy]
    · show βI I (S.piecewise (Function.update x i (a + b)) v) =
        βI I (S.piecewise (Function.update x i a) v) + βI I (S.piecewise (Function.update x i b) v)
      rw [← Finset.update_piecewise_of_mem S x v hi, ← Finset.update_piecewise_of_mem S x v hi,
        ← Finset.update_piecewise_of_mem S x v hi]
      exact (hform I).2 i (hSI hi) _ a b
  exact isFormOn_sum _ _ this

/-- `β(x^T) = ∑_{S ⊆ T} P_S(x)`. -/
lemma beta_expand (β : (∀ i, G i) → ZMod p) (βI : Finset ι → (∀ i, G i) → ZMod p)
    (hform : ∀ I, IsFormOn p I (βI I)) (hdec : ∀ x, β x = ∑ I, βI I x) (v x : ∀ i, G i) (T : Finset ι) :
    β (T.piecewise (fun i => x i + v i) v) = ∑ S ∈ T.powerset, partP βI v S x := by
  rw [hdec]
  have h1 : ∀ I : Finset ι, βI I (T.piecewise (fun i => x i + v i) v) =
      ∑ S ∈ (T ∩ I).powerset, βI I (S.piecewise x v) := by
    intro I
    have hagree : βI I (T.piecewise (fun i => x i + v i) v) =
        βI I ((T ∩ I).piecewise (fun i => x i + v i) v) := by
      refine (hform I).1 _ _ fun i hi => ?_
      by_cases hiT : i ∈ T
      · simp [Finset.piecewise_eq_of_mem _ _ _ hiT, Finset.piecewise_eq_of_mem _ _ _
          (Finset.mem_inter.2 ⟨hiT, hi⟩)]
      · have : i ∉ T ∩ I := fun h => hiT (Finset.mem_inter.1 h).1
        simp [Finset.piecewise_eq_of_notMem _ _ _ hiT, Finset.piecewise_eq_of_notMem _ _ _ this]
    rw [hagree, expand_add (βI I) (T ∩ I) (fun i hi => (hform I).2 i (Finset.mem_inter.1 hi).2) x v v]
    simp [Finset.piecewise_same]
  simp only [h1]
  unfold partP
  exact Finset.sum_comm' (by
    intro I S
    simp only [Finset.mem_univ, true_and, Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
    tauto)

/-- **LukaRank.lemma-variety-in-zero-set**, with the defining map given together with its multilinear parts. -/
theorem varietyInZeroSet_parts {H : Type*} [AddCommGroup H] (A : (∀ i, G i) → H)
    (hA : IsMultilinearOn Set.univ A) {r : ℕ} (β : Fin r → (∀ i, G i) → ZMod p)
    (βI : Fin r → Finset ι → (∀ i, G i) → ZMod p) (hform : ∀ j I, IsFormOn p I (βI j I))
    (hdec : ∀ j x, β j x = ∑ I, βI j I x) (hne : ∃ v, ∀ j, β j v = 0)
    (hD : ∀ x, (∀ j, β j x = 0) → A x = 0) :
    ∃ (R : ℕ) (δ : MixedLinearMap p G R), R ≤ 2 ^ (2 * Fintype.card ι) * r ∧ δ.IsHomogeneous ∧
      δ.zeroSet ⊆ {x | A x = 0} := by
  obtain ⟨v, hv⟩ := hne
  let κ := {q : Fin r × Finset ι // q.2.Nonempty}
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, ⟨fun m => (e.symm m).1.2, fun m => partP (βI (e.symm m).1.1) v (e.symm m).1.2,
    fun m => isFormOn_partP _ (hform _) v _⟩, ?_, fun m => (e.symm m).2, ?_⟩
  · calc Fintype.card κ ≤ Fintype.card (Fin r × Finset ι) := Fintype.card_subtype_le _
      _ = r * 2 ^ Fintype.card ι := by simp [Fintype.card_prod, Fintype.card_finset]
      _ ≤ 2 ^ (2 * Fintype.card ι) * r := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro x hx
    have hx' : ∀ m, partP (βI (e.symm m).1.1) v (e.symm m).1.2 x = 0 := hx
    have hP : ∀ j (S : Finset ι), S.Nonempty → partP (βI j) v S x = 0 := fun j S hS => by
      simpa using hx' (e ⟨(j, S), hS⟩)
    have hP0 : ∀ j, partP (βI j) v ∅ x = 0 := by
      intro j
      have : partP (βI j) v ∅ x = β j v := by
        rw [hdec j v]; simp [partP]
      rw [this, hv j]
    have hxT : ∀ T : Finset ι, A (T.piecewise (fun i => x i + v i) v) = 0 := by
      intro T
      apply hD
      intro j
      rw [beta_expand (β j) (βI j) (hform j) (hdec j) v x T]
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : S.Nonempty
      · exact hP j S hS
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS]; exact hP0 j
    let g : Finset ι → H := fun S => A (S.piecewise x v)
    have hg : ∀ T : Finset ι, ∑ S ∈ T.powerset, g S = 0 := by
      intro T
      have := expand_add A T (fun i _ y a b => (hA i y a b trivial trivial trivial).symm) x v v
      rw [Finset.piecewise_same] at this
      rw [← hxT T, this]
    have := eq_zero_of_sum_powerset g hg Finset.univ
    simpa [g] using this

/-- **LukaRank.lemma-variety-in-zero-set** (arXiv:1902.09830v2/main.tex L680, proof L682-L685): let `A : G_{[k]} → H` be
multilinear and `D = {β = 0}` a nonempty variety of codimension `r` (`β : Fin r → G_{[k]} → F_p` multiaffine) with
`D ⊆ {A = 0}`. Then there are `R ≤ 2^{2k} r` multilinear forms on nonempty coordinate sets (a homogeneous mixed-linear map
`δ`) whose common zero set lies in `{A = 0}`. The statement has the printed omission of "`D` nonempty" repaired. -/
theorem varietyInZeroSet {H : Type*} [AddCommGroup H] (A : (∀ i, G i) → H)
    (hA : IsMultilinearOn Set.univ A) {r : ℕ} (β : Fin r → (∀ i, G i) → ZMod p)
    (hβ : ∀ j, IsMultiaffine (β j)) (hne : ∃ v, ∀ j, β j v = 0)
    (hD : ∀ x, (∀ j, β j x = 0) → A x = 0) :
    ∃ (R : ℕ) (δ : MixedLinearMap p G R), R ≤ 2 ^ (2 * Fintype.card ι) * r ∧ δ.IsHomogeneous ∧
      δ.zeroSet ⊆ {x | A x = 0} :=
  varietyInZeroSet_parts A hA β (fun j => multilinPart (β j)) (fun j I => isFormOn_multilinPart (hβ j) I)
    (fun j x => (sum_multilinPart (β j) x).symm) hne hD

end RestrictedAPInverse.Rank
