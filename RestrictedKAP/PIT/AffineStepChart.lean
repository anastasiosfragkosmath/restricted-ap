module

public import RestrictedKAP.PIT.RanFinal
public import RestrictedKAP.PIT.InterpSteps
public import RestrictedKAP.PIT.AffineFitSteps

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace RestrictedKAP.PIT.AffineSteps.Chart

open RestrictedKAP.PIT RestrictedAPInverse
set_option linter.unusedSectionVars false

section Forms

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

lemma isFormOn_add {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x + g x) := by
  refine ⟨fun x y h => by simp only [hf.1 x y h, hg.1 x y h], fun i hi x a b => ?_⟩
  simp only [hf.2 i hi x a b, hg.2 i hi x a b]; ring

lemma isFormOn_neg {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    IsFormOn p I (fun x => - f x) := by
  refine ⟨fun x y h => by simp only [hf.1 x y h], fun i hi x a b => ?_⟩
  simp only [hf.2 i hi x a b]; ring

lemma isFormOn_sub {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using isFormOn_add hf (isFormOn_neg hg)

lemma isFormOn_mul {I J : Finset ι} {f g : (∀ i, G i) → ZMod p} (hIJ : Disjoint I J)
    (hf : IsFormOn p I f) (hg : IsFormOn p J g) : IsFormOn p (I ∪ J) (fun x => f x * g x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · simp only [hf.1 x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      hg.1 x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  · rcases Finset.mem_union.1 hi with hi | hi
    · have hiJ : i ∉ J := Finset.disjoint_left.1 hIJ hi
      have e : ∀ a, g (Function.update x i a) = g x := fun a =>
        hg.1 _ _ (fun j hj => Function.update_of_ne (by rintro rfl; exact hiJ hj) _ _)
      simp only [e, hf.2 i hi x a b]; ring
    · have hiI : i ∉ I := Finset.disjoint_right.1 hIJ hi
      have e : ∀ a, f (Function.update x i a) = f x := fun a =>
        hf.1 _ _ (fun j hj => Function.update_of_ne (by rintro rfl; exact hiI hj) _ _)
      simp only [e, hg.2 i hi x a b]; ring

lemma isFormOn_prod_lin (R : Finset ι) (ℓ : ∀ i, G i →ₗ[ZMod p] ZMod p) :
    IsFormOn p R (fun x => ∏ i ∈ R, ℓ i (x i)) := by
  refine ⟨fun x y h => Finset.prod_congr rfl (fun i hi => by rw [h i hi]), fun i hi x a b => ?_⟩
  have e : ∀ c, ∏ j ∈ R, ℓ j (Function.update x i c j) = ℓ i c * ∏ j ∈ R.erase i, ℓ j (x j) := by
    intro c
    rw [← Finset.mul_prod_erase R _ hi]
    simp only [Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  simp only [e, map_add]; ring

/-- a form on all slots as a multilinear map -/
def ofForm (F : (∀ i, G i) → ZMod p) (h : IsFormOn p Finset.univ F) :
    MultilinearMap (RingHom.id (ZMod p)) G (ZMod p) :=
  let hs : ∀ (x : ∀ i, G i) (i : ι) (c : ZMod p) (a : G i),
      F (Function.update x i (c • a)) = c * F (Function.update x i a) :=
    fun x i c a => h.map_update_smul (Finset.mem_univ i) x c a
  {
  toFun := F
  map_update_add' x i a b := by
    convert h.2 i (Finset.mem_univ i) x a b
  map_update_smul' x i c a := by
    simp only [RingHom.id_apply, smul_eq_mul]
    convert hs x i c a }

@[simp] lemma ofForm_apply (F : (∀ i, G i) → ZMod p) (h : IsFormOn p Finset.univ F) (x) :
    ofForm F h x = F x := rfl

end Forms


section Expand

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

lemma isFormOn_update_coord {T : Finset ι} {i : ι} (hi : i ∉ T) {P : (∀ i, G i) → ZMod p}
    (hP : IsFormOn p (insert i T) P) (a : G i) :
    IsFormOn p T (fun x => P (Function.update x i a)) := by
  refine ⟨fun x y h => hP.1 _ _ (fun j hj => ?_), fun j hj x u v => ?_⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · simp
    · have : j ≠ i := fun h' => hi (h' ▸ hj)
      simp [Function.update_of_ne this, h j hj]
  · have hji : j ≠ i := fun h' => hi (h' ▸ hj)
    have e : ∀ w, Function.update (Function.update x j w) i a =
        Function.update (Function.update x i a) j w := fun w =>
      Function.update_comm hji _ _ _
    simp only [e]
    exact hP.2 j (Finset.mem_insert_of_mem hj) _ u v

lemma isFormOn_expand [Fintype ι] {κ : Type*} [Fintype κ] {T : Finset ι} {i : ι} (hi : i ∈ T)
    {P : (∀ i, G i) → ZMod p} (hP : IsFormOn p T P) (bs : Module.Basis κ (ZMod p) (G i))
    (x : ∀ i, G i) :
    P x = ∑ k, bs.coord k (x i) * P (Function.update x i (bs k)) := by
  let g : G i →ₗ[ZMod p] ZMod p :=
    { toFun := fun a => P (Function.update x i a)
      map_add' := fun a b => hP.2 i hi x a b
      map_smul' := fun c a => by simpa using hP.map_update_smul hi x c a }
  have h1 : P x = g (x i) := by simp [g]
  calc P x = g (x i) := h1
    _ = g (∑ k, bs.repr (x i) k • bs k) := by rw [bs.sum_repr]
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
      have : g (bs k) = P (Function.update x i (bs k)) := rfl
      rw [this]

end Expand


section Good

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]

/-- the functional `F` (a multilinear form) vanishes on the image of `ψ` -/
def Good (ψ : (⨂[ZMod p] i, V i) →ₗ[ZMod p] (⨂[ZMod p] i, V i)) (F : (∀ i, V i) → ZMod p) : Prop :=
  ∀ M : MultilinearMap (RingHom.id (ZMod p)) V (ZMod p), (∀ x, M x = F x) →
    ∀ u, PiTensorProduct.lift M (ψ u) = 0

lemma isFormOn_triple {S T : Finset ι} (hT : T ⊆ Sᶜ) {f P g : (∀ i, V i) → ZMod p}
    (hf : IsFormOn p S f) (hP : IsFormOn p T P) (hg : IsFormOn p (Sᶜ \ T) g) :
    IsFormOn p Finset.univ (fun x => f x * P x * g x) := by
  have hST : Disjoint S T := Finset.disjoint_left.2 (fun i hi hiT => by
    have := hT hiT; simp [hi] at this)
  have h1 := isFormOn_mul hST hf hP
  have h2 := isFormOn_mul (I := S ∪ T) (J := Sᶜ \ T) (f := fun x => f x * P x) (g := g) ?_ h1 hg
  · have e : S ∪ T ∪ (Sᶜ \ T) = Finset.univ := by
      ext i; by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]
    rwa [e] at h2
  · refine Finset.disjoint_left.2 (fun i hi hi2 => ?_)
    rcases Finset.mem_union.1 hi with h | h
    · have := (Finset.mem_sdiff.1 hi2).1; simp [h] at this
    · exact (Finset.mem_sdiff.1 hi2).2 h

end Good


section GoodExpand

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)] [∀ i, Finite (V i)]

lemma good_expand (ψ : (⨂[ZMod p] i, V i) →ₗ[ZMod p] (⨂[ZMod p] i, V i)) {S : Finset ι}
    {f : (∀ i, V i) → ZMod p} (hf : IsFormOn p S f)
    (hker : ∀ ℓ : ∀ i, V i →ₗ[ZMod p] ZMod p, Good ψ (fun x => f x * ∏ i ∈ Sᶜ, ℓ i (x i)))
    (T : Finset ι) (hT : T ⊆ Sᶜ) : ∀ P : (∀ i, V i) → ZMod p, IsFormOn p T P →
      ∀ ℓ : ∀ i, V i →ₗ[ZMod p] ZMod p,
        Good ψ (fun x => f x * P x * ∏ i ∈ Sᶜ \ T, ℓ i (x i)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro P hP ℓ M hM u
    have hform : IsFormOn p Finset.univ (fun x => f x * ∏ i ∈ Sᶜ, ℓ i (x i)) := by
      have := isFormOn_mul (disjoint_compl_right (a := S)) hf (isFormOn_prod_lin Sᶜ ℓ)
      rwa [Finset.union_compl] at this
    set c := P 0 with hc
    have hPx : ∀ x, P x = c := fun x => hP.1 x 0 (by simp)
    have hMc : M = c • ofForm _ hform := by
      ext x
      rw [hM x]
      simp [hPx x]
      ring
    rw [hMc, map_smul, LinearMap.smul_apply, hker ℓ (ofForm _ hform) (fun x => rfl) u, smul_zero]
  | insert i T hi ih =>
    intro P hP ℓ M hM u
    have hsub : insert i T ⊆ Sᶜ := hT
    have hTs : T ⊆ Sᶜ := (Finset.subset_insert _ _).trans hsub
    have hiS : i ∈ Sᶜ := hsub (Finset.mem_insert_self _ _)
    -- the expansion data (a basis of the slot `i`)
    have : Module.Finite (ZMod p) (V i) := Module.Finite.of_finite
    let bs := Module.finBasis (ZMod p) (V i)
    let c : Fin (Module.finrank (ZMod p) (V i)) → V i →ₗ[ZMod p] ZMod p := fun k => bs.coord k
    let Pk : Fin (Module.finrank (ZMod p) (V i)) → (∀ i, V i) → ZMod p :=
      fun k x => P (Function.update x i (bs k))
    let ℓk : Fin (Module.finrank (ZMod p) (V i)) → ∀ j, V j →ₗ[ZMod p] ZMod p :=
      fun k => Function.update ℓ i (c k)
    let Fk : Fin (Module.finrank (ZMod p) (V i)) → (∀ i, V i) → ZMod p :=
      fun k x => f x * Pk k x * ∏ j ∈ Sᶜ \ T, ℓk k j (x j)
    have hPk : ∀ k, IsFormOn p T (Pk k) := fun k => isFormOn_update_coord hi hP (bs k)
    have hFk : ∀ k, IsFormOn p Finset.univ (Fk k) := fun k =>
      isFormOn_triple hTs hf (hPk k) (isFormOn_prod_lin _ _)
    have hdecomp : ∀ x, M x = ∑ k, Fk k x := by
      intro x
      rw [hM x]
      have hx := isFormOn_expand (Finset.mem_insert_self i T) hP bs x
      have hmem : i ∈ Sᶜ \ T := Finset.mem_sdiff.2 ⟨hiS, hi⟩
      have hprod : ∀ k, ∏ j ∈ Sᶜ \ T, ℓk k j (x j) =
          c k (x i) * ∏ j ∈ Sᶜ \ insert i T, ℓ j (x j) := by
        intro k
        rw [← Finset.mul_prod_erase (Sᶜ \ T) _ hmem, Finset.sdiff_insert]
        simp only [ℓk, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl (fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      show f x * P x * _ = _
      rw [hx, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Fk, hprod]
      show f x * (c k (x i) * Pk k x) * _ = f x * Pk k x * (c k (x i) * _)
      ring
    have hMsum : M = ∑ k, ofForm (Fk k) (hFk k) := by
      ext x
      rw [hdecomp x]
      simp
    rw [hMsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    exact ih hTs (Pk k) (hPk k) (ℓk k) (ofForm (Fk k) (hFk k)) (fun x => rfl) u

end GoodExpand


section Split

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin (d + 1) → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

/-- slots of `Fin d` whose image in `Fin (d+1)` lies in `J` -/
def pre (J : Finset (Fin (d + 1))) : Finset (Fin d) := Finset.univ.filter (fun i => i.castSucc ∈ J)

lemma mem_pre {J : Finset (Fin (d + 1))} {i : Fin d} : i ∈ pre J ↔ i.castSucc ∈ J := by
  simp [pre]

lemma pre_compl (J : Finset (Fin (d + 1))) : (pre J)ᶜ = pre Jᶜ := by
  ext i; simp [pre]

lemma isFormOn_snoc {J : Finset (Fin (d + 1))} {g : (∀ i, V i) → ZMod p} (hg : IsFormOn p J g)
    (w : V (Fin.last d)) :
    IsFormOn p (pre J) (fun x : (∀ i : Fin d, V i.castSucc) => g (Fin.snoc (α := V) x w)) := by
  refine ⟨fun x y h => hg.1 _ _ (fun i hi => ?_), fun i hi x a b => ?_⟩
  · induction i using Fin.lastCases with
    | last => simp
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact h j (mem_pre.2 hi)
  · have := hg.2 i.castSucc (mem_pre.1 hi) (Fin.snoc (α := V) x w) a b
    simpa [Fin.snoc_update] using this

lemma snoc_zero_eq {J : Finset (Fin (d + 1))} {g : (∀ i, V i) → ZMod p} (hg : IsFormOn p J g)
    (hJ : Fin.last d ∉ J) (x : ∀ i : Fin d, V i.castSucc) (w : V (Fin.last d)) :
    g (Fin.snoc (α := V) x w) = g (Fin.snoc (α := V) x 0) := by
  refine hg.1 _ _ (fun i hi => ?_)
  induction i using Fin.lastCases with
  | last => exact absurd hi hJ
  | cast j => simp

lemma exists_castSucc_mem {J : Finset (Fin (d + 1))} (hne : J.Nonempty) (hJ : Fin.last d ∉ J) :
    (pre J).Nonempty := by
  obtain ⟨i, hi⟩ := hne
  induction i using Fin.lastCases with
  | last => exact absurd hi hJ
  | cast j => exact ⟨j, mem_pre.2 hi⟩

theorem split_form {F : (∀ i, V i) → ZMod p} {r : ℕ} (hF : PartitionRankLE p F r) :
    ∃ (m : ℕ) (_ : m ≤ r) (S : Fin m → Finset (Fin d))
      (f : Fin m → (∀ i : Fin d, V i.castSucc) → ZMod p)
      (P : Fin m → V (Fin.last d) → (∀ i : Fin d, V i.castSucc) → ZMod p),
      (∀ j, (S j).Nonempty ∧ IsFormOn p (S j) (f j) ∧ ∀ w, IsFormOn p (S j)ᶜ (P j w)) ∧
      ∀ x w, F (Fin.snoc (α := V) x w) = ∑ j, f j x * P j w x := by
  obtain ⟨m, hm, I, β, γ, hI, hdec⟩ := hF
  have key : ∀ j : Fin m, ∃ (S : Finset (Fin d))
      (f : (∀ i : Fin d, V i.castSucc) → ZMod p)
      (P : V (Fin.last d) → (∀ i : Fin d, V i.castSucc) → ZMod p),
      (S.Nonempty ∧ IsFormOn p S f ∧ ∀ w, IsFormOn p Sᶜ (P w)) ∧
      ∀ x w, β j (Fin.snoc (α := V) x w) * γ j (Fin.snoc (α := V) x w) = f x * P w x := by
    intro j
    obtain ⟨hne, hcne, hβ, hγ⟩ := hI j
    by_cases hl : Fin.last d ∈ I j
    · have hl' : Fin.last d ∉ (I j)ᶜ := by simpa using hl
      refine ⟨pre (I j)ᶜ, fun x => γ j (Fin.snoc (α := V) x 0), fun w x => β j (Fin.snoc (α := V) x w),
        ⟨exists_castSucc_mem hcne hl', isFormOn_snoc hγ 0, fun w => ?_⟩, fun x w => ?_⟩
      · rw [← pre_compl, compl_compl]
        exact isFormOn_snoc hβ w
      · rw [snoc_zero_eq hγ hl' x w, mul_comm]
    · refine ⟨pre (I j), fun x => β j (Fin.snoc (α := V) x 0), fun w x => γ j (Fin.snoc (α := V) x w),
        ⟨exists_castSucc_mem hne hl, isFormOn_snoc hβ 0, fun w => ?_⟩, fun x w => ?_⟩
      · rw [pre_compl]
        exact isFormOn_snoc hγ w
      · rw [snoc_zero_eq hβ hl x w]
  choose S f P hSfP hSP using key
  exact ⟨m, hm, S, f, P, fun j => hSfP j, fun x w => by
    rw [hdec]; exact Finset.sum_congr rfl (fun j _ => hSP j x w)⟩

end Split


section Conv

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin (d + 1) → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma init_update_castSucc' (x : ∀ i, V i) (j : Fin d) (v : V j.castSucc) :
    Fin.init (Function.update x j.castSucc v) = Function.update (Fin.init x) j v := by
  funext i
  by_cases h : i = j
  · subst h; simp [Fin.init]
  · simp [Fin.init, Function.update_of_ne h, Function.update_of_ne (fun e => h (Fin.castSucc_injective _ e))]

lemma init_update_last' (x : ∀ i, V i) (v : V (Fin.last d)) :
    Fin.init (Function.update x (Fin.last d) v) = Fin.init x := by
  funext i
  simp [Fin.init, Function.update_of_ne (Fin.castSucc_lt_last i).ne]

theorem conv_extra {E : (∀ i : Fin d, V i.castSucc) → V (Fin.last d) → ZMod p} {r : ℕ}
    (hE : ExtraPartitionRankLE p (V := fun i : Fin d => V i.castSucc) E r)
    (F : (∀ i, V i) → ZMod p) (hF : ∀ x, F x = E (Fin.init x) (x (Fin.last d))) :
    PartitionRankLE p F r := by
  obtain ⟨r', hr', A, β, γ, hA, hdec⟩ := hE
  refine ⟨r', hr', fun s => insert (Fin.last d) ((A s).map Fin.castSuccEmb),
    fun s x => β s (Fin.init x) (x (Fin.last d)), fun s x => γ s (Fin.init x), fun s => ?_, fun x => ?_⟩
  · obtain ⟨hAc, hβ, hadd, hγ⟩ := hA s
    have hmemI : ∀ j : Fin d, j.castSucc ∈ insert (Fin.last d) ((A s).map Fin.castSuccEmb) ↔
        j ∈ A s := by
      intro j
      simp [Finset.mem_insert, Finset.mem_map, (Fin.castSucc_lt_last j).ne]
    have hlastI : Fin.last d ∈ insert (Fin.last d) ((A s).map Fin.castSuccEmb) :=
      Finset.mem_insert_self _ _
    refine ⟨⟨_, hlastI⟩, ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hAc
      refine ⟨i.castSucc, ?_⟩
      rw [Finset.mem_compl, hmemI]
      simpa using hi
    · refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
      · have h1 : x (Fin.last d) = y (Fin.last d) := h _ hlastI
        have h2 : ∀ j ∈ A s, Fin.init x j = Fin.init y j := fun j hj => h _ ((hmemI j).2 hj)
        show β s (Fin.init x) (x (Fin.last d)) = β s (Fin.init y) (y (Fin.last d))
        rw [← h1]
        exact (hβ (x (Fin.last d))).1 _ _ h2
      · show β s (Fin.init (Function.update x i (a + b))) ((Function.update x i (a + b)) (Fin.last d)) =
          β s (Fin.init (Function.update x i a)) ((Function.update x i a) (Fin.last d)) +
          β s (Fin.init (Function.update x i b)) ((Function.update x i b) (Fin.last d))
        induction i using Fin.lastCases with
        | last =>
          simp only [init_update_last', Function.update_self]
          exact hadd _ _ _
        | cast j =>
          have hj : j ∈ A s := (hmemI j).1 hi
          have hne : Fin.last d ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
          simp only [init_update_castSucc', Function.update_of_ne hne]
          exact (hβ (x (Fin.last d))).2 j hj (Fin.init x) a b
    · refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
      · have h2 : ∀ j ∈ (A s)ᶜ, Fin.init x j = Fin.init y j := fun j hj => h _ (by
          rw [Finset.mem_compl, hmemI]; exact Finset.mem_compl.1 hj)
        exact hγ.1 _ _ h2
      · show γ s (Fin.init (Function.update x i (a + b))) =
          γ s (Fin.init (Function.update x i a)) + γ s (Fin.init (Function.update x i b))
        induction i using Fin.lastCases with
        | last => exact absurd hlastI (Finset.mem_compl.1 hi)
        | cast j =>
          have hj : j ∈ (A s)ᶜ := by
            rw [Finset.mem_compl] at hi ⊢; rwa [hmemI] at hi
          simp only [init_update_castSucc']
          exact hγ.2 j hj (Fin.init x) a b
  · rw [hF, hdec]

end Conv


section GoodMore

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)] [∀ i, Finite (V i)]

lemma good_congr {ψ : (⨂[ZMod p] i, V i) →ₗ[ZMod p] (⨂[ZMod p] i, V i)}
    {F F' : (∀ i, V i) → ZMod p} (h : ∀ x, F x = F' x) (hF : Good ψ F) : Good ψ F' := by
  intro M hM u
  exact hF M (fun x => (hM x).trans (h x).symm) u

lemma good_sum {ψ : (⨂[ZMod p] i, V i) →ₗ[ZMod p] (⨂[ZMod p] i, V i)} {m : ℕ}
    {F : Fin m → (∀ i, V i) → ZMod p} (hF : ∀ j, IsFormOn p Finset.univ (F j))
    (hG : ∀ j, Good ψ (F j)) : Good ψ (fun x => ∑ j, F j x) := by
  intro M hM u
  have hMsum : M = ∑ j, ofForm (F j) (hF j) := by
    ext x
    rw [hM x]
    simp
  rw [hMsum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero (fun j _ => hG j _ (fun x => rfl) u)

lemma good_mul_compl (ψ : (⨂[ZMod p] i, V i) →ₗ[ZMod p] (⨂[ZMod p] i, V i)) {S : Finset ι}
    {f : (∀ i, V i) → ZMod p} (hf : IsFormOn p S f)
    (hker : ∀ ℓ : ∀ i, V i →ₗ[ZMod p] ZMod p, Good ψ (fun x => f x * ∏ i ∈ Sᶜ, ℓ i (x i)))
    {P : (∀ i, V i) → ZMod p} (hP : IsFormOn p Sᶜ P) :
    Good ψ (fun x => f x * P x) := by
  have := good_expand ψ hf hker Sᶜ subset_rfl P hP (fun _ => 0)
  exact good_congr (fun x => by simp) this

lemma isFormOn_mul_compl {S : Finset ι} {f P : (∀ i, V i) → ZMod p} (hf : IsFormOn p S f)
    (hP : IsFormOn p Sᶜ P) : IsFormOn p Finset.univ (fun x => f x * P x) := by
  have := isFormOn_mul (Finset.disjoint_left.2 (fun i hi hi' => (Finset.mem_compl.1 hi') hi)) hf hP
  rwa [Finset.union_compl] at this

end GoodMore


section Glue

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Type} [AddCommGroup G] {V : Fin (d + 1) → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]

/-- the linearization of `T h` in the raw slots -/
def Phi (T : G → (∀ i, V i) → ZMod p) (hT : ∀ h, IsFormOn p Finset.univ (T h)) (h : G) :
    (⨂[ZMod p] i : Fin d, V i.castSucc) →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p) :=
  PiTensorProduct.lift (ofForm (T h) (hT h)).curryRight

lemma Phi_tprod (T : G → (∀ i, V i) → ZMod p) (hT : ∀ h, IsFormOn p Finset.univ (T h)) (h : G)
    (u : ∀ i : Fin d, V i.castSucc) (w : V (Fin.last d)) :
    Phi T hT h (PiTensorProduct.tprod (ZMod p) u) w = T h (Fin.snoc (α := V) u w) := by
  simp [Phi, MultilinearMap.curryRight_apply]

lemma exists_defect_form (T : G → (∀ i, V i) → ZMod p) (hT : ∀ h, IsFormOn p Finset.univ (T h))
    (a b c : G) (w : V (Fin.last d)) :
    ∃ M : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc) (ZMod p),
      ∀ x, M x = defectForm T a b c (Fin.snoc (α := V) x w) := by
  refine ⟨(LinearMap.applyₗ w).compMultilinearMap
    ((ofForm (T a) (hT a) + ofForm (T b) (hT b) - ofForm (T c) (hT c) -
      ofForm (T (a + b - c)) (hT (a + b - c))).curryRight), fun x => ?_⟩
  simp [defectForm, MultilinearMap.curryRight_apply, sub_eq_add_neg, add_assoc]

lemma lift_defect (T : G → (∀ i, V i) → ZMod p) (hT : ∀ h, IsFormOn p Finset.univ (T h))
    (a b c : G) (w : V (Fin.last d))
    (M : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc) (ZMod p))
    (hM : ∀ x, M x = defectForm T a b c (Fin.snoc (α := V) x w))
    (z : ⨂[ZMod p] i : Fin d, V i.castSucc) :
    PiTensorProduct.lift M z =
      Phi T hT a z w + Phi T hT b z w - Phi T hT c z w - Phi T hT (a + b - c) z w := by
  have : PiTensorProduct.lift M =
      (LinearMap.applyₗ w) ∘ₗ (Phi T hT a + Phi T hT b - Phi T hT c - Phi T hT (a + b - c)) := by
    apply PiTensorProduct.ext
    ext u
    simp [hM, Phi_tprod, defectForm]
  rw [this]
  simp

end Glue


section Kill

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Type} [AddCommGroup G] {V : Fin (d + 1) → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)] [∀ i, Finite (V i)]

lemma defect_kill (T : G → (∀ i, V i) → ZMod p) (hT : ∀ h, IsFormOn p Finset.univ (T h))
    (a b c : G) {m : ℕ} (S : Fin m → Finset (Fin d))
    (f : Fin m → (∀ i : Fin d, V i.castSucc) → ZMod p)
    (P : Fin m → V (Fin.last d) → (∀ i : Fin d, V i.castSucc) → ZMod p)
    (hSfP : ∀ j, (S j).Nonempty ∧ IsFormOn p (S j) (f j) ∧ ∀ w, IsFormOn p (S j)ᶜ (P j w))
    (hdec : ∀ x w, defectForm T a b c (Fin.snoc (α := V) x w) = ∑ j, f j x * P j w x)
    (ψ : (⨂[ZMod p] i : Fin d, V i.castSucc) →ₗ[ZMod p] (⨂[ZMod p] i : Fin d, V i.castSucc))
    (hker : ∀ j (ℓ : ∀ i : Fin d, V i.castSucc →ₗ[ZMod p] ZMod p),
      Good ψ (fun x => f j x * ∏ i ∈ (S j)ᶜ, ℓ i (x i)))
    (u : ⨂[ZMod p] i : Fin d, V i.castSucc) :
    Phi T hT a (ψ u) + Phi T hT b (ψ u) = Phi T hT c (ψ u) + Phi T hT (a + b - c) (ψ u) := by
  ext w
  obtain ⟨M, hM⟩ := exists_defect_form T hT a b c w
  have h1 := lift_defect T hT a b c w M hM (ψ u)
  have h2 : PiTensorProduct.lift M (ψ u) = 0 := by
    have hg := good_sum (ψ := ψ) (F := fun j x => f j x * P j w x)
      (fun j => isFormOn_mul_compl (hSfP j).2.1 ((hSfP j).2.2 w))
      (fun j => good_mul_compl ψ (hSfP j).2.1 (hker j) ((hSfP j).2.2 w))
    exact hg M (fun x => by rw [hM x, hdec]) u
  rw [h1] at h2
  simp only [LinearMap.add_apply]
  linear_combination h2

end Kill


section FiniteTensor

open scoped TensorProduct

lemma finite_tensor {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)] [∀ i, Finite (V i)] :
    Finite (⨂[ZMod p] i, V i) := by
  have hfin : (Set.range (PiTensorProduct.tprod (ZMod p) (s := V))).Finite := Set.finite_range _
  have h : Submodule.span (ZMod p) (Set.range (PiTensorProduct.tprod (ZMod p) (s := V))) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f => exact Submodule.smul_mem _ r (Submodule.subset_span ⟨f, rfl⟩)
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  have : Module.Finite (ZMod p) (⨂[ZMod p] i, V i) := ⟨⟨hfin.toFinset, by simpa using h⟩⟩
  exact Module.finite_of_finite (ZMod p)

end FiniteTensor

section One

variable {p : ℕ} [Fact p.Prime] {V : Fin (1 + 1) → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma conv_one {E : (∀ _ : Fin 1, V (Fin.castSucc 0)) → V (Fin.last 1) → ZMod p} {r : ℕ}
    (hE : ExtraPartitionRankLE p (V := fun _ : Fin 1 => V (Fin.castSucc 0)) E r)
    (F : (∀ i, V i) → ZMod p)
    (hF : ∀ x, F x = E (fun _ => x (Fin.castSucc 0)) (x (Fin.last 1))) :
    PartitionRankLE p F r := by
  obtain ⟨r', hr', A, β, γ, hA, hdec⟩ := hE
  refine ⟨r', hr', fun _ => {Fin.last 1},
    fun s x => β s (fun _ => x (Fin.castSucc 0)) (x (Fin.last 1)),
    fun s x => γ s (fun _ => x (Fin.castSucc 0)), fun s => ?_, fun x => ?_⟩
  · obtain ⟨hAc, hβ, hadd, hγ⟩ := hA s
    have hA0 : A s = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hne
      obtain ⟨j, hj⟩ := hAc
      have : i = j := Subsingleton.elim i j
      exact (Finset.mem_compl.1 hj) (this ▸ hi)
    have hne1 : ∀ i : Fin (1 + 1), i ∈ ({Fin.last 1} : Finset (Fin (1 + 1)))ᶜ → i = Fin.castSucc 0 := by
      intro i hi
      have : i ≠ Fin.last 1 := by simpa using hi
      revert this
      fin_cases i <;> simp [Fin.last]
    refine ⟨⟨_, Finset.mem_singleton_self _⟩, ⟨Fin.castSucc 0, by simp [Fin.last]⟩, ?_, ?_⟩
    · refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
      · have h1 : x (Fin.last 1) = y (Fin.last 1) := h _ (Finset.mem_singleton_self _)
        show β s _ (x _) = β s _ (y _)
        rw [← h1]
        exact (hβ _).1 _ _ (by simp [hA0])
      · have hi' : i = Fin.last 1 := Finset.mem_singleton.1 hi
        subst hi'
        have hne : Fin.castSucc 0 ≠ Fin.last 1 := by simp [Fin.last]
        show β s (fun _ => (Function.update x (Fin.last 1) (a + b)) (Fin.castSucc 0))
            ((Function.update x (Fin.last 1) (a + b)) (Fin.last 1)) =
          β s (fun _ => (Function.update x (Fin.last 1) a) (Fin.castSucc 0))
            ((Function.update x (Fin.last 1) a) (Fin.last 1)) +
          β s (fun _ => (Function.update x (Fin.last 1) b) (Fin.castSucc 0))
            ((Function.update x (Fin.last 1) b) (Fin.last 1))
        simp only [Function.update_self, Function.update_of_ne hne]
        exact hadd _ _ _
    · refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
      · have h1 : x (Fin.castSucc 0) = y (Fin.castSucc 0) := h _ (by simp [Fin.last])
        show γ s _ = γ s _
        rw [h1]
      · have hi' := hne1 i hi
        subst hi'
        show γ s (fun _ => (Function.update x (Fin.castSucc 0) (a + b)) (Fin.castSucc 0)) =
          γ s (fun _ => (Function.update x (Fin.castSucc 0) a) (Fin.castSucc 0)) +
          γ s (fun _ => (Function.update x (Fin.castSucc 0) b) (Fin.castSucc 0))
        simp only [Function.update_self]
        have hfun : ∀ v : V (Fin.castSucc 0), (fun _ : Fin 1 => v) =
            Function.update (fun _ : Fin 1 => (0 : V (Fin.castSucc 0))) 0 v := by
          intro v; funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp
        rw [hfun (a + b), hfun a, hfun b]
        have hAc' : (0 : Fin 1) ∈ (A s)ᶜ := by simp [hA0]
        exact hγ.2 0 hAc' _ a b
  · rw [hF, hdec]

end One

section Main

open scoped TensorProduct

/-- the statement of `chart_exists` for a fixed `p, d` -/
def ChartStmt (p : ℕ) [Fact p.Prime] (d : ℕ) : Prop :=
    ∃ D0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (V : Fin (d + 1) → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (T : G → (∀ i, V i) → ZMod p),
      (∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (T h)) →
      ∀ (E : Finset (G × G × G)) (r : ℕ),
      (∀ q ∈ E, prank p (defectForm T q.1 q.2.1 q.2.2) ≤ r) →
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module (ZMod p) X) (_ : Finite X)
        (tp : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc) X)
        (Φ : G → X →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p))
        (ψd : E → PMF (X →ₗ[ZMod p] X)),
        (∀ h u w, Φ h (tp u) w = T h (Fin.snoc (α := V) u w)) ∧
        (∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ u,
          Φ (q : G × G × G).1 (ψ (tp u)) + Φ (q : G × G × G).2.1 (ψ (tp u)) =
            Φ (q : G × G × G).2.2 (ψ (tp u)) +
              Φ ((q : G × G × G).1 + (q : G × G × G).2.1 - (q : G × G × G).2.2) (ψ (tp u))) ∧
        (∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ h,
          prank p (fun x : (∀ i, V i) =>
            T h x - Φ h (ψ (tp (Fin.init x))) (x (Fin.last d))) ≤ D0 * (1 + r)) ∧
        (∀ m : ℕ, m = 1 ∨ m = 3 → ∀ ρ : PMF (Fin m → ∀ i : Fin d, V i.castSucc),
          ∃ σ : PMF (Fin m → X), ∀ (q : E) (y : Fin m → X),
            (ρ.bind fun x => (ψd q).bind fun ψ => PMF.pure fun s => ψ (tp (x s))) y ≤
              (p : ℝ≥0∞) ^ (D0 * (1 + r)) * σ y)

lemma defect_partition (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) {G : Type} [AddCommGroup G]
    {V : Fin (d + 1) → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)] [∀ i, Fintype (V i)]
    (T : G → (∀ i, V i) → ZMod p) (hT : ∀ h, IsFormOn p Finset.univ (T h)) (a b c : G) {r : ℕ}
    (hr : prank p (defectForm T a b c) ≤ r) : PartitionRankLE p (defectForm T a b c) r := by
  have hform : IsFormOn p Finset.univ (defectForm T a b c) := by
    have := isFormOn_sub (isFormOn_sub (isFormOn_add (hT a) (hT b)) (hT c)) (hT (a + b - c))
    exact this
  have hd2 : 2 ≤ d + 1 := by omega
  have := CFProofs.prank_spec (G := V) hd2 _ hform
  exact this.mono hr

end Main


section Main2

open scoped TensorProduct

theorem chart_ge2_of (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d) (hdp : d < p)
    (hRan : ∀ q, 2 ≤ q → q ≤ d → CommonFactors.CommonFactorsRan p q) :
    ChartStmt p d := by
  have hR : ∀ q, 2 ≤ q → q ≤ d → RestrictedKAP.PIT.RAssertion p q := fun q hq hqd =>
    Bridge.rAssertion_bridge p q (CommonFactors.CommonFactorsRan.rAssertion (hRan q hq hqd))
  obtain ⟨Cd, Cpd, Cm, hI⟩ := simultaneous_interpolation p hp d d hd le_rfl hdp hR
  refine ⟨max Cpd (max (Cm 1) (Cm 3)), ?_⟩
  intro G _ _ _ V _ _ _ T hT E r hE
  have hpart : ∀ q : E, PartitionRankLE p (defectForm T q.1.1 q.1.2.1 q.1.2.2) r := fun q =>
    defect_partition p (by omega) T hT _ _ _ (hE q.1 q.2)
  choose m hm S f P hSfP hdec using fun q : E => split_form (hpart q)
  let eqs : E → FormList p (fun i : Fin d => V i.castSucc) := fun q =>
    { m := m q
      supp := S q
      form := f q
      supp_nonempty := fun j => (hSfP q j).1
      isForm := fun j => (hSfP q j).2.1 }
  obtain ⟨ψd, hψ1, hψ2, hψ3⟩ := hI (fun i : Fin d => V i.castSucc) E eqs r
    (fun q => ⟨hm q, fun k => by
      have := Finset.card_le_univ ((eqs q).supp k)
      simpa using this⟩)
  have hfin : Finite (⨂[ZMod p] i : Fin d, V i.castSucc) := finite_tensor
  refine ⟨⨂[ZMod p] i : Fin d, V i.castSucc, inferInstance, inferInstance, hfin,
    PiTensorProduct.tprod (ZMod p), Phi T hT, ψd, ?_, ?_, ?_, ?_⟩
  · intro h u w
    exact Phi_tprod T hT h u w
  · intro q ψ hψ u
    exact defect_kill T hT q.1.1 q.1.2.1 q.1.2.2 (S q) (f q) (P q) (hSfP q) (hdec q) ψ
      (fun j ℓ => (hψ1 q ψ hψ).1 j ℓ) (PiTensorProduct.tprod (ZMod p) u)
  · intro q ψ hψ h
    obtain ⟨r', hr', hE'⟩ := (hψ2 q ψ hψ) (V (Fin.last d)) ((ofForm (T h) (hT h)).curryRight)
    have := conv_extra (V := V) hE' (fun x : (∀ i, V i) =>
      T h x - Phi T hT h (ψ (PiTensorProduct.tprod (ZMod p) (Fin.init x))) (x (Fin.last d)))
      (fun x => by
        simp [composeChart, Phi, MultilinearMap.curryRight_apply])
    have h2 := Bridge.prank_le_of_PRLE this
    refine h2.trans ?_
    have h3 : r' ≤ Cpd * r := by exact_mod_cast hr'
    exact h3.trans (Nat.mul_le_mul (le_max_left _ _) (by omega))
  · intro m hm ρ
    obtain ⟨σ, hσ⟩ := hψ3 m ρ
    refine ⟨σ, fun q y => (hσ q y).trans ?_⟩
    have hCm : Cm m ≤ max Cpd (max (Cm 1) (Cm 3)) := by
      rcases hm with rfl | rfl <;> simp
    have h1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact mul_le_mul_left (pow_le_pow_right₀ h1 (Nat.mul_le_mul_right _ hCm)) _

-- `chart_ge2` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end Main2


section Main1

open scoped TensorProduct

/-- the unary slot embedding `A → ∏_{i<1} V_i` -/
def emb {V : Fin (1 + 1) → Type} [∀ i, AddCommGroup (V i)] (z : V (Fin.castSucc 0)) :
    ∀ i : Fin 1, V i.castSucc :=
  Function.update (fun i : Fin 1 => (0 : V i.castSucc)) 0 z

lemma emb_apply {V : Fin (1 + 1) → Type} [∀ i, AddCommGroup (V i)] (u : ∀ i : Fin 1, V i.castSucc) :
    emb (V := V) (u 0) = u := by
  funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp [emb]

theorem chart_one (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : ChartStmt p 1 := by
  obtain ⟨Cpd, Cm, hU⟩ := Unary.unary_chart p hp
  refine ⟨max Cpd (max (Cm 1) (Cm 3)), ?_⟩
  intro G _ _ _ V _ _ _ T hT E r hE
  have hpart : ∀ q : E, PartitionRankLE p (defectForm T q.1.1 q.1.2.1 q.1.2.2) r := fun q =>
    defect_partition p (by omega) T hT _ _ _ (hE q.1 q.2)
  choose m hm S f P hSfP hdec using fun q : E => split_form (hpart q)
  have h0S : ∀ q j, (0 : Fin 1) ∈ S q j := fun q j => by
    obtain ⟨i, hi⟩ := (hSfP q j).1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hi
  let ℓ : ∀ q : E, Fin (m q) → V (Fin.castSucc 0) →ₗ[ZMod p] ZMod p := fun q j =>
    { toFun := fun z => f q j (emb z)
      map_add' := fun a b => (hSfP q j).2.1.2 0 (h0S q j) (fun i : Fin 1 => (0 : V i.castSucc)) a b
      map_smul' := fun c a => by
        simpa [emb] using (hSfP q j).2.1.map_update_smul (h0S q j)
          (fun i : Fin 1 => (0 : V i.castSucc)) c a }
  have hℓ : ∀ q j z, ℓ q j z = f q j (emb z) := fun _ _ _ => rfl
  obtain ⟨ψd, hψ1, hψ2, hψ3⟩ := hU (V (Fin.castSucc 0)) E m ℓ r hm
  let tp : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin 1 => V i.castSucc)
      (V (Fin.castSucc 0)) :=
    { toFun := fun u => u 0
      map_update_add' := fun u i a b => by
        obtain rfl : i = 0 := Subsingleton.elim _ _; simp
      map_update_smul' := fun u i c a => by
        obtain rfl : i = 0 := Subsingleton.elim _ _; simp }
  let Φ : G → V (Fin.castSucc 0) →ₗ[ZMod p] (V (Fin.last 1) →ₗ[ZMod p] ZMod p) := fun h =>
    (ofForm (T h) (hT h)).curryRight.toLinearMap (fun i : Fin 1 => 0) 0
  have hΦ : ∀ h z w, Φ h z w = T h (Fin.snoc (α := V) (emb z) w) := by
    intro h z w
    simp [Φ, emb, MultilinearMap.curryRight_apply]
  have hΦtp : ∀ h u w, Φ h (tp u) w = T h (Fin.snoc (α := V) u w) := by
    intro h u w
    show Φ h (u 0) w = _
    rw [hΦ, emb_apply]
  refine ⟨V (Fin.castSucc 0), inferInstance, inferInstance, inferInstance, tp, Φ, ψd, hΦtp, ?_, ?_, ?_⟩
  · intro q ψ hψ u
    ext w
    simp only [LinearMap.add_apply]
    show Φ _ (ψ (u 0)) w + Φ _ (ψ (u 0)) w = Φ _ (ψ (u 0)) w + Φ _ (ψ (u 0)) w
    simp only [hΦ]
    have h0 := hdec q (emb (ψ (u 0))) w
    rw [Finset.sum_eq_zero (fun j _ => by
      rw [← hℓ, hψ1 q ψ hψ j (u 0), zero_mul])] at h0
    simp only [defectForm] at h0
    linear_combination h0
  · intro q ψ hψ h
    obtain ⟨r', hr', hE'⟩ := (hψ2 q ψ hψ) (V (Fin.last 1)) (Φ h)
    have := conv_one (V := V) hE' (fun x : (∀ i, V i) =>
      T h x - Φ h (ψ (tp (Fin.init x))) (x (Fin.last 1)))
      (fun x => by
        show _ = Φ h (x (Fin.castSucc 0)) (x (Fin.last 1)) -
          Φ h (ψ (x (Fin.castSucc 0))) (x (Fin.last 1))
        have hx : T h x = Φ h (x (Fin.castSucc 0)) (x (Fin.last 1)) := by
          rw [hΦ]
          congr 1
          funext i
          induction i using Fin.lastCases with
          | last => rw [Fin.snoc_last]
          | cast j =>
            obtain rfl : j = 0 := Subsingleton.elim _ _
            simp [emb]
        rw [hx]
        rfl)
    have h2 := Bridge.prank_le_of_PRLE this
    refine h2.trans ?_
    have h3 : r' ≤ Cpd * r := by exact_mod_cast hr'
    exact h3.trans (Nat.mul_le_mul (le_max_left _ _) (by omega))
  · intro m' hm' ρ
    obtain ⟨σ, hσ⟩ := hψ3 m' (ρ.bind fun x => PMF.pure (fun s => tp (x s)))
    refine ⟨σ, fun q y => ?_⟩
    have hbind : (ρ.bind fun x => (ψd q).bind fun ψ => PMF.pure fun s => ψ (tp (x s))) =
        (((ρ.bind fun x => PMF.pure (fun s => tp (x s)))).bind
          fun x => (ψd q).bind fun ψ => PMF.pure fun s => ψ (x s)) := by
      rw [PMF.bind_bind]
      congr 1
      funext x
      rw [PMF.pure_bind]
    rw [hbind]
    refine (hσ q y).trans ?_
    have hCm : Cm m' ≤ max Cpd (max (Cm 1) (Cm 3)) := by
      rcases hm' with rfl | rfl <;> simp
    have h1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact mul_le_mul_left (pow_le_pow_right₀ h1 (Nat.mul_le_mul_right _ hCm)) _

end Main1


section Final

theorem chart_exists_proof_of (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 1 ≤ d) (hdp : d < p)
    (hRan : ∀ q, 2 ≤ q → q ≤ d → CommonFactors.CommonFactorsRan p q) :
    ∃ D0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (V : Fin (d + 1) → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (T : G → (∀ i, V i) → ZMod p),
      (∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (T h)) →
      ∀ (E : Finset (G × G × G)) (r : ℕ),
      (∀ q ∈ E, prank p (defectForm T q.1 q.2.1 q.2.2) ≤ r) →
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module (ZMod p) X) (_ : Finite X)
        (tp : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc) X)
        (Φ : G → X →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p))
        (ψd : E → PMF (X →ₗ[ZMod p] X)),
        (∀ h u w, Φ h (tp u) w = T h (Fin.snoc (α := V) u w)) ∧
        (∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ u,
          Φ (q : G × G × G).1 (ψ (tp u)) + Φ (q : G × G × G).2.1 (ψ (tp u)) =
            Φ (q : G × G × G).2.2 (ψ (tp u)) +
              Φ ((q : G × G × G).1 + (q : G × G × G).2.1 - (q : G × G × G).2.2) (ψ (tp u))) ∧
        (∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ h,
          prank p (fun x : (∀ i, V i) =>
            T h x - Φ h (ψ (tp (Fin.init x))) (x (Fin.last d))) ≤ D0 * (1 + r)) ∧
        (∀ m : ℕ, m = 1 ∨ m = 3 → ∀ ρ : PMF (Fin m → ∀ i : Fin d, V i.castSucc),
          ∃ σ : PMF (Fin m → X), ∀ (q : E) (y : Fin m → X),
            (ρ.bind fun x => (ψd q).bind fun ψ => PMF.pure fun s => ψ (tp (x s))) y ≤
              (p : ℝ≥0∞) ^ (D0 * (1 + r)) * σ y) := by
  obtain rfl | hd2 := Nat.eq_or_lt_of_le hd
  · exact chart_one p hp
  · exact chart_ge2_of p hp d hd2 hdp hRan

-- `chart_exists_proof` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.



end Final

end RestrictedKAP.PIT.AffineSteps.Chart
