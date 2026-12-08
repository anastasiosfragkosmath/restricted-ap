module

public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Multilinear.Character
public import Mathlib.Data.Finset.Pi

/-!
# [LukaRank] infrastructure: forms, slabs, single-coordinate moves
Common tools for `RestrictedAPInverse.Rank`:

* closure of `IsFormOn` under sums, scalar multiples and slicing a coordinate;
* `slab J a`: the points of `G_ι` that agree with `a` outside `J`. It stands for the sub-product `G_J` of [LukaRank]
  (`G_{[k]}` with `[k] = J`), so that the induction of `nonzeroConn` never changes the index type; `sum_slab_split`
  peels off one coordinate;
* `NearIn S n x y`: `y` is reached from `x` by at most `n` moves that change one coordinate each, all points in `S`
  ([LukaRank] L270-L272: the graph `𝒢` on `G_{[k]}` with edges between points that differ in exactly one coordinate,
  and the induced graph `𝒢[S]`); `IsConnDiamLE S D` says that any two points of `S` are joined by such a path of
  length at most `D` (`S` is connected of diameter at most `D`, in the form that does not require `S ≠ ∅`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace RestrictedAPInverse.Rank

section Forms

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

lemma isFormOn_zero (I : Finset ι) : IsFormOn p I (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩

lemma isFormOn_add {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (hg : IsFormOn p I g) :
    IsFormOn p I (fun x => f x + g x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h, hg.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi, hg.2 i hi]; ring⟩

lemma isFormOn_neg {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    IsFormOn p I (fun x => - f x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h], fun i hi x a b => by beta_reduce; rw [hf.2 i hi]; ring⟩

lemma isFormOn_const_mul {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (c : ZMod p) :
    IsFormOn p I (fun x => c * f x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h], fun i hi x a b => by beta_reduce; rw [hf.2 i hi]; ring⟩

lemma isFormOn_sub {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (hg : IsFormOn p I g) :
    IsFormOn p I (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using isFormOn_add hf (isFormOn_neg hg)

lemma isFormOn_sum {κ : Type*} {I : Finset ι} (s : Finset κ) (F : κ → (∀ i, G i) → ZMod p)
    (h : ∀ m ∈ s, IsFormOn p I (F m)) : IsFormOn p I (fun x => ∑ m ∈ s, F m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFormOn_zero I
  | insert m s hm ih =>
    have := isFormOn_add (h m (mem_insert_self m s)) (ih fun m' hm' => h m' (mem_insert_of_mem hm'))
    simpa [Finset.sum_insert hm] using this

/-- Slicing: fixing the coordinate `j` of a form on `I` gives a form on `I.erase j`. -/
lemma isFormOn_slice {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (j : ι) (t : G j) :
    IsFormOn p (I.erase j) (fun x => f (Function.update x j t)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact h i (Finset.mem_erase.2 ⟨hij, hi⟩)
  · have hij : i ≠ j := (Finset.mem_erase.1 hi).1
    have hiI : i ∈ I := (Finset.mem_erase.1 hi).2
    show f (Function.update (Function.update x i (a + b)) j t) =
      f (Function.update (Function.update x i a) j t) + f (Function.update (Function.update x i b) j t)
    rw [Function.update_comm hij, Function.update_comm hij, Function.update_comm hij]
    exact hf.2 i hiI _ a b

/-- A form on `I` is additive in every coordinate of `I` (restated). -/
lemma isFormOn_additive {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {j : ι} (hj : j ∈ I)
    (x : ∀ i, G i) (a b : G j) :
    f (Function.update x j (a + b)) = f (Function.update x j a) + f (Function.update x j b) :=
  hf.2 j hj x a b

/-- A form on `I` is unchanged when a coordinate outside `I` is changed. -/
lemma isFormOn_update_notMem {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {j : ι}
    (hj : j ∉ I) (x : ∀ i, G i) (a : G j) : f (Function.update x j a) = f x :=
  hf.1 _ _ fun i hi => by
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [Function.update_of_ne this]

end Forms

section Slab

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)]

/-- The points of `G_ι` that agree with `a` outside `J`; it plays the role of the sub-product `G_J`. -/
def slab (J : Finset ι) (a : ∀ i, G i) : Finset (∀ i, G i) :=
  Fintype.piFinset fun i => if i ∈ J then Finset.univ else {a i}

lemma mem_slab {J : Finset ι} {a x : ∀ i, G i} : x ∈ slab J a ↔ ∀ i, i ∉ J → x i = a i := by
  unfold slab
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ J <;> simp [h]

lemma slab_univ (a : ∀ i, G i) : slab Finset.univ a = Finset.univ := by
  ext x; simp [mem_slab]

lemma self_mem_slab (J : Finset ι) (a : ∀ i, G i) : a ∈ slab J a := mem_slab.2 fun _ _ => rfl

lemma slab_nonempty (J : Finset ι) (a : ∀ i, G i) : (slab J a).Nonempty := ⟨a, self_mem_slab J a⟩

lemma update_mem_slab {J : Finset ι} {a : ∀ i, G i} {x : ∀ i, G i} (hx : x ∈ slab J a) {j : ι} (hj : j ∈ J)
    (t : G j) : Function.update x j t ∈ slab J a := by
  rw [mem_slab] at hx ⊢
  intro i hi
  have : i ≠ j := fun h => hi (h ▸ hj)
  rw [Function.update_of_ne this]; exact hx i hi

/-- Coordinate `j ∈ J` splits off: `slab J a ≃ slab (J∖{j}) a × G_j`, `(x', t) ↦ x'[j := t]`. -/
lemma sum_slab_split {M : Type*} [AddCommMonoid M] {J : Finset ι} (a : ∀ i, G i) {j : ι} (hj : j ∈ J)
    (f : (∀ i, G i) → M) :
    ∑ x ∈ slab J a, f x = ∑ x' ∈ slab (J.erase j) a, ∑ t : G j, f (Function.update x' j t) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun z => Function.update z.1 j z.2) (fun x => (Function.update x j (a j), x j))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x', t⟩ hx
    simp only [Finset.mem_product, mem_slab, Finset.mem_univ, and_true] at hx ⊢
    intro i hi
    by_cases hij : i = j
    · exact absurd (hij ▸ hj) hi
    · rw [Function.update_of_ne hij]; exact hx i (fun h => hi (Finset.mem_of_mem_erase h))
  · intro x hx
    simp only [Finset.mem_product, mem_slab, Finset.mem_univ, and_true] at hx ⊢
    intro i hi
    by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne hij]
      exact hx i (fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩))
  · rintro ⟨x', t⟩ hx
    simp only [Finset.mem_product, mem_slab, Finset.mem_univ, and_true] at hx
    have hxj : x' j = a j := hx j (by simp)
    ext1
    · simp only [Function.update_idem]
      funext i
      by_cases hij : i = j
      · subst hij; simp [hxj]
      · simp [Function.update_of_ne hij]
    · simp
  · intro x hx
    simp
  · intro z hz
    rfl

lemma card_slab_split {J : Finset ι} (a : ∀ i, G i) {j : ι} (hj : j ∈ J) :
    (slab J a).card = (slab (J.erase j) a).card * Fintype.card (G j) := by
  have := sum_slab_split (M := ℕ) a hj (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at this
  exact this

end Slab

section Bias

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- Orthogonality along one coordinate: if `α'` ignores coordinate `j` and `β` is additive in it, then
`∑_t e_p(α' + β)` is `|G_j| e_p(α'(x))` when `β(x[j := ·]) ≡ 0` and `0` otherwise. -/
lemma sum_ep_update (j : ι) (α' β : (∀ i, G i) → ZMod p) (hα' : ∀ x a, α' (Function.update x j a) = α' x)
    (hβ : ∀ x a b, β (Function.update x j (a + b)) = β (Function.update x j a) + β (Function.update x j b))
    (x : ∀ i, G i) :
    ∑ t : G j, ep p (α' (Function.update x j t) + β (Function.update x j t)) =
      ep p (α' x) * (if ∀ t, β (Function.update x j t) = 0 then (Fintype.card (G j) : ℂ) else 0) := by
  classical
  let ℓ : G j →+ ZMod p := AddMonoidHom.mk' (fun t => β (Function.update x j t)) (fun a b => hβ x a b)
  have h1 : ∑ t : G j, ep p (α' (Function.update x j t) + β (Function.update x j t)) =
      ep p (α' x) * ∑ t : G j, ep p (ℓ t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hα', ep_add]
    rfl
  have h2 := expect_ep_addMonoidHom ℓ
  have hcard : (Fintype.card (G j) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : ∑ t : G j, ep p (ℓ t) = (Fintype.card (G j) : ℂ) * 𝔼 t, ep p (ℓ t) := by
    rw [Fintype.expect_eq_sum_div_card]; field_simp
  rw [h1, h3, h2]
  have : (ℓ = 0) ↔ ∀ t, β (Function.update x j t) = 0 := by
    constructor
    · intro h t; exact congrArg (fun f => f t) h
    · intro h; ext t; exact h t
  by_cases hz : ∀ t, β (Function.update x j t) = 0
  · simp [this.2 hz, hz]
  · have : ¬ ℓ = 0 := fun h => hz (this.1 h)
    simp [this, hz]

end Bias

section Near

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*}

/-- One move: stay, or change a single coordinate; both ends in `S`. -/
def CoordStep (S : Set (∀ i, G i)) (x y : ∀ i, G i) : Prop :=
  x ∈ S ∧ y ∈ S ∧ (x = y ∨ ∃ i, ∀ j, j ≠ i → x j = y j)

/-- `y` is reached from `x` by at most `n` single-coordinate moves through points of `S`: a path of length at most
`n` in the graph `𝒢[S]` of [LukaRank] L270-L272 (`𝒢` has an edge between points that differ in exactly one
coordinate; "stay" is allowed, so the length is "at most `n`"). -/
def NearIn (S : Set (∀ i, G i)) : ℕ → (∀ i, G i) → (∀ i, G i) → Prop
  | 0, x, y => x = y ∧ x ∈ S
  | n + 1, x, y => ∃ z, NearIn S n x z ∧ CoordStep S z y

/-- [LukaRank] L270-L272: any two points of `S` are joined by a path of length at most `D` inside `S`, i.e. `S` is
connected of diameter at most `D` (an empty `S` satisfies this vacuously). -/
def IsConnDiamLE (S : Set (∀ i, G i)) (D : ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, NearIn S D x y

variable {S T : Set (∀ i, G i)}

lemma NearIn.left_mem : ∀ {n : ℕ} {x y : ∀ i, G i}, NearIn S n x y → x ∈ S
  | 0, _, _, h => h.1 ▸ h.2
  | n + 1, _, _, ⟨_, h, _⟩ => NearIn.left_mem h

lemma NearIn.right_mem : ∀ {n : ℕ} {x y : ∀ i, G i}, NearIn S n x y → y ∈ S
  | 0, _, _, h => h.1 ▸ h.2
  | _ + 1, _, _, ⟨_, _, h⟩ => h.2.1

lemma NearIn.refl {x : ∀ i, G i} (hx : x ∈ S) (n : ℕ) : NearIn S n x x := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih => exact ⟨x, ih, hx, hx, Or.inl rfl⟩

lemma NearIn.of_step {x y : ∀ i, G i} (h : CoordStep S x y) : NearIn S 1 x y :=
  ⟨x, NearIn.refl h.1 0, h⟩

lemma NearIn.of_adj {x y : ∀ i, G i} (hx : x ∈ S) (hy : y ∈ S) (i : ι) (h : ∀ j, j ≠ i → x j = y j) :
    NearIn S 1 x y :=
  NearIn.of_step ⟨hx, hy, Or.inr ⟨i, h⟩⟩

lemma NearIn.trans : ∀ {n m : ℕ} {x y z : ∀ i, G i}, NearIn S n x y → NearIn S m y z → NearIn S (n + m) x z
  | n, 0, x, y, z, h1, h2 => by
    obtain ⟨rfl, _⟩ := h2
    simpa using h1
  | n, m + 1, x, y, z, h1, ⟨w, hw, hs⟩ => ⟨w, NearIn.trans h1 hw, hs⟩

lemma NearIn.mono_len : ∀ {n m : ℕ} {x y : ∀ i, G i}, NearIn S n x y → n ≤ m → NearIn S m x y := by
  intro n m x y h hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  simpa using h.trans (NearIn.refl h.right_mem k)

lemma NearIn.mono_set : ∀ {n : ℕ} {x y : ∀ i, G i}, NearIn S n x y → S ⊆ T → NearIn T n x y
  | 0, _, _, h, hST => ⟨h.1, hST h.2⟩
  | n + 1, _, _, ⟨z, h, hs⟩, hST => ⟨z, NearIn.mono_set h hST, hST hs.1, hST hs.2.1, hs.2.2⟩

lemma IsConnDiamLE.mono_len {D D' : ℕ} (h : IsConnDiamLE S D) (hD : D ≤ D') : IsConnDiamLE S D' :=
  fun x hx y hy => (h x hx y hy).mono_len hD

lemma NearIn.symm : ∀ {n : ℕ} {x y : ∀ i, G i}, NearIn S n x y → NearIn S n y x := by
  intro n
  induction n with
  | zero => intro x y h; exact ⟨h.1.symm, h.1 ▸ h.2⟩
  | succ n ih =>
    intro x y ⟨z, hz, hs⟩
    have h1 : NearIn S 1 y z := NearIn.of_step ⟨hs.2.1, hs.1, by
      rcases hs.2.2 with h | ⟨i, hi⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, fun j hj => (hi j hj).symm⟩⟩
    have := h1.trans (ih hz)
    rwa [add_comm] at this

end Near

end RestrictedAPInverse.Rank
