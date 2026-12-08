module

public import RestrictedAPInverse.Rank.StrongForms
public import RestrictedAPInverse.Rank.NonzeroConn

/-!
# The layer equation ([LukaRank] L443-L464)

On a slab `G_S` (`slab S a`), let `ρ_0, …, ρ_{t-1}` and the side forms `g_u` be multilinear forms on `S`,
`A'` a multilinear form, and `y_0, …, y_{t-1} ∈ G_S` points with `ρ_j(y_i) = δ_{ij}` and `g_u(y_i) = 0`. Assume that the layers
`R_i = {ρ_i ≠ 0, ρ_j = 0 (j > i), g = 0}` are connected (this is the claim that the layers are connected, [LukaRank] L416-L419)
and that `A'` vanishes on the common zero set of the `ρ` and `g` (property **(iii)**). Then
`A'(x) = ∑_i ρ_i(x) A'(y_i)` on `{g = 0}`.

The printed proof rescales the points of a connecting path coordinate by coordinate. Here the same invariance is used in
the equivalent form: `Φ = A' - ∑ ρ_i A'(y_i)` is multilinear, so on `R_i` the ratio `Φ/ρ_i` is invariant under rescaling a
coordinate, and it is constant along each edge (by the induction hypothesis for the difference point); hence it is
constant on the connected set `R_i`, and vanishes at `y_i`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section LayerEq

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- `f` is additive and homogeneous in coordinate `c`. -/
def LinIn (c : ι) (f : (∀ i, G i) → ZMod p) : Prop :=
  (∀ x (u v : G c), f (Function.update x c (u + v)) = f (Function.update x c u) + f (Function.update x c v)) ∧
  (∀ x (s : ZMod p) (u : G c), f (Function.update x c (s • u)) = s * f (Function.update x c u))

lemma LinIn.of_form {S : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p S f) {c : ι} (hc : c ∈ S) :
    LinIn c f :=
  ⟨fun x u v => hf.2 c hc x u v, fun x s u => hf.map_update_smul hc x s u⟩

lemma LinIn.const_mul {c : ι} {f : (∀ i, G i) → ZMod p} (hf : LinIn c f) (k : ZMod p) :
    LinIn c (fun x => k * f x) :=
  ⟨fun x u v => by beta_reduce; rw [hf.1]; ring, fun x s u => by beta_reduce; rw [hf.2]; ring⟩

lemma LinIn.sub {c : ι} {f g : (∀ i, G i) → ZMod p} (hf : LinIn c f) (hg : LinIn c g) :
    LinIn c (fun x => f x - g x) :=
  ⟨fun x u v => by beta_reduce; rw [hf.1, hg.1]; ring, fun x s u => by beta_reduce; rw [hf.2, hg.2]; ring⟩

lemma LinIn.sum {c : ι} {κ : Type*} (s : Finset κ) {F : κ → (∀ i, G i) → ZMod p} (h : ∀ m ∈ s, LinIn c (F m)) :
    LinIn c (fun x => ∑ m ∈ s, F m x) := by
  refine ⟨fun x u v => ?_, fun x r u => ?_⟩
  · beta_reduce
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => (h m hm).1 x u v
  · beta_reduce
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm => (h m hm).2 x r u

lemma LinIn.map_sub {c : ι} {f : (∀ i, G i) → ZMod p} (hf : LinIn c f) (x : ∀ i, G i) (a b : G c) :
    f (Function.update x c (a - b)) = f (Function.update x c a) - f (Function.update x c b) := by
  have h := hf.1 x (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; ring

/-- **`LukaRank.layerEquation`** ([LukaRank] L443-L464), in the form described in the module docstring. The connectedness
of the layers `R_i` is the hypothesis `hconn`; property (iii) is `hiii`. -/
theorem layerEquation (S : Finset ι) (a : ∀ i, G i) {t : ℕ} (ρ : Fin t → (∀ i, G i) → ZMod p)
    (hρ : ∀ i, IsFormOn p S (ρ i)) {κ : Type*} (g : κ → (∀ i, G i) → ZMod p) (hg : ∀ u, ∃ I' ⊆ S, IsFormOn p I' (g u))
    (A' : (∀ i, G i) → ZMod p) (hA' : IsFormOn p Finset.univ A') (y : Fin t → ∀ i, G i)
    (hy0 : ∀ i, y i ∈ slab S a) (hy1 : ∀ i j, ρ j (y i) = if j = i then 1 else 0) (hy2 : ∀ i u, g u (y i) = 0)
    (hconn : ∀ i : Fin t, ∃ D, IsConnDiamLE
      {x | x ∈ slab S a ∧ (∀ u, g u x = 0) ∧ (∀ j, i < j → ρ j x = 0) ∧ ρ i x ≠ 0} D)
    (hiii : ∀ x ∈ slab S a, (∀ u, g u x = 0) → (∀ i, ρ i x = 0) → A' x = 0)
    {x : ∀ i, G i} (hx : x ∈ slab S a) (hgx : ∀ u, g u x = 0) :
    A' x = ∑ i, ρ i x * A' (y i) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- `Φ = A' - ∑ ρ_i A'(y_i)`
  set Φ : (∀ i, G i) → ZMod p := fun z => A' z - ∑ i, ρ i z * A' (y i) with hΦ
  have hΦlin : ∀ c ∈ S, LinIn c Φ := by
    intro c hc
    refine LinIn.sub (LinIn.of_form hA' (Finset.mem_univ c)) (LinIn.sum _ fun i _ => ?_)
    have := (LinIn.of_form (hρ i) hc).const_mul (A' (y i))
    simpa [mul_comm] using this
  -- the induction on the number of free `ρ`'s
  have key : ∀ n : ℕ, n ≤ t → ∀ z ∈ slab S a, (∀ u, g u z = 0) → (∀ j : Fin t, n ≤ j.val → ρ j z = 0) →
      Φ z = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ z hz hgz hρz
      have h0 : A' z = 0 := hiii z hz hgz fun i => hρz i (Nat.zero_le _)
      simp [hΦ, h0, hρz _ (Nat.zero_le _)]
    | succ n ih =>
      intro hn z hz hgz hρz
      have hnt : n < t := hn
      set i : Fin t := ⟨n, hnt⟩ with hi
      by_cases hzi : ρ i z = 0
      · refine ih (Nat.le_of_succ_le hn) z hz hgz fun j hj => ?_
        rcases Nat.eq_or_lt_of_le hj with h | h
        · have : j = i := Fin.ext h.symm
          rw [this]; exact hzi
        · exact hρz j h
      · -- the layer `R_i`
        obtain ⟨D, hD⟩ := hconn i
        set R : Set (∀ i, G i) := {x | x ∈ slab S a ∧ (∀ u, g u x = 0) ∧ (∀ j, i < j → ρ j x = 0) ∧ ρ i x ≠ 0}
          with hR
        have hzR : z ∈ R := ⟨hz, hgz, fun j hj => hρz j (by simpa [hi, Fin.lt_def] using hj), hzi⟩
        have hyR : y i ∈ R := by
          refine ⟨hy0 i, hy2 i, fun j hj => ?_, ?_⟩
          · rw [hy1]; exact if_neg (ne_of_gt hj)
          · rw [hy1]; simp
        -- the edge lemma: the ratio `Φ/ρ_i` is constant along edges of `R`
        have edge : ∀ z₁ ∈ R, ∀ z₂ ∈ R, (z₁ = z₂ ∨ ∃ c, ∀ j, j ≠ c → z₁ j = z₂ j) →
            Φ z₁ / ρ i z₁ = Φ z₂ / ρ i z₂ := by
          intro z₁ hz₁ z₂ hz₂ hadj
          obtain ⟨hz₁s, hg₁, hρ₁, hne₁⟩ := hz₁
          obtain ⟨hz₂s, hg₂, hρ₂, hne₂⟩ := hz₂
          rcases hadj with rfl | ⟨c, hc⟩
          · rfl
          by_cases hcz : z₁ c = z₂ c
          · have : z₁ = z₂ := funext fun j => by
              by_cases hj : j = c
              · rw [hj]; exact hcz
              · exact hc j hj
            rw [this]
          have hcS : c ∈ S := by
            by_contra hcS
            exact hcz (by rw [mem_slab.1 hz₁s c hcS, mem_slab.1 hz₂s c hcS])
          have h₁ : z₁ = Function.update z₁ c (z₁ c) := (Function.update_eq_self c z₁).symm
          have h₂ : z₂ = Function.update z₁ c (z₂ c) := by
            funext j
            by_cases hj : j = c
            · subst hj; simp
            · rw [Function.update_of_ne hj]; exact (hc j hj).symm
          set s : ZMod p := ρ i z₁ / ρ i z₂ with hs
          have hs0 : s ≠ 0 := div_ne_zero hne₁ hne₂
          set z₃ : ∀ i, G i := Function.update z₂ c (s • z₂ c) with hz₃
          have hz₃s : z₃ ∈ slab S a := update_mem_slab hz₂s hcS _
          have hscale : ∀ f : (∀ i, G i) → ZMod p, LinIn c f → f z₃ = s * f z₂ := by
            intro f hf
            have := hf.2 z₂ s (z₂ c)
            rw [Function.update_eq_self] at this
            exact this
          have hg₃ : ∀ u, g u z₃ = 0 := fun u => by
            obtain ⟨I', hI'S, hf⟩ := hg u
            by_cases hcI : c ∈ I'
            · rw [hscale _ (LinIn.of_form hf hcI), hg₂ u, mul_zero]
            · rw [hz₃, isFormOn_update_notMem hf hcI, hg₂ u]
          have hρ₃ : ∀ j, ρ j z₃ = s * ρ j z₂ := fun j => hscale _ (LinIn.of_form (hρ j) hcS)
          have hρ₃i : ρ i z₃ = ρ i z₁ := by
            rw [hρ₃, hs]; field_simp
          have hρ₃j : ∀ j, i < j → ρ j z₃ = 0 := fun j hj => by rw [hρ₃, hρ₂ j hj, mul_zero]
          have hΦ₃ : Φ z₃ = s * Φ z₂ := hscale _ (hΦlin c hcS)
          -- the difference point
          set d : ∀ i, G i := Function.update z₁ c (z₁ c - s • z₂ c) with hd
          have hz₃' : z₃ = Function.update z₁ c (s • z₂ c) := by
            funext j
            by_cases hj : j = c
            · subst hj; simp [hz₃]
            · rw [hz₃, Function.update_of_ne hj, Function.update_of_ne hj]; exact (hc j hj).symm
          have hds : d ∈ slab S a := update_mem_slab hz₁s hcS _
          have hdsub : ∀ f : (∀ i, G i) → ZMod p, LinIn c f → f d = f z₁ - f z₃ := by
            intro f hf
            rw [hd, hf.map_sub, ← h₁, ← hz₃']
          have hgd : ∀ u, g u d = 0 := fun u => by
            obtain ⟨I', hI'S, hf⟩ := hg u
            by_cases hcI : c ∈ I'
            · rw [hdsub _ (LinIn.of_form hf hcI), hg₁ u, hg₃ u, sub_zero]
            · rw [hd, isFormOn_update_notMem hf hcI, hg₁ u]
          have hρd : ∀ j : Fin t, n ≤ j.val → ρ j d = 0 := by
            intro j hj
            rw [hdsub _ (LinIn.of_form (hρ j) hcS)]
            rcases Nat.eq_or_lt_of_le hj with h | h
            · have : j = i := Fin.ext h.symm
              rw [this, hρ₃i, sub_self]
            · have hij : i < j := by simpa [hi, Fin.lt_def] using h
              rw [hρ₁ j hij, hρ₃j j hij, sub_self]
          have hΦd : Φ d = 0 := ih (Nat.le_of_succ_le hn) d hds hgd hρd
          rw [hdsub _ (hΦlin c hcS)] at hΦd
          have hΦeq : Φ z₁ = Φ z₃ := sub_eq_zero.1 hΦd
          rw [hΦeq, hρ₃i.symm, hΦ₃, hρ₃, div_eq_div_iff (by rw [← hρ₃]; rwa [hρ₃i]) hne₂]
          ring
        -- transport along the path
        have path : ∀ n' : ℕ, ∀ z' : (∀ i, G i), NearIn R n' z z' → Φ z / ρ i z = Φ z' / ρ i z' := by
          intro n'
          induction n' with
          | zero =>
            intro z' h
            rw [h.1]
          | succ n' ih' =>
            intro z' ⟨w, hw, hws⟩
            rw [ih' w hw]
            exact edge w hws.1 z' hws.2.1 hws.2.2
        have hpath := path D (y i) (hD z hzR (y i) hyR)
        have hΦy : Φ (y i) = 0 := by
          simp only [hΦ]
          rw [Finset.sum_eq_single i]
          · rw [hy1]; simp
          · intro j _ hji
            rw [hy1]; simp [hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hΦy, zero_div] at hpath
        have := div_eq_zero_iff.1 hpath
        exact this.resolve_right hzi
  have := key t le_rfl x hx hgx fun j hj => absurd j.2 (by omega)
  simpa [hΦ, sub_eq_zero] using this

end LayerEq

end RestrictedAPInverse.Rank
