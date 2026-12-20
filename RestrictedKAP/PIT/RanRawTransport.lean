module

public import RestrictedKAP.PIT.RanRawLedger

/-!
# Transport of the ledger-form relative capture from arity `q` to a support of size `q`

`supCap_of_lCap`: if the ledger-form relative capture `LCap p q L ω (K q)` holds at every arity
`2 ≤ q < d`, then the ledger-form relative capture on proper supports `SupCap p d L ω K` holds
at arity `d`.  The proof reindexes the slots of a support `I ⊊ [d]`, `|I| = q`, by `Fin q`
(restriction `res` and extension by zero `ext` of the arguments), and transports forms,
partition ranks, ideals, slopes and unary independence.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Raw
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.High
  RestrictedKAP.PIT.RanSteps.Ledger RestrictedAPInverse Module

section Basic

variable {p : ℕ} {d q : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
  (e : Fin q ↪ Fin d)

/-- Restriction of the arguments to the slots `e k`. -/
def res (x : ∀ i, G i) : ∀ k, G (e k) := fun k => x (e k)

open Classical in
/-- Extension by zero of the arguments outside the slots `e k`. -/
def ext (y : ∀ k, G (e k)) : ∀ i, G i := fun i =>
  if h : ∃ k, e k = i then cast (congrArg G h.choose_spec) (y h.choose) else 0

theorem ext_apply (y : ∀ k, G (e k)) (k : Fin q) : ext e y (e k) = y k := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  have key : ∀ (k' : Fin q) (hk : e k' = e k), cast (congrArg G hk) (y k') = y k := by
    intro k' hk
    obtain rfl := e.injective hk
    rfl
  unfold ext
  rw [dif_pos h]
  exact key h.choose h.choose_spec

theorem ext_of_not (y : ∀ k, G (e k)) (i : Fin d) (h : ¬ ∃ k, e k = i) : ext e y i = 0 := by
  unfold ext
  rw [dif_neg h]

theorem res_ext (y : ∀ k, G (e k)) : res e (ext e y) = y :=
  funext fun k => ext_apply e y k

theorem ext_update (y : ∀ k, G (e k)) (k : Fin q) (a : G (e k)) :
    ext e (Function.update y k a) = Function.update (ext e y) (e k) a := by
  funext i
  by_cases h : ∃ k', e k' = i
  · obtain ⟨k', rfl⟩ := h
    rw [ext_apply]
    by_cases hk : k' = k
    · subst hk; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne (fun h => hk (e.injective h)),
        ext_apply]
  · rw [ext_of_not e _ i h, Function.update_of_ne (fun hi => h ⟨k, hi.symm⟩), ext_of_not e _ i h]

theorem res_update (x : ∀ i, G i) (k : Fin q) (a : G (e k)) :
    res e (Function.update x (e k) a) = Function.update (res e x) k a := by
  funext k'
  by_cases hk : k' = k
  · subst hk; simp [res]
  · rw [Function.update_of_ne hk]
    unfold res
    rw [Function.update_of_ne (fun h => hk (e.injective h))]

/-- The preimage of a set of slots. -/
def pre (S : Finset (Fin d)) : Finset (Fin q) := Finset.univ.filter fun k => e k ∈ S

theorem map_pre {S : Finset (Fin d)} (hS : S ⊆ Finset.univ.map e) : (pre e S).map e = S := by
  ext i
  simp only [Finset.mem_map, pre, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (hS hi)
    exact ⟨k, hi, rfl⟩

theorem pre_map (S' : Finset (Fin q)) : pre e (S'.map e) = S' := by
  ext k
  simp [pre]

/-- Push a function of the `q` slots forward to the `d` slots. -/
def push (g : (∀ k, G (e k)) → ZMod p) : (∀ i, G i) → ZMod p := fun x => g (res e x)

/-- Pull a function of the `d` slots back to the `q` slots. -/
def pull (f : (∀ i, G i) → ZMod p) : (∀ k, G (e k)) → ZMod p := fun y => f (ext e y)

theorem pull_push (g : (∀ k, G (e k)) → ZMod p) : pull e (push e g) = g := by
  funext y
  simp [pull, push, res_ext]

theorem isFormOn_push {S' : Finset (Fin q)} {g : (∀ k, G (e k)) → ZMod p}
    (hg : IsFormOn p S' g) : IsFormOn p (S'.map e) (push e g) := by
  refine ⟨fun x y h => hg.1 _ _ fun k hk => h (e k) (Finset.mem_map_of_mem e hk), ?_⟩
  intro i hi x a b
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
  unfold push
  rw [res_update, res_update, res_update]
  exact hg.2 k hk _ a b

theorem isFormOn_pull {S' : Finset (Fin q)} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p (S'.map e) f) : IsFormOn p S' (pull e f) := by
  refine ⟨fun y y' h => hf.1 _ _ fun i hi => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    rw [ext_apply, ext_apply, h k hk]
  · intro k hk y a b
    unfold pull
    rw [ext_update, ext_update, ext_update]
    exact hf.2 (e k) (Finset.mem_map_of_mem e hk) _ a b

theorem push_pull {S' : Finset (Fin q)} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p (S'.map e) f) : push e (pull e f) = f := by
  funext x
  refine hf.1 _ _ fun i hi => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
  rw [ext_apply]
  rfl

theorem partitionRankOnLE_push {I' : Finset (Fin q)} {E : (∀ k, G (e k)) → ZMod p} {k : ℕ}
    (h : PartitionRankOnLE p I' E k) : PartitionRankOnLE p (I'.map e) (push e E) k := by
  obtain ⟨r', hr', S, β, γ, hS, hE⟩ := h
  refine ⟨r', hr', fun j => (S j).map e, fun j => push e (β j), fun j => push e (γ j),
    fun j => ⟨(hS j).1.map, Finset.map_ssubset_map.2 (hS j).2.1, isFormOn_push e (hS j).2.2.1, ?_⟩,
    fun x => hE _⟩
  rw [← Finset.map_sdiff]
  exact isFormOn_push e (hS j).2.2.2

theorem partitionRankOnLE_pull {I' : Finset (Fin q)} {E : (∀ i, G i) → ZMod p} {k : ℕ}
    (h : PartitionRankOnLE p (I'.map e) E k) : PartitionRankOnLE p I' (pull e E) k := by
  obtain ⟨r', hr', S, β, γ, hS, hE⟩ := h
  have hSm : ∀ j, (pre e (S j)).map e = S j := fun j =>
    map_pre e ((hS j).2.1.subset.trans (Finset.map_subset_map.2 (Finset.subset_univ _)))
  refine ⟨r', hr', fun j => pre e (S j), fun j => pull e (β j), fun j => pull e (γ j),
    fun j => ⟨?_, ?_, ?_, ?_⟩, fun y => hE _⟩
  · have := (hS j).1
    rw [← hSm j] at this
    exact Finset.map_nonempty.1 this
  · have := (hS j).2.1
    rw [← hSm j] at this
    exact Finset.map_ssubset_map.1 this
  · have := (hS j).2.2.1
    rw [← hSm j] at this
    exact isFormOn_pull e this
  · have := (hS j).2.2.2
    rw [← hSm j, ← Finset.map_sdiff] at this
    exact isFormOn_pull e this

/-- Push a set of generators forward. -/
def pushS (S : Set (Finset (Fin q) × ((∀ k, G (e k)) → ZMod p))) :
    Set (Finset (Fin d) × ((∀ i, G i) → ZMod p)) :=
  (fun g => (g.1.map e, push e g.2)) '' S

/-- Pull a set of generators back. -/
def pullS (S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))) :
    Set (Finset (Fin q) × ((∀ k, G (e k)) → ZMod p)) :=
  (fun g => (pre e g.1, pull e g.2)) '' S

theorem push_mem_idl {S : Set (Finset (Fin q) × ((∀ k, G (e k)) → ZMod p))}
    {K' : Finset (Fin q)} {f : (∀ k, G (e k)) → ZMod p} (h : f ∈ idl p S K') :
    push e f ∈ idl p (pushS e S) (K'.map e) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, hgK, ψ, hψ, rfl⟩ := hf
    refine Submodule.subset_span ⟨(g.1.map e, push e g.2), ⟨g, hg, rfl⟩,
      Finset.map_subset_map.2 hgK, push e ψ, ?_, rfl⟩
    rw [← Finset.map_sdiff]
    exact isFormOn_push e hψ
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
  | smul c f _ ih => exact Submodule.smul_mem _ c ih

theorem pull_mem_idl {S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))}
    {K' : Finset (Fin q)} {f : (∀ i, G i) → ZMod p} (h : f ∈ idl p S (K'.map e)) :
    pull e f ∈ idl p (pullS e S) K' := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, hgK, ψ, hψ, rfl⟩ := hf
    have hm : (pre e g.1).map e = g.1 :=
      map_pre e (hgK.trans (Finset.map_subset_map.2 (Finset.subset_univ _)))
    refine Submodule.subset_span ⟨(pre e g.1, pull e g.2), ⟨g, hg, rfl⟩, ?_, pull e ψ, ?_, rfl⟩
    · rw [← hm] at hgK
      exact Finset.map_subset_map.1 hgK
    · rw [← hm, ← Finset.map_sdiff] at hψ
      exact isFormOn_pull e hψ
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
  | smul c f _ ih => exact Submodule.smul_mem _ c ih

/-- Membership in the ideal of a set of generators contained in a sublist gives `InIdealOn` for
that sublist. -/
theorem inIdealOn_of_mem' {S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))}
    {I : Finset (Fin d)} {m : ℕ} {J : Fin m → Finset (Fin d)}
    {φ : Fin m → (∀ i, G i) → ZMod p} {s : Finset (Fin m)}
    (hS : ∀ g ∈ S, ∃ j ∈ s, g = (J j, φ j)) {α : (∀ i, G i) → ZMod p}
    (h : α ∈ idl p S I) : InIdealOn p I s J φ α := by
  classical
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, hgI, ψ, hψ, rfl⟩ := hf
    obtain ⟨j₀, hj₀, rfl⟩ := hS g hg
    refine ⟨fun j x => if j = j₀ then ψ x else 0, fun j _ => ?_, fun x => ?_⟩
    · by_cases h : j = j₀
      · subst h; simpa using hψ
      · simpa [h] using isFormOn_zero (p := p) (G := G) (I \ J j)
    · simp [hj₀]
  | zero => exact ⟨fun _ _ => 0, fun j _ => isFormOn_zero _, fun x => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨ψ₁, h₁, e₁⟩ := ihf
    obtain ⟨ψ₂, h₂, e₂⟩ := ihg
    exact ⟨fun j x => ψ₁ j x + ψ₂ j x, fun j hj => isFormOn_add (h₁ j hj) (h₂ j hj), fun x => by
      simp [e₁ x, e₂ x, mul_add, Finset.sum_add_distrib]⟩
  | smul c f _ ih =>
    obtain ⟨ψ, h₁, e₁⟩ := ih
    exact ⟨fun j x => c * ψ j x, fun j hj => isFormOn_smul c (h₁ j hj), fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, e₁ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring⟩

end Basic

section Main

variable {p : ℕ} [Fact p.Prime] {d q : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem sum_extend {m' m : ℕ} {ι : Fin m' → Fin m} (hι : Function.Injective ι)
    (c' : Fin m' → ZMod p) (F : Fin m → ZMod p) :
    ∑ j, Function.extend ι c' 0 j * F j = ∑ k, c' k * F (ι k) :=
  (Fintype.sum_of_injective ι hι (fun k => c' k * F (ι k))
    (fun j => Function.extend ι c' 0 j * F j)
    (fun j hj => by
      have : ¬ ∃ a, ι a = j := hj
      rw [Function.extend_apply' _ _ _ this]; simp)
    (fun k => by rw [hι.extend_apply])).symm

/-- The transport of `LCap` at arity `q` to the support `e (Fin q)` inside the `d` slots. -/
theorem supCap_on_map {L ω K : ℝ} (hcap : LCap p q L ω K) (e : Fin q ↪ Fin d)
    {m₀ : ℕ} (J : Fin m₀ → Finset (Fin d)) (φ : Fin m₀ → (∀ i, G i) → ZMod p)
    (hP : ProperFactors p J φ) (hU : UnaryIndependent p J φ)
    (hlow : ∀ I' : Finset (Fin d), 2 ≤ I'.card → I' ⊂ Finset.univ.map e → HasSlope p J φ I' L)
    (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p) (hadd : ∀ a b x, T (a + b) x = T a x + T b x)
    (hform : ∀ a, IsFormOn p (Finset.univ.map e) (T a)) (r : ℕ)
    (hr : ∀ a, RelRankOnLE p (Finset.univ.map e)
      (Finset.univ.filter fun j => J j ⊂ Finset.univ.map e) J φ (T a) r) :
    ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
        (∀ k, (J₁ k).Nonempty ∧ J₁ k ⊂ Finset.univ.map e ∧ IsFormOn p (J₁ k) (φ₁ k)) ∧
        (∀ j, J j ⊂ Finset.univ.map e → φ j ∈ idl p (gens J₁ φ₁) (J j)) ∧
        wlen ω J₁ ≤ (∑ j ∈ Finset.univ.filter (fun j => J j ⊂ Finset.univ.map e),
          ω ^ ((J j).card - 1)) + K * r ∧
        ∀ a, T a ∈ idl p (gens J₁ φ₁) (Finset.univ.map e) := by
  set s : Finset (Fin m₀) := Finset.univ.filter fun j => J j ⊂ Finset.univ.map e with hs
  let ι : Fin s.card → Fin m₀ := fun k => (s.equivFin.symm k).1
  have hιs : ∀ k, J (ι k) ⊂ Finset.univ.map e := fun k =>
    (Finset.mem_filter.1 (s.equivFin.symm k).2).2
  have hιinj : Function.Injective ι := fun a b h => s.equivFin.symm.injective (Subtype.ext h)
  have hιsurj : ∀ j, J j ⊂ Finset.univ.map e → ∃ k, ι k = j := fun j hj =>
    ⟨s.equivFin ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, by simp [ι]⟩
  obtain ⟨J', hJ'def⟩ : ∃ J' : Fin s.card → Finset (Fin q), ∀ k, J' k = pre e (J (ι k)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨φ', hφ'def⟩ : ∃ φ' : Fin s.card → (∀ k, G (e k)) → ZMod p,
      ∀ k, φ' k = pull e (φ (ι k)) := ⟨_, fun _ => rfl⟩
  have hJ' : ∀ k, (J' k).map e = J (ι k) := fun k => by
    rw [hJ'def]; exact map_pre e (hιs k).subset
  have hφ' : ∀ k, push e (φ' k) = φ (ι k) := fun k => by
    rw [hφ'def]
    exact push_pull e (S' := J' k) (by rw [hJ' k]; exact (hP (ι k)).2.2)
  have hP' : ProperFactors p J' φ' := fun k => by
    refine ⟨?_, ?_, ?_⟩
    · have := (hP (ι k)).1
      rw [← hJ' k] at this
      exact Finset.map_nonempty.1 this
    · have h1 : J' k ⊂ Finset.univ := by
        have := hιs k
        rw [← hJ' k] at this
        exact Finset.map_ssubset_map.1 this
      obtain ⟨a, -, ha⟩ := Finset.exists_of_ssubset h1
      exact ⟨a, Finset.mem_compl.2 ha⟩
    · have := (hP (ι k)).2.2
      rw [← hJ' k] at this
      rw [hφ'def]
      exact isFormOn_pull e this
  have hU' : UnaryIndependent p J' φ' := by
    intro i' c' hc' hsum k
    have h0 := hU (e i') (Function.extend ι c' 0) (by
      intro j hj
      by_cases hjr : ∃ k, ι k = j
      · obtain ⟨k, rfl⟩ := hjr
        rw [hιinj.extend_apply] at hj
        rw [← hJ' k, hc' k hj, Finset.map_singleton]
      · rw [Function.extend_apply' _ _ _ hjr] at hj
        exact absurd rfl hj) (by
      intro x
      rw [sum_extend hιinj]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hsum (res e x))
      rw [← hφ' k]
      rfl) (ι k)
    rwa [hιinj.extend_apply] at h0
  have hS' : ∀ I'' : Finset (Fin q), 2 ≤ I''.card → I'' ⊂ Finset.univ →
      HasSlope p J' φ' I'' L := by
    intro I'' h2 hI'' W' hsupp ht
    set ez : (Fin s.card → ZMod p) →ₗ[ZMod p] (Fin m₀ → ZMod p) :=
      Function.ExtendByZero.linearMap (ZMod p) (M := ZMod p) ι with hezdef
    have hez : ∀ c, ez c = Function.extend ι c 0 := fun c => rfl
    have hezinj : Function.Injective ez := fun a b h => by
      funext k
      have := congrFun h (ι k)
      rwa [hez, hez, hιinj.extend_apply, hιinj.extend_apply] at this
    have hfr : finrank (ZMod p) (W'.map ez) = finrank (ZMod p) W' :=
      (Submodule.equivMapOfInjective ez hezinj W').finrank_eq.symm
    obtain ⟨c, hcW, hc⟩ := hlow (I''.map e) (by rwa [Finset.card_map])
      (Finset.map_ssubset_map.2 hI'') (W'.map ez) (by
        rintro c ⟨c', hc'W, rfl⟩ j hj
        by_cases hjr : ∃ k, ι k = j
        · obtain ⟨k, rfl⟩ := hjr
          rw [hez, hιinj.extend_apply] at hj
          rw [← hJ' k, hsupp c' hc'W k hj]
        · rw [hez, Function.extend_apply' _ _ _ hjr] at hj
          exact absurd rfl hj) (by rw [hfr]; exact ht)
    obtain ⟨c', hc'W, rfl⟩ := hcW
    refine ⟨c', hc'W, fun k hk hrel => hc k (by rw [hfr]; exact hk) ?_⟩
    obtain ⟨E, hE, hin⟩ := hrel
    refine ⟨push e E, partitionRankOnLE_push e hE, ?_⟩
    have h1 := mem_idl_of_inIdealOn (S := {g | ∃ k, J' k ⊂ I'' ∧ g = (J' k, φ' k)})
      (fun k hk => ⟨(Finset.mem_filter.1 hk).2.subset, k, (Finset.mem_filter.1 hk).2, rfl⟩) hin
    have h2 := push_mem_idl e h1
    have h3 := inIdealOn_of_mem' (s := Finset.univ.filter fun j => J j ⊂ I''.map e) (J := J)
      (φ := φ) (by
        rintro g ⟨g', ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨ι k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [← hJ' k]; exact Finset.map_ssubset_map.2 hk⟩, by
          show (Finset.map e (J' k), push e (φ' k)) = _
          rw [hJ' k, hφ' k]⟩) h2
    have heq : push e (fun y => (∑ k, c' k * φ' k y) - E y) =
        fun x => (∑ j, ez c' j * φ j x) - push e E x := by
      funext x
      show (∑ k, c' k * φ' k (res e x)) - E (res e x) = _
      rw [hez, sum_extend hιinj]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [← hφ' k]; rfl
    rwa [heq] at h3
  have hT' : IsTensorPencil p (fun a => pull e (T a)) :=
    ⟨fun a b y => hadd a b _, fun a => isFormOn_pull e (hform a)⟩
  have hr' : ∀ a, RelRankLE p J' φ' (pull e (T a)) r := by
    intro a
    obtain ⟨E, hE, hin⟩ := hr a
    refine ⟨pull e E, partitionRankOnLE_pull e hE, ?_⟩
    have h1 := mem_idl_of_inIdealOn
      (S := {g | ∃ j, J j ⊂ Finset.univ.map e ∧ g = (J j, φ j)})
      (fun j hj => ⟨(Finset.mem_filter.1 hj).2.subset, j, (Finset.mem_filter.1 hj).2, rfl⟩) hin
    have h2 := pull_mem_idl e h1
    exact inIdealOn_of_mem' (s := Finset.univ) (J := J') (φ := φ') (by
      rintro g ⟨g', ⟨j, hj, rfl⟩, rfl⟩
      obtain ⟨k, rfl⟩ := hιsurj j hj
      exact ⟨k, Finset.mem_univ _, by
        show (pre e (J (ι k)), pull e (φ (ι k))) = _
        rw [hJ'def, hφ'def]⟩) h2
  obtain ⟨m₁, J₁, φ₁, hs₁, hge, hwl, hin⟩ := hcap (fun k => G (e k)) Λ (fun a => pull e (T a))
    hT' s.card J' φ' ⟨hP', hU', hS'⟩ r hr'
  have hsubg : pushS e (gens J₁ φ₁) ⊆ gens (fun k => (J₁ k).map e) (fun k => push e (φ₁ k)) := by
    rintro g ⟨g', ⟨k₁, rfl⟩, rfl⟩
    exact ⟨k₁, rfl⟩
  refine ⟨m₁, fun k => (J₁ k).map e, fun k => push e (φ₁ k),
    fun k => ⟨(hs₁.1 k).1.map, ?_, isFormOn_push e (hs₁.1 k).2.2⟩, ?_, ?_, ?_⟩
  · apply Finset.map_ssubset_map.2
    rw [Finset.ssubset_univ_iff]
    intro h
    have := (hs₁.1 k).2.1
    rw [h] at this
    simp at this
  · intro j hj
    obtain ⟨k, rfl⟩ := hιsurj j hj
    have h1 : push e (φ' k) ∈ idl p (pushS e (gens J₁ φ₁)) ((J' k).map e) :=
      push_mem_idl e (hge (J' k, φ' k) ⟨k, rfl⟩)
    rw [hφ' k, hJ' k] at h1
    exact idl_mono hsubg _ h1
  · have e1 : wlen ω (fun k => (J₁ k).map e) = wlen ω J₁ := by
      unfold wlen
      simp [Finset.card_map]
    have e2 : wlen ω J' = ∑ j ∈ s, ω ^ ((J j).card - 1) := by
      unfold wlen
      rw [← Finset.sum_coe_sort s (fun j => ω ^ ((J j).card - 1)),
        ← Equiv.sum_comp s.equivFin.symm (fun x : s => ω ^ ((J x.1).card - 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hJ' k, Finset.card_map]
    rw [e1, ← e2]
    exact hwl
  · intro a
    have h1 := mem_idl_of_inIdealOn (S := gens J₁ φ₁)
      (fun j _ => ⟨Finset.subset_univ _, j, rfl⟩) ((inIdealOn_univ_iff p J₁ φ₁ _).2 (hin a))
    have h2 := push_mem_idl e h1
    rw [push_pull e (hform a)] at h2
    exact idl_mono hsubg _ h2

end Main

/-- **Ledger-form relative capture on proper supports from the ledger-form relative capture at
the lower arities.** -/
theorem supCap_of_lCap {p d : ℕ} [Fact p.Prime] {L ω : ℝ} {K : ℕ → ℝ}
    (h : ∀ q, 2 ≤ q → q < d → LCap p q L ω (K q)) : SupCap p d L ω K := by
  intro G _ _ _ m₀ J₀ φ₀ hP hU I h2 hI hlow Λ _ _ _ T hadd hform r hr
  have hId : I.card < d := by simpa using Finset.card_lt_card hI
  have he : Finset.univ.map (I.orderEmbOfFin rfl).toEmbedding = I :=
    Finset.map_orderEmbOfFin_univ I rfl
  have key := supCap_on_map (h I.card h2 hId) (I.orderEmbOfFin rfl).toEmbedding J₀ φ₀ hP hU
    (by rw [he]; exact hlow) Λ T hadd (by rw [he]; exact hform) r (by rw [he]; exact hr)
  rw [he] at key
  exact key

end RestrictedKAP.PIT.RanSteps.Raw
