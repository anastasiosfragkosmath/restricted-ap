module

public import RestrictedKAP.PIT.InterpDefs

@[expose] public noncomputable section

open scoped BigOperators TensorProduct ENNReal

namespace RestrictedKAP.PIT.InterpSteps.EasyB

open RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.InterpSteps

section EPR

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] {W : Type*} [AddCommGroup W]

lemma epr_mono {T : (∀ i, V i) → W → ZMod p} {r r' : ℕ} (h : ExtraPartitionRankLE p T r)
    (hr : r ≤ r') : ExtraPartitionRankLE p T r' := by
  obtain ⟨n, hn, rest⟩ := h
  exact ⟨n, hn.trans hr, rest⟩

lemma epr_congr {T T' : (∀ i, V i) → W → ZMod p} {r : ℕ} (h : ExtraPartitionRankLE p T r)
    (hT : ∀ x w, T' x w = T x w) : ExtraPartitionRankLE p T' r := by
  obtain ⟨n, hn, A, β, γ, hP, hS⟩ := h
  exact ⟨n, hn, A, β, γ, hP, fun x w => (hT x w).trans (hS x w)⟩

lemma epr_zero (r : ℕ) : ExtraPartitionRankLE p (fun (_ : ∀ i, V i) (_ : W) => (0 : ZMod p)) r :=
  ⟨0, Nat.zero_le _, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
    fun s => s.elim0, fun x w => by simp⟩

lemma epr_add {T₁ T₂ : (∀ i, V i) → W → ZMod p} {r₁ r₂ : ℕ}
    (h₁ : ExtraPartitionRankLE p T₁ r₁) (h₂ : ExtraPartitionRankLE p T₂ r₂) :
    ExtraPartitionRankLE p (fun x w => T₁ x w + T₂ x w) (r₁ + r₂) := by
  obtain ⟨n₁, hn₁, A₁, β₁, γ₁, hP₁, hT₁⟩ := h₁
  obtain ⟨n₂, hn₂, A₂, β₂, γ₂, hP₂, hT₂⟩ := h₂
  refine ⟨n₁ + n₂, Nat.add_le_add hn₁ hn₂, Fin.append A₁ A₂, Fin.append β₁ β₂,
    Fin.append γ₁ γ₂, ?_, ?_⟩
  · intro s
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa using hP₁ s
    · simpa using hP₂ s
  · intro x w
    show T₁ x w + T₂ x w = _
    rw [hT₁, hT₂, Fin.sum_univ_add]
    simp

lemma epr_neg {T : (∀ i, V i) → W → ZMod p} {r : ℕ} (h : ExtraPartitionRankLE p T r) :
    ExtraPartitionRankLE p (fun x w => - T x w) r := by
  obtain ⟨n, hn, A, β, γ, hP, hS⟩ := h
  refine ⟨n, hn, A, β, fun s x => - γ s x, ?_, ?_⟩
  · intro s
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP s
    refine ⟨h1, h2, h3, ⟨fun x y hxy => ?_, fun i hi x a b => ?_⟩⟩
    · show -γ s x = -γ s y
      rw [h4 x y hxy]
    · show -γ s (Function.update x i (a + b)) =
        -γ s (Function.update x i a) + -γ s (Function.update x i b)
      rw [h5 i hi x a b]; ring
  · intro x w
    show -T x w = _
    rw [hS x w, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring

lemma epr_sum {κ : Type*} (s : Finset κ) (T : κ → (∀ i, V i) → W → ZMod p) (r : ℕ)
    (h : ∀ a ∈ s, ExtraPartitionRankLE p (T a) r) :
    ExtraPartitionRankLE p (fun x w => ∑ a ∈ s, T a x w) (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using epr_zero (p := p) (V := V) (W := W) 0
  | insert a s ha ih =>
    have := epr_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    rw [Finset.card_insert_of_notMem ha]
    refine epr_congr (epr_mono this (by rw [Nat.add_mul, one_mul, Nat.add_comm])) ?_
    intro x w
    rw [Finset.sum_insert ha]

end EPR


section Term

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma term_rank {M : ℕ} (W : Type) [AddCommGroup W] [Module (ZMod p) W]
    (T : MultilinearMap (RingHom.id (ZMod p)) V (W →ₗ[ZMod p] ZMod p))
    (blk : Fin d → Finset (Fin d))
    (hdisj : ∀ k k', k ≠ k' → Disjoint (blk k) (blk k'))
    (hcov : ∀ j, ∃ k, j ∈ blk k)
    (h : (∀ i, V i) → ∀ k, V k)
    (hdep : ∀ k (x y : ∀ i, V i), (∀ j ∈ blk k, x j = y j) → h x k = h y k)
    (hadd : ∀ k, ∀ j ∈ blk k, ∀ (x : ∀ i, V i) (a b : V j),
       h (Function.update x j (a + b)) k =
         h (Function.update x j a) k + h (Function.update x j b) k)
    (i : Fin d) (hJ : (blk i).Nonempty)
    (cc : Fin M → (∀ i, V i) → ZMod p) (hcc : ∀ s, IsFormOn p (blk i) (cc s))
    (v : Fin M → V i) (hi : ∀ x, h x i = ∑ s, cc s x • v s) :
    ExtraPartitionRankLE p (fun x w => T (h x) w) M := by
  classical
  refine ⟨M, le_rfl, fun _ => (blk i)ᶜ, fun s x w => T (Function.update (h x) i (v s)) w,
    cc, ?_, ?_⟩
  · intro s
    refine ⟨by rwa [compl_compl], fun w => ⟨?_, ?_⟩, ?_, by rw [compl_compl]; exact hcc s⟩
    · intro x y hxy
      have : Function.update (h x) i (v s) = Function.update (h y) i (v s) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · rw [Function.update_of_ne hk, Function.update_of_ne hk]
          apply hdep
          intro j hj
          apply hxy
          have := Finset.disjoint_left.mp (hdisj k i hk) hj
          simpa using this
      show T (Function.update (h x) i (v s)) w = T (Function.update (h y) i (v s)) w
      rw [this]
    · intro j hj x a b
      have hji : j ∉ blk i := by simpa using hj
      obtain ⟨k0, hk0⟩ := hcov j
      have hk0i : k0 ≠ i := fun e => hji (e ▸ hk0)
      have key : ∀ z : V j, Function.update (h (Function.update x j z)) i (v s) =
          Function.update (Function.update (h x) i (v s)) k0 (h (Function.update x j z) k0) := by
        intro z
        funext k
        by_cases hk : k = k0
        · subst hk
          simp [Function.update_of_ne hk0i]
        · rw [Function.update_of_ne hk]
          by_cases hki : k = i
          · subst hki; simp
          · rw [Function.update_of_ne hki, Function.update_of_ne hki]
            apply hdep
            intro j' hj'
            have hjj : j' ≠ j := by
              rintro rfl
              exact Finset.disjoint_left.mp (hdisj k k0 hk) hj' hk0
            rw [Function.update_of_ne hjj]
      show T (Function.update (h (Function.update x j (a + b))) i (v s)) w =
        T (Function.update (h (Function.update x j a)) i (v s)) w +
        T (Function.update (h (Function.update x j b)) i (v s)) w
      rw [key, key a, key b, hadd k0 j hk0, T.map_update_add]
      rfl
    · intro x w w'
      show T (Function.update (h x) i (v s)) (w + w') =
        T (Function.update (h x) i (v s)) w + T (Function.update (h x) i (v s)) w'
      exact map_add _ _ _
  · intro x w
    have e1 : T (h x) = T (Function.update (h x) i (∑ s, cc s x • v s)) := by
      rw [← hi x, Function.update_eq_self]
    have e2 : T (Function.update (h x) i (∑ s, cc s x • v s)) =
        ∑ s, cc s x • T (Function.update (h x) i (v s)) := by
      have := map_sum (T.toLinearMap (h x) i) (fun s => cc s x • v s) Finset.univ
      simpa only [MultilinearMap.toLinearMap_apply, map_smul] using this
    show T (h x) w = _
    rw [e1, e2]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _

end Term

section Jet

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)] {M : ℕ}

lemma jv_corr (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (u : Finset (Fin d) → Fin M → ZMod p) (J : Finset (Fin d)) (hJ : J ≠ ∅) (k : Fin d)
    (hk : J ≠ {k}) (x : ∀ i, V i) :
    jetVec a lam u J x k = ∑ s, u J s • lam J s k := by
  classical
  unfold jetVec
  simp only [hJ, ite_false]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  by_cases h1 : J.card = 1
  · obtain ⟨j0, rfl⟩ := Finset.card_eq_one.mp h1
    have hj0 : j0 ≠ k := fun e => hk (by rw [e])
    simp
    intro h; exact absurd h.symm hj0
  · simp [h1]

lemma jv_id (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (u : Finset (Fin d) → Fin M → ZMod p) (k : Fin d) (x : ∀ i, V i) :
    jetVec a lam u {k} x k = x k + ∑ s, u {k} s • lam {k} s k := by
  classical
  unfold jetVec
  simp only [(Finset.singleton_nonempty k).ne_empty, ite_false]
  simp [Finset.sum_apply]

lemma jv_dep (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
    (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s))
    (J : Finset (Fin d)) (x y : ∀ i, V i) (hxy : ∀ j ∈ J, x j = y j) (k : Fin d) :
    jetVec a lam (fun J' s => c J' s x) J x k = jetVec a lam (fun J' s => c J' s y) J y k := by
  classical
  unfold jetVec
  by_cases hJ : J = ∅
  · simp [hJ]
  · have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
    have h1 : ∀ s, c J s x = c J s y := fun s => (hc J hne s).1 x y hxy
    have h2 : ∑ j ∈ J, (Pi.single j (x j) : ∀ i, V i) = ∑ j ∈ J, Pi.single j (y j) :=
      Finset.sum_congr rfl fun j hj => by rw [hxy j hj]
    simp only [hJ, ite_false, h1, h2]

lemma jv_add (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
    (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s))
    (J : Finset (Fin d)) (j : Fin d) (hj : j ∈ J) (x : ∀ i, V i) (a' b' : V j) (k : Fin d) :
    jetVec a lam (fun J' s => c J' s (Function.update x j (a' + b'))) J
        (Function.update x j (a' + b')) k =
      jetVec a lam (fun J' s => c J' s (Function.update x j a')) J (Function.update x j a') k +
      jetVec a lam (fun J' s => c J' s (Function.update x j b')) J (Function.update x j b') k := by
  classical
  unfold jetVec
  have hJ : J ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j, hj⟩
  have hadd : ∀ s, c J s (Function.update x j (a' + b')) =
      c J s (Function.update x j a') + c J s (Function.update x j b') :=
    fun s => (hc J ⟨j, hj⟩ s).2 j hj x a' b'
  simp only [hJ, ite_false, hadd, add_smul, Finset.sum_add_distrib, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply]
  by_cases h1 : J.card = 1
  · obtain ⟨j0, rfl⟩ := Finset.card_eq_one.mp h1
    have : j = j0 := by simpa using hj
    subst this
    by_cases hkj : k = j
    · subst hkj
      simp
      abel
    · simp [hkj]
  · simp [h1]

end Jet

lemma count_bound (d n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ (d * d)) :
    (2 ^ d - 1) + (n - 1) ≤ 2 ^ (d * d) * d := by
  rcases d with _ | _ | d
  · simp at hn ⊢; omega
  · simp at hn ⊢; omega
  · have h1 : 2 ^ (d + 2) ≤ 2 ^ ((d + 2) * (d + 2)) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    generalize 2 ^ (d + 2) = A at h1 ⊢
    generalize 2 ^ ((d + 2) * (d + 2)) = P at h1 hn ⊢
    have h2 : 2 * P ≤ P * (d + 1 + 1) := by nlinarith
    omega

section Distortion

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma alloc_ne_id (β : Fin d → Finset (Fin d)) (hβ : β ∈ Alloc d Finset.univ Finset.univ)
    (hne : β ≠ fun k => {k}) : ∃ i, β i ≠ ∅ ∧ β i ≠ {i} := by
  classical
  by_contra hcon
  push_neg at hcon
  apply hne
  have hU := (Finset.mem_filter.mp hβ).2.2.2
  funext i
  by_cases hi : β i = ∅
  · exfalso
    have hmem : i ∈ Finset.univ.biUnion β := by rw [hU]; exact Finset.mem_univ i
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hmem
    have hk' : β k ≠ ∅ := fun e => by simp [e] at hk
    have h3 := hcon k (Finset.nonempty_iff_ne_empty.mpr hk')
    have hik : i = k := by rw [h3] at hk; simpa using hk
    subst hik
    rw [hi] at hk
    simp at hk
  · exact hcon i (Finset.nonempty_iff_ne_empty.mpr hi)

theorem distortion_step_proof {M : ℕ} (a : ∀ i, V i) (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p)
    (hc : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s))
    (ψ : TensorU p V →ₗ[ZMod p] TensorU p V)
    (hψ : ∀ x : ∀ i, V i,
      ψ (PiTensorProduct.tprod (ZMod p) x) = chartImg a lam (fun J s => c J s x) x)
    (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (T : MultilinearMap (RingHom.id (ZMod p)) V (W →ₗ[ZMod p] ZMod p)) :
    ∃ r' : ℕ, r' ≤ 2 ^ (d * d) * d * M ∧
      ExtraPartitionRankLE p (fun x w => T x w - composeChart T ψ x w) r' := by
  classical
  refine ⟨2 ^ (d * d) * d * M, le_rfl, ?_⟩
  have hβ0 : (fun k : Fin d => ({k} : Finset (Fin d))) ∈ Alloc d Finset.univ Finset.univ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => absurd (Finset.mem_univ i) hi,
      fun i i' h => Finset.disjoint_singleton.mpr h, ?_⟩
    ext j
    simp
  have hcomp : ∀ x w, composeChart T ψ x w = ∑ β ∈ Alloc d Finset.univ Finset.univ,
      T (fun k => jetVec a lam (fun J s => c J s x) (β k) x k) w := by
    intro x w
    unfold composeChart
    rw [hψ x, chartImg, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [PiTensorProduct.lift.tprod]
  have hid : ∀ x, (fun k => jetVec a lam (fun J s => c J s x) (({k} : Finset (Fin d))) x k) =
      x + fun k => ∑ s, c {k} s x • lam {k} s k := by
    intro x
    funext k
    rw [jv_id]
    rfl
  have h1 : ∀ x w, T (x + fun k => ∑ s, c {k} s x • lam {k} s k) w = T x w +
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).erase Finset.univ,
        T (S.piecewise x (fun k => ∑ s, c {k} s x • lam {k} s k)) w := by
    intro x w
    rw [T.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ),
      Finset.piecewise_univ]
    simp [LinearMap.add_apply, LinearMap.sum_apply]
  have hS : ∀ S ∈ (Finset.univ : Finset (Finset (Fin d))).erase Finset.univ,
      ExtraPartitionRankLE p (fun x w =>
        - T (S.piecewise x (fun k => ∑ s, c {k} s x • lam {k} s k)) w) M := by
    intro S hS
    have hSne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra h
      push_neg at h
      exact hSne (Finset.eq_univ_iff_forall.mpr h)
    apply epr_neg
    refine term_rank (M := M) W T (fun k => ({k} : Finset (Fin d)))
      (fun k k' h => Finset.disjoint_singleton.mpr h) (fun j => ⟨j, Finset.mem_singleton_self j⟩)
      (fun x => S.piecewise x (fun k => ∑ s, c {k} s x • lam {k} s k)) ?_ ?_ i
      (Finset.singleton_nonempty i) (fun s x => c {i} s x)
      (fun s => hc {i} (Finset.singleton_nonempty i) s) (fun s => lam {i} s i) ?_
    · intro k x y hxy
      by_cases hk : k ∈ S
      · rw [Finset.piecewise_eq_of_mem _ _ _ hk, Finset.piecewise_eq_of_mem _ _ _ hk]
        exact hxy k (Finset.mem_singleton_self k)
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hk, Finset.piecewise_eq_of_notMem _ _ _ hk]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [(hc {k} (Finset.singleton_nonempty k) s).1 x y hxy]
    · intro k j hj x a' b'
      have hjk : j = k := Finset.mem_singleton.mp hj
      subst hjk
      by_cases hk : j ∈ S
      · rw [Finset.piecewise_eq_of_mem _ _ _ hk, Finset.piecewise_eq_of_mem _ _ _ hk,
          Finset.piecewise_eq_of_mem _ _ _ hk]
        simp
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hk, Finset.piecewise_eq_of_notMem _ _ _ hk,
          Finset.piecewise_eq_of_notMem _ _ _ hk]
        simp only [(hc {j} (Finset.singleton_nonempty j) _).2 j (Finset.mem_singleton_self j) _ a' b',
          add_smul, Finset.sum_add_distrib]
    · intro x
      show S.piecewise x (fun k => ∑ s, c {k} s x • lam {k} s k) i = _
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
  have hB : ∀ β ∈ (Alloc d Finset.univ Finset.univ).erase (fun k : Fin d => ({k} : Finset (Fin d))),
      ExtraPartitionRankLE p (fun x w =>
        - T (fun k => jetVec a lam (fun J s => c J s x) (β k) x k) w) M := by
    intro β hβ
    obtain ⟨hβne, hβA⟩ := Finset.mem_erase.mp hβ
    obtain ⟨i, hi1, hi2⟩ := alloc_ne_id β hβA hβne
    obtain ⟨-, hdisj, hU⟩ := (Finset.mem_filter.mp hβA).2
    apply epr_neg
    refine term_rank (M := M) W T β hdisj ?_
      (fun x k => jetVec a lam (fun J s => c J s x) (β k) x k) ?_ ?_ i
      (Finset.nonempty_iff_ne_empty.mpr hi1) (fun s x => c (β i) s x)
      (fun s => hc (β i) (Finset.nonempty_iff_ne_empty.mpr hi1) s) (fun s => lam (β i) s i) ?_
    · intro j
      have hmem : j ∈ Finset.univ.biUnion β := by rw [hU]; exact Finset.mem_univ j
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨k, hk⟩
    · intro k x y hxy
      exact jv_dep a lam c hc (β k) x y hxy k
    · intro k j hj x a' b'
      exact jv_add a lam c hc (β k) j hj x a' b' k
    · intro x
      exact jv_corr a lam (fun J s => c J s x) (β i) hi1 i hi2 x
  have hsum := epr_add (epr_sum _ _ M hS) (epr_sum _ _ M hB)
  have hcA : ((Finset.univ : Finset (Finset (Fin d))).erase Finset.univ).card = 2 ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hAle : (Alloc d Finset.univ Finset.univ).card ≤ 2 ^ (d * d) := by
    calc (Alloc d Finset.univ Finset.univ).card ≤ Fintype.card (Fin d → Finset (Fin d)) :=
          Finset.card_le_univ _
      _ = 2 ^ (d * d) := by simp [Fintype.card_finset, pow_mul]
  have hApos : 1 ≤ (Alloc d Finset.univ Finset.univ).card := Finset.card_pos.mpr ⟨_, hβ0⟩
  have hcB : ((Alloc d Finset.univ Finset.univ).erase
      (fun k : Fin d => ({k} : Finset (Fin d)))).card =
      (Alloc d Finset.univ Finset.univ).card - 1 := Finset.card_erase_of_mem hβ0
  have hcnt := count_bound d _ hApos hAle
  refine epr_mono (epr_congr hsum ?_) ?_
  · intro x w
    rw [hcomp, ← Finset.add_sum_erase _ _ hβ0, hid x, h1 x w, Finset.sum_neg_distrib,
      Finset.sum_neg_distrib]
    ring
  · rw [hcA, hcB, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hcnt


end Distortion

section Domination

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

lemma unifOn_of_mem {α : Type*} (s : Finset α) (h : s.Nonempty) {a : α} (ha : a ∈ s) :
    unifOn s h a = (s.card : ℝ≥0∞)⁻¹ := by
  classical
  show (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = _
  rw [if_pos ha]

lemma unifOn_of_notMem {α : Type*} (s : Finset α) (h : s.Nonempty) {a : α} (ha : a ∉ s) :
    unifOn s h a = 0 := by
  classical
  show (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = _
  rw [if_neg ha]

theorem domination_step_proof [∀ i, Fintype (V i)] (M m : ℕ)
    (ρ : PMF (Fin m → ∀ i, V i)) :
    ∃ σ : PMF (Fin m → TensorU p V), ∀ (B' : ℕ)
      (Good : Finset ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)))
      (hne : Good.Nonempty),
      ((p : ℝ) ^ B')⁻¹ * (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ)
        ≤ (Good.card : ℝ) →
      ∀ (ψ : ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) →
          (TensorU p V →ₗ[ZMod p] TensorU p V))
        (c : ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) →
          Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p),
      (∀ ω ∈ Good, ∀ x : ∀ i, V i,
        ψ ω (PiTensorProduct.tprod (ZMod p) x) = chartImg ω.1 ω.2 (fun J s => c ω J s x) x) →
      ∀ y : Fin m → TensorU p V,
        (ρ.bind fun x => (unifOn Good hne).bind fun ω =>
            PMF.pure fun t => ψ ω (PiTensorProduct.tprod (ZMod p) (x t))) y ≤
          (p : ℝ≥0∞) ^ (B' + M * m * 2 ^ d) * σ y := by
  classical
  haveI : Nonempty ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) :=
    ⟨(0, fun _ _ => 0)⟩
  haveI : Nonempty (Fin m → Finset (Fin d) → Fin M → ZMod p) := ⟨fun _ _ _ => 0⟩
  refine ⟨ρ.bind fun x => (unifOn (Finset.univ : Finset ((∀ i, V i) ×
      (Finset (Fin d) → Fin M → ∀ i, V i))) Finset.univ_nonempty).bind fun ω =>
      (unifOn (Finset.univ : Finset (Fin m → Finset (Fin d) → Fin M → ZMod p))
        Finset.univ_nonempty).bind fun u =>
        PMF.pure fun t => chartImg ω.1 ω.2 (u t) (x t), ?_⟩
  intro B' Good hne hdens ψ c hψ y
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- cardinalities
  have hU : (Fintype.card (Fin m → Finset (Fin d) → Fin M → ZMod p) : ℝ≥0∞) =
      (p : ℝ≥0∞) ^ (M * m * 2 ^ d) := by
    have : Fintype.card (Fin m → Finset (Fin d) → Fin M → ZMod p) = p ^ (M * m * 2 ^ d) := by
      simp [Fintype.card_fun, Fintype.card_finset, ZMod.card, ← pow_mul]
      ring
    rw [this]; push_cast; rfl
  have hP0 : ((p : ℝ≥0∞) ^ (M * m * 2 ^ d)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hPt : ((p : ℝ≥0∞) ^ (M * m * 2 ^ d)) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have hΩ0 : (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hΩt := ENNReal.natCast_ne_top
    (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)))
  have hG0 : (Good.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hGt := ENNReal.natCast_ne_top Good.card
  -- density in ENNReal
  have hnat : Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) ≤
      p ^ B' * Good.card := by
    have h1 : (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ) ≤
        (p : ℝ) ^ B' * (Good.card : ℝ) :=
      (inv_mul_le_iff₀ (pow_pos hpR _)).mp hdens
    exact_mod_cast h1
  have hens : (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞) ≤
      (p : ℝ≥0∞) ^ B' * (Good.card : ℝ≥0∞) := by
    exact_mod_cast hnat
  have hGinv : (Good.card : ℝ≥0∞)⁻¹ ≤ (p : ℝ≥0∞) ^ B' *
      (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹ := by
    calc (Good.card : ℝ≥0∞)⁻¹
        = (Good.card : ℝ≥0∞)⁻¹ * ((Fintype.card ((∀ i, V i) ×
            (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞) *
            (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hΩ0 hΩt, mul_one]
      _ = (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞) *
            (Good.card : ℝ≥0∞)⁻¹ *
            (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹ := by
          ring
      _ ≤ ((p : ℝ≥0∞) ^ B' * (Good.card : ℝ≥0∞)) * (Good.card : ℝ≥0∞)⁻¹ *
            (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = (p : ℝ≥0∞) ^ B' * ((Good.card : ℝ≥0∞) * (Good.card : ℝ≥0∞)⁻¹) *
            (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹ := by
          ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hG0 hGt, mul_one]
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_

  refine le_trans ?_ (le_of_eq (mul_left_comm _ _ _))
  gcongr
  rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω ∈ Good
  swap
  · rw [unifOn_of_notMem _ _ hω, zero_mul]; exact zero_le
  by_cases hy : y = fun t => ψ ω (PiTensorProduct.tprod (ZMod p) (x t))
  swap
  · rw [PMF.pure_apply, if_neg hy, mul_zero]; exact zero_le
  rw [unifOn_of_mem _ _ hω, PMF.pure_apply, if_pos hy, mul_one,
    unifOn_of_mem _ _ (Finset.mem_univ ω), Finset.card_univ]
  have hterm : unifOn (Finset.univ : Finset (Fin m → Finset (Fin d) → Fin M → ZMod p))
        Finset.univ_nonempty (fun t J s => c ω J s (x t)) *
      (PMF.pure fun t => chartImg ω.1 ω.2 ((fun t J s => c ω J s (x t)) t) (x t)) y =
      (Fintype.card (Fin m → Finset (Fin d) → Fin M → ZMod p) : ℝ≥0∞)⁻¹ := by
    rw [unifOn_of_mem _ _ (Finset.mem_univ _), Finset.card_univ, PMF.pure_apply, if_pos, mul_one]
    rw [hy]
    funext t
    exact hψ ω hω (x t)
  have hsum := hterm ▸ ENNReal.le_tsum (f := fun u : (Fin m → Finset (Fin d) → Fin M → ZMod p) =>
    unifOn (Finset.univ : Finset (Fin m → Finset (Fin d) → Fin M → ZMod p))
        Finset.univ_nonempty u *
      (PMF.pure fun t => chartImg ω.1 ω.2 (u t) (x t)) y) (fun t J s => c ω J s (x t))
  calc (Good.card : ℝ≥0∞)⁻¹ ≤ (p : ℝ≥0∞) ^ B' *
        (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹ := hGinv
    _ = (p : ℝ≥0∞) ^ (B' + M * m * 2 ^ d) *
        ((Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹ *
          (Fintype.card (Fin m → Finset (Fin d) → Fin M → ZMod p) : ℝ≥0∞)⁻¹) := by
        rw [hU, pow_add]
        calc (p : ℝ≥0∞) ^ B' *
            (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹
            = (p : ℝ≥0∞) ^ B' *
            (Fintype.card ((∀ i, V i) × (Finset (Fin d) → Fin M → ∀ i, V i)) : ℝ≥0∞)⁻¹ *
              ((p : ℝ≥0∞) ^ (M * m * 2 ^ d) * ((p : ℝ≥0∞) ^ (M * m * 2 ^ d))⁻¹) := by
              rw [ENNReal.mul_inv_cancel hP0 hPt, mul_one]
          _ = _ := by ring
    _ ≤ _ := by gcongr


end Domination

end RestrictedKAP.PIT.InterpSteps.EasyB
