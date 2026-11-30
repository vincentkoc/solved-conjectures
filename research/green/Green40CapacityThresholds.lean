import Green40ResidueLengthLimits

/-! # Inverting the optimal redundancy as a function of length -/

open Finset Green40 Green33BinaryDirections Green40OptimalRedundancy Green40RedundancyLift
  Green40SyndromeColumnLift Green40ResidueLengthLimits
open scoped Classical

namespace Green40CapacityThresholds

private theorem binary_card (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] [Finite W] :
    Nat.card W = 2^Module.finrank (ZMod 2) W := by
  let _ := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]

private theorem project_columns {I W Y : Type*} [AddCommGroup W] [AddCommGroup Y]
    [Module (ZMod 2) W] [Module (ZMod 2) Y] {R : ℕ} {c : I → W} (h : Covers R c)
    (g : W →ₗ[ZMod 2] Y) (hg : Function.Surjective g) : Covers R (g ∘ c) := by
  intro y
  obtain ⟨x,rfl⟩ := hg y
  obtain ⟨S,hs,hx⟩ := h x
  exact ⟨S,hs,by simpa only [Function.comp_apply,map_sum] using congrArg g hx⟩

theorem admits_lower {R N e d : ℕ} (h : Admits R N e) (hd : d ≤ e) : Admits R N d := by
  classical
  obtain ⟨V,cov,ord⟩ := h
  let W := 𝔽₂ N ⧸ V
  have dim : Module.finrank (ZMod 2) W = e := by
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) ((binary_card W).symm.trans ord)
  have le : Module.finrank (ZMod 2) (Cube d) ≤ Module.finrank (ZMod 2) W := by
    rwa [dim,show Module.finrank (ZMod 2) (Cube d)=d from Module.finrank_fin_fun ..]
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp le
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have surj : Function.Surjective g := fun z => ⟨i z,LinearMap.congr_fun hg z⟩
  simpa only [Fintype.card_fin] using admits_of_columns _ (project_columns (quotient_columns V cov) g surj)
    (show Nat.card (Cube d) = 2^d by rw [Nat.card_eq_fintype_card,cube_card])

theorem shortest_le_iff {R : ℕ} (hR : 0 < R) (d N : ℕ) :
    shortest R d ≤ N ↔ d ≤ capacity R N :=
  ⟨fun h => (maximal (shortest_admits hR d)).trans (capacity_mono R h),
   fun h => shortest_le (admits_lower (attained R N) h)⟩

/-- Puncturing a coordinate and quotienting out its syndrome loses at most
one dimension of redundancy. -/
theorem capacity_step (R N : ℕ) : capacity R (N+1) ≤ capacity R N+1 := by
  classical
  obtain ⟨V,cov,ord⟩ := attained R (N+1)
  let W := 𝔽₂ (N+1) ⧸ V
  let c : Fin (N+1) → W := fun i => V.mkQ ((Pi.basisFun (ZMod 2) _) i)
  let last := Fin.last N
  let L : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {c last}
  let p := fun j : Fin (N+1) => j ≠ last
  have lift := project_columns (quotient_columns V cov) L.mkQ L.mkQ_surjective
  have rem := drop_zero_columns lift p (by
    intro i hi
    have eq : i=last := Classical.byContradiction hi
    subst i
    exact (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton _)))
  have size : Fintype.card (Subtype p) = N := by
    rw [show Fintype.card (Subtype p) = _ from Fintype.card_subtype_compl (· = last)]
    simp
  have lo := maximal (admits_of_columns _ rem (binary_card (W ⧸ L)))
  rw [size] at lo
  have one : Module.finrank (ZMod 2) L ≤ 1 := finrank_span_le_card ({c last} : Set W)
  have dim : Module.finrank (ZMod 2) W = capacity R (N+1) :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) ((binary_card W).symm.trans ord)
  have total := L.finrank_quotient_add_finrank
  omega

theorem capacity_at_shortest {R : ℕ} (hR : 0 < R) (d : ℕ) :
    capacity R (shortest R d) = d := by
  have bot := maximal (shortest_admits hR d)
  cases z : shortest R d with
  | zero =>
    rw [z] at bot
    have ub : capacity R 0 ≤ 0 := Nat.findGreatest_le ..
    omega
  | succ N =>
    rw [z] at bot
    have prev : capacity R N < d := by
      by_contra! h
      have b := (shortest_le_iff hR d N).mpr h
      omega
    have step := capacity_step R N
    omega

theorem capacity_before_shortest {R d : ℕ} (hR : 0 < R) (hd : 0 < d) :
    capacity R (shortest R d - 1) = d-1 := by
  have hit := capacity_at_shortest hR d
  have cap_le (n : ℕ) : capacity R n ≤ n := Nat.findGreatest_le ..
  have pos : 0 < shortest R d := by have b := cap_le (shortest R d); omega
  have prev : capacity R (shortest R d-1) < d := by
    by_contra! h
    have := (shortest_le_iff hR d _).mpr h
    omega
  have step := capacity_step R (shortest R d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ shortest R d),hit] at step
  omega

theorem shortest_unbounded {R : ℕ} (hR : 0 < R) : Filter.Tendsto (shortest R) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  exact fun b => ⟨b,fun n hn => hn.trans ((maximal (shortest_admits hR n)).trans (Nat.findGreatest_le ..))⟩

#print axioms capacity_before_shortest
#print axioms shortest_unbounded
#print axioms admits_lower
#print axioms shortest_le_iff
#print axioms capacity_step
#print axioms capacity_at_shortest
end Green40CapacityThresholds
