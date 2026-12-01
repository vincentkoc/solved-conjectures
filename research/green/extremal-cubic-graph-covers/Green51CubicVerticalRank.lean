import Green51CubicRankIdentity

/-! # Rigidity of the leading coefficients at the minimum covering size -/

open scoped Pointwise

open Finset Green51FibreGraphs Green51CubicOmissions
open scoped Classical

namespace Green51CubicRigidity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {I : Type*} [Fintype I]

private theorem same_nonzero {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (rank : Module.finrank F V ≤ 1) {x y : V} (nx : x≠0) (ny : y≠0) : x=y := by
  classical
  have small : Fintype.card V ≤ 2 := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) rank
  let S := (univ : Finset V).erase 0
  have count : S.card ≤ 1 := by
    rw [show S.card=(univ : Finset V).card-1 from card_erase_of_mem (mem_univ 0),card_univ]
    omega
  exact (card_le_one_iff.mp count) (mem_erase.mpr ⟨nx,mem_univ _⟩) (mem_erase.mpr ⟨ny,mem_univ _⟩)

theorem common_leading (u b a : I → K) (non : ∀ i,u i≠0)
    (rank : Module.finrank F (vertical (phases u b a)).range ≤ 1) (i j : I) : u i=u j := by
  classical
  let V := vertical (phases u b a)
  have row (l : I) (v : K) : V v l=Algebra.trace F K (v/u l) := by
    change Algebra.trace F K ((v+b l*0+a l*0^2)/u l)=_
    simp
  have every (l : I) (v : K) (nz : V v≠0) : V v l=1 := by
    obtain ⟨x,hx⟩ := Algebra.trace_surjective F K 1
    have hl : V (u l*x) l=1 := by simpa [row,non l] using hx
    have neq : V (u l*x)≠0 := fun h => zero_ne_one ((congrFun h l).symm.trans hl)
    have eq : V.rangeRestrict v=V.rangeRestrict (u l*x) := same_nonzero rank
      (fun h => nz (congrArg Subtype.val h)) (fun h => neq (congrArg Subtype.val h))
    exact (congrFun (congrArg Subtype.val eq) l).trans hl
  have bits (v : K) : Algebra.trace F K (v/u i)=Algebra.trace F K (v/u j) := by
    rw [←row,←row]
    by_cases h : V v=0
    · rw [h];rfl
    · rw [every i v h,every j v h]
  apply inv_injective
  apply sub_eq_zero.mp
  apply (traceForm_nondegenerate F K).1 _
  intro v
  change Algebra.trace F K (((u i)⁻¹-(u j)⁻¹)*v)=0
  rw [sub_mul,map_sub,sub_eq_zero]
  simpa [div_eq_mul_inv,mul_comm] using bits v

theorem genuine_threshold (u b a z : I → K) (non : ∀ i,u i≠0) (odd : Algebra.trace F K 1=1)
    (size : Fintype.card I ≤ Module.finrank F K+1)
    (covers : missed (fun i => cubic (u i) (b i) (a i) (z i))=∅) :
    ∀ i j,u i=u j := by
  have eq := (full_iff u b a z non odd).mp covers
  have bound := Submodule.finrank_le (phases u b a).range
  have out : Module.finrank F (I → F)=Fintype.card I := by simp
  rw [out] at bound
  exact common_leading u b a non (by omega)

end Green51CubicRigidity

#print axioms Green51CubicRigidity.common_leading
#print axioms Green51CubicRigidity.genuine_threshold
