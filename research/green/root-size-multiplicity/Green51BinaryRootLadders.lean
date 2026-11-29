import Green51CommonGraphStep
import Green51ExplicitFibreSizes

/-! # A binary family of root-size factorizations in one row -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs
open Green51PossibleRootFibres Green51SystematicChecks
open scoped Classical Pointwise

def Ladder (m n : ℕ) : Prop :=
  ∃ (B : Finset (Cube n)) (u : Cube n), 0∈B ∧ u≠0 ∧ B+B=univ.erase u ∧ B.card=2^(n-1) ∧
    ∀ t < m, Split B u (2^(5*t)) (2^(5*(m-1-t)+2))

theorem first_ladder : Ladder 1 3 := by
  obtain ⟨size,z,nz,hole⟩ := seed4_hole
  refine ⟨seed4,point 3 1,z,nz,hole,by norm_num [size],?_⟩
  intro t lt
  have h : t=0 := by omega
  subst t
  refine ⟨{0},seed4,mem_singleton_self _,z,by decide,by norm_num [size],zero_add seed4,?_⟩
  rw [hole]
  simp [singleton_add_singleton,insert_eq_of_mem,Ne.symm nz]

theorem double_ladder {m n : ℕ} (pos : 0 < m) (dim : n+2=5*m) (old : Ladder m n) :
    Ladder (2*m) ((n+2)+n) := by
  obtain ⟨B,u,z,nz,hole,size,all⟩ := old
  have large : 2≤n := by omega
  obtain ⟨B',u',z',nz',hole',size',lifts⟩ := common_step large z nz hole size
  refine ⟨B',u',z',nz',hole',?_,?_⟩
  · rw [size',←pow_add]
    congr 1; omega
  · intro t lt
    by_cases early : t < m
    · obtain ⟨h,_⟩ := lifts _ _ (all t early)
      rw [←pow_add] at h
      convert h using 1 <;> congr 1 <;> omega
    · have l : t-m < m := by omega
      obtain ⟨_,h⟩ := lifts _ _ (all (t-m) l)
      rw [←pow_add] at h
      convert h using 1 <;> congr 1 <;> omega

theorem dyadic_ladder (j : ℕ) : Ladder (2^j) (5*2^j-2) := by
  induction j with
  | zero => exact first_ladder
  | succ j ih =>
    have p : 0<2^j := by positivity
    have eq : 5*2^j-2+2=5*2^j := by omega
    have h := double_ladder p eq ih
    rw [pow_succ]
    convert h using 1 <;> omega

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.Ladder
#print axioms Green51NestedRootSizes.first_ladder
#print axioms Green51NestedRootSizes.double_ladder
#print axioms Green51NestedRootSizes.dyadic_ladder
