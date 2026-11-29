import Green51RadialDistanceCapacity

/-! # A missing near-antipodal even distance excludes neighbouring reflected layers -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Green51SymmetricLayers
open scoped Classical

theorem swap {n d i j : ℕ} (h : Feasible n d i j) : Feasible n d j i := by
  obtain ⟨a,b,c,l,r,w,lim⟩ := h
  exact ⟨b,a,c,r,l,by omega,by omega⟩

theorem complement_pair {n d i j : ℕ} (h : Feasible n d i j) : Feasible n (n-d) i (n-j) := by
  obtain ⟨a,b,c,l,r,w,lim⟩ := h
  exact ⟨c,n-(a+b+c),a,by omega,by omega,by omega,by omega⟩

theorem nested_pair {n t i : ℕ} (room : i+t ≤ n) : Feasible n t i (i+t) :=
  ⟨0,t,i,by omega,by omega,by omega,by omega⟩

theorem consecutive_pair {n u i : ℕ} (lo : u ≤ i) (room : i+u+1 ≤ n) :
    Feasible n (2*u+1) i (i+1) :=
  ⟨u,u+1,i-u,by omega,by omega,by omega,by omega⟩

theorem duplicate_blocks {n t s : ℕ} {S : Finset ℕ} (avoid : Avoids n (n-t) S)
    {i j : ℕ} (both : i ∈ lowTail (s+1) S ∩ highTail n (s+1) S) (edge : Feasible n t i j) :
    j ∉ lowTail (s+1) S ∪ highTail n (s+1) S := by
  have lo := (mem_filter.mp (mem_inter.mp both).1).2
  have hi := (mem_filter.mp (mem_inter.mp both).2).2
  intro hj
  rcases mem_union.mp hj with p|p
  · exact avoid j (mem_filter.mp p).2 (n-i) hi (complement_pair (swap edge))
  · exact avoid i lo (n-j) (mem_filter.mp p).2 (complement_pair edge)

end Green51RadialBoundary

#print axioms Green51RadialBoundary.swap
#print axioms Green51RadialBoundary.complement_pair
#print axioms Green51RadialBoundary.nested_pair
#print axioms Green51RadialBoundary.consecutive_pair
#print axioms Green51RadialBoundary.duplicate_blocks
