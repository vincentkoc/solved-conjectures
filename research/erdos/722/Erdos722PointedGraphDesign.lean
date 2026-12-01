import Erdos722AffineCircleSections

/-! Pulling plane equations back through a point permutation gives a
permutation of the circles. Moving one point of a triple to infinity
reduces unique coverage to the affine-line calculation. -/
namespace Erdos722.OvoidSections
open Finset
variable {K : Type*} [Field K] [Fintype K]
open scoped Classical
noncomputable section

def pullsPlanes (N : K → K → K) (e : Equiv.Perm (Label K)) : Prop :=
  ∀ c u v w : K, ∃ C U V W : K,∀ z,onPlane N c u v w (e z) ↔ onPlane N C U V W z

omit [Fintype K] in
theorem pulls_trans {N : K → K → K} {e f : Equiv.Perm (Label K)}
    (he : pullsPlanes N e) (hf : pullsPlanes N f) : pullsPlanes N (e.trans f) := by
  intro c u v w
  obtain ⟨C,U,V,W,h⟩ := hf c u v w
  obtain ⟨A,B,D,E,j⟩ := he C U V W
  exact ⟨A,B,D,E,fun z ↦ (h (e z)).trans (j z)⟩

def design (N : K → K → K) : Finset (Finset (Label K)) := univ.filter (circle N)

theorem circle_transport {N : K → K → K} {e : Equiv.Perm (Label K)} (he : pullsPlanes N e)
    (S : Finset (Label K)) : circle N (e.finsetCongr S) ↔ circle N S := by
  let C := design N
  let m := e.finsetCongr
  have mem (B : Finset (Label K)) : B∈C ↔ circle N B := by simp [C,design]
  have sub : C.map m.symm.toEmbedding⊆C := by
    intro B hB
    have hit : m B∈C := mem_map_equiv.mp hB
    obtain ⟨card,c,u,v,w,eq⟩ := (mem _).mp hit
    obtain ⟨A,U,V,W,h⟩ := he c u v w
    apply (mem _).mpr
    refine ⟨by simpa [m] using card,A,U,V,W,?_⟩
    ext z
    have test : e z∈m B ↔ z∈B := by simp [m,Equiv.finsetCongr_apply]
    rw [← test,eq,mem_cut,mem_cut]
    exact h z
  have eq := eq_of_subset_of_card_le sub (by simp)
  have same : S∈C.map m.symm.toEmbedding ↔ S∈C := by rw [eq]
  rw [mem_map_equiv] at same
  exact (mem _).symm.trans (same.trans (mem _))

theorem three_cover (N : K → K → K)
    (move : ∀ t : Label K,∃ e : Equiv.Perm (Label K),e t=none ∧ pullsPlanes N e) :
    (design N).IsBlockDesign 3 (Fintype.card K+1) := by
  classical
  have mem (B : Finset (Label K)) : B∈design N ↔ circle N B := by simp [design]
  refine ⟨fun B hB ↦ ((mem B).mp hB).1,?_⟩
  intro S hs
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp hs
  obtain ⟨e,ex,he⟩ := move x
  have ny : e y≠none := fun h ↦ xy (e.injective (ex.trans h.symm))
  have nz : e z≠none := fun h ↦ xz (e.injective (ex.trans h.symm))
  obtain ⟨⟨a,b⟩,hy⟩ := Option.ne_none_iff_exists'.mp ny
  obtain ⟨⟨X,Y⟩,hz⟩ := Option.ne_none_iff_exists'.mp nz
  have diff : (a,b)≠(X,Y) := fun h ↦ yz (e.injective (hy.trans ((congrArg some h).trans hz.symm)))
  let m := e.finsetCongr
  have incl (V : Finset (Label K)) : {x,y,z}⊆V ↔ none∈m V ∧ some (a,b)∈m V ∧ some (X,Y)∈m V := by
    rw [←ex,←hy,←hz]
    simp [m,Equiv.finsetCongr_apply,insert_subset_iff,singleton_subset_iff]
  obtain ⟨B,hB,unique⟩ := pointed_unique N a b X Y diff
  refine ⟨m.symm B,⟨(mem _).mpr ((circle_transport he _).mp (by change circle N (m (m.symm B)); rw [m.apply_symm_apply]; exact hB.1)),
    (incl _).mpr (by simpa using hB.2)⟩,?_⟩
  rintro V ⟨hv,sub⟩
  apply m.injective
  rw [m.apply_symm_apply]
  exact unique (m V) ⟨(circle_transport he V).mpr ((mem V).mp hv),(incl _).mp sub⟩

#print axioms pullsPlanes
#print axioms pulls_trans
#print axioms design
#print axioms circle_transport
#print axioms three_cover
end
end Erdos722.OvoidSections
