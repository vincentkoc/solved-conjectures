import Erdos722ReversibleCircleGraphs

/-! The plane through the point at infinity and two affine graph points
cuts out their affine line with infinity restored. -/
namespace Erdos722.OvoidSections
open Finset
variable {K : Type*} [Field K] [Fintype K]
open scoped Classical
noncomputable section

def cut (N : K → K → K) (c u v w : K) : Finset (Label K) := univ.filter (onPlane N c u v w)

theorem mem_cut (N : K → K → K) (c u v w : K) (z : Label K) :
    z∈cut N c u v w ↔ onPlane N c u v w z := by simp [cut]

def circle (N : K → K → K) (S : Finset (Label K)) : Prop :=
  S.card=Fintype.card K+1 ∧ ∃ c u v w,S=cut N c u v w

def pointedLine (a b X Y : K) : Finset (Label K) :=
  insert none (univ.image fun t : K ↦ some (a+t*(X-a),b+t*(Y-b)))

theorem line_card (a b X Y : K) (ne : (a,b)≠(X,Y)) :
    (pointedLine a b X Y).card=Fintype.card K+1 := by
  have inj : Function.Injective (fun t : K ↦ some (a+t*(X-a),b+t*(Y-b))) := by
    intro t s eq
    obtain ⟨hx,hy⟩ := Prod.ext_iff.mp (Option.some.inj eq)
    by_cases x : X=a
    · have y : Y-b≠0 := sub_ne_zero.mpr (fun e ↦ ne (Prod.ext x.symm e.symm))
      exact mul_right_cancel₀ y (add_left_cancel hy)
    · exact mul_right_cancel₀ (sub_ne_zero.mpr x) (add_left_cancel hx)
  simp [pointedLine,card_image_of_injective _ inj]

theorem line_points (a b X Y : K) :
    none∈pointedLine a b X Y ∧ some (a,b)∈pointedLine a b X Y ∧ some (X,Y)∈pointedLine a b X Y := by
  refine ⟨mem_insert_self ..,mem_insert_of_mem ?_,mem_insert_of_mem ?_⟩
  · exact mem_image.mpr ⟨0,mem_univ _,by simp⟩
  · exact mem_image.mpr ⟨1,mem_univ _,by simp⟩

theorem line_plane (N : K → K → K) (a b X Y : K) (ne : (a,b)≠(X,Y)) :
    pointedLine a b X Y=cut N (a*(Y-b)-b*(X-a)) (b-Y) (X-a) 0 := by
  ext z
  rcases z with _|⟨x,y⟩
  · simp [pointedLine,cut,onPlane]
  · simp only [pointedLine,mem_insert,Option.some_ne_none,false_or,mem_image,mem_univ,true_and,
      Option.some.injEq,Prod.mk.injEq,mem_cut,onPlane,zero_mul,add_zero]
    constructor
    · rintro ⟨t,rfl,rfl⟩
      ring
    · intro h
      by_cases xeq : X=a
      · subst X
        have byne : Y-b≠0 := sub_ne_zero.mpr (fun e ↦ ne (Prod.ext rfl e.symm))
        have xeq' : (x-a)*(Y-b)=0 := by linear_combination -h
        have same := (mul_eq_zero.mp xeq').resolve_right byne
        refine ⟨(y-b)/(Y-b),?_,?_⟩
        · simp [sub_eq_zero.mp same]
        · field_simp
          ring
      · have ax := sub_ne_zero.mpr xeq
        refine ⟨(x-a)/(X-a),?_,?_⟩
        · field_simp
          ring
        · field_simp
          linear_combination -h

theorem line_subset (N : K → K → K) (a b X Y c u v w : K)
    (inf : none∈cut N c u v w) (first : some (a,b)∈cut N c u v w)
    (last : some (X,Y)∈cut N c u v w) : pointedLine a b X Y⊆cut N c u v w := by
  have wz : w=0 := (mem_cut ..).mp inf
  subst w
  have f : c+u*a+v*b=0 := by simpa [cut,onPlane] using first
  have l : c+u*X+v*Y=0 := by simpa [cut,onPlane] using last
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact inf
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    apply (mem_cut ..).mpr
    change c+u*(a+t*(X-a))+v*(b+t*(Y-b))+0*N _ _=0
    linear_combination (1-t)*f+t*l

theorem pointed_unique (N : K → K → K) (a b X Y : K) (ne : (a,b)≠(X,Y)) :
    ∃! S,circle N S ∧ none∈S ∧ some (a,b)∈S ∧ some (X,Y)∈S := by
  have size := line_card a b X Y ne
  refine ⟨pointedLine a b X Y,⟨⟨size,_,_,_,_,line_plane N a b X Y ne⟩,line_points ..⟩,?_⟩
  rintro S ⟨⟨card,c,u,v,w,rfl⟩,z,first,last⟩
  exact (eq_of_subset_of_card_le (line_subset N a b X Y c u v w z first last) (card.trans size.symm).le).symm

#print axioms cut
#print axioms mem_cut
#print axioms circle
#print axioms pointedLine
#print axioms line_card
#print axioms line_points
#print axioms line_plane
#print axioms line_subset
#print axioms pointed_unique
end
end Erdos722.OvoidSections
