import Erdos722JointTranslationScalars

/-! An affine frame walk changes the normalized origin by an element of
the compositum and its direction by a product of units of the two fields. -/
namespace Erdos722.CompositumPencils
variable {K : Type*} [Field K] (E F : Subfield K)

def directionProduct (w : K) := ∃ a∈E,a≠0 ∧ ∃ b∈F,b≠0 ∧ w=a*b

theorem direction_one : directionProduct E F 1 :=
  ⟨1,E.one_mem,one_ne_zero,1,F.one_mem,one_ne_zero,(one_mul _).symm⟩

theorem direction_step {w a : K} (hw : directionProduct E F w) (ha : a∈E ∨ a∈F) (nz : a≠0) :
    directionProduct E F (w*a) := by
  obtain ⟨r,hr,nr,s,hs,ns,rfl⟩ := hw
  rcases ha with h|h
  · exact ⟨r*a,E.mul_mem hr h,mul_ne_zero nr nz,s,hs,ns,by ring⟩
  · exact ⟨r,hr,nr,s*a,F.mul_mem hs h,mul_ne_zero ns nz,mul_assoc ..⟩

theorem direction_join {w : K} (hw : directionProduct E F w) : w∈E⊔F := by
  obtain ⟨a,ha,_,b,hb,_,rfl⟩ := hw
  exact (E⊔F).mul_mem ((show E≤E⊔F from le_sup_left) ha) ((show F≤E⊔F from le_sup_right) hb)

theorem frame_invariants {x u y v : K} (h : Walk E F x u y v) :
    (∃ t∈E⊔F,y=x+u*t) ∧ ∃ w,directionProduct E F w ∧ v=u*w := by
  induction h with
  | refl => exact ⟨⟨0,(E⊔F).zero_mem,by simp⟩,1,direction_one E F,by simp⟩
  | @shift y v a _ ha ih =>
    obtain ⟨⟨t,ht,ey⟩,w,hw,ev⟩ := ih
    have hj : a∈E⊔F := ha.elim (fun h ↦ (show E≤E⊔F from le_sup_left) h) (fun h ↦ (show F≤E⊔F from le_sup_right) h)
    exact ⟨⟨t+w*a,(E⊔F).add_mem ht ((E⊔F).mul_mem (direction_join E F hw) hj),by rw [ey,ev];ring⟩,w,hw,ev⟩
  | @scale y v a _ ha nz ih =>
    obtain ⟨hpos,w,hw,ev⟩ := ih
    exact ⟨hpos,w*a,direction_step E F hw ha nz,by rw [ev,mul_assoc]⟩

theorem frame_walk_iff [Fintype K] {x u y v : K} : Walk E F x u y v ↔
    (∃ t∈E⊔F,y=x+u*t) ∧ ∃ w,directionProduct E F w ∧ v=u*w := by
  refine ⟨frame_invariants E F,?_⟩
  rintro ⟨⟨t,ht,rfl⟩,w,⟨a,ha,na,b,hb,nb,rfl⟩,rfl⟩
  have start := join_shifts E F ht x u
  simpa only [mul_assoc] using (start.scale (Or.inl ha) na).scale (Or.inr hb) nb

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.directionProduct
#print axioms Erdos722.CompositumPencils.direction_one
#print axioms Erdos722.CompositumPencils.direction_step
#print axioms Erdos722.CompositumPencils.direction_join
#print axioms Erdos722.CompositumPencils.frame_invariants
#print axioms Erdos722.CompositumPencils.frame_walk_iff
