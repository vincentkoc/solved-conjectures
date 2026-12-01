import Erdos722SharedAffinePencilBlocks

/-! Connectivity uses only the two unlabelled sets of design blocks. A move
puts both ordered pairs in one block through the prescribed point. -/
namespace Erdos722.CompositumPencils
open Finset OnePoint SublinePencils
open scoped Classical

abbrev connected {V : Type*} (D : Finset (Finset V)) (t : V) :=
  Relation.ReflTransGen (pencilStep D t)

theorem share_union {V : Type*} [DecidableEq V] (D C : Finset (Finset V)) (t : V) (f g : V×V) :
    shareBlock (D∪C) t f g ↔ shareBlock D t f g ∨ shareBlock C t f g := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact (mem_union.mp hB).imp (fun hm ↦ ⟨B,hm,h⟩) (fun hm ↦ ⟨B,hm,h⟩)
  · rintro (⟨B,hB,h⟩|⟨B,hB,h⟩)
    · exact ⟨B,mem_union_left _ hB,h⟩
    · exact ⟨B,mem_union_right _ hB,h⟩

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K) [Fintype E] [Fintype F]

omit [DecidableEq K] [Fintype K] in
theorem proper_coordinates {g : OnePoint K × OnePoint K} (hg : properFrame ∞ g) :
    ∃ y v : K,v≠0 ∧ g=finiteFrame y v := by
  rcases g with ⟨a,b⟩
  cases a with
  | infty => exact (hg.1 rfl).elim
  | coe a =>
    cases b with
    | infty => exact (hg.2.1 rfl).elim
    | coe b =>
      refine ⟨a,b-a,sub_ne_zero.mpr (fun e ↦ hg.2.2 (congrArg OnePoint.some e.symm)),?_⟩
      simp [finiteFrame]

theorem coordinate_step {x u y v : K} (hu : u≠0) (hv : v≠0) :
    pencilStep (design E∪design F) ∞ (finiteFrame x u) (finiteFrame y v) ↔
      ∃ A : Subfield K,(A=E ∨ A=F) ∧ ∃ a∈A,∃ b∈A,y=x+u*a ∧ v=u*b := by
  simp only [pencilStep,proper_finite,share_union,same_scalar_frame _ hu]
  constructor
  · rintro ⟨_,_,(h|h)⟩
    · exact ⟨E,Or.inl rfl,h⟩
    · exact ⟨F,Or.inr rfl,h⟩
  · rintro ⟨A,(rfl|rfl),h⟩
    · exact ⟨hu,hv,Or.inl h⟩
    · exact ⟨hu,hv,Or.inr h⟩

omit [DecidableEq K] [Fintype K] [Fintype E] [Fintype F] in
theorem walk_unit {x u y v : K} (hu : u≠0) (h : Walk E F x u y v) : v≠0 := by
  obtain ⟨_,_,⟨a,_,na,b,_,nb,rfl⟩,rfl⟩ := frame_invariants E F h
  exact mul_ne_zero hu (mul_ne_zero na nb)

theorem walk_connected {x u y v : K} (hu : u≠0) (h : Walk E F x u y v) :
    connected (design E∪design F) ∞ (finiteFrame x u) (finiteFrame y v) := by
  induction h with
  | refl => exact .refl
  | @shift y v a h ha ih =>
    have hv := walk_unit E F hu h
    apply ih.tail ((coordinate_step E F hv hv).mpr ?_)
    rcases ha with ha|ha
    · exact ⟨E,Or.inl rfl,a,ha,1,E.one_mem,rfl,(mul_one _).symm⟩
    · exact ⟨F,Or.inr rfl,a,ha,1,F.one_mem,rfl,(mul_one _).symm⟩
  | @scale y v a h ha nz ih =>
    have hv := walk_unit E F hu h
    apply ih.tail ((coordinate_step E F hv (mul_ne_zero hv nz)).mpr ?_)
    rcases ha with ha|ha
    · exact ⟨E,Or.inl rfl,0,E.zero_mem,a,ha,by simp,rfl⟩
    · exact ⟨F,Or.inr rfl,0,F.zero_mem,a,ha,by simp,rfl⟩

theorem connected_coordinates {x u : K} (hu : u≠0) {g : OnePoint K×OnePoint K}
    (h : connected (design E∪design F) ∞ (finiteFrame x u) g) :
    ∃ y v : K,Walk E F x u y v ∧ g=finiteFrame y v := by
  induction h with
  | refl => exact ⟨x,u,.refl,rfl⟩
  | @tail f g _ step ih =>
    obtain ⟨y,v,walk,rfl⟩ := ih
    obtain ⟨z,w,hw,rfl⟩ := proper_coordinates step.2.1
    obtain ⟨A,side,a,ha,b,hb,ez,ew⟩ := (coordinate_step E F (walk_unit E F hu walk) hw).mp step
    have nb : b≠0 := fun e ↦ hw (by simp [ew,e])
    have allow {k : K} (hk : k∈A) : k∈E ∨ k∈F := side.elim (fun eq ↦ Or.inl (eq ▸ hk)) (fun eq ↦ Or.inr (eq ▸ hk))
    exact ⟨z,w,by simpa only [←ez,←ew] using (walk.shift (allow ha)).scale (allow hb) nb,rfl⟩

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.connected
#print axioms Erdos722.CompositumPencils.share_union
#print axioms Erdos722.CompositumPencils.proper_coordinates
#print axioms Erdos722.CompositumPencils.coordinate_step
#print axioms Erdos722.CompositumPencils.walk_unit
#print axioms Erdos722.CompositumPencils.walk_connected
#print axioms Erdos722.CompositumPencils.connected_coordinates
