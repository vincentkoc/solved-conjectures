import Erdos722TwoCharacterLocalLine

/-! # Compressing a binary plane kernel to one constraint or two distinct lines -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions IndexFourMotions
variable {X I : Type*} [AddCommGroup X]

private theorem line_description (L : X →+ Fibre) (T : AddSubgroup X) (inside : L.ker≤T)
    {w z : X} (win : w∈T) (nz : L w≠0) (out : z∉T) :
    ∃ c : Fibre,c≠0 ∧ ∀ x,x∈T ↔ dot c (L x)=0 := by
  have pull (x : X) : L x∈T.map L ↔ x∈T := by
    refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
    rintro ⟨y,hy,eq⟩
    have h : x-y∈L.ker := by change L (x-y)=0;rw [map_sub,eq,sub_self]
    have add := T.add_mem (inside h) hy
    simpa only [sub_add_cancel] using add
  obtain ⟨c,n,perp⟩ := perpendicular_line (L w) nz
  exact ⟨c,n,fun x => (pull x).symm.trans ((plane_line (T.map L) nz ((pull w).mpr win)
    (fun m => out ((pull z).mp m)) _).trans (perp _).symm)⟩

/-- No finiteness hypothesis on the constraint family is required. In the second case
the two constraints cut different lines in the same four-element quotient. -/
theorem compress (L : X →+ Fibre) (onto : Function.Surjective L) (T : I → AddSubgroup X)
    (cut : ∀ x,(∀ i,x∈T i) ↔ L x=0) :
    (∃ i,∀ x,x∈T i ↔ L x=0) ∨
    ∃ i j : I,i≠j ∧ ∃ c e : Fibre,c≠0 ∧ e≠0 ∧ c≠e ∧
      (∀ x,x∈T i ↔ dot c (L x)=0) ∧ (∀ x,x∈T j ↔ dot e (L x)=0) ∧
      ∀ x,L x=0 ↔ x∈T i ∧ x∈T j := by
  classical
  by_cases single : ∃ i,∀ x,x∈T i ↔ L x=0
  · exact Or.inl single
  right
  have inside (i : I) : L.ker≤T i := fun x h => (cut x).mpr h i
  have extra (i : I) : ∃ w,w∈T i ∧ L w≠0 := by
    by_contra! none
    exact single ⟨i,fun x => ⟨none x,fun h => (cut x).mpr h i⟩⟩
  have fails (x : X) (nz : L x≠0) : ∃ i,x∉T i := by
    exact Classical.not_forall.mp (fun all => nz ((cut x).mp all))
  obtain ⟨z,hz⟩ := onto (1,0)
  obtain ⟨i,bad⟩ := fails z (by rw [hz];decide)
  obtain ⟨w,good,nz⟩ := extra i
  obtain ⟨c,cn,atI⟩ := line_description L _ (inside i) good nz bad
  obtain ⟨j,out⟩ := fails w nz
  obtain ⟨u,uin,un⟩ := extra j
  obtain ⟨e,en,atJ⟩ := line_description L _ (inside j) uin un out
  have diff : c≠e := fun eq => out ((atJ w).mpr (eq ▸ (atI w).mp good))
  refine ⟨i,j,fun ij => out (ij ▸ good),c,e,cn,en,diff,atI,atJ,fun x => ⟨?_,?_⟩⟩
  · exact fun h => ⟨(cut x).mpr h i,(cut x).mpr h j⟩
  · rintro ⟨hi,hj⟩
    exact (by decide +kernel : ∀ c e y : Fibre,c≠0 → e≠0 → c≠e →
      dot c y=0 → dot e y=0 → y=0) c e (L x) cn en diff ((atI x).mp hi) ((atJ x).mp hj)

#print axioms compress
end Erdos722.PlaneSpectrum
