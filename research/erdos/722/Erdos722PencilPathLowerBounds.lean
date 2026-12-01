import Erdos722BudgetedPencilPaths
import Erdos722ProductSumFiltration

/-! An origin change along a common incident block adds one pure product
after normalization by the initial direction. A pivot preserves the origin. -/
namespace Erdos722.PencilDistances
open CompositumPencils OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K)
variable [Fintype E] [Fintype F]

def fits (x u : K) (n : ℕ) (g : OnePoint K × OnePoint K) : Prop :=
  ∃ y v z w : K,v≠0 ∧ g=finiteFrame y v ∧ ProductSum E F n z ∧ directionProduct E F w ∧
    y=x+u*z ∧ v=u*w

theorem step_products {x u y v z w : K} {g : OnePoint K × OnePoint K}
    (hv : v≠0) (pos : y=x+u*z) (dir : v=u*w) (hw : directionProduct E F w)
    (s : pencilStep (design E∪design F) ∞ (finiteFrame y v) g) :
    ∃ y' v' w' a b : K,v'≠0 ∧ g=finiteFrame y' v' ∧ directionProduct E F w' ∧
      v'=u*w' ∧ a∈E ∧ b∈F ∧ y'=x+u*(z+a*b) := by
  obtain ⟨y',v',nv,rfl⟩ := proper_coordinates s.2.1
  obtain ⟨A,hA,c,hc,d,hd,pc,dc⟩ := (coordinate_step E F hv nv).mp s
  have allowed {i : K} (hi : i∈A) : i∈E ∨ i∈F :=
    hA.elim (fun e ↦ Or.inl (e ▸ hi)) (fun e ↦ Or.inr (e ▸ hi))
  have nd : d≠0 := fun e ↦ nv (by simp [dc,e])
  obtain ⟨a,ha,b,hb,eq⟩ := product_absorb E F hw (allowed hc)
  exact ⟨y',v',w*d,a,b,nv,rfl,direction_step E F hw (allowed hd) nd,by rw [dc,dir,mul_assoc],
    ha,hb,by rw [pc,pos,dir,←eq];ring⟩

theorem lower_fit {x u : K} (hu : u≠0) {n : ℕ} {g : OnePoint K × OnePoint K}
    (h : Within (design E∪design F) ∞ (finiteFrame x u) n g) : fits E F x u n g := by
  induction h with
  | refl => exact ⟨x,u,0,1,hu,rfl,.nil,direction_one E F,by simp,by simp⟩
  | pivot _ step eq ih =>
    obtain ⟨y,v,z,w,hv,rfl,hz,hw,ey,ev⟩ := ih
    obtain ⟨y',v',w',a,b,hv',rfl,hw',ev',_,_,_⟩ := step_products E F hv ey ev hw step
    have same : y=y' := OnePoint.coe_eq_coe.mp eq
    exact ⟨y',v',z,w',hv',rfl,hz,hw',same.symm.trans ey,ev'⟩
  | move _ step ih =>
    obtain ⟨y,v,z,w,hv,rfl,hz,hw,ey,ev⟩ := ih
    obtain ⟨y',v',w',a,b,hv',rfl,hw',ev',ha,hb,ey'⟩ := step_products E F hv ey ev hw step
    exact ⟨y',v',z+a*b,w',hv',rfl,hz.add ha hb,hw',ey',ev'⟩
  | relax _ ih =>
    obtain ⟨y,v,z,w,hv,rfl,hz,hw,ey,ev⟩ := ih
    exact ⟨y,v,z,w,hv,rfl,hz.pad,hw,ey,ev⟩

theorem lower_coordinates {x u y v : K} (hu : u≠0) (n : ℕ)
    (h : Within (design E∪design F) ∞ (finiteFrame x u) n (finiteFrame y v)) :
    (∃ z,ProductSum E F n z ∧ y=x+u*z) ∧ ∃ w,directionProduct E F w ∧ v=u*w := by
  obtain ⟨y',v',z,w,_,eq,hz,hw,ey,ev⟩ := lower_fit E F hu h
  have h₁ : y=y' := OnePoint.coe_eq_coe.mp (congrArg Prod.fst eq)
  have h₂ : y+v=y'+v' := OnePoint.coe_eq_coe.mp (congrArg Prod.snd eq)
  have h₃ : v=v' := by rw [h₁] at h₂;exact add_left_cancel h₂
  exact ⟨⟨z,hz,h₁.trans ey⟩,w,hw,h₃.trans ev⟩

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.fits
#print axioms Erdos722.PencilDistances.step_products
#print axioms Erdos722.PencilDistances.lower_fit
#print axioms Erdos722.PencilDistances.lower_coordinates
