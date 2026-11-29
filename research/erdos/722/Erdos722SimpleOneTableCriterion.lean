import Erdos722IncidentCharacterPlacement
import Erdos722OneTableDescent
import Erdos722LocalSimpleEditParity

/-! # Exact one-edit criterion for subgroups with two simple defining rows -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def Within (hd : 3≤d) (a : AllFillings d) (r : ℕ) (K : Subgroup (Perm (Fin (4*2^d)))) :=
  ∃ b : AllFillings d,(changed a b).card≤r ∧ automorphisms (design d hd b)=K

theorem matrix_pull (B : Block d) (a b : CharCode) :
    twoForms (pullMask B (unpack a),pullMask B (unpack b))=(matrix a b).comp (restriction B) := by
  unfold twoForms
  rw [form_pull,form_pull]
  rfl

theorem simple_one_iff (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) {m n : Datum d}
    (mn : (m,n)∈masks d) (sm : Simple m) (sn : Simple n) :
    Within hd (cosets g u) 1 (jointCut g (twoForms (m,n))) ↔ GoodFrame m n := by
  have onto := (forms_onto _).mpr mn
  constructor
  · rintro ⟨f,dist,eq⟩
    have hit := inf_eq_right.mpr (joint_inside hd g u (twoForms (m,n)))
    rw [←eq] at hit
    obtain ⟨B,P,sur,ok,atB⟩ := one_table_necessary hd g u f dist _ onto (hit.trans eq)
    let a := pack (mask ((AddMonoidHom.fst _ _).comp P))
    let b := pack (mask ((AddMonoidHom.snd _ _).comp P))
    have mat : matrix a b=P := by simp only [a,b,matrix,unpack_pack,form_mask];rfl
    have equal := congrArg encode ((matrix_pull B a b).trans ((congrArg (fun t : Word →+ Fibre => t.comp (restriction B)) mat).trans atB))
    simp only [encode_forms,Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl⟩ := equal
    exact (good_pull B _ _).mpr ((local_simple_cut a b (mat ▸ sur) ((pull_simple ..).mp sm) ((pull_simple ..).mp sn)).mp (mat ▸ ok))
  · intro good
    obtain ⟨B,v,w,rfl,rfl⟩ := common_block hd g u mn sm sn
    let a := pack v
    let b := pack w
    have eq : twoForms (pullMask B v,pullMask B w)=(matrix a b).comp (restriction B) := by
      simpa only [a,b,unpack_pack] using matrix_pull B a b
    have sur : Function.Surjective (matrix a b) := by
      intro z
      obtain ⟨x,h⟩ := onto z
      exact ⟨restriction B x,by simpa only [eq,AddMonoidHom.comp_apply] using h⟩
    have ok : LocalCut (matrix a b) := by
      apply (local_simple_cut a b sur (by simpa only [a,unpack_pack] using (pull_simple ..).mp sm)
        (by simpa only [b,unpack_pack] using (pull_simple ..).mp sn)).mpr
      simpa only [a,b,unpack_pack] using (good_pull B v w).mp good
    rw [eq]
    exact one_table hd g u B _ sur ok

#print axioms simple_one_iff
end
end Erdos722.EditRadius
