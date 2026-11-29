import Erdos722PlaneQuotientMasks

/-! # The three nonzero characters annihilating a binary plane kernel -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def duals (m n : I → Fibre) : Finset (I → Fibre) := {m,n,m+n}

omit [DecidableEq I] in
theorem form_sum (m n : I → Fibre) : form (m+n)=form m+form n := by
  apply AddMonoidHom.ext
  intro x
  change (∑ i,dot ((m+n) i) (x i))=(∑ i,dot (m i) (x i))+∑ i,dot (n i) (x i)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,dot,Prod.fst_add,Prod.snd_add]
  ring

omit [DecidableEq I] in
theorem form_zero_mask : form (0 : I → Fibre)=0 := by apply AddMonoidHom.ext;intro v;simp [form,dot]

theorem form_injective : Function.Injective (form (I:=I)) := fun _ _ h =>
  (mask_form _).symm.trans ((congrArg mask h).trans (mask_form _))

def pairForm (m n : I → Fibre) : (I → Fibre) →+ Fibre := (form m).prod (form n)

theorem mask_annihilator (m n r : I → Fibre) (onto : Function.Surjective (pairForm m n)) (nz : r≠0) :
    (∀ x,pairForm m n x=0 → form r x=0) ↔ r∈duals m n := by
  constructor
  · intro kills
    let P := pairForm m n
    have ker : P.ker≤(form r).ker := fun _ h => kills _ h
    let f := P.liftOfSurjective onto ⟨form r,ker⟩
    have atP (x : I → Fibre) : f (P x)=form r x := P.liftOfRightInverse_comp_apply _ _ _ _
    have expansion (y : Fibre) : f y=y.1*(f (1,0))+y.2*(f (0,1)) := by
      rcases (by decide +kernel : ∀ w : Fibre,w=0 ∨ w=(1,0) ∨ w=(0,1) ∨ w=(1,0)+(0,1)) y with rfl|rfl|rfl|rfl
      · simp
      · simp
      · simp
      · rw [map_add];simp
    have eq (x : I → Fibre) : form r x=form m x*f (1,0)+form n x*f (0,1) := (atP x).symm.trans (expansion _)
    have bit : ∀ z : ZMod 2,z=0 ∨ z=1 := by decide
    rcases bit (f (1,0)) with h|h <;> rcases bit (f (0,1)) with k|k
    · exact (nz (form_injective (by rw [form_zero_mask];apply AddMonoidHom.ext;intro x;simp only [eq,h,k,mul_zero,add_zero,AddMonoidHom.zero_apply]))).elim
    · have rn : r=n := form_injective (by apply AddMonoidHom.ext;intro x;simp only [eq,h,k,mul_zero,mul_one,zero_add])
      simp [duals,rn]
    · have rm : r=m := form_injective (by apply AddMonoidHom.ext;intro x;simp only [eq,h,k,mul_one,mul_zero,add_zero])
      simp [duals,rm]
    · have rs : r=m+n := form_injective (by apply AddMonoidHom.ext;intro x;simp only [eq,h,k,mul_one,form_sum,AddMonoidHom.add_apply])
      simp [duals,rs]
  · intro h v eq
    have a : form m v=0 := congrArg Prod.fst eq
    have b : form n v=0 := congrArg Prod.snd eq
    simp only [duals,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact a
    · exact b
    · simp only [form_sum,AddMonoidHom.add_apply,a,b,add_zero]

#print axioms mask_annihilator
end
end Erdos722.PlaneSpectrum
