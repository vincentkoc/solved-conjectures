import Erdos722IndependentRowFrames
import Erdos722ForbiddenPointGroupPairs

/-! # At most six independent row frames per forbidden point subgroup -/
namespace Erdos722.IndexFourMotions
open Equiv Finset FourPoint MaximalMotions IndexTwoMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

theorem pair_injective : Function.Injective (coordinatePair (d:=d)) := by
  intro m n eq
  have h (i : Option (Fin d)) := congrArg (fun L => rowMap L (Pi.single i 1)) eq
  funext j i
  have e := h i
  simp only [read_pair,read_single] at e
  fin_cases j
  · exact congrArg (fun x : Fibre×Fibre => x.1.1) e
  · exact congrArg (fun x : Fibre×Fibre => x.1.2) e
  · exact congrArg (fun x : Fibre×Fibre => x.2.1) e
  · exact congrArg (fun x : Fibre×Fibre => x.2.2) e

theorem equal_kernel (g : Gauge d) {F G : Datum d →+ Fibre} (eq : jointCut g F=jointCut g G)
    (x : Datum d) : F x=0 ↔ G x=0 :=
  (joint_mem g F x).symm.trans (eq ▸ joint_mem g G x)

def independentOutputs := (univ : Finset (Fibre×Fibre)).filter fun p => p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2

theorem six_outputs : independentOutputs.card=6 := by decide +kernel

theorem comparison_outputs {X : Type*} [AddCommGroup X] (F G : X →+ Fibre)
    (ker : ∀ x,F x=0 ↔ G x=0) {a b : X} (one : F a=(1,0)) (two : F b=(0,1)) :
    (G a,G b)∈independentOutputs := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun h => (by decide : ((1,0):Fibre)≠0) (one ▸ (ker _).mpr h),
    fun h => (by decide : ((0,1):Fibre)≠0) (two ▸ (ker _).mpr h),?_⟩
  intro eq
  have h := (ker (a-b)).mpr ((map_sub ..).trans (sub_eq_zero.mpr eq))
  rw [map_sub,one,two] at h
  exact (by decide : ((1,0):Fibre)-(0,1)≠0) h

theorem pair_determines {X : Type*} [AddCommGroup X] (F G J : X →+ Fibre)
    (g : ∀ x,F x=0 ↔ G x=0) (j : ∀ x,F x=0 ↔ J x=0) {a b : X}
    (one : F a=(1,0)) (two : F b=(0,1)) (ea : G a=J a) (eb : G b=J b) : G=J := by
  ext x : 1
  have repr : ∃ r : X,F x=F r ∧ G r=J r := by
    have cases : ∀ y : Fibre,y=0 ∨ y=(1,0) ∨ y=(0,1) ∨ y=(1,0)+(0,1) := by decide +kernel
    rcases cases (F x) with h|h|h|h
    · exact ⟨0,h.trans (map_zero _).symm,by simp⟩
    · exact ⟨a,h.trans one.symm,ea⟩
    · exact ⟨b,h.trans two.symm,eb⟩
    · exact ⟨a+b,by rw [map_add,one,two,h],by rw [map_add,map_add,ea,eb]⟩
  obtain ⟨r,eq,same⟩ := repr
  have diff : F (x-r)=0 := (map_sub ..).trans (sub_eq_zero.mpr eq)
  have u := (g _).mp diff
  have v := (j _).mp diff
  rw [map_sub,sub_eq_zero] at u v
  exact u.trans (same.trans v.symm)

#print axioms pair_injective
#print axioms six_outputs
#print axioms pair_determines
end
end Erdos722.IndexFourMotions
