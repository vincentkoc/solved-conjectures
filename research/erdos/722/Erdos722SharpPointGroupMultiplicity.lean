import Erdos722IntrinsicStatisticsFibres
import Erdos722LargestFixedStatisticsLevel
import Erdos722FixedMultiplicityGrowth

/-! # Sharp multiplicity of indistinguishable point-group statistics -/
namespace Erdos722.ConjugacyMultiplicity
open Equiv Filter Finset FourPoint QuadCompletion QuadSwitch LatinFillings MaximalMotions
  EditSpectrum IndexTwoMotions PathTransport ThreeColourRows SlopeCensus MotionNormalizer
  ConjugacyCensus SteinerConjugacy
open scoped Topology
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))

/-- Full point-permutation conjugacy classes having a representative with the three literal statistics. -/
def ClassFibre (o c e : ℕ) := {q : Quotient (groupConjugacy hd g u) //
  ∃ H : Attainable hd g u,Quotient.mk _ H=q ∧ HasStatistics hd g u H o c e}

theorem fixed_statistics {o c e : ℕ} (H K : Attainable hd g u) (ref : HasStatistics hd g u K o c e) :
    HasStatistics hd g u H o c e ↔ (groupCode hd g u H).1.core=(groupCode hd g u K).1.core ∧
      axisSum (groupCode hd g u H).1=axisSum (groupCode hd g u K).1 ∧
      editCount (groupCode hd g u H).1=editCount (groupCode hd g u K).1 := by
  constructor
  · intro h;exact (same_statistics hd g u H K).mp ⟨o,c,e,h,ref⟩
  · intro eq
    obtain ⟨o',c',e',h,k⟩ := (same_statistics hd g u H K).mpr eq
    obtain ⟨rfl,rfl,dist⟩ := ref
    obtain ⟨rfl,rfl,dist'⟩ := k
    rwa [←dist'.unique dist]

def classFibreEquiv {o c e : ℕ} (K : Attainable hd g u) (ref : HasStatistics hd g u K o c e) :
    ClassFibre hd g u o c e ≃ Fibre d (groupCode hd g u K).1.core
      (axisSum (groupCode hd g u K).1) (editCount (groupCode hd g u K).1) := by
  apply Equiv.subtypeEquiv (conjugacyClasses hd g u)
  intro q
  induction q using Quotient.inductionOn with
  | _ H =>
    change (∃ J : Attainable hd g u,Quotient.mk _ J=Quotient.mk _ H ∧ HasStatistics hd g u J o c e) ↔ _
    change _ ↔ (groupCode hd g u H).1.core=(groupCode hd g u K).1.core ∧
      axisSum (groupCode hd g u H).1=axisSum (groupCode hd g u K).1 ∧
      editCount (groupCode hd g u H).1=editCount (groupCode hd g u K).1
    constructor
    · rintro ⟨J,eq,h⟩
      have codes : groupCode hd g u J=groupCode hd g u H := Quotient.exact eq
      rw [←codes]
      exact (fixed_statistics hd g u J K ref).mp h
    · intro h
      exact ⟨H,rfl,(fixed_statistics hd g u H K ref).mpr h⟩

theorem classFibre_bound (o c e : ℕ) :
    Nat.card (ClassFibre hd g u o c e)≤partitionCount (d-1) := by
  by_cases empty : IsEmpty (ClassFibre hd g u o c e)
  · rw [Nat.card_of_isEmpty];omega
  obtain ⟨q⟩ := not_isEmpty_iff.mp empty
  obtain ⟨H,_,ref⟩ := q.2
  rw [Nat.card_congr (classFibreEquiv hd g u H ref)]
  exact fibre_bound _ _ _ _ (by omega)

theorem sharp_witness :
    ∃ H : Attainable hd g u, let o := Nat.card H.1
      let c := centralOrder d 1
      let e := (2+(d-1)+1)/2
      HasStatistics hd g u H o c e ∧ o*2^(d+1)=4^(d+1) ∧
        Nat.card (ClassFibre hd g u o c e)=partitionCount (d-1) := by
  obtain ⟨N,rfl⟩ : ∃ N,d=1+N := ⟨d-1,by omega⟩
  let p := assemble 1 N N (by omega) ⟨⟨0,0,N,0⟩,by simp [mass,residual]⟩
  obtain ⟨H,code,design⟩ := realized_classes hd g u p.1
  have core : (groupCode hd g u H).1.core=1 := by rw [code];exact p.2.1
  have axes : axisSum (groupCode hd g u H).1=N := by rw [code];exact p.2.2
  have edit : editCount (groupCode hd g u H).1=(2+N+1)/2 := by simp [editCount,indexExponent,core,axes]
  have data := intrinsic_data hd g u H
  dsimp only at data
  obtain ⟨mass,cent,dist⟩ := data
  rw [indexExponent,core,axes] at mass
  rw [core] at cent
  rw [edit] at dist
  have ref : HasStatistics hd g u H (Nat.card H.1) (centralOrder (1+N) 1) ((2+N+1)/2) := ⟨rfl,cent,dist⟩
  refine ⟨H,?_⟩
  dsimp only
  rw [show 1+N-1=N by omega]
  refine ⟨ref,?_,?_⟩
  · calc _ = Nat.card H.1 * 2^(2*1+N) := congrArg (fun t : ℕ => Nat.card H.1 * 2^t) (by omega)
         _ = _ := mass
  · rw [Nat.card_congr (classFibreEquiv hd g u H ref),core,axes,edit]
    exact maximizer N

theorem explicit_maximizer :
    Nat.card (ClassFibre hd g u (2^(d+1)) (centralOrder d 1) ((d+2)/2))=partitionCount (d-1) := by
  obtain ⟨H,_,mass,size⟩ := sharp_witness hd g u
  have sq : 2^(d+1)*2^(d+1)=4^(d+1) := by rw [←mul_pow];rfl
  have order : Nat.card H.1=2^(d+1) := Nat.eq_of_mul_eq_mul_right (by positivity) (mass.trans sq.symm)
  rwa [order,show 2+(d-1)+1=d+2 by omega] at size

/-- Maximum over all actual orders, full centralizer orders, and least edit distances. -/
theorem greatest_class_multiplicity :
    IsGreatest {n : ℕ | ∃ o c e,n=Nat.card (ClassFibre hd g u o c e)} (partitionCount (d-1)) := by
  obtain ⟨H,_,_,size⟩ := sharp_witness hd g u
  exact ⟨⟨_,_,_,size.symm⟩,by rintro _ ⟨o,c,e,rfl⟩;exact classFibre_bound ..⟩

def largestMultiplicity := sSup {n : ℕ | ∃ o c e,n=Nat.card (ClassFibre hd g u o c e)}

theorem largest_eq : largestMultiplicity hd g u=partitionCount (d-1) :=
  (greatest_class_multiplicity hd g u).csSup_eq

theorem largest_limit (G : ∀ d,Gauge d) (U : ∀ d,BlockOffsets (cubeRule d)) :
    Tendsto (fun d : ℕ => (if hd : 3≤d then (largestMultiplicity hd (G d) (U d):ℝ) else 0)/(d:ℝ)^3)
      atTop (𝓝 (1/108 : ℝ)) := by
  apply multiplicity_limit.congr'
  filter_upwards [eventually_ge_atTop 3] with d hd
  rw [dif_pos hd,largest_eq]

#print axioms explicit_maximizer
#print axioms largest_limit
#print axioms classFibreEquiv
#print axioms sharp_witness
#print axioms greatest_class_multiplicity
end
end Erdos722.ConjugacyMultiplicity
