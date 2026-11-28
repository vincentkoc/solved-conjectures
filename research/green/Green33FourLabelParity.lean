import Mathlib

/-! Consistency of binary four-variable equations, expressed by parity on row subsets. -/
open Finset
open scoped BigOperators
namespace Green33TwoSheetTrades

structure FourLabels (C : Type*) where
  a : C
  b : C
  d : C
  e : C

namespace FourLabels
variable {C : Type*} [DecidableEq C]

def read (r : FourLabels C) (f : C → ZMod 2) : ZMod 2 :=
  f r.a+f r.b+f r.d+f r.e

/-- The coordinate at a label counts its occurrences modulo two. -/
def incidence (r : FourLabels C) : C → ZMod 2 :=
  Pi.single r.a 1+Pi.single r.b 1+Pi.single r.d 1+Pi.single r.e 1

theorem eval_incidence [Fintype C] (r : FourLabels C) (f : C → ZMod 2) :
    Fintype.linearCombination (ZMod 2) f r.incidence=r.read f := by
  simp [incidence,read]
end FourLabels

private theorem restrict_bits {I V : Type*} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V]
    (w : I → ZMod 2) (v : I → V) :
    Fintype.linearCombination (ZMod 2) v w=∑ i ∈ univ.filter (fun i => w i=1),v i := by
  rw [Fintype.linearCombination_apply,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ t : ZMod 2, t=0 ∨ t=1 from by decide) (w i) with h|h <;> simp [h]

/-- A system has an assignment precisely when every subfamily using
each label evenly has right-hand sides summing to zero. -/
theorem parity_alternative {C I : Type*} [Fintype C] [Fintype I] [DecidableEq C]
    (r : I → FourLabels C) (b : I → ZMod 2) :
    (∃ f : C → ZMod 2, ∀ i, (r i).read f=b i) ↔
      ∀ D : Finset I, (∑ i ∈ D,(r i).incidence)=0 → (∑ i ∈ D,b i)=0 := by
  classical
  constructor
  · rintro ⟨f,sol⟩ D h
    let L := Fintype.linearCombination (ZMod 2) f
    have eq := congrArg L h
    simpa only [map_sum,map_zero,L,FourLabels.eval_incidence,sol] using eq
  · intro consistent
    let A := Fintype.linearCombination (ZMod 2) (fun i => (r i).incidence)
    let B := Fintype.linearCombination (ZMod 2) b
    have represent : B ∈ LinearMap.range A.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro w hw
      let D := univ.filter fun i => w i=1
      have zero : A w=0 := hw
      exact (restrict_bits w b).trans (consistent D ((restrict_bits w _).symm.trans zero))
    obtain ⟨L,eq⟩ := represent
    refine ⟨fun x => L (Pi.single x 1),?_⟩
    intro i
    have e := DFunLike.congr_fun eq (Pi.single i 1)
    change L (A (Pi.single i 1))=B (Pi.single i 1) at e
    simpa only [A,B,Fintype.linearCombination_apply_single,one_smul,FourLabels.incidence,
      map_add,FourLabels.read] using e
#print axioms parity_alternative
end Green33TwoSheetTrades
