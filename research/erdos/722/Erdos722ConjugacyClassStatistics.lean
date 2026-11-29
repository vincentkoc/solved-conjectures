import Erdos722FixedConjugacyLevels
import Erdos722NonconjugateSteinerFamilies

/-! # Reading the rank and edit distance from an unmarked group class -/

namespace Erdos722.ConjugacyMultiplicity
open Equiv Finset Module FourPoint ThreeColourRows SlopeCensus MotionNormalizer ConjugacyCensus
noncomputable section
variable {d : ℕ}

def residualAxes (p : Parts) : Fin 3 → ℕ :=
  let a := p.relation+p.minimum
  ![a,a+p.middleGap,a+p.middleGap+p.upperGap]

def indexExponent (p : Parts) := 2*p.core+axisSum p

def editCount (p : Parts) := if p.core=0 then ∑ i : Fin 3,(residualAxes p i+1)/2 else (indexExponent p+1)/2

theorem read_key (z : Coordinates d) {k a b c h : ℕ} (keyEq : key z=(k,a,b,c,h)) :
    (code z).1.core=k ∧ ∃ r : Perm (Fin 3),∀ i,residualAxes (code z).1 i=(![a,b,c] : Fin 3 → ℕ) (r i) := by
  let p := (code z).1
  let f : Fin 3 → ℕ := ![k+a,k+b,k+c]
  have eq := (stamp_code z).trans (signature_of_key z keyEq)
  have core : p.core=k := congrArg Prod.fst eq
  refine ⟨core,Tuple.sort f,fun i => ?_⟩
  have atSite := congrFun (congrArg (fun sig : Signature => sig.2.2) eq) i
  have translate (j : Fin 3) : f j=k+(![a,b,c] : Fin 3 → ℕ) j := by fin_cases j <;> rfl
  have left (j : Fin 3) : (stamp p).2.2 j=p.core+residualAxes p j := by
    fin_cases j <;> dsimp [stamp,residualAxes] <;> omega
  change (stamp p).2.2 i=f (Tuple.sort f i) at atSite
  rw [left,core,translate] at atSite
  exact Nat.add_left_cancel atSite

theorem axis_sum_eq (p : Parts) : (∑ i : Fin 3,residualAxes p i)=axisSum p := by
  rw [Fin.sum_univ_three]
  dsimp [residualAxes,axisSum]
  omega

theorem read_geometry (z : Coordinates d) :
    finrank F ((allRows d z).1)=indexExponent (code z).1 ∧ rowCost (allRows d z).1=editCount (code z).1 := by
  rcases eq : key z with ⟨k,a,b,c,h⟩
  obtain ⟨core,r,axes⟩ := read_key z eq
  let f : Fin 3 → ℕ := ![a,b,c]
  have sums (φ : ℕ → ℕ) : (∑ i : Fin 3,φ (residualAxes (code z).1 i))=φ a+φ b+φ c := by
    calc
      _ = ∑ i : Fin 3,(φ ∘ f) (r i) := sum_congr rfl (fun i _ => congrArg φ (axes i))
      _ = ∑ i : Fin 3,(φ ∘ f) i := Equiv.sum_comp r _
      _ = _ := by rw [Fin.sum_univ_three];rfl
  have sum : axisSum (code z).1=a+b+c := (axis_sum_eq _).symm.trans (sums id)
  have rk : indexExponent (code z).1=2*k+a+b+c := by unfold indexExponent;rw [sum,core];omega
  obtain ⟨rank,cost⟩ := profile_geometry z
  rw [eq] at rank cost
  refine ⟨rank.trans rk.symm,?_⟩
  rw [cost,editCount,core,rk]
  by_cases zero : k=0
  · simp only [costKey,zero]
    exact (sums (fun n => (n+1)/2)).symm
  · simp [costKey,zero]

#print axioms read_key
#print axioms read_geometry
end
end Erdos722.ConjugacyMultiplicity
