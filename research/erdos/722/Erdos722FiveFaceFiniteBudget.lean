import Erdos722FiveFaceTraceBudget
import Erdos722FiveFaceBinomials
import Erdos722FiveFaceRationalBudget

/-! The exact design incidence equations discharge the finite binomial
budget at every admissible order at least 21. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
noncomputable section

private theorem evaluate_budget (w s b m : ℕ) (hs : 4*s=w+16)
    (hb : 20*b=(w+16)*(w+5)) (hm : 2*m=w+16) :
    (m:ℝ)*((b:ℝ)^2*binomialMatchCost (w+17) 5+4*(s:ℝ)^2*binomialMatchCost (w+17) 4)=
      fiveFaceBound w := by
  have sR : 4*(s:ℝ)=w+16 := by exact_mod_cast hs
  have bR : 20*(b:ℝ)=((w:ℝ)+16)*(w+5) := by exact_mod_cast hb
  have mR : 2*(m:ℝ)=w+16 := by exact_mod_cast hm
  rw [five_free_match_cost,four_free_match_cost,
    show (s:ℝ)=((w:ℝ)+16)/4 by linarith only [sR],
    show (b:ℝ)=((w:ℝ)+16)*(w+5)/20 by linarith only [bR],
    show (m:ℝ)=((w:ℝ)+16)/2 by linarith only [mR]]
  rfl

theorem five_face_budget {v : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign 2 5)
    {A U : Finset (Fin v)} (ha : A∈D) (sub : U⊆A) (face : U.card=4) (hv : 21≤v) :
    ((v-U.card)/2:ℕ)*binomialTraceCost D U 2 5<1 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hv
  let s := (21+w-5)/4
  obtain ⟨single,hs,hb⟩ := five_face_rows design ha sub face hv
  have seq : 4*s=w+16 := by dsimp [s];omega
  have beq : 20*(traceFibre D U ∅).card=(w+16)*(w+5) := by
    simpa only [show 21+w-5=w+16 by omega,show 21+w-16=w+5 by omega] using hb
  have meq : 2*((w+17)/2)=w+16 := by omega
  rw [five_face_trace_cost D U face s single,face,show 21+w-4=w+17 by omega,
    evaluate_budget w s _ _ seq beq meq]
  exact fiveFaceBound_lt_one _ (by positivity)

#print axioms five_face_budget
end
end Erdos722.CyclicPacking
