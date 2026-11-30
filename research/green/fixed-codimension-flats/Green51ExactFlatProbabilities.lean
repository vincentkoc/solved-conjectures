import Green51SumsetFlatReadout

/-! # Exact dimension probabilities as differences of successive tails -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical Pointwise

noncomputable def exactDimension (n r : ℕ) (p : ℝ) := prob p (univ : Finset (Cube (n+2)))
  (fun A => maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)=n+2-r)

theorem dimension_jump (n r : ℕ) (p : ℝ) (room : r+1≤ n+2) :
    exactDimension n (r+1) p=readout n (r+1) p-readout n r p := by
  let f := fun A : Finset (Cube (n+2)) => if n+2-(r+1)≤ (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)) then (1:ℝ) else 0
  let g := fun A : Finset (Cube (n+2)) => if n+2-r≤ (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)) then (1:ℝ) else 0
  have eq : exactDimension n (r+1) p=expect p univ (fun A => 1*f A+(-1)*g A) := by
    apply expect_congr_on
    intro A _
    dsimp only [f,g]
    by_cases a : n+2-(r+1)≤ (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _))
    · by_cases b : n+2-r≤ (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _))
      · have e : (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _))≠n+2-(r+1) := by omega
        simp only [if_neg e,if_pos a,if_pos b];ring
      · have e : (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _))=n+2-(r+1) := by omega
        simp only [if_pos e,if_pos a,if_neg b];ring
    · have b : ¬n+2-r≤ (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)) := by omega
      have e : (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _))≠n+2-(r+1) := by omega
      simp only [if_neg e,if_neg a,if_neg b];ring
  rw [eq,expect_mix]
  have e₁ : expect p univ f=readout n (r+1) p := by
    apply expect_congr_on
    intro A _
    by_cases b : n+2-(r+1)≤ (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)) <;> simp only [f,if_pos,if_neg,b,not_false_eq_true]
  have e₂ : expect p univ g=readout n r p := by
    apply expect_congr_on
    intro A _
    by_cases b : n+2-r≤ (maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)) <;> simp only [g,if_pos,if_neg,b,not_false_eq_true]
  rw [e₁,e₂]
  ring

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.dimension_jump
