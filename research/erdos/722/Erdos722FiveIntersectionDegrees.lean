import Erdos722IntersectionFlagMoments
import Erdos722TripleIntersectionPartition
import Erdos722FiveIntersectionPolynomials

/-! The exact numbers of other blocks meeting a fixed block in zero, one or two points. -/
namespace Erdos722.GlobalOverlap
open Finset BlockRefinements
noncomputable section

theorem five_rows {v : ℕ} {D : Finset (Finset (Fin v))} (d : D.IsBlockDesign 3 5) {A : Finset (Fin v)} (ha : A∈D) :
    let c := fun i => (neighbors D A i).card
    10*(1+c 0+c 1+c 2)=v.choose 3 ∧
    6*(5+c 1+2*c 2)=5*(v-1).choose 2 ∧
    3*(10+c 2)=10*(v-2) := by
  let c := fun i => (neighbors D A i).card
  have moment (j : ℕ) (hj : j≤3) := flag_moment d A hj
  have grouped (j : ℕ) := triple_rank_sum d (by decide) ha (fun i => i.choose j)
  have eq (j : ℕ) (hj : j≤3) :
      (5-j).choose (3-j)*((5:ℕ).choose j + ∑ i∈range 3,c i*i.choose j)=(5:ℕ).choose j*(v-j).choose (3-j) := by
    have h := moment j hj
    rw [grouped j,d.1 A ha] at h
    exact h
  have z := eq 0 (by decide)
  have o := eq 1 (by decide)
  have t := eq 2 (by decide)
  norm_num [sum_range_succ,Nat.choose_succ_succ] at z o t
  dsimp only [c] at z o t
  dsimp only
  omega

theorem five_degrees {v : ℕ} (large : 10≤v) {D : Finset (Finset (Fin v))} (d : D.IsBlockDesign 3 5)
    {A : Finset (Fin v)} (ha : A∈D) {i : ℕ} (hi : i<3) :
    ((neighbors D A i).card:ℝ)=degree5 v i := by
  let c := fun j => (neighbors D A j).card
  obtain ⟨z,o,t⟩ := five_rows d ha
  have z' : 10*(1+(c 0:ℝ)+c 1+c 2)=(v.choose 3:ℝ) := by exact_mod_cast z
  have o' : 6*(5+(c 1:ℝ)+2*c 2)=5*((v-1).choose 2:ℝ) := by exact_mod_cast o
  have t' : 3*(10+(c 2:ℝ))=10*((v-2:ℕ):ℝ) := by exact_mod_cast t
  rw [cast_choose (by omega)] at z'
  rw [cast_choose (by omega)] at o'
  rw [Nat.cast_sub (by omega : 1≤v),Nat.cast_one] at o'
  rw [Nat.cast_sub (by omega : 2≤v),Nat.cast_ofNat] at t'
  norm_num [falling,Nat.factorial] at z' o'
  change (c i:ℝ)=degree5 v i
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · change (c 0:ℝ)=((v:ℝ)-5)*(v^2-23*(v:ℝ)+162)/60
    linarith only [z',o',t']
  · change (c 1:ℝ)=5*((v:ℝ)-5)*(v-14)/12
    linarith only [o',t']
  · change (c 2:ℝ)=10*((v:ℝ)-5)/3
    linarith only [t']

theorem five_size {v : ℕ} (large : 3≤v) {D : Finset (Finset (Fin v))} (d : D.IsBlockDesign 3 5) :
    (D.card:ℝ)=blocks5 v := by
  have sz := design_size d
  rw [Fintype.card_fin,show (5:ℕ).choose 3=10 by decide] at sz
  have eq : (D.card:ℝ)*10=(v.choose 3:ℝ) := by exact_mod_cast sz
  rw [cast_choose large] at eq
  norm_num [falling,Nat.factorial] at eq
  unfold blocks5
  linarith only [eq]

#print axioms five_rows
#print axioms five_degrees
#print axioms five_size
end
end Erdos722.GlobalOverlap
