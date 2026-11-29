import Green53AffineQuotientChannels

/-! # Adding boundedly many allowed symbols to generate the quotient and prescribe the total -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module F W]

def closed_mask {n : ℕ} (S : Finset W) (w : Fin n→W) : Prop :=
  (∀ j,w j∈S) ∧ (∑ j,w j)=0 ∧ Function.Surjective (combine w)

theorem combine_append {a b : ℕ} (s : Fin a→W) (t : Fin b→W) (x : Cube a) (y : Cube b) :
    combine (Fin.append s t) (Fin.append x y)=combine s x+combine t y := by
  simp [combine_apply,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem append_all {a b : ℕ} (s : Fin a→W) (t : Fin b→W) (S : Finset W)
    (left : ∀ j,s j∈S) (right : ∀ j,t j∈S) : ∀ j,Fin.append s t j∈S := by
  intro j
  exact Fin.addCases (motive:=fun j => Fin.append s t j∈S)
    (fun i => by simpa only [Fin.append_left] using left i)
    (fun i => by simpa only [Fin.append_right] using right i) j

theorem spanning_pad {m : ℕ} (S : Finset W) (z : (0:W)∈S) (g : Fin m→W)
    (inside : ∀ i,g i∈S) (onto : Function.Surjective (combine g))
    {l : ℕ} (x : Fin l→W) (allowed : ∀ j,x j∈S) :
    ∃ w : Fin ((m+l)+m)→W,closed_mask S w ∧ ∀ j,w (Fin.castAdd m (Fin.natAdd m j))=x j := by
  obtain ⟨u,hu⟩ := onto (-((∑ i,g i)+∑ j,x j))
  let v (i : Fin m) := u i • g i
  let w := Fin.append (Fin.append g x) v
  have vm (i : Fin m) : v i∈S := by
    rcases (show ∀ t:F,t=0 ∨ t=1 from by decide) (u i) with h|h <;> simp [v,h,z,inside]
  have total : (∑ i,v i)= -((∑ i,g i)+∑ j,x j) := by simpa [v,combine_apply] using hu
  refine ⟨w,⟨append_all _ _ S (append_all _ _ S inside allowed) vm,?_,?_⟩,?_⟩
  · change (∑ j, Fin.append (Fin.append g x) v j)=0
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,total,add_neg_cancel]
  · intro y
    obtain ⟨a,ha⟩ := onto y
    refine ⟨Fin.append (Fin.append a (0:Cube l)) (0:Cube m),?_⟩
    simp [w,combine_append,ha]
  · intro j
    simp [w,Fin.append_left,Fin.append_right]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.closed_mask
#print axioms Green53CriticalPairCodimension.combine_append
#print axioms Green53CriticalPairCodimension.append_all
#print axioms Green53CriticalPairCodimension.spanning_pad
