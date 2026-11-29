import Green51RetractionBoundary

/-! # Binary directions obtained by subdividing each generator -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold
open scoped Classical
variable {J U : Type*} [Fintype J] [DecidableEq J] [AddCommGroup U] [Module F U]
abbrev Slot (J : Type*) (m:ℕ) := J × Option (Fin m)
abbrev Group (U J : Type*) (m:ℕ) := U × (J → Fin m → F)
def direction (v:J → U) (m:ℕ) (q : Slot J m) : Group U J m :=
  (if q.2=none then v q.1 else 0, fun j i =>
    (if q=(j,none) then 1 else 0)+(if q=(j,some i) then 1 else 0))
def row {m:ℕ} (S : Finset (Slot J m)) : Finset J :=
  univ.filter (fun j => (j,none)∈S)

theorem coordinate (v:J → U) (m:ℕ) (S : Finset (Slot J m)) (j:J) (i:Fin m) :
    (∑ q∈S, direction v m q).2 j i =
      (if (j,none)∈S then (1:F) else 0)+(if (j,some i)∈S then 1 else 0) := by
  rw [Prod.snd_sum,Finset.sum_apply,Finset.sum_apply]
  simp only [direction,sum_add_distrib,sum_ite_eq']
theorem block_sum (v:J → U) (m:ℕ) (B : Finset J) :
    (∑ q∈B ×ˢ (univ : Finset (Option (Fin m))), direction v m q)=(∑ j∈B,v j,0) := by
  apply Prod.ext
  · rw [Prod.fst_sum,sum_product]
    simp [Fintype.sum_option,direction]
  · funext j i
    rw [coordinate]
    by_cases h:j∈B <;> simp [h,show (1+1:F)=0 by decide]

theorem relation (v:J → U) (m:ℕ) (S : Finset (Slot J m)) :
    (∑ q∈S,direction v m q)=0 ↔ S=row S ×ˢ univ ∧ (∑ j∈row S,v j)=0 := by
  constructor
  · intro zero
    have all (j:J) (i:Fin m) : (j,none)∈S ↔ (j,some i)∈S := by
      have eq := coordinate v m S j i
      rw [zero] at eq
      by_cases a:(j,none)∈S <;> by_cases b:(j,some i)∈S <;> simp_all
    have split : S = row S ×ˢ univ := by
      ext ⟨j,y⟩
      cases y with
      | none => simp [row]
      | some i => simpa [row] using (all j i).symm
    refine ⟨split,?_⟩
    have eq := block_sum v m (row S)
    rw [←split,zero] at eq
    exact (congrArg Prod.fst eq).symm
  · rintro ⟨s,z⟩
    conv_lhs => rw [s,block_sum,z]
    rfl
end Green51OddSubdivision

#print axioms Green51OddSubdivision.Slot
#print axioms Green51OddSubdivision.Group
#print axioms Green51OddSubdivision.direction
#print axioms Green51OddSubdivision.row
#print axioms Green51OddSubdivision.coordinate
#print axioms Green51OddSubdivision.block_sum
#print axioms Green51OddSubdivision.relation
