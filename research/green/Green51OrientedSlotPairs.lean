import Green51SlopeRepresentationLift

/-! # Orienting pairs of distinct slots in a binary double -/

open Finset
open scoped Classical Pointwise
namespace Green51SlopeFibres
local notation "F" => ZMod 2

variable {I H : Type*} [Fintype I] [LinearOrder I] [AddCommGroup H] [DecidableEq H]

def oriented (f : I → H) (w : H) : Finset (I×I) :=
  univ.filter (fun p => p.1<p.2 ∧ f p.1+f p.2=w)

theorem twice_oriented (f : I → H) (w : H) : mass f w=2*(oriented f w).card := by
  classical
  let term (i j : I) : ℕ := if i<j ∧ f i+f j=w then 1 else 0
  have count : (oriented f w).card=∑ i,∑ j,term i j := by
    change (univ.filter (fun p : I×I => p.1<p.2 ∧ f p.1+f p.2=w)).card=_
    calc
      _ = ∑ p : I×I, if p.1<p.2 ∧ f p.1+f p.2=w then 1 else 0 := by rw [←sum_filter];simp
      _ = _ := Fintype.sum_prod_type _
  have each (i j : I) : (if i≠j ∧ f i+f j=w then 1 else 0) = term i j+term j i := by
    rcases lt_trichotomy i j with ij|rfl|ji
    · simp [term,ij,ij.ne,not_lt_of_gt ij]
    · simp [term]
    · simp [term,ji,ji.ne',not_lt_of_gt ji,add_comm (f j) (f i)]
  simp_rw [mass,each,sum_add_distrib]
  rw [sum_comm (f:=fun i j => term j i),count,two_mul]

end Green51SlopeFibres
#print axioms Green51SlopeFibres.twice_oriented
