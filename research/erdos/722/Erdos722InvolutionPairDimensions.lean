import Mathlib.Tactic

/-! Exposing one block or a disjoint pair under a prescribed involution leaves
at least one free point in every additional hit at the boundary k = 2r. -/
namespace Erdos722.PrescribedInvolution
open Finset

theorem fixed_pair_contact_dimension {r a b : ℕ} (rank : 0<r) (touch : 0<a+b)
    (proper : min a b<2*r) : (r-a)+(r-b)+min a b+1≤2*r := by omega

theorem fixed_single_contact_dimension {r a : ℕ} (touch : 0<a) (proper : a<2*r) :
    (r-a)+(2*r-a)/2+1≤2*r-a := by omega

#print axioms fixed_pair_contact_dimension
#print axioms fixed_single_contact_dimension
end Erdos722.PrescribedInvolution
