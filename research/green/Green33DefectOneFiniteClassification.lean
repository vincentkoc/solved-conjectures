import Green33DefectOnePowersOfTwo
import Green33DefectOneParameterReadout
import Green33DefectOneOrderTwentyFour
import Green33DefectOneReflectionWindow

/-! Every ordinary two-basis of any abelian group of order 2m(m+1)
uses at least 2m+2 labels once m≥3. The even-degree, diameter-two
abelian Cayley graph of defect one exists precisely for m=1,2. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33ReflectionRigidity Green33Multiplicity Green33OddResidual
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem ordinary_minimum (D:Finset G) (m:ℕ) (large:3≤ m) (ord:Fintype.card G=2*m*(m+1)) (full:D+D=univ):
    2*m+2≤D.card:=by
  by_contra! low
  have ob:=order_bound D full
  have k:D.card=2*m+1:=by
    by_contra bad
    have h:=Nat.pow_le_pow_left (show D.card≤2*m by omega) 2
    nlinarith only [h,ord,ob,large]
  have size:D.card^2=2*Fintype.card G+1:=by rw [k,ord];ring
  have st:∃ c:G,reflectedPart D c=D:=by
    by_cases tiny:m=3
    · subst m;exact seven_reflection D k ord full
    exact finite_reflection D full 1 size.le (by omega)
  obtain ⟨c,stable⟩:=st
  obtain ⟨d,_,_,center,all⟩:=reflected_witness D (by omega) full c stable
  let A:Finset G:={-d}+D
  have ac:A.card=D.card:=card_singleton_add _ _
  rw [Nat.mul_assoc] at ord
  exact parameter_exclusion A m large (ac.trans k) center all ord (binary_parameter A m large (ac.trans k) center all ord)

theorem cayley_exclusion (m:ℕ) (large:3≤ m) (ord:Fintype.card G=2*m*(m+1))
    (S:Finset G) (budget:S.card≤2*m):insert 0 S+insert 0 S≠univ:=by
  intro full;have h:=ordinary_minimum (insert 0 S) m large ord full
  have bound:=card_insert_le (0:G) S;omega

/-- Supplying the undirected exact-Moore-order exclusion (Leung–Zhou)
gives a uniform upper bound for unrestricted ordinary and directed bases. -/
theorem ordinary_upper_of_moore (m:ℕ) (large:3≤ m)
    (moore:Fintype.card G=2*m*(m+1)+1 → ∀ S:Finset G,0∉S → S.card=2*m →
      (∀ x∈S,-x∈S) → insert 0 S+insert 0 S≠univ)
    (D:Finset G) (budget:D.card≤2*m+1) (full:D+D=univ):Fintype.card G+1≤2*m*(m+1):=by
  have ob:=order_bound D full
  have cap:=Nat.pow_le_pow_left budget 2
  have top:Fintype.card G≤2*m*(m+1)+1:=by nlinarith only [ob,cap]
  by_contra! bad
  by_cases eq:Fintype.card G=2*m*(m+1)
  · have h:=ordinary_minimum D m large eq full;omega
  have high:Fintype.card G=2*m*(m+1)+1:=by omega
  have ct:D.card=2*m+1:=by
    by_contra diff
    have p:=Nat.pow_le_pow_left (show D.card≤2*m by omega) 2
    nlinarith only [ob,high,p,large]
  have sq:D.card^2+1=2*Fintype.card G:=by rw [ct,high];ring
  obtain ⟨_,_,S,_,z,degree,inv,cov⟩:=inverse_closed_window D 0 (by omega) full (by omega) (by omega)
  exact moore high S z (by omega) inv cov

#print axioms ordinary_upper_of_moore
#print axioms ordinary_minimum
#print axioms cayley_exclusion
end
end Green33FiniteDefectOne
