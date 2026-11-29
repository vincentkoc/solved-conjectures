import Green33SquareOrderFoldedQuotient
import Green33SquareOrderEvenDivisors
import Green33SquareOrderPureBinary
import Green33FiniteDefectReflection

/-! All reflected ordinary two-bases in finite abelian groups of order
twice a square pay one more element once m ≥ 3. A finite reflection
criterion removes the symmetry hypothesis at every such order. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33ReflectionRigidity Green33TorsionDeficit Green33AbelianDefect
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem budget_floor (m:ℕ) (size:Fintype.card G=2*m^2) (large:2 < m)
    (D:Finset G) (full:D+D=univ):2*m≤D.card:=by
  have lo:=order_bound D full
  rw [size] at lo
  by_contra! small
  have sq:=Nat.pow_le_pow_left (show D.card+1≤2*m by omega) 2
  by_cases zero:D.card=0
  · have cap:=Nat.pow_le_pow_left (show 3 ≤ m by omega) 2
    rw [zero] at lo;norm_num at lo cap;omega
  nlinarith only [lo,sq,show 0<D.card by omega]

/-- Reflected ordinary two-bases, including every inverse-closed basis. -/
theorem reflected_square_minimum (m:ℕ) (large:2 < m) (size:Fintype.card G=2*m^2)
    (D:Finset G) (full:D+D=univ) (c:G) (stable:reflectedPart D c=D):2*m+1≤D.card:=by
  by_contra! fail
  have dc:D.card=2*m:=by have h:=budget_floor m size large D full;omega
  obtain ⟨S,card,tor,fold⟩:=fold_at_square m size D dc c stable full
  let K:=G⧸S
  let _ : Fintype K:=Fintype.ofFinite K
  have size':Fintype.card K=m^2:=by rwa [←Nat.card_eq_fintype_card]
  obtain ⟨P⟩:=fold
  rcases Nat.even_or_odd m with even|odd
  · by_cases ex:∃ p:ℕ,p.Prime ∧ p∣m ∧ p≠2
    · obtain ⟨p,hp,hd,hn⟩:=ex
      have cap:((twoTorsion K).card)≤2:=by
        simpa only [tor] using quotient_torsion (QuotientAddGroup.mk' S) (QuotientAddGroup.mk'_surjective S)
      exact P.even_impossible m size' large even cap p hp (hp.odd_of_ne_two hn) hd
    have bound:=pure_binary_minimum m large size tor.le (fun p hp pd=>by by_contra hn;exact ex ⟨p,hp,pd,hn⟩) D full
    omega
  exact P.odd_impossible m size' large odd

/-- At every m ≥ 3, all ordinary two-bases in all abelian groups of
order 2m² have at least 2m+1 elements. Equal summands are allowed. -/
theorem ordinary_square_minimum (m:ℕ) (large:2 < m) (size:Fintype.card G=2*m^2)
    (D:Finset G) (full:D+D=univ):2*m+1≤D.card:=by
  have floor:=budget_floor m size large D full
  by_contra! fail
  have dc:D.card=2*m:=by omega
  have budget:D.card^2≤2*Fintype.card G+0:=by rw [dc,size];nlinarith
  obtain ⟨c,stable⟩:=finite_reflection D full 0 budget (by omega)
  have h:=reflected_square_minimum m large size D full c stable
  omega

theorem ordinary_square_deficit (m:ℕ) (large:2 < m) (size:Fintype.card G=2*m^2)
    (D:Finset G) (full:D+D=univ):2*Fintype.card G+(4*m+1)≤D.card^2:=by
  have h:=Nat.pow_le_pow_left (ordinary_square_minimum m large size D full) 2
  rw [size]
  nlinarith only [h]

#print axioms reflected_square_minimum
#print axioms ordinary_square_minimum
#print axioms ordinary_square_deficit
end
end Green33SquareOrder
