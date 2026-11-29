import Green33EvenOrderDoublingCosets

/-! Counting the representations in the zero binary coset fixes the
sum of squares of all coset populations. -/
namespace Green33EvenOrderDefect
open Finset Green33Multiplicity Green33ReflectionRigidity
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

def cell (D:Finset G) (π:G→+K) (w:K):Finset G:=D.filter (fun a=>π a=w)

theorem cell_mass (D:Finset G) (π:G→+K):(∑ w:K,(cell D π w).card)=D.card:=by
  simpa [cell] using sum_card_fiberwise_eq_card_filter D (univ:Finset K) π

theorem cell_squares (D:Finset G) (π:G→+K) (binary:∀ a:K,a+a=0):
    (∑ w:K,(cell D π w).card^2)=∑ z∈groupFiber π 0,reps D z:=by
  let Q:=(D×ˢD).filter (fun p:G×G=>π p.1=π p.2)
  have lhs (w:K):(Q.filter (fun p=>π p.1=w)).card=(cell D π w).card^2:=by
    rw [pow_two,←card_product];congr 1;ext p;simp only [Q,cell,mem_filter,mem_product];grind
  have all:(∑ w:K,(Q.filter (fun p=>π p.1=w)).card)=Q.card:=by
    simpa using sum_card_fiberwise_eq_card_filter Q (univ:Finset K) (fun p:G×G=>π p.1)
  have iff (a b:G):π (a+b)=0 ↔ π a=π b:=by
    rw [map_add,add_eq_zero_iff_eq_neg]
    have opp:=eq_neg_of_add_eq_zero_left (binary (π b))
    rw [←opp]
  simp_rw [←lhs]
  rw [all]
  have fibers:=sum_card_fiberwise_eq_card_filter (D×ˢD) (groupFiber π 0) (fun p:G×G=>p.1+p.2)
  change Q.card=∑ z∈groupFiber π 0,((D×ˢD).filter (fun p:G×G=>p.1+p.2=z)).card
  rw [fibers];congr 1;ext p;simp only [Q,groupFiber,mem_filter,mem_product,mem_univ,true_and,iff]

theorem binary_population_law (D:Finset G) (π:G→+K) (onto:Function.Surjective π)
    (binary:∀ a:K,a+a=0) (s:G) (u E:ℕ) (extra:u+E=3) (size:D.card^2=2*Fintype.card G+1)
    (prof:∀ z,reps D z+diagonalReps D z=(if z=0 then D.card+u else 2)+(if z=s then E else 0)) :
    (∑ w:K,(cell D π w).card^2)=2*(groupFiber π 0).card+1 ∧ (E=2 → π s=0) := by
  let U:=groupFiber π 0
  have has:(0:G)∈U:=mem_filter.mpr ⟨mem_univ _,map_zero _⟩
  have total:(∑ z∈U,diagonalReps D z)=D.card:=by
    have h:=sum_card_fiberwise_eq_card_filter D U (fun x:G=>x+x)
    simpa [diagonalReps,U,groupFiber,binary] using h
  have base:(∑ z∈U,if z=0 then D.card+u else 2)+2=2*U.card+D.card+u:=by
    have h:=sum_erase_add U (fun z:G=>if z=0 then D.card+u else 2) has
    have v:(∑ z∈U.erase 0,if z=0 then D.card+u else 2)=2*(U.erase 0).card:=by
      calc _=∑ _z∈U.erase 0,2:=sum_congr rfl (fun z hz=>if_neg (ne_of_mem_erase hz))
           _=_:=by simp [mul_comm]
    rw [v,if_pos rfl] at h
    have c:=card_erase_add_one has
    omega
  have sums:=sum_congr (s₁:=U) rfl (fun z _=>prof z)
  simp only [sum_add_distrib,total,sum_ite_eq'] at sums
  have floor:=sq_sum_le_card_mul_sum_sq (s:=(univ:Finset K)) (f:=fun w=>(cell D π w).card)
  rw [cell_mass,card_univ,size] at floor
  have volume:=equal_fibers π onto 0
  change Fintype.card K*U.card=Fintype.card G at volume
  change (∑ w:K,(cell D π w).card^2)=2*U.card+1 ∧ _
  have cover:(∑ z∈U,reps D z)=∑ w:K,(cell D π w).card^2:=(cell_squares D π binary).symm
  by_cases h:s∈U
  · rw [if_pos h] at sums
    exact ⟨by omega,fun _=>(mem_filter.mp h).2⟩
  · rw [if_neg h] at sums
    have low:2*U.card<(∑ w:K,(cell D π w).card^2):=by
      by_contra! le
      have m:=Nat.mul_le_mul_left (Fintype.card K) le
      nlinarith only [floor,volume,m]
    exact ⟨by omega,by omega⟩

#print axioms cell_mass
#print axioms cell_squares
#print axioms binary_population_law
end Green33EvenOrderDefect
