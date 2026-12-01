import Erdos722LocalPointReplication

open Finset

namespace Erdos722.OffPencil

theorem twice_pairs (x : ℕ) : 2*x.choose 2 = x*(x-1) := by
  simpa [Nat.descFactorial_succ,Nat.factorial,mul_comm] using (Nat.descFactorial_eq_factorial_mul_choose x 2).symm

theorem six_triples (x : ℕ) : 6*(x+1).choose 3 = (x+1)*x*(x-1) := by
  simpa [Nat.descFactorial_succ,Nat.factorial,mul_comm,mul_left_comm,mul_assoc] using
    (Nat.descFactorial_eq_factorial_mul_choose (x+1) 3).symm

theorem quadratic_design_counts {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (large : 2 ≤ q)
    (ord : Fintype.card V=q^2+1) (D : Finset (Finset V)) (st : D.IsBlockDesign 3 (q+1)) (p : V) :
    D.card=q*(q^2+1) ∧ (D.filter (fun B => p ∈ B)).card=q*(q+1) ∧
    (D.filter (fun B => p ∉ B)).card=q^2*(q-1) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, q=k+2 := ⟨q-2,by omega⟩
  let q := k+2
  change Fintype.card V=q^2+1 at ord
  have qsub : q-1=k+1 := rfl
  have sqsub : q^2-1=(q-1)*(q+1) := by
    rw [qsub]
    dsimp [q]
    have h : (k+2)^2=(k+1)*(k+3)+1 := by ring
    rw [h,Nat.add_sub_cancel]
  have all := Erdos722.BlockRefinements.design_size st
  change D.card*(q+1).choose 3 = _ at all
  rw [ord] at all
  have all' := congrArg (fun u : ℕ => u*6) all
  change D.card*(q+1).choose 3*6 = (q^2+1).choose 3*6 at all'
  rw [mul_assoc,mul_comm _ 6,mul_comm _ 6,six_triples,six_triples,sqsub] at all'
  have den : 0 < (q+1)*q*(q-1) := by rw [qsub];dsimp [q];positivity
  have size : D.card=q*(q^2+1) := by
    apply Nat.eq_of_mul_eq_mul_right den
    calc
      _ = _ := all'
      _ = _ := by ring
  have rep := Erdos722.BlockRefinements.point_replication st p
  change (D.filter (fun B => p ∈ B)).card*q.choose 2=(Fintype.card V-1).choose 2 at rep
  rw [ord,Nat.add_sub_cancel] at rep
  have rp := congrArg (fun u : ℕ => u*2) rep
  change (D.filter (fun B => p ∈ B)).card*q.choose 2*2=(q^2).choose 2*2 at rp
  rw [mul_assoc,mul_comm _ 2,mul_comm _ 2,twice_pairs,twice_pairs,sqsub] at rp
  have den' : 0 < q*(q-1) := by rw [qsub];dsimp [q];positivity
  have atPole : (D.filter (fun B => p ∈ B)).card=q*(q+1) := by
    apply Nat.eq_of_mul_eq_mul_right den'
    calc
      _ = _ := rp
      _ = _ := by ring
  refine ⟨size,atPole,?_⟩
  have add := card_filter_add_card_filter_not (s := D) (fun B => p ∈ B)
  rw [size,atPole] at add
  have id : q*(q+1)+q^2*(q-1)=q*(q^2+1) := by rw [qsub];dsimp [q];ring
  exact Nat.add_left_cancel (add.trans id.symm)

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.quadratic_design_counts
