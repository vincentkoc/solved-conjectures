import Green51CancelledRowMasks

/-! # Summing a presentation after cancelling its exceptional coordinates -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51CircuitTrades

variable {I G : Type*} [AddCommGroup G] [Module F G] [DecidableEq I] [DecidableEq G]

theorem cancelled_sum (v : I → G) (S A L : I → Finset G) (K H : Finset G) (P : Finset I)
    (coord : ∀ i∈P,A i∩H=L i) (rep : ∀ i∈P,(∑ x∈S i,x)+(∑ a∈A i,a)=v i)
    (left : bits (fun i => S i∩K) P=∅) (right : bits (fun i => A i\H) P=∅) :
    (∑ i∈P,v i)=(∑ i∈P,∑ x∈S i\K,x)+(∑ i∈P,∑ a∈L i,a) := by
  have sl := bits_sum (fun i => S i∩K) P
  have al := bits_sum (fun i => A i\H) P
  rw [left,sum_empty] at sl
  rw [right,sum_empty] at al
  have single (i : I) (ip : i∈P) :
      v i=((∑ x∈S i\K,x)+(∑ a∈L i,a))+((∑ x∈S i∩K,x)+(∑ a∈A i\H,a)) := by
    have s := sum_inter_add_sum_sdiff (S i) K id
    have a := sum_inter_add_sum_sdiff (A i) H id
    simp only [id_eq,coord i ip] at a s
    rw [←rep i ip,←s,←a]
    abel
  rw [sum_congr rfl single,sum_add_distrib,sum_add_distrib,sum_add_distrib,←sl,←al,add_zero,add_zero]

end Green51CircuitTrades

#print axioms Green51CircuitTrades.cancelled_sum
