import Mathlib

/-! Sieve a finite discrepancy bound over all intersections of quotient
kernels. Empty intersections retain their usual full-space convention. -/
namespace Green33TotientObstruction
open Finset
open scoped Classical

theorem sieve_empty {G I:Type*} [Fintype G] [DecidableEq G] (E:Finset G) (S:Finset I) (P:I→Finset G) (C:Finset I→ℤ)
    (miss:Disjoint E (S.inf (fun i=>(P i)ᶜ)))
    (bound:∀ D∈S.powerset,|2*((E∩D.inf P).card:ℤ)-((D.inf P).card:ℤ)|≤C D) :
    ((S.inf (fun i=>(P i)ᶜ)).card:ℤ)≤∑ D∈S.powerset,C D := by
  let U:=S.inf (fun i=>(P i)ᶜ)
  let w (a:G):ℤ:=2*(if a∈E then 1 else 0)-1
  have weight (J:Finset G): (∑ a∈J,w a)=2*((E∩J).card:ℤ)-(J.card:ℤ):=by
    have eq:J.filter (fun a=>a∈E)=E∩J:=by ext a;simp [and_comm]
    simp only [w,sum_sub_distrib,←mul_sum,sum_boole,eq,sum_const,nsmul_eq_mul,mul_one]
  have incl:=inclusion_exclusion_sum_inf_compl S P w
  have zero:E∩U=∅:=disjoint_iff_inter_eq_empty.mp miss
  have left:(∑ a∈U,w a)=-(U.card:ℤ):=by rw [weight,zero,card_empty,Nat.cast_zero,mul_zero,zero_sub]
  change ∑ a∈U,w a=_ at incl
  rw [left] at incl
  have signed (D:Finset I) (h:D∈S.powerset):
      |(-1:ℤ)^D.card • (∑ a∈D.inf P,w a)|≤C D:=by
    rw [zsmul_eq_mul,Int.cast_id,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,weight]
    exact bound D h
  calc
    _ = |-(U.card:ℤ)| := by rw [abs_neg,abs_of_nonneg (by positivity)]
    _ = |∑ D∈S.powerset,(-1:ℤ)^D.card • ∑ a∈D.inf P,w a| := congrArg abs incl
    _ ≤ ∑ D∈S.powerset,|(-1:ℤ)^D.card • ∑ a∈D.inf P,w a| := abs_sum_le_sum_abs ..
    _ ≤ ∑ D∈S.powerset,C D := sum_le_sum signed

#print axioms sieve_empty
end Green33TotientObstruction
