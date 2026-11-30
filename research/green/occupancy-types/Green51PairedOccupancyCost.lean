import Green51ReplicationOfTypes
import Green51LocalPoissonEntropy

/-! # The cost of half empty and half twice-represented group elements -/

open scoped Pointwise

open Finset Real
namespace Green51OccupancyTypes
open scoped Classical

def paired (i : Fin 3) : ℕ := if i=1 then 0 else 1

theorem total_paired : total_mass paired=2 := by decide

theorem paired_mean : (∑ j:Fin 3,paired j*j.val)=total_mass paired := by decide

theorem paired_cost : poisson_cost (range 3) (proportions paired (total_mass paired))=1-log 2/2 := by
  have at0 : proportions paired (total_mass paired) 0=1/2 := by
    norm_num [proportions,extended_counts,paired,total_paired]
  have at1 : proportions paired (total_mass paired) 1=0 := by
    norm_num [proportions,extended_counts,paired,total_paired]
  have at2 : proportions paired (total_mass paired) 2=1/2 := by
    norm_num [proportions,extended_counts,paired,total_paired]
  rw [poisson_cost,sum_range_succ,sum_range_succ,sum_range_succ]
  simp only [sum_range_zero,zero_add,at0,at1,at2,zero_mul,add_zero,poisson_atom,Nat.factorial_zero,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,div_one]
  rw [show (1/2:ℝ)/(exp (-1)/2)=(exp (-1))⁻¹ by field_simp,
    log_inv,log_div (by norm_num) (exp_pos _).ne',log_div (by norm_num) (by norm_num),log_one,log_exp]
  ring

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.paired
#print axioms Green51OccupancyTypes.total_paired
#print axioms Green51OccupancyTypes.paired_mean
#print axioms Green51OccupancyTypes.paired_cost
