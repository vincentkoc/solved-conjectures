import Erdos722GlobalOverlapMoments

/-! Closed form for the variance correction of a five-point triple design. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv
noncomputable section

def numerator (x : ℝ) := 16*x^4-300*x^3+2084*x^2-6312*x+6912
def denominator (x : ℝ) := (x-3)*(x-4)*(x-6)*(x-7)*(x-8)*(x-9)
def correction (x : ℝ) := numerator x/denominator x

theorem shell_real {v i : ℕ} (large : 10≤v) (small : i<3) :
    (shell5 v i:ℝ)=((5:ℕ).choose i:ℝ)*falling ((v:ℝ)-5) (5-i)/((5-i).factorial:ℝ) := by
  rw [shell5,Nat.cast_mul,cast_choose (show 5-i≤v-5 by omega),Nat.cast_sub (by omega : 5≤v),Nat.cast_ofNat,mul_div_assoc]

theorem closed_second_factor {v : ℕ} (large : 10≤v) :
    secondFactor v-mean5 v=1+correction v := by
  have hv : (10:ℝ)≤v := by exact_mod_cast large
  unfold secondFactor
  simp only [sum_range_succ,sum_range_zero,zero_add]
  rw [shell_real large (by decide : 0<3),shell_real large (by decide : 1<3),shell_real large (by decide : 2<3)]
  norm_num [falling,Nat.factorial,degree5,mean5,blocks5,density5,correction,numerator,denominator,Nat.choose_succ_succ]
  field_simp (disch := first | positivity | linarith)
  ring

theorem exact_variance_sum {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) :
    (∑ g : Perm (Fin v),((common D T g:ℝ)-mean5 v)^2)=
      Fintype.card (Perm (Fin v))*mean5 v*(1+correction v) := by
  rw [variance_from_classes large d t,closed_second_factor large]

#print axioms numerator
#print axioms denominator
#print axioms correction
#print axioms shell_real
#print axioms closed_second_factor
#print axioms exact_variance_sum
end
end Erdos722.GlobalOverlap
