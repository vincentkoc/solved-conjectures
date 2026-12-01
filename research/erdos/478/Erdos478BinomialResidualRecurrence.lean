import Erdos478BinomialSmoothingOperator
import Erdos478LosslessScalarFilter

/-! At smoothing probability 1−a², the normalized bias transform
takes one lossless filter step for every additional smoothing trial. -/
namespace Erdos478.BinomialReadout

noncomputable def signedChoose (n j : ℕ) : ℝ := (-1:ℝ)^j*(n.choose j:ℝ)
noncomputable def shiftedChoose (n j : ℕ) : ℝ := (-1:ℝ)^j*(n.choose (j+1):ℝ)
noncomputable def residual (a : ℝ) (k n : ℕ) := a^n*trials (1-a^2) k (signedChoose n)
noncomputable def shiftedResidual (a : ℝ) (k n : ℕ) := a^n*trials (1-a^2) k (shiftedChoose n)

theorem shifted_step (a : ℝ) (k n : ℕ) :
    shiftedResidual a k (n+1)=a*(residual a k n+shiftedResidual a k n) := by
  have pascal (j : ℕ) : shiftedChoose (n+1) j=signedChoose n j+shiftedChoose n j := by
    simp only [shiftedChoose,signedChoose,Nat.choose_succ_succ,Nat.cast_add,mul_add]
  simp only [shiftedResidual,residual,pow_succ,show shiftedChoose (n+1)=(fun j ↦ signedChoose n j+shiftedChoose n j) from funext pascal,trials_add]
  ring

theorem shifted_memory (a : ℝ) (k n : ℕ) : shiftedResidual a k n=a*memory a (residual a k) n := by
  induction n with
  | zero =>
    have eq : shiftedChoose 0=(fun _ ↦ 0) := by funext j;simp [shiftedChoose]
    simp [shiftedResidual,eq,memory,trials_const]
  | succ n ih => rw [shifted_step,ih,memory]

theorem residual_step (a : ℝ) (k n : ℕ) : residual a (k+1) n=a*filtered a (residual a k) n := by
  have flip (j : ℕ) : signedChoose n (j+1)=(-1)*shiftedChoose n j := by
    simp only [signedChoose,shiftedChoose,pow_succ];ring
  have eq : residual a (k+1) n=a^2*residual a k n-(1-a^2)*shiftedResidual a k n := by
    simp only [residual,shiftedResidual,trials,flip,trials_mul]
    ring
  rw [eq,shifted_memory,filtered]
  ring

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.signedChoose
#print axioms Erdos478.BinomialReadout.shiftedChoose
#print axioms Erdos478.BinomialReadout.residual
#print axioms Erdos478.BinomialReadout.shiftedResidual
#print axioms Erdos478.BinomialReadout.shifted_step
#print axioms Erdos478.BinomialReadout.shifted_memory
#print axioms Erdos478.BinomialReadout.residual_step
