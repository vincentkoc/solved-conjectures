import Erdos478ReflectedParityValues

/-! # Wilson normalization at the middle factorial -/
namespace Erdos478.CentralWindows
open Finset
variable {p : ℕ} [Fact p.Prime]

def middle (p : ℕ) := (p-1)/2
def phase (p : ℕ) : ZMod p := (middle p).factorial

omit [Fact p.Prime] in
theorem double_middle (odd : p%2=1) : 2*middle p+1=p := by unfold middle;omega

theorem phase_sq (odd : p%2=1) : phase p^2=(-1 : ZMod p)^(middle p+1) := by
  have dp := double_middle odd
  have h := ParityProducts.reflected_factorials (p:=p) (middle p) (by omega)
  rw [show p-1-middle p=middle p by omega] at h
  simpa only [phase,pow_two] using h

theorem phase_four (odd : p%2=1) : phase p^4=1 := by
  rw [show 4=2*2 by decide,pow_mul,phase_sq odd,←pow_mul,mul_comm,pow_mul]
  simp

/-- Numerator of the rising product (1/2)(3/2)…((2j−1)/2). -/
def oddProduct : ℕ → ℕ
  | 0 => 1
  | j+1 => oddProduct j*(2*j+1)

theorem right_coordinates (odd : p%2=1) (j : ℕ) :
    (((middle p+j).factorial : ℕ) : ZMod p)*2^j=phase p*(oddProduct j : ℕ) := by
  have h : (2:ZMod p)*(middle p : ℕ)+1=0 := by
    have e := congrArg (fun n : ℕ => (n:ZMod p)) (double_middle odd)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self] using e
  induction j with
  | zero => simp [phase,oddProduct]
  | succ j ih =>
    have k : (2:ZMod p)*((middle p+j+1:ℕ):ZMod p)=(2*j+1:ℕ) := by
      push_cast
      linear_combination h
    rw [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,pow_succ,oddProduct,Nat.cast_mul,←mul_assoc (phase p),←ih]
    linear_combination ((middle p+j).factorial : ZMod p)*2^j*k

theorem left_coordinates (odd : p%2=1) {j : ℕ} (fits : j≤middle p) :
    ((middle p-j).factorial : ZMod p)*(oddProduct j : ℕ)=(-1 : ZMod p)^j*phase p*2^j := by
  have dp := double_middle odd
  have w := ParityProducts.reflected_factorials (p:=p) (middle p+j) (by omega)
  rw [show p-1-(middle p+j)=middle p-j by omega,show middle p+j+1=(middle p+1)+j by omega,pow_add,←phase_sq odd] at w
  have nz : phase p≠0 := fun z => by simpa [z] using phase_four odd
  apply mul_left_cancel₀ nz
  calc phase p*(((middle p-j).factorial : ZMod p)*(oddProduct j : ℕ)) =
      (phase p*(oddProduct j : ℕ))*(middle p-j).factorial := by ring
       _=(((middle p+j).factorial : ZMod p)*(middle p-j).factorial)*2^j := by rw [←right_coordinates odd j];ring
       _=_ := by rw [w];ring

#print axioms left_coordinates
#print axioms phase_sq
#print axioms phase_four
#print axioms right_coordinates
end Erdos478.CentralWindows
