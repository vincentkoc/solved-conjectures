import Mathlib

/-! A square-divisibility lift for multipliers of an integral cyclic correlation. -/
namespace CunninghamChain.CyclicJones
variable {R S : Type*} [CommRing R] [CommRing S]

theorem repeat_exponent (a : S) (k : ℕ) (h : a*a^k=a) (j : ℕ) :
    a*(a^j)^k=a := by
  rw [←pow_mul, Nat.mul_comm, pow_mul]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ←mul_assoc, ih, h]

theorem square_lift (π : R →+* S) (c x y z w : R) (k e : ℕ)
    (ker : ∀ v : R, π v=0 → c∣v)
    (xy : c^2∣x*y) (zw : c^2∣z*w)
    (zx : π z=(π x)^(e+1)) (wy : π w=(π y)^(e+1))
    (period : (π y)*(π y)^(k+1)=π y) : c^2∣z*y := by
  have dx : c∣z-x^(e+1) := ker _ (by simp [zx])
  have dy : c∣y-y*w^(k+1) := ker _ (by
    simp only [map_sub,map_mul,map_pow,wy,repeat_exponent _ _ period,sub_self])
  have both : c^2∣(z-x^(e+1))*(y-y*w^(k+1)) := by
    simpa [pow_two] using mul_dvd_mul dx dy
  have left : c^2∣(x*y)*(x^e*(1-w^(k+1))) := dvd_mul_of_dvd_left xy _
  have right : c^2∣(z*w)*(y*w^k) := dvd_mul_of_dvd_left zw _
  convert dvd_add (dvd_add both left) right using 1
  ring

#print axioms square_lift
end CunninghamChain.CyclicJones
