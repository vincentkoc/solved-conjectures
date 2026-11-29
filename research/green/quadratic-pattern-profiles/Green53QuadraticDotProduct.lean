import Green53AffineFibreWeights

/-! # A quadratic form with no nonzero translation period in arbitrarily many variables -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
def binary_dot {r : ℕ} (x y : Fin r → F) : F := ∑ i, x i * y i

theorem dot_add_left {r : ℕ} (a b c : Fin r → F) :
    binary_dot (a+b) c = binary_dot a c + binary_dot b c := by
  simp [binary_dot,add_mul,sum_add_distrib]

theorem dot_add_right {r : ℕ} (a b c : Fin r → F) :
    binary_dot a (b+c) = binary_dot a b + binary_dot a c := by
  simp [binary_dot,mul_add,sum_add_distrib]

theorem dot_single {r : ℕ} (x : Fin r → F) (i : Fin r) :
    binary_dot x (Pi.single i 1)=x i ∧ binary_dot (Pi.single i 1) x=x i := by
  classical
  simp [binary_dot,Pi.single_apply,Finset.sum_ite_eq',mul_ite,ite_mul]

theorem dot_degree (r : ℕ) :
    Degree 2 (fun p : (Fin r → F) × (Fin r → F) => binary_dot p.1 p.2) := by
  intro a b x
  simp only [fwdDiff,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,zero_add,
    dot_add_left,dot_add_right]
  simp only [binary_dot,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero]
  abel

theorem dot_periods {r : ℕ} (a b : Fin r → F)
    (p : ∀ x y, binary_dot (x+a) (y+b)=binary_dot x y) : a=0 ∧ b=0 := by
  have ab : binary_dot a b=0 := by simpa [binary_dot] using p 0 0
  constructor
  · funext i
    have h := p 0 (Pi.single i 1)
    rw [zero_add,dot_add_right,(dot_single a i).1,ab,add_zero] at h
    simpa [binary_dot] using h
  · funext i
    have h := p (Pi.single i 1) 0
    rw [zero_add,dot_add_left,(dot_single b i).2,ab,add_zero] at h
    simpa [binary_dot] using h

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.binary_dot
#print axioms Green53QuadraticProfiles.dot_add_left
#print axioms Green53QuadraticProfiles.dot_add_right
#print axioms Green53QuadraticProfiles.dot_single
#print axioms Green53QuadraticProfiles.dot_degree
#print axioms Green53QuadraticProfiles.dot_periods
