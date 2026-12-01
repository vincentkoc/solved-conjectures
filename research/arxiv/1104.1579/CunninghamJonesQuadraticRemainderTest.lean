import Mathlib

/-! Quadratic divisors of a shifted geometric sum via two remainder coefficients. -/
namespace CunninghamChain.JonesDegreeTests
open Polynomial Finset

def geometricPair {K : Type*} [CommRing K] (u v : K) : ℕ → K × K
  | 0 => (0,0)
  | j+1 => let s := geometricPair u v j; (1+v*s.2,s.1+u*s.2)

def remainderPair {K : Type*} [CommRing K] (u v m : K) (j : ℕ) : K × K :=
  let s := geometricPair u v j
  (m+v*s.2,s.1+u*s.2)

noncomputable def quadratic {K : Type*} [CommRing K] (u v : K) : K[X] := X^2-C u*X-C v

theorem geometric_remainder {K : Type*} [CommRing K] (u v : K) (j : ℕ) :
    quadratic u v ∣ (∑ i ∈ range j,(X:K[X])^i) -
      (C (geometricPair u v j).1+C (geometricPair u v j).2*X) := by
  induction j with
  | zero => simp [geometricPair]
  | succ j ih =>
    obtain ⟨g,h⟩ := ih
    refine ⟨X*g+C (geometricPair u v j).2,?_⟩
    rw [geom_sum_succ]
    simp only [geometricPair, map_add,map_mul,map_one,quadratic] at h ⊢
    linear_combination X*h

theorem quadratic_remainder {K : Type*} [CommRing K] (u v m : K) (j : ℕ) :
    quadratic u v ∣ C m+X*(∑ i ∈ range j,(X:K[X])^i)-
      (C (remainderPair u v m j).1+C (remainderPair u v m j).2*X) := by
  obtain ⟨g,h⟩ := geometric_remainder u v j
  refine ⟨X*g+C (geometricPair u v j).2,?_⟩
  simp only [remainderPair, map_add,map_mul,quadratic] at h ⊢
  linear_combination X*h

theorem quadratic_divisor_pair {K : Type*} [Field K] {A : K[X]}
    (mon : A.Monic) (deg : A.natDegree=2) {m : K} {j : ℕ}
    (dv : A ∣ C m+X*(∑ i ∈ range j,(X:K[X])^i)) :
    remainderPair (-A.coeff 1) (-A.coeff 0) m j=(0,0) := by
  let u := -A.coeff 1
  let v := -A.coeff 0
  have eq : A=quadratic u v := by
    have top : A.coeff 2=1 := deg ▸ mon.coeff_natDegree
    have e := A.as_sum_range_C_mul_X_pow
    rw [deg] at e
    simpa [quadratic,u,v,Finset.sum_range_succ,top,add_comm,add_left_comm,add_assoc] using e
  have red := quadratic_remainder u v m j
  rw [←eq] at red
  obtain ⟨a,b,h⟩ : ∃ a b,remainderPair u v m j=(a,b) := ⟨_,_,rfl⟩
  rw [h] at red
  have dv' : A ∣ C a+C b*X := by simpa using dvd_sub dv red
  have zero : C a+C b*X=0 := by
    by_contra ne
    have low := natDegree_le_of_dvd dv' ne
    have hi : (C a+C b*X).natDegree≤1 := by rw [add_comm];exact natDegree_linear_le
    omega
  have va := congrArg (fun r : K[X] => r.coeff 0) zero
  have vb := congrArg (fun r : K[X] => r.coeff 1) zero
  simp at va vb
  simpa [u,v,va,vb] using h

#print axioms quadratic_divisor_pair
end CunninghamChain.JonesDegreeTests
