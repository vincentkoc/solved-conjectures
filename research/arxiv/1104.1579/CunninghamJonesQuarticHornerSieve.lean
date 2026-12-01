import Mathlib

/-! Four remainder coefficients detect a monic quartic divisor of a shifted geometric sum. -/
namespace CunninghamChain.JonesQuarticTest
open Polynomial Finset

abbrev Four (K : Type*) := K × K × K × K

def step {K : Type*} [CommRing K] (a b c d : K) (s : Four K) : Four K :=
  (a*s.2.2.2,1+s.1+b*s.2.2.2,s.2.1+c*s.2.2.2,s.2.2.1+d*s.2.2.2)

def remainderState {K : Type*} [CommRing K] (a b c d : K) : ℕ → Four K
  | 0 => (0,0,0,0)
  | n+1 => step a b c d (remainderState a b c d n)

noncomputable def fromState {K : Type*} [CommRing K] (s : Four K) : K[X] :=
  C s.1 + C s.2.1*X + C s.2.2.1*X^2 + C s.2.2.2*X^3

noncomputable def quartic {K : Type*} [CommRing K] (a b c d : K) : K[X] :=
  X^4 - C d*X^3 - C c*X^2 - C b*X - C a

theorem geometric_remainder {K : Type*} [CommRing K] (a b c d : K) (j : ℕ) :
    quartic a b c d ∣ X*(∑ i ∈ range j,(X:K[X])^i) -
      fromState (remainderState a b c d j) := by
  induction j with
  | zero => simp [remainderState,fromState]
  | succ j ih =>
    obtain ⟨g,h⟩ := ih
    refine ⟨X*g+C (remainderState a b c d j).2.2.2,?_⟩
    rw [geom_sum_succ]
    simp only [remainderState,step,fromState,quartic,map_add,map_mul,map_one] at h ⊢
    linear_combination X*h

theorem quartic_divisor_remainder {K : Type*} [Field K] {A : K[X]}
    (mon : A.Monic) (deg : A.natDegree = 4) {m : K} {j : ℕ}
    (dv : A ∣ C m+X*(∑ i ∈ range j,(X:K[X])^i)) :
    remainderState (-A.coeff 0) (-A.coeff 1) (-A.coeff 2) (-A.coeff 3) j = (-m,0,0,0) := by
  let a := -A.coeff 0
  let b := -A.coeff 1
  let c := -A.coeff 2
  let d := -A.coeff 3
  have eq : A=quartic a b c d := by
    have top : A.coeff 4=1 := deg ▸ mon.coeff_natDegree
    have e := A.as_sum_range_C_mul_X_pow
    rw [deg] at e
    simpa [quartic,a,b,c,d,Finset.sum_range_succ,top,add_comm,add_left_comm,add_assoc] using e
  have red := geometric_remainder a b c d j
  rw [←eq] at red
  have div : A ∣ C m+fromState (remainderState a b c d j) := by
    convert dvd_sub dv red using 1; ring
  obtain ⟨x,y,z,w,h⟩ : ∃ x y z w,remainderState a b c d j = (x,y,z,w) :=
    ⟨_,_,_,_,rfl⟩
  rw [h] at div
  have zero : C m+fromState (x,y,z,w)=0 := by
    by_contra ne
    have lo := natDegree_le_of_dvd div ne
    have hi : (C m+fromState (x,y,z,w)).natDegree ≤ 3 := by unfold fromState; compute_degree
    omega
  have cx := congrArg (fun f : K[X] => f.coeff 0) zero
  have cy := congrArg (fun f : K[X] => f.coeff 1) zero
  have cz := congrArg (fun f : K[X] => f.coeff 2) zero
  have cw := congrArg (fun f : K[X] => f.coeff 3) zero
  simp [fromState,coeff_add] at cx cy cz cw
  have xx : x = -m := by linear_combination cx
  simpa [a,b,c,d,xx,cy,cz,cw] using h

#print axioms quartic_divisor_remainder
end CunninghamChain.JonesQuarticTest
