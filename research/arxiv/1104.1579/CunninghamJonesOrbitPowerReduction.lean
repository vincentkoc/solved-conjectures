import CunninghamJonesOrbitParameterPolynomials

/-! Reduction of powers in the basis of signed Jones orbit coordinates. -/
namespace CunninghamChain.JonesShiftedFour.OrbitExpansion
open Finset Polynomial
noncomputable section

/-- Evaluate an integer vector in the first orbit coordinates. -/
def basisValue {n : ℕ} (b : ℤ) (c : Fin n → ℤ) {R : Type*} [CommRing R] (x : R) : R :=
  ∑ j,(c j:R)*(orbitPolynomial b j.val).eval₂ (Int.castRingHom R) x

/-- Total absolute coefficient mass. -/
def cost {n : ℕ} (c : Fin n → ℤ) : ℤ := ∑ j, |c j|

private def unitVector {n : ℕ} (t : Fin n) (j : Fin n) : ℤ := if j=t then 1 else 0

private theorem unit_cost {n : ℕ} (t : Fin n) : cost (unitVector t)=1 := by
  simp [cost,unitVector,apply_ite abs]

private theorem unit_value {n : ℕ} (t : Fin n) (b : ℤ) {R : Type*} [CommRing R] (x : R) :
    basisValue b (unitVector t) x=(orbitPolynomial b t.val).eval₂ (Int.castRingHom R) x := by
  simp [basisValue,unitVector,ite_mul]

private theorem combine_cost {n : ℕ} (c h : Fin n → ℤ) (s : ℤ) (unit : s=1 ∨ s= -1) :
    cost (fun j => c j+s*h j)≤cost c+cost h := by
  rw [cost,cost,cost,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ |c j|+|s*h j| := abs_add_le ..
    _ = _ := by rcases unit with rfl|rfl <;> simp

private theorem combine_value {n : ℕ} (c h : Fin n → ℤ) (s b : ℤ) {R : Type*} [CommRing R] (x : R) :
    basisValue b (fun j => c j+s*h j) x=basisValue b c x+(s:R)*basisValue b h x := by
  simp only [basisValue,Int.cast_add,Int.cast_mul,Finset.mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Multiplying an orbit coordinate by a power of X needs at most 2^d in
total absolute coefficients modulo the coordinate of index n. The same
coefficient vector works in every commutative ring. -/
theorem reduced_power {n : ℕ} (hn : 1<n) {b : ℤ} (sgn : b=1 ∨ b= -1) (d j : ℕ) (hj : j≤n) :
    ∃ c : Fin n → ℤ, cost c≤2^d ∧ ∀ (R : Type) [CommRing R] (x : R),
      (orbitPolynomial b n).eval₂ (Int.castRingHom R) x=0 →
      x^d*(orbitPolynomial b j).eval₂ (Int.castRingHom R) x=basisValue b c x := by
  induction d generalizing j with
  | zero =>
    rcases hj.eq_or_lt with rfl|lt
    · exact ⟨0,by simp [cost],fun R _ x z => by simp [basisValue,z]⟩
    · exact ⟨unitVector ⟨j,lt⟩,by simp [unit_cost],fun R _ x _ => by simp [unit_value]⟩
  | succ d ih =>
    by_cases endpt : j=n
    · subst j
      exact ⟨0,by simp [cost],fun R _ x z => by simp [basisValue,z]⟩
    have next : j+1≤n := by omega
    obtain ⟨C,hC,vC⟩ := ih (j+1) next
    cases j with
    | zero =>
      obtain ⟨H,hH,vH⟩ := ih 0 (Nat.zero_le n)
      have sb : -b=1 ∨ -b= -1 := by omega
      refine ⟨fun t => C t+ -b*H t,(combine_cost _ _ _ sb).trans (by rw [pow_succ]; linarith),?_⟩
      intro R _ x z
      rw [combine_value,←vC R x z,←vH R x z]
      simp only [orbitPolynomial,eval₂_one,eval₂_add,eval₂_X,eval₂_C,Int.cast_neg,Int.coe_castRingHom,pow_succ]
      ring
    | succ j =>
      obtain ⟨H,hH,vH⟩ := ih j (by omega)
      refine ⟨fun t => C t+(-1)*H t,(combine_cost _ _ _ (Or.inr rfl)).trans (by rw [pow_succ]; linarith),?_⟩
      intro R _ x z
      rw [combine_value,←vC R x z,←vH R x z]
      rw [show j+1+1=j+2 by omega,orbitPolynomial]
      simp only [eval₂_add,eval₂_mul,eval₂_X,Int.cast_neg,Int.cast_one,pow_succ]
      ring

/-- Reduced coefficient vector for either signed power, valid at every specialization. -/
theorem reduced_shift {n : ℕ} (hn : 1<n) {b s : ℤ} (sgn : b=1 ∨ b= -1)
    (hs : s=1 ∨ s= -1) (d : ℕ) :
    ∃ c : Fin n → ℤ, cost c≤2^d+1 ∧ ∀ (R : Type) [CommRing R] (x : R),
      (orbitPolynomial b n).eval₂ (Int.castRingHom R) x=0 →
      x^d+(s:R)=basisValue b c x := by
  let t : Fin n := ⟨0,by omega⟩
  obtain ⟨v,hv,rep⟩ := reduced_power hn sgn d 0 (Nat.zero_le _)
  refine ⟨fun j => v j+s*unitVector t j,(combine_cost _ _ _ hs).trans (by rw [unit_cost]; omega),?_⟩
  intro R _ x z
  rw [combine_value,unit_value,←rep R x z]
  simp [t,orbitPolynomial]

#print axioms reduced_power
#print axioms reduced_shift
end
end CunninghamChain.JonesShiftedFour.OrbitExpansion
