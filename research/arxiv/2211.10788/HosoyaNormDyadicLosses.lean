import HosoyaNormDyadicRows

/-! The first local failure and the extra half-weight when the target
order is divisible by four are differences of dyadic cylinders. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction
open scoped Classical
noncomputable section

def firstLoss {n : ℕ} (j : ℕ) : Motion n → ℝ :=
  cylinder (j+1) (j+1) j-cylinder (j+1) (j+1) (j+1)
def halfEvent {n : ℕ} (j : ℕ) : Motion n → ℝ :=
  (cylinder (j+2) 0 j-cylinder (j+2) 0 (j+1))-
    (cylinder (j+2) (j+1) j-cylinder (j+2) (j+1) (j+1))

def firstCost (a b : Bool) (j : ℕ) := cylinderMass a b (j+1) (j+1) j-cylinderMass a b (j+1) (j+1) (j+1)
def halfCost (a b : Bool) (j : ℕ) := ((cylinderMass a b (j+2) 0 j-cylinderMass a b (j+2) 0 (j+1))-
    (cylinderMass a b (j+2) (j+1) j-cylinderMass a b (j+2) (j+1) (j+1)))/2

theorem first_mean {N j : ℕ} (big : 2≤N) (inside : j+1≤N) (a b : Bool) :
    conditionalMean N a b (firstLoss j)=firstCost a b j := by
  rw [firstLoss,conditional_sub,cylinder_mean big inside inside (by omega),cylinder_mean big inside inside inside]
  rfl

theorem half_mean {N j : ℕ} (inside : j+2≤N) (a b : Bool) :
    conditionalMean N a b (halfEvent j)/2=halfCost a b j := by
  have big : 2≤N := by omega
  have low : j≤N := by omega
  have mid : j+1≤N := by omega
  simp only [halfEvent,conditional_sub,cylinder_mean big inside (Nat.zero_le N) low,
    cylinder_mean big inside (Nat.zero_le N) mid,cylinder_mean big inside mid low,
    cylinder_mean big inside mid mid,halfCost]

theorem uMass_succ (j : ℕ) : uMass (j+1)=zMass j := by
  simp [uMass,zMass,Nat.totient_prime_pow_succ Nat.prime_two]
theorem zMass_succ (j : ℕ) : zMass (j+1)=zMass j/2 := by
  simp [zMass,pow_succ,mul_inv_rev,div_eq_mul_inv,mul_comm]

theorem zero_cost (a b : Bool) :
    firstCost a b 0=(if a=b then 0 else 1/2) ∧ halfCost a b 0=(if !a && !b then 1/4 else 0) := by
  cases a <;> cases b <;> norm_num [firstCost,halfCost,cylinderMass,lineMass,matchBit,part,uMass,zMass,
    show Nat.totient 4=2 by decide,show Nat.totient 2=1 by decide]

theorem positive_cost {j : ℕ} (pos : 0<j) (a b : Bool) :
    firstCost a b j=(if a && b then (zMass j)^3 else 0) ∧
    halfCost a b j=(if b then ((zMass j)^2-(if a then (zMass j)^3 else 0))/4 else 0) := by
  have e : j+2=(j+1)+1 := rfl
  have o : zMass 0=1 := by simp [zMass]
  cases a <;> cases b <;> simp [firstCost,halfCost,cylinderMass,lineMass,part,matchBit,
    max_eq_right (by omega : 2≤j+1),max_eq_right (by omega : 1≤j),e,uMass_succ,zMass_succ,o] <;>
    first | apply And.intro <;> ring | ring

#print axioms first_mean
#print axioms half_mean
#print axioms positive_cost
end
end Arxiv.«2211.10788».NormEuler
