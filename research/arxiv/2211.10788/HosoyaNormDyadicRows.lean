import HosoyaNormDyadicCylinders

/-! Conditional dyadic averages as explicit differences of the masses
of linear congruence cylinders. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def matchBit (row sign : Bool) := if row then sign else !sign
def line {n : ℕ} (row a b : Bool) (M : Motion n) :=
  slopeRow row M.slope*axis (matchBit row a) M.source*axis (matchBit row b) M.target
def gate {n : ℕ} (a b : Bool) (M : Motion n) := line true a b M+line false a b M
def cylinder {n : ℕ} (i j k : ℕ) (M : Motion n) := U i M.slope*D j M.source*D k M.target

def lineMass (row a b : Bool) (i j k : ℕ) :=
  part row (uMass (max 2 i)) (uMass i)*
  part (matchBit row a) (zMass (max 1 j)) (zMass j)*
  part (matchBit row b) (zMass (max 1 k)) (zMass k)
def cylinderMass (a b : Bool) (i j k : ℕ) := 4*(lineMass true a b i j k+lineMass false a b i j k)

theorem line_mean {N i j k : ℕ} (big : 2≤N) (hi : i≤N) (hj : j≤N) (hk : k≤N) (s a b : Bool) :
    uniform (Motion (2^N)) (fun M => line s a b M*cylinder i j k M)=lineMass s a b i j k := by
  let f := fun u : (ZMod (2^N))ˣ => slopeRow s u*U i u
  let g := fun x : ZMod (2^N) => axis (matchBit s a) x*D j x
  let h := fun x : ZMod (2^N) => axis (matchBit s b) x*D k x
  have eq (M : Motion (2^N)) : line s a b M*cylinder i j k M=f M.slope*g M.source*h M.target := by
    unfold line cylinder f g h;ring
  simp_rw [eq]
  rw [coordinates_mean]
  exact congrArg₂ (·*·) (congrArg₂ (·*·) (slope_branch hi big s) (translation_branch hj (by omega) _))
    (translation_branch hk (by omega) _)

def conditionalMean (N : ℕ) (a b : Bool) (w : Motion (2^N) → ℝ) : ℝ :=
  4*uniform (Motion (2^N)) (fun M => gate a b M*w M)

theorem cylinder_mean {N i j k : ℕ} (big : 2≤N) (hi : i≤N) (hj : j≤N) (hk : k≤N) (a b : Bool) :
    conditionalMean N a b (cylinder i j k)=cylinderMass a b i j k := by
  have eq : (fun M : Motion (2^N) => gate a b M*cylinder i j k M)=
      (fun M => line true a b M*cylinder i j k M)+(fun M => line false a b M*cylinder i j k M) := by
    funext M;exact add_mul _ _ _
  unfold conditionalMean cylinderMass
  rw [eq,map_add,line_mean big hi hj hk,line_mean big hi hj hk]

theorem conditional_sub (N : ℕ) (a b : Bool) (v w : Motion (2^N) → ℝ) :
    conditionalMean N a b (v-w)=conditionalMean N a b v-conditionalMean N a b w := by
  have eq : (fun M => gate a b M*(v-w) M)=(fun M => gate a b M*v M)-(fun M => gate a b M*w M) := by
    funext M;exact mul_sub _ _ _
  unfold conditionalMean;rw [eq,map_sub,mul_sub]

theorem conditional_one {N : ℕ} (big : 2≤N) (a b : Bool) : conditionalMean N a b 1=1 := by
  have eq : cylinder (n:=2^N) 0 0 0=1 := by funext M;simp [cylinder,U,D,identityAxis,dividesAxis,Nat.modEq_one]
  rw [←eq,cylinder_mean big (by omega) (by omega) (by omega)]
  cases a <;> cases b <;> norm_num [cylinderMass,lineMass,matchBit,part,zMass,uMass,show Nat.totient 4=2 by decide]

#print axioms cylinder_mean
#print axioms conditional_one
end
end Arxiv.«2211.10788».NormEuler
