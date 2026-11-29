import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Explicit constants for the index-four fraction -/
namespace Erdos722.IndexFourMotions
open Filter Topology

theorem triples_product (n : ℕ) : 6*n.choose 3=n*(n-1)*(n-2) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [show Nat.factorial 3=6 by decide] at eq
  simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using eq.symm

/-- The finite counts give both sides of the reciprocal-order estimate, down to n=8. -/
theorem fraction_bounds {n A F W R : ℕ} (hn : 8≤n)
    (total : 6*A=((2*n)^2-1)*((2*n)^2-2))
    (absent : 6*F=(2*n-1)*(2*n-2)*(2*n-4)*(2*n-8))
    (present : 24*W=n*(n-1)*(n-2)) (lo : W≤R) (hi : R+F≤A) :
    A≤64*(2*n)*R ∧ (2*n)*R<15*A := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  let N := 2*(8+t)
  let P := (N^2-1)*(N^2-2)
  let D := (N-1)*(N-2)*(N-4)*(N-8)
  let B := (8+t)*(8+t-1)*(8+t-2)
  have a1 : N^2-1=4*t^2+64*t+255 := by dsimp [N];rw [show (2*(8+t))^2=4*t^2+64*t+256 by ring];omega
  have a2 : N^2-2=4*t^2+64*t+254 := by dsimp [N];rw [show (2*(8+t))^2=4*t^2+64*t+256 by ring];omega
  have base1 : 8+t-1=7+t := by omega
  have base2 : 8+t-2=6+t := by omega
  have d1 : N-1=2*t+15 := by dsimp [N];omega
  have d2 : N-2=2*t+14 := by dsimp [N];omega
  have d4 : N-4=2*t+12 := by dsimp [N];omega
  have d8 : N-8=2*t+8 := by dsimp [N];omega
  have below : P≤16*N*B := by
    dsimp only [P,B]
    rw [a1,a2,base1,base2]
    dsimp only [N]
    ring_nf
    omega
  have above : N*P<N*D+15*P := by
    dsimp only [P,D]
    rw [a1,a2,d1,d2,d4,d8]
    dsimp only [N]
    ring_nf
    omega
  change 6*A=P at total
  change 6*F=D at absent
  change 24*W=B at present
  rw [←total,←present] at below
  rw [←total,←absent] at above
  change A≤64*N*R ∧ N*R<15*A
  constructor
  · exact (by nlinarith only [below] : A≤64*N*W).trans (Nat.mul_le_mul_left _ lo)
  · nlinarith only [above,Nat.mul_le_mul_left (6*N) hi]

theorem reciprocal_decay : Tendsto (fun d : ℕ => (15:ℝ)/(2:ℝ)^(d+1)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have f : Tendsto (fun n : ℕ => (15:ℝ)/2^n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  exact f.comp (tendsto_add_atTop_nat 1)

#print axioms triples_product
#print axioms fraction_bounds
#print axioms reciprocal_decay
end Erdos722.IndexFourMotions
