import Mathlib.Tactic

/-! The exact five-point row budget is strictly less than one starting at
order 21. Clearing denominators leaves a polynomial positive at every
nonnegative distance from that order. -/
namespace Erdos722.CyclicPacking
noncomputable section

def fiveFaceBound (w : ℝ) : ℝ :=
  (w+16)/2*((((w+16)*(w+5))/20)^2*(120/((w+12)*(w+11)*(w+10)*(w+9)*(w+8)))+
    4*((w+16)/4)^2*(24/((w+13)*(w+12)*(w+11)*(w+10))))

theorem fiveFaceBound_lt_one (w : ℝ) (hw : 0≤w) : fiveFaceBound w<1 := by
  let Q := 20*(w+13)*(w+12)*(w+11)*(w+10)*(w+9)*(w+8)
  let M := 3022080+4362720*w+1608056*w^2+267765*w^3+22919*w^4+987*w^5+17*w^6
  have id : Q*(1-fiveFaceBound w)=M := by
    dsimp [Q,M,fiveFaceBound]
    field_simp
    ring
  have posQ : 0<Q := by dsimp [Q];positivity
  have posM : 0<M := by dsimp [M];positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left posQ).mp (id.symm ▸ posM))

theorem fiveFaceBound_at_twenty_one : fiveFaceBound 0=5648/6435 := by
  norm_num [fiveFaceBound]

#print axioms fiveFaceBound_lt_one
#print axioms fiveFaceBound_at_twenty_one
end
end Erdos722.CyclicPacking
