import Erdos722SubgroupProfileWeights
import Erdos722FeasibleSubgroupProfiles

/-! # Normalized profile counts on five nonnegative coordinates -/

namespace Erdos722.SlopeLimit
open Real Filter Topology
noncomputable section

def scale (d : ℕ) := powTwo (3*(d:ℝ)^2/4)

def weight (d : ℕ) (z : Parts) : ℝ := by
  classical
  exact if fits d z then
    (SlopeCensus.multiplicity d (decode d z):ℝ)/scale d else 0

theorem weight_formula (d : ℕ) (k t u v w : ℕ) (ok : fits d (k,t,u,v,w)) :
    let h := relationDim d (k,t,u,v,w)
    weight d (k,t,u,v,w) = powTwo (-loss d k t u v w) * phi d /
      (phi k*phi t*phi u*phi v*phi w*phi h) := by
  let h := relationDim d (k,t,u,v,w)
  have ambient_eq : ambient k t u v w h=d := by
    dsimp [ambient,spanSize,h,relationDim,used]
    obtain ⟨lo,ev⟩ := ok
    dsimp [used] at lo ev
    omega
  have eq := count_formula k t u v w h
  dsimp only at eq
  unfold count at eq
  rw [ambient_eq] at eq
  rw [weight,if_pos ok]
  change (SlopeCensus.multiplicity d (k,u+h,v+h,w+h,h):ℝ)/scale d=_
  rw [eq,scale,sub_eq_add_neg,powTwo_add]
  have pos := (powTwo_pos (3*(d:ℝ)^2/4)).ne'
  field_simp
  ring

theorem weight_nonneg (d : ℕ) (z : Parts) : 0≤weight d z := by
  classical
  rw [weight]
  split
  · exact div_nonneg (Nat.cast_nonneg _) (powTwo_pos _).le
  · rfl

#print axioms weight_formula
end
end Erdos722.SlopeLimit