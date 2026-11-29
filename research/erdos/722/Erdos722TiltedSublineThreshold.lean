import Erdos722TiltedMatchingMoments
import Erdos722QuadraticOverlapThreshold

/-! # Relating a tilted matching tail to an ordinary block-overlap fraction -/
namespace Erdos722.BlockRefinements
open Real
noncomputable section

def tiltedOverlap (d k a : ℕ) : ℝ := (a:ℝ)/k*quadraticOverlap d

theorem tiltedOverlap_le_one {d k a : ℕ} (hd : 5≤d) (hk : 0<k) (ak : a≤k) :
    tiltedOverlap d k a≤1 := by
  have small : (a:ℝ)/k≤1 := (div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast ak)
  exact (mul_le_of_le_one_left (by unfold quadraticOverlap;positivity) small).trans (quadraticOverlap_le_one d hd)

theorem tilted_threshold {q d k a : ℕ} (hq : 64≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1)) :
    ((2*(5*(q^2/12)+1):ℕ):ℝ)*((32*a*d*q^2)/k:ℕ)≤
      ((a:ℝ)/k*(4096*d/(q:ℝ)^2))*((M.master.card:ℝ)*M.pattern.card) := by
  let c := 2*(5*(q^2/12)+1)
  let n := 32*d*q^2
  have base : (c:ℝ)*n≤(4096*d/(q:ℝ)^2)*((M.master.card:ℝ)*M.pattern.card) := matching_threshold hq M
  have budget : 32*a*d*q^2=a*n := by dsimp [n];ring
  rw [budget]
  calc
    (c:ℝ)*((a*n/k:ℕ):ℝ) ≤ (c:ℝ)*(((a*n:ℕ):ℝ)/k) := mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
    _ = ((a:ℝ)/k)*((c:ℝ)*n) := by push_cast;ring
    _ ≤ ((a:ℝ)/k)*((4096*d/(q:ℝ)^2)*((M.master.card:ℝ)*M.pattern.card)) :=
      mul_le_mul_of_nonneg_left base (by positivity)
    _ = _ := by ring

#print axioms tiltedOverlap_le_one
#print axioms tilted_threshold
end
end Erdos722.BlockRefinements
