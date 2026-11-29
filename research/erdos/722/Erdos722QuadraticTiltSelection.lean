import Erdos722OrbitTailPacking
import Erdos722TiltedSublineThreshold

/-! # An integral tail estimate for an arbitrary quadratic carrier model -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem quadratic_tilt_selection {q : ℕ} (hq : 64≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1))
    (L z : ℕ) {θ : ℝ} (one : θ≤1)
    (large : ((2*(5*(q^2/12)+1):ℕ):ℝ)*L≤θ*((M.master.card:ℝ)*M.pattern.card)) :
    ∃ F,M.Separated θ F ∧ (1+z)^L≤F.card*(q^2+1).factorial*(2*(5*(q^2/12)+1))*2^(64*q^2*z) := by
  let C := Fin (5*(q^2/12)+1) × Bool
  have palette : Fintype.card C=2*(5*(q^2/12)+1) := by simp [C,Nat.mul_comm]
  obtain ⟨half,room,ks,_⟩ := square_reserve q hq
  obtain ⟨c,shape⟩ := trimmed_matching_colours M.pattern (k:=5) (r:=q^2/12) (w:=q/8)
    (by decide) M.inner.1 (five_point_replication M.inner) (by simpa only [Fintype.card_fin] using half)
  have threshold : (Fintype.card C:ℝ)*L≤θ*((M.master.card:ℝ)*M.pattern.card) := by rwa [palette]
  obtain ⟨F,sep,bound⟩ := M.matched_family c ks room shape (z:=(z:ℝ)) (Nat.cast_nonneg _) one threshold
  refine ⟨F,sep,?_⟩
  rw [Fintype.card_fin,show M.master.card=q*(q^2+1) from quadratic_master_count (by omega) M] at bound
  change (1+(z:ℝ))^L≤(F.card:ℝ)*(q^2+1).factorial*(Fintype.card C)*
    (1+(z:ℝ)/(((q/4-3).choose 2:ℕ):ℝ))^((q/8)*(q*(q^2+1))) at bound
  rw [palette] at bound
  exact_mod_cast bound.trans (mul_le_mul_of_nonneg_left (tilted_square_moment hq z) (by positivity))

#print axioms quadratic_tilt_selection
end
end Erdos722.BlockRefinements
