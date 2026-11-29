import Erdos722RareLargeOverlaps
import Erdos722CanonicalCenteredOverlap

/-! Comparing the local carrier mean with the global permutation mean on the quadratic tower. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv Erdos722.BlockRefinements Erdos722.RefinementPacking
noncomputable section

theorem common_relabel {X : Type*} [DecidableEq X] (D T : Finset (Finset X)) (g : Perm X) :
    common D T g=(T∩relabel g D).card := by
  rw [inter_comm]
  unfold common relabel
  congr 2
  rw [map_eq_image]
  rfl

theorem carrier_floor {q v : ℕ} (hq : 4≤q) (hv : v=q^2+1)
    {H : Finset (Finset (Fin v))} (design : H.IsBlockDesign 3 5) {ε : ℝ} (err : ε≤1/2) :
    (v:ℝ)/4*mean5 v≤(1-ε)*((H.card:ℝ)/(q-2).choose 2) := by
  have qq : (4:ℝ)≤q := by exact_mod_cast hq
  have eq : (v:ℝ)=(q:ℝ)^2+1 := by exact_mod_cast hv
  have vv : (17:ℝ)≤v := by nlinarith only [eq,qq,mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) qq]
  have sz := five_size (by exact_mod_cast (show (3:ℝ)≤v by linarith)) design
  have c : ((q-2).choose 2:ℝ)=((q:ℝ)-2)*((q:ℝ)-3)/2 := by
    rw [cast_choose (by omega : 2≤q-2),Nat.cast_sub (by omega : 2≤q),Nat.cast_ofNat]
    norm_num [falling,Nat.factorial];ring
  let L := ((q:ℝ)-2)*((q:ℝ)-3)
  let G := ((v:ℝ)-3)*((v:ℝ)-4)
  have lp : 0<L := mul_pos (by linarith) (by linarith)
  have gp : 0<G := mul_pos (by linarith) (by linarith)
  have B : 0≤blocks5 v := sz ▸ Nat.cast_nonneg _
  have ratio : (v:ℝ)*L≤2*G := by
    have hL : L≤(v:ℝ)-4 := by dsimp only [L];linarith only [eq,qq]
    have hz := mul_le_mul (show (v:ℝ)≤2*((v:ℝ)-3) by linarith) hL lp.le (by linarith)
    dsimp only [G];linarith only [hz]
  have scale : (v:ℝ)/4*(2/G)≤(1/2)/(L/2) := by
    rw [←mul_div_assoc,div_le_div_iff₀ gp (by positivity)]
    linarith only [ratio]
  rw [sz,c]
  change (v:ℝ)/4*(blocks5 v*(2/G))≤(1-ε)*(blocks5 v/(L/2))
  calc _ = blocks5 v*((v:ℝ)/4*(2/G)) := by ring
       _ ≤ blocks5 v*((1/2)/(L/2)) := mul_le_mul_of_nonneg_left scale B
       _ = (1/2)*(blocks5 v/(L/2)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [err]) (div_nonneg B (by positivity))

#print axioms common_relabel
#print axioms carrier_floor
end
end Erdos722.GlobalOverlap
