import Erdos722CubicSublineParameters
import Erdos722LocalPointReplication

/-! # Counts and point replication for the quadratic five-point subline model -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem quadratic_master_count {q : ℕ} (hq : 4≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1)) :
    M.master.card=q*(q^2+1) := by
  have count := design_size M.design
  rw [Fintype.card_fin] at count
  have eq : (M.master.card:ℝ)*((q+1).choose 3:ℕ)=((q^2+1).choose 3:ℕ) := by exact_mod_cast count
  have a := size_three (q:=q) (by omega)
  have b := size_three (q:=q^2) (Nat.one_le_pow _ _ (by omega))
  push_cast at b
  have diff : ((q:ℝ)^3-q)*(M.master.card:ℝ)=(q:ℝ)^6-(q:ℝ)^2 := by
    rw [←a,mul_right_comm,mul_comm (((q+1).choose 3:ℕ):ℝ),eq]
    linarith only [b]
  have pos : (0:ℝ)<(q:ℝ)^3-q := by
    have qr : (4:ℝ)≤q := by exact_mod_cast hq
    have factor : (q:ℝ)^3-q=q*(q-1)*(q+1) := by ring
    rw [factor]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have closed : (M.master.card:ℝ)=q*((q:ℝ)^2+1) := by
    apply mul_left_cancel₀ pos.ne'
    rw [diff];ring
  exact_mod_cast closed

theorem quadratic_total {q : ℕ} (hq : 4≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1)) :
    ((M.master.card:ℝ)*M.pattern.card)*60=(q:ℝ)^6-q^2 := by
  have count := design_size (M.ordinary (fun _ => Equiv.refl _))
  rw [M.size,Fintype.card_fin] at count
  have eq : ((M.master.card:ℝ)*M.pattern.card)*10=((q^2+1).choose 3:ℕ) := by
    exact_mod_cast (by simpa only [show (5:ℕ).choose 3=10 by decide] using count)
  have b := size_three (q:=q^2) (Nat.one_le_pow _ _ (by omega))
  push_cast at b
  linarith only [b,eq]

theorem five_point_replication {q : ℕ} {X : Finset (Finset (Fin (q+1)))}
    (inner : X.IsBlockDesign 3 5) (x : Fin (q+1)) :
    (X.filter fun B => x∈B).card≤q^2/12 := by
  have eq := point_replication (t:=2) (k:=4) inner x
  rw [Fintype.card_fin,Nat.add_sub_cancel,show (4:ℕ).choose 2=6 by decide] at eq
  have pair := Nat.descFactorial_eq_factorial_mul_choose q 2
  norm_num [Nat.factorial,Nat.descFactorial_succ] at pair
  have size : (q-1)*q≤q^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right q (Nat.sub_le q 1)
  apply (Nat.le_div_iff_mul_le (by decide : 0<12)).mpr
  omega

#print axioms quadratic_master_count
#print axioms quadratic_total
#print axioms five_point_replication
end
end Erdos722.BlockRefinements
