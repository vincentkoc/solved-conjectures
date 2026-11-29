import Erdos478GeometricSpanMass
import Erdos478MaximalWindowExcess

/-! Counting all unordered collisions in a window before maximizing over its placement. -/
namespace Erdos478.MaximalWindows
open Finset Real EndpointSpacing LocalSpacing WindowAverage
noncomputable section

theorem energy_span {p B r H a : ℕ} (prime : p.Prime) (rp : 0<r) (hp : 0<H) (hb : H≤B)
    (ha : 0<a) (endpt : a+H<p) :
    (pairEnergy p a H:ℝ)≤1+(2/(r:ℝ)+B/(r:ℝ)^2+spanMass p B r)*H := by
  have rr : (0:ℝ)<r := Nat.cast_pos.mpr rp
  let j := Nat.log 2 H
  let h := 2*2^j
  have lower : 2^j≤H := Nat.pow_log_le_self 2 hp.ne'
  have upper : H≤h := by
    have h' := Nat.lt_pow_of_log_lt (b:=2) (by decide) (Nat.lt_succ_self (Nat.log 2 H))
    simpa only [h,j,pow_succ,mul_comm] using h'.le
  let V := (endpointCert h r).factorization p
  have height : (0:ℝ)<H := Nat.cast_pos.mpr hp
  have hbr : (H:ℝ)≤B := Nat.cast_le.mpr hb
  have floor : ((H/r:ℕ):ℝ)+1≤(H:ℝ)/r+1 := add_le_add_left (Nat.cast_div_le (m:=H) (n:=r)) _
  have grid := window_energy_bound prime ha endpt upper rp
  have cast : (pairEnergy p a H:ℝ)≤(((H/r:ℕ):ℝ)+1)^2+V := by exact_mod_cast grid
  have sq := pow_le_pow_left₀ (by positivity : 0≤((H/r:ℕ):ℝ)+1) floor 2
  have num : (pairEnergy p a H:ℝ)-1≤(H:ℝ)*(2/r+H/(r:ℝ)^2)+V := by
    have e : ((H:ℝ)/r+1)^2=H*(2/r+H/(r:ℝ)^2)+1 := by ring
    linarith only [cast,sq,e]
  have val : (V:ℝ)/(H:ℝ)≤spanMass p B r := by
    have d : (2:ℝ)^j≤H := by exact_mod_cast lower
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg V) (by positivity : 0<(2:ℝ)^j) d).trans
      (level_le hb p r)
  have val' := (div_le_iff₀ height).mp val
  have cmp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbr (sq_nonneg (r:ℝ))) height.le
  linarith only [num,val',cmp]


def collisionExcess (p a H : ℕ) : ℝ := (((pairEnergy p a H-1:ℕ):ℝ)/H)
private def energyScores (p B : ℕ) := insert (0:ℝ) ((windows p B).image fun z => collisionExcess p z.2 z.1)
def maximalEnergy (p B : ℕ) := (energyScores p B).max' (insert_nonempty ..)

theorem energy_nonneg (p B : ℕ) : 0≤maximalEnergy p B := le_max' _ 0 (mem_insert_self ..)

theorem collision_le_maximum {p B H a : ℕ} (hh : 0<H) (bound : H≤B) (ha : 0<a) (endpt : a+H<p) :
    collisionExcess p a H≤maximalEnergy p B := by
  apply le_max' (energyScores p B)
  exact mem_insert_of_mem (mem_image.mpr ⟨(H,a),mem_windows.mpr ⟨hh,bound,ha,endpt⟩,rfl⟩)

theorem energy_le {p B : ℕ} {z : ℝ} (nz : 0≤z)
    (cap : ∀ H a,0<H → H≤B → 0<a → a+H<p → collisionExcess p a H≤z) : maximalEnergy p B≤z := by
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · exact nz
  obtain ⟨⟨H,a⟩,hw,rfl⟩ := mem_image.mp h
  obtain ⟨hh,b,ha,e⟩ := mem_windows.mp hw
  exact cap H a hh b ha e

theorem energy_iff {p a H : ℕ} (hh : 0<H) {z : ℝ} (nz : 0≤z) :
    collisionExcess p a H≤z ↔ (pairEnergy p a H:ℝ)≤1+z*H := by
  rw [collisionExcess,div_le_iff₀ (Nat.cast_pos.mpr hh)]
  by_cases pos : 0<pairEnergy p a H
  · rw [Nat.cast_sub pos,Nat.cast_one];constructor <;> intro h <;> linarith
  · simp [show pairEnergy p a H=0 by omega,show 0≤z*(H:ℝ) by positivity,show 0≤1+z*(H:ℝ) by positivity]

theorem energy_max_bound {p B r : ℕ} (prime : p.Prime) (rp : 0<r) :
    maximalEnergy p B≤2/(r:ℝ)+B/(r:ℝ)^2+spanMass p B r := by
  have mass := span_nonneg p B r
  have pos : 0≤2/(r:ℝ)+B/(r:ℝ)^2+spanMass p B r := by positivity
  exact energy_le pos (fun _ _ hh hb ha endpt => (energy_iff hh pos).mpr (energy_span prime rp hh hb ha endpt))

theorem loss_le_collision_max (p B : ℕ) : maximalLoss p B≤maximalEnergy p B := by
  apply maximal_le (energy_nonneg ..)
  intro H a hh hb ha endpt
  apply le_trans _ (collision_le_maximum hh hb ha endpt)
  unfold excess collisionExcess
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  have le := loss_le_energy p a H
  unfold loss at le
  omega

#print axioms energy_span
#print axioms collisionExcess
#print axioms maximalEnergy
#print axioms energy_nonneg
#print axioms collision_le_maximum
#print axioms energy_le
#print axioms energy_iff
#print axioms energy_max_bound
#print axioms loss_le_collision_max
end
end Erdos478.MaximalWindows