import CunninghamJonesTameLinearDisjoint

/-! Inclusions and strict compositum containment for finite Jones fields. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open IntermediateField Module
noncomputable section

theorem degree_increasing {h k : ℕ} (hp : 0<h) (lt : h<k) :
    finrank ℚ_[2] (jonesClosure h)<finrank ℚ_[2] (jonesClosure k) := by
  rw [jones_degree hp,jones_degree (hp.trans lt)]
  have mono : tameConductor h≤tameConductor k :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) lt.le) 1
  exact (Nat.mul_lt_mul_of_pos_right lt (conductor_pos hp)).trans_le (Nat.mul_le_mul_left _ mono)

theorem closure_le_iff {h k : ℕ} (hp : 0<h) (kp : 0<k) : jonesClosure h≤jonesClosure k ↔ h∣k := by
  constructor
  · intro le
    have field := jones_intersection hp kp
    rw [inf_eq_left.mpr le] at field
    have ge : h≤h.gcd k := by
      by_contra! lt
      have less := degree_increasing (Nat.gcd_pos_of_pos_left k hp) lt
      rw [←field] at less
      exact (lt_irrefl _ less)
    have eq := Nat.le_antisymm (Nat.le_of_dvd hp (Nat.gcd_dvd_left h k)) ge
    exact eq ▸ Nat.gcd_dvd_right h k
  · exact fun dv => closure_mono (conductor_pos kp) ((conductor_dvd hp).mpr dv)

theorem example_strict_compositum : jonesClosure 2⊔jonesClosure 3<jonesClosure 6 ∧
    finrank ℚ_[2] ↥(jonesClosure 2⊔jonesClosure 3)=126 ∧ finrank ℚ_[2] (jonesClosure 6)=378 := by
  have s := joint_degree (by decide : 0<2) (by decide : 0<3)
  have b := jones_degree (by decide : 0<6)
  norm_num [tameConductor,Nat.lcm] at s b
  refine ⟨lt_of_le_of_ne (sup_le ((closure_le_iff (by decide) (by decide)).mpr (by decide))
    ((closure_le_iff (by decide) (by decide)).mpr (by decide))) ?_,s,b⟩
  intro eq
  rw [eq,b] at s
  contradiction

#print axioms closure_le_iff
#print axioms example_strict_compositum
end
end CunninghamChain.JonesFactorCounting.TameFields
