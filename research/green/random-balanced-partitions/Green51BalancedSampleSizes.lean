import Green51BalancedPartSizes

/-! # Finite size and inclusion-probability bounds for balanced parts -/

open scoped Pointwise

open Green51ColouredSubbases
namespace Green51PartitionFailure

theorem quota_probability {L k : ℕ} (hl : 2 ≤ L) (room : 2*L ≤ k) (i : Fin L) :
    0 < balanced_quota k L i ∧ balanced_quota k L i < k ∧
    1/(2*(L:ℝ)) ≤ (balanced_quota k L i:ℝ)/k := by
  have lp : 0 < L := by omega
  have kp : 0 < k := by omega
  have qpos : 1 ≤ k/L := (Nat.le_div_iff_mul_le lp).mpr (by omega)
  have modlt := Nat.mod_lt k lp
  have identity := Nat.mod_add_div k L
  have floor := quota_floor k L i
  have ceil := quota_ceiling k L i
  have bound := Nat.mul_le_mul_right (k/L) hl
  have capacity : L ≤ L*(k/L) := by simpa using Nat.mul_le_mul_left L qpos
  have cap := Nat.mul_le_mul_left L floor
  refine ⟨by omega,by omega,?_⟩
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  apply (div_le_div_iff₀ (by positivity) kr).mpr
  rw [one_mul]
  have enough : k ≤ balanced_quota k L i*(2*L) := by
    calc k ≤ 2*(L*(balanced_quota k L i)) := by omega
         _ = _ := by ring
  exact_mod_cast enough

theorem floor_cell (k L : ℕ) (pos : 0<L) :
    ∃ i : Fin L,balanced_quota k L i=k/L := by
  refine ⟨⟨k%L,Nat.mod_lt _ pos⟩,?_⟩
  simp [balanced_quota]

end Green51PartitionFailure

#print axioms Green51PartitionFailure.quota_probability
#print axioms Green51PartitionFailure.floor_cell
