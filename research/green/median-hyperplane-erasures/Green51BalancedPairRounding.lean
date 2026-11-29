import Green51BalancedSampleSizes

/-! # Effect of rounding balanced cell sizes on ordered pair means -/

open scoped Pointwise

open Green51ColouredSubbases
namespace Green51PartitionConcentration

theorem quota_rounding_error {L k : ℕ} (hl : 0 < L) (fits : L ≤ k) (i : Fin L) {r : ℝ}
    (rp : 0 ≤ r) (rk : r ≤ k) :
    let p : ℝ := balanced_quota k L i/k
    |(L:ℝ)^2*p^2*r-r| ≤ 3*L := by
  intro p
  have natural := Nat.mod_add_div k L
  have rem := Nat.mod_lt k hl
  have floor := Nat.mul_le_mul_left L (quota_floor k L i)
  have ceil := Nat.mul_le_mul_left L (quota_ceiling k L i)
  rw [Nat.mul_add,Nat.mul_one] at ceil
  have ki : 0 < (k:ℝ) := by exact_mod_cast hl.trans_le fits
  have li : 0 < (L:ℝ) := by exact_mod_cast hl
  have below : (k:ℝ) ≤ (L:ℝ)*(balanced_quota k L i:ℝ)+L := by
    exact_mod_cast (show k ≤ L*balanced_quota k L i+L by omega)
  have above : (L:ℝ)*(balanced_quota k L i:ℝ) ≤ k+L := by
    exact_mod_cast (show L*balanced_quota k L i ≤ k+L by omega)
  have eq' : (L:ℝ)*p=((L:ℝ)*(balanced_quota k L i:ℝ))/k := by dsimp [p];ring
  have cap : (L:ℝ) ≤ k := by exact_mod_cast fits
  have width : |(L:ℝ)*p-1| ≤ (L:ℝ)/k := by
    rw [eq',show (L:ℝ)*(balanced_quota k L i:ℝ)/k-1 =
        ((L:ℝ)*(balanced_quota k L i:ℝ)-k)/k by field_simp,abs_div,abs_of_pos ki]
    apply div_le_div_of_nonneg_right _ ki.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have bound : (L:ℝ)*p ≤ 2 := by
    have one : (L:ℝ)/k ≤ 1 := (div_le_one ki).mpr cap
    linarith only [(abs_le.mp width).2,one]
  have pp : 0 ≤ p := by dsimp [p];positivity
  calc _ = |(L:ℝ)*p-1| * |((L:ℝ)*p+1)| * |r| := by
           rw [←abs_mul,←abs_mul]
           congr 1
           ring
       _ ≤ ((L:ℝ)/k)*3*(k:ℝ) := by
           rw [abs_of_nonneg rp,abs_of_nonneg (by positivity : 0≤(L:ℝ)*p+1)]
           gcongr
           linarith
       _ = _ := by field_simp <;> ring

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.quota_rounding_error
