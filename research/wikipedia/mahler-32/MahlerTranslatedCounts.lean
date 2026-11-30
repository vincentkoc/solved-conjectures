import MahlerOriginalCount

/-! # A translated-interval count for the original Mahler problem -/

namespace Mahler32.Survivors

theorem translated_count {B X : ℝ} (hB : 0≤B) (hX : 1≤X) :
    let Z := {x : ℝ | IsZNumber x ∧ B≤x ∧ x<B+X}
    Z.Finite ∧ (Z.ncard:ℝ) ≤ (9/2)*(1+(3/2)*X)^exponent := by
  let Z := {x : ℝ | IsZNumber x ∧ B≤x ∧ x<B+X}
  let a := ⌊(3/2)*B⌋₊
  have lo : (a:ℝ) ≤ (3/2)*B := Nat.floor_le (by linarith)
  have hi : (3/2)*B < (a:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨k,low,high⟩ := exists_nat_pow_near (x:=1+(3/2:ℝ)*X) (by linarith) (by norm_num : (1:ℝ)<2)
  obtain ⟨finite,bound⟩ := original_block a (k+1)
  have sub : Z ⊆ originalBlock a (k+1) := by
    intro x hx
    exact ⟨hx.1,by linarith only [lo,hx.2.1],by linarith only [hi,high,hx.2.2]⟩
  have nonneg : 0≤exponent := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have scale := Real.rpow_le_rpow (by positivity : (0:ℝ)≤2^k) low nonneg
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num),
    two_pow_exponent] at scale
  have cnt : (Z.ncard:ℝ) ≤ (originalBlock a (k+1)).ncard := by exact_mod_cast Set.ncard_le_ncard sub finite
  rw [pow_succ] at bound
  exact ⟨finite.subset sub,by change (Z.ncard:ℝ) ≤ _; linarith only [cnt,bound,scale]⟩

/-- Canonical statement comparison. -/
theorem original_type : (type_of% Mahler32.mahler_conjecture) ↔ ∀ x : ℝ, IsZNumber x → False := Iff.rfl

end Mahler32.Survivors

#print axioms Mahler32.Survivors.translated_count
#print axioms Mahler32.Survivors.original_type
