import CunninghamJonesMovingBaseCount

/-! Balancing the single-generator and two-generator order counts gives
a sixth-sevenths exponent uniform in the maximum Jones parameter. -/
namespace CunninghamChain.JonesOrderGrid
open Real Finset
open scoped Classical
noncomputable section

theorem power_saving (T X : ℕ) (hx : 1 ≤ X) :
    ((badBases T X).card:ℝ) ≤ 1+(T+1)*(4*(T:ℝ))+304*T*(X:ℝ)^(6/7:ℝ) := by
  let U := (X:ℝ)^(1/7:ℝ)
  have xr : (1:ℝ) ≤ X := by exact_mod_cast hx
  have u1 : 1 ≤ U := one_le_rpow xr (by norm_num)
  have up : 0 ≤ U := zero_le_one.trans u1
  have u7 : U^7=(X:ℝ) := by
    dsimp [U]
    rw [←rpow_mul_natCast (Nat.cast_nonneg X)];norm_num
  have u6 : U^6=(X:ℝ)^(6/7:ℝ) := by
    dsimp [U]
    rw [←rpow_mul_natCast (Nat.cast_nonneg X)];norm_num
  let R := ⌈U^2⌉₊
  let H := ⌈U^3⌉₊
  have rlo : U^2 ≤ (R:ℝ) := Nat.le_ceil _
  have hlo : U^3 ≤ (H:ℝ) := Nat.le_ceil _
  have cut : X ≤ (R+1)^2*H := by
    have real_cut : (X:ℝ) ≤ ((R:ℝ)+1)^2*(H:ℝ) := by
      calc
        (X:ℝ) = (U^2)^2*U^3 := by rw [←u7];ring
        _ ≤ _ := by gcongr; linarith
    exact_mod_cast real_cut
  have est := uniform_count T X R H cut
  have cast : ((badBases T X).card:ℝ) ≤ 1+(T+1)*(4*(T:ℝ))+4*T*((H:ℝ)^2+4*((R:ℝ)+1)^2*R) := by exact_mod_cast est
  have ceilbd (z : ℝ) (hz : 1 ≤ z) : (⌈z⌉₊:ℝ) ≤ 2*z :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hz)).le.trans (by linarith)
  have two : 1 ≤ U^2 := one_le_pow₀ u1
  have rhi := ceilbd _ two
  have hhi := ceilbd _ (one_le_pow₀ u1 : 1 ≤ U^3)
  have radd : (R:ℝ)+1 ≤ 3*U^2 := by change (⌈U^2⌉₊:ℝ)+1 ≤ _;linarith
  have w : (H:ℝ)^2+4*((R:ℝ)+1)^2*R ≤ 76*U^6 := by
    calc
      _ ≤ (2*U^3)^2+4*(3*U^2)^2*(2*U^2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ _ := cast
    _ ≤ 1+(T+1)*(4*(T:ℝ))+4*T*(76*U^6) := by gcongr
    _ = _ := by rw [u6];ring

theorem growing_parameter_count (X : ℕ) (hx : 1 ≤ X) {α : ℝ} (lo : 0 ≤ α) (hi : α ≤ 1/7) :
    ((badBases ⌊(X:ℝ)^α⌋₊ X).card:ℝ) ≤ 313*(X:ℝ)^(6/7+α) := by
  have xr : (1:ℝ) ≤ X := by exact_mod_cast hx
  have xp := zero_lt_one.trans_le xr
  let A := (X:ℝ)^α
  let B := (X:ℝ)^(6/7:ℝ)
  have a : 1 ≤ A := one_le_rpow xr lo
  have b : 1 ≤ B := one_le_rpow xr (by norm_num)
  have ab : A ≤ B := rpow_le_rpow_of_exponent_le xr (by linarith : α ≤ 6/7)
  have fl : (⌊A⌋₊:ℝ) ≤ A := Nat.floor_le (zero_le_one.trans a)
  have first := power_saving ⌊A⌋₊ X hx
  have budget : ((⌊A⌋₊:ℝ)+1)*(4*⌊A⌋₊) ≤ (2*B)*(4*A) := by
    gcongr; linarith
  have one : 1 ≤ A*B := one_le_mul_of_one_le_of_one_le a b
  have major : 304*(⌊A⌋₊:ℝ)*B ≤ 304*A*B := by gcongr
  change _ ≤ 313*(X:ℝ)^(6/7+α)
  rw [rpow_add xp]
  change _ ≤ 313*(B*A)
  change _ ≤ 1+((⌊A⌋₊:ℝ)+1)*(4*⌊A⌋₊)+304*⌊A⌋₊*B at first
  linarith only [first,budget,major,one]

#print axioms power_saving
#print axioms growing_parameter_count
end
end CunninghamChain.JonesOrderGrid
