import Erdos478WeightedSignedSlots

/-! # Quadratic support bounds for the mixed and signed product counts -/
namespace Erdos478.WeightedProducts

noncomputable section

def mass (e o m f : ℝ) := (2*e+2*o+3*m+4*f)/4

def mixedCapacity (e o m f : ℝ) :=
  8*e*o+8*m*(e+o)+16*f*(e+o)+6*m^2+16*m*f+8*f^2

def signedCapacity (e o m f : ℝ) := 16*e*o+16*(m+f)*(e+o)+8*(m+f)^2

/-- For weights through two the optimum uses pure and three-slot orbits. -/
theorem low_identity (h e o m f : ℝ) :
    64*(h+2)*(h+4)*(mass e o m f)^2-
      2*(3*h+14)*(h*mixedCapacity e o m f+signedCapacity e o m f)=
      ((3*h+14)*m+(12*h+16)*f-4*(h+2)*mass e o m f)^2+
      16*(2-h)*f*(8*mass e o m f+(3*h-1)*f)+2*(3*h+14)*(2*h+4)*(e-o)^2 := by
  unfold mass mixedCapacity signedCapacity
  ring

/-- For weights above two the optimum uses pure and four-slot orbits. -/
theorem high_identity (h e o m f : ℝ) :
    16*(3*h+2)*(h+1)*(mass e o m f)^2-
      2*(2*h+1)*(h*mixedCapacity e o m f+signedCapacity e o m f)=
      (4*(2*h+1)*f+(3*h+4)*m-4*h*mass e o m f)^2+
      (h-2)*m*(8*(h+1)*mass e o m f-(3*h-1)*m)+2*(2*h+1)*(2*h+4)*(e-o)^2 := by
  unfold mass mixedCapacity signedCapacity
  ring

theorem low_capacity {h e o m f : ℝ} (hh : 0 ≤ h) (two : h ≤ 2)
    (he : 0 ≤ e) (ho : 0 ≤ o) (hm : 0 ≤ m) (hf : 0 ≤ f) :
    (3*h+14)*(h*mixedCapacity e o m f+signedCapacity e o m f) ≤ 32*(h+2)*(h+4)*(mass e o m f)^2 := by
  have coeff : 0 ≤ 8*mass e o m f+(3*h-1)*f := by unfold mass;nlinarith [mul_nonneg hh hf]
  have sign : 0 ≤ 16*(2-h)*f*(8*mass e o m f+(3*h-1)*f) := by positivity
  have spread : 0 ≤ 2*(3*h+14)*(2*h+4)*(e-o)^2 := by positivity
  linarith only [low_identity h e o m f,sign,spread,sq_nonneg ((3*h+14)*m+(12*h+16)*f-4*(h+2)*mass e o m f)]

theorem high_capacity {h e o m f : ℝ} (two : 2 ≤ h)
    (he : 0 ≤ e) (ho : 0 ≤ o) (hm : 0 ≤ m) (hf : 0 ≤ f) :
    4*(2*h+1)*(h*mixedCapacity e o m f+signedCapacity e o m f) ≤ 32*(3*h+2)*(h+1)*(mass e o m f)^2 := by
  have hh : 0 ≤ h := by linarith
  have coeff : 0 ≤ 8*(h+1)*mass e o m f-(3*h-1)*m := by
    unfold mass
    nlinarith [mul_nonneg hh he,mul_nonneg hh ho,mul_nonneg hh hm,mul_nonneg hh hf]
  have sign : 0 ≤ (h-2)*m*(8*(h+1)*mass e o m f-(3*h-1)*m) := by positivity
  have spread : 0 ≤ 2*(2*h+1)*(2*h+4)*(e-o)^2 := by positivity
  linarith only [high_identity h e o m f,sign,spread,sq_nonneg (4*(2*h+1)*f+(3*h+4)*m-4*h*mass e o m f)]

#print axioms low_identity
#print axioms high_identity
#print axioms low_capacity
#print axioms high_capacity
end
end Erdos478.WeightedProducts
