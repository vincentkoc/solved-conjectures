import Green33SlideOverlapEnergy

/-! A pointwise lower bound on the weighted sum rows bounds the nonconstant Fourier spectrum. -/
namespace Green33SupportProfile
open Finset Green33SlideConcentration
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]

def row (w : G→ℝ) (z : G) : ℝ := ∑ x,w x*w (z-x)
def surplus (w : G→ℝ) (t : ℝ) (z : G) : ℝ := row w z-t

theorem row_mass (w : G→ℝ) : ∑ z,row w z=(∑ x,w x)^2 := by
  have shift (x : G) : ∑ z,w (z-x)=∑ y,w y := by
    simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-x)) w
  simp only [row]
  rw [sum_comm]
  simp only [←mul_sum,shift,←sum_mul,sq]

theorem row_transform (w : G→ℝ) (χ : AddChar G ℂ) :
    transform (fun z=>(row w z:ℂ)) χ=(transform (fun x=>(w x:ℂ)) χ)^2 := by
  let F := transform (fun x=>(w x:ℂ)) χ
  have shift (x : G) : ∑ z,(w (z-x):ℂ)*χ z=χ x*F := by
    calc
      _ = ∑ y,(w ((y+x)-x):ℂ)*χ (y+x) :=
        (Equiv.sum_comp (Equiv.addRight x) (fun z=>(w (z-x):ℂ)*χ z)).symm
      _ = _ := by simp [F,transform,χ.map_add_eq_mul,mul_sum,mul_comm,mul_left_comm]
  change (∑ z,(row w z:ℂ)*χ z)=F^2
  simp only [row,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,shift]
  calc
    _ = ∑ x,((w x:ℂ)*χ x)*F := by simp only [mul_assoc]
    _ = F^2 := by rw [←sum_mul,sq];rfl

theorem surplus_mass (w : G→ℝ) (t : ℝ) :
    ∑ z,surplus w t z=(∑ x,w x)^2-(Fintype.card G:ℝ)*t := by
  simp [surplus,sum_sub_distrib,row_mass]

theorem surplus_transform (w : G→ℝ) (t : ℝ) (χ : AddChar G ℂ) (ne : χ≠0) :
    transform (fun z=>(surplus w t z:ℂ)) χ=(transform (fun x=>(w x:ℂ)) χ)^2 := by
  rw [←row_transform]
  simp only [transform,surplus,Complex.ofReal_sub,sub_mul,sum_sub_distrib,←mul_sum,
    AddChar.sum_eq_zero_iff_ne_zero.mpr ne,mul_zero,sub_zero]

theorem row_spectral_bound (w : G→ℝ) (t : ℝ) (floor : ∀ z,t≤row w z)
    (χ : AddChar G ℂ) (ne : χ≠0) :
    ‖transform (fun x=>(w x:ℂ)) χ‖^2 ≤ (∑ x,w x)^2-(Fintype.card G:ℝ)*t := by
  rw [←norm_pow,←surplus_transform w t χ ne,←surplus_mass]
  have pos (z : G) : 0 ≤ surplus w t z := sub_nonneg.mpr (floor z)
  simpa [transform,norm_mul,AddChar.norm_apply,Real.norm_eq_abs,abs_of_nonneg (pos _)] using
    norm_sum_le (s:=(univ:Finset G)) (f:=fun z=>(surplus w t z:ℂ)*χ z)

#print axioms row_mass
#print axioms row_transform
#print axioms surplus_mass
#print axioms surplus_transform
#print axioms row_spectral_bound
end Green33SupportProfile
