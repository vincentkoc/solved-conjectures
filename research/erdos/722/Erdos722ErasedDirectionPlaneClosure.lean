import Mathlib.Tactic.LinearCombination
import Erdos722AffineSubfieldTransport

/-! In an affine scalar plane, the two axes still generate every point
by secants after all lines of one other direction are discarded. -/
namespace Erdos722.ErasedDirections
variable {S : Type*} [Field S]

theorem good_secants_fill (c : S) (c0 : c≠0) (c1 : c≠1) (P : S → S → Prop)
    (xAxis : ∀ x,P x 0) (yAxis : ∀ y,P 0 y)
    (sec : ∀ {x y u v},P x y → P u v → x+y≠u+v →
      ∀ k : S,P (x+k*(u-x)) (y+k*(v-y))) (i j : S) : P i j := by
  by_cases iz : i=0
  · exact iz ▸ yAxis j
  let a := i/(1-c)
  have nz : 1-c≠0 := sub_ne_zero.mpr c1.symm
  have az : a≠0 := div_ne_zero iz nz
  have prod : a*(1-c)=i := div_mul_cancel₀ _ nz
  have diff : a+0≠0+c*a := by
    simpa only [add_zero,zero_add] using (show a≠c*a from fun e ↦ c1 (mul_right_cancel₀ az (e.symm.trans (one_mul a).symm)))
  have pt := sec (xAxis a) (yAxis (c*a)) diff c
  have first : a+c*(0-a)=i := by linear_combination prod
  rw [first,sub_zero,zero_add] at pt
  let b := c*(c*a)
  have bz : b≠0 := mul_ne_zero c0 (mul_ne_zero c0 az)
  have dir : i+0≠i+b := by simpa using bz
  change P i b at pt
  have col := sec (xAxis i) pt dir (j/b)
  simpa only [sub_self,mul_zero,add_zero,sub_zero,zero_add,div_mul_cancel₀ _ bz] using col

#print axioms good_secants_fill
end Erdos722.ErasedDirections
