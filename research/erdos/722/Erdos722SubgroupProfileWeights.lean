import Erdos722BinaryFrameDensities
import Erdos722SubgroupFrameFactors
import Erdos722SubgroupDimensionLoss

/-! # Profile multiplicities and common intersection–codimension symmetry -/

namespace Erdos722.SlopeLimit
open SlopeCensus
noncomputable section

theorem frame_weight (n r : ℕ) (hr : r≤n) : (frameCount n r : ℝ) =
    powTwo ((n:ℝ)*r)*phi n / phi (n-r) := by
  apply (eq_div_iff (phi_bounds _).1.ne').2
  have eq := frame_real (n-r) r
  rw [Nat.sub_add_cancel hr] at eq
  rw [←Nat.cast_mul,powTwo_nat]
  exact eq

theorem basis_weight (r : ℕ) : (basisCount r : ℝ)=powTwo ((r:ℝ)*r)*phi r := by
  rw [←Nat.cast_mul,powTwo_nat,basis_real]

theorem multiplicity_real (d k a b c h : ℕ) :
    (SlopeCensus.multiplicity d (k,a,b,c,h) : ℝ) =
      (frameCount d k:ℝ)*(frameCount a h*(frameCount b h*(frameCount c h:ℝ)))*
        frameCount (d-k) (a+b+c-h)/
      (basisCount k*(basisCount h*(basisCount a*(basisCount b*(basisCount c:ℝ))))) := by
  have positive (i : ℕ) : 0<(basisCount i:ℝ) := by exact_mod_cast basisCount_pos i
  apply (eq_div_iff (mul_pos (positive k) (mul_pos (positive h)
    (mul_pos (positive a) (mul_pos (positive b) (positive c))))).ne').2
  exact_mod_cast multiplicity_times_bases d k a b c h

def spanSize (u v w h : ℕ) := u+v+w+2*h

def ambient (k t u v w h : ℕ) := k+t+spanSize u v w h

def count (k t u v w h : ℕ) :=
  SlopeCensus.multiplicity (ambient k t u v w h) (k,u+h,v+h,w+h,h)

theorem count_formula (k t u v w h : ℕ) :
    let d := ambient k t u v w h
    (count k t u v w h:ℝ) =
      powTwo (3*(d:ℝ)^2/4-loss d k t u v w) * phi d /
        (phi k*phi t*phi u*phi v*phi w*phi h) := by
  let s := spanSize u v w h
  let n := t+s
  let d := ambient k t u v w h
  let a := u+h
  let b := v+h
  let c := w+h
  change (SlopeCensus.multiplicity d (k,a,b,c,h):ℝ)=_
  have dk : d-k=n := by dsimp [d,ambient,n,s];omega
  have total : a+b+c-h=s := by dsimp [s,spanSize,a,b,c];omega
  have ns : n-s=t := by dsimp [n];omega
  have ah : a-h=u := Nat.add_sub_cancel _ _
  have bh : b-h=v := Nat.add_sub_cancel _ _
  have ch : c-h=w := Nat.add_sub_cancel _ _
  have dk' : k≤d := by dsimp [d,ambient];omega
  have hle : h≤a ∧ h≤b ∧ h≤c := by dsimp [a,b,c];omega
  have sle : s≤n := by dsimp [n];omega
  rw [multiplicity_real,dk,total,frame_weight d k dk',frame_weight a h hle.1,
    frame_weight b h hle.2.1,frame_weight c h hle.2.2,frame_weight n s sle,dk,ah,bh,ch,ns]
  simp only [basis_weight]
  let e := (d:ℝ)*k+a*(h:ℝ)+b*(h:ℝ)+c*(h:ℝ)+n*(s:ℝ)
  let z := (k:ℝ)*k+h*(h:ℝ)+a*(a:ℝ)+b*(b:ℝ)+c*(c:ℝ)
  have eq : e-z=3*(d:ℝ)^2/4-loss d k t u v w := by
    simpa [e,z,d,ambient,n,s,spanSize,a,b,c,Nat.cast_add,Nat.cast_mul,add_assoc] using
      exponent_identity (k:ℝ) t u v w h
  rw [←eq,powTwo_sub]
  dsimp only [e,z]
  simp only [powTwo_add]
  field_simp [(phi_bounds _).1.ne',(powTwo_pos _).ne']
  ring

/-- Swapping common intersection dimension and unused ambient dimension
preserves the number of literal labelled subgroups. -/
theorem count_swap (k t u v w h : ℕ) : count k t u v w h=count t k u v w h := by
  have d : ambient k t u v w h=ambient t k u v w h := by simp [ambient,add_comm k t]
  apply Nat.cast_injective (R:=ℝ)
  rw [count_formula,count_formula,d,loss_swap (ambient t k u v w h) k t]
  rw [mul_comm (phi k) (phi t)]

#print axioms count_swap
#print axioms count_formula
#print axioms multiplicity_real
end
end Erdos722.SlopeLimit