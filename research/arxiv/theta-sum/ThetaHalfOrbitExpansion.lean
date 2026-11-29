import ThetaHalfOrbitTerms

/-! Modulo thirty-two the cubic term needs only the diagonal of the half-orbit. -/
namespace Arxiv.«2501.03234».ThetaHalfOrbitExpansion
open Finset ThetaHalfOrbitCarry ThetaHalfOrbitTerms
noncomputable section
variable {m : ℕ} [NeZero m]

private theorem sub (f g : ZMod m → ZMod m → ℤ) :
    cellSum (fun i j => f i j-g i j)=cellSum f-cellSum g := by simp [cellSum,sum_sub_distrib]
private theorem add (f g : ZMod m → ZMod m → ℤ) :
    cellSum (fun i j => f i j+g i j)=cellSum f+cellSum g := by simp [cellSum,sum_add_distrib]
private theorem scale (c : ℤ) (f : ZMod m → ZMod m → ℤ) :
    cellSum (fun i j => c*f i j)=c*cellSum f := by simp [cellSum,mul_sum]
private theorem transpose (f : ZMod m → ZMod m → ℤ) :
    cellSum (fun i j => f j i)=cellSum f := sum_comm

def adjusted (f : ZMod m → ℤ) :=
  ∑ i,(wrap i i*f i+f i*f (i+i))

theorem original (f : ZMod m → ℤ) (hf : ∀ i,(f i)^2=f i) :
    2*cellSum (fun i j => carry i j*(1-2*f i)*(1-2*f j)*(1-2*f (i+j))) ≡
      2*m+8*(moment f+count f*(count f+1)-2*adjusted f)-4*m*count f [ZMOD 32] := by
  let A := fun i j : ZMod m => carry i j*f i*f j
  let B := fun i j : ZMod m => carry i j*f i*f (i+j)
  let C := fun i j : ZMod m => A i j*f (i+j)
  let W := fun i j : ZMod m => wrap i j*f i*f j
  let D := fun i j : ZMod m => carry i j*f i
  let T := fun i j : ZMod m => carry i j*f (i+j)
  have one (i j : ZMod m) : carry i j*(1-2*f i)*(1-2*f j)*(1-2*f (i+j))=
      carry i j-2*(D i j+D j i+T i j)+4*(A i j+B i j+B j i)-8*C i j := by
    dsimp [A,B,C,D,T];rw [carry_comm j i,add_comm j i];ring
  simp_rw [one]
  simp only [sub,add,scale,transpose D,transpose B,total_carry]
  have hA : cellSum A=count f^2-2*cellSum W := source_pair f
  have hB : cellSum B=count f := by simpa only [B,count,hf] using shifted_quadratic f
  have hD : cellSum D=(m:ℤ)*count f-2*moment f := right_term f
  have hT : cellSum T=(2-(m:ℤ))*count f+2*moment f := target_term f
  rw [hA,hB,hD,hT]
  have hc : cellSum W+cellSum C ≡ adjusted f [ZMOD 2] := by
    unfold adjusted;rw [sum_add_distrib]
    exact (wrap_diagonal f hf).add (cubic_diagonal f hf)
  have hc' : 16*(cellSum W+cellSum C) ≡ 16*adjusted f [ZMOD 32] := hc.mul_left' (c:=16)
  have eqn : 2*((m:ℤ)-2*((m*count f-2*moment f)+(m*count f-2*moment f)+((2-m)*count f+2*moment f))+
      4*((count f^2-2*cellSum W)+count f+count f)-8*cellSum C)=
      (2*m+8*(moment f+count f*(count f+1))-4*m*count f)-16*(cellSum W+cellSum C) := by ring
  rw [eqn]
  have out := (Int.ModEq.refl (2*(m:ℤ)+8*(moment f+count f*(count f+1))-4*m*count f)).sub hc'
  convert out using 1 <;> ring

#print axioms original
end
end Arxiv.«2501.03234».ThetaHalfOrbitExpansion
