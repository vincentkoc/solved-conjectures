import CunninghamJonesCubicCurve
import CunninghamJonesCubicChord

/-! A congruence obstruction on the cyclic subgroup of the published Jones curve generator. -/
namespace CunninghamChain.JonesCubicCurve
open WeierstrassCurve.Affine
noncomputable section

def gate : curve.Point → Prop
  | .zero => False
  | .some x y _ => divisibleY x y

private theorem avoid_pole {x y : ℚ} (h : divisibleY x y) : x≠89/64 := by
  obtain ⟨a,b,c,⟨k,ck⟩,rfl,_⟩ := h
  have cn : (c:ℚ)≠0 := by exact_mod_cast (show c≠0 by omega)
  intro eq
  field_simp [cn] at eq
  have e : a*64=c*89 := by exact_mod_cast eq
  omega

theorem translate {Q : curve.Point} (h : gate Q) (sgn : Bool) :
    gate (Q+(if sgn then -P4 else P4)) := by
  rcases Q with _|⟨x,y,nons⟩
  · exact False.elim h
  change divisibleY x y at h
  have eq : y^2=x^3+6*x-11 := by
    have H := (curve.equation_iff ..).mp nons.1
    simpa [curve,sub_eq_add_neg] using H
  have ne := avoid_pole h
  have step (B : ℤ) (sq : B^2=93^2) {ny : curve.Nonsingular (89/64) ((B:ℚ)/512)} :
      gate ((Point.some x y nons)+(.some (89/64) ((B:ℚ)/512) ny)) := by
    rw [Point.add_of_X_ne ne]
    change divisibleY (curve.addX x (89/64) (curve.slope x (89/64) y ((B:ℚ)/512))) _
    rw [slope_of_X_ne ne]
    let m := ((B:ℚ)/512-y)/(89/64-x)
    have s : (y-(B:ℚ)/512)/(x-89/64)=m := by
      unfold m
      rw [←neg_div_neg_eq,neg_sub,neg_sub]
    simp only [s,addX,addY,negAddY,negY,curve,zero_mul,add_zero,sub_zero]
    convert chord_preserves eq h B sq using 1
    ring
  cases sgn
  · exact step (-93) (by decide)
  · simp only [if_true,P4,Point.neg_some]
    convert step 93 (by decide) (ny:=on_curve (by norm_num)) using 1
    norm_num [curve,negY]

private theorem gate_four_add (Q : curve.Point) : gate (Q+P4) ↔ gate Q := by
  constructor
  · intro h
    simpa using translate h true
  · intro h
    exact translate h false

private theorem period (n : ℤ) : gate ((n+4) • P) ↔ gate (n • P) := by
  have fourP : (4:ℤ) • P=P4 := by
    rw [show (4:ℤ)=1+1+(1+1) by decide,add_zsmul,add_zsmul,one_zsmul,twice,four]
  rw [add_zsmul,fourP,gate_four_add]

private theorem gate_integer {x y : ℤ} (h : divisibleY (x:ℚ) (y:ℚ)) : 8∣y := by
  obtain ⟨a,b,c,⟨k,hk⟩,_,eq⟩ := h
  have cn : (c:ℚ)≠0 := by exact_mod_cast (show c≠0 by omega)
  have mul : y*c=8*b := by exact_mod_cast (eq_div_iff cn).mp eq
  have co : IsCoprime (8:ℤ) c := by
    have two : IsCoprime (2:ℤ) c := ⟨-k,1,by omega⟩
    exact (show (2:ℤ)^3=8 by decide) ▸ two.pow_left
  exact co.dvd_of_dvd_mul_right ⟨b,mul⟩

/-- No integer multiple of the point (2,3) has 2-integral coordinates with y divisible by 8. -/
theorem orbit_avoids (n : ℤ) : ¬gate (n • P) := by
  have rep : n = n%4+4*(n/4) := by omega
  have periods (q : ℤ) : gate ((n%4+4*q) • P) ↔ gate ((n%4) • P) := by
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      rw [show n%4+4*(↑q+1)=n%4+4*(q:ℤ)+4 by ring,period]
      exact ih
    | pred q ih =>
      have diff : n%4+4*(-(q:ℤ)-1)+4=n%4+4*(-(q:ℤ)) := by ring
      exact (period (n%4+4*(-(q:ℤ)-1))).symm.trans (diff ▸ ih)
  intro hn
  have rr := (periods (n/4)).mp (rep ▸ hn)
  have rest : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases rest with v|v|v|v
  · simp [v,gate] at rr
  · rw [v,one_zsmul] at rr
    exact (by decide : ¬(8:ℤ)∣3) (gate_integer (x:=2) (y:=3) rr)
  · rw [v,show (2:ℤ)=1+1 by decide,add_zsmul,one_zsmul,twice] at rr
    exact (by decide : ¬(8:ℤ)∣-12) (gate_integer (x:=5) (y:=-12) rr)
  · rw [v,show (3:ℤ)=(1+1)+1 by decide,add_zsmul,add_zsmul,one_zsmul,twice,thrice] at rr
    exact (by decide : ¬(8:ℤ)∣77) (gate_integer (x:=18) (y:=77) rr)

#print axioms translate
#print axioms orbit_avoids
end
end CunninghamChain.JonesCubicCurve
