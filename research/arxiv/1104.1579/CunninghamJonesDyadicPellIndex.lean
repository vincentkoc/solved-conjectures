import CunninghamJonesDyadicPellRank
import CunninghamJonesNormMinusEleven

/-! An integral norm quotient locates a dyadic solution at one Pell index. -/
namespace CunninghamChain.JonesPellGap

theorem dyadic_pell_representation {h l u v : ℕ} (base : 2 ≤ h) (lt : h < l)
    (aa : 3*u^2=(2^h)^2+11) (bb : 3*v^2=(2^l)^2+11) :
    ∃ i : ℕ,0 < i ∧ i < h+l ∧ 2^h∣yy i ∧
      ((2^h*(xx i:ℤ)+3*u*yy i).natAbs=2^l ∨ (2^h*(xx i:ℤ)-3*u*yy i).natAbs=2^l) := by
  let A := 2^h
  let B := 2^l
  have ab : A < B := Nat.pow_lt_pow_right (by decide) lt
  have four : 4 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) base
  have uc : u ≤ A := by change 3*u^2=A^2+11 at aa;nlinarith
  have vc : v ≤ B := by change 3*v^2=B^2+11 at bb;nlinarith
  have az : (A:ℤ)^2-3*(u:ℤ)^2= -11 := by
    have e : 3*(u:ℤ)^2=(A:ℤ)^2+11 := by exact_mod_cast aa
    linarith
  have bz : (B:ℤ)^2-3*(v:ℤ)^2= -11 := by
    have e : 3*(v:ℤ)^2=(B:ℤ)^2+11 := by exact_mod_cast bb
    linarith
  have inv : ((A:ℤ):ZMod 11)≠0 := by
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    dsimp [A];push_cast;exact pow_ne_zero _ (by decide)
  obtain ⟨w,X,Y,sign,hX,hY,norm,back⟩ := norm_quotient az bz inv
  have yw : w.natAbs=v := by rcases sign with rfl|rfl <;> simp
  have size := Int.natAbs_sub_le ((A:ℤ)*B) (3*(u:ℤ)*w)
  rw [←hX] at size
  simp only [Int.natAbs_mul,Int.natAbs_natCast,yw] at size
  have bd : X.natAbs < A*B := by
    change 11*X.natAbs ≤ A*B+3*u*v at size
    have p : 0 < A*B := Nat.mul_pos (by omega) (by omega)
    nlinarith only [p,size,Nat.mul_le_mul uc vc]
  have yn : Y≠0 := by
    rintro rfl
    simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0),sub_zero] at norm back
    rcases sq_eq_one_iff.mp norm with rfl|rfl <;> simp at back <;> omega
  have qa : A∣B := pow_dvd_pow _ lt.le
  have dv : (A:ℤ)∣11*Y := hY ▸ dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left (by exact_mod_cast qa) _)
  have nd := Int.natCast_dvd.mp dv
  change A∣(11*Y).natAbs at nd
  rw [Int.natAbs_mul] at nd
  have co : A.Coprime 11 := (by decide : Nat.Coprime 2 11).pow_left _
  have dy : A∣Y.natAbs := co.dvd_of_dvd_mul_left nd
  have an : ((X.natAbs:ℤ))^2-3*((Y.natAbs:ℤ))^2=1 := by simpa only [Int.natCast_natAbs,sq_abs] using norm
  have natural : X.natAbs^2=1+3*Y.natAbs^2 := by exact_mod_cast (show (X.natAbs:ℤ)^2=1+3*(Y.natAbs:ℤ)^2 by linarith only [an])
  obtain ⟨i,hx,hy⟩ := Pell.eq_pell (a:=2) (by decide) (x:=X.natAbs) (y:=Y.natAbs) (by
    change X.natAbs*X.natAbs-3*Y.natAbs*Y.natAbs=1
    rw [←sq,show 3*Y.natAbs*Y.natAbs=3*Y.natAbs^2 by ring,natural];omega)
  change Y.natAbs=yy i at hy
  change X.natAbs=xx i at hx
  have small : 2^i < 2^(h+l) := (Pell.xn_ge_a_pow (a:=2) (by decide) i).trans_lt (by change xx i < 2^(h+l);rwa [←hx,pow_add])
  refine ⟨i,?_,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small,by simpa only [←hy] using dy,?_⟩
  · by_contra! zero
    have : i=0 := by omega
    rw [this] at hy
    exact yn (Int.natAbs_eq_zero.mp hy)
  · change ((A:ℤ)*(xx i:ℤ)+3*u*yy i).natAbs=B ∨ ((A:ℤ)*(xx i:ℤ)-3*u*yy i).natAbs=B
    rw [←hx,←hy,Int.natCast_natAbs,Int.natCast_natAbs]
    have add : ((A:ℤ)*X+3*u*Y).natAbs=B := by rw [back];simp
    by_cases xp : 0 ≤ X <;> by_cases yp : 0 ≤ Y
    · exact Or.inl (by simpa [abs_of_nonneg xp,abs_of_nonneg yp] using add)
    · exact Or.inr (by simpa [abs_of_nonneg xp,abs_of_neg (by omega : Y < 0),sub_eq_add_neg] using add)
    · right;rw [abs_of_neg (by omega : X < 0),abs_of_nonneg yp,show (A:ℤ)*(-X)-3*u*Y = -((A:ℤ)*X+3*u*Y) by ring];simpa only [Int.natAbs_neg] using add
    · left;rw [abs_of_neg (by omega : X < 0),abs_of_neg (by omega : Y < 0),show (A:ℤ)*(-X)+3*u*(-Y) = -((A:ℤ)*X+3*u*Y) by ring];simpa only [Int.natAbs_neg] using add

theorem dyadic_pell_index {h l u v : ℕ} (base : 2 ≤ h) (lt : h < l)
    (aa : 3*u^2=(2^h)^2+11) (bb : 3*v^2=(2^l)^2+11) :
    ∃ i : ℕ,0 < i ∧ i < h+l ∧ 2^h∣yy i ∧
      (((2:ℤ)^l)∣2^h*(xx i:ℤ)+3*u*yy i ∨ ((2:ℤ)^l)∣2^h*(xx i:ℤ)-3*u*yy i) := by
  obtain ⟨i,hi,lt,div,eq⟩ := dyadic_pell_representation base lt aa bb
  refine ⟨i,hi,lt,div,?_⟩
  have convertD {z : ℤ} (e : z.natAbs=2^l) : (2:ℤ)^l∣z := by
    rw [←Nat.cast_ofNat (n:=2) (R:=ℤ),←Nat.cast_pow]
    exact Int.natCast_dvd.mpr (e ▸ dvd_rfl)
  exact eq.imp convertD convertD

#print axioms dyadic_pell_representation
#print axioms dyadic_pell_index
end CunninghamChain.JonesPellGap
