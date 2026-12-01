import HosoyaPrimeRowNormDescent
import HosoyaPrimeRowLucasTrace

/-! Recognizing a signed Lucas displacement by one square over the integers. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

theorem signs (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := neg_one_pow_eq_or ℤ n

theorem lucas_from_norm {z y : ℕ} {s : ℤ} (hs : s=1 ∨ s= -1)
    (eq : (z:ℤ)^2-5*(y:ℤ)^2=4*s) :
    ∃ n : ℕ,traceLucas n=z ∧ fib n=y ∧ (-1:ℤ)^n=s := by
  have par : z%2=y%2 := by
    have h:=congrArg (Int.castRingHom (ZMod 2)) eq
    simp only [map_sub,map_pow,map_mul,map_ofNat] at h
    rw [show (4:ZMod 2)=0 by decide,zero_mul] at h
    have test : ∀ x y : ZMod 2,x^2-5*y^2=0 → x.val=y.val := by decide
    have v:=test (z:ZMod 2) (y:ZMod 2) (by simpa using h)
    simpa only [ZMod.val_natCast] using v
  have le : y≤z := by
    by_contra! lt
    have pr : (0:ℤ)≤((y:ℤ)-z-1)*(y+z+1) := mul_nonneg (by omega) (by positivity)
    rcases hs with rfl|rfl <;> nlinarith [sq_nonneg (y:ℤ)]
  let b:=(z+y)/2
  have twice : 2*b=z+y := by dsimp [b];omega
  have yi : y≤b:=by omega
  have e : (2:ℤ)*b=z+y := by exact_mod_cast twice
  have norm : adjacentNorm y b=s := by
    unfold adjacentNorm
    suffices h : 4*((b:ℤ)^2-(y:ℤ)*b-(y:ℤ)^2)=4*s by omega
    linear_combination eq+(2*(b:ℤ)+(z:ℤ)-(y:ℤ))*e
  obtain ⟨n,yn,bn⟩:=norm_pair_is_fibonacci y b yi (norm ▸ hs)
  refine ⟨n,?_,yn.symm,?_⟩
  · unfold traceLucas;rw [←bn,←yn];omega
  · rw [←fib_norm,←yn,←bn];exact norm

theorem square_displacement {D : ℤ} {r : ℕ}
    (sq : IsSquare (5*(D^2-16*(-1:ℤ)^r))) :
    ∃ d : ℕ, (D=2*traceLucas d ∨ D= -(2*traceLucas d)) ∧ (-1:ℤ)^d=(-1:ℤ)^r := by
  obtain ⟨w,hw⟩:=sq
  have dvd : (5:ℤ)∣w*w:=⟨_,hw.symm⟩
  have pr : Prime (5:ℤ):=by norm_num
  obtain ⟨c,hc⟩:=(pr.dvd_mul.mp dvd).elim id id
  have eq : D^2-5*c^2=16*(-1:ℤ)^r := by
    rw [hc] at hw
    nlinarith only [hw]
  have even : D%2=0 ∧ c%2=0 := by
    have h:=congrArg (Int.castRingHom (ZMod 8)) eq
    simp only [map_sub,map_pow,map_mul,map_ofNat] at h
    rw [show (16:ZMod 8)=0 by decide,zero_mul] at h
    have test : ∀ x y : ZMod 8,x^2-5*y^2=0 → x.val%2=0 ∧ y.val%2=0 := by decide
    have v:=test (D:ZMod 8) (c:ZMod 8) (by simpa using h)
    have hD:=ZMod.val_intCast (n:=8) D
    have hC:=ZMod.val_intCast (n:=8) c
    omega
  let z:=(D/2).natAbs
  let y:=(c/2).natAbs
  have zd : D=2*(D/2):=by omega
  have yc : c=2*(c/2):=by omega
  have zs : (z:ℤ)^2=(D/2)^2:=by simp [z ]
  have ys : (y:ℤ)^2=(c/2)^2:=by simp [y ]
  have norm : (z:ℤ)^2-5*(y:ℤ)^2=4*(-1:ℤ)^r := by
    rw [zs,ys]
    have h : (2*(D/2))^2-5*(2*(c/2))^2=16*(-1:ℤ)^r := by rw [←zd,←yc,eq]
    nlinarith only [h]
  obtain ⟨d,ed,_,par⟩:=lucas_from_norm (signs r) norm
  refine ⟨d,?_,par⟩
  rw [ed]
  change D=2*((D/2).natAbs:ℤ) ∨ D= -(2*((D/2).natAbs:ℤ))
  rw [Int.natCast_natAbs]
  rcases le_total 0 (D/2) with h|h
  · rw [abs_of_nonneg h];exact Or.inl zd
  · rw [abs_of_nonpos h];right;omega

#print axioms square_displacement
end Arxiv.«2211.10788».DeterminantRows
