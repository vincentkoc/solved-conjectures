import Green33EvenOrderMaskProfile

/-! The fifth-power identity for a centered exact cover in a group of
odd order keeps the quintuple dilation at all sites. -/
namespace Green33TopOrders
open Finset Green33EvenOrderDefect Green33FifthDeficit Green33Multiplicity Green33DilatedProfile
open Green33SparseReflection Green33CrossDilation Green33ReflectionRigidity
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem exact_fifth {R:Type} [CommRing R] (X N P J L k q:R)
    (first:X^2=2*J-N+L) (second:N^2=2*J-P+L) (jj:J^2=q*J) (jn:J*N=k*J) (jx:J*X=k*J) :
    X*P=(4*q+4*L-4*k+2)*k*J-2*L*(X*N)+(L^2+L)*X-X^5 := by
  have fourth:X^4=(4*q+4*L-4*k+2)*J-P+(L^2+L)-2*L*N:=by
    rw [show X^4=(X^2)^2 by ring,first]
    linear_combination 4*jj+second-4*jn
  linear_combination X*fourth+(4*q+4*L-4*k+2)*jx

theorem exact_mask (D:Finset G) (e:ℕ) (bij:Function.Bijective (twice:G→G))
    (profile:∀ z:G,reps D z+diagonalReps D z=if z=0 then D.card+e else 2) :
    let X:=mask 5 D
    let N:=weight D twice
    let P:=weight D fourfold
    let J:=mask 5 (univ:Finset G)
    let k:Algebra5 G:=D.card
    let L:=k+e-2
    let q:Algebra5 G:=Fintype.card G
    X*P=(4*q+4*L-4*k+2)*k*J-2*L*(X*N)+(L^2+L)*X-X^5 := by
  have first:=one_mask D 0 e 0 (by simpa using profile)
  simp only [Nat.cast_zero,zero_mul,add_zero] at first
  have second:=congrArg (doubleMove (G:=G)) first
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_natCast,move_original D,move_weight,move_full bij.2 bij.1] at second
  exact exact_fifth _ _ _ _ _ _ _ first second
    (by rw [pow_two,full_mask,card_univ]) (full_weight _ _) (full_mask _)

#print axioms exact_fifth
#print axioms exact_mask
end Green33TopOrders
