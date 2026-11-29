import Green33SquareOrderIntegralMasks
import Green33SquareOrderAdicRigidity

/-! Descending an odd-order group automorphism past the constant masks. -/
namespace Green33SquareOrder
noncomputable section
open Finset
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def move (e:G≃+G):Mask G≃+*Mask G:=AddMonoidAlgebra.mapDomainRingEquiv ℤ e

theorem move_whole (e:G≃+G):move e (whole G)=whole G:=by
  change move e (∑ z:G,AddMonoidAlgebra.single z 1)=_
  rw [map_sum]
  simp only [move,AddMonoidAlgebra.mapDomainRingEquiv_single]
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _=>rfl)

def reducedMove (e:G≃+G):Reduced G≃+*Reduced G:=
  Ideal.quotientEquiv _ _ (move e) (by simp [flatIdeal,Ideal.map_span,move_whole])

theorem whole_zero:Ideal.Quotient.mk (flatIdeal G) (whole G)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem divisible_gap (A:Mask G) (b:ℤ) (d:(b:Reduced G)∣Ideal.Quotient.mk (flatIdeal G) A)
    (u v:G):b∣A.coeff u-A.coeff v:=by
  obtain ⟨w,hw⟩:=d
  obtain ⟨C,rfl⟩:=Ideal.Quotient.mk_surjective w
  let π:=Ideal.Quotient.mk (flatIdeal G)
  have h:π (A-(b:Mask G)*C)=0:=by simp only [map_sub,map_mul,map_intCast];exact sub_eq_zero.mpr hw
  have cert:=equal_gap _ h u v
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,scalar_coeff] at cert
  exact ⟨C.coeff u-C.coeff v,by linarith only [cert]⟩

private theorem all_powers_zero (x:ℤ) (p:ℕ) (prime:2≤p)
    (h:∀ n:ℕ,(p:ℤ)^(n+1)∣x):x=0:=by
  by_contra ne
  have pp:0<x.natAbs:=Int.natAbs_pos.mpr ne
  have d:=Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at d
  have cut:=Nat.le_of_dvd pp d
  have grow:=Nat.pow_le_pow_left prime (x.natAbs+1)
  have hi:x.natAbs+1<2^(x.natAbs+1):=Nat.lt_two_pow_self
  omega

theorem off_axis (e:G≃+G) (A:Mask G) (k:ℤ) (p:ℕ) (prime:2≤p)
    (eq:(Ideal.Quotient.mk (flatIdeal G) A)^2+reducedMove e (Ideal.Quotient.mk (flatIdeal G) A)=k)
    (pk:(p:ℤ)∣k) (nil:∃ m:ℕ,(p:Reduced G)∣(Ideal.Quotient.mk (flatIdeal G) A)^m)
    (u v:G) (hu:u≠0) (hv:v≠0):A.coeff u=A.coeff v:=by
  obtain ⟨m,hm⟩:=nil
  let β:=reducedMove e
  let x:=Ideal.Quotient.mk (flatIdeal G) A
  have seed:=nilpotent_seed β p k x eq pk m hm
  apply sub_eq_zero.mp
  apply all_powers_zero _ p prime
  intro n
  obtain ⟨a,_,w,hw⟩:=scalar_lifts β p k x eq pk seed n
  apply scalar_gap A a ((p:ℤ)^(n+1)) w _ u v hu hv
  simpa only [Int.cast_pow,Int.cast_natCast] using hw

#print axioms off_axis
#print axioms divisible_gap
end
end Green33SquareOrder
