import Green33DefectOneTileMass

/-! Dilation by a prime coprime to the mass of an integral nonnegative
tile preserves its direct factorization. This is the prime step of Tijdeman's
dilation argument, with the ambient finite abelian group unrestricted. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem positive_uniform (Y:Mask G) (p:ℕ) (hp:p.Prime) (pos:∀ z,0≤Y.coeff z)
    (mass:total Y=Fintype.card G) (div:(p:Mask G)∣Y-whole G):Y=whole G:=by
  obtain ⟨W,hw⟩:=div
  have lo (z:G):1≤Y.coeff z:=by
    have h:=congrArg (fun V:Mask G=>V.coeff z) hw
    rw [show (p:Mask G)=((p:ℤ):Mask G) by simp] at h
    simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,scalar_coeff,whole,vector_coeff] at h
    by_contra! bad
    have zero:Y.coeff z=0:=by have m:=pos z;omega
    have one:(p:ℤ)∣1:=⟨-W.coeff z,by rw [zero] at h;linarith only [h]⟩
    have no:p∣1:=by exact_mod_cast one
    exact hp.not_dvd_one no
  have sums:(∑ z:G,(Y.coeff z-1))=0:=by
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact sub_eq_zero.mpr mass
  ext z
  have bd:=single_le_sum (fun x (_:x∈(univ:Finset G))=>sub_nonneg.mpr (lo x)) (mem_univ z)
  rw [sums] at bd
  rw [whole,vector_coeff]
  have l:=lo z
  omega

theorem prime_tile (A B:Mask G) (a p:ℕ) [Fact p.Prime] (cp:a.Coprime p) (mass:total A=a)
    (pa:∀ x,0≤A.coeff x) (pb:∀ x,0≤B.coeff x) (tile:A*B=whole G):
    push (scale p _) A*B=whole G:=by
  let P:=push (scale p G) A
  have same:total P=total A:=push_mass _ _
  have pos:∀ z,0≤P.coeff z:=by intro z;rw [show P=push (scale p G) A from rfl,push_coeff];exact sum_nonneg (fun x _=>pa x)
  have sm:total (P*B)=Fintype.card G:=by
    rw [total_mul,same,←total_mul,tile];simp [total,whole,vector_coeff]
  have pp:p.Prime:=Fact.out
  have ne:(a:ZMod p)≠0:=by
    intro h;exact (pp.coprime_iff_not_dvd.mp cp.symm) ((ZMod.natCast_eq_zero_iff a p).mp h)
  have ferm:(p:ℤ)∣(a:ℤ)^(p-1)-1:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,sub_eq_zero] using ZMod.pow_card_sub_one_eq_one ne
  have eq:A^p*B=(a:Mask G)^(p-1)*whole G:=by
    conv_lhs=>rw [←Nat.sub_add_cancel pp.pos,pow_succ,mul_assoc,tile,power_uniform,mass,Int.cast_natCast]
  obtain ⟨v,hv⟩:=ferm
  have one:(p:Mask G)∣(a:Mask G)^(p-1)-1:=by
    refine ⟨(v:Mask G),?_⟩
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,Int.cast_mul] using congrArg (fun v:ℤ=>(v:Mask G)) hv
  have first: (p:Mask G)∣A^p*B-whole G:=by rw [eq,←sub_one_mul];exact one.trans (dvd_mul_right _ _)
  have second: (p:Mask G)∣(A^p-P)*B:=(integral_frobenius A p).trans (dvd_mul_right _ _)
  apply positive_uniform (P*B) p pp (positive_product _ _ pos pb) sm
  convert dvd_sub first second using 1; ring

#print axioms prime_tile
end
end Green33FiniteDefectOne
