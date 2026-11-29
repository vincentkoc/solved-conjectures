import Green33DefectOneMarginalMoment

/-! At equality f=3, the projected multiplicities are zero or three.
Reducing the doubled-square law away from zero modulo nine makes
all nonzero classes have the same multiplicity. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem triple_impossible (B:Mask G) (m:ℕ) (large:3≤ m) (order:Fintype.card G=m) (odd:Odd (Fintype.card G))
    (mass:total B=(m:ℤ)+1) (zero:B.coeff 0=0) (levels:∀ z,B.coeff z=0 ∨ B.coeff z=3)
    (law:B^2+push (doubling _) B=((2*(m+1):ℕ):Mask G)+(((m:ℤ)+1:ℤ):Mask G)*whole _):False:=by
  have nine (z:G):(9:ℤ)∣(B^2).coeff z:=by
    rw [pow_two,coeff_conv]
    apply dvd_sum
    intro x _
    rcases levels x with h|h <;> rcases levels (-x+z) with j|j <;> rw [h,j] <;> decide
  have mod9 (x:G) (nz:x≠0):(9:ℤ)∣(m:ℤ)+1-B.coeff x:=by
    let t:=doubling G x
    have ne:t≠0:=by
      intro eq;apply nz;apply (double_bijective odd).injective
      simpa only [map_zero] using eq
    have row:=congrArg (fun M:Mask G=>M.coeff t) law
    have base:(((2*(m+1):ℕ):Mask G)).coeff t=0:=by
      rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg (Ne.symm ne)]
    have bit:(push (doubling _) B).coeff t=B.coeff x:=push_of_inj _ (double_bijective odd).injective _ _
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,base,zero_add,bit,scalar_coeff,
      whole,vector_coeff,mul_one] at row
    have e:(m:ℤ)+1-B.coeff x=(B^2).coeff t:=by linarith only [row]
    rw [e];exact nine _
  obtain ⟨u,hu⟩:∃ x:G,B.coeff x=3:=by
    by_contra! none
    have all (x:G):B.coeff x=0:=(levels x).resolve_right (none x)
    simp [total,all] at mass
    omega
  have um:=mod9 u (by intro h;rw [h,zero] at hu;omega)
  have const (x:G) (nz:x≠0):B.coeff x=3:=by
    have a:=mod9 x nz;rcases levels x with h|h <;> omega
  have sm: (∑ x∈univ.erase (0:G),B.coeff x)=((m-1:ℕ):ℤ)*3:=by
    calc _=∑ _x∈univ.erase (0:G),(3:ℤ):=sum_congr rfl (fun x hx=>const x (ne_of_mem_erase hx))
         _=_:=by simp [card_erase_of_mem,order]
  have h:=sum_erase_add univ (fun x:G=>B.coeff x) (mem_univ 0)
  change (∑ x:G,B.coeff x)=(m:ℤ)+1 at mass
  rw [sm,zero,mass] at h
  omega

#print axioms triple_impossible
end
end Green33FiniteDefectOne
