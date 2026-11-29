import Green33DefectOneMixedProjection

/-! Divisibility of every marginal coefficient by f costs at least
f times the total mass in the central square coefficient. Equality
forces the marginal to have only the two values zero and f. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [DecidableEq K]

theorem push_of_inj (φ:G→+K) (inj:Function.Injective φ) (B:Mask G) (x:G):
    (push φ B).coeff (φ x)=B.coeff x:=by
  rw [push_coeff,sum_filter]
  simp [inj.eq_iff]

theorem marginal_moment (B:Mask G) (n f:ℕ) (L:ℤ) (odd:Odd (Fintype.card G))
    (mass:total B=n) (sym:∀ z,B.coeff (-z)=B.coeff z) (pos:∀ z,0≤B.coeff z)
    (div:∀ z,(f:ℤ)∣B.coeff z) (law:B^2+push (doubling _) B=((2*n:ℕ):Mask G)+(L:Mask G)*whole _):
    (f:ℤ)*n≤2*n+L ∧ ((f:ℤ)*n=2*n+L →
      B.coeff 0=0 ∧ ∀ z,B.coeff z=0 ∨ B.coeff z=f):=by
  have b0:(push (doubling G) B).coeff 0=B.coeff 0:=by
    simpa only [map_zero] using push_of_inj (doubling G) (double_bijective odd).injective B 0
  have central:(∑ z:G,(B.coeff z)^2)+B.coeff 0=2*n+L:=by
    have h:=congrArg (fun M:Mask G=>M.coeff 0) law
    have base:(((2*n:ℕ):Mask G)).coeff 0=(2*n:ℕ):=by rw [AddMonoidAlgebra.natCast_def];simp
    have sq:(B^2).coeff 0=∑ z:G,(B.coeff z)^2:=by simp only [pow_two,coeff_conv,add_zero,sym]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,sq,b0,base,scalar_coeff,whole,vector_coeff,mul_one] at h
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  let w (z:G):=(B.coeff z)^2-(f:ℤ)*B.coeff z
  have nonneg (z:G):0≤w z:=by
    by_cases eq:B.coeff z=0
    · simp [w,eq]
    have p:0<B.coeff z:=lt_of_le_of_ne (pos z) (Ne.symm eq)
    have lo:=Int.le_of_dvd p (div z)
    dsimp only [w]
    nlinarith only [mul_nonneg (pos z) (sub_nonneg.mpr lo)]
  have bal:(∑ z:G,w z)+B.coeff 0=2*n+L-(f:ℤ)*n:=by
    simp only [w,sum_sub_distrib,←mul_sum]
    change (∑ z:G,(B.coeff z)^2)-(f:ℤ)*total B+B.coeff 0=_
    rw [mass];linarith only [central]
  have sm:=sum_nonneg (s:=univ) (fun z _=>nonneg z)
  have p:=pos 0
  refine ⟨by linarith only [sm,bal,p],fun eq=>⟨by linarith only [sm,bal,p,eq],fun z=>?_⟩⟩
  have le:=single_le_sum (s:=univ) (fun z _=>nonneg z) (mem_univ z)
  have wz:w z=0:=by linarith only [nonneg z,le,bal,eq,p]
  have h:B.coeff z*(B.coeff z-f)=0:=by dsimp only [w] at wz;linear_combination wz
  simpa only [sub_eq_zero] using mul_eq_zero.mp h

#print axioms marginal_moment
end
end Green33FiniteDefectOne
