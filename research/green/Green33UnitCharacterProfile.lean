import Green33SingleSurplusProfile

/-! A map with one extra input and unit-magnitude nontrivial character
sums has the same count profile as a one-overlapped surjection. -/
namespace Green33ThinFactor
open Finset Green33SlideConcentration
open scoped Classical ComplexConjugate
variable {I G:Type} [Fintype I] [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem transform_counts (f:I→G) (χ:AddChar G ℂ):
    transform (fun z=>(counts f z:ℂ)) χ=∑ i:I,χ (f i) := by
  have term (z:G):(counts f z:ℂ)*χ z=∑ i:I,(if f i=z then χ z else 0):=by
    rw [←sum_filter];simp only [sum_const,nsmul_eq_mul,counts]
  simp only [transform,term]
  rw [sum_comm];simp

theorem profile_spectrum (f:I→G) (w:G) (profile:∀ z,counts f z=1+(if z=w then 1 else 0))
    (χ:AddChar G ℂ) (ne:χ≠0):∑ i:I,χ (f i)=χ w := by
  rw [←transform_counts]
  have value (z:G):(counts f z:ℂ)=1+(if z=w then 1 else 0):=by rw [profile];split_ifs <;> norm_num
  simp only [transform,value,add_mul,one_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [AddChar.sum_eq_ite,if_neg ne,zero_add];simp

theorem unit_profile (f:I→G) (size:Fintype.card I=Fintype.card G+1)
    (unit:∀ χ:AddChar G ℂ,χ≠0 → ‖∑ i:I,χ (f i)‖=1) :
    ∃ w,∀ z,counts f z=1+(if z=w then 1 else 0) := by
  let u (z:G):ℤ:=(counts f z:ℤ)-1
  have mass:∑ z:G,u z=1:=by
    simp only [u,sum_sub_distrib,←Nat.cast_sum,count_mass,size,Nat.cast_add,Nat.cast_one,sum_const,
      card_univ,nsmul_eq_mul,mul_one];ring
  have mag (χ:AddChar G ℂ):‖transform (fun z=>(u z:ℂ)) χ‖=1:=by
    by_cases eq:χ=0
    · subst χ
      simp only [transform,AddChar.zero_apply,mul_one,←Int.cast_sum,mass,Int.cast_one,norm_one]
    have sub:transform (fun z=>(u z:ℂ)) χ=transform (fun z=>(counts f z:ℂ)) χ-∑ z:G,χ z:=by
      simp only [transform,u,Int.cast_sub,Int.cast_natCast,Int.cast_one,sub_mul,one_mul,sum_sub_distrib]
    rw [sub,transform_counts,AddChar.sum_eq_ite,if_neg eq,sub_zero,unit χ eq]
  have parse:=parseval (fun z=>(u z:ℂ))
  simp only [mag,one_pow,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,mul_one] at parse
  have normalized:∑ z:G,‖(u z:ℂ)‖^2=1:=by
    apply (mul_left_cancel₀ (a:=(Fintype.card G:ℝ)) (by positivity))
    simpa only [mul_one] using parse.symm
  have norm (z:G):‖(u z:ℂ)‖^2=((u z:ℝ)^2):=by
    change ‖((u z:ℝ):ℂ)‖^2=_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [norm] at normalized
  have squared:∑ z:G,u z^2=1:=by exact_mod_cast normalized
  obtain ⟨w,atw⟩:=integral_atom u mass squared
  refine ⟨w,fun z=>?_⟩
  have h:=atw z
  dsimp only [u] at h
  by_cases eq:z=w <;> simp only [eq,if_true,if_false] at h ⊢ <;> omega

#print axioms transform_counts
#print axioms profile_spectrum
#print axioms unit_profile
end Green33ThinFactor
