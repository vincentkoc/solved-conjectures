import ThetaUnitJacobiKernels
import ThetaTernaryPeriodicBias

/-! The finite unit-target transform is convolution by the marginal of the
first coordinate of the row with target one. -/
namespace Arxiv.«2501.03234».ThetaTernaryCharacterTransform
open Finset ThetaTernaryResidueKernel ThetaTernaryPeriodicBias ThetaConditionalRows
open ThetaUnitJacobiKernels
noncomputable section
variable {M : ℕ} [NeZero M]
abbrev R (M : ℕ) := ZMod M

private def pairs (M : ℕ) [NeZero M] : Finset (R M × R M) := by
  classical exact univ.filter (fun z => IsUnit z.1 ∧ IsUnit z.2 ∧ IsUnit (1-z.1-z.2))

theorem jacobi_sum (f : R M → ℂ) :
    ∑ t∈rows (1:R M),f (t.1:R M)=ThetaUnitJacobiKernels.sum (R M) f := by
  classical
  have h := sum_bij (s:=rows (1:R M)) (t:=pairs M) (f:=fun t : T M => f (t.1:R M))
    (g:=fun z : R M × R M => f z.1)
    (fun t _ => ((t.1:R M),(t.2.1:R M))) (by
      intro t ht
      have hh := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,t.1.isUnit,t.2.1.isUnit,
        by rw [show 1-(t.1:R M)-(t.2.1:R M)=(t.2.2:R M) by linear_combination -hh];exact t.2.2.isUnit⟩)
    (by
      rintro ⟨a,b,c⟩ hx ⟨d,e,g⟩ hy he
      have ha : a=d := Units.ext (congrArg Prod.fst he)
      have hb : b=e := Units.ext (congrArg Prod.snd he)
      subst d
      subst e
      have hx := (mem_filter.mp hx).2
      have hy := (mem_filter.mp hy).2
      have hc : c=g := Units.ext (by
        change (a:R M)+b+c=1 at hx
        change (a:R M)+b+g=1 at hy
        linear_combination hx-hy)
      rw [hc])
    (by
      rintro ⟨a,b⟩ hz
      obtain ⟨ha,hb,hc⟩ := (mem_filter.mp hz).2
      refine ⟨(ha.unit,hb.unit,hc.unit),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simp only [IsUnit.unit_spec]
        ring
      · simp only [IsUnit.unit_spec])
    (fun _ _ => rfl)
  rw [h]
  simp only [pairs,sum_filter,ThetaUnitJacobiKernels.sum,Fintype.sum_prod_type,term]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp_all

theorem row_mean (f : R M → ℂ) :
    (∑ t∈rows (1:R M),f (t.1:R M))/(rows (1:R M)).card=mean (R M) f := by
  have ht := jacobi_sum (M:=M) (fun _ => (1:ℂ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  rw [mean,jacobi_sum,ht]

/-- The multiplier is the normalized Jacobi sum of the conjugate character. -/
theorem fourier {q : ℕ} [NeZero q] (hd : q∣M) (χ : DirichletCharacter ℂ q) (g : U M → ℝ) :
    (∑ x : U M,χ (ZMod.castHom hd (ZMod q) (x:R M))*(rowMean (x:R M) g:ℂ))=
      mean (R M) ((χ⁻¹ : DirichletCharacter ℂ q) ∘ ZMod.castHom hd (ZMod q))*
        (∑ x : U M,χ (ZMod.castHom hd (ZMod q) (x:R M))*(g x:ℂ)) := by
  let w (x : U M) := χ (ZMod.castHom hd (ZMod q) (x:R M))
  let s (x : U M) := (χ⁻¹ : DirichletCharacter ℂ q) (ZMod.castHom hd (ZMod q) (x:R M))
  have ha (a : U M) : s a*w a=1 := by
    change (χ⁻¹*χ) _=_
    rw [inv_mul_cancel]
    exact MulChar.one_apply <| a.isUnit.map (ZMod.castHom hd (ZMod q))
  have hmul (x a : U M) : w (x*a)=w x*w a := by simp only [w,Units.val_mul,map_mul]
  have htw (a : U M) : ∑ x : U M,w x*(g (x*a):ℂ)=s a*(∑ x : U M,w x*(g x:ℂ)) := by
    rw [mul_sum]
    apply sum_bij' (fun x _ => x*a) (fun y _ => y*a⁻¹)
    · intros;exact mem_univ _
    · intros;exact mem_univ _
    · intros;simp
    · intros;simp
    · intro x _
      rw [hmul]
      linear_combination -w x*(g (x*a):ℂ)*ha a
  let T := rows (1:R M)
  let B := ∑ x : U M,w x*(g x:ℂ)
  have hj := row_mean (M:=M) ((χ⁻¹ : DirichletCharacter ℂ q) ∘ ZMod.castHom hd (ZMod q))
  change (∑ t∈T,s t.1)/(T.card:ℂ)=_ at hj
  change (∑ x : U M,w x*(rowMean (x:R M) g:ℂ))=_*B
  rw [←hj]
  simp only [row_scale,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,←mul_div_assoc,←sum_div,mul_sum]
  change (∑ x : U M,∑ t∈T,w x*(g (x*t.1):ℂ))/(T.card:ℂ)=_
  rw [sum_comm]
  simp_rw [htw]
  change (∑ t∈T,s t.1*B)/(T.card:ℂ)=_
  rw [←sum_mul]
  ring

#print axioms jacobi_sum
#print axioms row_mean
#print axioms fourier
end
end Arxiv.«2501.03234».ThetaTernaryCharacterTransform
