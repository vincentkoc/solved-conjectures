import CunninghamJonesDyadicSecondOrder

/-! Distinct dyadic factors of the limiting polynomial can meet only at the binary root one. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem even_model_expansion (n : ℕ) :
    integralModel (2*n) =
      3*X*((X^n-1)*(X^n-1)+2*(X^n-1))+2*(X-1) := by
  simp [integralModel,limitForm,pow_succ,show 2*n=n+n by omega,pow_add]
  ring

theorem shared_wild_residue {n : ℕ} {g : Binary} {A B : DyadicPolynomial}
    (nz : g≠0) (left : g∣A.map PadicInt.toZMod) (right : g∣B.map PadicInt.toZMod)
    (sub : A*B∣integralModel (2*n)) (root : g∣X^n-1) : g∣X-1 := by
  obtain ⟨G,red⟩ := Polynomial.map_surjective (f:=PadicInt.toZMod) (ZMod.ringHom_surjective _) g
  subst g
  let z : DyadicPolynomial := X^n-1
  have dz : G.map PadicInt.toZMod∣z.map PadicInt.toZMod := by simpa [z] using root
  obtain ⟨u,v,hz⟩ := lift_shared_binary dz
  have linear : SecondOrderAt G (2*z) := ⟨0,u,v,by rw [hz];ring⟩
  have quad := second_order_add (second_order_product dz dz (dvd_refl (z*z))) linear
  have total := second_order_add (second_order_product left right sub) (second_order_mul quad (-(3*X)))
  have residual : SecondOrderAt G (2*(X-1)) := by
    convert total using 1
    rw [even_model_expansion]
    dsimp [z]
    ring
  simpa using second_order_double nz residual

theorem eval_one_even {F : DyadicPolynomial} (root : X-1∣F.map PadicInt.toZMod) :
    (2:ℤ_[2])∣F.eval 1 := by
  obtain ⟨k,hk⟩ := root
  have zero : PadicInt.toZMod (F.eval 1)=0 := by
    rw [←Polynomial.eval_map_apply, map_one, hk]
    simp
  have mem := (RingHom.mem_ker (f:=PadicInt.toZMod)).mpr zero
  rwa [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at mem

theorem triple_root_derivative {A B C F : DyadicPolynomial}
    (left : X-1∣A.map PadicInt.toZMod) (middle : X-1∣B.map PadicInt.toZMod)
    (right : X-1∣C.map PadicInt.toZMod) (sub : A*B*C∣F) :
    (4:ℤ_[2])∣F.derivative.eval 1 := by
  obtain ⟨u,hu⟩ := eval_one_even left
  obtain ⟨v,hv⟩ := eval_one_even middle
  obtain ⟨w,hw⟩ := eval_one_even right
  obtain ⟨D,rfl⟩ := sub
  refine ⟨A.derivative.eval 1*v*w*D.eval 1+u*B.derivative.eval 1*w*D.eval 1+
    u*v*C.derivative.eval 1*D.eval 1+2*u*v*w*D.derivative.eval 1,?_⟩
  simp only [derivative_mul,eval_add,eval_mul,hu,hv,hw]
  ring

theorem no_three_at_one {j : ℕ} (four : 4∣j) {A B C : DyadicPolynomial}
    (left : X-1∣A.map PadicInt.toZMod) (middle : X-1∣B.map PadicInt.toZMod)
    (right : X-1∣C.map PadicInt.toZMod) : ¬ A*B*C∣integralModel j := by
  intro sub
  have obstruction := triple_root_derivative left middle right sub
  have slope : (integralModel j).derivative.eval 1=((3*(j:ℤ)+2:ℤ):ℤ_[2]) := by
    rw [derivative_cast]
    simp [limitSlope]
    ring
  rw [slope] at obstruction
  have bad := int_dvd_of_dyadic (e:=2) (N:=3*(j:ℤ)+2) (by norm_num at obstruction ⊢; exact obstruction)
  obtain ⟨k,rfl⟩ := four
  norm_num at bad
  omega

#print axioms shared_wild_residue
#print axioms no_three_at_one
end
end CunninghamChain.JonesFactorCounting
