import CunninghamJonesBinaryReductionCount

/-! Products of dyadic polynomial lifts that share a factor in the binary reduction. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

abbrev DyadicPolynomial := ℤ_[2][X]

def SecondOrderAt (G F : DyadicPolynomial) : Prop :=
  ∃ a b c : DyadicPolynomial, F = G^2*a+2*G*b+4*c

theorem even_of_reduction_zero {F : DyadicPolynomial} (zero : F.map PadicInt.toZMod = 0) :
    (2 : DyadicPolynomial) ∣ F := by
  change C (2:ℤ_[2]) ∣ F
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  have h := congrArg (fun f : Binary => f.coeff i) zero
  have mem := (RingHom.mem_ker (f:=PadicInt.toZMod)).mpr (show PadicInt.toZMod (F.coeff i)=0 by simpa using h)
  rwa [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at mem

theorem lift_shared_binary {G F : DyadicPolynomial}
    (div : G.map PadicInt.toZMod ∣ F.map PadicInt.toZMod) :
    ∃ u v : DyadicPolynomial, F = G*u+2*v := by
  obtain ⟨w,hw⟩ := div
  obtain ⟨u,hu⟩ := Polynomial.map_surjective (f:=PadicInt.toZMod) (ZMod.ringHom_surjective _) w
  have zero : (F-G*u).map PadicInt.toZMod = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul,hu,hw,sub_self]
  obtain ⟨v,hv⟩ := even_of_reduction_zero zero
  exact ⟨u,v,by linear_combination hv⟩

theorem second_order_product {G A B F : DyadicPolynomial}
    (left : G.map PadicInt.toZMod ∣ A.map PadicInt.toZMod)
    (right : G.map PadicInt.toZMod ∣ B.map PadicInt.toZMod)
    (prod : A*B ∣ F) : SecondOrderAt G F := by
  obtain ⟨u,v,ha⟩ := lift_shared_binary left
  obtain ⟨w,z,hb⟩ := lift_shared_binary right
  obtain ⟨k,rfl⟩ := prod
  exact ⟨u*w*k,(u*z+v*w)*k,v*z*k,by rw [ha,hb];ring⟩

theorem second_order_add {G A B : DyadicPolynomial} (ha : SecondOrderAt G A)
    (hb : SecondOrderAt G B) : SecondOrderAt G (A+B) := by
  obtain ⟨a,b,c,rfl⟩ := ha
  obtain ⟨u,v,w,rfl⟩ := hb
  exact ⟨a+u,b+v,c+w,by ring⟩

theorem second_order_mul {G A : DyadicPolynomial} (ha : SecondOrderAt G A)
    (B : DyadicPolynomial) : SecondOrderAt G (B*A) := by
  obtain ⟨a,b,c,rfl⟩ := ha
  exact ⟨B*a,B*b,B*c,by ring⟩

theorem second_order_double {G W : DyadicPolynomial} (nz : G.map PadicInt.toZMod ≠ 0)
    (h : SecondOrderAt G (2*W)) : G.map PadicInt.toZMod ∣ W.map PadicInt.toZMod := by
  obtain ⟨a,b,c,rep⟩ := h
  have mod2 : (2:Binary)=0 := CharP.cast_eq_zero Binary 2
  have mod4 : (4:Binary)=0 := by linear_combination 2*mod2
  have eq := congrArg (Polynomial.map PadicInt.toZMod) rep
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_ofNat,
    mod2,mod4,zero_mul,add_zero] at eq
  have az : a.map PadicInt.toZMod=0 := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ nz)
  obtain ⟨t,ht⟩ := even_of_reduction_zero az
  have id : W=G*(G*t+b)+2*c := by
    apply mul_left_cancel₀ (show (2:DyadicPolynomial)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0))
    rw [ht] at rep
    linear_combination rep
  exact ⟨(G*t+b).map PadicInt.toZMod,by rw [id,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_ofNat,mod2,zero_mul,add_zero]⟩

#print axioms second_order_product
#print axioms second_order_double
end
end CunninghamChain.JonesFactorCounting
