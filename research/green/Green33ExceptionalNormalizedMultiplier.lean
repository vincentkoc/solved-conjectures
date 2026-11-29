import Green33ExceptionalOrbitAlgebra

/-! Adjust the trivial character component without choosing characters. -/
namespace Green33ExceptionalOrder
variable {R:Type} [CommRing R] [Algebra K R] [CharP R 487]

theorem normalized_multiplier (x j:R) (φ:R→+*R)
    (law:x^2+φ x=2*j+20) (mass:x*j=22*j) (vol:j^2=243*j)
    (stable:φ j=j) (orbit:φ^[81] x=x) (fx:x^487=x) (fj:j^487=j) : φ x=x := by
  let y:=x+36*j
  have z : (487:R)=0 := CharP.cast_eq_zero R 487
  have eq : φ y=step y := by
    dsimp only [y,step]
    rw [map_add,map_mul,stable,map_ofNat]
    linear_combination law + 72*mass + 1296*vol + 650*j*z
  have c : (36:R)^487=36 := by
    have e : (36:K)^487=36 := by decide +kernel
    simpa only [map_pow,map_ofNat] using congrArg (algebraMap K R) e
  have split : y^487=y := by dsimp only [y];rw [add_pow_char,mul_pow,fx,fj,c]
  have iter (n:ℕ) : φ^[n] y=step^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,eq]
      change φ^[n] (20-y^2)=_
      have hom : (φ^n) (20-y^2)=(20:R)-((φ^n) y)^2 := by rw [map_sub,map_pow,map_ofNat]
      simpa only [RingHom.coe_pow,ih,Function.iterate_succ_apply',step] using hom
  have ji (n:ℕ) : φ^[n] j=j := Function.iterate_fixed stable n
  have sy : φ^[81] y=y := by
    have e : (φ^81) y=(φ^81) x+36*(φ^81) j := by dsimp only [y];rw [map_add,map_mul,map_ofNat]
    simpa only [RingHom.coe_pow,orbit,ji,y] using e
  have fin := fixed_algebra y split ((iter 81).symm.trans sy)
  have t := eq.trans fin
  dsimp only [y] at t
  rw [map_add,map_mul,map_ofNat,stable] at t
  exact add_right_cancel t

#print axioms normalized_multiplier
end Green33ExceptionalOrder
