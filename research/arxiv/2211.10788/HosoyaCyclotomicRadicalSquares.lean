import HosoyaEvenPowerRelations
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The needed square roots in fields containing the 44th roots of unity. -/
namespace Arxiv.«2211.10788».HosoyaEvenRadicals
open HosoyaRadicalClasses
noncomputable section

theorem primitive_at_divisor {E : Type*} [Field E] {n d : ℕ} {ζ : E}
    (hn : 0<n) (dv : d∣n) (prim : IsPrimitiveRoot ζ n) :
    ∃ u : E, IsPrimitiveRoot u d := by
  obtain ⟨k,hk⟩ := dv
  have kn : k≠0 := by rintro rfl;simp [hk] at hn
  have kd : k∣n := ⟨d,by rw [hk,mul_comm]⟩
  have eq : n/k=d := by rw [hk,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero kn)]
  exact ⟨_,eq ▸ prim.pow_of_dvd kn kd⟩

theorem radical_squares {E : Type*} [Field E] [CharZero E] [Algebra Golden E]
    {n : ℕ} {ζ : E} (hn : 0<n) (dv : 44∣n) (prim : IsPrimitiveRoot ζ n) :
    (∃ r : E,r^2=algebraMap Golden E A) ∧ (∃ s : E,s^2=algebraMap Golden E B) := by
  obtain ⟨u,hu⟩ := primitive_at_divisor hn (dvd_trans (by decide : 4∣44) dv) prim
  obtain ⟨v,hv⟩ := primitive_at_divisor hn (dvd_trans (by decide : 11∣44) dv) prim
  have i2 : u^2=-1 := by
    have h4 := hu.pow_eq_one
    have hn2 : u^2≠1 := fun eq => (by decide : ¬4∣2) (hu.dvd_of_pow_eq_one 2 eq)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show (u^2)^2=(1:E)^2 by simpa [←pow_mul] using h4)).resolve_left hn2
  let h := v+v^3+v^4+v^5+v^9
  have geom := hv.geom_sum_eq_zero (by decide : 1<11)
  norm_num [Finset.sum_range_succ] at geom
  have quad : h^2+h+3=0 := by
    dsimp [h]
    linear_combination (v^8-v^7+2*v^4-2*v+3)*geom
  let z := u*(2*h+1)
  have zp : z^2=11 := by dsimp [z];rw [mul_pow,i2];linear_combination -4*quad
  let f := algebraMap Golden E
  have ph : (f phi)^2=f phi+1 := by
    rw [←map_pow,←map_one f,←map_add]
    apply congrArg f
    simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  refine ⟨⟨u/(f phi),?_⟩,⟨(3+f phi)/z,?_⟩⟩
  · rw [source_formula,map_neg,map_inv₀,map_pow,div_pow,i2,div_eq_mul_inv,neg_one_mul]
  · change ((3+f phi)/z)^2=f B
    rw [div_pow,zp,B,map_div₀,map_add,map_mul,map_ofNat,map_ofNat,map_ofNat]
    congr 1
    linear_combination ph

#print axioms radical_squares
end
end Arxiv.«2211.10788».HosoyaEvenRadicals
