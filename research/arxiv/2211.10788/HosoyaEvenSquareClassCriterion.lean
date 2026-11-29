import HosoyaEvenPowerRelations
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! At an arbitrary even cyclotomic level, only the square classes of
minus one and eleven survive the exponent test. -/
namespace Arxiv.«2211.10788».HosoyaEvenRadicals
open HosoyaRadicalClasses
noncomputable section

private theorem square_after_cancel {E : Type*} [Field E] {m : ℕ} (hm : 0<m)
    {ζ q : E} (prim : IsPrimitiveRoot ζ (2*m)) (nq : q≠0) :
    (∃ z : E,z^(2*m)=q^m) ↔ ∃ v : E,v^2=q := by
  let : NeZero m := ⟨hm.ne'⟩
  constructor
  · rintro ⟨z,hz⟩
    have one : (z^2/q)^m=1 := by rw [div_pow,←pow_mul,hz,div_self (pow_ne_zero _ nq)]
    have pm : IsPrimitiveRoot (ζ^2) m := by
      simpa using prim.pow_of_dvd (by decide : 2≠0) (dvd_mul_right 2 m)
    obtain ⟨i,_,eq⟩ := pm.eq_pow_of_pow_eq_one one
    have pz := prim.ne_zero (by omega : 0<2*m).ne'
    refine ⟨z/ζ^i,?_⟩
    have val : (ζ^i)^2=z^2/q := by rw [←pow_mul,mul_comm i 2,pow_mul];exact eq
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ pz))).mpr
    rw [val]
    field_simp
  · rintro ⟨v,rfl⟩
    exact ⟨v,pow_mul ..⟩

private theorem square_coefficient (u v : ℕ) {E : Type*} [Field E] [CharZero E] [Algebra Golden E] :
    (∃ y : E,y^2=algebraMap Golden E (A^u*B^v)) ↔
      ∃ y : E,y^2=(-1)^u*(11:E)^v := by
  let f := algebraMap Golden E
  let w := ((f phi)⁻¹)^u*((3+f phi)/11)^v
  have pn : f phi≠0 := (map_ne_zero _).mpr fun e => Real.goldenRatio_ne_zero (by rw [←real_phi,e,map_zero])
  have gn : 3+phi≠0 := by
    intro h
    have q := congrArg realPlace h
    simp only [map_add,map_ofNat,map_zero,real_phi] at q
    linarith [Real.goldenRatio_pos]
  have ng : 3+f phi≠0 := by simpa only [map_add,map_ofNat,f] using (map_ne_zero (algebraMap Golden E)).mpr gn
  have wn : w≠0 := by dsimp [w]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero pn)) (pow_ne_zero _ (div_ne_zero ng (by norm_num)))
  have ar : f A=(-1:E)*((f phi)⁻¹)^2 := by rw [source_formula,map_neg,map_inv₀,map_pow,inv_pow,neg_one_mul]
  have br : f B=(11:E)*((3+f phi)/11)^2 := by
    rw [target_formula,map_div₀,map_pow,map_add,map_ofNat,map_ofNat]
    ring
  have rat : f (A^u*B^v)=((-1)^u*(11:E)^v)*w^2 := by
    rw [map_mul,map_pow,map_pow,ar,br,mul_pow,mul_pow]
    dsimp only [w]
    simp only [mul_pow,←pow_mul,mul_comm 2 u,mul_comm 2 v]
    ring
  change (∃ y : E,y^2=f (A^u*B^v)) ↔ _
  rw [rat]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y/w,by rw [div_pow,hy,mul_div_cancel_right₀ _ (pow_ne_zero _ wn)]⟩
  · rintro ⟨y,hy⟩
    exact ⟨y*w,by rw [mul_pow,hy]⟩

theorem square_class_criterion {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [Algebra Golden E] [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) (i j : ℕ) :
    (∃ z : E,z^(2*m)=algebraMap Golden E (A^i*B^j)) ↔
    ∃ u v : ℕ,i=m*u ∧ j=m*v ∧ ∃ y : E,y^2=(-1)^u*(11:E)^v := by
  let f := algebraMap Golden E
  have test (u v : ℕ) :
      (∃ z : E,z^(2*m)=f (A^(m*u)*B^(m*v))) ↔ ∃ y : E,y^2=(-1)^u*(11:E)^v := by
    have eq : f (A^(m*u)*B^(m*v))=(f (A^u*B^v))^m := by
      rw [←map_pow,mul_pow,←pow_mul,←pow_mul,mul_comm u m,mul_comm v m]
    obtain ⟨g,ha,hb,_,_⟩ := place_eleven
    have na : A≠0 := fun h => ha (by rw [h,map_zero])
    have nb : B≠0 := fun h => hb (by rw [h,map_zero])
    rw [eq,square_after_cancel hm prim ((map_ne_zero _).mpr (mul_ne_zero (pow_ne_zero _ na) (pow_ne_zero _ nb)))]
    exact square_coefficient u v
  constructor
  · intro h
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := half_exponents hm i j h
    exact ⟨u,v,rfl,rfl,(test u v).mp h⟩
  · rintro ⟨u,v,rfl,rfl,hh⟩
    exact (test u v).mpr hh

#print axioms square_class_criterion
end
end Arxiv.«2211.10788».HosoyaEvenRadicals
