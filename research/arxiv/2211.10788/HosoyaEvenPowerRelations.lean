import HosoyaAbelianPositiveDescent
import HosoyaAbelianRadicalClasses
import Mathlib.Algebra.Algebra.Hom.Rat

/-! At every even exponent the two real embeddings force an extra
factor of two in the source-exponent relation over rational abelian fields. -/
namespace Arxiv.«2211.10788».HosoyaEvenRadicals
open HosoyaRadicalClasses
noncomputable section

theorem source_formula : A = -(phi^2)⁻¹ := by
  have hp : phi≠0 := fun h => Real.goldenRatio_ne_zero (by rw [←real_phi,h,map_zero])
  rw [neg_eq_neg_one_mul ((phi^2)⁻¹)]
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 2 hp)).mpr
  have sq : phi^2=phi+1 := by simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  unfold A
  linear_combination (phi-1)*sq

private theorem other_negative : realPlace ((starRingAut : RingAut Golden).toRatAlgEquiv phi)<0 := by
  have eq : star phi=1-phi := by
    ext <;> simp [phi,QuadraticAlgebra.im_one]
    rfl
  change realPlace (star phi)<0
  rw [eq,map_sub,map_one,real_phi]
  linarith [Real.one_lt_goldenRatio]

private theorem source_exponent {m i : ℕ} (hm : 0<m) {b : Golden}
    (bp : b^(2*m)=(A^i)^2) (pos : ∀ τ : Gal(Golden/ℚ),0≤realPlace (τ b)) : m∣i := by
  have bpos : 0≤realPlace b := by simpa using pos 1
  have pp : 0≤realPlace phi := by rw [real_phi]; exact Real.goldenRatio_pos.le
  have mag : (b⁻¹)^(2*m)=phi^(4*i) := by
    rw [inv_pow,bp,source_formula,←pow_mul,mul_comm i 2,pow_mul]
    simp [inv_pow,←pow_mul]
  have posb : 0≤realPlace (b⁻¹) := by rw [map_inv₀];exact inv_nonneg.mpr bpos
  have e : (b⁻¹)^m=phi^(2*i) := by
    apply realPlace.injective
    rw [map_pow,map_pow]
    apply (pow_left_inj₀ (pow_nonneg posb _) (pow_nonneg pp _) (by decide : 2≠0)).mp
    rw [←pow_mul,←pow_mul]
    have eq := congrArg realPlace mag
    simpa only [map_pow,show m*2=2*m by omega,show (2*i)*2=4*i by omega] using eq
  obtain ⟨k,hk⟩ := phi_exponent_dvd hm posb e
  have ek : b⁻¹=phi^k := by
    apply realPlace.injective
    apply (pow_left_inj₀ posb (by rw [map_pow];exact pow_nonneg pp _) hm.ne').mp
    rw [←map_pow,←map_pow,e,hk,←pow_mul,mul_comm k m]
    rfl
  have sp := pos (starRingAut : RingAut Golden).toRatAlgEquiv
  have alt : 0≤realPlace ((starRingAut : RingAut Golden).toRatAlgEquiv (phi^k)) := by
    rw [←ek,map_inv₀,map_inv₀]
    exact inv_nonneg.mpr sp
  rw [map_pow,map_pow] at alt
  rcases Nat.even_or_odd k with ⟨r,hr⟩ | odd
  · exact ⟨r,by rw [hr,mul_add] at hk;omega⟩
  · exact (odd.pow_neg other_negative).not_ge alt |>.elim

theorem target_formula : B=(3+phi)^2/11 := by
  have ph : phi^2=phi+1 := by simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  unfold B
  congr 1
  linear_combination -ph

theorem half_exponents {E : Type*} [Field E] [Algebra ℚ E] [Algebra Golden E]
    [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) (i j : ℕ)
    (h : ∃ z : E,z^(2*m)=algebraMap Golden E (A^i*B^j)) : m∣i ∧ m∣j := by
  obtain ⟨b,hb,pos⟩ := positive_descent realPlace (by omega : 0<2*m) h
  have eq : b^(2*m)=A^(2*i)*B^(2*j) := by
    rw [hb,mul_pow,←pow_mul,←pow_mul,mul_comm i 2,mul_comm j 2]
  have dj : m∣j := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp (target_exponent_dvd eq)
  refine ⟨?_,dj⟩
  obtain ⟨k,rfl⟩ := dj
  obtain ⟨v,_,nz,_,_⟩ := place_eleven
  have nb : B≠0 := fun h => nz (by rw [h,map_zero])
  apply source_exponent hm (b:=b/B^k)
  · rw [div_pow,hb,mul_pow,←pow_mul B,←pow_mul B,show k*(2*m)=(m*k)*2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero _ nb)]
  · intro τ
    rw [map_div₀,map_div₀,map_pow,map_pow]
    have nn : 0≤realPlace (τ B) := by
      rw [target_formula,map_div₀,map_pow,map_ofNat,map_div₀,map_pow,map_ofNat]
      positivity
    exact div_nonneg (pos τ) (pow_nonneg nn _)

theorem even_power_relation {E : Type*} [Field E] [Algebra ℚ E] [Algebra Golden E]
    [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) {r s : E} (hr : r^2=algebraMap Golden E A)
    (hs : s^2=algebraMap Golden E B) (i j : ℕ) :
    (∃ z : E,z^(2*m)=algebraMap Golden E (A^i*B^j)) ↔ m∣i ∧ m∣j := by
  refine ⟨half_exponents hm i j,?_⟩
  rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  refine ⟨r^u*s^v,?_⟩
  rw [mul_pow,←pow_mul,←pow_mul,show u*(2*m)=2*(m*u) by ring,
    show v*(2*m)=2*(m*v) by ring,pow_mul r 2,pow_mul s 2,hr,hs,map_mul,map_pow,map_pow]

#print axioms half_exponents
#print axioms even_power_relation
end
end Arxiv.«2211.10788».HosoyaEvenRadicals
