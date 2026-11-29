import HosoyaQuinticJointCyclotomy

/-! Compare the quintic cyclotomic stabilizer with its quadratic subfield
while retaining a weight on the earlier polynomial tests. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Finset Polynomial Erdos478 Erdos478.FrobeniusCounts QuinticTests PrimaryObstructions
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (r : Data K)

/-- Inverting the fifth root interchanges the two lifts of a fixed real action. -/
theorem cyclotomic_half (W : Aut K → ℝ) (h : Aut K) (inv : h r.z=r.z⁻¹)
    (stable : ∀ g, W (h*g)=W g) :
    2*(∑ g, if g r.z=r.z then W g else 0)=
      ∑ g, if g (radicalFive r.z)=radicalFive r.z then W g else 0 := by
  classical
  have distinct : r.z ≠ r.z⁻¹ := by
    intro e
    have sq : r.z^2=1 := by calc
      r.z^2 = r.z*r.z⁻¹ := (pow_two _).trans (congrArg (r.z*·) e)
      _ = 1 := mul_inv_cancel₀ (r.primitive.ne_zero (by decide))
    exact (by decide : ¬5 ∣ 2) (r.primitive.dvd_of_pow_eq_one _ sq)
  have inside (g : Aut K) : g (radicalFive r.z)=radicalFive r.z ↔ g r.z=r.z ∨ g r.z=r.z⁻¹ := by
    refine ⟨orientation r g,?_⟩
    rintro (e|e) <;> simp [radicalFive,traceValue,e,add_comm,_root_.map_ofNat]
  have swap (g : Aut K) : (h*g) r.z=r.z⁻¹ ↔ g r.z=r.z := by
    change h (g r.z)=r.z⁻¹ ↔ _
    rw [←inv,h.injective.eq_iff]
  have equal : (∑ g : Aut K, if g r.z=r.z⁻¹ then W g else 0) =
      ∑ g : Aut K, if g r.z=r.z then W g else 0 := by
    rw [←Equiv.sum_comp (Equiv.mulLeft h) (fun g : Aut K => if g r.z=r.z⁻¹ then W g else 0)]
    apply sum_congr rfl
    intro g _
    change (if (h*g) r.z=r.z⁻¹ then W (h*g) else 0)=_
    rw [swap,stable]
  rw [two_mul]
  nth_rw 2 [←equal]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro g _
  rw [inside]
  by_cases a : g r.z=r.z
  · simp [a,distinct]
  · simp [a]

#print axioms cyclotomic_half
end
end Arxiv.«2211.10788».QuinticJointLaw
