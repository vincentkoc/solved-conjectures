import HosoyaQuadraticPowerRelations
import HosoyaAbelianOddPowerDescent

/-! Odd power relations survive every finite abelian base change. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses

/-- Odd-power independence of both torus ratios over every finite abelian extension of Q(√5). -/
theorem abelian_relation_iff (E : Type*) [Field E] [Algebra Golden E]
    [FiniteDimensional Golden E] [IsAbelianGalois Golden E] {n : ℕ} (odd : Odd n) (i j : ℕ) :
    (∃ z : E, z^n=algebraMap Golden E (A^i*B^j)) ↔ n∣i ∧ n∣j := by
  constructor
  · intro h
    obtain ⟨dj,di,_⟩ := (power_relation_iff odd.pos i j).mp
      (odd_power_descent_of_real realPlace.toRingHom odd h)
    exact ⟨odd.coprime_two_left.symm.dvd_of_dvd_mul_left di,dj⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    refine ⟨algebraMap Golden E (A^a*B^b),?_⟩
    rw [←map_pow,mul_pow,←pow_mul,←pow_mul,mul_comm a n,mul_comm b n]

/-- At the even exponent four the source square already has a fourth root in the base. -/
theorem fourth_power_exception : ∃ z : Golden, z^4=A^2 := by
  obtain ⟨z,h⟩ := (power_relation_iff (by decide : 0<4) 2 0).mpr
    ⟨dvd_zero _,by decide,fun _ => by decide⟩
  exact ⟨z,by simpa using h⟩

#print axioms abelian_relation_iff
#print axioms fourth_power_exception
end Arxiv.«2211.10788».HosoyaRadicalClasses
