import CunninghamJonesReflectedFactors

/-! A checked reflected-coefficient tree excludes every constant-two
factor outside the predicted exceptional degree. -/
namespace CunninghamChain
open Polynomial JonesEndpointSearch JonesReflection
open scoped Polynomial

def reflectionParameters (t : ℕ) : Parameters :=
  ⟨2,(2^t+1)/3,t,t*(t+1),t+1⟩

theorem reflected_two_factor_degree {t j : ℕ} (ht : 5≤t) (ho : Odd t) (hj : 0<j)
    (cert : Excluded (reflectionParameters t)
      ([2], [((2^t+1)/3 : ℕ)], initialBudget (reflectionParameters t)))
    {a b : ℤ[X]} (ha : a.Monic) (hb : b.Monic)
    (hab : a*b=jonesSumPolynomial (jonesConstant t) j) (ca : a.coeff 0=2) :
    j=t := by
  by_contra ne
  let q := (2^t+1)/3
  have cp := congrArg (fun f : ℤ[X] => f.coeff 0) hab
  simp [jonesSumPolynomial,mul_coeff_zero,finsetSum_coeff,coeff_X_pow,jonesConstant,ca] at cp
  have cb : b.coeff 0=(q:ℤ) := by dsimp [q];omega
  obtain ⟨g,hd,hl,hr,he,hc⟩ := reflected_witness ha hb hab
  rw [ca] at hl
  rw [cb] at hr
  have cls := jones_constant_two_degree_class ht ho hj ha ⟨b,hab.symm⟩ ca
  have even : 2∣t*(t+1) := dvd_mul_of_dvd_right (by obtain ⟨k,eq⟩ := ho;exact ⟨k+1,by omega⟩) _
  have eqpar : j%2=t%2 := cls.of_dvd even
  have oj : Odd j := Nat.odd_iff.mpr (eqpar.trans (Nat.odd_iff.mp ho))
  have lt : t+1<t*(t+1) := by nlinarith
  have clas : (j+1)%(t*(t+1))=t+1 := by
    have h := cls.add_right 1
    exact Eq.trans (show (j+1)%(t*(t+1))=(t+1)%(t*(t+1)) from h) (Nat.mod_eq_of_lt lt)
  exact no_reflected_witness (reflectionParameters t) (by exact Nat.zero_lt_succ 1)
    (by change 0<(2^t+1)/3;have pw:=Nat.pow_le_pow_right (by decide : 0<2) ht;omega)
    cert oj clas ne g hd hl hr he hc

theorem prime_power_classification_of_reflection {t : ℕ} (ht : 5≤t) (ho : Odd t)
    (hp : IsPrimePow ((2^t+1)/3)) (cert : Excluded (reflectionParameters t)
      ([2], [((2^t+1)/3 : ℕ)], initialBudget (reflectionParameters t))) (j : ℕ) (hj : 0<j) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) ↔ j≠t := by
  constructor
  · rintro h rfl
    exact ((jones_prime_power_part_range j j ht ho hp hj (Or.inl (by nlinarith))).mp h) rfl
  · intro ne
    by_contra red
    obtain ⟨a,b,ha,hb,hab,_,ca,_⟩ := jones_factor_two_of_prime_power hp hj red
    exact ne (reflected_two_factor_degree ht ho hj cert ha hb hab ca)

#print axioms reflected_two_factor_degree
#print axioms prime_power_classification_of_reflection
end CunninghamChain
