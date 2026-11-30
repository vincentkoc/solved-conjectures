import Green33RuzsaQuadraticSum

/-! Complete character sums for the two Pell tests at primes congruent to three modulo four. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem sum_square_fibres (odd : ringChar F ≠ 2) (f : F → ℤ) :
    ∑ x : F, f (x^2) = ∑ z : F, (quadraticChar F z+1)*f z := by
  classical
  calc
    _ = ∑ x : F, ∑ z : F, if x^2=z then f z else 0 := by simp
    _ = ∑ z : F, ∑ x : F, if x^2=z then f z else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      rw [←sum_filter]
      have set_eq : univ.filter (fun x : F => x^2=z) = {x : F | x^2=z}.toFinset := by ext; simp
      rw [set_eq,sum_const,nsmul_eq_mul,quadraticChar_card_sqrts odd]

/-- Squaring preserves the sum of an even function when minus one is a nonsquare. -/
theorem even_square_sum (odd : ringChar F ≠ 2) (minus : quadraticChar F (-1) = -1)
    (f : F → ℤ) (even : ∀ z, f (-z)=f z) :
    ∑ x : F, f (x^2) = ∑ z : F, f z := by
  have flip := Equiv.sum_comp (Equiv.neg F) (fun z => quadraticChar F z * f z)
  change (∑ z : F, quadraticChar F (-z)*f (-z)) = _ at flip
  have neg (z : F) : quadraticChar F (-z)*f (-z) = -(quadraticChar F z*f z) := by
    rw [even z,←neg_one_mul z,map_mul,minus]; ring
  simp only [neg,sum_neg_distrib] at flip
  rw [sum_square_fibres odd]
  simp_rw [add_mul,one_mul]
  rw [sum_add_distrib]
  omega

theorem scaled_quadratic (odd : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ x : F, quadraticChar F (a*x^2+b) = -quadraticChar F a := by
  have factored (x : F) : a*x^2+b = a*(x^2-(-b/a)) := by field_simp; ring
  simp_rw [factored,map_mul]
  rw [←mul_sum,Green33RuzsaRows.quadratic_sum odd (div_ne_zero (neg_ne_zero.mpr hb) ha)]
  ring

theorem signed_pair_sum (odd : ringChar F ≠ 2) (minus : quadraticChar F (-1) = -1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ x : F, quadraticChar F (a*x^2+b)*quadraticChar F (a*x^2-b) = -1 := by
  let f (x : F) := quadraticChar F (a^2*x^2+(-(b^2)))
  have value (x : F) : quadraticChar F (a*x^2+b)*quadraticChar F (a*x^2-b)=f (x^2) := by
    change _ = quadraticChar F _
    rw [←map_mul]; congr 1; ring
  simp_rw [value]
  rw [even_square_sum odd minus f (fun z => by simp [f])]
  exact (scaled_quadratic odd (pow_ne_zero 2 ha) (neg_ne_zero.mpr (pow_ne_zero 2 hb))).trans
    (by rw [quadraticChar_sq_one' ha])

#print axioms signed_pair_sum
end Arxiv.«2211.10788».HosoyaDetectorSieve
