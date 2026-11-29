import Green33ReflectionTradeoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A power saving for the number of labels outside a reflected core. -/
namespace Green33PolynomialReflection
open Finset Green33ReflectionRigidity Green33TranslateOverlap Green33Multiplicity
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
theorem cap_le (A : Finset G) {u : ℝ} (one : 1≤u) (size : (sumExcess A:ℝ)≤u^6) :
    (intersectionCap A:ℝ)≤3*u^3 := by
  let d := ((4*sumExcess A).sqrt:ℝ)
  have sq : d^2≤4*(sumExcess A:ℝ) := by
    dsimp only [d]
    exact_mod_cast (by simpa only [pow_two] using Nat.sqrt_le (4*sumExcess A) :
      (4*sumExcess A).sqrt^2≤4*sumExcess A)
  have hi : d≤2*u^3 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [sq,size]
  have cu : 1≤u^3 := one_le_pow₀ one
  change ((1+(4*sumExcess A).sqrt:ℕ):ℝ)≤_
  push_cast
  change 1+d≤_
  linarith only [hi,cu]

/-- A scale satisfying u ≥ 1 and E ≤ u⁶ leaves at most 3 + 2h/k + 5u⁵
unpaired labels under some reflection. The finite estimate needs no coverage hypothesis. -/
theorem unpaired_scale (A : Finset G) (ne : A.Nonempty) {u : ℝ} (one : 1≤u)
    (size : (sumExcess A:ℝ)≤u^6) :
    ∃ s : G, ((A\reflectedPart A s).card:ℝ) ≤ 3+2*((univ\(A+A)).card:ℝ)/A.card+5*u^5 := by
  have up : 0<u := by linarith
  let k := (A.card:ℝ)
  let h := ((univ\(A+A)).card:ℝ)
  have kp : 0<k := by dsimp [k];exact_mod_cast card_pos.mpr ne
  have first : k/u*(2*(sumExcess A:ℝ))≤2*k*u^5 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ up]
    nlinarith only [mul_le_mul_of_nonneg_left size kp.le]
  have second : k*(intersectionCap A:ℝ)*u^2≤3*k*u^5 := by
    nlinarith only [mul_le_mul_of_nonneg_left (cap_le A one size) (mul_nonneg kp.le (sq_nonneg u))]
  have b := tradeoff A ne u up
  change k*(k-peak A)≤3*k+2*h+k/u*(2*(sumExcess A:ℝ))+k*intersectionCap A*u^2 at b
  obtain ⟨s,_,hs⟩ := exists_mem_eq_sup _ (univ_nonempty (α:=G)) (reps A)
  refine ⟨s,?_⟩
  have eq : ((A\reflectedPart A s).card:ℝ)=k-peak A := by
    have sub : reflectedPart A s⊆A := filter_subset _ _
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),card_reflectedPart]
    change _=k-((univ.sup (reps A):ℕ):ℝ)
    rw [hs]
  rw [eq]
  change k-peak A≤3+2*h/k+5*u^5
  apply le_of_mul_le_mul_left (a:=k) ?_ kp
  field_simp [kp.ne']
  nlinarith only [b,first,second]

/-- For ordinary unordered-pair excess E and h missing sums, a reflection
misses at most 3 + 2h/k + 5(E+1)^(5/6) of the k labels. -/
theorem polynomial_reflection (A : Finset G) (ne : A.Nonempty) :
    ∃ s : G, ((A\reflectedPart A s).card:ℝ) ≤ 3+2*((univ\(A+A)).card:ℝ)/A.card+
      5*((sumExcess A:ℝ)+1)^((5:ℝ)/6) := by
  let x := (sumExcess A:ℝ)+1
  let u := x^((1:ℝ)/6)
  have xp : 1≤x := by dsimp [x];linarith [Nat.cast_nonneg (α:=ℝ) (sumExcess A)]
  have one : 1≤u := Real.one_le_rpow xp (by norm_num)
  have xn : 0≤x := zero_le_one.trans xp
  have pow6 : u^6=x := by
    rw [show u^6=x^(((1:ℝ)/6)*6) from (Real.rpow_mul_natCast xn _ 6).symm]
    norm_num
  have pow5 : u^5=x^((5:ℝ)/6) := by
    rw [show u^5=x^(((1:ℝ)/6)*5) from (Real.rpow_mul_natCast xn _ 5).symm]
    norm_num
  simpa only [pow5,x] using unpaired_scale A ne one
    (show (sumExcess A:ℝ)≤u^6 by rw [pow6];dsimp [x];linarith)

#print axioms cap_le
#print axioms unpaired_scale
#print axioms polynomial_reflection
end Green33PolynomialReflection
