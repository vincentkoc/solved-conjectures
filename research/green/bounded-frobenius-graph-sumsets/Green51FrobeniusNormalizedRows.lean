import Green51FrobeniusSeriesObservations
import Green51OcticTraceReduction
import Green51OcticObservationMaps

/-! # Normalized rows for cubic maps with additive Frobenius terms -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def part (r : ℕ) (a b : K) (c : ℕ → K) : K →+ K where
  toFun x := octicPart a b 0 0 x + ∑ j∈range r,c j * powerMap K (j+2) x
  map_zero' := by simp
  map_add' x y := by simp only [map_add,mul_add,sum_add_distrib]; abel

theorem power_div_cube (j : ℕ) {h : K} (nh : h ≠ 0) :
    (powerMap K (j+2) h)/h^3 = h^(4*2^j-3) := by
  have pos : 0 < (2:ℕ)^j := by positivity
  have eq : 2^(j+2) = 4*2^j-3+3 := by rw [pow_add]; omega
  rw [div_eq_iff (pow_ne_zero 3 nh),←pow_add,←eq]
  rfl

theorem normalized_row (r : ℕ) (a b u : K) (c : ℕ → K) {h : K} (t : K) (nu : u≠0) (nh : h≠0) :
    (t*h^3+part r a b c h)/(u*h^3) =
      t/u+((a/u)*(h⁻¹)^2+(b/u)*h⁻¹)+tower r (fun j => c j/u) h := by
  change (t*h^3+(octicPart a b 0 0 h+∑ j∈range r,c j*powerMap K (j+2) h))/(u*h^3)=_
  rw [←add_assoc,add_div,normalized_octic _ _ _ _ _ _ _ nu nh,mul_div_cancel_right₀ _ (pow_ne_zero 3 nh)]
  simp only [zero_div,zero_mul,add_zero,tower,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  calc (c j*powerMap K (j+2) h)/(u*h^3) = (c j/u)*((powerMap K (j+2) h)/h^3) := by field_simp [nu,nh] <;> ring
       _ = _ := by rw [power_div_cube _ nh]

theorem series_coordinate (r : ℕ) (u : I → K) (c : ℕ → I → K) (h : K) (i : I) :
    series r (fun j => reciprocalMap u (c j)) h i =
      Algebra.trace F K (tower r (fun j => c j i/u i) h) := by
  classical
  change (∑ j∈range r,reciprocalMap u (c j) (h^(4*2^j-3))) i=_
  simp only [Finset.sum_apply,tower,map_sum]
  rfl

theorem row_trace (r : ℕ) (u a b : I → K) (c : ℕ → I → K) {h : K} (t : K) (i : I)
    (nu : u i≠0) (nh : h≠0) :
    (series r (fun j => reciprocalMap u (c j)) h+leftMap u b a h⁻¹+rightMap u b a t) i =
      Algebra.trace F K ((t*h^3+part r (a i) (b i) (fun j => c j i) h)/(u i*h^3)) := by
  rw [normalized_row r _ _ _ _ t nu nh]
  simp only [Pi.add_apply,series_coordinate]
  change Algebra.trace F K _+Algebra.trace F K ((0+b i*h⁻¹+a i*(h⁻¹)^2)/u i)+
    Algebra.trace F K ((t+b i*0+a i*0^2)/u i) = _
  rw [←map_add,←map_add]
  apply congrArg
  simp only [div_eq_mul_inv]
  ring

end Green51ReducedTrace

#print axioms Green51ReducedTrace.power_div_cube
#print axioms Green51ReducedTrace.normalized_row
#print axioms Green51ReducedTrace.series_coordinate
#print axioms Green51ReducedTrace.row_trace
