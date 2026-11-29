import Green33TranslatedInterpolation
import Green33AlgebraicSquareSeparation

/-! Suppose the slope T and the shifted offset U − 1/2 are algebraic integers.
At most deg P samples can approach the integers in a translated finite block. -/
namespace Green33PolynomialBudgets
open Finset Polynomial Green33SquareRootSieve
open scoped Classical

/-- Irrational slopes give separation for every complex offset. -/
theorem irrational_nodes (P:ℤ[X]) (degree:0<P.natDegree) (S:Finset ℕ) (size:S.card=P.natDegree+1)
    (T U:ℂ) (rat:¬∃ q:ℚ,T=q) :
    ∃ δ:ℝ,0<δ ∧ ∀ v:ℕ,¬∀ i∈S,∃ z:ℤ,‖(z:ℂ)-(P.eval ((v:ℤ)+i):ℤ)*T-U‖<δ := by
  have many:1<S.card:=by omega
  obtain ⟨c,D,non,zero,weights⟩:=translated_weights S many
  let d:=D*P.leadingCoeff
  have dn:d≠0:=mul_ne_zero non (leadingCoeff_ne_zero.mpr (by intro h;simp [h] at degree))
  have exclude (y:ℤ):(d:ℂ)*T≠y:=by
    intro eq
    apply rat
    refine ⟨(y:ℚ)/d,?_⟩
    push_cast
    exact (eq_div_iff (by exact_mod_cast dn : (d:ℂ)≠0)).mpr (by rwa [mul_comm])
  obtain ⟨ε,ep,far⟩:=integer_lattice_separation exclude
  let C:ℝ:=∑ i∈S,‖(c i:ℂ)‖
  have cn:0≤C:=sum_nonneg (fun _ _=>norm_nonneg _)
  let δ:=ε/(C+1)
  have dp:0<δ:=div_pos ep (by positivity)
  refine ⟨δ,dp,fun v all=>?_⟩
  let Q (i:ℕ):ℤ:=P.eval ((v:ℤ)+i)
  let z (i:ℕ):ℤ:=if hi:i∈S then (all i hi).choose else 0
  have near (i:ℕ) (hi:i∈S):‖(z i:ℂ)-(Q i:ℂ)*T-U‖<δ:=by
    simpa only [z,dif_pos hi,Q] using (all i hi).choose_spec
  let Z:=∑ i∈S,c i*z i
  have w:=weights P v (show P.natDegree<S.card by omega)
  rw [show S.card-1=P.natDegree by omega,coeff_natDegree] at w
  have diag:(∑ i∈S,(c i:ℂ)*(Q i:ℂ))=(d:ℂ):=by exact_mod_cast w
  have rest:(∑ i∈S,(c i:ℂ))=0:=by exact_mod_cast zero
  have relation:(Z:ℂ)-(d:ℂ)*T=∑ i∈S,(c i:ℂ)*((z i:ℂ)-(Q i:ℂ)*T-U):=by
    calc
      _ = (∑ i∈S,(c i:ℂ)*(z i:ℂ))-(∑ i∈S,(c i:ℂ)*(Q i:ℂ))*T-(∑ i∈S,(c i:ℂ))*U := by
        rw [diag,rest];dsimp [Z];push_cast;ring
      _ = _ := by
        rw [sum_mul,sum_mul,←sum_sub_distrib,←sum_sub_distrib]
        apply sum_congr rfl;intro i _;ring
  have lower:=far Z
  rw [relation] at lower
  have bound:ε≤C*δ:=calc
    _ ≤ _ := lower
    _ ≤ ∑ i∈S,‖(c i:ℂ)*((z i:ℂ)-(Q i:ℂ)*T-U)‖ := norm_sum_le ..
    _ ≤ ∑ i∈S,‖(c i:ℂ)‖*δ := sum_le_sum (fun i hi=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (near i hi).le (norm_nonneg _))
    _ = _ := (sum_mul ..).symm
  have loss:C*δ<(C+1)*δ:=mul_lt_mul_of_pos_right (by linarith) dp
  have self:(C+1)*δ=ε:=by dsimp [δ];field_simp
  linarith

/-- The separation depends on the offsets of the nodes, and is uniform in
their common translation. Both Fourier parameters may be complex. -/
theorem separated_nodes (P:ℤ[X]) (degree:0<P.natDegree) (S:Finset ℕ) (size:S.card=P.natDegree+1)
    (T U:ℂ) (slope:IsIntegral ℤ T) (offset:IsIntegral ℤ (U-1/2)) :
    ∃ δ:ℝ,0<δ ∧ ∀ v:ℕ,¬∀ i∈S,∃ z:ℤ,‖(z:ℂ)-(P.eval ((v:ℤ)+i):ℤ)*T-U‖<δ := by
  have many:1<S.card:=by omega
  by_cases rat:∃ q:ℚ,T=q
  · obtain ⟨t,eq⟩:=slope.exists_int_iff_exists_rat.mp rat
    obtain ⟨δ,dp,far⟩:=integer_lattice_separation (half_not_int offset)
    refine ⟨δ,dp,fun v all=>?_⟩
    obtain ⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
    obtain ⟨z,hz⟩:=all i hi
    have bound:=far (z-P.eval ((v:ℤ)+i)*t)
    rw [eq] at hz
    push_cast at bound
    exact (not_lt_of_ge bound) hz
  exact irrational_nodes P degree S size T U rat

#print axioms irrational_nodes
#print axioms separated_nodes
end Green33PolynomialBudgets
