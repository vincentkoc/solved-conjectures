import HosoyaBinarySquareObstruction
import HosoyaBinaryAmplitudes

/-! Application of the coefficient obstruction to the canonical upper Hosoya diagonal. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses
noncomputable section

/-- No even-step upper diagonal is a product with two active, distinct nonzero
roots in each factor when the first factor has its nonzero trace and first two
values in the golden field. The roots of either factor may lie in an extension. -/
theorem no_binary_product_even {K : Type*} [Field K] [Algebra Golden K]
    (r d : ℕ) {a b c e P Q R S : K}
    (ab : a≠b) (an : a≠ -b) (ce : c≠e) (a0 : a≠0) (b0 : b≠0) (c0 : c≠0) (e0 : e≠0)
    (P0 : P≠0) (Q0 : Q≠0) (R0 : R≠0) (S0 : S≠0)
    (trace : a+b∈(algebraMap Golden K).fieldRange)
    (h0 : P+Q∈(algebraMap Golden K).fieldRange)
    (h1 : P*a+Q*b∈(algebraMap Golden K).fieldRange) :
    ¬∀ n : ℕ, (P*a^n+Q*b^n)*(R*c^n+S*e^n)=(lucasFibonacciSum (r+2*d*n):K) := by
  intro eq
  let f := algebraMap Golden K
  have root : ∃ z∈f.fieldRange, z^2 = f (phi^(2*d))/f (conjugate^(2*d)) := by
    refine ⟨f ((phi/conjugate)^d),f.mem_fieldRange_self _,?_⟩
    simp only [←map_pow,←map_div₀,div_pow,←pow_mul,mul_comm d 2]
  have matchRoots (n : ℕ) : (P*a^n+Q*b^n)*(R*c^n+S*e^n) =
      f (plusAmp r)*(f (phi^(2*d)))^n+f (minusAmp r)*(f (conjugate^(2*d)))^n := by
    rw [eq]
    simpa only [map_natCast,map_add,map_mul,map_pow] using congrArg f (binet_progression r (2*d) n)
  obtain ⟨z,hz,zsq⟩ := binary_square_obstruction f.fieldRange ab an ce a0 b0 c0 e0
    P0 Q0 R0 S0 trace h0 h1 root matchRoots
  obtain ⟨y,rfl⟩ := RingHom.mem_fieldRange.mp hz
  apply nonsquare_amplitudes r
  exact ⟨y,f.injective (by simpa only [map_pow,map_neg,map_div₀] using zsq)⟩

#print axioms no_binary_product_even
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
