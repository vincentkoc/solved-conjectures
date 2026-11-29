import HosoyaBinaryFactorObstruction

/-! Both factors cannot retain two distinct active roots, even when their powers coincide. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses
noncomputable section
variable {K : Type*} [Field K] [Algebra Golden K]

omit [Algebra Golden K] in
private theorem geometric_not_two {a b P Q c C : K} (ab : a≠b) (P0 : P≠0) (Q0 : Q≠0)
    (eq : ∀ n : ℕ, P*a^n+Q*b^n = C*c^n) : False := by
  have h0 := eq 0
  have h1 := eq 1
  have h2 := eq 2
  simp only [pow_zero,mul_one,pow_one] at h0 h1
  have det : (P+Q)*(P*a^2+Q*b^2)=(P*a+Q*b)^2 := by rw [h0,h1,h2]; ring
  exact (mul_ne_zero (mul_ne_zero P0 Q0) (pow_ne_zero 2 (sub_ne_zero.mpr ab)))
    (show P*Q*(a-b)^2=0 by linear_combination det)

omit [Algebra Golden K] in
private theorem four_collapse {a b c e : K} (a0 : a≠0) (c0 : c≠0)
    (cross : a*c=b*e ∨ a*e=b*c) : a^4=b^4 ↔ c^4=e^4 := by
  rcases cross with p|p
  · have h := congrArg (fun z : K => z^4) p
    simp only [mul_pow] at h
    constructor
    · intro x; rw [←x] at h; exact mul_left_cancel₀ (pow_ne_zero _ a0) h
    · intro y; rw [←y] at h; exact mul_right_cancel₀ (pow_ne_zero _ c0) h
  · have h := congrArg (fun z : K => z^4) p
    simp only [mul_pow] at h
    constructor
    · intro x; rw [←x] at h; exact (mul_left_cancel₀ (pow_ne_zero _ a0) h).symm
    · intro y; rw [←y] at h; exact mul_right_cancel₀ (pow_ne_zero _ c0) h

/-- Every positive stride excludes a product with two active, distinct nonzero
roots in each factor. No restriction on the orders of their quotients is needed. -/
theorem no_two_root_pairs (r d : ℕ) (hd : 0<d) {a b c e P Q R S : K}
    (ab : a≠b) (ce : c≠e) (a0 : a≠0) (b0 : b≠0) (c0 : c≠0) (e0 : e≠0)
    (P0 : P≠0) (Q0 : Q≠0) (R0 : R≠0) (S0 : S≠0)
    (trace : a^2+b^2∈(algebraMap Golden K).fieldRange)
    (v0 : P+Q∈(algebraMap Golden K).fieldRange)
    (v2 : P*a^2+Q*b^2∈(algebraMap Golden K).fieldRange)
    (eq : ∀ n : ℕ, (P*a^n+Q*b^n)*(R*c^n+S*e^n)=(lucasFibonacciSum (r+d*n):K)) : False := by
  let f := algebraMap Golden K
  have cross := opposite_collision ab ce a0 b0 c0 e0 P0 Q0 R0 S0 (fun n => (eq n).trans (mapped_binet r d n))
  have equiv := four_collapse a0 c0 cross
  by_cases ac : a^4=b^4
  · have ec := equiv.mp ac
    obtain ⟨_,uv,U0⟩ := distinct_progression r (d*4) (by positivity)
    have V0 := (other_progression_nonzero r (d*4)).2
    apply geometric_not_two (f.injective.ne uv)
      (fun z => U0 (f.injective (z.trans (map_zero f).symm)))
      (fun z => V0 (f.injective (z.trans (map_zero f).symm)))
      (c:=b^4*e^4) (C:=(P+Q)*(R+S))
    intro n
    rw [←mapped_binet,show r+d*4*n=r+d*(4*n) by ring,←eq]
    rw [pow_mul a,pow_mul b,pow_mul c,pow_mul e,ac,ec,mul_pow]
    ring
  · have ec := mt equiv.mpr ac
    have regular {x y : K} (h : x^4≠y^4) : x^2≠y^2 ∧ x^2≠ -(y^2) := by
      refine ⟨fun p => h ?_,fun p => h ?_⟩
      · rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,p]
      · rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,p,neg_sq]
    apply no_binary_product_even r d (regular ac).1 (regular ac).2 (regular ec).1
      (pow_ne_zero _ a0) (pow_ne_zero _ b0) (pow_ne_zero _ c0) (pow_ne_zero _ e0)
      P0 Q0 R0 S0 trace v0 v2
    intro n
    simpa only [←pow_mul,show r+2*d*n=r+d*(2*n) by ring] using eq (2*n)

#print axioms no_two_root_pairs
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
