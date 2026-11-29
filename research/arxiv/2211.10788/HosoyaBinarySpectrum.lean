import HosoyaRecurrenceMoments

/-! Frequencies forced by a product of two sequences with two active roots. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
noncomputable section
variable {K : Type*} [Field K]
open Finsupp

/-- If a product agrees with a binary exponential sum, its four formal frequencies
agree with the two target frequencies after collecting like terms. -/
theorem product_spectrum {a b c d u v A B C D U V : K}
    (eq : ∀ n : ℕ, (A*a^n+B*b^n)*(C*c^n+D*d^n)=U*u^n+V*v^n) :
    single (a*c) (A*C) + single (a*d) (A*D) + single (b*c) (B*C) + single (b*d) (B*D)
      = single u U + single v V := by
  classical
  apply moments_injective
  funext n
  simp only [sum_add_index' (h := fun x z : K => z*x^n) (fun _ => zero_mul _) (fun _ _ _ => add_mul ..),
    sum_single_index (h := fun x z : K => z*x^n) (zero_mul _), mul_pow]
  linear_combination eq n

omit [Field K] in
private theorem three_targets {x y z u v : K} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hx : x=u ∨ x=v) (hy : y=u ∨ y=v) (hz : z=u ∨ z=v) : False := by
  rcases hx with rfl|rfl <;> rcases hy with h|h <;> rcases hz with k|k <;> grind

/-- At nonzero, distinct roots in both factors, one pair of opposite products must coincide. -/
theorem opposite_collision {a b c d u v A B C D U V : K}
    (ab : a≠b) (cd : c≠d) (a0 : a≠0) (b0 : b≠0) (c0 : c≠0) (d0 : d≠0)
    (A0 : A≠0) (B0 : B≠0) (C0 : C≠0) (D0 : D≠0)
    (eq : ∀ n : ℕ, (A*a^n+B*b^n)*(C*c^n+D*d^n)=U*u^n+V*v^n) :
    a*c=b*d ∨ a*d=b*c := by
  classical
  by_contra! miss
  have ac_ad : a*c≠a*d := mul_left_cancel₀ a0 |>.mt cd
  have ac_bc : a*c≠b*c := mul_right_cancel₀ c0 |>.mt ab
  have ad_bd : a*d≠b*d := mul_right_cancel₀ d0 |>.mt ab
  have bc_bd : b*c≠b*d := mul_left_cancel₀ b0 |>.mt cd
  have spec := product_spectrum eq
  have targets (x : K) (h : x ∈ (single u U + single v V : K →₀ K).support) : x=u ∨ x=v := by
    by_contra! ne
    rw [mem_support_iff] at h
    simp [ne.1.symm,ne.2.symm] at h
  have coord (x : K) (h : (single (a*c) (A*C) + single (a*d) (A*D) +
      single (b*c) (B*C) + single (b*d) (B*D) : K →₀ K) x ≠ 0) : x=u ∨ x=v :=
    targets x (mem_support_iff.mpr (spec ▸ h))
  apply three_targets ac_ad ac_bc miss.2
  · apply coord
    simp [ac_ad.symm,ac_bc.symm,miss.1.symm,A0,C0]
  · apply coord
    simp [ac_ad,miss.2.symm,ad_bd.symm,A0,D0]
  · apply coord
    simp [ac_bc,miss.2,bc_bd.symm,B0,C0]

#print axioms product_spectrum
#print axioms opposite_collision
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
