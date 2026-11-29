import CunninghamJonesRationalSlopeBands

/-! The degree indices of small Jones factors lie in short explicit integer intervals. -/
namespace CunninghamChain.JonesSlope
open Finset Polynomial
open scoped Polynomial

/-- A positive degree of the Jones polynomial with a nonconstant monic rational divisor of degree at most D. -/
def SmallFactor (D t j : ℕ) : Prop := 0<j ∧ ∃ F : ℚ[X], F.Monic ∧
  0<F.natDegree ∧ F.natDegree≤D ∧ F∣(jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)

/-- The upper endpoint of the possible degree interval at a fixed factor degree and constant. -/
def endpoint (t d c : ℕ) := Nat.log c (2^((t+1)*d))

theorem degree_window {t j d c : ℕ} (ht : 3≤t) (big : 1<c)
    (lower : 2^((t-2)*d)≤c^(j+1)) (upper : c^j≤2^((t+1)*d)) :
    j≤endpoint t d c ∧ endpoint t d c≤j+3*d+1 := by
  refine ⟨Nat.le_log_of_pow_le big upper,?_⟩
  have ex : (t+1)*d=(t-2)*d+3*d := by rw [←Nat.add_mul];congr 1;omega
  have hp := Nat.pow_log_le_self c (Nat.two_pow_pos ((t+1)*d)).ne'
  apply (Nat.pow_le_pow_iff_right big).mp
  refine hp.trans ?_
  rw [ex,pow_add,show j+3*d+1=j+1+3*d by omega,pow_add c]
  exact Nat.mul_le_mul lower (Nat.pow_le_pow_left big _)

/-- Every small factor has an integral constant in a short window. When t ≤ B j the constant
is bounded solely in terms of B and the divisor degree. -/
theorem locate_factor {D t j : ℕ} (ht : 3≤t) (ot : Odd t) (sf : SmallFactor D t j) :
    ∃ d c : ℕ, 0<d ∧ d≤D ∧ 1<c ∧ c∣jonesConstant t ∧ j≤(t+1)*d ∧
      j≤endpoint t d c ∧ endpoint t d c≤j+3*d+1 ∧
      ∀ B : ℕ, t≤B*j → c≤2^((B+1)*d) := by
  obtain ⟨hj,F,hf,fd,dd,dv⟩ := sf
  obtain ⟨A,ha,divA,rfl⟩ := lift_monic_factor hj hf dv
  rw [ha.natDegree_map] at fd dd
  let c := (A.coeff 0).natAbs
  have ⟨lo,up⟩ := constant_bounds ht ot ha divA
  have big : 1<c := jones_factor_constant_gt_one (m:=jonesConstant t) (by
    have := Nat.pow_le_pow_right (by decide : 0<2) ht
    unfold jonesConstant;omega) ha divA fd
  have cd : c∣jonesConstant t := by
    obtain ⟨Q,eq⟩ := divA
    have val : (jonesConstant t:ℤ)=A.coeff 0*Q.coeff 0 := by
      simpa [jonesSumPolynomial,mul_coeff_zero,finsetSum_coeff,coeff_X_pow] using
        congrArg (fun f : ℤ[X] => f.coeff 0) eq
    exact ⟨(Q.coeff 0).natAbs,by simpa [c,Int.natAbs_mul] using congrArg Int.natAbs val⟩
  obtain ⟨l,r⟩ := degree_window ht big lo up
  refine ⟨A.natDegree,c,fd,dd,big,cd,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left big j).trans up),l,r,?_⟩
  intro B cap
  have ex : (t+1)*A.natDegree≤((B+1)*A.natDegree)*j := by
    calc _ ≤ ((B+1)*j)*A.natDegree := Nat.mul_le_mul_right _ (by rw [Nat.add_mul,Nat.one_mul];omega)
         _ = _ := by ring
  have bound := up.trans (Nat.pow_le_pow_right (by decide : 0<2) ex)
  rw [pow_mul] at bound
  exact (Nat.pow_le_pow_iff_left hj.ne').mp bound

#print axioms degree_window
#print axioms locate_factor
end CunninghamChain.JonesSlope
