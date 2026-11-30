import Green51SubsamplePairEnergy
import Green51SamplingRatioBound

/-! # The fifth nonzero-direction moment in the uniform subset model -/

open scoped Pointwise

open Finset Green53BasisHoles Green51BalancedOmissions Green51UniformSliceSpectrum Green51SlicePoissonHistogram
open Green51RootedSumsetInfluence
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem fifth_factorial_basis (k : ℕ) :
    k^5=k.choose 1+30*k.choose 2+150*k.choose 3+240*k.choose 4+120*k.choose 5 := by
  suffices h : k^2=k.choose 1+2*k.choose 2 ∧
      k^3=k.choose 1+6*k.choose 2+6*k.choose 3 ∧
      k^4=k.choose 1+14*k.choose 2+36*k.choose 3+24*k.choose 4 ∧
      k^5=k.choose 1+30*k.choose 2+150*k.choose 3+240*k.choose 4+120*k.choose 5 from h.2.2.2
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [Nat.choose_one_right] at a b c d
    simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_one_right]
    refine ⟨?_,?_,?_,?_⟩ <;> norm_num1 <;> nlinarith only [a,b,c,d]

noncomputable def row_moment (n s j : ℕ) : ℝ :=
  ((2^n/2:ℕ).choose j:ℝ)*(s.choose (2*j):ℝ)/((2^n).choose (2*j):ℝ)

theorem exact_row_fifth {n s : ℕ} (room : s≤2^n) (large : 10≤ s) {d : Cube n} (nz : d≠0) :
    finite_mean (fun A : ↥(slice n s) => ((weight A.val d:ℝ)^5)) =
      32*(row_moment n s 1+30*row_moment n s 2+150*row_moment n s 3+240*row_moment n s 4+120*row_moment n s 5) := by
  classical
  let K (A : ↥(slice n s)) := weight A.val d/2
  let f (j : ℕ) (A : ↥(slice n s)) : ℝ := (K A).choose j
  have sz : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi]
  have m (j : ℕ) (h : j≤5) : finite_mean (f j)=row_moment n s j := by
    simpa only [f,K,weight,row_moment,sz] using direction_moment (s:=s) nz (by rwa [sz]) j (by omega)
  have v (A : ↥(slice n s)) : (weight A.val d:ℝ)^5 =
        32*(f 1 A+30*f 2 A+150*f 3 A+240*f 4 A+120*f 5 A) := by
    obtain ⟨_,e,step,_⟩ := Green51TypicalGraphDoubles.additive_chart nz
    have twice := representatives_twice e d step A.val
    have even : weight A.val d =2*K A := by dsimp [weight,K];omega
    have r : (K A:ℝ)^5=f 1 A+30*f 2 A+150*f 3 A+240*f 4 A+120*f 5 A := by
      dsimp only [f]
      exact_mod_cast fifth_factorial_basis (K A)
    rw [even,Nat.cast_mul,Nat.cast_ofNat,mul_pow,r];norm_num
  rw [←m 1 (by decide),←m 2 (by decide),←m 3 (by decide),←m 4 (by decide),←m 5 (by decide)]
  unfold finite_mean
  simp_rw [v]
  simp only [sum_add_distrib,←mul_sum]
  ring

def moment_constant (K : ℕ) := 32*(K+30*K^2+150*K^3+240*K^4+120*K^5)

theorem mean_row_fifth {n s K : ℕ} (room : s≤2^n) (large : 10≤ s) (mass : s^2≤2*K*2^n)
    {d : Cube n} (nz : d≠0) : finite_mean (fun A : ↥(slice n s) => ((weight A.val d:ℝ)^5)) ≤ moment_constant K := by
  rw [exact_row_fifth room large nz]
  have lim : (s:ℝ)^2/(2*(2:ℝ)^n)≤K := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using mass : s^2≤ K*(2*2^n))
  have mom (j : ℕ) (h : j≤5) : row_moment n s j≤(K:ℝ)^j := by
    have a := poisson_moment_bound (r:=j) room (by omega) (by positivity)
    have b : (1:ℝ)≤j.factorial := by exact_mod_cast Nat.factorial_pos j
    push_cast at a
    unfold row_moment
    apply (a.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) lim j) (by positivity))).trans
    exact div_le_self (by positivity) b
  unfold moment_constant
  push_cast
  linarith only [mom 1 (by decide),mom 2 (by decide),mom 3 (by decide),mom 4 (by decide),mom 5 (by decide)]

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.fifth_factorial_basis
#print axioms Green51HereditaryEditRadius.row_moment
#print axioms Green51HereditaryEditRadius.exact_row_fifth
#print axioms Green51HereditaryEditRadius.moment_constant
#print axioms Green51HereditaryEditRadius.mean_row_fifth
