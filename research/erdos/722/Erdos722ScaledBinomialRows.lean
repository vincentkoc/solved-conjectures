import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! A falling-binomial denominator outgrows every monomial of degree at
most its lower index, uniformly after a fixed number of vertices is lost. -/
namespace Erdos722.CyclicPacking
noncomputable section

private theorem scaled_factor {m n b : ℕ} (fit : b≤m) (mn : m≤n) :
    (m-b)*n ≤ (n-b)*m := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le fit
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le mn
  rw [show b+x-b=x by omega,show b+x+y-b=x+y by omega]
  nlinarith only [Nat.zero_le (b*y)]

private theorem scaled_falling {m n a : ℕ} (mn : m≤n) (j : ℕ) (room : a+j≤m) :
    (m-a).descFactorial j*n^j ≤ (n-a).descFactorial j*m^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := scaled_factor (b:=a+j) (by omega : a+j≤m) mn
    have prior := ih (by omega)
    have h := Nat.mul_le_mul step prior
    simpa only [Nat.descFactorial_succ,Nat.sub_sub,pow_succ,mul_comm,mul_left_comm,mul_assoc] using h

theorem scaled_binomial {m n a i j : ℕ} (pos : 0<m) (mn : m≤n) (room : a+j≤m) (degree : i≤j) :
    (m-a).choose j*n^i ≤ (n-a).choose j*m^i := by
  have h := scaled_falling mn j room
  simp only [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc] at h
  have full := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos j)
  have cut : i+(j-i)=j := by omega
  apply Nat.le_of_mul_le_mul_right (c:=m^(j-i)) _ (Nat.pow_pos pos)
  calc
    (m-a).choose j*n^i*m^(j-i) ≤ (m-a).choose j*n^i*n^(j-i) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mn _)
    _ = (m-a).choose j*n^j := by rw [mul_assoc,←pow_add,cut]
    _ ≤ (n-a).choose j*m^j := full
    _ = _ := by rw [mul_assoc,←pow_add,cut]

theorem binomial_ratio_antitone {m n a i j : ℕ} (pos : 0<m) (mn : m≤n)
    (room : a+j≤m) (degree : i≤j) :
    (n:ℝ)^i/((n-a).choose j:ℝ) ≤ (m:ℝ)^i/((m-a).choose j:ℝ) := by
  have hp := Nat.choose_pos (show j≤m-a by omega)
  have hq := Nat.choose_pos (show j≤n-a by omega)
  apply (div_le_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hp)).mpr
  rw [mul_comm ((n:ℝ)^i),mul_comm ((m:ℝ)^i)]
  exact_mod_cast scaled_binomial pos mn room degree

#print axioms scaled_binomial
#print axioms binomial_ratio_antitone
end
end Erdos722.CyclicPacking
