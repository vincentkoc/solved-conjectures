import ThetaPrimitiveConductorTrace

/-! Local factors of the number of primitive characters. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveConductorCount
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def phi : ArithmeticFunction ℝ := ⟨fun n => (n.totient:ℝ),by simp⟩
def prim : ArithmeticFunction ℝ := (μ:ArithmeticFunction ℝ)*phi

theorem phi_mult : phi.IsMultiplicative := by
  refine ⟨by simp [phi],?_⟩
  intro a b h
  change ((a*b).totient:ℝ)=a.totient*b.totient
  exact_mod_cast Nat.totient_mul h

theorem prim_mult : prim.IsMultiplicative := isMultiplicative_moebius.intCast.mul phi_mult

theorem divisor_sum (n : ℕ) : ∑ d∈n.divisors,prim d=(n.totient:ℝ) := by
  rw [←coe_zeta_mul_apply,prim,←mul_assoc,coe_zeta_mul_coe_moebius,one_mul];rfl

theorem prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    prim (p^(k+1))=((p^(k+1)).totient:ℝ)-(p^k).totient := by
  have h := divisor_sum (p^k)
  have h' := divisor_sum (p^(k+1))
  rw [Nat.sum_divisors_prime_pow hp] at h h'
  rw [sum_range_succ,h] at h';linarith

def factor (p : ℕ) : ℝ := 1-1/((p:ℝ)-1)^2

theorem factor_bounds {p : ℕ} (hp : 3≤p) : 0≤factor p ∧ factor p≤1 := by
  have h : (3:ℝ)≤p := by exact_mod_cast hp
  unfold factor
  have hh : (1:ℝ)≤((p:ℝ)-1)^2 := by nlinarith only [h,sq_nonneg ((p:ℝ)-2)]
  exact ⟨sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hh),sub_le_self _ (by positivity)⟩

theorem local_lower {p : ℕ} (hp : p.Prime) (h₃ : 3≤p) (k : ℕ) :
    factor p*((p^(k+1)).totient:ℝ)^2≤(p:ℝ)^(k+1)*prim (p^(k+1)) := by
  have hr : (3:ℝ)≤p := by exact_mod_cast h₃
  rw [prime_power hp,Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]
  rcases k with _|k
  · simp only [zero_add,pow_zero,one_mul,pow_one,Nat.totient_one,Nat.cast_one]
    unfold factor
    have hne : (p:ℝ)-1≠0 := by linarith
    field_simp
    nlinarith
  · rw [Nat.totient_prime_pow_succ hp]
    push_cast [Nat.cast_sub hp.one_le]
    have h := mul_le_mul_of_nonneg_right (factor_bounds h₃).2 (sq_nonneg ((p:ℝ)^(k+1)*(p-1)))
    apply h.trans_eq
    rw [one_mul]
    ring

#print axioms divisor_sum
#print axioms prime_power
#print axioms local_lower
end
end Arxiv.«2501.03234».ThetaPrimitiveConductorCount
