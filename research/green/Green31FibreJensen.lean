import Mathlib

/-! # A sharp mean-distance bound for a collection of bounded XOR fibres -/

namespace Green31FibreJensen

variable {ι : Type*}

theorem capacity_average (E : Finset ι) (c w : ι → ℕ) {m D : ℕ} (hm : 0 < m)
    (hmass : ∑ i ∈ E, c i = m) (hdist : ∑ i ∈ E, c i*w i = D)
    (hcap : ∀ i ∈ E, c i ≤ 2^(w i)) :
    (m:ℝ)*Real.exp (-(Real.log 2)*(D:ℝ)/m) ≤ E.card := by
  let p (i : ι) : ℝ := c i / (m:ℝ)
  let v (i : ι) : ℝ := -(Real.log 2)*(w i:ℝ)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsum : ∑ i ∈ E, p i = 1 := by
    dsimp [p]
    rw [← Finset.sum_div,← Nat.cast_sum,hmass,div_self hm'.ne']
  have hv : ∑ i ∈ E, p i • v i = -(Real.log 2)*(D:ℝ)/m := by
    have hd' : ∑ i ∈ E, (c i:ℝ)*w i = D := by exact_mod_cast hdist
    rw [← hd', Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    simp [p,v,smul_eq_mul]
    ring
  have hvexp (i : ι) : Real.exp (v i) = 1/(2:ℝ)^(w i) := by
    dsimp [v]
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    ring
  have hj := convexOn_exp.map_sum_le (p:=v) (t:=E) (w:=p)
    (fun i _ => by dsimp [p]; positivity) hsum (fun _ _ => Set.mem_univ _)
  rw [hv] at hj
  have hupper (i : ι) (hi : i ∈ E) : p i • Real.exp (v i) ≤ 1/(m:ℝ) := by
    rw [hvexp,smul_eq_mul]
    dsimp [p]
    have h : (c i:ℝ) ≤ (2:ℝ)^(w i) := by exact_mod_cast hcap i hi
    apply (le_div_iff₀ hm').2
    field_simp
    exact h
  have hall := hj.trans (Finset.sum_le_sum hupper)
  simp only [Finset.sum_const,nsmul_eq_mul] at hall
  rw [mul_one_div, le_div_iff₀ hm'] at hall
  simpa [mul_comm] using hall

#print axioms capacity_average
end Green31FibreJensen
