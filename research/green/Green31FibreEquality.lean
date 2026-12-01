import Green31FibreJensen

/-! # Equality in the XOR fibre estimate -/

namespace Green31FibreEquality

variable {ι : Type*}

theorem equality_iff (E : Finset ι) (c w : ι → ℕ) {m D : ℕ} (hm : 0 < m)
    (hmass : ∑ i ∈ E, c i = m) (hdist : ∑ i ∈ E, c i*w i = D)
    (hc : ∀ i ∈ E, 0 < c i) (hcap : ∀ i ∈ E, c i ≤ 2^(w i)) :
    (m:ℝ)*Real.exp (-(Real.log 2)*(D:ℝ)/m) = E.card ↔
      (∀ i ∈ E, ∀ j ∈ E, w i = w j) ∧ (∀ i ∈ E, c i = 2^(w i)) := by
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
  have hp (i : ι) (hi : i ∈ E) : 0 < p i := div_pos (by exact_mod_cast hc i hi) hm'
  have hconv := strictConvexOn_exp.map_sum_eq_iff_of_pos (p:=v) (t:=E) (w:=p) hp hsum
    (fun _ _ => Set.mem_univ _)
  have hj := convexOn_exp.map_sum_le (p:=v) (t:=E) (w:=p) (fun i hi => (hp _ hi).le) hsum
    (fun _ _ => Set.mem_univ _)
  have hupper (i : ι) (hi : i ∈ E) : p i • Real.exp (v i) ≤ 1/(m:ℝ) := by
    rw [hvexp,smul_eq_mul]
    dsimp [p]
    have h : (c i:ℝ) ≤ (2:ℝ)^(w i) := by exact_mod_cast hcap i hi
    apply (le_div_iff₀ hm').2
    field_simp
    exact h
  have hs := Finset.sum_le_sum hupper
  have hconst : (∑ _i ∈ E, 1/(m:ℝ)) = (E.card:ℝ)/m := by simp [div_eq_mul_inv]
  have hf (i : ι) : p i • Real.exp (v i) = 1/(m:ℝ) ↔ c i = 2^(w i) := by
    rw [hvexp,smul_eq_mul]
    dsimp [p]
    constructor
    · intro h
      field_simp at h
      exact_mod_cast h
    · intro h
      rw [h,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor
  · intro he
    have hends : Real.exp (∑ i ∈ E, p i • v i) = ∑ _i ∈ E, 1/(m:ℝ) := by
      rw [hv,hconst,eq_div_iff hm'.ne',mul_comm]
      exact he
    have hjeq := le_antisymm hj (hs.trans_eq hends.symm)
    have hseq := hjeq.symm.trans hends
    refine ⟨?_,?_⟩
    · intro i hi j hj'
      have heq := hconv.1 hjeq hi hj'
      exact_mod_cast mul_left_cancel₀ (neg_ne_zero.mpr hlog) heq
    · intro i hi
      exact (hf i).1 (Finset.sum_eq_sum_iff_of_le hupper |>.1 hseq i hi)
  · rintro ⟨hw,hc'⟩
    have hjeq := hconv.2 (fun i hi j hj' => by dsimp [v]; rw [hw i hi j hj'])
    have hseq := Finset.sum_congr rfl (fun i hi => (hf i).2 (hc' i hi))
    rw [hv] at hjeq
    rw [mul_comm, ← eq_div_iff hm'.ne']
    exact hjeq.trans (hseq.trans hconst)

#print axioms equality_iff
end Green31FibreEquality
