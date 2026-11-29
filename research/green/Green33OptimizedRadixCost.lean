import Green33LiftOrderCertificate

/-! Optimize the width of one existing seed arm when e fibers are missing. -/
namespace Green33AnchoredRepair

theorem optimized_radix (e Q : ℕ) (pos : 0<e) :
    ∃ d:ℕ,Q≤d ∧ ((d-Q:ℕ):ℝ)+(e:ℝ)*(Q^2/d+1:ℕ)≤
      (2*Real.sqrt e-1)*(Q:ℝ)+e+1 := by
  let r:=Real.sqrt e
  let d:=⌊(Q:ℝ)*r⌋₊+1
  have rpos : 0≤r:=Real.sqrt_nonneg _
  have rsq : r^2=(e:ℝ):=Real.sq_sqrt (by positivity)
  have one : 1≤r:=by
    have ge : (1:ℝ)≤e:=by exact_mod_cast pos
    exact Real.le_sqrt_of_sq_le (by simpa using ge)
  have low : (Q:ℝ)*r<d:=by simpa [d] using Nat.lt_floor_add_one ((Q:ℝ)*r)
  have fit : Q≤d:=by
    exact_mod_cast (show (Q:ℝ)≤d from
      (by linarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg Q : (0:ℝ)≤_)]))
  have high : (d:ℝ)≤(Q:ℝ)*r+1:=by
    simpa [d] using add_le_add_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) rpos)) 1
  have prod : ((Q^2/d:ℕ):ℝ)*(d:ℝ)≤(Q:ℝ)^2:=by exact_mod_cast Nat.div_mul_le_self (Q^2) d
  have dp : (0:ℝ)<d:=by exact_mod_cast Nat.succ_pos _
  have res : ((Q^2/d:ℕ):ℝ)*(e:ℝ)≤(Q:ℝ)*r:=by
    apply (mul_le_mul_iff_left₀ dp).mp
    calc
      _ ≤ (Q:ℝ)^2*e := by nlinarith only [mul_le_mul_of_nonneg_right prod (Nat.cast_nonneg e : (0:ℝ)≤_)]
      _ = ((Q:ℝ)*r)*((Q:ℝ)*r) := by rw [←rsq];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low.le (mul_nonneg (Nat.cast_nonneg Q) rpos)
  refine ⟨d,fit,?_⟩
  rw [Nat.cast_sub fit,Nat.cast_add (Q^2/d) 1,Nat.cast_one]
  change _≤(2*r-1)*(Q:ℝ)+e+1
  nlinarith only [res,high]

#print axioms optimized_radix
end Green33AnchoredRepair
