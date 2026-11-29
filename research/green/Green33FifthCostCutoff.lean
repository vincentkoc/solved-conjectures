import Green33ShiftedFifthHistogram

/-! A numerical cutoff for the fifth-power test in both regular
residue classes. The constants only bound the exceptional finite range. -/
namespace Green33FifthDeficit

theorem fifth_cutoff (r : ℕ) (low : r ≤ 1) (k q n p off err cost : ℝ)
    (nonneg : 0 ≤ k) (size : k^2 = 2*q+2)
    (atoms : |k^2-r*q-3*n| ≤ 4000*(k+1))
    (pairs : |9*p-(2-(r:ℝ))^2*q| ≤ 4000*(k+1))
    (outliers : off ≤ 4000*(k+1)) (exceptions : err ≤ 4000*(k+1))
    (lower : (if r=0 then 3*q-4*n+5*p else -12*n+8*p) ≤ cost+6*(2*off+err))
    (upper : cost ≤ if r=0 then k^2 else -2*k^2+4*k) : k ≤ 1000000 := by
  obtain ⟨al,au⟩ := abs_le.mp atoms
  obtain ⟨pl,pu⟩ := abs_le.mp pairs
  by_contra! big
  have mag : 1000000*k ≤ k^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr big.le) nonneg]
  interval_cases r <;> norm_num at al au pl pu lower upper <;>
    linarith only [size,al,pl,outliers,exceptions,lower,upper,mag,big]

#print axioms fifth_cutoff
end Green33FifthDeficit
