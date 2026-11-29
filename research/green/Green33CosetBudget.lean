import Green33CosetLongPairs

/-! Numerical bounds for the surplus remaining outside the residual coset. -/
namespace Green33Coset
open Green33OddResidual

/-- The core and residual counts spend more than 1.7 times the squared
residual size inside the charged coset. -/
theorem outside_budget {s u j b h w g : ℝ} (sn:0≤s) (big:10^6≤u)
    (near:0.999998*s≤u) (hc:h≤1.25*s) (gcap:g≤(2+margin)*s^2)
    (bj:7*u≤8*j) (bb:15*u≤16*b)
    (paid:63/64*u*j+b^2+w≤g+u+2+2*h) : w≤0.3*u^2 ∧ h≤2*u := by
  have up:0≤u := by linarith only [big]
  have su:s≤1.00001*u := by linarith only [near,up]
  have sq:=sq_le_sq' (show -(1.00001*u)≤s by linarith only [sn,up]) su
  have b0:15/16*u≤b := by linarith only [bb]
  have bs:=sq_le_sq' (show -b≤15/16*u by linarith only [bb,up]) b0
  have jp:=mul_nonneg up (show 0≤j-7/8*u by linarith only [bj])
  have large:=mul_nonneg up (show 0≤u-10^6 by linarith only [big])
  have hh:h≤2*u := by linarith only [hc,su,up]
  dsimp only [margin] at gcap
  exact ⟨by nlinarith only [sq,bs,jp,paid,gcap,hh,large,big],hh⟩

/-- A section using the remaining surplus can contain at most 3u/5 labels. -/
theorem section_limit {u z h w : ℝ} (big:10^6≤u) (hc:h≤2*u) (wc:w≤0.3*u^2)
    (cost:z^2-z≤w+2*h) : z≤0.6*u := by
  by_contra! bad
  have shift:=mul_nonneg (sub_nonneg.mpr bad.le)
    (show 0≤z+0.6*u-1 by linarith only [bad,big])
  have large:=mul_nonneg (show 0≤u by linarith only [big]) (show 0≤u-10^6 by linarith only [big])
  nlinarith only [shift,large,big,hc,wc,cost]

/-- A core fiber as large as 63u/64 yields more long-shift pairs than the
section cap and the remaining surplus allow together. -/
theorem impossible {u d w m:ℝ} (big:10^6≤u) (dense:63*u≤64*d) (wc:w≤0.3*u^2)
    (rows:m≤d*(0.6*u)) (pairs:d^2-2*d≤m+1.01*w) : False := by
  have shift:=mul_nonneg (show 0≤d-63/64*u by linarith only [dense])
    (show 0≤d+63/64*u-0.6*u-2 by linarith only [dense,big])
  have large:=mul_nonneg (show 0≤u by linarith only [big]) (show 0≤u-10^6 by linarith only [big])
  nlinarith only [shift,large,big,wc,rows,pairs]

#print axioms outside_budget
#print axioms section_limit
#print axioms impossible
end Green33Coset
