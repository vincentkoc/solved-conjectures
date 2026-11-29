import Green33ProperSupportFloor

/-! Centered ordered sums and centered ordered differences have the same
energy. The diagonal difference row gives an atom in the surplus of a sum
convolution with a lower bound on every row. -/
namespace Green33SupportStability
open Finset Green33SupportProfile Green33SlideConcentration
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def diffRow (w:G→ℝ) (h:G):ℝ := ∑ x,w x*w (x+h)

omit [DecidableEq G] in
theorem diff_mass (w:G→ℝ) : ∑ h,diffRow w h=(∑ x,w x)^2 := by
  have shift (x:G) : (∑ h,w (x+h))=∑ h,w h :=
    Equiv.sum_comp (Equiv.addLeft x) w
  simp only [diffRow]
  rw [sum_comm]
  simp only [←mul_sum,shift,←sum_mul,sq]

theorem same_energy (w:G→ℝ) : (∑ z,row w z^2)=∑ h,diffRow w h^2 := by
  let f (x:G):ℂ:=w x
  have ds (h:G) : correlation f h=(diffRow w h:ℂ) := by simp [correlation,f,diffRow]
  have a:=parseval (fun z=>(row w z:ℂ))
  have b:=parseval (correlation f)
  simp only [row_transform,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at a
  simp only [transform_correlation,norm_mul,RCLike.norm_conj,←sq,ds,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (a.symm.trans b)

theorem centered_energy (w:G→ℝ) (t:ℝ) :
    (∑ z,surplus w t z^2)=∑ h,(diffRow w h-t)^2 := by
  have term (x:ℝ) : (x-t)^2=x^2-(2*t)*x+t^2 := by ring
  simp only [surplus,term,sum_add_distrib,sum_sub_distrib,←mul_sum,row_mass,diff_mass,same_energy]

theorem diagonal_energy (w:G→ℝ) (t:ℝ) : ((∑ x,w x^2)-t)^2≤∑ z,surplus w t z^2 := by
  rw [centered_energy]
  have bound:=single_le_sum (f:=fun h:G=>(diffRow w h-t)^2) (fun h _=>sq_nonneg _) (mem_univ (0:G))
  simpa [diffRow,sq] using bound

/-- The off-center surplus is at most twice the slack of the distinct-label
mass inequality. This works at zero slack and has no group-order factor. -/
theorem concentrated_surplus (w:G→ℝ) (t:ℝ) (floor:∀ z,t≤row w z) :
    ∃ c:G, (∑ z∈(univ:Finset G).erase c,surplus w t z)≤
      2*((∑ x,w x)^2-((Fintype.card G:ℝ)-1)*t-∑ x,w x^2) := by
  let E:=∑ z,surplus w t z
  let δ:=(∑ x,w x)^2-((Fintype.card G:ℝ)-1)*t-∑ x,w x^2
  have pos (z:G):0 ≤ surplus w t z := sub_nonneg.mpr (floor z)
  have nn : 0≤δ := by dsimp only [δ];linarith only [distinct_mass w t floor]
  obtain ⟨c,_,largest⟩:=exists_max_image (univ:Finset G) (surplus w t) univ_nonempty
  refine ⟨c,?_⟩
  have h:=sum_erase_add (univ:Finset G) (surplus w t) (mem_univ c)
  change _+_=E at h
  have ep:0≤E:=sum_nonneg (fun z _=>pos z)
  change _≤2*δ
  rcases eq_or_lt_of_le ep with e|ep
  · linarith [pos c]
  have lower:=diagonal_energy w t
  have diag : (∑ x,w x^2)-t=E-δ := by
    dsimp only [E,δ];rw [surplus_mass];ring
  rw [diag] at lower
  have upper : (∑ z,surplus w t z^2)≤E*surplus w t c := by
    dsimp only [E];rw [sum_mul]
    exact sum_le_sum (fun z hz=>by rw [sq];exact mul_le_mul_of_nonneg_left (largest z hz) (pos z))
  have line : E*(E-surplus w t c)≤E*(2*δ) := by nlinarith only [lower,upper,sq_nonneg δ]
  linarith only [(le_of_mul_le_mul_left line ep),h]

#print axioms diff_mass
#print axioms same_energy
#print axioms centered_energy
#print axioms diagonal_energy
#print axioms concentrated_surplus
end Green33SupportStability
