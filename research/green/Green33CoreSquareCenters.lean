import Green33QuotientFiberSignal

/-! Each sign pattern and integer fiber imbalance leaves boundedly many
possible core sizes in a fixed odd quotient. -/
namespace Green33CoreSpectrum
open Finset
open scoped Classical

/-- Taking the norm eliminates the phase of the leading amplitude. The error
in √m is O(1/√m), giving a bounded error in m itself. -/
theorem near_square {z T V:ℂ} {s M:ℝ} (sp:1≤s) (large:21*M≤s) (mn:0≤M)
    (nz:1≤‖T‖) (up:‖T‖≤M) (corr:‖V‖≤M) (sig:‖z-s*T-V‖≤M*(21/s)) :
    |s^2-(‖z-V‖/‖T‖)^2|≤63*M ∧ ‖z‖≤3*(M+1)*s := by
  have pos:0<s := by linarith only [sp]
  have tp:0<‖T‖ := by linarith only [nz]
  let w:=‖z-V‖/‖T‖
  have wn:0≤w := div_nonneg (norm_nonneg _) tp.le
  have mult:w*‖T‖=‖z-V‖ := div_mul_cancel₀ _ tp.ne'
  have dist:=abs_norm_sub_norm_le (z-V) ((s:ℂ)*T)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
    show z-V-(s:ℂ)*T=z-s*T-V by ring] at dist
  have rate:=dist.trans sig
  rw [←mult,←sub_mul,abs_mul,abs_of_pos tp] at rate
  have delta : |w-s|≤21*M/s := by
    have fact:=mul_le_mul_of_nonneg_left nz (abs_nonneg (w-s))
    rw [mul_one] at fact
    calc
      _ ≤ (abs (w-s))*‖T‖ := fact
      _ ≤ _ := by linarith only [rate,show M*(21/s)=21*M/s by ring]
  have close : |w-s|≤1 := delta.trans ((div_le_one pos).mpr large)
  have wle:w≤s+1 := by linarith only [(abs_le.mp close).2]
  have prod : (abs (w-s))*s≤21*M := (le_div_iff₀ pos).mp delta
  have gap:|w^2-s^2|≤63*M := by
    rw [show w^2-s^2=(w-s)*(w+s) by ring,abs_mul,abs_of_nonneg (by linarith only [wn,sp] : 0≤w+s)]
    have cmp:=mul_le_mul_of_nonneg_left (show w+s≤3*s by linarith only [wle,sp]) (abs_nonneg (w-s))
    nlinarith only [cmp,prod]
  refine ⟨(abs_sub_comm (s^2) (w^2)) ▸ gap,?_⟩
  have total:‖z‖≤‖z-V‖+‖V‖ := by simpa using norm_add_le (z-V) V
  rw [←mult] at total
  have comp:=mul_le_mul wle up (norm_nonneg _) (by linarith only [sp] : 0≤s+1)
  have times:=mul_nonneg mn (show 0≤s-1 by linarith only [sp])
  nlinarith only [total,corr,comp,times,sp]


variable {K G:Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
open Green33ReflectionRigidity
open scoped Pointwise

noncomputable def pattern (S:Finset (Freq K)) (j:Freq K) : ℝ :=
  if j∈S then 1 else -1

noncomputable def offset (half:∀ z:K,∃ u,u+u=z) (S:Finset (Freq K)) (j:Freq K) : ℝ :=
  -(pattern S j*pattern S (twice half j))/2

noncomputable def squareCenter (half:∀ z:K,∃ u,u+u=z) (S:Finset (Freq K)) (a:K) (z:ℤ) : ℝ :=
  (‖(z:ℂ)-mask (offset half S) a‖/‖mask (pattern S) a‖)^2

/-- For a fixed odd quotient there are finitely many sign patterns and
fiber choices. For each integer imbalance they give bounded-width windows
for the squared scale. -/
theorem square_windows (C:Finset G) (c:G) (stable:reflectedPart C c=C)
    (holes:(univ\(C+C)).card≤9) (size:C.card^2≤2*Fintype.card G)
    (π:G→+K) (onto:Function.Surjective π) (half:∀ z:K,∃ u,u+u=z)
    (non:1<Fintype.card K) (s:ℝ) (big:42≤s) (root:s^2=C.card)
    (many:21*(Fintype.card (Freq K):ℝ)≤s) :
    ∃ (S:Finset (Freq K)) (a:K) (z:ℤ),
      |(C.card:ℝ)-squareCenter half S a z|≤63*(Fintype.card (Freq K):ℝ) ∧
      |(z:ℝ)|≤3*((Fintype.card (Freq K):ℝ)+1)*s := by
  classical
  obtain ⟨σ,a,z,unit,slope,rate⟩:=integer_signal C c stable holes size π onto half non s big root
  let S:Finset (Freq K):=univ.filter fun j=>σ j=1
  have eq:pattern S=σ := by
    funext j
    rcases unit j with h|h <;> norm_num [S,pattern,h]
  have veq:offset half S=(fun j=> -(σ j*σ (twice half j))/2) := by funext j;dsimp only [offset];rw [eq]
  have sc:=mask_bound σ 1 (fun j=>by rcases unit j with h|h <;> simp [h]) a
  rw [mul_one] at sc
  have oc:=mask_bound (offset half S) 1 (fun j=>by
    dsimp only [offset]
    rw [eq]
    rcases unit j with h|h <;> rcases unit (twice half j) with f|f <;> rw [h,f] <;> norm_num) a
  rw [mul_one] at oc
  rw [←veq] at rate
  obtain ⟨window,bound⟩:=near_square (by linarith only [big]) many (Nat.cast_nonneg _)
    slope sc oc rate
  refine ⟨S,a,z,?_,?_⟩
  · dsimp only [squareCenter]
    rw [eq,←root]
    exact window
  · simpa only [Complex.norm_intCast,Int.norm_cast_real] using bound

#print axioms square_windows

#print axioms near_square
end Green33CoreSpectrum
