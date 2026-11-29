import Green33BinaryCosetCertificates
import Green33FifthMarginTolerance

/-! Stability of the finite certificate under errors in the two binary
populations. Local energy is only needed as an upper bound. -/
namespace Green33EvenOrderDefect
open Green33CrossDilation

noncomputable def rightFactor (u:Fin 2):ℝ:=if u=0 then 1 else 0
noncomputable def typical (a:ColorWeight) (p h:ℝ):ℝ:=a.offset+2*a.mean+(a.left:ℝ)*p+a.right*h*p-6*a.energy
noncomputable def crossTypical (w:Weights) (p h:ℝ):ℝ:=(w.pair:ℝ)*h*p^2+2*p*w.crossL+2*h*p*w.crossR

theorem real_margin (u:Fin 2) (j:Fin 60) (valid:use j=true) :
    let w:=weights u j
    let T:ℝ:=quotientCard u
    let p:=density (level j)
    let h:=rightFactor u
    T≤typical w.rare p h+(T-1)*typical w.other p h+T*crossTypical w p h := by
  have int:=integer_margins u j valid
  have real:=Int.cast_le (R:=ℝ) |>.mpr int
  dsimp only [expectedGap] at real
  dsimp only [typical,crossTypical,density,rightFactor]
  by_cases h:u=0 <;> simp only [h,if_true,if_false,Int.cast_add,Int.cast_sub,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,Int.cast_zero,Int.cast_one] at real ⊢ <;> linarith only [real]

private theorem limits : ∀ (u:Fin 2) (j:Fin 60) (c:Fin 2),
    let w:=weights u j
    let a:=color w c
    |a.mean|≤1100 ∧ |a.left|≤1100 ∧ |a.right|≤1100 ∧ 0≤a.energy ∧ a.energy≤1100 ∧
    |w.pair|≤1100 ∧ |w.crossL|≤1100 ∧ |w.crossR|≤1100 := by decide

private theorem perturb (a:ℤ) (x b δ:ℝ) (bound:|a|≤1100) (err:|x-b|≤δ):
    (a:ℝ)*b-1100*δ≤a*x:=by
  have aa:|(a:ℝ)|≤1100:=by exact_mod_cast bound
  have h:=mul_le_mul aa err (abs_nonneg _) (by norm_num : (0:ℝ)≤1100)
  rw [←abs_mul] at h
  linarith only [(abs_le.mp h).1]

theorem local_tolerance (u:Fin 2) (j:Fin 60) (c:Fin 2) (C p h L X Y S δ:ℝ) (pos:0≤δ)
    (l:|L-2*C|≤δ) (x:|X-p*C|≤δ) (y:|Y-h*p*C|≤δ) (s:S≤6*C+δ):
    let a:=color (weights u j) c
    C*typical a p h-4400*δ≤a.offset*C+a.mean*L+a.left*X+a.right*Y-a.energy*S := by
  let a:=color (weights u j) c
  obtain ⟨la,xa,ya,ep,eu,_⟩:=limits u j c
  have a₁:=perturb a.mean _ _ _ la l
  have a₂:=perturb a.left _ _ _ xa x
  have a₃:=perturb a.right _ _ _ ya y
  have nonneg:0≤(a.energy:ℝ):=by exact_mod_cast ep
  have up:(a.energy:ℝ)≤1100:=by exact_mod_cast eu
  have s₁:=mul_le_mul_of_nonneg_left s nonneg
  have s₂:=mul_le_mul_of_nonneg_right up pos
  change C*typical a p h-4400*δ≤_
  dsimp only [typical];linarith only [a₁,a₂,a₃,s₁,s₂]

theorem cross_tolerance (u:Fin 2) (j:Fin 60) (Q p h P X Y δ:ℝ)
    (pair:|P-h*p^2*Q|≤δ) (x:|X-2*p*Q|≤δ) (y:|Y-2*h*p*Q|≤δ):
    let w:=weights u j
    Q*crossTypical w p h-3300*δ≤w.pair*P+w.crossL*X+w.crossR*Y:=by
  let w:=weights u j
  obtain ⟨_,_,_,_,_,pa,xa,ya⟩:=limits u j 0
  have a₁:=perturb w.pair _ _ _ pa pair
  have a₂:=perturb w.crossL _ _ _ xa x
  have a₃:=perturb w.crossR _ _ _ ya y
  change Q*crossTypical w p h-3300*δ≤_
  dsimp only [crossTypical];linarith only [a₁,a₂,a₃]

#print axioms real_margin
#print axioms local_tolerance
#print axioms cross_tolerance
end Green33EvenOrderDefect
