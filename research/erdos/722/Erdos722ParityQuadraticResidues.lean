import Erdos722RationalParityBoxes
import Erdos722SubgroupMassEnvelope

/-! # Exact quarter powers in the parity constants -/

namespace Erdos722.SlopeLimit
open Finset Real
noncomputable section

theorem cast_phiRat (n : ℕ) : (phiRat n:ℝ)=phi n := by
  induction n with
  | zero => norm_num [phiRat,phi]
  | succ n ih => simp only [phiRat,phi,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_div,
      Rat.cast_ofNat,ih]

theorem gapQuad_cast (u v w : ℕ) : (gapQuad u v w:ℝ)=axisLoss u v w := by
  have sumsq : ((u:ℝ)+v+w)^2≤4*((u:ℝ)^2+v^2+w^2) := by
    nlinarith [sq_nonneg ((u:ℝ)-v),sq_nonneg ((v:ℝ)-w),sq_nonneg ((u:ℝ)-w),
      sq_nonneg (u:ℝ),sq_nonneg (v:ℝ),sq_nonneg (w:ℝ)]
  have bound : (u+v+w)^2≤4*(u^2+v^2+w^2) := by exact_mod_cast sumsq
  unfold gapQuad
  rw [Nat.cast_sub bound]
  push_cast
  unfold axisLoss
  ring

theorem gapQuad_mod (u v w : ℕ) :
    gapQuad u v w%4=if (u+v+w)%2=0 then 0 else 3 := by
  have bound : (u+v+w)^2≤4*(u^2+v^2+w^2) := by
    have rr := axisLoss_ge (u:ℝ) v w
    unfold axisLoss at rr
    exact_mod_cast (show ((u:ℝ)+v+w)^2≤4*((u:ℝ)^2+v^2+w^2) by
      nlinarith [sq_nonneg (u:ℝ),sq_nonneg (v:ℝ),sq_nonneg (w:ℝ)])
  have sq (n : ℕ) : n^2%4=if n%2=0 then 0 else 1 := by
    obtain ⟨m,rfl|rfl⟩ : ∃ m, n=2*m ∨ n=2*m+1 := ⟨n/2,by omega⟩
    · rw [show (2*m)^2=4*m^2 by ring]
      simp
    · rw [show (2*m+1)^2=4*(m^2+m)+1 by ring]
      simp [Nat.add_mod]
  have mod := sq (u+v+w)
  unfold gapQuad
  have eq := Nat.sub_add_cancel bound
  by_cases ev : (u+v+w)%2=0 <;> simp only [ev,if_true,if_false] at mod ⊢ <;> omega

theorem powTwo_neg_nat (n : ℕ) : powTwo (-(n:ℝ))=1/(2:ℝ)^n := by
  rw [show -(n:ℝ)=0-n by ring,powTwo_sub,powTwo_nat]
  simp [powTwo]

theorem fourth_factor : powTwo (-(3/4:ℝ))<119/200 := by
  have eq : powTwo (-(3/4:ℝ))^4=1/8 := by
    rw [←powTwo_neg_mul_nat (3/4) 4]
    norm_num only [Nat.cast_ofNat,show (3/4:ℝ)*4=3 by norm_num]
    have h := powTwo_neg_nat 3
    norm_num at h ⊢
    exact h
  by_contra! no
  have bound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤119/200) no 4
  rw [eq] at bound
  norm_num at bound

#print axioms gapQuad_mod
end
end Erdos722.SlopeLimit