import Mathlib

/-! A congruence with one sparse correction and a near-maximal second
moment concentrates the entire nonnegative surplus at a single site. -/
namespace Green33TopOrders
open Finset
open scoped Classical
variable {I:Type} [Fintype I]

theorem single_quintuple_surplus (g b:I→ℕ) (k:ℕ) (big:20≤k) (phase:k%5=1)
    (bits:∀ z,b z≤1) (volume:2*Fintype.card I=k^2+1)
    (gm:(∑ z,g z)=k^2) (bm:(∑ z,b z)=k) (res:∀ z,(g z+b z)%5=2)
    (energy:((k:ℝ)-2)^2≤∑ z:I,((g z:ℝ)-2)^2) :
    ∃ s:I,∀ z,g z+b z=2+(if z=s then k-1 else 0) := by
  classical
  let r (z:I):=g z+b z-2
  have eq (z:I):g z+b z=2+r z:=by have:=res z;dsimp only [r];omega
  have mult (z:I):r z%5=0:=by have:=res z;have:=eq z;omega
  have tot:(∑ z,r z)+1=k:=by
    have all:=sum_congr (s₁:=univ) rfl (fun z _=>eq z)
    simp only [sum_add_distrib,gm,bm,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at all
    omega
  have small (z:I):r z≤k-1:=by
    have:=single_le_sum (s:=univ) (fun j _=>Nat.zero_le (r j)) (mem_univ z)
    omega
  have high:∃ s,r s=k-1:=by
    by_contra! neq
    have bound (z:I):r z≤k-6:=by have:=small z;have:=neq z;have:=mult z;omega
    let K:ℝ:=k
    have rhs (z:I):((g z:ℝ)-2)^2≤(K-6)*r z+b z:=by
      have er:(g z:ℝ)+b z=2+r z:=by exact_mod_cast eq z
      have rd:(r z:ℝ)≤K-6:=by
        have t:(r z:ℝ)+6≤K:=by dsimp only [K];exact_mod_cast (show r z+6≤k by have:=bound z;omega)
        linarith only [t]
      have ub:=mul_le_mul_of_nonneg_right rd (Nat.cast_nonneg (α:=ℝ) (r z))
      rw [show (g z:ℝ)-2=(r z:ℝ)-b z by linarith only [er]]
      rcases (show b z=0 ∨ b z=1 by have:=bits z;omega) with h|h <;>
        rw [h] <;> push_cast <;> nlinarith only [ub,Nat.cast_nonneg (α:=ℝ) (r z)]
    have R:(∑ z:I,(r z:ℝ))+1=K:=by dsimp only [K];exact_mod_cast tot
    have B:(∑ z:I,(b z:ℝ))=K:=by dsimp only [K];exact_mod_cast bm
    have sums:=energy.trans (sum_le_sum (s:=univ) (fun z _=>rhs z))
    rw [sum_add_distrib,←mul_sum,B,show (∑ z:I,(r z:ℝ))=K-1 by linarith only [R]] at sums
    change (K-2)^2≤_ at sums
    have kl:20≤K:=by dsimp only [K];exact_mod_cast big
    nlinarith only [sums,kl]
  obtain ⟨s,hs⟩:=high
  refine ⟨s,fun z=>?_⟩
  rw [eq];by_cases same:z=s
  · simp [same,hs]
  have e:=sum_erase_add univ r (mem_univ s)
  have zle:=single_le_sum (s:=univ.erase s) (fun j _=>Nat.zero_le (r j)) (mem_erase.mpr ⟨same,mem_univ z⟩)
  simp only [if_neg same];omega

#print axioms single_quintuple_surplus
end Green33TopOrders
