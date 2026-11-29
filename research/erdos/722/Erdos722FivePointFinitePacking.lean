import Erdos722SublineOverlapThreshold

/-! # An explicit packing of five-point Steiner systems on 4,097 points -/
namespace Erdos722.BlockRefinements
open Finset Real Erdos722.RefinementPacking
noncomputable section

private theorem local_loss : 60*log ((92:ℝ)/91)≤log 2 := by
  have p : (0:ℝ)<(92/91:ℝ)^60 := by positivity
  have h : ((92:ℝ)/91)^60≤2 := by norm_num
  have l := log_le_log p h
  simpa only [log_pow,Nat.cast_ofNat] using l

private theorem permutation_cost (n a : ℕ) (hn : n≤2^a) : n.factorial≤2^(a*n) := by
  calc _ ≤ n^n := Nat.factorial_le_pow _
       _ ≤ ((2:ℕ)^a)^n := Nat.pow_le_pow_left hn n
       _ = _ := (pow_mul (2:ℕ) a n).symm

private theorem remove_cost {j a n z h : ℕ} (bound : 2^j≤h*n.factorial) (hn : n≤2^a)
    (budget : j=z+a*n) : 2^z≤h := by
  have whole := bound.trans (Nat.mul_le_mul_left h (permutation_cost n a hn))
  rw [budget,pow_add] at whole
  exact Nat.le_of_mul_le_mul_right whole (pow_pos (by decide : 0<2) _)

/-- Every two of these ordinary S(3,5,4097) designs share less than one tenth of their blocks after any permutation. -/
theorem five_point_finite_packing :
    ∃ F : Finset (Finset (Finset (Fin 4097))),
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card=1145324544) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm (Fin 4097), (H∩relabel g K).card≤114532454) ∧
      2^1350323≤F.card := by
  obtain ⟨M,b,j,frac⟩ := five_point_model 3 (by decide)
  change Model (Fin 4097) 3 5 17 at M
  have three : (4097:ℕ).choose 3=11453245440 := by
    have eq := Nat.descFactorial_eq_factorial_mul_choose 4097 3
    norm_num [Nat.descFactorial_succ,Nat.factorial] at eq
    omega
  change M.master.card*680=(4097:ℕ).choose 3 at j
  rw [three] at j
  have count : M.master.card=16843008 := by omega
  have pos : 0<log (2:ℝ) := log_pos (by norm_num)
  obtain ⟨F,sep,bound⟩ := M.finite_family pos.le (θ:=1/10) (by norm_num) (b ▸ by decide) (by decide)
  have algebra : 1+(exp (log 2)-1)*M.fraction=(92:ℝ)/91 := by
    rw [frac,exp_log (by norm_num : (0:ℝ)<2)];norm_num
  rw [algebra,count,Fintype.card_fin] at bound
  have exponent : (1403584:ℝ)*log 2≤(log 2*(1/10)-log (92/91))*(16843008:ℕ) := by
    push_cast
    linarith only [local_loss]
  have power := (exp_le_exp.mpr exponent).trans bound
  rw [show (1403584:ℝ)=((1403584:ℕ):ℝ) from rfl,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at power
  have N : (2:ℕ)^1403584≤F.card*(4097:ℕ).factorial := by exact_mod_cast power
  refine ⟨F,?_,?_,remove_cost (a:=13) N (by decide) (by decide)⟩
  · intro H hh
    obtain ⟨hD,w,rfl⟩ := sep.1 H hh
    exact ⟨hD,by rw [M.size,count,b]⟩
  · intro H hh K hk ne g
    have h := sep.2 H hh K hk ne g
    rw [b,count] at h
    have hn : ((H∩relabel g K).card:ℝ)<114532455 := by linarith only [h]
    exact Nat.le_of_lt_succ (by exact_mod_cast hn)

#print axioms five_point_finite_packing
end
end Erdos722.BlockRefinements
