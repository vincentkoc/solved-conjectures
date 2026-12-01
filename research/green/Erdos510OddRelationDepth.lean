import Erdos510GridMomentCertificate
import Erdos510PairedMomentBound

/-! Lower bounds at actual angles when the weighted odd signed relation
count vanishes. The grid size also gives an explicit denominator. -/

open Finset Erdos510CosineGridFrequencies Erdos510GridMomentCertificate Erdos510PairedMomentBound

namespace Erdos510OddRelationDepth

variable {ι : Type*} [Fintype ι]

theorem grid_minimum {M N : ℕ} [NeZero N] (a : ι → ℕ) (w : ι → ℝ)
    (pos : ∀ i,0<a i) (bound : ∀ i,a i ≤ M) (large : M<N) (sumpos : 0<∑ i,w i) :
    ∃ t : ZMod N, wave a w (angle t)<0 ∧ ∀ z : ZMod N,wave a w (angle t)≤wave a w (angle z) := by
  obtain ⟨t,_,least⟩ := exists_min_image (univ : Finset (ZMod N)) (fun z => wave a w (angle z)) univ_nonempty
  refine ⟨t,?_,fun z => least z (mem_univ _)⟩
  by_contra! nonnegative
  have center := grid_moment (N:=N) a w 1 bound (by simpa using large)
  simp only [first a pos w,pow_one,mul_zero] at center
  have positive : 0 < ∑ z : ZMod N,2*wave a w (angle z) := by
    apply sum_pos' (fun z _ => mul_nonneg (by norm_num) (nonnegative.trans (least z (mem_univ _))))
    refine ⟨0,mem_univ _,?_⟩
    simpa [wave,angle] using (mul_pos (by norm_num : (0:ℝ)<2) sumpos)
  linarith

theorem factorial_depth {M N : ℕ} [NeZero N] (a : ι → ℕ) (w : ι → ℝ)
    (pos : ∀ i,0<a i) (bound : ∀ i,a i ≤ M) (hw : ∀ i,0≤w i) (sumpos : 0<∑ i,w i)
    (r : ℕ) (large : (2*r+1)*M<N) (odd : words a w (2*r+1)=0) :
    ∃ t : ZMod N, wave a w (angle t)<0 ∧
      ((2*r).factorial:ℝ)*elementary w r ≤ (-2*wave a w (angle t))^(2*r) := by
  obtain ⟨t,neg,least⟩ := grid_minimum (N:=N) a w pos bound (by nlinarith only [large]) sumpos
  let b := -2*wave a w (angle t)
  have hb : 0<b := by dsimp [b]; linarith
  have h := finite_bound (N:=N) a w pos bound r large b hb.le (fun z => by dsimp [b]; linarith only [least z])
  rw [odd,add_zero,pow_succ,mul_comm (b^(2*r))] at h
  exact ⟨t,neg,(paired_lower a w hw r).trans (le_of_mul_le_mul_left h hb)⟩

theorem factorial_choose (n r : ℕ) :
    ((r+1)*(n+1-r))^r ≤ (2*r).factorial*n.choose r := by
  calc
    _ = (r+1)^r*(n+1-r)^r := mul_pow _ _ _
    _ ≤ (r+1).ascFactorial r * n.descFactorial r :=
      Nat.mul_le_mul (Nat.pow_succ_le_ascFactorial _ _) (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,← Nat.mul_assoc,Nat.mul_comm _ r.factorial,
        Nat.factorial_mul_ascFactorial,two_mul]

theorem sqrt_depth {M N : ℕ} [NeZero N] (a : ι → ℕ) (pos : ∀ i,0<a i)
    (bound : ∀ i,a i ≤ M) (r : ℕ) (hr : 0<r) (nonempty : 0<Fintype.card ι)
    (large : (2*r+1)*M<N) (odd : words a (fun _ => 1) (2*r+1)=0) :
    ∃ t : ZMod N, wave a (fun _ => 1) (angle t) ≤
      -Real.sqrt (((r+1)*(Fintype.card ι+1-r) : ℕ):ℝ)/2 := by
  obtain ⟨t,neg,h⟩ := factorial_depth a (fun _ => 1) pos bound (fun _ => zero_le_one)
    (by simpa using nonempty) r large odd
  rw [elementary_one] at h
  have natbound := factorial_choose (Fintype.card ι) r
  have z : ((((r+1)*(Fintype.card ι+1-r):ℕ):ℝ))^r ≤
      ((2*r).factorial:ℝ)*((Fintype.card ι).choose r:ℝ) := by exact_mod_cast natbound
  have hp := z.trans h
  rw [pow_mul] at hp
  have sqle := le_of_pow_le_pow_left₀ hr.ne' (by positivity : 0 ≤ (-2*wave a (fun _ => 1) (angle t))^2) hp
  have root := (Real.sqrt_le_iff).2 ⟨by linarith only [neg],sqle⟩
  exact ⟨t,by linarith only [root]⟩

end Erdos510OddRelationDepth
