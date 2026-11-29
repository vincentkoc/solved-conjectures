import Green53MedianBlockingRate

/-! # The first quotient dimension with positive exponential growth -/

open scoped Pointwise

open Finset Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical

theorem large_phase (K : ℕ) : ∃ d : ℕ,1<loss_rate K d := by
  let d := K+2
  let M : ℝ := 2^d
  have grow : K+1<2^d := (by omega : K+1≤d).trans_lt (Nat.lt_two_pow_self (n:=d))
  have large : (K:ℝ)+1<M := by dsimp [M]; exact_mod_cast grow
  have pos : 0<M := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have one : 1/M≤1 := (div_le_one pos).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) K])
  have prod := product_floor (univ : Finset (Fin K)) (fun _ => 1/M)
    (fun _ _ => by positivity) (fun _ _ => one)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,prod_const] at prod
  refine ⟨d,?_⟩
  have id : ((M-1)/M)=1-1/M := by field_simp
  change 1<M*((M-1)/M)^K
  rw [id]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left prod pos.le)
  have eqn : M*(1-(K:ℝ)*(1/M))=M-K := by field_simp
  linarith

theorem phase_ne_one {K d : ℕ} (many : 2≤K) (pos : 1≤d) : loss_rate K d≠1 := by
  obtain ⟨j,rfl⟩ : ∃ j,K=j+2 := ⟨K-2,by omega⟩
  obtain ⟨e,rfl⟩ : ∃ e,d=e+1 := ⟨d-1,by omega⟩
  let M : ℕ := 2^(e+1)
  have posM : 0<M := Nat.two_pow_pos _
  have realM : (0:ℝ)<M := by exact_mod_cast posM
  have even : M%2=0 := by simp [M,pow_succ]
  have odd : (M-1)%2=1 := by omega
  intro eqn
  have E : (M:ℝ)*(((M:ℝ)-1)/M)^(j+2)=1 := by simpa only [M,Nat.cast_pow,Nat.cast_ofNat,loss_rate] using eqn
  rw [div_pow,←mul_div_assoc,div_eq_iff (pow_ne_zero _ realM.ne'),one_mul] at E
  have castSub : ((M-1:ℕ):ℝ)=(M:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [←castSub] at E
  have E' : M*(M-1)^(j+2)=M^(j+2) := by exact_mod_cast E
  have cancel : (M-1)^(j+2)=M^(j+1) := Nat.eq_of_mul_eq_mul_left posM (by rwa [←pow_succ'] at *)
  have a : (M-1)^(j+2)%2=1 := by rw [Nat.pow_mod,odd]; simp
  have b : M^(j+1)%2=0 := by rw [pow_succ,Nat.mul_mod,even]; simp
  omega

noncomputable def cutoff (K : ℕ) := Nat.find (large_phase K)

theorem cutoff_phase {K : ℕ} (many : 2≤K) :
    2≤cutoff K ∧ loss_rate K (cutoff K-1)<1 ∧ 1<loss_rate K (cutoff K) := by
  have hi := Nat.find_spec (large_phase K)
  change 1<loss_rate K (cutoff K) at hi
  have low : 2≤cutoff K := by
    by_contra! h
    have cases : cutoff K=0 ∨ cutoff K=1 := by omega
    rcases cases with eqn|eqn
    · rw [eqn] at hi; norm_num [loss_rate,Nat.ne_of_gt (by omega : 0<K)] at hi
    · rw [eqn] at hi
      have decay := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) many
      norm_num [loss_rate] at hi
      norm_num at decay
      linarith
  have prev := Nat.find_min (large_phase K) (m:=cutoff K-1) (by change cutoff K-1<cutoff K; omega)
  exact ⟨low,lt_of_le_of_ne (le_of_not_gt prev) (phase_ne_one many (by omega)),hi⟩

theorem cutoff_one : cutoff 1=2 := by
  apply le_antisymm
  · exact Nat.find_min' (large_phase 1) (by norm_num [loss_rate] : 1<loss_rate 1 2)
  · have pos := Nat.find_spec (large_phase 1)
    change 1<loss_rate 1 (cutoff 1) at pos
    by_contra! h
    rcases (show cutoff 1=0 ∨ cutoff 1=1 by omega) with c|c <;> rw [c] at pos <;> norm_num [loss_rate] at pos

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.large_phase
#print axioms Green53MedianQuotientThreshold.phase_ne_one
#print axioms Green53MedianQuotientThreshold.cutoff
#print axioms Green53MedianQuotientThreshold.cutoff_phase
#print axioms Green53MedianQuotientThreshold.cutoff_one
