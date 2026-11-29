import Green51ExtremalCircuitWitness

/-! # Integer intervals for a near-extremal circuit direction count -/

open scoped Pointwise

open Finset Green51UnevenAddresses
namespace Green51CorrectionDistribution

theorem real_phase_window {B g b Q u X : ℝ}
    (xb : X≤2*B) (bg : B≤g) (ratio : g≤2*B) (pos : 0<B) (qpos : 0<Q)
    (expo : 0≤u) (reserve : 10*u≤B)
    (small : B*|g*b-Q|≤5*Q*u) :
    0<b ∧ X*b≤4*Q ∧ |g*b-Q|≤20*b*u := by
  have gpos := pos.trans_le bg
  have cap := mul_le_mul_of_nonneg_right reserve qpos.le
  have half : |g*b-Q|≤Q/2 := by
    apply le_of_mul_le_mul_left (a:=B) _ pos
    linarith only [cap,small]
  obtain ⟨lo,hi⟩ := abs_le.mp half
  have p : 0<b := by
    by_contra! hb
    have non := mul_nonpos_of_nonneg_of_nonpos gpos.le hb
    linarith
  have t := mul_le_mul_of_nonneg_right xb p.le
  have r := mul_le_mul_of_nonneg_right bg p.le
  have gu := mul_le_mul_of_nonneg_right ratio p.le
  have aa : Q≤4*(B*b) := by linarith only [lo,gu]
  have l := mul_le_mul_of_nonneg_right aa expo
  refine ⟨p,by linarith only [hi,t,r,qpos],?_⟩
  apply le_of_mul_le_mul_left (a:=B) _ pos
  nlinarith only [small,l]

theorem dimension_window {n X T : ℕ} (window : X≤n) (reserve : 16*(T+1)≤X)
    (bad : 2*(n+1-T)*value n 1≤2^n) :
    ∃ t b : ℕ, t≤T ∧ b∈Icc 1 (4*2^t/X) ∧
      n∈Icc (t+2^t/b-(20*(T-t)+2)) (t+2^t/b+(20*(T-t)+2)) := by
  let B := n+1-T
  have bp : 0<B := by dsimp [B];omega
  obtain ⟨g,t,b,dims,rank,small⟩ := one_load bp bad
  have nt : t≤T := by dsimp [B] at rank;omega
  let u := T-t
  have growth : g=B+u := by dsimp [u,B];omega
  have res : 10*u≤B := by dsimp [u,B];omega
  have hXB : X≤2*B := by dsimp [B];omega
  have gB : g≤2*B := by omega
  have uR : (g:ℝ)-B=u := by
    have v : (g:ℝ)=B+u := by exact_mod_cast growth
    linarith only [v]
  rw [uR] at small
  have p := real_phase_window (X:=(X:ℝ)) (B:=(B:ℝ)) (g:=(g:ℝ)) (u:=(u:ℝ)) (b:=(b:ℝ)) (Q:=(2:ℝ)^t)
    (by exact_mod_cast hXB) (by exact_mod_cast rank) (by exact_mod_cast gB)
    (by exact_mod_cast bp) (by positivity) (Nat.cast_nonneg u) (by exact_mod_cast res) small
  have bpos : 0<b := by exact_mod_cast p.1
  have xp : 0<X := by omega
  have bq : b*X≤4*2^t := by rw [Nat.mul_comm];exact_mod_cast p.2.1
  have left : (2:ℝ)^t≤(g:ℝ)*b+20*b*u := by linarith only [(abs_le.mp p.2.2).1]
  have right : (g:ℝ)*b≤(2:ℝ)^t+20*b*u := by linarith only [(abs_le.mp p.2.2).2]
  have low : 2^t≤g*b+20*b*u := by exact_mod_cast left
  have high : g*b≤2^t+20*b*u := by exact_mod_cast right
  have down : 2^t/b≤g+20*u := by
    have k : 2^t≤(g+20*u)*b := by nlinarith only [low]
    exact (Nat.div_le_div_right (c:=b) k).trans (by simp [bpos])
  have up : g≤2^t/b+20*u+1 := by
    have modl := Nat.div_add_mod (2^t) b
    have rm := Nat.mod_lt (2^t) bpos
    by_contra! out
    have a := Nat.mul_le_mul_right b (show 2^t/b+20*u+2≤g by omega)
    nlinarith only [a,modl,rm,high]
  refine ⟨t,b,nt,mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le xp).2 bq⟩,mem_Icc.mpr ?_⟩
  dsimp [u] at down up
  omega

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.real_phase_window
#print axioms Green51CorrectionDistribution.dimension_window
