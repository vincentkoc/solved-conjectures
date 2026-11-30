import Green39TemplateLossProfile

/-! # The contribution of shifts far from preserving the centre template -/

open Finset Real Green39SplitAvoidance Green39TemplateLossProfile
open scoped Pointwise

namespace Green39RemoteDifferenceBound

noncomputable def remainder (n k j L : ℕ) : ℝ :=
  exp (-(L:ℝ)*(k-j:ℕ)/(n-j:ℕ))*(1+2*((n-j:ℕ):ℝ)/((j:ℝ)+1)) +
  exp (-(L:ℝ)*j/n)*(1+2*((n-k:ℕ):ℝ)/((k-j:ℕ)+1))

theorem sum_bound {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p))
    (fit : 2*T.card≤p) (n k j L : ℕ) (jk : j≤k) (kn : k≤n) (part : j<n)
    (room : T.card≤n-j) :
    (∑ d : ZMod p, (avoid n k (defect T d)-avoid n k T.card)) ≤
      (near T L).card+remainder n k j L := by
  classical
  let U := near T L
  let f := fun u v d => avoid u v (defect T d)-avoid u v T.card
  let a := exp (-(L:ℝ)*(k-j:ℕ)/(n-j:ℕ))
  let b := exp (-(L:ℝ)*j/n)
  have a0 : 0≤a := (exp_pos _).le
  have b0 : 0≤b := (exp_pos _).le
  have pos (u v : ℕ) (d : ZMod p) : 0≤f u v d := sub_nonneg.mpr (anti _ _ (defect_le ..))
  have point (d : ZMod p) :
      f n k d ≤ (if d∈U then 1 else 0)+a*f n j d+b*f (n-j) (k-j) d := by
    by_cases close : d∈U
    · rw [if_pos close]
      have one : f n k d ≤ 1 := (sub_le_self _ (nonneg ..)).trans (le_one ..)
      linarith only [one, mul_nonneg a0 (pos n j d), mul_nonneg b0 (pos (n-j) (k-j) d)]
    · rw [if_neg close, zero_add]
      have gap : L≤defect T d := by simpa [U,near] using close
      exact damped jk kn part room (defect_le ..) gap
  have r1 := excess hp T fit n j (by omega) (by omega)
  have r2 := excess hp T fit (n-j) (k-j) room (by omega)
  rw [show n-j-(k-j)=n-k by omega] at r2
  have count : (∑ d : ZMod p, (if d∈U then (1:ℝ) else 0)) = U.card := by simp
  change (∑ d : ZMod p, f n k d) ≤ U.card+remainder n k j L
  refine (sum_le_sum (fun d _ => point d)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,count,←mul_sum,←mul_sum]
  unfold remainder
  change (U.card:ℝ)+a*(∑ d, f n j d)+b*(∑ d, f (n-j) (k-j) d) ≤
    U.card+(a*(1+2*((n-j:ℕ):ℝ)/((j:ℝ)+1))+b*(1+2*((n-k:ℕ):ℝ)/((k-j:ℕ)+1)))
  have u := mul_le_mul_of_nonneg_left r1 a0
  have v := mul_le_mul_of_nonneg_left r2 b0
  dsimp only [f]
  linarith only [u,v]

#print axioms sum_bound

end Green39RemoteDifferenceBound
