import Erdos722RelabellingProbability

/-! At block size twice the rank, the relabelling mean stays within O(1/v) of its limiting rate. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv
noncomputable section

def criticalRate (t : ℕ) : ℝ := 1/((2*t).choose t:ℝ)

private theorem shift_choose (n s a v : ℕ) (h : n+a≤v) :
    (n+a).choose (s+1) ≤ n.choose (s+1)+a*(v-1).choose s := by
  induction a with
  | zero => simp
  | succ a ih =>
    have last := Nat.choose_le_choose s (show n+a≤v-1 by omega)
    have prev := ih (by omega)
    rw [Nat.add_succ,Nat.choose_succ_succ,Nat.succ_mul]
    simp only [Nat.succ_eq_add_one]
    omega

theorem separated_chooseBound {v t : ℕ} (ht : 0<t) (fits : 2*t≤v) :
    v*(v.choose t)≤v*((v-t).choose t)+t^2*(v.choose t) := by
  have vt : v-t+t=v := by omega
  have ts : t-1+1=t := by omega
  have vs : v-1+1=v := by omega
  have b := shift_choose (v-t) (t-1) t v (by omega)
  rw [vt,ts] at b
  have eq := Nat.add_one_mul_choose_eq (v-1) (t-1)
  rw [vs,ts] at eq
  calc
    _ ≤ v*((v-t).choose t+t*(v-1).choose (t-1)) := Nat.mul_le_mul_left v b
    _ = v*((v-t).choose t)+t*(v*(v-1).choose (t-1)) := by ring
    _ = _ := by rw [eq]; ring

theorem critical_rate_half {t : ℕ} (ht : 0<t) : 0<criticalRate t ∧ criticalRate t≤1/2 := by
  have b : 2≤(2*t).choose t := by
    have h := Nat.choose_le_choose t (show t+1≤2*t by omega)
    have e : (t+1).choose t=t+1 := by simp
    omega
  have br : (2:ℝ)≤(2*t).choose t := by exact_mod_cast b
  unfold criticalRate
  constructor
  · exact one_div_pos.mpr (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) br

theorem critical_mean_ratio {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) (fits : 2*t≤v) :
    overlapMean (2*t) D T*((v-t).choose t:ℝ)=criticalRate t*(v.choose t:ℝ) := by
  have count (H : Finset (Finset (Fin v))) (h : H.IsBlockDesign t (2*t)) :
      ((2*t).choose t:ℝ)*H.card=(v.choose t:ℝ) := by
    exact_mod_cast (show (2*t).choose t*H.card=v.choose t by
      simpa using IntegralDesign.flag_count h ∅ (by simp))
  have prod : (v.choose (2*t):ℝ)*(2*t).choose t=(v.choose t:ℝ)*(v-t).choose t := by
    exact_mod_cast (show v.choose (2*t)*(2*t).choose t=v.choose t*(v-t).choose t by
      simpa [show 2*t-t=t by omega] using Nat.choose_mul (n:=v) (show t≤2*t by omega))
  have q : ((2*t).choose t:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have k : (v.choose (2*t):ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos fits).ne'
  have n : (v.choose t:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  unfold overlapMean criticalRate
  field_simp
  apply mul_left_cancel₀ n
  linear_combination -(D.card:ℝ)*T.card*((2*t).choose t:ℝ)*prod + (v.choose (2*t):ℝ)*(v.choose t:ℝ)*count D d + (v.choose (2*t):ℝ)*D.card*((2*t).choose t:ℝ)*count T e

#print axioms criticalRate
#print axioms separated_chooseBound
#print axioms critical_rate_half
#print axioms critical_mean_ratio
end
end Erdos722.PoissonOverlap