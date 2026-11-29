import Erdos722PoissonOverlapRecurrence

/-! Normalization transfers the error for an unnormalized recurrence solution to the probability masses. -/
namespace Erdos722.PoissonOverlap
open Finset Filter Topology
noncomputable section

theorem normalize_error {q p : ℕ → ℝ} (hq : HasSum q 1) (hp : HasSum p 1)
    (qn : ∀ n, 0≤q n) (pn : ∀ n, 0≤p n) (c : ℝ) :
    (∑' n, |q n-p n|) ≤ 2*∑' n, |q n-c*p n| := by
  have hab (u : ℝ) : Summable (fun n => |q n-u*p n|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (hq.summable.add (hp.summable.mul_left |u|))
    intro n
    simpa only [abs_mul,abs_of_nonneg (qn n),abs_of_nonneg (pn n)] using abs_sub (q n) (u*p n)
  have sumErr : HasSum (fun n => q n-c*p n) (1-c) := by simpa using hq.sub (hp.mul_left c)
  have mass : |c-1|≤∑' n,|q n-c*p n| := by
    rw [abs_sub_comm c 1,←sumErr.tsum_eq]
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f:=fun n => q n-c*p n) (by simpa only [Real.norm_eq_abs] using hab c))
  have upper (n : ℕ) : |q n-p n|≤|q n-c*p n|+|c-1| * p n := by
    calc
      _ = |(q n-c*p n)+(c-1)*p n| := by ring_nf
      _ ≤ _ := by simpa only [abs_mul,abs_of_nonneg (pn n)] using abs_add_le (q n-c*p n) ((c-1)*p n)
  have one : Summable (fun n => |q n-p n|) := by simpa using hab 1
  have tot := one.tsum_le_tsum upper ((hab c).add (hp.summable.mul_left |c-1|))
  rw [(hab c).tsum_add (hp.summable.mul_left |c-1|),tsum_mul_left,hp.tsum_eq,mul_one] at tot
  linarith only [tot,mass]

#print axioms normalize_error
end
end Erdos722.PoissonOverlap
