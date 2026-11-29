import ThetaReciprocalCutoff
import ThetaDivisorBudget

/-! Cost of the negative cotangent rows supported on divisors of one integer. -/
namespace Arxiv.«2501.03234».ThetaNegativeDivisorRows
open Finset Real ThetaReciprocalCutoff ThetaCotangentTriangle ThetaDivisorLogMean
noncomputable section

def row (p j : ℕ) : ℝ :=
  2/(p:ℝ)*weight p (2*j+1)*
    ∑ k∈range j,weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ)

theorem total (p : ℕ) : lowerTriangle p=∑ j∈range (p/2),row p j := by
  unfold lowerTriangle row
  rw [mul_sum];apply sum_congr rfl;intro j _;ring

theorem row_le {p j : ℕ} (hj : j<p/2) :
    |row p j|≤2*(p:ℝ)*((1+log (2*(j:ℝ)+1))/(2*(j:ℝ)+1)) := by
  let u := 2*j+1
  have hu : 0<u := by dsimp [u];omega
  have hul : u<p := by dsimp [u];omega
  have hp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hw : 0≤weight p u := (weight_pos hu hul).le
  have H : |∑ k∈range j,weight p (2*k+1)*(reciprocalSign p u (2*k+1):ℝ)|≤(p:ℝ)*harmonic j := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (weight_mass (p:=p) hj.le)
    apply sum_le_sum;intro k hk
    have h := mem_range.mp hk
    rw [abs_mul,abs_of_nonneg (weight_pos (by omega) (by omega)).le]
    unfold reciprocalSign;split_ifs <;> norm_num
  have hh : (harmonic j:ℝ)≤1+log (u:ℝ) := by
    rcases j with _|j
    · norm_num [u,harmonic]
    · apply (harmonic_le_one_add_log _).trans
      apply add_le_add_right
      exact log_le_log (by positivity) (by dsimp [u];push_cast;linarith)
  change abs (2/(p:ℝ)*weight p u*_) ≤ _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by positivity) hw)]
  apply (mul_le_mul_of_nonneg_left H (mul_nonneg (by positivity) hw)).trans
  calc 2/(p:ℝ)*weight p u*(p*harmonic j) ≤ 2/p*(p/u)*(p*(1+log (u:ℝ))) := by
         have hhar : 0≤(harmonic j:ℝ) := by unfold harmonic;positivity
         exact mul_le_mul (mul_le_mul_of_nonneg_left (weight_le hu hul) (by positivity))
           (mul_le_mul_of_nonneg_left hh hp.le) (mul_nonneg hp.le hhar) (by positivity)
       _ = _ := by dsimp [u];push_cast;field_simp

def cost (p m : ℕ) := ∑ j∈(range (p/2)).filter (fun j => 2*j+1∣m),|row p j|

theorem divisor_cost {p m : ℕ} (hm : 0 < m) : cost p m≤2*(p:ℝ)*logMass m := by
  classical
  let f := fun d : ℕ => (1+log (d:ℝ))/d
  let A := (range (p/2)).filter (fun j => 2*j+1∣m)
  have hf (d : ℕ) : 0≤f d := div_nonneg (by linarith only [log_nonneg_nat d]) (by positivity)
  have hmap : A.image (fun j => 2*j+1)⊆m.divisors := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hj).2,hm.ne'⟩
  have he : ∑ j∈A,f (2*j+1)≤logMass m := by
    rw [←sum_image (f:=f) (by intro i _ j _ h;change 2*i+1=2*j+1 at h;omega : Set.InjOn (fun j : ℕ => 2*j+1) A)]
    exact sum_le_sum_of_subset_of_nonneg hmap (fun d _ _ => hf d)
  calc cost p m ≤ ∑ j∈A,2*(p:ℝ)*f (2*j+1) := by
         apply sum_le_sum;intro j hj
         simpa [f] using row_le (j:=j) (p:=p) (mem_range.mp (mem_filter.mp hj).1)
       _ = 2*(p:ℝ)*∑ j∈A,f (2*j+1) := (mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

#print axioms total
#print axioms row_le
#print axioms divisor_cost
end
end Arxiv.«2501.03234».ThetaNegativeDivisorRows
