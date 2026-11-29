import Erdos478ReflectedCutoff
import Erdos478SuccessorMass

/-! The double-exponential witness count pays an explicit additive cost per missing residue. -/
namespace Erdos478.ReflectedOrbit
open Real Filter
noncomputable section

theorem orbit_count_cost (d : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, 1<X → X≤orbitCeiling n (witnessBudget n d) →
      2*log (log X) ≤ (n:ℝ)*(n+1)*(log ((n:ℝ)*(n+1))+
        (2*log 2-3+4*log 2/d)+2*δ) := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [orbit_log_cost hδ,lim.eventually_ge_atTop (4*log 2/δ)] with n cost large
  intro X hX h
  let f : ℝ := n*(n+1)
  have hf : (n:ℝ)≤f := by dsimp [f]; nlinarith [sq_nonneg (n:ℝ)]
  have constant : 4*log 2≤δ*f := by
    have l := (div_le_iff₀ hδ).mp (large.trans hf)
    linarith only [l]
  have div : ((n*(n+1)/d:ℕ):ℝ)≤f/d := by
    dsimp [f]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_div_le (α:=ℝ) (m:=n*(n+1)) (n:=d))
  have rate := mul_le_mul_of_nonneg_right div (show 0≤4*log 2 by positivity)
  have id : f/d*(4*log 2)=f*(4*log 2/d) := by ring
  rw [id] at rate
  change 76*log (2*(n:ℝ)+4)+4*log (orbitDegree n)≤f*(log f+2*log 2-3+δ) at cost
  change 2*log (log X)≤f*(log f+(2*log 2-3+4*log 2/d)+2*δ)
  nlinarith only [loglog_orbit_cutoff hX h,constant,cost,rate]

theorem successor_count_cost (d : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, 1<X → X≤orbitCeiling (n+1) (witnessBudget (n+1) d) →
      2*log (log X) ≤ (n:ℝ)*(n+1)*(log ((n:ℝ)*(n+1))+
        (2*log 2-3+4*log 2/d+3*δ)) := by
  let c := 2*log 2-3+4*log 2/d
  obtain ⟨N,hN⟩ := eventually_atTop.mp (orbit_count_cost d hδ)
  filter_upwards [eventually_ge_atTop N,successor_mass (c+2*δ) δ hδ] with n hn step
  intro X hX h
  have one := hN (n+1) (by omega) X hX h
  push_cast at one
  have two : ((n:ℝ)+1)*(n+2)*(log (((n:ℝ)+1)*(n+2))+(c+2*δ)) =
      ((n:ℝ)+1)*(n+1+1)*(log (((n:ℝ)+1)*(n+1+1))+c+2*δ) := by ring_nf
  refine (one.trans_eq two.symm).trans (step.trans_eq ?_)
  dsimp [c]
  ring

#print axioms orbit_count_cost
#print axioms successor_count_cost
end
end Erdos478.ReflectedOrbit