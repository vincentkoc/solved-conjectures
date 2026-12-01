import Green51ErasureZeroProbability
import Green51TraceHammingBallMass
import Green51ShearDistanceCounts

/-! # Two-sided finite probability bounds for correction under erasures -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions Green51LabelledCoverPaths
open scoped Classical BigOperators

namespace Green51ShearErasureCodes

noncomputable def rationalMass (t d : ℕ) : ℚ := ((∑ k∈range (d+1),t.choose k:ℕ):ℚ)/2^t

theorem mass_cast (t d : ℕ) : (rationalMass t d:ℝ)=mass t d := by
  rw [rationalMass,binomial_mass]
  push_cast
  rfl

theorem mass_positive (t d : ℕ) : 0<rationalMass t d := by
  have a := single_le_sum (fun j (_ : j∈range (d+1)) => Nat.zero_le (t.choose j))
    (mem_range.mpr (show 0<d+1 by omega))
  have b : 0<∑ k∈range (d+1),t.choose k := (by simp : 0<t.choose 0).trans_le a
  unfold rationalMass
  positivity

noncomputable def meanLow (s t d : ℕ) : ℝ := ((2^s-1:ℕ):ℝ)*mass t d

theorem distance_bounds (s t d : ℕ) (pos : 0<s) :
    let p := event_mean (fun M : Fin t → Fin s → F => codeDistanceAbove M d)
    let μ := meanLow s t d
    1-μ≤p ∧ p*(μ+1-mass t d)≤1-mass t d := by
  classical
  let w := fun M : Fin t → Fin s → F => smallCount M d
  let μ : ℚ := ((forms s).card:ℚ)*rationalMass t d
  have realμ : (μ:ℝ)=meanLow s t d := by simp [μ,meanLow,forms_size,mass_cast]
  have positive : 0<μ := by
    have h : 0<(forms s).card := by rw [forms_size];have := Nat.one_lt_two_pow (n:=s) pos.ne';omega
    exact mul_pos (by exact_mod_cast h) (mass_positive t d)
  have ⟨one,two⟩ := moments (t:=t) d (forms s) (fun φ h => (forms_mem φ).mp h)
  have first : finite_mean (fun M => (w M:ℝ))=(μ:ℝ) := by
    simpa only [w,smallCount_cast,μ,Rat.cast_mul,Rat.cast_natCast,mass_cast] using one
  have second : finite_mean (fun M => (w M:ℝ)^2)=(μ:ℝ)*((μ:ℝ)+1-(rationalMass t d:ℝ)) := by
    simp only [w,smallCount_cast,μ,Rat.cast_mul,Rat.cast_natCast,mass_cast,two]
    ring
  have bounds := zero_event_bounds w positive first second
  dsimp only at bounds ⊢
  have event : (fun M => w M=0)=(fun M => codeDistanceAbove M d) := funext fun M => propext (zero_count M d)
  simpa only [event,realμ,mass_cast] using bounds

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.rationalMass
#print axioms Green51ShearErasureCodes.mass_cast
#print axioms Green51ShearErasureCodes.mass_positive
#print axioms Green51ShearErasureCodes.meanLow
#print axioms Green51ShearErasureCodes.distance_bounds
