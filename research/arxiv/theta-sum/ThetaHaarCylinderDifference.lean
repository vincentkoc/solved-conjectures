import ThetaConditionalHaar

/-! Simultaneous subtraction of a finite periodic model from the original prime and Haar representatives. -/
namespace Arxiv.«2501.03234».ThetaHaarCylinderDifference
open Filter MeasureTheory ThetaConditionalHaar ThetaNaturalPrimeMeans ThetaProfiniteUnits ThetaPrimeLaw
open ThetaCharacterPrimeMeans ThetaPeriodMeans ThetaLocalIntervalTests ThetaConditionalRows
open scoped Topology
noncomputable section

theorem represents {f : ℕ → ℝ} {F : G →₁[haar] ℝ} (hF : Represents f F)
    (T : ℕ) {g : ℕ → ℝ} (hg : OnMod T.factorial g) :
    ∃ Y : G →₁[haar] ℝ,Represents (fun p => f p-g p) Y ∧
      (fun x => Y x)=ᵐ[haar](fun x => F x-cylinder T g x) := by
  have hi := (L1.integrable_coeFn F).sub ((continuous_cylinder T g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let Y := hi.toL1 _
  refine ⟨Y,?_,hi.coeFn_toL1⟩
  intro ε he
  obtain ⟨n,a,ha,hh,hn⟩ := hF ε he
  let U := max n T
  have aU := onMod_lift (Nat.factorial_dvd_factorial (le_max_left n T)) ha
  have gU := onMod_lift (Nat.factorial_dvd_factorial (le_max_right n T)) hg
  let b := fun p => a p-g p
  have eq (x : G) : cylinder U b x=cylinder n a x-cylinder T g x := by
    rw [cylinder_lift (le_max_left n T) ha,cylinder_lift (le_max_right n T) hg];rfl
  refine ⟨U,b,fun p => congrArg₂ (·-·) (aU p) (gU p),?_,?_⟩
  · simpa only [b,sub_sub_sub_cancel_right] using hh
  · apply le_trans (le_of_eq ?_) hn
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toL1] with x hx
    change |Y x-cylinder U b x|=_
    rw [show Y x=F x-cylinder T g x from hx,eq,sub_sub_sub_cancel_right]

#print axioms represents
end
end Arxiv.«2501.03234».ThetaHaarCylinderDifference
