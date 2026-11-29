import ThetaUnitRealRectangles
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Uniform factorial-cylinder approximations to continuous functions on profinite units. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaUniformUnitCylinders
open ThetaProfiniteUnits ThetaPrimeUnitNeighborhoods ThetaUnitRealRectangles ThetaPeriodMeans

theorem oscillation {f : G → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0<ε) :
    ∃ T : ℕ,∀ x y : G,address x T=address y T → |f x-f y|≤ε := by
  classical
  have loc (x : G) : ∃ n : ℕ, cell n x ⊆ f ⁻¹' Metric.ball (f x) (ε/2) := by
    obtain ⟨n,h⟩ := ThetaPrimeUnitNeighborhoods.basis (U:=f ⁻¹' Metric.ball (f x) (ε/2)) (Metric.isOpen_ball.preimage hf) (x:=x) (Metric.mem_ball_self (half_pos he))
    rw [cell_eq] at h
    exact ⟨n,h⟩
  choose n small using loc
  obtain ⟨s,cover⟩ := (isCompact_univ : IsCompact (univ : Set G)).elim_finite_subcover
    (fun x => cell (n x) x) (fun x => cell_open _ _) (fun x _ => mem_iUnion.mpr ⟨x,rfl⟩)
  refine ⟨s.sup n,?_⟩
  intro x y e
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (cover (mem_univ x))
  have hy : y∈cell (n z) z := by
    change address y (n z)=address z (n z)
    change address x (n z)=address z (n z) at hx
    rw [← hx,← compatible x (Finset.le_sup hz),← compatible y (Finset.le_sup hz),e]
  have a := small z hx
  have b := small z hy
  change dist (f x) (f z)<ε/2 at a
  change dist (f y) (f z)<ε/2 at b
  rw [Real.dist_eq] at a b
  have h := abs_sub_le (f x) (f z) (f y)
  rw [abs_sub_comm (f z) (f y)] at h
  linarith

theorem approximate {f : G → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0<ε) :
    ∃ T : ℕ,∃ g : ℕ → ℝ,OnMod T.factorial g ∧ ∀ x,|f x-cylinder T g x|≤ε := by
  classical
  obtain ⟨T,H⟩ := oscillation hf he
  let g (n : ℕ) := if h : ∃ y : G,address y T=n%T.factorial then f h.choose else 0
  refine ⟨T,g,fun n => by simp only [g,Nat.mod_mod],?_⟩
  intro x
  have h : ∃ y : G,address y T=(address x T)%T.factorial := ⟨x,(Nat.mod_eq_of_lt (below x T)).symm⟩
  change |f x-g (address x T)|≤ε
  simp only [g,dif_pos h]
  exact H _ _ ((Nat.mod_eq_of_lt (below x T)).symm.trans h.choose_spec.symm)

#print axioms oscillation
#print axioms approximate
end Arxiv.«2501.03234».ThetaUniformUnitCylinders
