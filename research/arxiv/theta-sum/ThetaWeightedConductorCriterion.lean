import ThetaConductorFibers
import ThetaFullVarianceTail

/-! An exact summability test for any nonnegative weighting of the theta spectrum by conductor. -/
namespace Arxiv.«2501.03234».ThetaWeightedConductorCriterion
open Finset Filter ThetaSpectralVariance ThetaConductorFibers
noncomputable section

def weight (q : ℕ) : ℝ := if Odd q ∧ 1<q then ((q:ℝ)^2)⁻¹ else 0

theorem comparison : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q, c*weight q ≤ mass q ∧ mass q ≤ C*weight q := by
  obtain ⟨c,C,hc,hC,H⟩ := ThetaAllConductorEnergy.original
  refine ⟨c,C,hc,hC,fun q => ?_⟩
  rw [ThetaConductorFibers.measure,weight]
  split
  next h => simpa only [div_eq_mul_inv] using H q h.1 h.2
  next => simp

private abbrev F (q : ℕ) := Mode.modulus ⁻¹' ({q}:Set ℕ)

private instance (q : ℕ) : Finite (F q) := by
  let e : F q → ThetaFullVarianceTail.through q := fun u =>
    ⟨u.val,(ThetaFullVarianceTail.mem_through _ _).mpr (le_of_eq u.prop)⟩
  exact Finite.of_injective e (fun _ _ h => Subtype.ext (congrArg (fun x : ThetaFullVarianceTail.through q => x.val) h))

theorem grouping (a : ℕ → ℝ) (ha : ∀ q,0 ≤ a q) :
    Summable (fun u : Mode => a u.modulus*u.mass) ↔ Summable (fun q => a q*mass q) := by
  have sides := summable_partition (s:=F) (f:=fun u : Mode => a u.modulus*u.mass)
    (fun u => mul_nonneg (ha _) (sq_nonneg _)) (fun u => ⟨u.modulus,rfl,fun _ h => h.symm⟩)
  have he (q : ℕ) : (∑' u : F q,a u.val.modulus*u.val.mass)=a q*mass q := by
    rw [←fiber q,←tsum_mul_left]
    exact tsum_congr (fun u => congrArg (fun x => a x*u.val.mass) u.prop)
  have hF : ∀ q,Summable (fun u : F q => a u.val.modulus*u.val.mass) := fun _ => Summable.of_finite
  simpa only [he,hF,forall_const,true_and] using sides

theorem original (a : ℕ → ℝ) (ha : ∀ q,0 ≤ a q) :
    Summable (fun u : Mode => a u.modulus*u.mass) ↔ Summable (fun q => a q*weight q) := by
  rw [grouping a ha]
  obtain ⟨c,C,hc,hC,H⟩ := comparison
  have w0 (q : ℕ) : 0 ≤ weight q := by unfold weight;split <;> positivity
  have m0 (q : ℕ) : 0 ≤ mass q := sum_nonneg (fun u _ => sq_nonneg _)
  constructor
  · intro h
    have major := h.mul_left c⁻¹
    apply Summable.of_nonneg_of_le (fun q => mul_nonneg (ha q) (w0 q)) _ major
    intro q
    calc a q*weight q ≤ a q*(c⁻¹*mass q) := by
           apply mul_le_mul_of_nonneg_left _ (ha q)
           rw [←div_eq_inv_mul,le_div_iff₀ hc,mul_comm];exact (H q).1
         _ = _ := by ring
  · intro h
    have major := h.mul_left C
    apply Summable.of_nonneg_of_le (fun q => mul_nonneg (ha q) (m0 q)) _ major
    intro q
    calc a q*mass q ≤ a q*(C*weight q) := mul_le_mul_of_nonneg_left (H q).2 (ha q)
         _ = _ := by ring

theorem sums : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℕ → ℝ, (∀ q,0 ≤ a q) →
    Summable (fun q => a q*weight q) →
      c*(∑' q,a q*weight q) ≤ ∑' u : Mode,a u.modulus*u.mass ∧
      (∑' u : Mode,a u.modulus*u.mass) ≤ C*(∑' q,a q*weight q) := by
  obtain ⟨c,C,hc,hC,H⟩ := comparison
  refine ⟨c,C,hc,hC,?_⟩
  intro a ha hw
  have hs := (original a ha).mpr hw
  have hm := (grouping a ha).mp hs
  have eq (q : ℕ) : (∑' u : F q,a u.val.modulus*u.val.mass)=a q*mass q := by
    rw [←fiber q,←tsum_mul_left]
    exact tsum_congr (fun u => congrArg (fun x => a x*u.val.mass) u.prop)
  have E := (hs.hasSum.tsum_fiberwise Mode.modulus).tsum_eq
  change (∑' q,∑' u : F q,a u.val.modulus*u.val.mass)=_ at E
  simp only [eq] at E
  rw [←E,←tsum_mul_left,←tsum_mul_left]
  constructor
  · apply (hw.mul_left c).tsum_le_tsum _ hm
    intro q
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (H q).1 (ha q)
  · apply hm.tsum_le_tsum _ (hw.mul_left C)
    intro q
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (H q).2 (ha q)

#print axioms sums
#print axioms comparison
#print axioms grouping
#print axioms original
end
end Arxiv.«2501.03234».ThetaWeightedConductorCriterion
