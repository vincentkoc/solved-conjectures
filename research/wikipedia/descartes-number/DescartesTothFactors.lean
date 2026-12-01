import DescartesOptimizedDensity

/-! The two density questions for the odd factors in Tóth's computational test. -/

set_option pp.fullNames true

open Finset Filter Real
open scoped ArithmeticFunction.sigma Topology
open Grimm.SmoothIntervals (scale scale_atTop)
namespace DescartesNumber.SpoofDensity

noncomputable def tothFactors (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun m => Odd m ∧ ∃ w : ℕ, 0<w ∧
    2*(m:ℚ)/(σ 1 m)-1=1/(w:ℚ)

theorem toth_test {m : ℕ} (mp : 0 < m) : Passes m ↔
    ∃ w : ℕ, 0<w ∧ 2*(m:ℚ)/(σ 1 m)-1=1/(w:ℚ) := by
  have sp : (σ 1 m:ℚ)≠0 := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 m mp.ne').ne'
  constructor
  · rintro ⟨w,wp,eq⟩
    refine ⟨w,wp,?_⟩
    have wq : (w:ℚ)≠0 := by exact_mod_cast wp.ne'
    have eq' : (σ 1 m:ℚ)*((w:ℚ)+1)=2*(m:ℚ)*w := by exact_mod_cast eq
    field_simp [sp,wq]
    linarith only [eq']
  · rintro ⟨w,wp,eq⟩
    refine ⟨w,wp,?_⟩
    have wq : (w:ℚ)≠0 := by exact_mod_cast wp.ne'
    field_simp [sp,wq] at eq
    exact_mod_cast (show (σ 1 m:ℚ)*((w:ℚ)+1)=2*(m:ℚ)*w by linarith only [eq])

theorem toth_count {c : ℝ} (hc : c<sqrt (1/2)) :
    ∀ᶠ X : ℕ in atTop, ((tothFactors X).card:ℝ) ≤ X*exp (-c*scale (log X)) := by
  classical
  filter_upwards [root_count hc] with X h
  have sub : tothFactors X ⊆ rootPopulation 1 X := by
    intro m hm
    obtain ⟨iv,_,w,hp,eq⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨iv,by simpa using (toth_test (mem_Icc.mp iv).1).mpr ⟨w,hp,eq⟩⟩
  exact (show ((tothFactors X).card:ℝ) ≤ (rootPopulation 1 X).card by exact_mod_cast card_le_card sub).trans
    (h 1 (Or.inl rfl))

theorem toth_density : Tendsto (fun X : ℕ => ((tothFactors X).card:ℝ)/X) atTop (𝓝 0) := by
  have p : (1/2:ℝ)<sqrt (1/2) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hh := scale_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have tiny := tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : -(1/2:ℝ)<0)).mpr hh)
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ tiny
  filter_upwards [toth_count p,eventually_ge_atTop 1] with X h hx
  change ((tothFactors X).card:ℝ)/X ≤ exp (-(1/2)*scale (log X))
  exact (div_le_iff₀ (by exact_mod_cast hx : (0:ℝ)<X)).mpr (by simpa only [mul_comm (exp _)] using h)

theorem toth_schnirelmann :
    sInf {s : ℝ | ∃ X : ℕ, 0<X ∧ s=((tothFactors X).card:ℝ)/X}=0 := by
  let S := {s : ℝ | ∃ X : ℕ, 0<X ∧ s=((tothFactors X).card:ℝ)/X}
  have lower : ∀ s ∈ S, 0 ≤ s := by rintro _ ⟨X,_,rfl⟩;positivity
  change sInf S=0
  apply le_antisymm
  · exact ge_of_tendsto toth_density ((eventually_ge_atTop (1:ℕ)).mono fun n hn =>
      csInf_le ⟨0,lower⟩ ⟨n,hn,rfl⟩)
  · exact le_csInf ⟨_,1,by decide,rfl⟩ lower

#print axioms DescartesNumber.SpoofDensity.toth_test
#print axioms DescartesNumber.SpoofDensity.toth_count
#print axioms DescartesNumber.SpoofDensity.toth_density
#print axioms DescartesNumber.SpoofDensity.toth_schnirelmann
end DescartesNumber.SpoofDensity
