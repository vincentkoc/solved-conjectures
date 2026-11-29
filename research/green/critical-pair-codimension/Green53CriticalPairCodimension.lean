import Green53ComplementaryCharts
import Green53AttainedCriticalCodimension

/-! # Positive frequency of exact codimension at the first odd radius above the median -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

noncomputable def critical_floor (K : ℕ) : ℝ :=
  let m := Fintype.card (Cube (K-1))
  (((1/(2:ℝ)^K)^(m+m))^K/(2^K)^K)^2/(4^K*Fintype.card (Submodule F (Cube K)))

theorem critical_floor_pos (K : ℕ) : 0<critical_floor K := by
  unfold critical_floor
  positivity

theorem attained_fraction {K : ℕ} (three : 3≤K) {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ n : ℕ in atTop,n%2=1 →
      critical_floor K-ε ≤ mass (fun b : Fin K→Frame n => ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
        2*T.card<2^(n/4) → radius_dimension b c ((n+1)/2) T=n-K) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
  obtain ⟨S,w,g,bal,half,zero,away,inside,onto⟩ := complementary_charts three
  let m := Fintype.card (Cube (k+1-1))
  have exc := (tendsto_order.mp (combined_failure (k:=k))).2 ε pos
  filter_upwards [exc,eventually_ge_atTop (k+1),eventually_ge_atTop (m+m),
      eventually_ge_atTop (cap_scale (k+1))] with n few large room cap
  intro odd
  have bound := dimension_mass (l:=n-(k+1)) (by omega : n=n-(k+1)+(k+1)) room cap odd S w g bal half zero away inside onto
  change critical_floor (k+1)≤_ at bound
  linarith

theorem positive_frequency (K : ℕ) (three : 3≤K) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n : ℕ in atTop,n%2=1 →
      δ≤ mass (fun b : Fin K→Frame n => ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
        2*T.card<2^(n/4) → radius_dimension b c ((n+1)/2) T=n-K) := by
  have pos := critical_floor_pos K
  refine ⟨critical_floor K/2,by positivity,?_⟩
  filter_upwards [attained_fraction three (half_pos pos)] with n bound
  intro odd
  linarith [bound odd]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.critical_floor
#print axioms Green53CriticalPairCodimension.critical_floor_pos
#print axioms Green53CriticalPairCodimension.attained_fraction
#print axioms Green53CriticalPairCodimension.positive_frequency
