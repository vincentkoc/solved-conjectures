import Erdos722SteinerGaussianTails

/-! # Summable bounds for triples outside the finite cube -/

namespace Erdos722.SlopeLimit
open Finset Real
noncomputable section

abbrev Triple := ℕ × ℕ × ℕ

def corners (m : ℕ) : Finset Triple := range m ×ˢ (range m ×ˢ range m)

def boxWeight (e m : ℕ) (z : Triple) :=
  if z∈corners m then summand e z.1 z.2.1 z.2.2 else 0

def tailWeight (z : Triple) :=
  64*(large z.1*(geo z.2.1*geo z.2.2)+geo z.1*(large z.2.1*geo z.2.2)+geo z.1*(geo z.2.1*large z.2.2))

theorem large_nonneg (i : ℕ) : 0≤large i := by
  unfold large
  split <;> positivity

theorem geo_nonneg (i : ℕ) : 0≤geo i := by unfold geo;positivity

theorem box_le (e m : ℕ) (z : Triple) : boxWeight e m z≤summand e z.1 z.2.1 z.2.2 := by
  unfold boxWeight
  split
  · rfl
  · exact limitWeight_nonneg _ _

theorem summand_cover (e : ℕ) (z : Triple) :
    summand e z.1 z.2.1 z.2.2≤boxWeight e 10 z+tailWeight z := by
  obtain ⟨u,v,w⟩ := z
  have pn (i : ℕ) : 0≤gaussWeight i := (powTwo_pos _).le
  have p1 := large_nonneg u
  have p2 := large_nonneg v
  have p3 := large_nonneg w
  have g1 := geo_nonneg u
  have g2 := geo_nonneg v
  have g3 := geo_nonneg w
  by_cases all : (u,v,w)∈corners 10
  · simp only [boxWeight,all,if_true,tailWeight,le_add_iff_nonneg_right]
    positivity
  rw [boxWeight,if_neg all,zero_add]
  apply (summand_gaussian ..).trans
  unfold tailWeight
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have bad : 10≤u ∨ 10≤v ∨ 10≤w := by
    simp [corners] at all
    omega
  rcases bad with big|big|big
  · calc gaussWeight u*(gaussWeight v*gaussWeight w) ≤ large u*(geo v*geo w) := by
           gcongr <;> first | exact mul_nonneg (pn _) (pn _) | positivity | exact pn _ | exact gauss_le_geo _ | exact gauss_le_large big
         _ ≤ _ := by linarith only [mul_nonneg g1 (mul_nonneg p2 g3),mul_nonneg g1 (mul_nonneg g2 p3)]
  · calc gaussWeight u*(gaussWeight v*gaussWeight w) ≤ geo u*(large v*geo w) := by
           gcongr <;> first | exact mul_nonneg (pn _) (pn _) | positivity | exact pn _ | exact gauss_le_geo _ | exact gauss_le_large big
         _ ≤ _ := by linarith only [mul_nonneg g1 (mul_nonneg g2 p3),mul_nonneg p1 (mul_nonneg g2 g3)]
  · calc gaussWeight u*(gaussWeight v*gaussWeight w) ≤ geo u*(geo v*large w) := by
           gcongr <;> first | exact mul_nonneg (pn _) (pn _) | positivity | exact pn _ | exact gauss_le_geo _ | exact gauss_le_large big
         _ ≤ _ := by linarith only [mul_nonneg g1 (mul_nonneg p2 g3),mul_nonneg p1 (mul_nonneg g2 g3)]

#print axioms summand_cover
end
end Erdos722.SlopeLimit