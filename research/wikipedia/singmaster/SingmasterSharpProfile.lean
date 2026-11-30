import SingmasterExtremalRun

/-! The sharp leading constant and a power saving for the longest exact profile. -/
namespace Singmaster.MultiplicityGaps

open Finset Filter
open scoped Topology

def errorConstant : ℕ := 256*(200^4*256*8+81)

theorem longest_fourth_power {M : ℕ} (hM : 6 ≤ M) :
    (2*M^2-longest M)^4 ≤ errorConstant*M^7 := by
  classical
  let b := ((Ico M (2*M)).filter gapDefect).card
  have count : b^4 ≤ 200^4*256*(2*M)^3 := bad_gap_fourth_power hM (by omega)
  have bumps : (b+3)^4 ≤ 16*(b^4+81) := by
    by_cases hb : 3≤b
    · have h := Nat.pow_le_pow_left (show b+3≤2*b by omega) 4
      nlinarith
    · have h := Nat.pow_le_pow_left (show b+3≤6 by omega) 4
      norm_num at h
      omega
  have scale : 1 ≤ M^3 := (show 1≤M by omega).trans
    (le_self_pow₀ (by omega : 1≤M) (by decide : 3≠0))
  have bd : (b+3)^4 ≤ 16*(200^4*256*8+81)*M^3 := by
    nlinarith
  have loss := longest_loss hM
  change 2*M^2 ≤ longest M+2*M*(b+3) at loss
  calc
    _ ≤ (2*M*(b+3))^4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16*M^4*(b+3)^4 := by ring
    _ ≤ 16*M^4*(16*(200^4*256*8+81)*M^3) := Nat.mul_le_mul_left _ bd
    _ = _ := by unfold errorConstant; ring

theorem sharp_limit : Tendsto (fun M : ℕ => (longest M : ℝ)/(M:ℝ)^2) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((errorConstant:ℝ)/ε^4)
  refine ⟨max N 6,?_⟩
  intro M hM
  have six : 6≤M := (le_max_right N 6).trans hM
  have nm : N≤M := (le_max_left N 6).trans hM
  have mpos : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have scale : (errorConstant:ℝ) < ε^4*M := by
    have a := hN.trans_le (show (N:ℝ) ≤ M by exact_mod_cast nm)
    have h := (div_lt_iff₀ (pow_pos hε 4)).mp a
    linarith
  have up := longest_upper six
  have upR : (longest M:ℝ) ≤ 2*(M:ℝ)^2 := by exact_mod_cast up
  have h := longest_fourth_power six
  have fourth : (2*(M:ℝ)^2-longest M)^4 ≤ (errorConstant:ℝ)*(M:ℝ)^7 := by
    have hh : ((2*M^2-longest M:ℕ):ℝ)^4 ≤ (errorConstant:ℝ)*(M:ℝ)^7 := by exact_mod_cast h
    simpa only [Nat.cast_sub up, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hh
  have tiny : (2*(M:ℝ)^2-longest M)^4 < (ε*M^2)^4 := calc
    _ ≤ _ := fourth
    _ < (ε^4*M)*M^7 := mul_lt_mul_of_pos_right scale (pow_pos mpos 7)
    _ = _ := by ring
  have lin := (pow_lt_pow_iff_left₀ (sub_nonneg.mpr upR) (le_of_lt (mul_pos hε (pow_pos mpos 2)))
    (by decide : 4≠0)).mp tiny
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (pow_pos mpos 2)).mpr upR))]
  have ratio : -((longest M:ℝ)/M^2-2) = (2*M^2-longest M)/M^2 := by field_simp; ring
  rw [ratio]
  exact (div_lt_iff₀ (pow_pos mpos 2)).mpr lin

theorem original_type : (type_of% @Singmaster.singmaster) ↔
    ∃ C : ℕ, ∀ t : ℕ, 1<t → (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard≤C := Iff.rfl

#print axioms Singmaster.MultiplicityGaps.longest_fourth_power
#print axioms Singmaster.MultiplicityGaps.sharp_limit
#print axioms Singmaster.MultiplicityGaps.original_type

end Singmaster.MultiplicityGaps
