import Green51DimensionPhaseWindows

/-! # A common dyadic numerator for every exceptional dimension -/

open scoped Pointwise

open Finset Green51UnevenAddresses
namespace Green51CorrectionDistribution

def radius (T : ℕ) := 21*(T+1)

theorem common_scale {n X T : ℕ} (large : X≤ n) (reserve : 16*(T+1)≤ X)
    (bad : 2*(n+1-T)*value n 1≤ 2^n) :
    ∃ k∈Icc 1 (4*2^T/X), n≤ 2^T/k+radius T ∧ 2^T/k≤ n+radius T := by
  obtain ⟨t,b,ht,hb,range⟩ := dimension_window large reserve bad
  let F := 2^(T-t)
  have fp : 0< F := by dsimp [F];positivity
  have eq : 2^T=2^t*F := by dsimp [F];rw [←pow_add, Nat.add_sub_of_le ht]
  have bp := (mem_Icc.mp hb).1
  have bq := (Nat.le_div_iff_mul_le (show 0< X by omega)).1 (mem_Icc.mp hb).2
  have kcap := Nat.mul_le_mul_right F bq
  have cut : b*F≤ 4*2^T/X := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    rw [eq]
    nlinarith only [kcap]
  have ident : 2^T/(b*F)=2^t/b := by rw [eq,Nat.mul_div_mul_right _ _ fp]
  obtain ⟨lo,hi⟩ := mem_Icc.mp range
  refine ⟨b*F,mem_Icc.mpr ⟨Nat.mul_pos (by omega) fp,cut⟩,?_⟩
  rw [ident]
  dsimp [radius]
  omega

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.radius
#print axioms Green51CorrectionDistribution.common_scale
