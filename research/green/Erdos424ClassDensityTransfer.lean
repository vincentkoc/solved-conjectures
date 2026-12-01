import Erdos424TailInjectionCounts

/-! A linear lower count survives a fixed dilation and a fixed additive loss. -/

namespace Erdos424ClassDensityTransfer

open Filter Erdos424TailInjectionCounts

def linearCount (s : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c*(X:ℝ) ≤ ((below s X).card:ℝ)

theorem rescale {s t : Set ℕ} {K B m : ℕ} (hk : 0 < K) (hm : 0 < m)
    (bound : ∀ X, (below s X).card ≤ B + m*(below t (K*X)).card)
    (h : linearCount s) : linearCount t := by
  obtain ⟨c,hc,hn⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hn
  obtain ⟨D,hD⟩ := exists_nat_gt ((2*(B:ℝ))/c)
  refine ⟨c/(4*(K:ℝ)*m),by positivity,eventually_atTop.2 ⟨K*(N+D+1),?_⟩⟩
  intro Y hY
  let X := Y/K
  have hx : N+D+1 ≤ X := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hY)
  have hxd : (D:ℝ) ≤ X := by exact_mod_cast (show D ≤ X by omega)
  have absorb : 2*(B:ℝ) ≤ c*X := by
    have e := (div_lt_iff₀ hc).mp hD
    nlinarith only [e, mul_le_mul_of_nonneg_left hxd hc.le]
  have hcounts : ((below s X).card:ℝ) ≤ (B:ℝ) + (m:ℝ)*(below t Y).card := by
    exact_mod_cast (bound X).trans (Nat.add_le_add_left (Nat.mul_le_mul_left m
      (monotone t (Nat.mul_div_le Y K))) B)
  have hlocal : c*(X:ℝ) ≤ 2*(m:ℝ)*(below t Y).card := by
    linarith [hN X (by omega)]
  have hround : Y ≤ 2*K*X := by
    have hlt : Y < (X+1)*K := by simpa only [X,mul_comm K] using Nat.lt_mul_div_succ Y hk
    have h1 : X+1 ≤ 2*X := by omega
    exact hlt.le.trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right K h1)
  have hr : (Y:ℝ) ≤ 2*(K:ℝ)*X := by exact_mod_cast hround
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hr hc.le,
    mul_le_mul_of_nonneg_left hlocal (show 0 ≤ 2*(K:ℝ) by positivity)]

theorem lower_of_linear {s : Set ℕ} (h : linearCount s) : 0 < s.lowerDensity := by
  obtain ⟨c,hc,hn⟩ := h
  refine hc.trans_le (Filter.le_liminf_of_le ?_ ?_)
  · exact Filter.isCoboundedUnder_ge_of_le atTop (fun x => Set.partialDensity_le_one s Set.univ x)
  · filter_upwards [hn,eventually_ge_atTop 1] with X hx hp
    have eq : (below s X : Set ℕ) = s ∩ Set.Iio X := by
      ext n
      simp [mem_prefix,and_comm]
    change c ≤ _ / _
    simpa [Set.partialDensity,← eq, Nat.ncard_Iio, le_div_iff₀ (show (0:ℝ)<X by exact_mod_cast hp)] using hx

end Erdos424ClassDensityTransfer

#print axioms Erdos424ClassDensityTransfer.linearCount
#print axioms Erdos424ClassDensityTransfer.rescale
#print axioms Erdos424ClassDensityTransfer.lower_of_linear
