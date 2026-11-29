import ThetaOddHarmonicTriangle
import ThetaIntervalKernel

/-! The total reciprocal weight of odd pairs with a large common divisor. -/
namespace Arxiv.«2501.03234».ThetaCommonFactorBudget
open Finset Real
noncomputable section

def w (j : ℕ) := ((2*j+1:ℕ):ℝ)⁻¹
def multiple (d j : ℕ) := if d∣2*j+1 then w j else 0

theorem axis {d : ℕ} (hd : 0<d) (p : ℕ) :
    ∑ j∈range (p/2),multiple d j≤(harmonic p:ℝ)/d := by
  let D := (range (p/2)).filter (fun j => d∣2*j+1)
  have hi : Set.InjOn (fun j : ℕ => 2*j+1) D := by intro i _ j _ h;change 2*i+1=2*j+1 at h;omega
  have hsub : D.image (fun j => 2*j+1)⊆(Icc 1 p).filter (d∣·) := by
    intro u hu;obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨h,h'⟩ := mem_filter.mp (show j∈D from hj)
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h'⟩
  have h := ThetaOddHarmonicTriangle.subset_multiples (Icc 1 p) hd (fun n hn hdn =>
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hdn) hd,
      (Nat.div_le_self ..).trans (mem_Icc.mp hn).2⟩)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  unfold multiple;rw [←sum_filter]
  apply le_trans _ h
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun u : ℕ => (u:ℝ)⁻¹) hsub (by intros;positivity)
  simpa only [sum_image hi,w,D] using hm

theorem square {G p : ℕ} (hG : 0<G) :
    ∑ j∈range (p/2),∑ k∈range (p/2),
      (if G<Nat.gcd (2*j+1) (2*k+1) then w j*w k else 0)≤(harmonic p:ℝ)^2/G := by
  let I := range (p/2)
  let D := Ico (G+1) (p+1)
  have hn (d j : ℕ) : 0≤ multiple d j := by unfold multiple w;split_ifs <;> positivity
  have one (j k : ℕ) (hj : j∈I) :
      (if G<Nat.gcd (2*j+1) (2*k+1) then w j*w k else 0)≤
        ∑ d∈D,multiple d j*multiple d k := by
    split_ifs with hg
    · let g := Nat.gcd (2*j+1) (2*k+1)
      have hd₁ : g∣2*j+1 := Nat.gcd_dvd_left ..
      have hd₂ : g∣2*k+1 := Nat.gcd_dvd_right ..
      have hj' := mem_range.mp (show j∈range (p/2) from hj)
      have hgle := Nat.le_of_dvd (by omega : 0<2*j+1) hd₁
      have hgD : g∈D := mem_Ico.mpr ⟨hg,by omega⟩
      simpa only [multiple,if_pos hd₁,if_pos hd₂] using
        (single_le_sum (f:=fun d => multiple d j*multiple d k) (fun d _ => mul_nonneg (hn d j) (hn d k)) hgD)
    · exact sum_nonneg (fun d _ => mul_nonneg (hn d j) (hn d k))
  have bound : ∑ d∈D,(d:ℝ)⁻¹^2≤(G:ℝ)⁻¹ := by
    by_cases h : G≤p
    · exact ThetaIntervalKernel.inv_square_sum hG h
    · rw [show D=∅ from Ico_eq_empty_of_le (by omega),sum_empty];positivity
  apply (sum_le_sum (fun j hj => sum_le_sum (fun k _ => one j k hj))).trans
  change ∑ j∈I,∑ k∈I,∑ d∈D,multiple d j*multiple d k≤_
  calc _ = ∑ d∈D,(∑ j∈I,multiple d j)^2 := by
           simp_rw [sum_comm (s:=I) (t:=D)]
           apply sum_congr rfl;intro d _
           rw [sq,sum_mul_sum]
       _ ≤ ∑ d∈D, (harmonic p:ℝ)^2*(d:ℝ)⁻¹^2 := by
           apply sum_le_sum;intro d hd
           have hd' := (mem_Ico.mp (show d∈D from hd)).1
           have h := pow_le_pow_left₀ (sum_nonneg (fun j _ => hn d j)) (axis (by omega : 0<d) p) 2
           simpa only [div_eq_mul_inv,mul_pow] using h
       _ ≤ _ := by rw [←mul_sum,div_eq_mul_inv];exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

#print axioms axis
#print axioms square
end
end Arxiv.«2501.03234».ThetaCommonFactorBudget
