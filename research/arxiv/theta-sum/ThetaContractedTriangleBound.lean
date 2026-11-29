import ThetaContractedRowCost

/-! A uniform finite estimate outside the strict geometric triangle Yv < u. -/
namespace Arxiv.«2501.03234».ThetaContractedTriangleBound
open Finset Real ThetaContractedThetaRows ThetaUpperResonanceModulus ThetaUpperSeparatedCost
open ThetaDivisorLogMean ThetaCotangentTriangle ThetaDivisibleDiagonal
noncomputable section

private theorem odd_mass (p : ℕ) :
    ∑ j∈range (p/2),1/(2*(j:ℝ)+1)≤(harmonic (p/2):ℝ) := by
  rw [show (harmonic (p/2):ℝ)=∑ j∈range (p/2),((j:ℝ)+1)⁻¹ by simp [harmonic]]
  apply sum_le_sum;intro j _
  rw [one_div];exact inv_anti₀ (by positivity) (by linarith only [Nat.cast_nonneg j (α:=ℝ)])

private theorem exceptional {p m : ℕ} (hm : 0 < m) :
    ∑ j∈(range (p/2)).filter (fun j => 2*j+1∣m),1/(2*(j:ℝ)+1)≤ ThetaDivisorLogMean.mass m := by
  let A := (range (p/2)).filter (fun j => 2*j+1∣m)
  let d := fun j : ℕ => 2*j+1
  have hi : Set.InjOn d A := by intro i _ j _ h;dsimp [d] at h;omega
  have hs : A.image d⊆m.divisors := by
    intro u hu;obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hj).2,hm.ne'⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun u : ℕ => (u:ℝ)⁻¹) hs (fun u _ _ => by positivity)
  rw [sum_image hi] at h
  simpa only [A,d,ThetaDivisorLogMean.mass,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,one_div] using h

theorem finite {p Y H y : ℕ} [Fact p.Prime] (ho : p%2=1) (hY₀ : 0<Y) (hH : 0<H) (hHp : H≤p/2)
    (hy : 0<y) (hlog : 1≤log (y:ℝ)) (hY : 16*(H:ℝ)^2*log (p:ℝ)≤(y:ℝ)) :
    |(S p:ℝ)-retained p Y-divisibleDiagonal p|≤2*(p:ℝ)*
      ((2+log (Y:ℝ))*(2+32*log (y:ℝ))+8*Y*(1+log (p:ℝ))^2/H) := by
  let m := modulus p H
  let I := range (p/2)
  let A := I.filter (fun j => 2*j+1∣m)
  let B := I.filter (fun j => ¬2*j+1∣m)
  have hp := (Fact.out : p.Prime)
  have hp' := Nat.cast_nonneg p (α:=ℝ)
  have hL : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
  have hm : 0 < m := ThetaUpperResonanceModulus.positive hp.two_le hHp
  have hM := (ThetaDivisorBudget.bounds hm hy ((log_bound hp.two_le hHp).trans hY) hlog).1
  have hpos : 0≤2+log (Y:ℝ) := by linarith only [log_nonneg (by exact_mod_cast hY₀ : (1:ℝ)≤Y)]
  have hA : ∑ j∈A,|row p j Y|≤(2+log (Y:ℝ))*(2+32*log (y:ℝ)) := by
    calc _ ≤ ∑ j∈A,(2+log (Y:ℝ))*(1/(2*(j:ℝ)+1)) :=
           sum_le_sum (fun j hj => ThetaContractedRowCost.basic (mem_range.mp (mem_filter.mp hj).1) hY₀)
         _ = (2+log (Y:ℝ))*∑ j∈A,1/(2*(j:ℝ)+1) := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left ((exceptional (p:=p) hm).trans hM) hpos
  let c := 8*Y*(1+log (p:ℝ))/H
  have hc : 0≤c := by dsimp [c];positivity
  have hB' : ∑ j∈B,1/(2*(j:ℝ)+1)≤1+log (p:ℝ) := by
    apply le_trans _ ((odd_mass p).trans (harmonic_cap hp.pos (Nat.div_le_self ..)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => by positivity)
  have hB : ∑ j∈B,|row p j Y|≤8*Y*(1+log (p:ℝ))^2/H := by
    calc _ ≤ ∑ j∈B,c*(1/(2*(j:ℝ)+1)) := sum_le_sum
              (fun j hj => ThetaContractedRowCost.separated (mem_range.mp (mem_filter.mp hj).1) hY₀ hH (mem_filter.mp hj).2)
         _ = c*∑ j∈B,1/(2*(j:ℝ)+1) := (mul_sum ..).symm
         _ ≤ c*(1+log (p:ℝ)) := mul_le_mul_of_nonneg_left hB' hc
         _ = _ := by dsimp [c];ring
  rw [ThetaContractedThetaRows.original ho hY₀,abs_mul,abs_of_nonneg (show 0≤2*(p:ℝ) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  rw [←sum_filter_add_sum_filter_not I (fun j => 2*j+1∣m)]
  exact add_le_add hA hB

#print axioms finite
end
end Arxiv.«2501.03234».ThetaContractedTriangleBound
