import ThetaReciprocalRowTransform
import ThetaRowDivisorIncidence

/-! The complete weighted row discrepancy is supported on divisors of nonzero linear forms. -/
namespace Arxiv.«2501.03234».ThetaReciprocalRowDivisors
open Finset ThetaReciprocalRowTransform ThetaRowDivisorIncidence ThetaNondivisibleCone
noncomputable section

theorem freq_le_cost {p u : ℕ} [NeZero u] (hu : u%2=1) (hc : p.Coprime u) (hle : u≤p) :
    freqCost p u ≤ cost p u := by
  classical
  let T := univ.erase (0:ZMod u)
  let f := fun t : ZMod u => ((2*t).valMinAbs,(2*t*(p:ZMod u)⁻¹).valMinAbs)
  obtain ⟨v,hv⟩ := ThetaFourier.two_unit (p:=u) hu
  have hI : Set.InjOn f T := by
    intro a _ b _ he
    have h := congrArg (fun x : ℤ×ℤ => (x.1:ZMod u)) he
    simp only [f,ZMod.coe_valMinAbs] at h
    rw [←hv] at h
    simpa using h
  have hsub : T.image f ⊆ (forms p).filter (fun x => (u:ℤ)∣form p x) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have hz : 2*t≠0 := by rw [←hv];simpa using (mem_erase.mp ht).1
    have hid : (2*t*(p:ZMod u)⁻¹)*(p:ZMod u)=2*t := by
      rw [mul_assoc,mul_comm ((p:ZMod u)⁻¹),ZMod.coe_mul_inv_eq_one p hc,mul_one]
    have hr : 2*t*(p:ZMod u)⁻¹≠0 := fun h => hz (by rw [←hid,h,zero_mul])
    have mem (z : ZMod u) (h : z≠0) : z.valMinAbs ∈ signed (p/2) :=
      mem_signed.mpr ⟨by simpa using h,z.natAbs_valMinAbs_le.trans (Nat.div_le_div_right hle)⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem _ hz,mem _ hr⟩,?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [form,f,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.coe_valMinAbs]
    rw [mul_comm (p:ZMod u),hid,sub_self]
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => show 0≤pairWeight x by unfold pairWeight reciprocal;positivity)
  rw [sum_image hI] at hsum
  apply le_trans _ hsum
  apply sum_le_sum
  intro t _
  dsimp [f,pairWeight,mag,reciprocal]
  apply le_of_eq
  simp only [one_div,mul_inv_rev]
  ring

theorem row {p u : ℕ} [NeZero u] (hu : u%2=1) (hc : p.Coprime u) (hle : u≤p) (a n : ℕ) :
    |∑ i∈range n,(nondivSign p u (2*(a+i)+1):ℝ)| ≤ 2*(u:ℝ)*cost p u :=
  (row_le hu hc a n).trans (mul_le_mul_of_nonneg_left (freq_le_cost hu hc hle) (by positivity))

#print axioms freq_le_cost
#print axioms row
end
end Arxiv.«2501.03234».ThetaReciprocalRowDivisors
