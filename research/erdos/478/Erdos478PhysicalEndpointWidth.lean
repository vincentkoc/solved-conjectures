import Erdos478EndpointDyadicGrid
import Erdos478TwoEndpointWindowLoss

/-! A real-valued collision bound with an arbitrary physical box width. -/
namespace Erdos478.EndpointSpacing
open Real Finset WindowAverage
open scoped Classical
noncomputable section

private theorem dyadic_bounds {n : ℕ} (hn : 0<n) :
    2^Nat.log 2 n≤n ∧ n<2*2^Nat.log 2 n := by
  refine ⟨Nat.pow_log_le_self 2 hn.ne',?_⟩
  have e := Nat.lt_pow_of_log_lt (by decide : 1<2) (Nat.lt_succ_self (Nat.log 2 n))
  simpa only [pow_succ,mul_comm] using e

theorem physical_width_bound {p a H : ℕ} (hp : p.Prime) (ha : 1≤a) (endpt : a+H<p)
    (hh : 0<H) {T : ℝ} (low : 1≤T) (high : T≤p) :
    (pairEnergy p a H:ℝ) ≤ (4*H/T+1)^2 + 4*(H:ℝ)^2*T^3*gridMass p p := by
  let h := 2^(Nat.log 2 H)
  let R := ⌊T⌋₊
  let r := 2^(Nat.log 2 R)
  have Tpos : 0<T := by linarith
  have rp : 0<r := by dsimp [r]; positivity
  have Rpos : 0<R := Nat.floor_pos.mpr low
  have Rle : R≤p := Nat.floor_le_of_le high
  have hh' := dyadic_bounds hh
  have rr := dyadic_bounds Rpos
  have width : (r:ℝ)≤T := (Nat.cast_le.mpr rr.1).trans (Nat.floor_le Tpos.le)
  have rpos : (0:ℝ)<r := Nat.cast_pos.mpr rp
  have Rbig : T/2<(R:ℝ) := Nat.div_two_lt_floor low
  have RR : (R:ℝ)<2*r := by exact_mod_cast rr.2
  have rbig : T≤4*r := by linarith
  have hh0 : (h:ℝ)≤H := by exact_mod_cast hh'.1
  have d : ((H/r:ℕ):ℝ)≤4*H/T := by
    have e : ((H/r:ℕ):ℝ)*r≤H := by exact_mod_cast Nat.div_mul_le_self H r
    apply (le_div_iff₀ Tpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left rbig (Nat.cast_nonneg (H/r) (α:=ℝ)),e]
  have wt := grid_member (p:=p) (by omega : H≤p) Rle
  change boxWeight p (2*h) r≤gridMass p p at wt
  have den : (0:ℝ)<((2*h:ℕ):ℝ)^2*r^3 := by dsimp [h,r];positivity
  rw [boxWeight,div_le_iff₀ den] at wt
  push_cast at wt
  have scale : (2*(h:ℝ))^2*(r:ℝ)^3 ≤ (2*(H:ℝ))^2*T^3 := by gcongr
  have val := wt.trans (mul_le_mul_of_nonneg_left scale (gridMass_nonneg p p))
  have f := window_energy_bound hp ha endpt hh'.2.le rp
  change pairEnergy p a H≤(H/r+1)^2+(endpointCert (2*h) r).factorization p at f
  have f' : (pairEnergy p a H:ℝ)≤(((H/r:ℕ):ℝ)+1)^2+((endpointCert (2*h) r).factorization p:ℝ) := by exact_mod_cast f
  have q := pow_le_pow_left₀ (by positivity : (0:ℝ)≤((H/r:ℕ):ℝ)+1) (show ((H/r:ℕ):ℝ)+1≤4*H/T+1 by linarith only [d]) 2
  linarith only [f',q,val]

#print axioms physical_width_bound
end
end Erdos478.EndpointSpacing
