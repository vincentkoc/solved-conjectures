import Erdos478PhysicalEndpointWidth
import Erdos478EndpointPrimeDensity

/-! The worst-start deficit relative to the length of a moving positive factorial window. -/
namespace Erdos478.EndpointSpacing
open Real Filter Topology LocalSpacing WindowAverage
open scoped Classical
noncomputable section

theorem calibrated_energy {p a H : ℕ} {c T : ℝ}
    (hp : p.Prime) (good : GridGood c p) (ha : 1≤a) (endpt : a+H<p) (hh : 0<H)
    (low : 1≤T) (high : T≤p) (cal : T^5*(log p)^c≤p) :
    (pairEnergy p a H:ℝ)≤1+8*H/T+20*(H/T)^2 := by
  have t : 0<T := by linarith
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have z : gridMass p p*T^5≤1 := by
    apply (mul_le_mul_iff_of_pos_right pp).mp
    calc
      _ = T^5*(gridMass p p*p) := by ring
      _ ≤ T^5*(log p)^c := mul_le_mul_of_nonneg_left good (by positivity)
      _ ≤ _ := by simpa using cal
  have b : 4*(H:ℝ)^2*T^3*gridMass p p ≤ 4*(H/T)^2 := by
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity : 0<T^2)]
    nlinarith only [mul_le_mul_of_nonneg_left z (by positivity : 0≤4*(H:ℝ)^2)]
  have f := physical_width_bound hp ha endpt hh low high
  calc
    _ ≤ (4*H/T+1)^2+4*(H/T)^2 := f.trans (add_le_add_right b _)
    _ = _ := by ring

theorem relative_loss {p a H : ℕ} {c T : ℝ}
    (hp : p.Prime) (good : GridGood c p) (ha : 1≤a) (endpt : a+H<p) (hh : 0<H)
    (low : 1≤T) (high : T≤p) (cal : T^5*(log p)^c≤p) :
    (loss p a H:ℝ)/((H:ℝ)+1)≤1/((H:ℝ)+1)+8/T+20*H/T^2 := by
  have t : 0<T := by linarith
  have f := calibrated_energy hp good ha endpt hh low high cal
  have loss := (show (loss p a H:ℝ)≤pairEnergy p a H by exact_mod_cast loss_le_energy p a H).trans f
  apply (div_le_iff₀ (by positivity : (0:ℝ)<H+1)).mpr
  apply loss.trans
  field_simp [t.ne']
  nlinarith [Nat.cast_nonneg (α:=ℝ) H]

#print axioms calibrated_energy
#print axioms relative_loss

end
end Erdos478.EndpointSpacing
