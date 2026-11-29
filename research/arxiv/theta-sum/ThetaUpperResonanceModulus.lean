import ThetaRowDivisorIncidence
import ThetaDivisorBudget

/-! An integer that contains every denominator resonating with a box of short frequencies. -/
namespace Arxiv.«2501.03234».ThetaUpperResonanceModulus
open Finset Real ThetaRowDivisorIncidence ThetaDivisorLogMean
noncomputable section

def box (H : ℕ) := signed H ×ˢ signed H
def modulus (p H : ℕ) := ∏ x∈box H,(form p x).natAbs

theorem box_sub {p H : ℕ} (hH : H≤p/2) : box H⊆forms p := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨mem_signed.mpr ⟨(mem_signed.mp ha).1,(mem_signed.mp ha).2.trans hH⟩,
    mem_signed.mpr ⟨(mem_signed.mp hb).1,(mem_signed.mp hb).2.trans hH⟩⟩

theorem positive {p H : ℕ} (hp : 2≤p) (hH : H≤p/2) : 0 < modulus p H := by
  exact prod_pos (fun x hx => Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (form_bounds hp (box_sub hH hx)).1))

theorem captures {p H u : ℕ} {x : ℤ×ℤ} (hx : x∈box H) (hd : (u:ℤ)∣form p x) :
    u∣modulus p H := by
  have h : u∣(form p x).natAbs := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right u _
  exact h.trans (dvd_prod_of_mem (fun w => (form p w).natAbs) hx)

private theorem card_signed (H : ℕ) : (signed H).card≤2*H := by
  unfold signed
  rw [two_mul]
  apply (card_union_le ..).trans
  simpa only [card_range] using Nat.add_le_add
    (card_image_le (s:=range H) (f:=fun i : ℕ => ((i:ℤ)+1)))
    (card_image_le (s:=range H) (f:=fun i : ℕ => -((i:ℤ)+1)))

theorem log_bound {p H : ℕ} (hp : 2≤p) (hH : H≤p/2) :
    log (modulus p H:ℝ)≤16*(H:ℝ)^2*log (p:ℝ) := by
  have hpos (x : ℤ×ℤ) (hx : x∈box H) : 0<(form p x).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (form_bounds hp (box_sub hH hx)).1)
  have hcard : (box H).card≤(2*H)^2 := by
    rw [box,card_product,sq]
    exact Nat.mul_le_mul (card_signed H) (card_signed H)
  have hl : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast (show 1≤p by omega))
  unfold modulus
  rw [Nat.cast_prod,log_prod (fun x hx => Nat.cast_ne_zero.mpr (hpos x hx).ne')]
  calc _ ≤ ∑ _x∈box H,4*log (p:ℝ) := by
         apply sum_le_sum;intro x hx
         have hh := (form_bounds hp (box_sub hH hx)).2
         simpa only [log_pow,Nat.cast_ofNat] using log_le_log (Nat.cast_pos.mpr (hpos x hx)) (show ((form p x).natAbs:ℝ)≤(p:ℝ)^4 by exact_mod_cast hh)
       _ = ((box H).card:ℝ)*(4*log (p:ℝ)) := by simp
       _ ≤ (2*(H:ℝ))^2*(4*log (p:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
       _ = _ := by ring

#print axioms positive
#print axioms captures
#print axioms log_bound
end
end Arxiv.«2501.03234».ThetaUpperResonanceModulus
