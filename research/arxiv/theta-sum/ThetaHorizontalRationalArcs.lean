import ThetaShortDivisorEuler
import ThetaAdditiveReciprocity

/-! Near-rational horizontal angles force their denominators to divide short linear forms. -/
namespace Arxiv.«2501.03234».ThetaHorizontalRationalArcs
open Finset ThetaShortDivisorEuler
noncomputable section

def numerator (p j d : ℕ) : ZMod (4*d) := -(j:ZMod (4*d))*(p:ZMod (4*d))⁻¹

def near (p j d Q H : ℕ) : Prop := ∃ q∈Icc 1 Q,∃ a : ℤ,
    (q:ℤ)*((numerator p j d).val:ℤ)-((4*d:ℕ):ℤ)*a∈Icc (-(H:ℤ)) (H:ℤ)

open scoped Classical

def flagged (p j R Q H : ℕ) : Finset ℕ := (Icc 1 R).filter (fun d => near p j d Q H)
def forms (Q H : ℕ) := Icc 1 Q ×ˢ Icc (-(H:ℤ)) (H:ℤ)
def value (p j : ℕ) (w : ℕ×ℤ) : ℤ := (p:ℤ)*w.2+w.1*j

theorem form_dvd {p j d q : ℕ} (hd : 0<d) (hc : p.Coprime (4*d)) (a : ℤ) :
    d∣(value p j (q,(q:ℤ)*(numerator p j d).val-((4*d:ℕ):ℤ)*a)).natAbs := by
  let L := 4*d
  let : NeZero L := ⟨(Nat.mul_pos (by decide) hd).ne'⟩
  let v := (q:ℤ)*(numerator p j d).val-(L:ℤ)*a
  have hu := ZMod.coe_mul_inv_eq_one p hc
  have hv : (v:ZMod L)=(q:ZMod L)*numerator p j d := by
    simp only [v,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_zero,
      ZMod.natCast_zmod_val]
  have he : ((value p j (q,v):ℤ):ZMod L)=0 := by
    simp only [value,Int.cast_add,Int.cast_mul,Int.cast_natCast,hv,numerator]
    change (p:ZMod L)*((q:ZMod L)*(-(j:ZMod L)*(p:ZMod L)⁻¹))+(q:ZMod L)*(j:ZMod L)=0
    linear_combination -((q:ZMod L)*j)*hu
  have hdiv : (L:ℤ)∣value p j (q,v) := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
  have h : (d:ℤ)∣value p j (q,v) := (show (d:ℤ)∣(L:ℤ) by exact_mod_cast dvd_mul_left d 4).trans hdiv
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_natAbs]
  change (d:ℤ)∣|value p j (q,v)|
  rcases le_or_gt 0 (value p j (q,v)) with hv|hv
  · simpa only [abs_of_nonneg hv] using h
  · rw [abs_of_neg hv];exact dvd_neg.mpr h

theorem count {p j R Q H : ℕ} (hc : ∀ d∈Icc 1 R,p.Coprime (4*d))
    (hn : ∀ w∈forms Q H,value p j w≠0) {B : ℝ}
    (hb : ∀ w∈forms Q H,((divisorsTo (value p j w).natAbs R).card:ℝ)≤B) :
    ((flagged p j R Q H).card:ℝ)≤(Q:ℝ)*(2*H+1)*B := by
  classical
  let f (w : ℕ×ℤ) := divisorsTo (value p j w).natAbs R
  have hsub : flagged p j R Q H ⊆ (forms Q H).biUnion f := by
    intro d hd
    obtain ⟨hd,q,hq,a,ha⟩ := mem_filter.mp hd
    let w := (q,(q:ℤ)*(numerator p j d).val-((4*d:ℕ):ℤ)*a)
    have hw : w∈forms Q H := mem_product.mpr ⟨hq,ha⟩
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨form_dvd (mem_Icc.mp hd).1 (hc d hd) a,Int.natAbs_ne_zero.mpr (hn w hw)⟩,(mem_Icc.mp hd).2⟩⟩
  have hh : (flagged p j R Q H).card≤∑ w∈forms Q H,(f w).card :=
    (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ w∈forms Q H,((f w).card:ℝ) := by exact_mod_cast hh
    _ ≤ ∑ _w∈forms Q H,B := sum_le_sum hb
    _ = _ := by
      have he : (Icc (-(H:ℤ)) H).card=2*H+1 := by rw [Int.card_Icc];omega
      simp [forms,he]

#print axioms form_dvd
#print axioms count
end
end Arxiv.«2501.03234».ThetaHorizontalRationalArcs
