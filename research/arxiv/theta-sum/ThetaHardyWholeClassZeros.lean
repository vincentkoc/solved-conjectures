import ThetaHardyMomentZeros

/-! The eventual lower bound for the canonical total extends both moment sign reversals to a whole prime class. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyWholeClassZeros
open ThetaHardyMomentZeros (linear two_zeros zeros)
open ThetaHardyDoublePole (class_order)
open ThetaExtremeHardyProgressions (modulus residue)
open ThetaSignedHardyPower (moment)

theorem original (growth : type_of% @Arxiv.«2501.03234».conjecture_4_4) {d : ℝ}
    (hd : 0<d) (hsmall : d≤1/65536) :
    ∃ H : ℕ,0<H ∧ ∀ᶠ p : ℕ in atTop,p.Prime → p ≡ residue H true [MOD modulus H] →
      p%8=1 ∧ 0< moment p 0 ∧ moment p d< -(d⁻¹^2/10368) ∧ 0< moment p 1 ∧ zeros p d := by
  obtain ⟨H,hH,order⟩ := class_order hd hsmall
  refine ⟨H,hH,?_⟩
  filter_upwards [growth 0,order true,ThetaQuadraticHardySign.terminal (d:=1) le_rfl (by norm_num : (0:ℝ)<7/16)] with p base mid last
  intro hp hc
  obtain ⟨h8,hm⟩ := mid hp hc
  have ho : p%2=1 := by omega
  have hpos : 0<S p := by simpa using base hp (Nat.odd_iff.mpr ho)
  let : Fact p.Prime := ⟨hp⟩
  have beg : 0< moment p 0 := (linear ho).symm ▸ div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hp.pos)
  have e := last hp ho
  simp only [if_true] at hm
  exact ⟨h8,beg,by linarith only [hm],e,two_zeros hd (by linarith only [hsmall]) beg
    (by linarith only [hm,sq_nonneg d⁻¹]) e⟩

end Arxiv.«2501.03234».ThetaHardyWholeClassZeros
#print axioms Arxiv.«2501.03234».ThetaHardyWholeClassZeros.original
