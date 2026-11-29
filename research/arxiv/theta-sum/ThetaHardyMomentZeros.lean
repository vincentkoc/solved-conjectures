import ThetaQuadraticHardySign
import ThetaHardyDoublePole

/-! Two distinct signed moment zeros above the positive total on primes of divergent reciprocal sum. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMomentZeros
open ThetaHardyDoublePole ThetaHardyMomentCutoff ThetaSignedHardyPower
open ThetaExtremeHardyProgressions ThetaPrimeProgressions ThetaSignedRowRemainder

theorem linear {p : ℕ} [Fact p.Prime] (hp : p%2=1) : moment p 0=(S p : ℝ)/p := by
  simp only [moment,tilt,rpow_zero,mul_one,value,← sum_div]
  rw [ThetaEvenRowTransfer.original hp,Int.cast_sum]

theorem continuous_moment (p : ℕ) : Continuous (moment p) := by
  unfold moment
  apply continuous_finsetSum
  intro h _
  by_cases hz : value p h=0
  · simpa only [tilt,hz,zero_mul] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  · exact continuous_const.mul (continuous_const_rpow (abs_ne_zero.mpr hz))

def zeros (p : ℕ) (d : ℝ) : Prop :=
  ∃ x y : ℝ, 0<x ∧ x<d ∧ d<y ∧ y<1 ∧ moment p x=0 ∧ moment p y=0

lemma two_zeros {p : ℕ} {d : ℝ} (h₀ : 0<d) (h₁ : d<1) (hbeg : 0 < moment p 0)
    (hmid : moment p d<0) (hend : 0 < moment p 1) : zeros p d := by
  have hc := continuous_moment p
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' h₀.le hc.continuousOn ⟨hmid.le,hbeg.le⟩
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc h₁.le hc.continuousOn ⟨hmid.le,hend.le⟩
  refine ⟨x,y,lt_of_le_of_ne hx.1 (fun h => ?_),lt_of_le_of_ne hx.2 (fun h => ?_),
    lt_of_le_of_ne hy.1 (fun h => ?_),lt_of_le_of_ne hy.2 (fun h => ?_),hx',hy'⟩ <;>
    subst_vars <;> linarith

def joint (H : ℕ) (B d ε : ℝ) (p : ℕ) : Prop :=
  p ≡ residue H true [MOD modulus H] ∧ p%8=1 ∧ |(S p : ℝ)/((p : ℝ)*log p)-1/2|<ε ∧
  0 < moment p 0 ∧ moment p d< -B ∧ 0 < moment p 1 ∧ zeros p d

theorem reciprocal_mass {d : ℝ} (hd : 0<d) (hsmall : d≤1/65536) :
    ∃ H : ℕ, 0<H ∧ ∀ ε : ℝ, 0<ε → ε<1/2 →
      ¬Summable (primeRecip (joint H (d⁻¹^2/10368) d ε)) := by
  classical
  obtain ⟨H,hH,hclass⟩ := class_order hd hsmall
  refine ⟨H,hH,?_⟩
  intro ε hε htol hs
  have hprod : 0<oddProduct H := by have := product_odd H;omega
  let : NeZero (modulus H) := ⟨by unfold modulus;positivity⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (coprime H true)
  apply nonsummable_good_class (q:=modulus H) hu hε
  apply hs.congr_atTop
  filter_upwards [hclass true,ThetaQuadraticHardySign.terminal (d:=1) le_rfl (by norm_num : (0:ℝ)<7/16)] with p hsign hquad
  unfold primeRecip
  congr 1
  apply propext
  constructor
  · rintro ⟨hp,hc,h8,hr,_⟩
    exact ⟨hp,(ZMod.natCast_eq_natCast_iff ..).mpr hc,hr⟩
  · rintro ⟨hp,hc,hr⟩
    have hc' := (ZMod.natCast_eq_natCast_iff ..).mp hc
    obtain ⟨h8,hmid⟩ := hsign hp hc'
    have ho : p%2=1 := by omega
    simp only [if_true] at hmid
    let : Fact p.Prime := ⟨hp⟩
    have hpos : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
    have hlog : 0<log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
    have hratio : 0<(S p : ℝ)/((p : ℝ)*log p) := by linarith only [(abs_lt.mp hr).1,htol]
    have hb : 0 < moment p 0 := by
      rw [linear ho]
      exact div_pos ((div_pos_iff_of_pos_right (mul_pos hpos hlog)).mp hratio) hpos
    have he := hquad hp ho
    exact ⟨hp,hc',h8,hr,hb,(by linarith only [hmid]),he,
      two_zeros hd (by linarith only [hsmall]) hb
        (by linarith only [hmid,sq_nonneg d⁻¹]) he⟩

#print axioms linear
#print axioms continuous_moment
#print axioms two_zeros
#print axioms reciprocal_mass
end Arxiv.«2501.03234».ThetaHardyMomentZeros
